import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H1_R1
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Set.Card
import Mathlib.Tactic
namespace OMA.R3H2.VegaHomInterface
def vegaAndAdj (q : ℕ) (i j : Fin (3 * q + 2)) : Prop :=
 q + 1 ≤ (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ∧
 (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ≤ 2 * q + 1
instance (q : ℕ) : DecidableRel (vegaAndAdj q) :=
 fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
def vegaInnerCol (q : ℕ) (k : Fin (3 * q + 2)) : Fin 3 :=
 if k.1 ≤ q then 0 else if k.1 ≤ 2 * q + 1 then 1 else 2
end OMA.R3H2.VegaHomInterface
namespace OMA.R3H2.BT_M0_M1_Transfer
open scoped BigOperators
open Finset SimpleGraph
def MaxTF {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
 (∀ a∈S,∀ b∈S,∀ c∈S,¬ (G.Adj a b∧G.Adj b c∧G.Adj c a)) ∧
 (∀ a∈S,∀ b∈S,a≠b→ ¬ G.Adj a b→ ∃ z∈S,G.Adj a z∧G.Adj b z)
def TwinFree {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
 ∀ a∈S,∀ b∈S,(∀ z∈S,G.Adj a z↔G.Adj b z)→ a=b
def HasCol3 {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
 ∃ col : V→ Fin 3,∀ a∈S,∀ b∈S,G.Adj a b→ col a≠col b
noncomputable def wDeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (w : V→ ℝ) (v : V) : ℝ :=
 ∑ u∈S,if G.Adj v u then w u else 0
theorem not_nbr_subset_of_maxTF_twinFree {V : Type*} (G : SimpleGraph V) (S : Finset V)
  (hMax : MaxTF G S) (hTF : TwinFree G S)
  {a b : V} (ha : a∈S) (hb : b∈S) (hab : a≠b)
  (hsub : ∀ z∈S,G.Adj a z→ G.Adj b z) : False:=by
 have hnot_twins : ¬ (∀ z∈S,G.Adj a z↔G.Adj b z):=fun h=>hab (hTF a ha b hb h)
 push Not at hnot_twins
 rcases hnot_twins with ⟨t,htS,hneq⟩
 have hbt : G.Adj b t∧¬ G.Adj a t:=by
  rcases hneq with ⟨hat,hnb⟩ | ⟨hna,hbt'⟩
  ·exact absurd (hsub t htS hat) hnb
  ·exact ⟨hbt',hna⟩
 have hta : t≠a:=by
  intro heq;subst heq
  exact G.loopless.irrefl b (hsub b hb hbt.1.symm)
 rcases hMax.2 a ha t htS hta.symm hbt.2 with ⟨z,hzS,haz,htz⟩
 have hbz : G.Adj b z:=hsub z hzS haz
 exact hMax.1 b hb t htS z hzS ⟨hbt.1,htz,hbz.symm⟩
theorem exists_max_cliqueFree3_supergraph {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (hTF : G.CliqueFree 3) :
  ∃ G' : SimpleGraph V,
   (∀ u v : V,G.Adj u v→ G'.Adj u v) ∧
   G'.CliqueFree 3 ∧
   (∀ u v : V,u≠v→ ¬ G'.Adj u v→ ∃ z : V,G'.Adj u z∧G'.Adj v z):=by
 classical
 have hind : ∀ (m : ℕ) (H : SimpleGraph V),
   H.CliqueFree 3 →
   ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2).card≤ m →
   ∃ G' : SimpleGraph V,
    (∀ u v : V,H.Adj u v→ G'.Adj u v) ∧
    G'.CliqueFree 3 ∧
    (∀ u v : V,u≠v→ ¬ G'.Adj u v→ ∃ z : V,G'.Adj u z∧G'.Adj v z):=by
  intro m
  induction m with
  | zero =>
   intro H hHTF hcard
   have hemp : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2)=∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
   refine ⟨H,fun _ _ h=>h,hHTF,fun u v huv hna=>?_⟩
   exfalso
   have hmem : (u,v)∈((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2) :=
    mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_univ _,mem_univ _⟩,huv,hna⟩
   rw [hemp] at hmem;exact notMem_empty _ hmem
  | succ m ih =>
   intro H hHTF hcard
   by_cases hmax : ∀ u v : V,u≠v→ ¬ H.Adj u v→ ∃ z : V,H.Adj u z∧H.Adj v z
   ·exact ⟨H,fun _ _ h=>h,hHTF,hmax⟩
   ·push Not at hmax
    rcases hmax with ⟨u,v,huv,hna,hno_cn⟩
    let H1 : SimpleGraph V :=
     {Adj:=fun x y=>H.Adj x y∨(x=u∧y=v)∨(x=v∧y=u)
      symm:=⟨fun x y h=>by
       rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       ·exact Or.inl h.symm
       ·exact Or.inr (Or.inr ⟨rfl,rfl⟩)
       ·exact Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      loopless:=⟨fun x h=>by
       rcases h with h | ⟨rfl,h2⟩ | ⟨rfl,h2⟩
       ·exact H.loopless.irrefl x h
       ·exact huv h2
       ·exact huv h2.symm⟩ }
    have hH1_TF : H1.CliqueFree 3:=by
     intro s hs
     rcases Finset.card_eq_three.mp hs.2 with ⟨a,b,c,hab,hac,hbc,rfl⟩
     have h1 : H1.Adj a b:=hs.1 (by simp) (by simp) hab
     have h2 : H1.Adj b c:=hs.1 (by simp) (by simp) hbc
     have h3 : H1.Adj c a:=hs.1 (by simp) (by simp) hac.symm
     have htriH : ¬ (H.Adj a b∧H.Adj b c∧H.Adj c a):=fun ⟨e1,e2,e3⟩ =>
      hHTF {a,b,c} ⟨by
       intro x hx y hy hxy
       simp only [Finset.mem_coe,mem_insert,mem_singleton] at hx hy
       rcases hx with rfl | rfl | rfl<;>rcases hy with rfl | rfl | rfl
       ·exact (hxy rfl).elim
       ·exact e1
       ·exact e3.symm
       ·exact e1.symm
       ·exact (hxy rfl).elim
       ·exact e2
       ·exact e3
       ·exact e2.symm
       ·exact (hxy rfl).elim,
       by rw [Finset.card_insert_of_notMem (by simp [hab,hac]),
           Finset.card_insert_of_notMem (by simp [hbc]),Finset.card_singleton]⟩
     have hstep : ∀ (x y z : V),x≠y→ x≠z→ y≠z →
       ((x=u∧y=v)∨(x=v∧y=u))→ H1.Adj y z→ H1.Adj z x→ False:=by
      intro x y z hxy hxz hyz hpair hyz1 hzx1
      rcases hpair with ⟨hx_eq,hy_eq⟩ | ⟨hx_eq,hy_eq⟩
      ·rw [hy_eq] at hyz1 hyz;rw [hx_eq] at hzx1 hxz
       have hvz : H.Adj v z:=by
        rcases hyz1 with h | ⟨h1,_⟩ | ⟨_,h2⟩
        ·exact h
        ·exact absurd h1.symm huv
        ·exact absurd h2.symm hxz
       have huz : H.Adj u z:=by
        rcases hzx1 with h | ⟨_,h2⟩ | ⟨h1,_⟩
        ·exact h.symm
        ·exact absurd h2 huv
        ·exact absurd h1 hyz.symm
       exact hno_cn z huz hvz
      ·rw [hy_eq] at hyz1 hyz;rw [hx_eq] at hzx1 hxz
       have huz : H.Adj u z:=by
        rcases hyz1 with h | ⟨_,h2⟩ | ⟨h1,_⟩
        ·exact h
        ·exact absurd h2.symm hxz
        ·exact absurd h1.symm huv.symm
       have hvz : H.Adj v z:=by
        rcases hzx1 with h | ⟨h1,_⟩ | ⟨_,h2⟩
        ·exact h.symm
        ·exact absurd h1 hyz.symm
        ·exact absurd h2 huv.symm
       exact hno_cn z huz hvz
     rcases h1 with h1H | h1uv
     ·rcases h2 with h2H | h2uv
      ·rcases h3 with h3H | h3uv
       ·exact htriH ⟨h1H,h2H,h3H⟩
       ·exact hstep c a b hac.symm hbc.symm hab h3uv (Or.inl h1H) (Or.inl h2H)
      ·exact hstep b c a hbc hab.symm hac.symm h2uv h3 (Or.inl h1H)
     ·exact hstep a b c hab hac hbc h1uv h2 h3
    have hss : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H1.Adj p.1 p.2) ⊂
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2):=by
     rw [Finset.ssubset_iff_subset_ne]
     refine ⟨fun p hp=>?_,fun heq=>?_⟩
     ·rcases mem_filter.mp hp with ⟨hmem,hne,hna1⟩
      exact mem_filter.mpr ⟨hmem,hne,fun hH=>hna1 (Or.inl hH)⟩
     ·have hmem : (u,v)∈((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2) :=
       mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_univ _,mem_univ _⟩,huv,hna⟩
      rw [← heq] at hmem
      exact (mem_filter.mp hmem).2.2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have hlt:=card_lt_card hss
    have hle_m : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H1.Adj p.1 p.2).card≤ m:=by
     have hcard_eq : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V=>p.1≠p.2∧¬ H.Adj p.1 p.2).card≤ m+1:=by
      convert hcard using 2
     omega
    rcases ih H1 hH1_TF (by convert hle_m using 2;ext p;simp) with ⟨G',hG'sub,hG'TF,hG'max⟩
    exact ⟨G',fun x y hxy=>hG'sub x y (Or.inl hxy),hG'TF,hG'max⟩
 exact hind _ G hTF le_rfl
theorem reduce_to_good_weighted_graph {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (hTF : G.CliqueFree 3) (hnc : ¬ G.Colorable 3)
  (hdeg : ∀ v : V,Fintype.card V < 3*(G.neighborSet v).ncard) :
  ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (S : Finset V) (π : V→ V) (w : V→ ℝ),
   (∀ u v : V,G.Adj u v→ G'.Adj u v) ∧
   G'.CliqueFree 3 ∧
   S.Nonempty ∧
   (∀ v : V,π v∈S) ∧
   (∀ s∈S,π s=s) ∧
   (∀ v : V,∀ z : V,G'.Adj v z↔G'.Adj (π v) z) ∧
   (∀ u v : V,G.Adj u v→ G'.Adj (π u) (π v)) ∧
   MaxTF G' S ∧
   TwinFree G' S ∧
   ¬ HasCol3 G' S ∧
   (∀ s∈S,0 < w s) ∧
   (∑ s∈S,w s)=1 ∧
   (∀ s∈S,(1 / 3 : ℝ) < ∑ t∈S,if G'.Adj s t then w t else 0):=by
 classical
 have hVne : Nonempty V:=by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact hnc ⟨⟨fun v=>(IsEmpty.false v).elim,fun {u}=>(IsEmpty.false u).elim⟩⟩
 have hn_pos : 0 < Fintype.card V:=Fintype.card_pos
 have hnr_pos : (0 : ℝ) < (Fintype.card V : ℝ):=by exact_mod_cast hn_pos
 rcases exists_max_cliqueFree3_supergraph G hTF with ⟨G',hGsub,hG'TF,hG'max⟩
 let twinRel : V→ V→ Prop:=fun u v=>∀ z : V,G'.Adj u z↔G'.Adj v z
 let twinClass : V→ Finset V:=fun v=>Finset.univ.filter (twinRel v)
 have hv_mem_class : ∀ v : V,v∈twinClass v:=fun v =>
  mem_filter.mpr ⟨mem_univ _,fun _=>Iff.rfl⟩
 have hclass_ne : ∀ v : V,(twinClass v).Nonempty:=fun v=>⟨v,hv_mem_class v⟩
 have hclass_eq : ∀ u v : V,twinRel u v→ twinClass u=twinClass v:=fun u v huv=>by
  ext z;simp only [twinClass,mem_filter,mem_univ,true_and]
  exact ⟨fun huz w=>(huv w).symm.trans (huz w),fun hvz w=>(huv w).trans (hvz w)⟩
 let repClass : Finset V→ V:=fun C =>
  if hC : C.Nonempty then hC.choose else Classical.arbitrary V
 let π : V→ V:=fun v=>repClass (twinClass v)
 have hπ_twin : ∀ v : V,twinRel v (π v):=fun v=>by
  have hmem : π v∈twinClass v:=by
   dsimp only [π,repClass];rw [dif_pos (hclass_ne v)];exact (hclass_ne v).choose_spec
  exact (mem_filter.mp hmem).2
 have hπ_eq_of_twin : ∀ u v : V,twinRel u v→ π u=π v:=fun u v huv=>by
  dsimp only [π];rw [hclass_eq u v huv]
 have hπ_idem : ∀ v : V,π (π v)=π v:=fun v=>(hπ_eq_of_twin v (π v) (hπ_twin v)).symm
 let S : Finset V:=Finset.univ.image π
 have hS_ne : S.Nonempty:=Finset.univ_nonempty.image π
 have hπ_mem : ∀ v : V,π v∈S:=fun v=>mem_image.mpr ⟨v,mem_univ _,rfl⟩
 have hπ_fix : ∀ s∈S,π s=s:=by
  intro s hs;rcases mem_image.mp hs with ⟨v,_,rfl⟩;exact hπ_idem v
 have hG'_adj_π : ∀ u v : V,G'.Adj u v↔G'.Adj (π u) (π v):=fun u v =>
  (hπ_twin u v).trans ((G'.adj_comm (π u) v).trans ((hπ_twin v (π u)).trans (G'.adj_comm (π v) (π u))))
 let w : V→ ℝ:=fun s=>((Finset.univ.filter fun v : V=>π v=s).card : ℝ) / Fintype.card V
 refine ⟨G',inferInstance,S,π,w,hGsub,hG'TF,hS_ne,hπ_mem,hπ_fix,
  fun v z=>hπ_twin v z,
  fun u v huv=>(hG'_adj_π u v).mp (hGsub u v huv),
  ?_,?_,?_,?_,?_,?_⟩
 ·
  refine ⟨fun a _ b _ c _ ⟨h1,h2,h3⟩=>?_,fun a _ b _ hab hna=>?_⟩
  ·exact hG'TF {a,b,c} ⟨by
    have hn1 : a≠b:=G'.ne_of_adj h1
    have hn2 : b≠c:=G'.ne_of_adj h2
    have hn3 : c≠a:=G'.ne_of_adj h3
    intro x hx y hy hxy
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl<;>rcases hy with rfl | rfl | rfl
    ·exact (hxy rfl).elim
    ·exact h1
    ·exact h3.symm
    ·exact h1.symm
    ·exact (hxy rfl).elim
    ·exact h2
    ·exact h3
    ·exact h2.symm
    ·exact (hxy rfl).elim,
    by
      have hn1 : a≠b:=G'.ne_of_adj h1
      have hn2 : b≠c:=G'.ne_of_adj h2
      have hn3 : a≠c:=(G'.ne_of_adj h3).symm
      rw [Finset.card_insert_of_notMem (by simp [hn1,hn3]),
        Finset.card_insert_of_notMem (by simp [hn2]),Finset.card_singleton]⟩
  ·rcases hG'max a b hab hna with ⟨z,haz,hbz⟩
   refine ⟨π z,hπ_mem z,?_,?_⟩
   ·exact ((G'.adj_comm a z).mp haz |> (hπ_twin z a).mp |> (G'.adj_comm (π z) a).mp)
   ·exact ((G'.adj_comm b z).mp hbz |> (hπ_twin z b).mp |> (G'.adj_comm (π z) b).mp)
 ·
  intro a ha b hb hsame
  have htw : twinRel a b:=fun z=>by
   have h1 : G'.Adj a z↔G'.Adj a (π z) :=
    (G'.adj_comm a z).trans ((hπ_twin z a).trans (G'.adj_comm (π z) a))
   have h2 : G'.Adj b z↔G'.Adj b (π z) :=
    (G'.adj_comm b z).trans ((hπ_twin z b).trans (G'.adj_comm (π z) b))
   exact h1.trans ((hsame (π z) (hπ_mem z)).trans h2.symm)
  rw [← hπ_fix a ha,← hπ_fix b hb]
  exact hπ_eq_of_twin a b htw
 ·
  rintro ⟨col,hcol⟩
  refine hnc ⟨⟨fun v=>col (π v),fun {u v} huv=>?_⟩⟩
  exact hcol (π u) (hπ_mem u) (π v) (hπ_mem v) ((hG'_adj_π u v).mp (hGsub u v huv))
 ·
  intro s hs
  have hne : (Finset.univ.filter fun v : V=>π v=s).Nonempty :=
   ⟨s,mem_filter.mpr ⟨mem_univ _,hπ_fix s hs⟩⟩
  have hc : (0 : ℝ) < ((Finset.univ.filter fun v : V=>π v=s).card : ℝ):=by
   exact_mod_cast Finset.card_pos.mpr hne
  exact div_pos hc hnr_pos
 ·
  dsimp only [w]
  rw [← Finset.sum_div]
  have hcard : (∑ s∈S,(Finset.univ.filter fun v : V=>π v=s).card)=Fintype.card V:=by
   have h:=Finset.card_eq_sum_card_fiberwise (f:=π) (s:=Finset.univ) (t:=S)
    (fun v _=>hπ_mem v)
   simpa [Finset.card_univ] using h.symm
  have hcast : (∑ s∈S,((Finset.univ.filter fun v : V=>π v=s).card : ℝ))=(Fintype.card V : ℝ):=by
   exact_mod_cast hcard
  rw [hcast,div_self (ne_of_gt hnr_pos)]
 ·
  intro s hs
  have hns:=hdeg s
  have hncard : (G.neighborSet s).ncard=(Finset.univ.filter fun u : V=>G.Adj s u).card:=by
   rw [Set.ncard_eq_toFinset_card'];congr 1;ext u;simp [SimpleGraph.mem_neighborSet]
  rw [hncard] at hns
  have hsub : (Finset.univ.filter fun u : V=>G.Adj s u) ⊆
    (S.filter fun t=>G'.Adj s t).biUnion (fun t=>Finset.univ.filter fun u : V=>π u=t):=by
   intro u hu
   have hsu : G.Adj s u:=(mem_filter.mp hu).2
   have hsπu : G'.Adj s (π u):=by
    have h1 : G'.Adj (π s) (π u):=(hG'_adj_π s u).mp (hGsub s u hsu)
    rwa [hπ_fix s hs] at h1
   exact Finset.mem_biUnion.mpr ⟨π u,mem_filter.mpr ⟨hπ_mem u,hsπu⟩,
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(S.filter fun t=>G'.Adj s t) : Set V)
    (fun t=>Finset.univ.filter fun u : V=>π u=t):=by
   intro t1 _ t2 _ hne
   change Disjoint _ _;rw [Finset.disjoint_left];intro u h1 h2
   exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hle_nat : (Finset.univ.filter fun u : V=>G.Adj s u).card ≤
    ∑ t∈S.filter (fun t=>G'.Adj s t),(Finset.univ.filter fun u : V=>π u=t).card:=by
   calc (Finset.univ.filter fun u : V=>G.Adj s u).card
     ≤ ((S.filter fun t=>G'.Adj s t).biUnion (fun t=>Finset.univ.filter fun u : V=>π u=t)).card :=
      card_le_card hsub
    _ = _:=Finset.card_biUnion hdisj
  have hlt_real : (Fintype.card V : ℝ) <
    3*∑ t∈S,if G'.Adj s t then ((Finset.univ.filter fun u : V=>π u=t).card : ℝ) else 0:=by
   have h1 : (Fintype.card V : ℝ) < 3*((Finset.univ.filter fun u : V=>G.Adj s u).card : ℝ):=by
    exact_mod_cast hns
   have h2 : ((Finset.univ.filter fun u : V=>G.Adj s u).card : ℝ) ≤
     ∑ t∈S.filter (fun t=>G'.Adj s t),((Finset.univ.filter fun u : V=>π u=t).card : ℝ):=by
    exact_mod_cast hle_nat
   rw [sum_filter] at h2
   linarith
  have hdiv : (1 / 3 : ℝ) <
    (∑ t∈S,if G'.Adj s t then ((Finset.univ.filter fun u : V=>π u=t).card : ℝ) else 0) / Fintype.card V:=by
   rw [div_lt_div_iff₀ (by norm_num) hnr_pos];linarith
  refine lt_of_lt_of_eq hdiv ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun t _=>by dsimp only [w];split_ifs<;>simp
end OMA.R3H2.BT_M0_M1_Transfer
namespace OMA.R3H2.BT_M4_C6Dom
open scoped BigOperators
open Finset SimpleGraph
theorem exists_vertex_many_nbrs {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S A : Finset V) (k : ℕ) (hk : 1≤k) (hA_card : 3*k≤A.card)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ a∈A,(1 / 3 : ℝ) < ∑ v∈S,if G.Adj a v then w v else 0) :
  ∃ t∈S,k+1≤(A.filter (G.Adj t)).card:=by
 by_contra hall
 push Not at hall
 have hle : ∀ t∈S,((A.filter (G.Adj t)).card : ℝ)≤(k : ℝ):=fun t ht=>by
  have hnat : (A.filter (G.Adj t)).card≤k:=Nat.le_of_lt_succ (hall t ht)
  exact_mod_cast hnat
 have hA_ne : A.Nonempty:=Finset.card_pos.mp (by omega)
 have hlow : (k : ℝ) < ∑ a∈A,∑ v∈S,if G.Adj a v then w v else 0:=by
  have h1 : (∑ _a∈A,(1 / 3 : ℝ)) < ∑ a∈A,∑ v∈S,if G.Adj a v then w v else 0 :=
   Finset.sum_lt_sum_of_nonempty hA_ne hdeg
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have hk_le : (3*k : ℝ)≤(A.card : ℝ):=by exact_mod_cast hA_card
  linarith
 have hhi : (∑ a∈A,∑ v∈S,if G.Adj a v then w v else 0)≤(k : ℝ):=by
  calc
   (∑ a∈A,∑ v∈S,if G.Adj a v then w v else 0)
    = ∑ v∈S,∑ a∈A,if G.Adj a v then w v else 0:=Finset.sum_comm
   _ = ∑ v∈S,((A.filter (G.Adj v)).card : ℝ)*w v:=by
     refine sum_congr rfl fun v _=>?_
     have hsym : (∑ a∈A,if G.Adj a v then w v else 0) =
       ∑ a∈A,if G.Adj v a then w v else 0 :=
      sum_congr rfl fun a _=>by
       by_cases h : G.Adj a v
       ·rw [if_pos h,if_pos h.symm]
       ·rw [if_neg h,if_neg (fun h'=>h h'.symm)]
     rw [hsym,← sum_filter,Finset.sum_const,nsmul_eq_mul]
   _≤∑ v∈S,(k : ℝ)*w v :=
     sum_le_sum fun v hv=>mul_le_mul_of_nonneg_right (hle v hv) (hw_nn v hv)
   _ = (k : ℝ)*∑ v∈S,w v:=(Finset.mul_sum ..).symm
   _ = (k : ℝ):=by rw [hw_sum,mul_one]
 linarith
theorem c6_dominates_alternating_triple {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V)
  (hTF : ∀ x∈S,∀ y∈S,∀ z∈S,¬ (G.Adj x y∧G.Adj y z∧G.Adj z x))
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (c : Fin 6→ V) (hcS : ∀ i : Fin 6,c i∈S) (hc_inj : Function.Injective c)
  (hc_cyc : ∀ i : Fin 6,G.Adj (c i) (c (i+1))) :
  ∃ t∈S,
   (G.Adj t (c 0)∧G.Adj t (c 2)∧G.Adj t (c 4)) ∨
   (G.Adj t (c 1)∧G.Adj t (c 3)∧G.Adj t (c 5)):=by
 let A : Finset V:=Finset.univ.image c
 have hA_card : 3*2≤A.card:=by
  rw [Finset.card_image_of_injective _ hc_inj,Finset.card_univ,Fintype.card_fin]
 have hA_deg : ∀ a∈A,(1 / 3 : ℝ) < ∑ v∈S,if G.Adj a v then w v else 0:=by
  intro a ha
  rcases mem_image.mp ha with ⟨i,_,rfl⟩
  exact hdeg (c i) (hcS i)
 rcases exists_vertex_many_nbrs G S A 2 (by omega) hA_card w hw_nn hw_sum hA_deg with ⟨t,htS,ht3⟩
 refine ⟨t,htS,?_⟩
 let I : Finset (Fin 6):=Finset.univ.filter fun i : Fin 6=>G.Adj t (c i)
 have hI_card : 3≤I.card:=by
  have hmap : I.image c=A.filter (G.Adj t):=by
   ext x;simp only [I,A,mem_image,mem_filter,mem_univ,true_and]
   constructor
   ·rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,hi⟩
   ·rintro ⟨⟨i,rfl⟩,hi⟩;exact ⟨i,hi,rfl⟩
  rw [← hmap,Finset.card_image_of_injective _ hc_inj] at ht3
  exact ht3
 have hno_consec : ∀ i : Fin 6,¬ (i∈I∧i+1∈I):=fun i ⟨h1,h2⟩ =>
  hTF t htS (c i) (hcS i) (c (i+1)) (hcS (i+1))
   ⟨(mem_filter.mp h1).2,hc_cyc i,(mem_filter.mp h2).2.symm⟩
 have hI_mem : ∀ i : Fin 6,i∈I↔G.Adj t (c i):=fun i=>by
  simp [I]
 by_cases h0 : (0 : Fin 6)∈I
 ·left
  have h1 : (1 : Fin 6)∉I:=fun h=>hno_consec 0 ⟨h0,h⟩
  have h5 : (5 : Fin 6)∉I:=fun h=>hno_consec 5 ⟨h,by simpa using h0⟩
  have hsub : I⊆{0,2,3,4}:=by
   intro x hx;fin_cases x<;>simp_all
  by_cases h3 : (3 : Fin 6)∈I
  ·have h2 : (2 : Fin 6)∉I:=fun h=>hno_consec 2 ⟨h,h3⟩
   have h4 : (4 : Fin 6)∉I:=fun h=>hno_consec 3 ⟨h3,h⟩
   have hsub2 : I⊆{0,3}:=by intro x hx;fin_cases x<;>simp_all
   have:=card_le_card hsub2
   have : ({0,3} : Finset (Fin 6)).card=2:=by decide
   omega
  ·have hsub2 : I⊆{0,2,4}:=by intro x hx;fin_cases x<;>simp_all
   have hcard3 : ({0,2,4} : Finset (Fin 6)).card=3:=by decide
   have heq : I={0,2,4}:=Finset.eq_of_subset_of_card_le hsub2 (by omega)
   exact ⟨(hI_mem 0).mp h0,(hI_mem 2).mp (heq ▸ by decide),(hI_mem 4).mp (heq ▸ by decide)⟩
 ·right
  by_cases h1 : (1 : Fin 6)∈I
  ·have h2 : (2 : Fin 6)∉I:=fun h=>hno_consec 1 ⟨h1,h⟩
   by_cases h4 : (4 : Fin 6)∈I
   ·have h3 : (3 : Fin 6)∉I:=fun h=>hno_consec 3 ⟨h,h4⟩
    have h5 : (5 : Fin 6)∉I:=fun h=>hno_consec 4 ⟨h4,h⟩
    have hsub2 : I⊆{1,4}:=by intro x hx;fin_cases x<;>simp_all
    have:=card_le_card hsub2
    have : ({1,4} : Finset (Fin 6)).card=2:=by decide
    omega
   ·have hsub2 : I⊆{1,3,5}:=by intro x hx;fin_cases x<;>simp_all
    have hcard3 : ({1,3,5} : Finset (Fin 6)).card=3:=by decide
    have heq : I={1,3,5}:=Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact ⟨(hI_mem 1).mp h1,(hI_mem 3).mp (heq ▸ by decide),(hI_mem 5).mp (heq ▸ by decide)⟩
  ·
   by_cases h2 : (2 : Fin 6)∈I
   ·have h3 : (3 : Fin 6)∉I:=fun h=>hno_consec 2 ⟨h2,h⟩
    have hsub2 : I⊆{2,4,5}:=by intro x hx;fin_cases x<;>simp_all
    have hcard3 : ({2,4,5} : Finset (Fin 6)).card=3:=by decide
    have heq : I={2,4,5}:=Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exfalso
    exact hno_consec 4 ⟨heq ▸ by decide,heq ▸ by decide⟩
   ·have hsub2 : I⊆{3,4,5}:=by intro x hx;fin_cases x<;>simp_all
    have hcard3 : ({3,4,5} : Finset (Fin 6)).card=3:=by decide
    have heq : I={3,4,5}:=Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exfalso
    exact hno_consec 3 ⟨heq ▸ by decide,heq ▸ by decide⟩
end OMA.R3H2.BT_M4_C6Dom
namespace OMA.R3H2.BT_M2_M3_CubeStable
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M4_C6Dom
private lemma cube_five_nbr_structure {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S)
  (a b c : Fin 4→ V)
  (haS : ∀ i,a i∈S) (hbS : ∀ i,b i∈S) (hcS : ∀ i,c i∈S)
  (hab : ∀ i j : Fin 4,i≠j→ G.Adj (a i) (b j))
  (hnab : ∀ i : Fin 4,¬ G.Adj (a i) (b i))
  (hac : ∀ i : Fin 4,G.Adj (a i) (c i))
  (hbc : ∀ i : Fin 4,G.Adj (b i) (c i))
  (t : V) (htS : t∈S)
  (A12 : Finset V) (hA12 : A12=(Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c))
  (ht5 : 5≤(A12.filter (G.Adj t)).card) :
  ∃ i0 : Fin 4,G.Adj t (a i0)∧G.Adj t (b i0)∧∀ j : Fin 4,j≠i0→ G.Adj t (c j):=by
 have hhit_a : ∃ i : Fin 4,G.Adj t (a i):=by
  by_contra hno;push Not at hno
  have hsub : A12.filter (G.Adj t) ⊆
    Finset.univ.biUnion fun i : Fin 4=>({b i,c i} : Finset V).filter (G.Adj t):=by
   intro x hx
   rcases mem_filter.mp hx with ⟨hxA,htx⟩
   rw [hA12] at hxA
   simp only [mem_union,mem_image,mem_univ,true_and] at hxA
   rcases hxA with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
   ·exact (hno i htx).elim
   ·exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨by simp,htx⟩⟩
   ·exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨by simp,htx⟩⟩
  have hcard_le : (A12.filter (G.Adj t)).card ≤
    ∑ i : Fin 4,(({b i,c i} : Finset V).filter (G.Adj t)).card :=
   le_trans (card_le_card hsub) Finset.card_biUnion_le
  have h1 : ∀ i : Fin 4,(({b i,c i} : Finset V).filter (G.Adj t)).card≤1:=fun i=>by
   by_cases hb : G.Adj t (b i)
   ·have hnc : ¬ G.Adj t (c i):=fun hc =>
     hMax.1 t htS (b i) (hbS i) (c i) (hcS i) ⟨hb,hbc i,hc.symm⟩
    have hsub1 : ({b i,c i} : Finset V).filter (G.Adj t)⊆{b i}:=by
     intro x hx;simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;rfl;exact (hnc hx.2).elim
    exact le_trans (card_le_card hsub1) (by simp)
   ·have hsub1 : ({b i,c i} : Finset V).filter (G.Adj t)⊆{c i}:=by
     intro x hx;simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;exact (hb hx.2).elim;rfl
    exact le_trans (card_le_card hsub1) (by simp)
  have hsum4 : (∑ i : Fin 4,(({b i,c i} : Finset V).filter (G.Adj t)).card)≤4:=by
   calc (∑ i : Fin 4,(({b i,c i} : Finset V).filter (G.Adj t)).card)
     ≤ ∑ _i : Fin 4,1:=sum_le_sum fun i _=>h1 i
    _ = 4:=by simp
  omega
 have hhit_b : ∃ j : Fin 4,G.Adj t (b j):=by
  by_contra hno;push Not at hno
  have hsub : A12.filter (G.Adj t) ⊆
    Finset.univ.biUnion fun i : Fin 4=>({a i,c i} : Finset V).filter (G.Adj t):=by
   intro x hx
   rcases mem_filter.mp hx with ⟨hxA,htx⟩
   rw [hA12] at hxA
   simp only [mem_union,mem_image,mem_univ,true_and] at hxA
   rcases hxA with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
   ·exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨by simp,htx⟩⟩
   ·exact (hno i htx).elim
   ·exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨by simp,htx⟩⟩
  have hcard_le : (A12.filter (G.Adj t)).card ≤
    ∑ i : Fin 4,(({a i,c i} : Finset V).filter (G.Adj t)).card :=
   le_trans (card_le_card hsub) Finset.card_biUnion_le
  have h1 : ∀ i : Fin 4,(({a i,c i} : Finset V).filter (G.Adj t)).card≤1:=fun i=>by
   by_cases ha : G.Adj t (a i)
   ·have hnc : ¬ G.Adj t (c i):=fun hc =>
     hMax.1 t htS (a i) (haS i) (c i) (hcS i) ⟨ha,hac i,hc.symm⟩
    have hsub1 : ({a i,c i} : Finset V).filter (G.Adj t)⊆{a i}:=by
     intro x hx;simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;rfl;exact (hnc hx.2).elim
    exact le_trans (card_le_card hsub1) (by simp)
   ·have hsub1 : ({a i,c i} : Finset V).filter (G.Adj t)⊆{c i}:=by
     intro x hx;simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;exact (ha hx.2).elim;rfl
    exact le_trans (card_le_card hsub1) (by simp)
  have hsum4 : (∑ i : Fin 4,(({a i,c i} : Finset V).filter (G.Adj t)).card)≤4:=by
   calc (∑ i : Fin 4,(({a i,c i} : Finset V).filter (G.Adj t)).card)
     ≤ ∑ _i : Fin 4,1:=sum_le_sum fun i _=>h1 i
    _ = 4:=by simp
  omega
 rcases hhit_a with ⟨i0,hta⟩
 rcases hhit_b with ⟨j0,htb⟩
 have hij : j0=i0:=by
  by_contra hne
  exact hMax.1 t htS (a i0) (haS i0) (b j0) (hbS j0) ⟨hta,hab i0 j0 (Ne.symm hne),htb.symm⟩
 rw [hij] at htb
 have hsub5 : A12.filter (G.Adj t)⊆{a i0,b i0} ∪ ((Finset.univ.erase i0).image c):=by
  intro x hx
  rcases mem_filter.mp hx with ⟨hxA,htx⟩
  rw [hA12] at hxA
  simp only [mem_union,mem_image,mem_univ,true_and] at hxA
  rcases hxA with (⟨j,rfl⟩ | ⟨j,rfl⟩) | ⟨j,rfl⟩
  ·by_cases hji : j=i0
   ·subst hji;simp
   ·exfalso;exact hMax.1 t htS (a j) (haS j) (b i0) (hbS i0) ⟨htx,hab j i0 hji,htb.symm⟩
  ·by_cases hji : j=i0
   ·subst hji;simp
   ·exfalso;exact hMax.1 t htS (a i0) (haS i0) (b j) (hbS j) ⟨hta,hab i0 j (Ne.symm hji),htx.symm⟩
  ·by_cases hji : j=i0
   ·rw [hji] at htx;exfalso;exact hMax.1 t htS (a i0) (haS i0) (c i0) (hcS i0) ⟨hta,hac i0,htx.symm⟩
   ·exact mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩)
 have hcard_rhs : ({a i0,b i0} ∪ ((Finset.univ.erase i0).image c)).card≤5:=by
  calc ({a i0,b i0} ∪ ((Finset.univ.erase i0).image c)).card
    ≤ ({a i0,b i0} : Finset V).card+((Finset.univ.erase i0).image c).card:=Finset.card_union_le _ _
   _≤2+(Finset.univ.erase i0).card:=Nat.add_le_add Finset.card_le_two Finset.card_image_le
   _ = 5:=by rw [Finset.card_erase_of_mem (mem_univ i0),Finset.card_univ,Fintype.card_fin]
 have heq5 : A12.filter (G.Adj t)={a i0,b i0} ∪ ((Finset.univ.erase i0).image c) :=
  Finset.eq_of_subset_of_card_le hsub5 (by omega)
 refine ⟨i0,hta,htb,fun j hji=>?_⟩
 have hmem : c j∈A12.filter (G.Adj t):=by
  rw [heq5]
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩)
 exact (mem_filter.mp hmem).2
private lemma cube_card12 {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) (S : Finset V) (hMax : MaxTF G S)
  (a b c : Fin 4→ V)
  (haS : ∀ i,a i∈S) (hbS : ∀ i,b i∈S) (hcS : ∀ i,c i∈S)
  (hab : ∀ i j : Fin 4,i≠j→ G.Adj (a i) (b j))
  (hnab : ∀ i : Fin 4,¬ G.Adj (a i) (b i))
  (hac : ∀ i : Fin 4,G.Adj (a i) (c i))
  (hbc : ∀ i : Fin 4,G.Adj (b i) (c i)) :
  ((Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c)).card=12:=by
 have hno_aa : ∀ i j : Fin 4,¬ G.Adj (a i) (a j):=fun i j hadj=>by
  have hk : ∃ k : Fin 4,k≠i∧k≠j:=by fin_cases i<;>fin_cases j<;>decide
  rcases hk with ⟨k,hki,hkj⟩
  exact hMax.1 (a i) (haS i) (a j) (haS j) (b k) (hbS k) ⟨hadj,hab j k hkj.symm,(hab i k hki.symm).symm⟩
 have hno_bb : ∀ i j : Fin 4,¬ G.Adj (b i) (b j):=fun i j hadj=>by
  have hk : ∃ k : Fin 4,k≠i∧k≠j:=by fin_cases i<;>fin_cases j<;>decide
  rcases hk with ⟨k,hki,hkj⟩
  exact hMax.1 (b i) (hbS i) (b j) (hbS j) (a k) (haS k) ⟨hadj,(hab k j hkj).symm,hab k i hki⟩
 have hinj_a : Function.Injective a:=fun i j h=>by
  by_contra hne;exact hnab j (h ▸ hab i j hne)
 have hinj_b : Function.Injective b:=fun i j h=>by
  by_contra hne;exact hnab i (h ▸ hab i j hne)
 have hinj_c : Function.Injective c:=fun i j h=>by
  by_contra hne
  exact hMax.1 (a i) (haS i) (b j) (hbS j) (c i) (hcS i) ⟨hab i j hne,h.symm ▸ hbc j,(hac i).symm⟩
 have hab_disj : Disjoint (Finset.univ.image a) (Finset.univ.image b):=by
  rw [Finset.disjoint_left];intro x h1 h2
  rcases mem_image.mp h1 with ⟨i,_,rfl⟩
  rcases mem_image.mp h2 with ⟨j,_,heq⟩
  by_cases hij : i=j
  ·subst hij
   have hk : ∃ k : Fin 4,k≠i:=by fin_cases i<;>decide
   rcases hk with ⟨k,hki⟩
   exact hno_bb i k (heq ▸ hab i k hki.symm)
  ·exact G.loopless.irrefl (a i) (heq ▸ hab i j hij)
 have hac_disj : Disjoint (Finset.univ.image a) (Finset.univ.image c):=by
  rw [Finset.disjoint_left];intro x h1 h2
  rcases mem_image.mp h1 with ⟨i,_,rfl⟩
  rcases mem_image.mp h2 with ⟨j,_,heq⟩
  exact hno_aa j i (heq ▸ hac j)
 have hbc_disj : Disjoint (Finset.univ.image b) (Finset.univ.image c):=by
  rw [Finset.disjoint_left];intro x h1 h2
  rcases mem_image.mp h1 with ⟨i,_,rfl⟩
  rcases mem_image.mp h2 with ⟨j,_,heq⟩
  exact hno_bb j i (heq ▸ hbc j)
 rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac_disj,hbc_disj⟩),
   card_union_of_disjoint hab_disj,
   Finset.card_image_of_injective _ hinj_a,
   Finset.card_image_of_injective _ hinj_b,
   Finset.card_image_of_injective _ hinj_c,
   Finset.card_univ,Fintype.card_fin]
theorem no_induced_cube {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (a b : Fin 4→ V) (haS : ∀ i,a i∈S) (hbS : ∀ i,b i∈S)
  (hab : ∀ i j : Fin 4,i≠j→ G.Adj (a i) (b j))
  (hnab : ∀ i : Fin 4,¬ G.Adj (a i) (b i)) : False:=by
 have hne_ab : ∀ i : Fin 4,a i≠b i:=fun i heq=>by
  have hk : ∃ k : Fin 4,k≠i:=by fin_cases i<;>decide
  rcases hk with ⟨k,hki⟩
  have h1 : G.Adj (a i) (b k):=hab i k hki.symm
  have h2 : G.Adj (b i) (b k):=heq ▸ h1
  have hl : ∃ l : Fin 4,l≠i∧l≠k:=by fin_cases i<;>fin_cases k<;>decide
  rcases hl with ⟨l,hli,hlk⟩
  exact hMax.1 (b i) (hbS i) (b k) (hbS k) (a l) (haS l) ⟨h2,(hab l k hlk).symm,hab l i hli⟩
 have hc_ex : ∀ i : Fin 4,∃ x∈S,G.Adj (a i) x∧G.Adj (b i) x:=fun i =>
  hMax.2 (a i) (haS i) (b i) (hbS i) (hne_ab i) (hnab i)
 let c0 : Fin 4→ V:=fun i=>(hc_ex i).choose
 have hc0S : ∀ i,c0 i∈S:=fun i=>(hc_ex i).choose_spec.1
 have hac0 : ∀ i,G.Adj (a i) (c0 i):=fun i=>(hc_ex i).choose_spec.2.1
 have hbc0 : ∀ i,G.Adj (b i) (c0 i):=fun i=>(hc_ex i).choose_spec.2.2
 let A12_0 : Finset V:=(Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c0)
 have hcard0 : 3*4≤A12_0.card:=by
  rw [cube_card12 G S hMax a b c0 haS hbS hc0S hab hnab hac0 hbc0]
 have hA0_deg : ∀ x∈A12_0,(1 / 3 : ℝ) < ∑ v∈S,if G.Adj x v then w v else 0:=by
  intro x hx;simp only [A12_0,mem_union,mem_image,mem_univ,true_and] at hx
  rcases hx with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  ·exact hdeg (a i) (haS i)
  ·exact hdeg (b i) (hbS i)
  ·exact hdeg (c0 i) (hc0S i)
 rcases exists_vertex_many_nbrs G S A12_0 4 (by omega) hcard0 w hw_nn hw_sum hA0_deg with ⟨t,htS,ht5⟩
 rcases cube_five_nbr_structure G S hMax a b c0 haS hbS hc0S hab hnab hac0 hbc0 t htS A12_0 rfl ht5
  with ⟨i0,hta,htb,htc⟩
 let c1 : Fin 4→ V:=Function.update c0 i0 t
 have hc1S : ∀ i,c1 i∈S:=fun i=>by
  dsimp only [c1];by_cases h : i=i0;subst h;simp [htS];simp [h,hc0S i]
 have hac1 : ∀ i,G.Adj (a i) (c1 i):=fun i=>by
  dsimp only [c1];by_cases h : i=i0;subst h;simp [hta.symm];simp [h,hac0 i]
 have hbc1 : ∀ i,G.Adj (b i) (c1 i):=fun i=>by
  dsimp only [c1];by_cases h : i=i0;subst h;simp [htb.symm];simp [h,hbc0 i]
 have hc1_star : ∀ j : Fin 4,j≠i0→ G.Adj (c1 i0) (c1 j):=fun j hji=>by
  dsimp only [c1];simp [hji];exact htc j hji
 let I3 : Finset (Fin 4):=Finset.univ.erase i0
 let A9 : Finset V:=(I3.image a) ∪ (I3.image b) ∪ (I3.image c1)
 have hcard9 : 3*3≤A9.card:=by
  have h12:=cube_card12 G S hMax a b c1 haS hbS hc1S hab hnab hac1 hbc1
  have hsub : (Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c1) ⊆
    A9 ∪ {a i0,b i0,c1 i0}:=by
   intro x hx
   simp only [mem_union,mem_image,mem_univ,true_and,mem_insert,
    mem_singleton,A9,I3,mem_erase] at hx ⊢
   rcases hx with (⟨j,rfl⟩ | ⟨j,rfl⟩) | ⟨j,rfl⟩
   ·by_cases h : j=i0;subst h;right;left;rfl;left;left;left;exact ⟨j,⟨h,trivial⟩,rfl⟩
   ·by_cases h : j=i0;subst h;right;right;left;rfl;left;left;right;exact ⟨j,⟨h,trivial⟩,rfl⟩
   ·by_cases h : j=i0;subst h;right;right;right;rfl;left;right;exact ⟨j,⟨h,trivial⟩,rfl⟩
  have hle:=le_trans (card_le_card hsub) (Finset.card_union_le _ _)
  have h3 : ({a i0,b i0,c1 i0} : Finset V).card≤3 :=
   le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  omega
 have hA9_deg : ∀ x∈A9,(1 / 3 : ℝ) < ∑ v∈S,if G.Adj x v then w v else 0:=by
  intro x hx;simp only [A9,mem_union,mem_image] at hx
  rcases hx with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩
  ·exact hdeg (a i) (haS i)
  ·exact hdeg (b i) (hbS i)
  ·exact hdeg (c1 i) (hc1S i)
 rcases exists_vertex_many_nbrs G S A9 3 (by omega) hcard9 w hw_nn hw_sum hA9_deg with ⟨s,hsS,hs4⟩
 have hhit_a9 : ∃ i∈I3,G.Adj s (a i):=by
  by_contra hno;push Not at hno
  have hsub : A9.filter (G.Adj s)⊆I3.biUnion fun i=>({b i,c1 i} : Finset V).filter (G.Adj s):=by
   intro x hx;rcases mem_filter.mp hx with ⟨hxA,hsx⟩
   simp only [A9,mem_union,mem_image] at hxA
   rcases hxA with (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩
   ·exact (hno i hi hsx).elim
   ·exact Finset.mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨by simp,hsx⟩⟩
   ·exact Finset.mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨by simp,hsx⟩⟩
  have hle:=le_trans (card_le_card hsub) Finset.card_biUnion_le
  have h1 : ∀ i∈I3,(({b i,c1 i} : Finset V).filter (G.Adj s)).card≤1:=fun i _=>by
   by_cases hb : G.Adj s (b i)
   ·have hnc : ¬ G.Adj s (c1 i):=fun hc=>hMax.1 s hsS (b i) (hbS i) (c1 i) (hc1S i) ⟨hb,hbc1 i,hc.symm⟩
    have hsub1 : ({b i,c1 i} : Finset V).filter (G.Adj s)⊆{b i}:=fun x hx=>by
     simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;rfl;exact (hnc hx.2).elim
    exact le_trans (card_le_card hsub1) (by simp)
   ·have hsub1 : ({b i,c1 i} : Finset V).filter (G.Adj s)⊆{c1 i}:=fun x hx=>by
     simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;exact (hb hx.2).elim;rfl
    exact le_trans (card_le_card hsub1) (by simp)
  have hsum3 : (∑ i∈I3,(({b i,c1 i} : Finset V).filter (G.Adj s)).card)≤3:=by
   calc _≤∑ _i∈I3,1:=sum_le_sum h1
    _ = 3:=by simp [I3,Finset.card_erase_of_mem (mem_univ i0)]
  omega
 have hhit_b9 : ∃ j∈I3,G.Adj s (b j):=by
  by_contra hno;push Not at hno
  have hsub : A9.filter (G.Adj s)⊆I3.biUnion fun i=>({a i,c1 i} : Finset V).filter (G.Adj s):=by
   intro x hx;rcases mem_filter.mp hx with ⟨hxA,hsx⟩
   simp only [A9,mem_union,mem_image] at hxA
   rcases hxA with (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩
   ·exact Finset.mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨by simp,hsx⟩⟩
   ·exact (hno i hi hsx).elim
   ·exact Finset.mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨by simp,hsx⟩⟩
  have hle:=le_trans (card_le_card hsub) Finset.card_biUnion_le
  have h1 : ∀ i∈I3,(({a i,c1 i} : Finset V).filter (G.Adj s)).card≤1:=fun i _=>by
   by_cases ha : G.Adj s (a i)
   ·have hnc : ¬ G.Adj s (c1 i):=fun hc=>hMax.1 s hsS (a i) (haS i) (c1 i) (hc1S i) ⟨ha,hac1 i,hc.symm⟩
    have hsub1 : ({a i,c1 i} : Finset V).filter (G.Adj s)⊆{a i}:=fun x hx=>by
     simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;rfl;exact (hnc hx.2).elim
    exact le_trans (card_le_card hsub1) (by simp)
   ·have hsub1 : ({a i,c1 i} : Finset V).filter (G.Adj s)⊆{c1 i}:=fun x hx=>by
     simp only [mem_filter,mem_insert,mem_singleton] at hx ⊢
     rcases hx.1 with rfl | rfl;exact (ha hx.2).elim;rfl
    exact le_trans (card_le_card hsub1) (by simp)
  have hsum3 : (∑ i∈I3,(({a i,c1 i} : Finset V).filter (G.Adj s)).card)≤3:=by
   calc _≤∑ _i∈I3,1:=sum_le_sum h1
    _ = 3:=by simp [I3,Finset.card_erase_of_mem (mem_univ i0)]
  omega
 rcases hhit_a9 with ⟨i1,hi1,hsa⟩
 rcases hhit_b9 with ⟨j1,_,hsb⟩
 have hij1 : j1=i1:=by
  by_contra hne;exact hMax.1 s hsS (a i1) (haS i1) (b j1) (hbS j1) ⟨hsa,hab i1 j1 (Ne.symm hne),hsb.symm⟩
 rw [hij1] at hsb
 have hi1_ne : i1≠i0:=(mem_erase.mp hi1).1
 have hsub4 : A9.filter (G.Adj s)⊆{a i1,b i1} ∪ ((I3.erase i1).image c1):=by
  intro x hx;rcases mem_filter.mp hx with ⟨hxA,hsx⟩
  simp only [A9,mem_union,mem_image] at hxA
  rcases hxA with (⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,hj,rfl⟩
  ·by_cases h : j=i1
   ·subst h;simp
   ·exfalso;exact hMax.1 s hsS (a j) (haS j) (b i1) (hbS i1) ⟨hsx,hab j i1 h,hsb.symm⟩
  ·by_cases h : j=i1
   ·subst h;simp
   ·exfalso;exact hMax.1 s hsS (a i1) (haS i1) (b j) (hbS j) ⟨hsa,hab i1 j (Ne.symm h),hsx.symm⟩
  ·by_cases h : j=i1
   ·rw [h] at hsx;exfalso;exact hMax.1 s hsS (a i1) (haS i1) (c1 i1) (hc1S i1) ⟨hsa,hac1 i1,hsx.symm⟩
   ·exact mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨h,hj⟩,rfl⟩)
 have hcard_rhs4 : ({a i1,b i1} ∪ ((I3.erase i1).image c1)).card≤4:=by
  calc ({a i1,b i1} ∪ ((I3.erase i1).image c1)).card
    ≤ ({a i1,b i1} : Finset V).card+((I3.erase i1).image c1).card:=Finset.card_union_le _ _
   _≤2+(I3.erase i1).card:=Nat.add_le_add Finset.card_le_two Finset.card_image_le
   _ = 4:=by
     rw [Finset.card_erase_of_mem hi1]
     simp [I3,Finset.card_erase_of_mem (mem_univ i0)]
 have heq4 : A9.filter (G.Adj s)={a i1,b i1} ∪ ((I3.erase i1).image c1) :=
  Finset.eq_of_subset_of_card_le hsub4 (by omega)
 have hsc : ∀ j : Fin 4,j≠i0→ j≠i1→ G.Adj s (c1 j):=fun j hj0 hj1=>by
  have hmem : c1 j∈A9.filter (G.Adj s):=by
   rw [heq4]
   exact mem_union_right _
    (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj1,mem_erase.mpr ⟨hj0,mem_univ _⟩⟩,rfl⟩)
  exact (mem_filter.mp hmem).2
 let c2 : Fin 4→ V:=Function.update c1 i1 s
 have hc2S : ∀ i,c2 i∈S:=fun i=>by
  dsimp only [c2];by_cases h : i=i1
  ·subst h;simp [hsS]
  ·simp [h,hc1S i]
 have hac2 : ∀ i,G.Adj (a i) (c2 i):=fun i=>by
  dsimp only [c2];by_cases h : i=i1
  ·subst h;simp [hsa.symm]
  ·simp [h,hac1 i]
 have hbc2 : ∀ i,G.Adj (b i) (c2 i):=fun i=>by
  dsimp only [c2];by_cases h : i=i1
  ·subst h;simp [hsb.symm]
  ·simp [h,hbc1 i]
 have hc2_c4 : ∀ j : Fin 4,j≠i0→ j≠i1→ G.Adj (c2 i0) (c2 j)∧G.Adj (c2 i1) (c2 j):=fun j hj0 hj1=>by
  dsimp only [c2]
  rw [Function.update_of_ne hi1_ne.symm,Function.update_of_ne hj1,Function.update_self]
  exact ⟨hc1_star j hj0,hsc j hj0 hj1⟩
 let A12_2 : Finset V:=(Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c2)
 have hcard2 : 3*4≤A12_2.card:=by
  rw [cube_card12 G S hMax a b c2 haS hbS hc2S hab hnab hac2 hbc2]
 have hA2_deg : ∀ x∈A12_2,(1 / 3 : ℝ) < ∑ v∈S,if G.Adj x v then w v else 0:=by
  intro x hx;simp only [A12_2,mem_union,mem_image,mem_univ,true_and] at hx
  rcases hx with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  ·exact hdeg (a i) (haS i)
  ·exact hdeg (b i) (hbS i)
  ·exact hdeg (c2 i) (hc2S i)
 rcases exists_vertex_many_nbrs G S A12_2 4 (by omega) hcard2 w hw_nn hw_sum hA2_deg with ⟨u,huS,hu5⟩
 rcases cube_five_nbr_structure G S hMax a b c2 haS hbS hc2S hab hnab hac2 hbc2 u huS A12_2 rfl hu5
  with ⟨i2,_,_,huc⟩
 have hpair : ∃ p q : Fin 4,p≠i2∧q≠i2∧(p=i0∨p=i1)∧q≠i0∧q≠i1:=by
  fin_cases i0<;>fin_cases i1<;>fin_cases i2
  all_goals first | exact absurd rfl hi1_ne | decide
 rcases hpair with ⟨p,q,hpi2,hqi2,hp01,hq0,hq1⟩
 have hpq : G.Adj (c2 p) (c2 q):=by
  rcases hp01 with rfl | rfl
  ·exact (hc2_c4 q hq0 hq1).1
  ·exact (hc2_c4 q hq0 hq1).2
 exact hMax.1 u huS (c2 p) (hc2S p) (c2 q) (hc2S q) ⟨huc p hpi2,hpq,(huc q hqi2).symm⟩
theorem exists_small_empty_common_nbr {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (I : Finset V) (hIsub : I⊆S)
  (hno : ∀ v∈S,∃ x∈I,¬ G.Adj v x) :
  ∃ T⊆I,T.card≤3∧∀ v∈S,∃ x∈T,¬ G.Adj v x:=by
 let fam : Finset (Finset V):=I.powerset.filter fun T=>∀ v∈S,∃ x∈T,¬ G.Adj v x
 have hfam_ne : fam.Nonempty:=⟨I,mem_filter.mpr ⟨Finset.mem_powerset_self I,hno⟩⟩
 rcases Finset.exists_min_image fam Finset.card hfam_ne with ⟨T,hTfam,hTmin⟩
 have hTsub : T⊆I:=mem_powerset.mp (mem_filter.mp hTfam).1
 have hTno : ∀ v∈S,∃ x∈T,¬ G.Adj v x:=(mem_filter.mp hTfam).2
 refine ⟨T,hTsub,?_,hTno⟩
 by_contra hgt
 have h4 : 4≤T.card:=by omega
 rcases Finset.exists_subset_card_eq h4 with ⟨T4,hT4sub,hT4card⟩
 have heq4 : Fintype.card T4=4:=by rw [Fintype.card_coe,hT4card]
 let e : Fin 4 ≃ T4:=(Fintype.equivFinOfCardEq heq4).symm
 let a : Fin 4→ V:=fun i=>(e i).1
 have haT : ∀ i : Fin 4,a i∈T:=fun i=>hT4sub (e i).2
 have haS : ∀ i : Fin 4,a i∈S:=fun i=>hIsub (hTsub (haT i))
 have ha_inj : Function.Injective a:=fun i j h=>e.injective (Subtype.ext h)
 have hb_ex : ∀ i : Fin 4,∃ y∈S,∀ x∈T.erase (a i),G.Adj y x:=fun i=>by
  by_contra hno_i;push Not at hno_i
  have hmem : T.erase (a i)∈fam :=
   mem_filter.mpr ⟨mem_powerset.mpr ((Finset.erase_subset _ _).trans hTsub),hno_i⟩
  have hle:=hTmin _ hmem
  have hlt:=card_erase_lt_of_mem (haT i)
  omega
 let b : Fin 4→ V:=fun i=>(hb_ex i).choose
 have hbS : ∀ i : Fin 4,b i∈S:=fun i=>(hb_ex i).choose_spec.1
 have hab : ∀ i j : Fin 4,i≠j→ G.Adj (a i) (b j):=fun i j hij =>
  ((hb_ex j).choose_spec.2 (a i) (mem_erase.mpr ⟨fun h=>hij (ha_inj h),haT i⟩)).symm
 have hnab : ∀ i : Fin 4,¬ G.Adj (a i) (b i):=fun i hadj=>by
  rcases hTno (b i) (hbS i) with ⟨x,hxT,hnbx⟩
  by_cases hxa : x=a i
  ·exact hnbx (hxa ▸ hadj.symm)
  ·exact hnbx ((hb_ex i).choose_spec.2 x (mem_erase.mpr ⟨hxa,hxT⟩))
 exact no_induced_cube G S hMax w hw_nn hw_sum hdeg a b haS hbS hab hnab
theorem stable_weight_le_deg {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S)
  (w : V→ ℝ) (δ : ℝ) (hδ : (1 / 3 : ℝ) < δ)
  (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hreg : ∀ v∈S,(∑ u∈S,if G.Adj v u then w u else 0)=δ)
  (I : Finset V) (hIsub : I⊆S) (hIind : ∀ a∈I,∀ b∈I,¬ G.Adj a b) :
  (∑ v∈I,w v)≤δ:=by
 let indFam : Finset (Finset V):=S.powerset.filter fun J=>∀ a∈J,∀ b∈J,¬ G.Adj a b
 have hind_ne : indFam.Nonempty:=⟨I,mem_filter.mpr ⟨mem_powerset.mpr hIsub,hIind⟩⟩
 rcases Finset.exists_max_image indFam (fun J=>∑ v∈J,w v) hind_ne with ⟨M,hMfam,hMmax⟩
 have hMsub : M⊆S:=mem_powerset.mp (mem_filter.mp hMfam).1
 have hMind : ∀ a∈M,∀ b∈M,¬ G.Adj a b:=(mem_filter.mp hMfam).2
 have hIM : (∑ v∈I,w v)≤∑ v∈M,w v :=
  hMmax I (mem_filter.mpr ⟨mem_powerset.mpr hIsub,hIind⟩)
 suffices hMle : (∑ v∈M,w v)≤δ from le_trans hIM hMle
 by_cases hdom : ∃ v∈S,∀ x∈M,G.Adj v x
 ·rcases hdom with ⟨v,hvS,hvdom⟩
  rw [← hreg v hvS,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
   (fun x hx=>mem_filter.mpr ⟨hMsub hx,hvdom x hx⟩)
   (fun x hx _=>hw_nn x (mem_filter.mp hx).1)
 push Not at hdom
 have hdeg_gt : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0:=fun v hv=>by
  rw [hreg v hv];exact hδ
 rcases exists_small_empty_common_nbr G S hMax w hw_nn hw_sum hdeg_gt M hMsub hdom
  with ⟨T,hTsub,hTcard,hTno⟩
 have hTne : T.Nonempty:=by
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hSne : S.Nonempty:=by
   by_contra hSe;rw [not_nonempty_iff_eq_empty] at hSe
   rw [hSe,sum_empty] at hw_sum;norm_num at hw_sum
  rcases hSne with ⟨s0,hs0⟩
  rcases hTno s0 hs0 with ⟨x,hxT,_⟩
  rw [hemp] at hxT;exact notMem_empty _ hxT
 have hTc_pos : 1≤T.card:=Finset.card_pos.mpr hTne
 have hcases : T.card=1∨T.card=2∨T.card=3:=by omega
 rcases hcases with hc1 | hc2 | hc3
 ·rcases card_eq_one.mp hc1 with ⟨a,rfl⟩
  have haS : a∈S:=hMsub (hTsub (mem_singleton_self a))
  have hzero : (∑ u∈S,if G.Adj a u then w u else 0)=0:=by
   refine sum_eq_zero fun u huS=>?_
   rcases hTno u huS with ⟨x,hx,hna⟩
   rw [mem_singleton.mp hx] at hna
   rw [if_neg (fun h=>hna h.symm)]
  rw [hreg a haS] at hzero;linarith
 ·rcases card_eq_two.mp hc2 with ⟨a,b,hab,rfl⟩
  have haM : a∈M:=hTsub (by simp);have hbM : b∈M:=hTsub (by simp)
  have haS : a∈S:=hMsub haM;have hbS : b∈S:=hMsub hbM
  let Na:=S.filter (G.Adj a)
  let Nb:=S.filter (G.Adj b)
  have hd1 : Disjoint Na Nb:=by
   rw [Finset.disjoint_left];intro u h1 h2
   rcases hTno u (mem_filter.mp h1).1 with ⟨x,hx,hnu⟩
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   ·exact hnu (mem_filter.mp h1).2.symm
   ·exact hnu (mem_filter.mp h2).2.symm
  have hd2 : Disjoint M (Na ∪ Nb):=by
   rw [Finset.disjoint_left];intro u huM huN
   rcases mem_union.mp huN with h1 | h2
   ·exact hMind a haM u huM (mem_filter.mp h1).2
   ·exact hMind b hbM u huM (mem_filter.mp h2).2
  have hsub : M ∪ (Na ∪ Nb)⊆S :=
   Finset.union_subset hMsub (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum_le : (∑ v∈M,w v)+(∑ v∈Na,w v)+(∑ v∈Nb,w v)≤1:=by
   rw [← hw_sum]
   calc
    (∑ v∈M,w v)+(∑ v∈Na,w v)+(∑ v∈Nb,w v)
     = (∑ v∈M,w v)+((∑ v∈Na,w v)+(∑ v∈Nb,w v)):=by ring
    _ = ∑ v∈M ∪ (Na ∪ Nb),w v:=by
      rw [← sum_union hd1,← sum_union hd2]
    _≤∑ v∈S,w v:=sum_le_sum_of_subset_of_nonneg hsub fun v hv _=>hw_nn v hv
  have hNa : (∑ v∈Na,w v)=δ:=by rw [← hreg a haS,← sum_filter]
  have hNb : (∑ v∈Nb,w v)=δ:=by rw [← hreg b hbS,← sum_filter]
  linarith
 ·rcases Finset.card_eq_three.mp hc3 with ⟨a,b,c,hab,hac,hbc,rfl⟩
  have haM : a∈M:=hTsub (by simp);have hbM : b∈M:=hTsub (by simp);have hcM : c∈M:=hTsub (by simp)
  have haS : a∈S:=hMsub haM;have hbS : b∈S:=hMsub hbM;have hcS : c∈S:=hMsub hcM
  let S' : Finset V:=S.filter fun u=>(G.Adj a u∧G.Adj b u)∨(G.Adj a u∧G.Adj c u)∨(G.Adj b u∧G.Adj c u)
  have hS'ind : ∀ x∈S',∀ y∈S',¬ G.Adj x y:=by
   intro x hx y hy hxy
   rcases mem_filter.mp hx with ⟨hxS,hx2⟩
   rcases mem_filter.mp hy with ⟨hyS,hy2⟩
   rcases hx2 with ⟨hax,hbx⟩ | ⟨hax,hcx⟩ | ⟨hbx,hcx⟩ <;>
   rcases hy2 with ⟨hay,hby⟩ | ⟨hay,hcy⟩ | ⟨hby,hcy⟩
   ·exact hMax.1 a haS x hxS y hyS ⟨hax,hxy,hay.symm⟩
   ·exact hMax.1 a haS x hxS y hyS ⟨hax,hxy,hay.symm⟩
   ·exact hMax.1 b hbS x hxS y hyS ⟨hbx,hxy,hby.symm⟩
   ·exact hMax.1 a haS x hxS y hyS ⟨hax,hxy,hay.symm⟩
   ·exact hMax.1 a haS x hxS y hyS ⟨hax,hxy,hay.symm⟩
   ·exact hMax.1 c hcS x hxS y hyS ⟨hcx,hxy,hcy.symm⟩
   ·exact hMax.1 b hbS x hxS y hyS ⟨hbx,hxy,hby.symm⟩
   ·exact hMax.1 c hcS x hxS y hyS ⟨hcx,hxy,hcy.symm⟩
   ·exact hMax.1 b hbS x hxS y hyS ⟨hbx,hxy,hby.symm⟩
  have hS'le : (∑ v∈S',w v)≤∑ v∈M,w v :=
   hMmax S' (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hS'ind⟩)
  have hpt : ∀ u∈S,
    (if G.Adj a u then w u else 0)+(if G.Adj b u then w u else 0)+(if G.Adj c u then w u else 0) +
    (if u∈M then w u else 0)≤w u+(if u∈S' then w u else 0):=by
   intro u huS
   have hwu:=hw_nn u huS
   have hnot3 : ¬ (G.Adj a u∧G.Adj b u∧G.Adj c u):=fun ⟨h1,h2,h3⟩=>by
    rcases hTno u huS with ⟨x,hx,hnu⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    ·exact hnu h1.symm
    ·exact hnu h2.symm
    ·exact hnu h3.symm
   by_cases huM : u∈M
   ·rw [if_pos huM,if_neg (hMind a haM u huM),if_neg (hMind b hbM u huM),if_neg (hMind c hcM u huM)]
    split_ifs<;>linarith
   ·rw [if_neg huM]
    by_cases ha : G.Adj a u<;>by_cases hb : G.Adj b u<;>by_cases hc : G.Adj c u
    ·exact (hnot3 ⟨ha,hb,hc⟩).elim
    ·have hm : u∈S':=mem_filter.mpr ⟨huS,Or.inl ⟨ha,hb⟩⟩
     rw [if_pos ha,if_pos hb,if_neg hc,if_pos hm];linarith
    ·have hm : u∈S':=mem_filter.mpr ⟨huS,Or.inr (Or.inl ⟨ha,hc⟩)⟩
     rw [if_pos ha,if_neg hb,if_pos hc,if_pos hm];linarith
    ·rw [if_pos ha,if_neg hb,if_neg hc];split_ifs<;>linarith
    ·have hm : u∈S':=mem_filter.mpr ⟨huS,Or.inr (Or.inr ⟨hb,hc⟩)⟩
     rw [if_neg ha,if_pos hb,if_pos hc,if_pos hm];linarith
    ·rw [if_neg ha,if_pos hb,if_neg hc];split_ifs<;>linarith
    ·rw [if_neg ha,if_neg hb,if_pos hc];split_ifs<;>linarith
    ·rw [if_neg ha,if_neg hb,if_neg hc];split_ifs<;>linarith
  have hsum_pt:=sum_le_sum hpt
  simp only [sum_add_distrib,hreg a haS,hreg b hbS,hreg c hcS,hw_sum] at hsum_pt
  have hMsum : (∑ u∈S,if u∈M then w u else 0)=∑ u∈M,w u:=by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hMsub]
  have hS'sum : (∑ u∈S,if u∈S' then w u else 0)=∑ u∈S',w u:=by
   rw [← sum_filter,filter_mem_eq_inter,
     inter_eq_right.mpr (filter_subset _ _)]
  rw [hMsum,hS'sum] at hsum_pt
  linarith
end OMA.R3H2.BT_M2_M3_CubeStable
namespace OMA.R3H2.BT_M10_RegularOrZero
open scoped BigOperators
open Finset SimpleGraph
noncomputable section
private lemma continuous_inf'_fun {X ι : Type*} [TopologicalSpace X]
  (s : Finset ι) (hs : s.Nonempty) (F : ι→ X→ ℝ) (hF : ∀ i∈s,Continuous (F i)) :
  Continuous (fun x=>s.inf' hs (fun i=>F i x)):=by
 classical
 induction s using Finset.induction with
 | empty=>exact (Finset.not_nonempty_empty hs).elim
 | @insert a t ha ih =>
  by_cases ht : t.Nonempty
  ·have hEq : (fun x=>(insert a t).inf' hs (fun i=>F i x)) =
     fun x=>min (F a x) (t.inf' ht (fun i=>F i x)):=by
    ext x;exact Finset.inf'_insert ht (fun i=>F i x)
   rw [hEq]
   exact (hF a (mem_insert_self a t)).min
    (ih ht fun i hi=>hF i (mem_insert_of_mem hi))
  ·have ht_emp : t=∅:=not_nonempty_iff_eq_empty.mp ht
   subst ht_emp
   have hEq : (fun x=>(insert a (∅ : Finset ι)).inf' hs (fun i=>F i x))=F a:=by
    ext x;simp
   rw [hEq]
   exact hF a (mem_singleton_self a)
theorem exists_zero_or_regular_weight {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hS : S.Nonempty)
  (w0 : V→ ℝ) (hw0_nn : ∀ v∈S,0≤w0 v) (hw0_sum : (∑ v∈S,w0 v)=1)
  (d0 : ℝ) (hd0 : ∀ v∈S,d0 < ∑ u∈S,if G.Adj v u then w0 u else 0) :
  (∃ w : V→ ℝ,(∀ v∈S,0≤w v)∧(∑ v∈S,w v)=1 ∧
   (∀ v∈S,d0 < ∑ u∈S,if G.Adj v u then w u else 0) ∧
   (∃ x∈S,w x=0)) ∨
  (∃ (w : V→ ℝ) (δ : ℝ),d0 < δ ∧
   (∀ v∈S,0 < w v)∧(∑ v∈S,w v)=1 ∧
   (∀ v∈S,(∑ u∈S,if G.Adj v u then w u else 0)=δ)):=by
 classical
 let T:={v : V // v∈S}
 have hTne : Nonempty T:=⟨⟨hS.choose,hS.choose_spec⟩⟩
 have hTun : (Finset.univ : Finset T).Nonempty:=Finset.univ_nonempty
 let adjW : T→ T→ ℝ:=fun a b=>if G.Adj a.1 b.1 then 1 else 0
 let degT : (T→ ℝ)→ T→ ℝ:=fun w a=>∑ b : T,adjW a b*w b
 have hdegT_eq : ∀ (w : T→ ℝ) (a : T),
   degT w a=∑ b : T,if G.Adj a.1 b.1 then w b else 0:=fun w a=>by
  dsimp only [degT,adjW]
  refine sum_congr rfl fun b _=>by split_ifs<;>ring
 have hdegT_symm : ∀ (u w : T→ ℝ),
   (∑ a : T,u a*degT w a)=∑ a : T,w a*degT u a:=fun u w=>by
  dsimp only [degT]
  calc
   (∑ a : T,u a*∑ b : T,adjW a b*w b)
    = ∑ a : T,∑ b : T,u a*adjW a b*w b:=by
     refine sum_congr rfl fun a _=>?_
     rw [Finset.mul_sum];refine sum_congr rfl fun b _=>by ring
   _ = ∑ b : T,∑ a : T,u a*adjW a b*w b:=Finset.sum_comm
   _ = ∑ b : T,w b*∑ a : T,adjW b a*u a:=by
     refine sum_congr rfl fun b _=>?_
     rw [Finset.mul_sum];refine sum_congr rfl fun a _=>?_
     have hsym : adjW a b=adjW b a:=by
      dsimp only [adjW]
      by_cases h : G.Adj a.1 b.1
      ·rw [if_pos h,if_pos h.symm]
      ·rw [if_neg h,if_neg (fun h'=>h h'.symm)]
     rw [hsym];ring
 let Δ : Set (T→ ℝ):={w | (∀ a : T,0≤w a)∧(∑ a : T,w a)=1}
 let w0T : T→ ℝ:=fun a=>w0 a.1
 have hw0T_mem : w0T∈Δ:=by
  refine ⟨fun a=>hw0_nn a.1 a.2,?_⟩
  exact (Finset.sum_coe_sort S w0).trans hw0_sum
 have hΔ_ne : Δ.Nonempty:=⟨w0T,hw0T_mem⟩
 have hΔ_conv : Convex ℝ Δ:=by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i=>by dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];nlinarith [hx.1 i,hy.1 i],?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,hx.2,hy.2]
  linarith
 have hΔ_compact : IsCompact Δ:=by
  have hbox : IsCompact (Set.pi Set.univ fun _ : T=>Set.Icc (0 : ℝ) 1) :=
   isCompact_univ_pi fun _=>isCompact_Icc
  have hsub : Δ⊆Set.pi Set.univ fun _ : T=>Set.Icc (0 : ℝ) 1:=by
   intro w hw a _
   refine ⟨hw.1 a,?_⟩
   calc w a≤∑ b : T,w b:=single_le_sum (fun b _=>hw.1 b) (mem_univ a)
    _ = 1:=hw.2
  have hcl : IsClosed Δ:=by
   have h1 : IsClosed {w : T→ ℝ | ∀ a : T,0≤w a}:=by
    have hEq : {w : T→ ℝ | ∀ a : T,0≤w a}=⋂ a : T,{w : T→ ℝ | 0≤w a}:=by
     ext w;simp
    rw [hEq]
    exact isClosed_iInter fun a=>isClosed_le continuous_const (continuous_apply a)
   have h2 : IsClosed {w : T→ ℝ | (∑ a : T,w a)=1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun a _=>continuous_apply a) continuous_const
   exact h1.inter h2
  exact hbox.of_isClosed_subset hcl hsub
 let minDeg : (T→ ℝ)→ ℝ:=fun w=>Finset.univ.inf' hTun (fun a : T=>degT w a)
 have hminDeg_cont : Continuous minDeg :=
  continuous_inf'_fun Finset.univ hTun (fun a w=>degT w a) fun a _ =>
   continuous_finsetSum Finset.univ fun b _=>continuous_const.mul (continuous_apply b)
 rcases hΔ_compact.exists_isMaxOn hΔ_ne hminDeg_cont.continuousOn with ⟨wStar,hwStar_mem,hwStar_max⟩
 let δ : ℝ:=minDeg wStar
 have hδ_le : ∀ a : T,δ≤degT wStar a:=fun a =>
  Finset.inf'_le (fun b=>degT wStar b) (mem_univ a)
 have hd0_lt_δ : d0 < δ:=by
  have h1 : d0 < minDeg w0T:=by
   rw [Finset.lt_inf'_iff]
   intro a _
   rw [hdegT_eq]
   have hsum:=Finset.sum_coe_sort S (fun u=>if G.Adj a.1 u then w0 u else 0)
   simpa [w0T] using hsum.symm ▸ hd0 a.1 a.2
  have h2 : minDeg w0T≤δ:=hwStar_max hw0T_mem
  linarith
 have liftW : ∀ w : T→ ℝ,w∈Δ →
   let W : V→ ℝ:=fun v=>if hv : v∈S then w ⟨v,hv⟩ else 0
   (∀ v∈S,0≤W v)∧(∑ v∈S,W v)=1 ∧
   (∀ a : T,(∑ u∈S,if G.Adj a.1 u then W u else 0)=degT w a):=by
  intro w hw W
  refine ⟨fun v hv=>by dsimp only [W];rw [dif_pos hv];exact hw.1 ⟨v,hv⟩,?_,?_⟩
  ·calc (∑ v∈S,W v)=∑ a : T,W a.1:=(Finset.sum_coe_sort S W).symm
    _ = ∑ a : T,w a:=sum_congr rfl fun a _=>by dsimp only [W];rw [dif_pos a.2]
    _ = 1:=hw.2
  ·intro a
   rw [hdegT_eq]
   calc
    (∑ u∈S,if G.Adj a.1 u then W u else 0)
     = ∑ b : T,if G.Adj a.1 b.1 then W b.1 else 0 :=
      (Finset.sum_coe_sort S (fun u=>if G.Adj a.1 u then W u else 0)).symm
    _ = ∑ b : T,if G.Adj a.1 b.1 then w b else 0 :=
      sum_congr rfl fun b _=>by dsimp only [W];rw [dif_pos b.2]
 by_cases hzeroStar : ∃ a : T,wStar a=0
 ·rcases hzeroStar with ⟨a0,ha0⟩
  left
  rcases liftW wStar hwStar_mem with ⟨hWnn,hWsum,hWdeg⟩
  refine ⟨fun v=>if hv : v∈S then wStar ⟨v,hv⟩ else 0,hWnn,hWsum,?_,⟨a0.1,a0.2,?_⟩⟩
  ·intro v hv;rw [hWdeg ⟨v,hv⟩];linarith [hδ_le ⟨v,hv⟩]
  ·simp [a0.2,ha0]
 push Not at hzeroStar
 have hwStar_pos : ∀ a : T,0 < wStar a:=fun a =>
  lt_of_le_of_ne (hwStar_mem.1 a) (Ne.symm (hzeroStar a))
 let s : Set (T→ ℝ):={z | ∀ a : T,δ < z a}
 let t : Set (T→ ℝ):=degT '' Δ
 have hs_conv : Convex ℝ s:=by
  intro x hx y hy a b ha hb hab i
  dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h1 : δ < x i:=hx i
  have h2 : δ < y i:=hy i
  by_cases ha0 : a=0
  ·have hb1 : b=1:=by linarith
   rw [ha0,hb1];linarith
  ·have hap : 0 < a:=lt_of_le_of_ne ha (Ne.symm ha0)
   have h1' : a*δ < a*x i:=mul_lt_mul_of_pos_left h1 hap
   have h2' : b*δ≤b*y i:=mul_le_mul_of_nonneg_left (le_of_lt h2) hb
   linarith [show a*δ+b*δ=δ by rw [← add_mul,hab,one_mul]]
 have hs_open : IsOpen s:=by
  have hEq : s=⋂ a : T,(fun z : T→ ℝ=>z a) ⁻¹' Set.Ioi δ:=by
   ext z;simp [s]
  rw [hEq]
  exact isOpen_iInter_of_finite fun a=>isOpen_Ioi.preimage (continuous_apply a)
 have ht_conv : Convex ℝ t:=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x+b • y,hΔ_conv hx hy ha hb hab,?_⟩
  ext i
  simp only [degT,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _=>by ring
 have hdisj : Disjoint s t:=by
  rw [Set.disjoint_left]
  rintro z hz ⟨w,hw,rfl⟩
  have hlt : δ < minDeg w:=(Finset.lt_inf'_iff hTun).mpr fun a _=>hz a
  have hle : minDeg w≤δ:=hwStar_max hw
  linarith
 rcases geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj with ⟨f,u0,hfs,hft⟩
 let eVec : T→ (T→ ℝ):=fun a b=>if b=a then 1 else 0
 let c : T→ ℝ:=fun a=>-f (eVec a)
 have hf_expand : ∀ z : T→ ℝ,-f z=∑ a : T,c a*z a:=fun z=>by
  have hz : z=∑ a : T,z a • eVec a:=by
   ext b
   simp only [eVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
   rw [sum_ite_eq Finset.univ b z,if_pos (mem_univ b)]
  conv_lhs=>rw [hz]
  rw [map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a _=>by
   rw [map_smul,smul_eq_mul];dsimp only [c];ring
 have hc_nn : ∀ a : T,0≤c a:=by
  intro a
  by_contra hneg
  push Not at hneg
  let z0 : T→ ℝ:=fun _=>δ+1
  let M : ℝ:=(|(-f z0)+u0|+1) / (-c a)
  have hM_pos : 0 < M:=div_pos (by positivity) (by linarith)
  let z : T→ ℝ:=fun b=>z0 b+M*eVec a b
  have hz_mem : z∈s:=fun b=>by
   dsimp only [z,z0,eVec];split_ifs<;>linarith
  have hlt : -u0 < -f z:=by linarith [hfs z hz_mem]
  have hval : -f z=-f z0+M*c a:=by
   have hz_eq : z=z0+M • eVec a:=by
    ext b;simp [z]
   rw [hz_eq,map_add,map_smul,smul_eq_mul];dsimp only [c];ring
  have hMc : M*c a=-(|(-f z0)+u0|+1):=by
   dsimp only [M];field_simp [ne_of_lt hneg]
  have habs : (-f z0)+u0≤|(-f z0)+u0|:=le_abs_self _
  linarith
 have hSc_pos : 0 < ∑ a : T,c a:=by
  have hnn : 0≤∑ a : T,c a:=sum_nonneg fun a _=>hc_nn a
  refine lt_of_le_of_ne hnn fun heq=>?_
  have hc0 : ∀ a : T,c a=0:=fun a =>
   (Finset.sum_eq_zero_iff_of_nonneg fun b _=>hc_nn b).mp heq.symm a (mem_univ a)
  have h1 : -f (fun _=>δ+1)=0:=by
   rw [hf_expand];exact sum_eq_zero fun a _=>by rw [hc0 a,zero_mul]
  have h2 : -f (degT wStar)=0:=by
   rw [hf_expand];exact sum_eq_zero fun a _=>by rw [hc0 a,zero_mul]
  have h3 : f (fun _=>δ+1) < u0:=hfs (fun _=>δ+1) fun _=>by linarith
  have h4 : u0≤f (degT wStar):=hft (degT wStar) ⟨wStar,hwStar_mem,rfl⟩
  linarith
 let Sc : ℝ:=∑ a : T,c a
 let u : T→ ℝ:=fun a=>c a / Sc
 have hu_mem : u∈Δ:=by
  refine ⟨fun a=>div_nonneg (hc_nn a) (le_of_lt hSc_pos),?_⟩
  dsimp only [u];rw [← Finset.sum_div];exact div_self (ne_of_gt hSc_pos)
 have hu0_le : -u0 / Sc≤δ:=by
  by_contra hgt
  push Not at hgt
  set ε:=(-u0 / Sc - δ) / 2 with hε_def
  have hε : 0 < ε:=by rw [hε_def];linarith
  have hlt : -u0 < -f (fun _=>δ+ε):=by
   linarith [hfs (fun _=>δ+ε) fun _=>by linarith]
  have hfe : -f (fun _=>δ+ε)=Sc*(δ+ε):=by
   rw [hf_expand,← Finset.sum_mul]
  have hdiv : -u0 / Sc < δ+ε:=by
   rw [div_lt_iff₀ hSc_pos];linarith
  linarith [hε_def]
 have hu_pairing_le : ∀ w∈Δ,(∑ a : T,w a*degT u a)≤δ:=fun w hw=>by
  rw [← hdegT_symm u w]
  have hle1 : -f (degT w)≤-u0:=by linarith [hft (degT w) ⟨w,hw,rfl⟩]
  have hEq : (∑ a : T,u a*degT w a)=(-f (degT w)) / Sc:=by
   rw [hf_expand,Finset.sum_div]
   refine sum_congr rfl fun a _=>by dsimp only [u];ring
  rw [hEq]
  exact le_trans (div_le_div_of_nonneg_right hle1 (le_of_lt hSc_pos)) hu0_le
 have hdegu_le : ∀ a : T,degT u a≤δ:=fun a=>by
  have he_mem : eVec a∈Δ:=by
   refine ⟨fun b=>by dsimp only [eVec];split_ifs<;>norm_num,?_⟩
   dsimp only [eVec];rw [sum_ite_eq',if_pos (mem_univ a)]
  have h:=hu_pairing_le (eVec a) he_mem
  have hsum : (∑ b : T,eVec a b*degT u b)=degT u a:=by
   have hcon : (∑ b : T,eVec a b*degT u b)=∑ b : T,if b=a then degT u a else 0 :=
    sum_congr rfl fun b _=>by
     dsimp only [eVec];by_cases hba : b=a
     ·subst hba;simp
     ·simp [hba]
   rw [hcon,sum_ite_eq',if_pos (mem_univ a)]
  linarith
 have hdegu_eq : ∀ a : T,degT u a=δ:=by
  have hge : δ≤∑ a : T,wStar a*degT u a:=by
   rw [← hdegT_symm u wStar]
   calc δ=(∑ a : T,u a)*δ:=by rw [hu_mem.2,one_mul]
    _ = ∑ a : T,u a*δ:=Finset.sum_mul ..
    _≤∑ a : T,u a*degT wStar a :=
     sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hδ_le a) (hu_mem.1 a)
  have hsum0 : (∑ a : T,wStar a*(δ - degT u a))=0:=by
   have h1 : (∑ a : T,wStar a*(δ - degT u a)) =
     δ*(∑ a : T,wStar a) - ∑ a : T,wStar a*degT u a:=by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1;refine sum_congr rfl fun a _=>by ring
   have hle : (∑ a : T,wStar a*degT u a)≤δ:=hu_pairing_le wStar hwStar_mem
   rw [h1,hwStar_mem.2,mul_one];linarith
  have hterm_nn : ∀ a∈(Finset.univ : Finset T),0≤wStar a*(δ - degT u a):=fun a _ =>
   mul_nonneg (le_of_lt (hwStar_pos a)) (sub_nonneg.mpr (hdegu_le a))
  intro a
  have h0:=(Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 a (mem_univ a)
  rcases mul_eq_zero.mp h0 with hwa | hdiff
  ·exact absurd hwa (ne_of_gt (hwStar_pos a))
  ·linarith
 rcases liftW u hu_mem with ⟨hUnn,hUsum,hUdeg⟩
 by_cases hzu : ∃ a : T,u a=0
 ·rcases hzu with ⟨a0,ha0⟩
  left
  refine ⟨fun v=>if hv : v∈S then u ⟨v,hv⟩ else 0,hUnn,hUsum,?_,⟨a0.1,a0.2,?_⟩⟩
  ·intro v hv;rw [hUdeg ⟨v,hv⟩,hdegu_eq ⟨v,hv⟩];exact hd0_lt_δ
  ·simp [a0.2,ha0]
 ·push Not at hzu
  right
  refine ⟨fun v=>if hv : v∈S then u ⟨v,hv⟩ else 0,δ,hd0_lt_δ,?_,hUsum,?_⟩
  ·intro v hv
   simp only [hv,↓reduceDIte]
   exact lt_of_le_of_ne (hu_mem.1 ⟨v,hv⟩) (Ne.symm (hzu ⟨v,hv⟩))
  ·intro v hv;rw [hUdeg ⟨v,hv⟩,hdegu_eq ⟨v,hv⟩]
end
end OMA.R3H2.BT_M10_RegularOrZero
namespace OMA.R3H2.BT_M9_GammaFacts
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.VegaHomInterface
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M4_C6Dom
theorem and_no_rainbow_indep (q : ℕ) (I : Finset (Fin (3*q+2)))
  (hI : ∀ u∈I,∀ v∈I,¬ vegaAndAdj q u v) :
  ¬ ((∃ a∈I,vegaInnerCol q a=0) ∧
    (∃ b∈I,vegaInnerCol q b=1) ∧
    (∃ c∈I,vegaInnerCol q c=2)):=by
 rintro ⟨⟨a,haI,ha0⟩,⟨b,hbI,hb1⟩,⟨c,hcI,hc2⟩⟩
 have ha_le : a.1≤q:=by
  unfold vegaInnerCol at ha0;split_ifs at ha0 with h1 h2;exact h1;cases ha0;cases ha0
 have hb_bd : q+1≤b.1∧b.1≤2*q+1:=by
  unfold vegaInnerCol at hb1;split_ifs at hb1 with h1 h2;cases hb1;omega;cases hb1
 have hc_bd : 2*q+2≤c.1∧c.1 < 3*q+2:=by
  have hc2':=c.2
  unfold vegaInnerCol at hc2;split_ifs at hc2 with h1 h2;cases hc2;cases hc2;omega
 have hab : ¬ vegaAndAdj q a b:=hI a haI b hbI
 have hbc : ¬ vegaAndAdj q b c:=hI b hbI c hcI
 have hca : ¬ vegaAndAdj q c a:=hI c hcI a haI
 unfold vegaAndAdj at hab hbc hca
 have h1 : (b.1+(3*q+2) - a.1) % (3*q+2)=b.1 - a.1:=by
  rw [show b.1+(3*q+2) - a.1=(b.1 - a.1)+(3*q+2) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : b.1 - a.1 < 3*q+2)]
 have h2 : (c.1+(3*q+2) - b.1) % (3*q+2)=c.1 - b.1:=by
  rw [show c.1+(3*q+2) - b.1=(c.1 - b.1)+(3*q+2) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : c.1 - b.1 < 3*q+2)]
 have h3 : (a.1+(3*q+2) - c.1) % (3*q+2)=a.1+(3*q+2) - c.1 :=
  Nat.mod_eq_of_lt (by omega : a.1+(3*q+2) - c.1 < 3*q+2)
 rw [h1] at hab;rw [h2] at hbc;rw [h3] at hca
 omega
theorem and_indep_subset_nbr (q : ℕ) (I : Finset (Fin (3*q+2)))
  (hI : ∀ u∈I,∀ v∈I,¬ vegaAndAdj q u v) :
  ∃ v : Fin (3*q+2),∀ u∈I,vegaAndAdj q v u:=by
 let N:=3*q+2
 by_cases hemp : I=∅
 ·subst hemp;exact ⟨⟨0,by omega⟩,fun _ hu=>(notMem_empty _ hu).elim⟩
 have hIne : I.Nonempty:=nonempty_iff_ne_empty.mpr hemp
 let prec : Fin N→ Fin N→ Prop:=fun x y=>0 < (y.1+N - x.1) % N∧(y.1+N - x.1) % N≤q
 have htot : ∀ x∈I,∀ y∈I,x≠y→ prec x y∨prec y x:=by
  intro x hx y hy hxy
  have hna : ¬ vegaAndAdj q x y:=hI x hx y hy
  unfold vegaAndAdj at hna
  have hxlt:=x.2;have hylt:=y.2
  have hne : x.1≠y.1:=fun h=>hxy (Fin.ext h)
  by_cases hle : x.1≤y.1
  ·have h1 : (y.1+N - x.1) % N=y.1 - x.1:=by
    rw [show y.1+N - x.1=(y.1 - x.1)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : y.1 - x.1 < N)]
   have h2 : (x.1+N - y.1) % N=x.1+N - y.1:=Nat.mod_eq_of_lt (by omega : x.1+N - y.1 < N)
   dsimp only [prec];change ¬ (q+1≤(y.1+N - x.1) % N∧(y.1+N - x.1) % N≤2*q+1) at hna
   rw [h1] at hna ⊢;rw [h2];omega
  ·have h1 : (y.1+N - x.1) % N=y.1+N - x.1:=Nat.mod_eq_of_lt (by omega : y.1+N - x.1 < N)
   have h2 : (x.1+N - y.1) % N=x.1 - y.1:=by
    rw [show x.1+N - y.1=(x.1 - y.1)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x.1 - y.1 < N)]
   dsimp only [prec];change ¬ (q+1≤(y.1+N - x.1) % N∧(y.1+N - x.1) % N≤2*q+1) at hna
   rw [h1] at hna ⊢;rw [h2];omega
 have htrans : ∀ x∈I,∀ y∈I,∀ z∈I,prec x y→ prec y z→ prec x z:=by
  intro x hx y hy z hz hxy hyz
  have hna : ¬ vegaAndAdj q x z:=hI x hx z hz
  unfold vegaAndAdj at hna
  set d1:=(y.1+N - x.1) % N
  set d2:=(z.1+N - y.1) % N
  have hxlt:=x.2;have hylt:=y.2;have hzlt:=z.2
  have hsum_mod : (z.1+N - x.1) % N=d1+d2:=by
   have hmod1 : ((y.1+N - x.1)+(z.1+N - y.1)) % N=(d1+d2) % N:=Nat.add_mod _ _ N
   have hmod2 : ((y.1+N - x.1)+(z.1+N - y.1)) % N=(z.1+N - x.1) % N:=by
    rw [show (y.1+N - x.1)+(z.1+N - y.1)=(z.1+N - x.1)+N by omega,Nat.add_mod_right]
   rw [← hmod2,hmod1,Nat.mod_eq_of_lt (by omega : d1+d2 < N)]
  dsimp only [prec] at hxy hyz ⊢
  change ¬ (q+1≤(z.1+N - x.1) % N∧(z.1+N - x.1) % N≤2*q+1) at hna
  rw [hsum_mod] at hna ⊢;omega
 have hirr : ∀ x : Fin N,¬ prec x x:=fun x h=>by
  dsimp only [prec] at h
  have h0 : (x.1+N - x.1) % N=0:=by
   rw [show x.1+N - x.1=N by omega,Nat.mod_self]
  rw [h0] at h;omega
 have hmin : ∃ k∈I,∀ u∈I,u=k∨prec k u:=by
  classical
  rcases Finset.exists_max_image I (fun x=>(I.filter fun y=>prec x y).card) hIne with ⟨k,hkI,hkmax⟩
  refine ⟨k,hkI,fun u huI=>?_⟩
  by_cases huk : u=k
  ·exact Or.inl huk
  ·rcases htot k hkI u huI (Ne.symm huk) with hku | huk'
   ·exact Or.inr hku
   ·exfalso
    have hss : (I.filter fun y=>prec k y) ⊂ (I.filter fun y=>prec u y):=by
     rw [Finset.ssubset_iff_subset_ne]
     refine ⟨fun y hy=>?_,fun heq=>?_⟩
     ·rcases mem_filter.mp hy with ⟨hyI,hky⟩
      exact mem_filter.mpr ⟨hyI,htrans u huI k hkI y hyI huk' hky⟩
     ·have hk_in : k∈I.filter fun y=>prec u y:=mem_filter.mpr ⟨hkI,huk'⟩
      rw [← heq] at hk_in
      exact hirr k (mem_filter.mp hk_in).2
    have hlt:=card_lt_card hss
    have hle:=hkmax u huI
    omega
 rcases hmin with ⟨k,_,hkmin⟩
 let v : Fin N:=⟨(k.1+(2*q+1)) % N,Nat.mod_lt _ (by omega)⟩
 refine ⟨v,fun u huI=>?_⟩
 unfold vegaAndAdj
 have hd : (u.1+N - k.1) % N≤q:=by
  rcases hkmin u huI with rfl | hku
  ·rw [show u.1+N - u.1=N by omega,Nat.mod_self];omega
  ·exact hku.2
 have hklt:=k.2;have hult:=u.2
 have hdiff : (u.1+N - v.1) % N=q+1+(u.1+N - k.1) % N:=by
  set d:=(u.1+N - k.1) % N
  have hkv : (v.1+(q+1)) % N=k.1:=by
   dsimp only [v]
   rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,
     show k.1+(2*q+1)+(q+1)=k.1+N by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt hklt]
  have hvlt:=v.2
  have h1 : (v.1+(q+1+d)) % N=u.1:=by
   calc
    (v.1+(q+1+d)) % N
     = ((v.1+(q+1))+d) % N:=by congr 1;omega
    _ = ((v.1+(q+1)) % N+d % N) % N:=Nat.add_mod _ _ N
    _ = (k.1+(u.1+N - k.1) % N) % N:=by rw [hkv,Nat.mod_mod]
    _ = (k.1+(u.1+N - k.1)) % N:=by
       rw [Nat.add_mod k.1,Nat.mod_mod,← Nat.add_mod]
    _ = (u.1+N) % N:=by congr 1;omega
    _ = u.1:=by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hult]
  have h2 : (v.1+(u.1+N - v.1) % N) % N=u.1:=by
   calc
    (v.1+(u.1+N - v.1) % N) % N
     = (v.1 % N+((u.1+N - v.1) % N) % N) % N:=Nat.add_mod _ _ N
    _ = (v.1 % N+(u.1+N - v.1) % N) % N:=by rw [Nat.mod_mod (u.1+N - v.1) N]
    _ = (v.1+(u.1+N - v.1)) % N:=(Nat.add_mod _ _ N).symm
    _ = (u.1+N) % N:=by congr 1;omega
    _ = u.1:=by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hult]
  set x:=(u.1+N - v.1) % N
  set y:=q+1+d
  have hxN : x < N:=Nat.mod_lt _ (by omega)
  have hyN : y < N:=by omega
  have hxy_mod : (v.1+x) % N=(v.1+y) % N:=h2.trans h1.symm
  rcases lt_or_ge (v.1+x) N with c1 | c1<;>rcases lt_or_ge (v.1+y) N with c2 | c2
  ·rw [Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt c2] at hxy_mod;omega
  ·rw [Nat.mod_eq_of_lt c1,show v.1+y=(v.1+y - N)+N by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : v.1+y - N < N)] at hxy_mod;omega
  ·rw [show v.1+x=(v.1+x - N)+N by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : v.1+x - N < N),Nat.mod_eq_of_lt c2] at hxy_mod;omega
  ·rw [show v.1+x=(v.1+x - N)+N by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : v.1+x - N < N),
     show v.1+y=(v.1+y - N)+N by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : v.1+y - N < N)] at hxy_mod;omega
 change q+1≤(u.1+N - v.1) % N∧(u.1+N - v.1) % N≤2*q+1
 rw [hdiff];omega
lemma bipartite_2K2_free_nbr_total {V : Type*} (G : SimpleGraph V) (X Y : Finset V)
  (h2K2 : ∀ x1∈X,∀ x2∈X,∀ y1∈Y,∀ y2∈Y,
   G.Adj x1 y1→ G.Adj x2 y2→ ¬ G.Adj x1 y2→ G.Adj x2 y1) :
  ∀ x1∈X,∀ x2∈X,
   (∀ y∈Y,G.Adj x1 y→ G.Adj x2 y)∨(∀ y∈Y,G.Adj x2 y→ G.Adj x1 y):=by
 intro x1 hx1 x2 hx2
 by_contra hnot
 push Not at hnot
 rcases hnot with ⟨⟨y1,hy1Y,hx1y1,hnx2y1⟩,⟨y2,hy2Y,hx2y2,hnx1y2⟩⟩
 exact hnx2y1 (h2K2 x1 hx1 x2 hx2 y1 hy1Y y2 hy2Y hx1y1 hx2y2 hnx1y2)
lemma bipartite_2K2_free_min_max {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
  (h2K2 : ∀ x1∈X,∀ x2∈X,∀ y1∈Y,∀ y2∈Y,
   G.Adj x1 y1→ G.Adj x2 y2→ ¬ G.Adj x1 y2→ G.Adj x2 y1)
  (X' : Finset V) (hX'sub : X'⊆X) (hX'ne : X'.Nonempty) :
  (∃ xmin∈X',∀ x∈X',∀ y∈Y,G.Adj xmin y→ G.Adj x y) ∧
  (∃ xmax∈X',∀ x∈X',∀ y∈Y,G.Adj x y→ G.Adj xmax y):=by
 have htot:=bipartite_2K2_free_nbr_total G X Y h2K2
 constructor
 ·rcases Finset.exists_min_image X' (fun x=>(Y.filter (G.Adj x)).card) hX'ne with ⟨xmin,hxmin,hmin⟩
  refine ⟨xmin,hxmin,fun x hx=>?_⟩
  rcases htot xmin (hX'sub hxmin) x (hX'sub hx) with hle | hge
  ·exact hle
  ·have hsub : Y.filter (G.Adj x)⊆Y.filter (G.Adj xmin):=fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,hge y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩
   have heq : Y.filter (G.Adj x)=Y.filter (G.Adj xmin) :=
    Finset.eq_of_subset_of_card_le hsub (hmin x hx)
   intro y hy hxy
   have hm : y∈Y.filter (G.Adj xmin):=mem_filter.mpr ⟨hy,hxy⟩
   rw [← heq] at hm
   exact (mem_filter.mp hm).2
 ·rcases Finset.exists_max_image X' (fun x=>(Y.filter (G.Adj x)).card) hX'ne with ⟨xmax,hxmax,hmax⟩
  refine ⟨xmax,hxmax,fun x hx=>?_⟩
  rcases htot x (hX'sub hx) xmax (hX'sub hxmax) with hle | hge
  ·exact hle
  ·have hsub : Y.filter (G.Adj xmax)⊆Y.filter (G.Adj x):=fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,hge y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩
   have heq : Y.filter (G.Adj xmax)=Y.filter (G.Adj x) :=
    Finset.eq_of_subset_of_card_le hsub (hmax x hx)
   intro y hy hxy
   have hm : y∈Y.filter (G.Adj x):=mem_filter.mpr ⟨hy,hxy⟩
   rw [← heq] at hm
   exact (mem_filter.mp hm).2
theorem col3_maximal_indep_eq_nbr {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hS : S.Nonempty)
  (hMax : MaxTF G S) (hTF : TwinFree G S)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (col : V→ Fin 3) (hcol : ∀ a∈S,∀ b∈S,G.Adj a b→ col a≠col b)
  (I : Finset V) (hIsub : I⊆S)
  (hIind : ∀ a∈I,∀ b∈I,¬ G.Adj a b)
  (hImax : ∀ u∈S,u∉I→ ∃ a∈I,G.Adj u a) :
  ∃ v∈S,∀ u∈S,u∈I↔G.Adj v u:=by
 let C : Fin 3→ Finset V:=fun j=>S.filter fun v=>col v=j
 have hCsub : ∀ j,C j⊆S:=fun j=>filter_subset _ S
 have hCind : ∀ j,∀ a∈C j,∀ b∈C j,¬ G.Adj a b:=fun j a ha b hb hab =>
  hcol a (hCsub j ha) b (hCsub j hb) hab
   ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
 have hCmem : ∀ v∈S,v∈C (col v):=fun v hv=>mem_filter.mpr ⟨hv,rfl⟩
 have hno_rainbow_c6 : ∀ c : Fin 6→ V,
   (∀ i,c i∈S)→ Function.Injective c→ (∀ i,G.Adj (c i) (c (i+1))) →
   ({col (c 0),col (c 2),col (c 4)} : Finset (Fin 3))=Finset.univ →
   ({col (c 1),col (c 3),col (c 5)} : Finset (Fin 3))=Finset.univ→ False:=by
  intro c hcS hcinj hccyc heven hodd
  rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg c hcS hcinj hccyc with ⟨t,htS,hdom⟩
  rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
  ·have hmem : col t∈({col (c 0),col (c 2),col (c 4)} : Finset (Fin 3)):=by rw [heven];exact mem_univ _
   simp only [mem_insert,mem_singleton] at hmem
   rcases hmem with h | h | h
   ·exact hcol t htS (c 0) (hcS 0) h0 h
   ·exact hcol t htS (c 2) (hcS 2) h2 h
   ·exact hcol t htS (c 4) (hcS 4) h4 h
  ·have hmem : col t∈({col (c 1),col (c 3),col (c 5)} : Finset (Fin 3)):=by rw [hodd];exact mem_univ _
   simp only [mem_insert,mem_singleton] at hmem
   rcases hmem with h | h | h
   ·exact hcol t htS (c 1) (hcS 1) h1 h
   ·exact hcol t htS (c 3) (hcS 3) h3 h
   ·exact hcol t htS (c 5) (hcS 5) h5 h
 have h2K2 : ∀ i j : Fin 3,i≠j →
   ∀ x1∈C i,∀ x2∈C i,∀ y1∈C j,∀ y2∈C j,
    G.Adj x1 y1→ G.Adj x2 y2→ ¬ G.Adj x1 y2→ G.Adj x2 y1:=by
  intro i j hij x1 hx1 x2 hx2 y1 hy1 y2 hy2 h11 h22 h12
  by_contra h21
  have hx1S:=hCsub i hx1;have hx2S:=hCsub i hx2
  have hy1S:=hCsub j hy1;have hy2S:=hCsub j hy2
  have hcx1 : col x1=i:=(mem_filter.mp hx1).2
  have hcx2 : col x2=i:=(mem_filter.mp hx2).2
  have hcy1 : col y1=j:=(mem_filter.mp hy1).2
  have hcy2 : col y2=j:=(mem_filter.mp hy2).2
  have hx1y2_ne : x1≠y2:=fun h=>hij (hcx1.symm.trans (h ▸ hcy2))
  have hx2y1_ne : x2≠y1:=fun h=>hij (hcx2.symm.trans (h ▸ hcy1))
  rcases hMax.2 x1 hx1S y2 hy2S hx1y2_ne h12 with ⟨z1,hz1S,hx1z1,hy2z1⟩
  rcases hMax.2 x2 hx2S y1 hy1S hx2y1_ne h21 with ⟨z2,hz2S,hx2z2,hy1z2⟩
  have hcz1 : col z1≠i∧col z1≠j :=
   ⟨fun h=>hcol x1 hx1S z1 hz1S hx1z1 (hcx1.trans h.symm),
    fun h=>hcol y2 hy2S z1 hz1S hy2z1 (hcy2.trans h.symm)⟩
  have hcz2 : col z2≠i∧col z2≠j :=
   ⟨fun h=>hcol x2 hx2S z2 hz2S hx2z2 (hcx2.trans h.symm),
    fun h=>hcol y1 hy1S z2 hz2S hy1z2 (hcy1.trans h.symm)⟩
  have hcz_eq : col z1=col z2:=by
   revert hij hcz1 hcz2;generalize col z1=k1;generalize col z2=k2
   fin_cases i<;>fin_cases j<;>fin_cases k1<;>fin_cases k2<;>decide
  have hx1x2_ne : x1≠x2:=fun h=>h12 (h ▸ h22)
  have hy1y2_ne : y1≠y2:=fun h=>h12 (h ▸ h11)
  have hz1z2_ne : z1≠z2:=fun h=>hMax.1 x1 hx1S y1 hy1S z2 hz2S ⟨h11,hy1z2,(h ▸ hx1z1).symm⟩
  let cyc : Fin 6→ V:=![x1,y1,z2,x2,y2,z1]
  have hcyc_S : ∀ m : Fin 6,cyc m∈S:=fun m=>by fin_cases m<;>assumption
  have hcyc_inj : Function.Injective cyc:=by
   intro m1 m2 h
   fin_cases m1<;>fin_cases m2<;>dsimp [cyc] at h ⊢
   all_goals first | rfl | exact absurd h hx1x2_ne | exact absurd h.symm hx1x2_ne |
    exact absurd h hy1y2_ne | exact absurd h.symm hy1y2_ne |
    exact absurd h hz1z2_ne | exact absurd h.symm hz1z2_ne |
    (exfalso;have hc:=congrArg col h;simp only [hcx1,hcx2,hcy1,hcy2] at hc;
     first | exact hij hc | exact hij hc.symm | exact hcz1.1 hc | exact hcz1.1 hc.symm |
         exact hcz1.2 hc | exact hcz1.2 hc.symm | exact hcz2.1 hc | exact hcz2.1 hc.symm |
         exact hcz2.2 hc | exact hcz2.2 hc.symm)
  have hcyc_adj : ∀ m : Fin 6,G.Adj (cyc m) (cyc (m+1)):=fun m=>by
   fin_cases m
   ·exact h11
   ·exact hy1z2
   ·exact hx2z2.symm
   ·exact h22
   ·exact hy2z1
   ·exact hx1z1.symm
  have htriple : ∀ k : Fin 3,k≠i→ k≠j→ ({i,j,k} : Finset (Fin 3))=Finset.univ:=by
   intro k hki hkj;revert hij hki hkj;fin_cases i<;>fin_cases j<;>fin_cases k<;>decide
  have heven : ({col (cyc 0),col (cyc 2),col (cyc 4)} : Finset (Fin 3))=Finset.univ:=by
   dsimp [cyc];rw [hcx1,hcy2]
   have h1 : ({i,col z2,j} : Finset (Fin 3))={i,j,col z2}:=by ext x;simp;tauto
   rw [h1];exact htriple (col z2) hcz2.1 hcz2.2
  have hodd : ({col (cyc 1),col (cyc 3),col (cyc 5)} : Finset (Fin 3))=Finset.univ:=by
   dsimp [cyc];rw [hcy1,hcx2]
   have h1 : ({j,i,col z1} : Finset (Fin 3))={i,j,col z1}:=by ext x;simp;tauto
   rw [h1];exact htriple (col z1) hcz1.1 hcz1.2
  exact hno_rainbow_c6 cyc hcyc_S hcyc_inj hcyc_adj heven hodd
 have hnot_all3 : ¬ ((I ∩ C 0).Nonempty∧(I ∩ C 1).Nonempty∧(I ∩ C 2).Nonempty):=by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  have haI:=(mem_inter.mp ha).1;have haC:=(mem_inter.mp ha).2
  have hbI:=(mem_inter.mp hb).1;have hbC:=(mem_inter.mp hb).2
  have hcI:=(mem_inter.mp hc).1;have hcC:=(mem_inter.mp hc).2
  have haS:=hIsub haI;have hbS:=hIsub hbI;have hcS:=hIsub hcI
  have hca : col a=0:=(mem_filter.mp haC).2
  have hcb : col b=1:=(mem_filter.mp hbC).2
  have hcc : col c=2:=(mem_filter.mp hcC).2
  have hab_ne : a≠b:=fun h=>by have:=congrArg col h;rw [hca,hcb] at this;cases this
  have hac_ne : a≠c:=fun h=>by have:=congrArg col h;rw [hca,hcc] at this;cases this
  have hbc_ne : b≠c:=fun h=>by have:=congrArg col h;rw [hcb,hcc] at this;cases this
  rcases hMax.2 b hbS c hcS hbc_ne (hIind b hbI c hcI) with ⟨z0,hz0S,hbz0,hcz0_e⟩
  rcases hMax.2 a haS c hcS hac_ne (hIind a haI c hcI) with ⟨z1,hz1S,haz1,hcz1_e⟩
  rcases hMax.2 a haS b hbS hab_ne (hIind a haI b hbI) with ⟨z2,hz2S,haz2,hbz2⟩
  have hcz0 : col z0=0:=by
   have h1 : col z0≠1:=fun h=>hcol b hbS z0 hz0S hbz0 (hcb.trans h.symm)
   have h2 : col z0≠2:=fun h=>hcol c hcS z0 hz0S hcz0_e (hcc.trans h.symm)
   revert h1 h2;generalize col z0=k;fin_cases k<;>decide
  have hcz1 : col z1=1:=by
   have h1 : col z1≠0:=fun h=>hcol a haS z1 hz1S haz1 (hca.trans h.symm)
   have h2 : col z1≠2:=fun h=>hcol c hcS z1 hz1S hcz1_e (hcc.trans h.symm)
   revert h1 h2;generalize col z1=k;fin_cases k<;>decide
  have hcz2 : col z2=2:=by
   have h1 : col z2≠0:=fun h=>hcol a haS z2 hz2S haz2 (hca.trans h.symm)
   have h2 : col z2≠1:=fun h=>hcol b hbS z2 hz2S hbz2 (hcb.trans h.symm)
   revert h1 h2;generalize col z2=k;fin_cases k<;>decide
  have haz0_ne : a≠z0:=fun h=>hIind a haI b hbI (h ▸ hbz0.symm)
  have hbz1_ne : b≠z1:=fun h=>hIind b hbI c hcI (h ▸ hcz1_e.symm)
  have hcz2_ne : c≠z2:=fun h=>hIind c hcI a haI (h ▸ haz2.symm)
  let cyc : Fin 6→ V:=![a,z1,c,z0,b,z2]
  have hcyc_S : ∀ m : Fin 6,cyc m∈S:=fun m=>by fin_cases m<;>assumption
  have hcyc_inj : Function.Injective cyc:=by
   intro m1 m2 h
   fin_cases m1<;>fin_cases m2<;>dsimp [cyc] at h ⊢
   all_goals first | rfl | exact absurd h haz0_ne | exact absurd h.symm haz0_ne |
    exact absurd h hbz1_ne | exact absurd h.symm hbz1_ne |
    exact absurd h hcz2_ne | exact absurd h.symm hcz2_ne |
    (exfalso;have hc:=congrArg col h;simp only [hca,hcb,hcc,hcz0,hcz1,hcz2] at hc;cases hc)
  have hcyc_adj : ∀ m : Fin 6,G.Adj (cyc m) (cyc (m+1)):=fun m=>by
   fin_cases m
   ·exact haz1
   ·exact hcz1_e.symm
   ·exact hcz0_e
   ·exact hbz0.symm
   ·exact hbz2
   ·exact haz2.symm
  have heven : ({col (cyc 0),col (cyc 2),col (cyc 4)} : Finset (Fin 3))=Finset.univ:=by
   dsimp [cyc];rw [hca,hcc,hcb];decide
  have hodd : ({col (cyc 1),col (cyc 3),col (cyc 5)} : Finset (Fin 3))=Finset.univ:=by
   dsimp [cyc];rw [hcz1,hcz0,hcz2];decide
  exact hno_rainbow_c6 cyc hcyc_S hcyc_inj hcyc_adj heven hodd
 have hfinish : ∀ v∈S,(∀ a∈I,G.Adj v a)→ ∃ v∈S,∀ u∈S,u∈I↔G.Adj v u:=by
  intro v hvS hdom
  refine ⟨v,hvS,fun u huS=>⟨fun huI=>hdom u huI,fun hvu=>?_⟩⟩
  by_contra huI
  rcases hImax u huS huI with ⟨a,haI,hua⟩
  exact hMax.1 v hvS u huS a (hIsub haI) ⟨hvu,hua,(hdom a haI).symm⟩
 have htwo : ∀ i j k : Fin 3,i≠j→ i≠k→ j≠k →
   I⊆C i ∪ C j→ (I ∩ C i).Nonempty→ (I ∩ C j).Nonempty →
   ∃ v∈S,∀ u∈S,u∈I↔G.Adj v u:=by
  intro i j k hij hik hjk hsub hne1 hne2
  rcases (bipartite_2K2_free_min_max G (C i) (C k) (h2K2 i k hik) (I ∩ C i) inter_subset_right hne1).1
   with ⟨amin,hamin,hamin_le⟩
  rcases (bipartite_2K2_free_min_max G (C j) (C k) (h2K2 j k hjk) (I ∩ C j) inter_subset_right hne2).1
   with ⟨bmin,hbmin,hbmin_le⟩
  have haI:=(mem_inter.mp hamin).1;have haC:=(mem_inter.mp hamin).2
  have hbI:=(mem_inter.mp hbmin).1;have hbC:=(mem_inter.mp hbmin).2
  have hab_ne : amin≠bmin:=fun h=>hij ((mem_filter.mp haC).2.symm.trans (h ▸ (mem_filter.mp hbC).2))
  rcases hMax.2 amin (hIsub haI) bmin (hIsub hbI) hab_ne (hIind amin haI bmin hbI) with ⟨cStar,hcS,hac,hbc⟩
  have hcC : cStar∈C k:=by
   refine mem_filter.mpr ⟨hcS,?_⟩
   have h1 : col cStar≠i:=fun h=>hcol amin (hIsub haI) cStar hcS hac ((mem_filter.mp haC).2.trans h.symm)
   have h2 : col cStar≠j:=fun h=>hcol bmin (hIsub hbI) cStar hcS hbc ((mem_filter.mp hbC).2.trans h.symm)
   revert hij hik hjk h1 h2;generalize col cStar=ck
   fin_cases i<;>fin_cases j<;>fin_cases k<;>fin_cases ck<;>decide
  refine hfinish cStar hcS fun x hxI=>?_
  rcases mem_union.mp (hsub hxI) with hxi | hxj
  ·exact (hamin_le x (mem_inter.mpr ⟨hxI,hxi⟩) cStar hcC hac).symm
  ·exact (hbmin_le x (mem_inter.mpr ⟨hxI,hxj⟩) cStar hcC hbc).symm
 have h3cov : ∀ i j k x : Fin 3,i≠j→ i≠k→ j≠k→ x=i∨x=j∨x=k:=by
  intro i j k x h1 h2 h3;omega
 have h3eq : ∀ i j k x : Fin 3,i≠j→ i≠k→ j≠k→ x≠i→ x≠j→ x=k:=by
  intro i j k x h1 h2 h3 h4 h5;omega
 have hone : ∀ i j k : Fin 3,i≠j→ i≠k→ j≠k→ I⊆C i →
   ∃ v∈S,∀ u∈S,u∈I↔G.Adj v u:=by
  intro i j k hij hik hjk hIci
  have hIeq : I=C i:=by
   refine Subset.antisymm hIci fun x hxCi=>?_
   by_contra hxI
   rcases hImax x (hCsub i hxCi) hxI with ⟨a,haI,hxa⟩
   exact hCind i x hxCi a (hIci haI) hxa
  by_cases hdomJ : ∃ b∈C j,∀ a∈C i,G.Adj b a
  ·rcases hdomJ with ⟨b,hbCj,hbdom⟩
   exact hfinish b (hCsub j hbCj) fun a haI=>hbdom a (hIci haI)
  by_cases hdomK : ∃ c∈C k,∀ a∈C i,G.Adj c a
  ·rcases hdomK with ⟨c,hcCk,hcdom⟩
   exact hfinish c (hCsub k hcCk) fun a haI=>hcdom a (hIci haI)
  exfalso
  have hCj_ne : (C j).Nonempty:=by
   by_contra hemp
   rw [not_nonempty_iff_eq_empty] at hemp
   have hCk_ne : (C k).Nonempty:=by
    by_contra hempk
    rw [not_nonempty_iff_eq_empty] at hempk
    rcases hS with ⟨s0,hs0⟩
    have hs0i : s0∈C i:=by
     have hc:=hCmem s0 hs0
     rcases h3cov i j k (col s0) hij hik hjk with h | h | h
     ·rw [← h];exact hc
     ·rw [h,hemp] at hc;exact (notMem_empty _ hc).elim
     ·rw [h,hempk] at hc;exact (notMem_empty _ hc).elim
    have hdeg0:=hdeg s0 hs0
    have hzero : (∑ u∈S,if G.Adj s0 u then w u else 0)=0:=by
     refine sum_eq_zero fun u huS=>?_
     have hui : u∈C i:=by
      have hc:=hCmem u huS
      rcases h3cov i j k (col u) hij hik hjk with h | h | h
      ·rw [← h];exact hc
      ·rw [h,hemp] at hc;exact (notMem_empty _ hc).elim
      ·rw [h,hempk] at hc;exact (notMem_empty _ hc).elim
     rw [if_neg (hCind i s0 hs0i u hui)]
    linarith
   rcases hCk_ne with ⟨c0,hc0⟩
   refine hdomK ⟨c0,hc0,fun a haCi=>?_⟩
   by_contra hna
   have hne : c0≠a:=fun h=>hik ((mem_filter.mp haCi).2.symm.trans (h ▸ (mem_filter.mp hc0).2))
   rcases hMax.2 c0 (hCsub k hc0) a (hCsub i haCi) hne hna with ⟨z,hzS,hcz,haz⟩
   have hzj : z∈C j:=by
    refine mem_filter.mpr ⟨hzS,?_⟩
    have h1 : col z≠k:=fun h=>hcol c0 (hCsub k hc0) z hzS hcz ((mem_filter.mp hc0).2.trans h.symm)
    have h2 : col z≠i:=fun h=>hcol a (hCsub i haCi) z hzS haz ((mem_filter.mp haCi).2.trans h.symm)
    exact h3eq k i j (col z) hik.symm hjk.symm hij h1 h2
   rw [hemp] at hzj;exact notMem_empty _ hzj
  have hCk_ne : (C k).Nonempty:=by
   by_contra hempk
   rw [not_nonempty_iff_eq_empty] at hempk
   rcases hCj_ne with ⟨b0,hb0⟩
   refine hdomJ ⟨b0,hb0,fun a haCi=>?_⟩
   by_contra hna
   have hne : b0≠a:=fun h=>hij ((mem_filter.mp haCi).2.symm.trans (h ▸ (mem_filter.mp hb0).2))
   rcases hMax.2 b0 (hCsub j hb0) a (hCsub i haCi) hne hna with ⟨z,hzS,hbz,haz⟩
   have hzk : z∈C k:=by
    refine mem_filter.mpr ⟨hzS,?_⟩
    have h1 : col z≠j:=fun h=>hcol b0 (hCsub j hb0) z hzS hbz ((mem_filter.mp hb0).2.trans h.symm)
    have h2 : col z≠i:=fun h=>hcol a (hCsub i haCi) z hzS haz ((mem_filter.mp haCi).2.trans h.symm)
    exact h3eq j i k (col z) hij.symm hjk hik h1 h2
   rw [hempk] at hzk;exact notMem_empty _ hzk
  rcases (bipartite_2K2_free_min_max G (C j) (C i) (h2K2 j i hij.symm) (C j) (Subset.refl _) hCj_ne).2
   with ⟨bmax,hbmax,hbmax_ge⟩
  have hex_a1 : ∃ a1∈C i,¬ G.Adj bmax a1:=by
   by_contra hall;push Not at hall;exact hdomJ ⟨bmax,hbmax,hall⟩
  rcases hex_a1 with ⟨a1,ha1Ci,hna1bmax⟩
  have ha1_noJ : ∀ b∈C j,¬ G.Adj a1 b:=fun b hb hab =>
   hna1bmax (hbmax_ge b hb a1 ha1Ci hab.symm)
  have ha1_domK : ∀ c∈C k,G.Adj a1 c:=fun c hc=>by
   by_contra hna
   have hne : a1≠c:=fun h=>hik ((mem_filter.mp ha1Ci).2.symm.trans (h ▸ (mem_filter.mp hc).2))
   rcases hMax.2 a1 (hCsub i ha1Ci) c (hCsub k hc) hne hna with ⟨z,hzS,haz,hcz⟩
   have hzj : z∈C j:=by
    refine mem_filter.mpr ⟨hzS,?_⟩
    have h1 : col z≠i:=fun h=>hcol a1 (hCsub i ha1Ci) z hzS haz ((mem_filter.mp ha1Ci).2.trans h.symm)
    have h2 : col z≠k:=fun h=>hcol c (hCsub k hc) z hzS hcz ((mem_filter.mp hc).2.trans h.symm)
    exact h3eq i k j (col z) hik hij hjk.symm h1 h2
   exact ha1_noJ z hzj haz
  rcases (bipartite_2K2_free_min_max G (C k) (C i) (h2K2 k i hik.symm) (C k) (Subset.refl _) hCk_ne).2
   with ⟨cmax,hcmax,hcmax_ge⟩
  have hex_a2 : ∃ a2∈C i,¬ G.Adj cmax a2:=by
   by_contra hall;push Not at hall;exact hdomK ⟨cmax,hcmax,hall⟩
  rcases hex_a2 with ⟨a2,ha2Ci,hna2cmax⟩
  have ha2_noK : ∀ c∈C k,¬ G.Adj a2 c:=fun c hc hac =>
   hna2cmax (hcmax_ge c hc a2 ha2Ci hac.symm)
  have hpart_sum : (∑ v∈C i,w v)+(∑ v∈C j,w v)+(∑ v∈C k,w v)=1:=by
   have hU : S=C i ∪ C j ∪ C k:=by
    ext v;simp only [C,mem_union,mem_filter]
    constructor
    ·intro hvS
     rcases h3cov i j k (col v) hij hik hjk with h | h | h
     ·exact Or.inl (Or.inl ⟨hvS,h⟩)
     ·exact Or.inl (Or.inr ⟨hvS,h⟩)
     ·exact Or.inr ⟨hvS,h⟩
    ·rintro ((⟨hv,_⟩ | ⟨hv,_⟩) | ⟨hv,_⟩)<;>exact hv
   have hd : ∀ a b : Fin 3,a≠b→ Disjoint (C a) (C b):=fun a b hab=>by
    rw [Finset.disjoint_left];intro v h1 h2
    exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   rw [← hw_sum,hU,sum_union (disjoint_union_left.mpr ⟨hd i k hik,hd j k hjk⟩),
     sum_union (hd i j hij)]
  have hwCk : (1 / 3 : ℝ) < ∑ v∈C k,w v:=by
   have h1:=hdeg a1 (hCsub i ha1Ci)
   have hle : (∑ u∈S,if G.Adj a1 u then w u else 0)≤∑ u∈C k,w u:=by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu=>?_) (fun u hu _=>hw_nn u (hCsub k hu))
    rcases mem_filter.mp hu with ⟨huS,hau⟩
    refine mem_filter.mpr ⟨huS,?_⟩
    have h1 : col u≠i:=fun h=>hCind i a1 ha1Ci u (mem_filter.mpr ⟨huS,h⟩) hau
    have h2 : col u≠j:=fun h=>ha1_noJ u (mem_filter.mpr ⟨huS,h⟩) hau
    exact h3eq i j k (col u) hij hik hjk h1 h2
   linarith
  have hwCj : (1 / 3 : ℝ) < ∑ v∈C j,w v:=by
   have h1:=hdeg a2 (hCsub i ha2Ci)
   have hle : (∑ u∈S,if G.Adj a2 u then w u else 0)≤∑ u∈C j,w u:=by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu=>?_) (fun u hu _=>hw_nn u (hCsub j hu))
    rcases mem_filter.mp hu with ⟨huS,hau⟩
    refine mem_filter.mpr ⟨huS,?_⟩
    have h1 : col u≠i:=fun h=>hCind i a2 ha2Ci u (mem_filter.mpr ⟨huS,h⟩) hau
    have h2 : col u≠k:=fun h=>ha2_noK u (mem_filter.mpr ⟨huS,h⟩) hau
    exact h3eq i k j (col u) hik hij hjk.symm h1 h2
   linarith
  have hwCi : (∑ v∈C i,w v) < 1 / 3:=by linarith
  have hc_has_nbrJ : ∀ c∈C k,∃ b∈C j,G.Adj c b:=by
   intro c hc
   by_contra hno;push Not at hno
   have h1:=hdeg c (hCsub k hc)
   have hle : (∑ u∈S,if G.Adj c u then w u else 0)≤∑ u∈C i,w u:=by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu=>?_) (fun u hu _=>hw_nn u (hCsub i hu))
    rcases mem_filter.mp hu with ⟨huS,hcu⟩
    refine mem_filter.mpr ⟨huS,?_⟩
    have h1 : col u≠k:=fun h=>hCind k c hc u (mem_filter.mpr ⟨huS,h⟩) hcu
    have h2 : col u≠j:=fun h=>hno u (mem_filter.mpr ⟨huS,h⟩) hcu
    exact h3eq k j i (col u) hjk.symm hik.symm hij.symm h1 h2
   linarith
  rcases (bipartite_2K2_free_min_max G (C j) (C k) (h2K2 j k hjk) (C j) (Subset.refl _) hCj_ne).2
   with ⟨b0,hb0,hb0_ge⟩
  have hb0_domK : ∀ c∈C k,G.Adj b0 c:=fun c hc=>by
   rcases hc_has_nbrJ c hc with ⟨b,hb,hcb⟩
   exact hb0_ge b hb c hc hcb.symm
  have hne_a1b0 : a1≠b0:=fun h=>hij ((mem_filter.mp ha1Ci).2.symm.trans (h ▸ (mem_filter.mp hb0).2))
  refine not_nbr_subset_of_maxTF_twinFree G S hMax hTF (hCsub i ha1Ci) (hCsub j hb0) hne_a1b0 ?_
  intro z hzS ha1z
  have hzk : z∈C k:=by
   refine mem_filter.mpr ⟨hzS,?_⟩
   have h1 : col z≠i:=fun h=>hCind i a1 ha1Ci z (mem_filter.mpr ⟨hzS,h⟩) ha1z
   have h2 : col z≠j:=fun h=>ha1_noJ z (mem_filter.mpr ⟨hzS,h⟩) ha1z
   exact h3eq i j k (col z) hij hik hjk h1 h2
  exact hb0_domK z hzk
 have hI_cover : ∀ x∈I,x∈C 0∨x∈C 1∨x∈C 2:=fun x hxI=>by
  have hmem:=hCmem x (hIsub hxI)
  generalize hc : col x=c at hmem
  fin_cases c
  ·exact Or.inl hmem
  ·exact Or.inr (Or.inl hmem)
  ·exact Or.inr (Or.inr hmem)
 by_cases h0 : (I ∩ C 0).Nonempty
 ·by_cases h1 : (I ∩ C 1).Nonempty
  ·have h2 : ¬ (I ∩ C 2).Nonempty:=fun h2=>hnot_all3 ⟨h0,h1,h2⟩
   have hsub : I⊆C 0 ∪ C 1:=fun x hxI=>by
    rcases hI_cover x hxI with h | h | h
    ·exact mem_union_left _ h
    ·exact mem_union_right _ h
    ·exact (h2 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
   exact htwo 0 1 2 (by decide) (by decide) (by decide) hsub h0 h1
  ·by_cases h2 : (I ∩ C 2).Nonempty
   ·have hsub : I⊆C 0 ∪ C 2:=fun x hxI=>by
     rcases hI_cover x hxI with h | h | h
     ·exact mem_union_left _ h
     ·exact (h1 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
     ·exact mem_union_right _ h
    exact htwo 0 2 1 (by decide) (by decide) (by decide) hsub h0 h2
   ·have hsub : I⊆C 0:=fun x hxI=>by
     rcases hI_cover x hxI with h | h | h
     ·exact h
     ·exact (h1 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
     ·exact (h2 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
    exact hone 0 1 2 (by decide) (by decide) (by decide) hsub
 ·by_cases h1 : (I ∩ C 1).Nonempty
  ·by_cases h2 : (I ∩ C 2).Nonempty
   ·have hsub : I⊆C 1 ∪ C 2:=fun x hxI=>by
     rcases hI_cover x hxI with h | h | h
     ·exact (h0 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
     ·exact mem_union_left _ h
     ·exact mem_union_right _ h
    exact htwo 1 2 0 (by decide) (by decide) (by decide) hsub h1 h2
   ·have hsub : I⊆C 1:=fun x hxI=>by
     rcases hI_cover x hxI with h | h | h
     ·exact (h0 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
     ·exact h
     ·exact (h2 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
    exact hone 1 0 2 (by decide) (by decide) (by decide) hsub
  ·have hsub : I⊆C 2:=fun x hxI=>by
    rcases hI_cover x hxI with h | h | h
    ·exact (h0 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
    ·exact (h1 ⟨x,mem_inter.mpr ⟨hxI,h⟩⟩).elim
    ·exact h
   exact hone 2 0 1 (by decide) (by decide) (by decide) hsub
theorem erase_twinFree_and_not_col3 {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S) (hTF : TwinFree G S)
  (x : V) (hxS : x∈S)
  (hS'ne : (S.erase x).Nonempty)
  (hMax' : MaxTF G (S.erase x))
  (w' : V→ ℝ) (hw'_nn : ∀ v∈S.erase x,0≤w' v) (hw'_sum : (∑ v∈S.erase x,w' v)=1)
  (hdeg' : ∀ v∈S.erase x,(1 / 3 : ℝ) < ∑ u∈S.erase x,if G.Adj v u then w' u else 0) :
  TwinFree G (S.erase x)∧¬ HasCol3 G (S.erase x):=by
 have hTF' : TwinFree G (S.erase x):=by
  intro a ha b hb hsame
  by_contra hab
  have haS:=mem_of_mem_erase ha
  have hbS:=mem_of_mem_erase hb
  by_cases hax : G.Adj a x
  ·refine not_nbr_subset_of_maxTF_twinFree G S hMax hTF hbS haS (Ne.symm hab) ?_
   intro z hzS hbz
   by_cases hzx : z=x
   ·exact hzx ▸ hax
   ·exact (hsame z (mem_erase.mpr ⟨hzx,hzS⟩)).mpr hbz
  ·refine not_nbr_subset_of_maxTF_twinFree G S hMax hTF haS hbS hab ?_
   intro z hzS haz
   by_cases hzx : z=x
   ·exact absurd (hzx ▸ haz) hax
   ·exact (hsame z (mem_erase.mpr ⟨hzx,hzS⟩)).mp haz
 refine ⟨hTF',?_⟩
 rintro ⟨col,hcol⟩
 let I : Finset V:=(S.erase x).filter (G.Adj x)
 have hIsub : I⊆S.erase x:=filter_subset _ _
 have hIind : ∀ a∈I,∀ b∈I,¬ G.Adj a b:=fun a ha b hb hab =>
  hMax.1 x hxS a (mem_of_mem_erase (hIsub ha)) b (mem_of_mem_erase (hIsub hb))
   ⟨(mem_filter.mp ha).2,hab,(mem_filter.mp hb).2.symm⟩
 have hImax : ∀ u∈S.erase x,u∉I→ ∃ a∈I,G.Adj u a:=by
  intro u hu huI
  have hux : u≠x:=(mem_erase.mp hu).1
  have hna : ¬ G.Adj x u:=fun h=>huI (mem_filter.mpr ⟨hu,h⟩)
  rcases hMax.2 x hxS u (mem_of_mem_erase hu) hux.symm hna with ⟨z,hzS,hxz,huz⟩
  have hzx : z≠x:=(G.ne_of_adj hxz).symm
  exact ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨hzx,hzS⟩,hxz⟩,huz⟩
 rcases col3_maximal_indep_eq_nbr G (S.erase x) hS'ne hMax' hTF' w' hw'_nn hw'_sum hdeg' col hcol
  I hIsub hIind hImax with ⟨v,hvS',hvI⟩
 have hvS : v∈S:=mem_of_mem_erase hvS'
 have hvx : v≠x:=(mem_erase.mp hvS').1
 have hnvx : ¬ G.Adj x v:=fun hxv=>by
  have hv_in : v∈I:=mem_filter.mpr ⟨hvS',hxv⟩
  exact G.loopless.irrefl v ((hvI v hvS').mp hv_in)
 refine hvx (hTF v hvS x hxS fun z hzS=>?_)
 by_cases hzx : z=x
 ·subst hzx
  exact ⟨fun hvx'=>absurd hvx'.symm hnvx,fun hxx=>(G.loopless.irrefl z hxx).elim⟩
 ·have hzS' : z∈S.erase x:=mem_erase.mpr ⟨hzx,hzS⟩
  have h1:=hvI z hzS'
  simp only [I,mem_filter,hzS',true_and] at h1
  exact h1.symm
end OMA.R3H2.BT_M9_GammaFacts
namespace OMA.R3H2.BT_M5_Global
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M2_M3_CubeStable
open OMA.R3H2.BT_M4_C6Dom
structure GlobalDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (w : V→ ℝ) (δ : ℝ) (x : V) where
 a : V
 b : V
 c : V
 u : V
 v : V
 w0 : V
 Nx : Finset V
 R : Finset V
 U : Finset V
 Vset : Finset V
 W : Finset V
 X : Finset V
 Y : Finset V
 Z : Finset V
 A : Finset V
 B : Finset V
 C : Finset V
 hNx : Nx=S.filter (G.Adj x)
 haNx : a∈Nx
 hbNx : b∈Nx
 hcNx : c∈Nx
 habc_inter : ∀ z∈S,G.Adj a z→ G.Adj b z→ G.Adj c z→ z=x
 hR_def : R=S.filter fun r=>(G.Adj a r∧G.Adj b r)∨(G.Adj a r∧G.Adj c r)∨(G.Adj b r∧G.Adj c r)
 hU_def : U=(S.filter fun r=>G.Adj b r∧G.Adj c r).erase x
 hV_def : Vset=(S.filter fun r=>G.Adj a r∧G.Adj c r).erase x
 hW_def : W=(S.filter fun r=>G.Adj a r∧G.Adj b r).erase x
 hX_def : X=(S.filter (G.Adj a)) \ R
 hY_def : Y=(S.filter (G.Adj b)) \ R
 hZ_def : Z=(S.filter (G.Adj c)) \ R
 hA_def : A=Nx.filter fun p=>G.Adj p v∧G.Adj p w0∧¬ G.Adj p u
 hB_def : B=Nx.filter fun p=>G.Adj p u∧G.Adj p w0∧¬ G.Adj p v
 hC_def : C=Nx.filter fun p=>G.Adj p u∧G.Adj p v∧¬ G.Adj p w0
 huU : u∈U
 hvV : v∈Vset
 hwW : w0∈W
 hR_wt : (∑ r∈R,w r)=4*δ - 1 - w x
 hR_ind : ∀ r1∈R,∀ r2∈R,¬ G.Adj r1 r2
 hR_max : ∀ q∈S,q∉R→ ∃ r∈R,G.Adj q r
 hPart_cover : ∀ s∈S,s∈Nx∨s∈R∨s∈X∨s∈Y∨s∈Z
 hR_cover : ∀ r∈R,r=x∨r∈U∨r∈Vset∨r∈W
 hClaim4_U : ∀ p∈Nx,G.Adj p u→ ∀ u'∈U,G.Adj p u'
 hClaim4_V : ∀ p∈Nx,G.Adj p v→ ∀ v'∈Vset,G.Adj p v'
 hClaim4_W : ∀ p∈Nx,G.Adj p w0→ ∀ w'∈W,G.Adj p w'
 hClaim5_X : ∀ x'∈X,G.Adj u x'
 hClaim5_Y : ∀ y'∈Y,G.Adj v y'
 hClaim5_Z : ∀ z'∈Z,G.Adj w0 z'
 hClaim6 : ∀ y∈S,G.Adj u y→ G.Adj v y→ G.Adj w0 y→ y∈Nx∧∀ r∈R,G.Adj y r
 hClaim7 : ∀ p∈Nx,(G.Adj p u∧G.Adj p v)∨(G.Adj p u∧G.Adj p w0)∨(G.Adj p v∧G.Adj p w0)
 hClaim8_BX : ∀ p∈B,∀ x'∈X,¬ G.Adj p x'
 hClaim8_VX : ∀ v'∈Vset,∀ x'∈X,¬ G.Adj v' x'
 hClaim8_CX : ∀ p∈C,∀ x'∈X,¬ G.Adj p x'
 hClaim8_WX : ∀ w'∈W,∀ x'∈X,¬ G.Adj w' x'
 hClaim8_AY : ∀ p∈A,∀ y'∈Y,¬ G.Adj p y'
 hClaim8_UY : ∀ u'∈U,∀ y'∈Y,¬ G.Adj u' y'
 hClaim8_CY : ∀ p∈C,∀ y'∈Y,¬ G.Adj p y'
 hClaim8_WY : ∀ w'∈W,∀ y'∈Y,¬ G.Adj w' y'
 hClaim8_AZ : ∀ p∈A,∀ z'∈Z,¬ G.Adj p z'
 hClaim8_UZ : ∀ u'∈U,∀ z'∈Z,¬ G.Adj u' z'
 hClaim8_BZ : ∀ p∈B,∀ z'∈Z,¬ G.Adj p z'
 hClaim8_VZ : ∀ v'∈Vset,∀ z'∈Z,¬ G.Adj v' z'
 hClaim9_AV : ∀ p∈A,∀ v'∈Vset,G.Adj p v'
 hClaim9_AW : ∀ p∈A,∀ w'∈W,G.Adj p w'
 hClaim9_BU : ∀ p∈B,∀ u'∈U,G.Adj p u'
 hClaim9_BW : ∀ p∈B,∀ w'∈W,G.Adj p w'
 hClaim9_CU : ∀ p∈C,∀ u'∈U,G.Adj p u'
 hClaim9_CV : ∀ p∈C,∀ v'∈Vset,G.Adj p v'
 hClaim10_dom : ∀ y∈S,(∀ r∈R,G.Adj y r)→ y∈Nx∧w x=3*δ - 1∧w y=3*δ - 1
 hClaim10_nodom : (∀ y∈S,∃ r∈R,¬ G.Adj y r) →
  w x=6*δ - 2 ∧
  (∀ p∈Nx,p∈A∨p∈B∨p∈C) ∧
  (∑ t∈A,w t)=(∑ t∈X,w t) ∧
  (∑ t∈B,w t)=(∑ t∈Y,w t) ∧
  (∑ t∈C,w t)=(∑ t∈Z,w t) ∧
  (∑ t∈A,w t)=(∑ t∈U,w t)+w x / 2 ∧
  (∑ t∈B,w t)=(∑ t∈Vset,w t)+w x / 2 ∧
  (∑ t∈C,w t)=(∑ t∈W,w t)+w x / 2
set_option maxHeartbeats 800000 in
theorem build_global_decomp {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S) (hTF : TwinFree G S) (hnc : ¬ HasCol3 G S)
  (w : V→ ℝ) (δ : ℝ) (hδ : (1 / 3 : ℝ) < δ)
  (hw_pos : ∀ s∈S,0 < w s) (hw_sum : (∑ s∈S,w s)=1)
  (hreg : ∀ s∈S,(∑ t∈S,if G.Adj s t then w t else 0)=δ)
  (x : V) (hxS : x∈S) (hx_min : ∀ s∈S,w x≤w s) :
  Nonempty (GlobalDecomp G S w δ x):=by
 have hw_nn : ∀ s∈S,0≤w s:=fun s hs=>le_of_lt (hw_pos s hs)
 have hdeg_gt : ∀ s∈S,(1 / 3 : ℝ) < ∑ t∈S,if G.Adj s t then w t else 0:=fun s hs=>by
  rw [hreg s hs];exact hδ
 let Nx : Finset V:=S.filter (G.Adj x)
 have hNx_sub : Nx⊆S:=filter_subset _ _
 have hNx_ind : ∀ p∈Nx,∀ q∈Nx,¬ G.Adj p q:=fun p hp q hq hpq =>
  hMax.1 x hxS p (hNx_sub hp) q (hNx_sub hq)
   ⟨(mem_filter.mp hp).2,hpq,(mem_filter.mp hq).2.symm⟩
 have hNx_inter : ∀ z∈S,(∀ y∈Nx,G.Adj y z)→ z=x:=by
  intro z hzS hz
  by_contra hzx
  exact not_nbr_subset_of_maxTF_twinFree G S hMax hTF hxS hzS (Ne.symm hzx)
   (fun y hyS hxy=>(hz y (mem_filter.mpr ⟨hyS,hxy⟩)).symm)
 let fam1 : Finset (Finset V):=Nx.powerset.filter fun T=>∀ z∈S,(∀ y∈T,G.Adj y z)→ z=x
 have hfam1_ne : fam1.Nonempty:=⟨Nx,mem_filter.mpr ⟨Finset.mem_powerset_self Nx,hNx_inter⟩⟩
 rcases Finset.exists_min_image fam1 Finset.card hfam1_ne with ⟨T,hTfam,hTmin⟩
 have hTsub : T⊆Nx:=mem_powerset.mp (mem_filter.mp hTfam).1
 have hTinter : ∀ z∈S,(∀ y∈T,G.Adj y z)→ z=x:=(mem_filter.mp hTfam).2
 have hTcard_le3 : T.card≤3:=by
  by_contra hgt
  have h4 : 4≤T.card:=by omega
  rcases Finset.exists_subset_card_eq h4 with ⟨T4,hT4sub,hT4card⟩
  have heq4 : Fintype.card T4=4:=by rw [Fintype.card_coe,hT4card]
  let e : Fin 4 ≃ T4:=(Fintype.equivFinOfCardEq heq4).symm
  let a4 : Fin 4→ V:=fun i=>(e i).1
  have ha4T : ∀ i,a4 i∈T:=fun i=>hT4sub (e i).2
  have ha4S : ∀ i,a4 i∈S:=fun i=>hNx_sub (hTsub (ha4T i))
  have ha4_inj : Function.Injective a4:=fun i j h=>e.injective (Subtype.ext h)
  have hb4_ex : ∀ i : Fin 4,∃ z∈S,(∀ y∈T.erase (a4 i),G.Adj y z)∧z≠x:=fun i=>by
   by_contra hno;push Not at hno
   have hmem : T.erase (a4 i)∈fam1 :=
    mem_filter.mpr ⟨mem_powerset.mpr ((Finset.erase_subset _ _).trans hTsub),hno⟩
   have hle:=hTmin _ hmem
   have hlt:=card_erase_lt_of_mem (ha4T i)
   omega
  let b4 : Fin 4→ V:=fun i=>(hb4_ex i).choose
  have hb4S : ∀ i,b4 i∈S:=fun i=>(hb4_ex i).choose_spec.1
  have hab4 : ∀ i j : Fin 4,i≠j→ G.Adj (a4 i) (b4 j):=fun i j hij =>
   (hb4_ex j).choose_spec.2.1 (a4 i) (mem_erase.mpr ⟨fun h=>hij (ha4_inj h),ha4T i⟩)
  have hnab4 : ∀ i : Fin 4,¬ G.Adj (a4 i) (b4 i):=fun i hadj=>by
   have hall : ∀ y∈T,G.Adj y (b4 i):=fun y hyT=>by
    by_cases hya : y=a4 i
    ·exact hya ▸ hadj
    ·exact (hb4_ex i).choose_spec.2.1 y (mem_erase.mpr ⟨hya,hyT⟩)
   exact (hb4_ex i).choose_spec.2.2 (hTinter (b4 i) (hb4S i) hall)
  exact no_induced_cube G S hMax w hw_nn hw_sum hdeg_gt a4 b4 ha4S hb4S hab4 hnab4
 have hTcard_eq3 : T.card=3:=by
  have hno_cover3 : ∀ A B C : Finset V,
    (∀ u∈A,∀ v∈A,¬ G.Adj u v) →
    (∀ u∈B,∀ v∈B,¬ G.Adj u v) →
    (∀ u∈C,∀ v∈C,¬ G.Adj u v) →
    (∀ s∈S,s∈A∨s∈B∨s∈C)→ False:=by
   intro A B C hA hB hC hcov
   refine hnc ⟨fun s=>if s∈A then 0 else if s∈B then 1 else 2,fun u hu v hv huv=>?_⟩
   by_cases huA : u∈A<;>by_cases hvA : v∈A
   ·exact (hA u huA v hvA huv).elim
   ·simp [huA,hvA];split_ifs<;>decide
   ·simp [huA,hvA];split_ifs<;>decide
   ·by_cases huB : u∈B<;>by_cases hvB : v∈B
    ·exact (hB u huB v hvB huv).elim
    ·simp [huA,hvA,huB,hvB]
    ·simp [huA,hvA,huB,hvB]
    ·have huC : u∈C:=by rcases hcov u hu with h | h | h;exact (huA h).elim;exact (huB h).elim;exact h
     have hvC : v∈C:=by rcases hcov v hv with h | h | h;exact (hvA h).elim;exact (hvB h).elim;exact h
     exact (hC u huC v hvC huv).elim
  by_contra hne3
  have hle2 : T.card≤2:=by omega
  rcases Nat.le_succ_iff.mp hle2 with hle1 | hc2
  ·rcases Nat.le_succ_iff.mp hle1 with hc0 | hc1
   ·
    have hTe : T=∅:=card_eq_zero.mp (Nat.eq_zero_of_le_zero hc0)
    exact hno_cover3 {x} ∅ ∅ (fun u hu v hv=>by simp at hu hv;rw [hu,hv];exact G.loopless.irrefl x)
     (by simp) (by simp) fun s hs=>Or.inl (mem_singleton.mpr (hTinter s hs (by simp [hTe])))
   ·
    rcases card_eq_one.mp hc1 with ⟨a,rfl⟩
    have haNx : a∈Nx:=hTsub (mem_singleton_self a)
    have hSsub : ∀ s∈S,s∈({x} : Finset V)∨s∈Nx∨s∈(∅ : Finset V):=fun s hs=>by
     by_cases hsx : s=x
     ·exact Or.inl (mem_singleton.mpr hsx)
     ·by_cases hsa : s=a
      ·exact Or.inr (Or.inl (hsa ▸ haNx))
      ·have hna : ¬ G.Adj a s:=fun h=>hsx (hTinter s hs (by simpa using h))
       rcases hMax.2 a (hNx_sub haNx) s hs (Ne.symm hsa) hna with ⟨z,hzS,haz,hsz⟩
       have hzx : z=x:=hTinter z hzS (by simpa using haz)
       exact Or.inr (Or.inl (mem_filter.mpr ⟨hs,(hzx ▸ hsz).symm⟩))
    exact hno_cover3 {x} Nx ∅
     (fun u hu v hv=>by simp at hu hv;rw [hu,hv];exact G.loopless.irrefl x)
     hNx_ind (by simp) hSsub
  ·
   rcases card_eq_two.mp hc2 with ⟨a,b,hab,rfl⟩
   have haNx : a∈Nx:=hTsub (by simp);have hbNx : b∈Nx:=hTsub (by simp)
   have haS : a∈S:=hNx_sub haNx;have hbS : b∈S:=hNx_sub hbNx
   let Na:=S.filter (G.Adj a)
   let Nb:=S.filter (G.Adj b)
   have hNa_ind : ∀ u∈Na,∀ v∈Na,¬ G.Adj u v:=fun u hu v hv huv =>
    hMax.1 a haS u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
     ⟨(mem_filter.mp hu).2,huv,(mem_filter.mp hv).2.symm⟩
   have hNb_ind : ∀ u∈Nb,∀ v∈Nb,¬ G.Adj u v:=fun u hu v hv huv =>
    hMax.1 b hbS u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
     ⟨(mem_filter.mp hu).2,huv,(mem_filter.mp hv).2.symm⟩
   let Q : Finset V:=S \ (Nx ∪ Na ∪ Nb)
   have hpt : ∀ s∈S,
     (if G.Adj x s then w s else 0)+(if G.Adj a s then w s else 0)+(if G.Adj b s then w s else 0) +
     (if s∈Q then w s else 0)≤w s+(if s=x then w s else 0):=by
    intro s hs
    have hws:=hw_nn s hs
    by_cases hsx : s=x
    ·subst s
     rw [if_neg (G.loopless.irrefl x),if_pos (mem_filter.mp haNx).2.symm,
       if_pos (mem_filter.mp hbNx).2.symm,if_pos rfl]
     have hxnQ : x∉Q:=fun h=>by
      have:=(mem_sdiff.mp h).2
      exact this (mem_union_left _ (mem_union_right _
       (mem_filter.mpr ⟨hxS,(mem_filter.mp haNx).2.symm⟩)))
     rw [if_neg hxnQ];linarith
    ·rw [if_neg hsx]
     by_cases h1 : G.Adj x s
     ·have h2 : ¬ G.Adj a s:=fun h=>hMax.1 x hxS a haS s hs ⟨(mem_filter.mp haNx).2,h,h1.symm⟩
      have h3 : ¬ G.Adj b s:=fun h=>hMax.1 x hxS b hbS s hs ⟨(mem_filter.mp hbNx).2,h,h1.symm⟩
      have hnq : s∉Q:=fun h=>(mem_sdiff.mp h).2
       (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs,h1⟩)))
      rw [if_pos h1,if_neg h2,if_neg h3,if_neg hnq];linarith
     ·by_cases h2 : G.Adj a s
      ·have h3 : ¬ G.Adj b s:=fun h=>hsx (hTinter s hs fun y hy=>by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl | rfl;exact h2;exact h)
       have hnq : s∉Q:=fun h=>(mem_sdiff.mp h).2
        (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,h2⟩)))
       rw [if_neg h1,if_pos h2,if_neg h3,if_neg hnq];linarith
      ·by_cases h3 : G.Adj b s
       ·have hnq : s∉Q:=fun h=>(mem_sdiff.mp h).2
         (mem_union_right _ (mem_filter.mpr ⟨hs,h3⟩))
        rw [if_neg h1,if_neg h2,if_pos h3,if_neg hnq];linarith
       ·rw [if_neg h1,if_neg h2,if_neg h3];split_ifs<;>linarith
   have hsum_pt:=sum_le_sum hpt
   simp only [sum_add_distrib,hreg x hxS,hreg a haS,hreg b hbS,hw_sum] at hsum_pt
   have hQx : (∑ s∈S,if s=x then w s else 0)=w x:=by rw [sum_ite_eq',if_pos hxS]
   have hQsum : (∑ s∈S,if s∈Q then w s else 0)=∑ s∈Q,w s:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Finset.sdiff_subset]
   rw [hQx,hQsum] at hsum_pt
   have hQlt : (∑ s∈Q,w s) < w x:=by linarith
   have hQemp : Q=∅:=by
    by_contra hne
    rcases nonempty_iff_ne_empty.mpr hne with ⟨q,hqQ⟩
    have hqS : q∈S:=(mem_sdiff.mp hqQ).1
    have hle1 : w q≤∑ s∈Q,w s:=single_le_sum (fun s hs=>hw_nn s (mem_sdiff.mp hs).1) hqQ
    linarith [hx_min q hqS]
   exact hno_cover3 Nx Na Nb hNx_ind hNa_ind hNb_ind fun s hs=>by
    by_contra hnot;push Not at hnot
    have hmem : s∈Q:=mem_sdiff.mpr ⟨hs,by simp [hnot]⟩
    rw [hQemp] at hmem;exact notMem_empty _ hmem
 rcases Finset.card_eq_three.mp hTcard_eq3 with ⟨a,b,c,hab,hac,hbc,hTeq⟩
 subst hTeq
 have haNx : a∈Nx:=hTsub (by simp)
 have hbNx : b∈Nx:=hTsub (by simp)
 have hcNx : c∈Nx:=hTsub (by simp)
 have haS : a∈S:=hNx_sub haNx;have hbS : b∈S:=hNx_sub hbNx;have hcS : c∈S:=hNx_sub hcNx
 have hxa : G.Adj x a:=(mem_filter.mp haNx).2
 have hxb : G.Adj x b:=(mem_filter.mp hbNx).2
 have hxc : G.Adj x c:=(mem_filter.mp hcNx).2
 have habc_inter : ∀ z∈S,G.Adj a z→ G.Adj b z→ G.Adj c z→ z=x:=fun z hzS haz hbz hcz =>
  hTinter z hzS fun y hy=>by
   simp only [mem_insert,mem_singleton] at hy
   rcases hy with rfl | rfl | rfl;exact haz;exact hbz;exact hcz
 let R : Finset V:=S.filter fun r=>(G.Adj a r∧G.Adj b r)∨(G.Adj a r∧G.Adj c r)∨(G.Adj b r∧G.Adj c r)
 let U : Finset V:=(S.filter fun r=>G.Adj b r∧G.Adj c r).erase x
 let Vset : Finset V:=(S.filter fun r=>G.Adj a r∧G.Adj c r).erase x
 let W : Finset V:=(S.filter fun r=>G.Adj a r∧G.Adj b r).erase x
 let X : Finset V:=(S.filter (G.Adj a)) \ R
 let Y : Finset V:=(S.filter (G.Adj b)) \ R
 let Z : Finset V:=(S.filter (G.Adj c)) \ R
 have hR_sub : R⊆S:=filter_subset _ _
 have hR_ind : ∀ r1∈R,∀ r2∈R,¬ G.Adj r1 r2:=by
  intro r1 hr1 r2 hr2 h12
  rcases mem_filter.mp hr1 with ⟨hr1S,h1⟩
  rcases mem_filter.mp hr2 with ⟨hr2S,h2⟩
  rcases h1 with ⟨ha1,hb1⟩ | ⟨ha1,hc1⟩ | ⟨hb1,hc1⟩ <;>
  rcases h2 with ⟨ha2,hb2⟩ | ⟨ha2,hc2⟩ | ⟨hb2,hc2⟩
  all_goals first
   | exact hMax.1 a haS r1 hr1S r2 hr2S ⟨ha1,h12,ha2.symm⟩
   | exact hMax.1 b hbS r1 hr1S r2 hr2S ⟨hb1,h12,hb2.symm⟩
   | exact hMax.1 c hcS r1 hr1S r2 hr2S ⟨hc1,h12,hc2.symm⟩
 let Q : Finset V:=S.filter fun s=>¬ G.Adj x s∧¬ G.Adj a s∧¬ G.Adj b s∧¬ G.Adj c s
 have hpt2 : ∀ s∈S,
   (if G.Adj x s then w s else 0)+(if G.Adj a s then w s else 0) +
   (if G.Adj b s then w s else 0)+(if G.Adj c s then w s else 0) +
   (if s∈Q then w s else 0) =
   w s+(if s∈R then w s else 0)+(if s=x then w s else 0):=by
  intro s hs
  by_cases hsx : s=x
  ·subst s
   have hxR : x∈R:=mem_filter.mpr ⟨hxS,Or.inl ⟨hxa.symm,hxb.symm⟩⟩
   have hxnQ : x∉Q:=fun h=>(mem_filter.mp h).2.2.1 hxa.symm
   rw [if_neg (G.loopless.irrefl x),if_pos hxa.symm,if_pos hxb.symm,if_pos hxc.symm,
     if_neg hxnQ,if_pos hxR,if_pos rfl];ring
  ·rw [if_neg hsx]
   by_cases h1 : G.Adj x s
   ·have h2 : ¬ G.Adj a s:=fun h=>hMax.1 x hxS a haS s hs ⟨hxa,h,h1.symm⟩
    have h3 : ¬ G.Adj b s:=fun h=>hMax.1 x hxS b hbS s hs ⟨hxb,h,h1.symm⟩
    have h4 : ¬ G.Adj c s:=fun h=>hMax.1 x hxS c hcS s hs ⟨hxc,h,h1.symm⟩
    have hnR : s∉R:=by simp [R,h2,h3,h4]
    have hnQ : s∉Q:=by simp [Q,h1]
    rw [if_pos h1,if_neg h2,if_neg h3,if_neg h4,if_neg hnQ,if_neg hnR];ring
   ·by_cases h2 : G.Adj a s<;>by_cases h3 : G.Adj b s<;>by_cases h4 : G.Adj c s
    ·exact (hsx (habc_inter s hs h2 h3 h4)).elim
    ·have hR : s∈R:=mem_filter.mpr ⟨hs,Or.inl ⟨h2,h3⟩⟩
     have hnQ : s∉Q:=by simp [Q,h2]
     rw [if_neg h1,if_pos h2,if_pos h3,if_neg h4,if_neg hnQ,if_pos hR];ring
    ·have hR : s∈R:=mem_filter.mpr ⟨hs,Or.inr (Or.inl ⟨h2,h4⟩)⟩
     have hnQ : s∉Q:=by simp [Q,h2]
     rw [if_neg h1,if_pos h2,if_neg h3,if_pos h4,if_neg hnQ,if_pos hR];ring
    ·have hnR : s∉R:=by simp [R,h3,h4]
     have hnQ : s∉Q:=by simp [Q,h2]
     rw [if_neg h1,if_pos h2,if_neg h3,if_neg h4,if_neg hnQ,if_neg hnR];ring
    ·have hR : s∈R:=mem_filter.mpr ⟨hs,Or.inr (Or.inr ⟨h3,h4⟩)⟩
     have hnQ : s∉Q:=by simp [Q,h3]
     rw [if_neg h1,if_neg h2,if_pos h3,if_pos h4,if_neg hnQ,if_pos hR];ring
    ·have hnR : s∉R:=by simp [R,h2,h4]
     have hnQ : s∉Q:=by simp [Q,h3]
     rw [if_neg h1,if_neg h2,if_pos h3,if_neg h4,if_neg hnQ,if_neg hnR];ring
    ·have hnR : s∉R:=by simp [R,h2,h3]
     have hnQ : s∉Q:=by simp [Q,h4]
     rw [if_neg h1,if_neg h2,if_neg h3,if_pos h4,if_neg hnQ,if_neg hnR];ring
    ·have hnR : s∉R:=by simp [R,h2,h3,h4]
     have hQ : s∈Q:=mem_filter.mpr ⟨hs,h1,h2,h3,h4⟩
     rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos hQ,if_neg hnR];ring
 have hsum2 : 4*δ+(∑ s∈Q,w s)=1+(∑ r∈R,w r)+w x:=by
  have h:=sum_congr rfl hpt2
  simp only [sum_add_distrib,hreg x hxS,hreg a haS,hreg b hbS,hreg c hcS,hw_sum] at h
  have hQx : (∑ s∈S,if s=x then w s else 0)=w x:=by rw [sum_ite_eq',if_pos hxS]
  have hQR : (∑ s∈S,if s∈R then w s else 0)=∑ r∈R,w r:=by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hR_sub]
  have hQQ : (∑ s∈S,if s∈Q then w s else 0)=∑ s∈Q,w s:=by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
  rw [hQx,hQR,hQQ] at h;linarith
 have hR_le_δ : (∑ r∈R,w r)≤δ:=stable_weight_le_deg G S hMax w δ hδ hw_nn hw_sum hreg R hR_sub hR_ind
 have hQemp : Q=∅:=by
  by_contra hne
  rcases nonempty_iff_ne_empty.mpr hne with ⟨q,hqQ⟩
  have hqS : q∈S:=(mem_filter.mp hqQ).1
  have hle1 : w q≤∑ s∈Q,w s:=single_le_sum (fun s hs=>hw_nn s (mem_filter.mp hs).1) hqQ
  linarith [hx_min q hqS]
 have hR_wt : (∑ r∈R,w r)=4*δ - 1 - w x:=by rw [hQemp,sum_empty] at hsum2;linarith
 have hR_max : ∀ q∈S,q∉R→ ∃ r∈R,G.Adj q r:=by
  intro q hqS hqnR
  by_contra hno;push Not at hno
  have hind : ∀ u∈insert q R,∀ v∈insert q R,¬ G.Adj u v:=by
   intro u hu v hv huv
   simp only [mem_insert] at hu hv
   rcases hu with rfl | huR<;>rcases hv with rfl | hvR
   ·exact G.loopless.irrefl _ huv
   ·exact hno v hvR huv
   ·exact hno u huR huv.symm
   ·exact hR_ind u huR v hvR huv
  have hle:=stable_weight_le_deg G S hMax w δ hδ hw_nn hw_sum hreg (insert q R)
   (insert_subset hqS hR_sub) hind
  rw [sum_insert hqnR,hR_wt] at hle
  linarith [hx_min q hqS]
 have hPart_cover : ∀ s∈S,s∈Nx∨s∈R∨s∈X∨s∈Y∨s∈Z:=by
  intro s hs
  by_cases h1 : G.Adj x s
  ·exact Or.inl (mem_filter.mpr ⟨hs,h1⟩)
  ·by_cases hR : s∈R
   ·exact Or.inr (Or.inl hR)
   ·by_cases h2 : G.Adj a s
    ·exact Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,h2⟩,hR⟩)))
    ·by_cases h3 : G.Adj b s
     ·exact Or.inr (Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,h3⟩,hR⟩))))
     ·by_cases h4 : G.Adj c s
      ·exact Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,h4⟩,hR⟩))))
      ·exfalso
       have hmem : s∈Q:=mem_filter.mpr ⟨hs,h1,h2,h3,h4⟩
       rw [hQemp] at hmem;exact notMem_empty _ hmem
 have hR_cover : ∀ r∈R,r=x∨r∈U∨r∈Vset∨r∈W:=by
  intro r hr
  by_cases hrx : r=x
  ·exact Or.inl hrx
  ·rcases mem_filter.mp hr with ⟨hrS,h1 | h2 | h3⟩
   ·exact Or.inr (Or.inr (Or.inr (mem_erase.mpr ⟨hrx,mem_filter.mpr ⟨hrS,h1⟩⟩)))
   ·exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨hrx,mem_filter.mpr ⟨hrS,h2⟩⟩)))
   ·exact Or.inr (Or.inl (mem_erase.mpr ⟨hrx,mem_filter.mpr ⟨hrS,h3⟩⟩))
 have hUne : U.Nonempty:=by
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hmem : ({b,c} : Finset V)∈fam1:=by
   refine mem_filter.mpr ⟨mem_powerset.mpr (fun y hy=>?_),fun z hzS hz=>?_⟩
   ·simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl;exact hbNx;exact hcNx
   ·by_contra hzx
    have hzU : z∈U:=mem_erase.mpr ⟨hzx,mem_filter.mpr ⟨hzS,hz b (by simp),hz c (by simp)⟩⟩
    rw [hemp] at hzU;exact notMem_empty _ hzU
  have hle:=hTmin _ hmem
  have hc2 : ({b,c} : Finset V).card=2:=Finset.card_pair hbc
  have hc3 : ({a,b,c} : Finset V).card=3:=by
   rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
  omega
 have hVne : Vset.Nonempty:=by
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hmem : ({a,c} : Finset V)∈fam1:=by
   refine mem_filter.mpr ⟨mem_powerset.mpr (fun y hy=>?_),fun z hzS hz=>?_⟩
   ·simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl;exact haNx;exact hcNx
   ·by_contra hzx
    have hzV : z∈Vset:=mem_erase.mpr ⟨hzx,mem_filter.mpr ⟨hzS,hz a (by simp),hz c (by simp)⟩⟩
    rw [hemp] at hzV;exact notMem_empty _ hzV
  have hle:=hTmin _ hmem
  have hc2 : ({a,c} : Finset V).card=2:=Finset.card_pair hac
  have hc3 : ({a,b,c} : Finset V).card=3:=by
   rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
  omega
 have hWne : W.Nonempty:=by
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hmem : ({a,b} : Finset V)∈fam1:=by
   refine mem_filter.mpr ⟨mem_powerset.mpr (fun y hy=>?_),fun z hzS hz=>?_⟩
   ·simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl;exact haNx;exact hbNx
   ·by_contra hzx
    have hzW : z∈W:=mem_erase.mpr ⟨hzx,mem_filter.mpr ⟨hzS,hz a (by simp),hz b (by simp)⟩⟩
    rw [hemp] at hzW;exact notMem_empty _ hzW
  have hle:=hTmin _ hmem
  have hc2 : ({a,b} : Finset V).card=2:=Finset.card_pair hab
  have hc3 : ({a,b,c} : Finset V).card=3:=by
   rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
  omega
 rcases Finset.exists_max_image U (fun r=>∑ s∈X.filter (G.Adj r),w s) hUne with ⟨u,huU,hu_max⟩
 rcases Finset.exists_max_image Vset (fun r=>∑ s∈Y.filter (G.Adj r),w s) hVne with ⟨v,hvV,hv_max⟩
 rcases Finset.exists_max_image W (fun r=>∑ s∈Z.filter (G.Adj r),w s) hWne with ⟨w0,hwW,hw_max⟩
 have hClaim45_sym : ∀ (a1 b1 c1 : V) (U1 X1 Y1 Z1 : Finset V) (u1 : V),
   a1∈Nx→ b1∈Nx→ c1∈Nx →
   U1=(S.filter fun r=>G.Adj b1 r∧G.Adj c1 r).erase x →
   X1=(S.filter (G.Adj a1)) \ R →
   Y1=(S.filter (G.Adj b1)) \ R →
   Z1=(S.filter (G.Adj c1)) \ R →
   (∀ r∈U1,r∈R) →
   (∀ r∈R,¬ G.Adj a1 r→ G.Adj b1 r∧G.Adj c1 r) →
   (∀ s∈S,s∈Nx∨s∈R∨s∈X1∨s∈Y1∨s∈Z1) →
   u1∈U1 →
   (∀ r∈U1,(∑ s∈X1.filter (G.Adj r),w s)≤∑ s∈X1.filter (G.Adj u1),w s) →
   (∀ p∈Nx,G.Adj p u1→ ∀ u'∈U1,G.Adj p u')∧(∀ x'∈X1,G.Adj u1 x'):=by
  intro a1 b1 c1 U1 X1 Y1 Z1 u1 ha1 hb1 hc1 hU1 hX1 hY1 hZ1 hU1R hR_miss hcov1 hu1U hu1_max
  have ha1S:=hNx_sub ha1;have hb1S:=hNx_sub hb1;have hc1S:=hNx_sub hc1
  have hX1sub : X1⊆S:=by rw [hX1];exact Finset.sdiff_subset.trans (filter_subset _ _)
  have hno_U1Y1 : ∀ r∈U1,∀ y'∈Y1,¬ G.Adj r y':=fun r hr y' hy' h=>by
   rw [hU1] at hr;rw [hY1] at hy'
   exact hMax.1 b1 hb1S r (mem_filter.mp (mem_erase.mp hr).2).1
    y' (mem_filter.mp (mem_sdiff.mp hy').1).1
    ⟨(mem_filter.mp (mem_erase.mp hr).2).2.1,h,
     (mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
  have hno_U1Z1 : ∀ r∈U1,∀ z'∈Z1,¬ G.Adj r z':=fun r hr z' hz' h=>by
   rw [hU1] at hr;rw [hZ1] at hz'
   exact hMax.1 c1 hc1S r (mem_filter.mp (mem_erase.mp hr).2).1
    z' (mem_filter.mp (mem_sdiff.mp hz').1).1
    ⟨(mem_filter.mp (mem_erase.mp hr).2).2.2,h,
     (mem_filter.mp (mem_sdiff.mp hz').1).2.symm⟩
  have hX1_ind : ∀ x1∈X1,∀ x2∈X1,¬ G.Adj x1 x2:=fun x1 hx1 x2 hx2 h=>by
   rw [hX1] at hx1 hx2
   exact hMax.1 a1 ha1S x1 (mem_filter.mp (mem_sdiff.mp hx1).1).1
    x2 (mem_filter.mp (mem_sdiff.mp hx2).1).1
    ⟨(mem_filter.mp (mem_sdiff.mp hx1).1).2,h,
     (mem_filter.mp (mem_sdiff.mp hx2).1).2.symm⟩
  have hC4 : ∀ p∈Nx,G.Adj p u1→ ∀ u'∈U1,G.Adj p u':=by
   intro p hpNx hpu1 u' hu'U
   by_contra hnpu'
   have hpS:=hNx_sub hpNx
   have hu1S:=hR_sub (hU1R u1 hu1U);have hu'S:=hR_sub (hU1R u' hu'U)
   have hpu'_ne : p≠u':=fun h=>hR_ind u1 (hU1R u1 hu1U) u' (hU1R u' hu'U) (h ▸ hpu1.symm)
   rcases hMax.2 p hpS u' hu'S hpu'_ne hnpu' with ⟨x',hx'S,hpx',hu'x'⟩
   have hx'X : x'∈X1:=by
    rcases hcov1 x' hx'S with h | h | h | h | h
    ·exact (hNx_ind p hpNx x' h hpx').elim
    ·exact (hR_ind u' (hU1R u' hu'U) x' h hu'x').elim
    ·exact h
    ·exact (hno_U1Y1 u' hu'U x' h hu'x').elim
    ·exact (hno_U1Z1 u' hu'U x' h hu'x').elim
   have hnu1x' : ¬ G.Adj u1 x':=fun h=>hMax.1 p hpS u1 hu1S x' hx'S ⟨hpu1,h,hpx'.symm⟩
   have hx''_ex : ∃ x''∈X1,G.Adj u1 x''∧¬ G.Adj u' x'':=by
    by_contra hsub;push Not at hsub
    have hss : X1.filter (G.Adj u1) ⊂ X1.filter (G.Adj u'):=by
     rw [Finset.ssubset_iff_subset_ne]
     refine ⟨fun s hs=>?_,fun heq=>?_⟩
     ·rcases mem_filter.mp hs with ⟨hsX,hu1s⟩
      exact mem_filter.mpr ⟨hsX,hsub s hsX hu1s⟩
     ·have hm : x'∈X1.filter (G.Adj u'):=mem_filter.mpr ⟨hx'X,hu'x'⟩
      rw [← heq] at hm;exact hnu1x' (mem_filter.mp hm).2
    have hlt : (∑ s∈X1.filter (G.Adj u1),w s) < ∑ s∈X1.filter (G.Adj u'),w s:=by
     have hsub' : X1.filter (G.Adj u1)⊆(X1.filter (G.Adj u')).erase x':=fun s hs=>by
      rcases mem_filter.mp hs with ⟨hsX,hu1s⟩
      refine mem_erase.mpr ⟨fun h=>hnu1x' (h ▸ hu1s),mem_filter.mpr ⟨hsX,hsub s hsX hu1s⟩⟩
     have h1 : (∑ s∈X1.filter (G.Adj u1),w s)≤∑ s∈(X1.filter (G.Adj u')).erase x',w s :=
      sum_le_sum_of_subset_of_nonneg hsub' fun s hs _=>hw_nn s (hX1sub (mem_filter.mp (mem_erase.mp hs).2).1)
     have h2 : (∑ s∈(X1.filter (G.Adj u')).erase x',w s)+w x'=∑ s∈X1.filter (G.Adj u'),w s :=
      Finset.sum_erase_add _ _ (mem_filter.mpr ⟨hx'X,hu'x'⟩)
     linarith [hw_pos x' hx'S]
    linarith [hu1_max u' hu'U]
   rcases hx''_ex with ⟨x'',hx''X,hu1x'',hnu'x''⟩
   have hx''S:=hX1sub hx''X
   have hu'x''_ne : u'≠x'':=fun h=>hR_ind u1 (hU1R u1 hu1U) u' (hU1R u' hu'U) (h ▸ hu1x'')
   rcases hMax.2 u' hu'S x'' hx''S hu'x''_ne hnu'x'' with ⟨q,hqS,hu'q,hx''q⟩
   have hqNx : q∈Nx:=by
    rcases hcov1 q hqS with h | h | h | h | h
    ·exact h
    ·exact (hR_ind u' (hU1R u' hu'U) q h hu'q).elim
    ·exact (hX1_ind x'' hx''X q h hx''q).elim
    ·exact (hno_U1Y1 u' hu'U q h hu'q).elim
    ·exact (hno_U1Z1 u' hu'U q h hu'q).elim
   have hu1u'_ne : u1≠u':=fun h=>hnpu' (h ▸ hpu1)
   have hpq_ne : p≠q:=fun h=>hMax.1 u1 hu1S p hpS x'' hx''S ⟨hpu1.symm,h ▸ hx''q.symm,hu1x''.symm⟩
   have hx'x''_ne : x'≠x'':=fun h=>hnu1x' (h ▸ hu1x'')
   let cyc : Fin 6→ V:=![u1,p,x',u',q,x'']
   have hcyc_S : ∀ i : Fin 6,cyc i∈S:=fun i=>by fin_cases i<;>assumption
   have hdisj_NR : ∀ r∈R,∀ s∈Nx,r≠s:=fun r hr s hs h=>by
    subst h
    rcases mem_filter.mp hr with ⟨hrS,h1 | h2 | h3⟩
    ·exact hMax.1 x hxS a haS r hrS ⟨hxa,h1.1,(mem_filter.mp hs).2.symm⟩
    ·exact hMax.1 x hxS a haS r hrS ⟨hxa,h2.1,(mem_filter.mp hs).2.symm⟩
    ·exact hMax.1 x hxS b hbS r hrS ⟨hxb,h3.1,(mem_filter.mp hs).2.symm⟩
   have hdisj_NX : ∀ s∈Nx,∀ t∈X1,s≠t:=fun s hs t ht h=>by
    subst h;rw [hX1] at ht
    exact hMax.1 x hxS a1 ha1S s (hNx_sub hs)
     ⟨(mem_filter.mp ha1).2,(mem_filter.mp (mem_sdiff.mp ht).1).2,
      (mem_filter.mp hs).2.symm⟩
   have hdisj_RX : ∀ r∈R,∀ t∈X1,r≠t:=fun r hr t ht h=>by
    subst h;rw [hX1] at ht;exact (mem_sdiff.mp ht).2 hr
   have hcyc_inj : Function.Injective cyc:=by
    have hlt : ∀ i j : Fin 6,i < j→ cyc i≠cyc j:=by
     intro i j hij
     fin_cases i<;>fin_cases j<;>simp at hij
     ·exact hdisj_NR _ (hU1R _ hu1U) _ hpNx
     ·exact hdisj_RX _ (hU1R _ hu1U) _ hx'X
     ·exact hu1u'_ne
     ·exact hdisj_NR _ (hU1R _ hu1U) _ hqNx
     ·exact hdisj_RX _ (hU1R _ hu1U) _ hx''X
     ·exact hdisj_NX _ hpNx _ hx'X
     ·exact (hdisj_NR _ (hU1R _ hu'U) _ hpNx).symm
     ·exact hpq_ne
     ·exact hdisj_NX _ hpNx _ hx''X
     ·exact (hdisj_RX _ (hU1R _ hu'U) _ hx'X).symm
     ·exact (hdisj_NX _ hqNx _ hx'X).symm
     ·exact hx'x''_ne
     ·exact hdisj_NR _ (hU1R _ hu'U) _ hqNx
     ·exact hdisj_RX _ (hU1R _ hu'U) _ hx''X
     ·exact hdisj_NX _ hqNx _ hx''X
    intro i j h
    rcases lt_trichotomy i j with hij | rfl | hij
    ·exact absurd h (hlt i j hij)
    ·rfl
    ·exact absurd h.symm (hlt j i hij)
   have hcyc_adj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
    fin_cases i
    ·exact hpu1.symm
    ·exact hpx'
    ·exact hu'x'.symm
    ·exact hu'q
    ·exact hx''q.symm
    ·exact hu1x''.symm
   rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcyc_S hcyc_inj hcyc_adj with ⟨t,htS,hdom⟩
   rcases hdom with ⟨ht0,ht2,ht4⟩ | ⟨ht1,ht3,ht5⟩
   ·dsimp [cyc] at ht0 ht2 ht4
    rcases hcov1 t htS with h | h | h | h | h
    ·exact hNx_ind t h q hqNx ht4
    ·exact hR_ind t h u1 (hU1R u1 hu1U) ht0
    ·exact hX1_ind t h x' hx'X ht2
    ·exact hno_U1Y1 u1 hu1U t h ht0.symm
    ·exact hno_U1Z1 u1 hu1U t h ht0.symm
   ·dsimp [cyc] at ht1 ht3 ht5
    rcases hcov1 t htS with h | h | h | h | h
    ·exact hNx_ind t h p hpNx ht1
    ·exact hR_ind t h u' (hU1R u' hu'U) ht3
    ·exact hX1_ind t h x'' hx''X ht5
    ·exact hno_U1Y1 u' hu'U t h ht3.symm
    ·exact hno_U1Z1 u' hu'U t h ht3.symm
  refine ⟨hC4,?_⟩
  intro x' hx'X
  by_contra hnu1x'
  have hx'S:=hX1sub hx'X
  have hx'nR : x'∉R:=by rw [hX1] at hx'X;exact (mem_sdiff.mp hx'X).2
  have ha1x' : G.Adj a1 x':=by rw [hX1] at hx'X;exact (mem_filter.mp (mem_sdiff.mp hx'X).1).2
  rcases hR_max x' hx'S hx'nR with ⟨r,hrR,hx'r⟩
  have hrU1 : r∈U1:=by
   rw [hU1]
   have hrx : r≠x:=fun h=>by
    subst r;exact hMax.1 x hxS a1 ha1S x' hx'S ⟨(mem_filter.mp ha1).2,ha1x',hx'r⟩
   have hnar : ¬ G.Adj a1 r:=fun h=>hMax.1 a1 ha1S r (hR_sub hrR) x' hx'S ⟨h,hx'r.symm,ha1x'.symm⟩
   exact mem_erase.mpr ⟨hrx,mem_filter.mpr ⟨hR_sub hrR,hR_miss r hrR hnar⟩⟩
  have hu1x'_ne : u1≠x':=fun h=>hx'nR (h ▸ hU1R u1 hu1U)
  rcases hMax.2 u1 (hR_sub (hU1R u1 hu1U)) x' hx'S hu1x'_ne hnu1x' with ⟨p,hpS,hu1p,hx'p⟩
  have hpNx : p∈Nx:=by
   rcases hcov1 p hpS with h | h | h | h | h
   ·exact h
   ·exact (hR_ind u1 (hU1R u1 hu1U) p h hu1p).elim
   ·exact (hX1_ind x' hx'X p h hx'p).elim
   ·exact (hno_U1Y1 u1 hu1U p h hu1p).elim
   ·exact (hno_U1Z1 u1 hu1U p h hu1p).elim
  have hpr : G.Adj p r:=hC4 p hpNx hu1p.symm r hrU1
  exact hMax.1 p hpS x' hx'S r (hR_sub hrR) ⟨hx'p.symm,hx'r,hpr.symm⟩
 have hUR : ∀ r∈U,r∈R:=fun r hr=>by
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inr (Or.inr ⟨h1,h2⟩)⟩
 have hVR : ∀ r∈Vset,r∈R:=fun r hr=>by
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inr (Or.inl ⟨h1,h2⟩)⟩
 have hWR : ∀ r∈W,r∈R:=fun r hr=>by
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inl ⟨h1,h2⟩⟩
 rcases hClaim45_sym a b c U X Y Z u haNx hbNx hcNx rfl rfl rfl rfl hUR
  (fun r hr hna=>by rcases (mem_filter.mp hr).2 with ⟨h,_⟩ | ⟨h,_⟩ | h;exact (hna h).elim;exact (hna h).elim;exact h)
  hPart_cover huU hu_max with ⟨hC4_U,hC5_X⟩
 rcases hClaim45_sym b a c Vset Y X Z v hbNx haNx hcNx rfl rfl rfl rfl hVR
  (fun r hr hnb=>by rcases (mem_filter.mp hr).2 with ⟨_,h⟩ | h | ⟨h,_⟩;exact (hnb h).elim;exact h;exact (hnb h).elim)
  (fun s hs=>by rcases hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  hvV hv_max with ⟨hC4_V,hC5_Y⟩
 rcases hClaim45_sym c a b W Z X Y w0 hcNx haNx hbNx rfl rfl rfl rfl hWR
  (fun r hr hnc'=>by rcases (mem_filter.mp hr).2 with h | ⟨_,h⟩ | ⟨_,h⟩;exact h;exact (hnc' h).elim;exact (hnc' h).elim)
  (fun s hs=>by rcases hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h)))
  hwW hw_max with ⟨hC4_W,hC5_Z⟩
 have hXsub : X⊆S:=Finset.sdiff_subset.trans (filter_subset _ _)
 have hYsub : Y⊆S:=Finset.sdiff_subset.trans (filter_subset _ _)
 have hZsub : Z⊆S:=Finset.sdiff_subset.trans (filter_subset _ _)
 have huS : u∈S:=hR_sub (hUR u huU);have hvS : v∈S:=hR_sub (hVR v hvV);have hwS : w0∈S:=hR_sub (hWR w0 hwW)
 have hno_VX : ∀ v'∈Vset,∀ x'∈X,¬ G.Adj v' x':=fun v' hv' x' hx' h =>
  hMax.1 a haS v' (hR_sub (hVR v' hv')) x' (hXsub hx')
   ⟨(mem_filter.mp (mem_erase.mp hv').2).2.1,h,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
 have hno_WX : ∀ w'∈W,∀ x'∈X,¬ G.Adj w' x':=fun w' hw' x' hx' h =>
  hMax.1 a haS w' (hR_sub (hWR w' hw')) x' (hXsub hx')
   ⟨(mem_filter.mp (mem_erase.mp hw').2).2.1,h,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
 have hno_UY : ∀ u'∈U,∀ y'∈Y,¬ G.Adj u' y':=fun u' hu' y' hy' h =>
  hMax.1 b hbS u' (hR_sub (hUR u' hu')) y' (hYsub hy')
   ⟨(mem_filter.mp (mem_erase.mp hu').2).2.1,h,(mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
 have hno_WY : ∀ w'∈W,∀ y'∈Y,¬ G.Adj w' y':=fun w' hw' y' hy' h =>
  hMax.1 b hbS w' (hR_sub (hWR w' hw')) y' (hYsub hy')
   ⟨(mem_filter.mp (mem_erase.mp hw').2).2.2,h,(mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
 have hno_UZ : ∀ u'∈U,∀ z'∈Z,¬ G.Adj u' z':=fun u' hu' z' hz' h =>
  hMax.1 c hcS u' (hR_sub (hUR u' hu')) z' (hZsub hz')
   ⟨(mem_filter.mp (mem_erase.mp hu').2).2.2,h,(mem_filter.mp (mem_sdiff.mp hz').1).2.symm⟩
 have hno_VZ : ∀ v'∈Vset,∀ z'∈Z,¬ G.Adj v' z':=fun v' hv' z' hz' h =>
  hMax.1 c hcS v' (hR_sub (hVR v' hv')) z' (hZsub hz')
   ⟨(mem_filter.mp (mem_erase.mp hv').2).2.2,h,(mem_filter.mp (mem_sdiff.mp hz').1).2.symm⟩
 have hXind : ∀ x1∈X,∀ x2∈X,¬ G.Adj x1 x2:=fun x1 h1 x2 h2 h =>
  hMax.1 a haS x1 (hXsub h1) x2 (hXsub h2) ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
 have hYind : ∀ y1∈Y,∀ y2∈Y,¬ G.Adj y1 y2:=fun y1 h1 y2 h2 h =>
  hMax.1 b hbS y1 (hYsub h1) y2 (hYsub h2) ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
 have hClaim6 : ∀ y∈S,G.Adj u y→ G.Adj v y→ G.Adj w0 y→ y∈Nx∧∀ r∈R,G.Adj y r:=by
  intro y hyS huy hvy hwy
  have hyNx : y∈Nx:=by
   rcases hPart_cover y hyS with h | h | h | h | h
   ·exact h
   ·exact (hR_ind u (hUR u huU) y h huy).elim
   ·exact (hno_VX v hvV y h hvy).elim
   ·exact (hno_UY u huU y h huy).elim
   ·exact (hno_UZ u huU y h huy).elim
  refine ⟨hyNx,fun r hrR=>?_⟩
  rcases hR_cover r hrR with rfl | hrU | hrV | hrW
  ·exact (mem_filter.mp hyNx).2.symm
  ·exact hC4_U y hyNx huy.symm r hrU
  ·exact hC4_V y hyNx hvy.symm r hrV
  ·exact hC4_W y hyNx hwy.symm r hrW
 have hClaim7 : ∀ p∈Nx,(G.Adj p u∧G.Adj p v)∨(G.Adj p u∧G.Adj p w0)∨(G.Adj p v∧G.Adj p w0):=by
  by_cases hdom : ∃ y∈S,∀ r∈R,G.Adj y r
  ·
   rcases hdom with ⟨y,hyS,hydom⟩
   have hyu : G.Adj y u:=hydom u (hUR u huU)
   have hyv : G.Adj y v:=hydom v (hVR v hvV)
   have hyw : G.Adj y w0:=hydom w0 (hWR w0 hwW)
   have hyNx : y∈Nx:=(hClaim6 y hyS hyu.symm hyv.symm hyw.symm).1
   have hdom_sym : ∀ (u1 v1 : V) (U1 V1 X1 Y1 Z1 : Finset V),
     u1∈U1→ v1∈V1 →
     (∀ r∈U1,r∈R)→ (∀ r∈V1,r∈R) →
     X1⊆S→ Y1⊆S →
     (∀ s∈S,s∈Nx∨s∈R∨s∈X1∨s∈Y1∨s∈Z1) →
     (∀ x1∈X1,∀ x2∈X1,¬ G.Adj x1 x2) →
     (∀ y1∈Y1,∀ y2∈Y1,¬ G.Adj y1 y2) →
     (∀ r∈U1,∀ t∈Y1,¬ G.Adj r t) →
     (∀ r∈U1,∀ t∈Z1,¬ G.Adj r t) →
     (∀ r∈V1,∀ t∈X1,¬ G.Adj r t) →
     (∀ r∈V1,∀ t∈Z1,¬ G.Adj r t) →
     (∀ x'∈X1,G.Adj u1 x')→ (∀ y'∈Y1,G.Adj v1 y') →
     (∀ r∈R,∀ x'∈X1,∀ y'∈Y1,¬ (G.Adj r x'∧G.Adj r y')) →
     (∀ t∈Z1,¬ G.Adj y t) →
     G.Adj y u1→ G.Adj y v1 →
     ∀ p∈Nx,¬ G.Adj p u1→ ¬ G.Adj p v1→ False:=by
    intro u1 v1 U1 V1 X1 Y1 Z1 hu1 hv1 hU1R hV1R hX1S hY1S hcov1 hX1i hY1i hnUY hnUZ hnVX hnVZ hC5x hC5y hnoRXY hnoyZ hyu1 hyv1 p hpNx hnpu1 hnpv1
    have hpS:=hNx_sub hpNx
    have hu1S:=hR_sub (hU1R u1 hu1);have hv1S:=hR_sub (hV1R v1 hv1)
    have hpv1_ne : p≠v1:=fun h=>hNx_ind y hyNx p hpNx (h ▸ hyv1)
    rcases hMax.2 p hpS u1 hu1S (fun h=>hNx_ind y hyNx p hpNx (h ▸ hyu1)) hnpu1 with ⟨x',hx'S,hpx',hu1x'⟩
    rcases hMax.2 p hpS v1 hv1S hpv1_ne hnpv1 with ⟨y',hy'S,hpy',hv1y'⟩
    have hx'X : x'∈X1:=by
     rcases hcov1 x' hx'S with h | h | h | h | h
     ·exact (hNx_ind p hpNx x' h hpx').elim
     ·exact (hR_ind u1 (hU1R u1 hu1) x' h hu1x').elim
     ·exact h
     ·exact (hnUY u1 hu1 x' h hu1x').elim
     ·exact (hnUZ u1 hu1 x' h hu1x').elim
    have hy'Y : y'∈Y1:=by
     rcases hcov1 y' hy'S with h | h | h | h | h
     ·exact (hNx_ind p hpNx y' h hpy').elim
     ·exact (hR_ind v1 (hV1R v1 hv1) y' h hv1y').elim
     ·exact (hnVX v1 hv1 y' h hv1y').elim
     ·exact h
     ·exact (hnVZ v1 hv1 y' h hv1y').elim
    have hpy_ne : p≠y:=fun h=>hnpu1 (h ▸ hyu1)
    have hu1v1_ne : u1≠v1:=fun h=>hnVX v1 hv1 x' hx'X (h ▸ hu1x')
    have hx'y'_ne : x'≠y':=fun h=>hnUY u1 hu1 y' hy'Y (h ▸ hu1x')
    have hne_NR : ∀ s∈Nx,∀ r∈R,s≠r:=fun s hs r hr h=>by
     subst h;exact hNx_ind y hyNx s hs (hydom s hr)
    let cyc : Fin 6→ V:=![p,x',u1,y,v1,y']
    have hcyc_S : ∀ i : Fin 6,cyc i∈S:=fun i=>by fin_cases i<;>assumption
    have hx'nNx : x'∉Nx:=fun h=>hNx_ind p hpNx x' h hpx'
    have hy'nNx : y'∉Nx:=fun h=>hNx_ind p hpNx y' h hpy'
    have hx'nR : x'∉R:=fun h=>hR_ind u1 (hU1R u1 hu1) x' h hu1x'
    have hy'nR : y'∉R:=fun h=>hR_ind v1 (hV1R v1 hv1) y' h hv1y'
    have hcyc_inj : Function.Injective cyc:=by
     have hlt : ∀ i j : Fin 6,i < j→ cyc i≠cyc j:=by
      intro i j hij
      fin_cases i<;>fin_cases j<;>simp at hij<;>dsimp [cyc]
      ·exact fun h=>hx'nNx (h ▸ hpNx)
      ·exact hne_NR p hpNx u1 (hU1R u1 hu1)
      ·exact hpy_ne
      ·exact hne_NR p hpNx v1 (hV1R v1 hv1)
      ·exact fun h=>hy'nNx (h ▸ hpNx)
      ·exact fun h=>hx'nR (h.symm ▸ hU1R u1 hu1)
      ·exact fun h=>hx'nNx (h.symm ▸ hyNx)
      ·exact fun h=>hx'nR (h.symm ▸ hV1R v1 hv1)
      ·exact hx'y'_ne
      ·exact (hne_NR y hyNx u1 (hU1R u1 hu1)).symm
      ·exact hu1v1_ne
      ·exact fun h=>hy'nR (h ▸ hU1R u1 hu1)
      ·exact hne_NR y hyNx v1 (hV1R v1 hv1)
      ·exact fun h=>hy'nNx (h ▸ hyNx)
      ·exact fun h=>hy'nR (h ▸ hV1R v1 hv1)
     intro i j h
     rcases lt_trichotomy i j with hij | rfl | hij
     ·exact absurd h (hlt i j hij)
     ·rfl
     ·exact absurd h.symm (hlt j i hij)
    have hcyc_adj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
     fin_cases i
     ·exact hpx'
     ·exact hu1x'.symm
     ·exact hyu1.symm
     ·exact hyv1
     ·exact hv1y'
     ·exact hpy'.symm
    rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcyc_S hcyc_inj hcyc_adj with ⟨t,htS,hdom⟩
    rcases hdom with ⟨ht0,ht2,ht4⟩ | ⟨ht1,ht3,ht5⟩
    ·dsimp [cyc] at ht0 ht2 ht4
     rcases hcov1 t htS with h | h | h | h | h
     ·exact hNx_ind t h p hpNx ht0
     ·exact hR_ind t h u1 (hU1R u1 hu1) ht2
     ·exact hnVX v1 hv1 t h ht4.symm
     ·exact hnUY u1 hu1 t h ht2.symm
     ·exact hnUZ u1 hu1 t h ht2.symm
    ·dsimp [cyc] at ht1 ht3 ht5
     rcases hcov1 t htS with h | h | h | h | h
     ·exact hNx_ind t h y hyNx ht3
     ·exact hnoRXY t h x' hx'X y' hy'Y ⟨ht1,ht5⟩
     ·exact hX1i t h x' hx'X ht1
     ·exact hY1i t h y' hy'Y ht5
     ·exact hnoyZ t h ht3.symm
   have hZind : ∀ z1∈Z,∀ z2∈Z,¬ G.Adj z1 z2:=fun z1 h1 z2 h2 h =>
    hMax.1 c hcS z1 (hZsub h1) z2 (hZsub h2) ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
   have hno_R_XY : ∀ r∈R,∀ x'∈X,∀ y'∈Y,¬ (G.Adj r x'∧G.Adj r y'):=fun r hr x' hx' y' hy' ⟨hrx,hry⟩=>by
    rcases (mem_filter.mp hr).2 with ⟨har,_⟩ | ⟨har,_⟩ | ⟨hbr,_⟩
    ·exact hMax.1 a haS r (hR_sub hr) x' (hXsub hx') ⟨har,hrx,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
    ·exact hMax.1 a haS r (hR_sub hr) x' (hXsub hx') ⟨har,hrx,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
    ·exact hMax.1 b hbS r (hR_sub hr) y' (hYsub hy') ⟨hbr,hry,(mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
   have hno_R_XZ : ∀ r∈R,∀ x'∈X,∀ z'∈Z,¬ (G.Adj r x'∧G.Adj r z'):=fun r hr x' hx' z' hz' ⟨hrx,hrz⟩=>by
    rcases (mem_filter.mp hr).2 with ⟨har,_⟩ | ⟨har,_⟩ | ⟨_,hcr⟩
    ·exact hMax.1 a haS r (hR_sub hr) x' (hXsub hx') ⟨har,hrx,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
    ·exact hMax.1 a haS r (hR_sub hr) x' (hXsub hx') ⟨har,hrx,(mem_filter.mp (mem_sdiff.mp hx').1).2.symm⟩
    ·exact hMax.1 c hcS r (hR_sub hr) z' (hZsub hz') ⟨hcr,hrz,(mem_filter.mp (mem_sdiff.mp hz').1).2.symm⟩
   have hno_R_YZ : ∀ r∈R,∀ y'∈Y,∀ z'∈Z,¬ (G.Adj r y'∧G.Adj r z'):=fun r hr y' hy' z' hz' ⟨hry,hrz⟩=>by
    rcases (mem_filter.mp hr).2 with ⟨_,hbr⟩ | ⟨_,hcr⟩ | ⟨hbr,_⟩
    ·exact hMax.1 b hbS r (hR_sub hr) y' (hYsub hy') ⟨hbr,hry,(mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
    ·exact hMax.1 c hcS r (hR_sub hr) z' (hZsub hz') ⟨hcr,hrz,(mem_filter.mp (mem_sdiff.mp hz').1).2.symm⟩
    ·exact hMax.1 b hbS r (hR_sub hr) y' (hYsub hy') ⟨hbr,hry,(mem_filter.mp (mem_sdiff.mp hy').1).2.symm⟩
   have hno_y_X : ∀ t∈X,¬ G.Adj y t:=fun t ht h=>hMax.1 y hyS u huS t (hXsub ht) ⟨hyu,hC5_X t ht,h.symm⟩
   have hno_y_Y : ∀ t∈Y,¬ G.Adj y t:=fun t ht h=>hMax.1 y hyS v hvS t (hYsub ht) ⟨hyv,hC5_Y t ht,h.symm⟩
   have hno_y_Z : ∀ t∈Z,¬ G.Adj y t:=fun t ht h=>hMax.1 y hyS w0 hwS t (hZsub ht) ⟨hyw,hC5_Z t ht,h.symm⟩
   intro p hpNx
   by_cases hpu : G.Adj p u<;>by_cases hpv : G.Adj p v<;>by_cases hpw : G.Adj p w0
   ·exact Or.inl ⟨hpu,hpv⟩
   ·exact Or.inl ⟨hpu,hpv⟩
   ·exact Or.inr (Or.inl ⟨hpu,hpw⟩)
   ·exfalso
    exact hdom_sym v w0 Vset W Y Z X hvV hwW hVR hWR hYsub hZsub
     (fun s hs=>by rcases hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
     hYind hZind hno_VZ hno_VX hno_WY hno_WX hC5_Y hC5_Z hno_R_YZ hno_y_X hyv hyw p hpNx hpv hpw
   ·exact Or.inr (Or.inr ⟨hpv,hpw⟩)
   ·exfalso
    exact hdom_sym u w0 U W X Z Y huU hwW hUR hWR hXsub hZsub
     (fun s hs=>by rcases hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
     hXind hZind hno_UZ hno_UY hno_WX hno_WY hC5_X hC5_Z hno_R_XZ hno_y_Y hyu hyw p hpNx hpu hpw
   ·exfalso
    exact hdom_sym u v U Vset X Y Z huU hvV hUR hVR hXsub hYsub
     hPart_cover hXind hYind hno_UY hno_UZ hno_VX hno_VZ hC5_X hC5_Y hno_R_XY hno_y_Z hyu hyv p hpNx hpu hpv
   ·exfalso
    exact hdom_sym u v U Vset X Y Z huU hvV hUR hVR hXsub hYsub
     hPart_cover hXind hYind hno_UY hno_UZ hno_VX hno_VZ hC5_X hC5_Y hno_R_XY hno_y_Z hyu hyv p hpNx hpu hpv
  ·
   push Not at hdom
   have hno3 : ∀ s∈S,¬ (G.Adj u s∧G.Adj v s∧G.Adj w0 s):=fun s hs ⟨h1,h2,h3⟩=>by
    rcases hdom s hs with ⟨r,hrR,hnsr⟩
    exact hnsr ((hClaim6 s hs h1 h2 h3).2 r hrR)
   let Q' : Finset V:=Nx.filter fun p=>¬ ((G.Adj p u∧G.Adj p v)∨(G.Adj p u∧G.Adj p w0)∨(G.Adj p v∧G.Adj p w0))
   have hpt7 : ∀ s∈S,
     (if s∈R then w s else 0)+(if G.Adj u s then w s else 0) +
     (if G.Adj v s then w s else 0)+(if G.Adj w0 s then w s else 0) +
     (if s∈Q' then w s else 0)≤w s+(if s∈Nx then w s else 0):=by
    intro s hs
    have hws:=hw_nn s hs
    rcases hPart_cover s hs with hsNx | hsR | hsX | hsY | hsZ
    ·have hsnR : s∉R:=fun h=>hMax.1 x hxS a haS s hs (by
      rcases (mem_filter.mp h).2 with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h1,_⟩
      ·exact ⟨hxa,h1,(mem_filter.mp hsNx).2.symm⟩
      ·exact ⟨hxa,h1,(mem_filter.mp hsNx).2.symm⟩
      ·exact False.elim (hMax.1 x hxS b hbS s hs ⟨hxb,h1,(mem_filter.mp hsNx).2.symm⟩))
     rw [if_neg hsnR,if_pos hsNx]
     by_cases h1 : G.Adj u s<;>by_cases h2 : G.Adj v s<;>by_cases h3 : G.Adj w0 s
     ·exact (hno3 s hs ⟨h1,h2,h3⟩).elim
     ·have hnq : s∉Q':=by simp [Q',h1.symm,h2.symm]
      rw [if_pos h1,if_pos h2,if_neg h3,if_neg hnq];linarith
     ·have hnq : s∉Q':=by simp [Q',h1.symm,h3.symm]
      rw [if_pos h1,if_neg h2,if_pos h3,if_neg hnq];linarith
     ·rw [if_pos h1,if_neg h2,if_neg h3];split_ifs<;>linarith
     ·have hnq : s∉Q':=by simp [Q',h2.symm,h3.symm]
      rw [if_neg h1,if_pos h2,if_pos h3,if_neg hnq];linarith
     ·rw [if_neg h1,if_pos h2,if_neg h3];split_ifs<;>linarith
     ·rw [if_neg h1,if_neg h2,if_pos h3];split_ifs<;>linarith
     ·rw [if_neg h1,if_neg h2,if_neg h3];split_ifs<;>linarith
    ·have hsnNx : s∉Nx:=fun h=>hMax.1 x hxS a haS s hs (by
      rcases (mem_filter.mp hsR).2 with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h1,_⟩
      ·exact ⟨hxa,h1,(mem_filter.mp h).2.symm⟩
      ·exact ⟨hxa,h1,(mem_filter.mp h).2.symm⟩
      ·exact False.elim (hMax.1 x hxS b hbS s hs ⟨hxb,h1,(mem_filter.mp h).2.symm⟩))
     have hsnQ : s∉Q':=fun h=>hsnNx (mem_filter.mp h).1
     rw [if_pos hsR,if_neg (hR_ind u (hUR u huU) s hsR),if_neg (hR_ind v (hVR v hvV) s hsR),
       if_neg (hR_ind w0 (hWR w0 hwW) s hsR),if_neg hsnQ,if_neg hsnNx];linarith
    ·have hsnR : s∉R:=(mem_sdiff.mp hsX).2
     have hsnNx : s∉Nx:=fun h=>hMax.1 x hxS a haS s hs
      ⟨hxa,(mem_filter.mp (mem_sdiff.mp hsX).1).2,(mem_filter.mp h).2.symm⟩
     have hsnQ : s∉Q':=fun h=>hsnNx (mem_filter.mp h).1
     rw [if_neg hsnR,if_pos (hC5_X s hsX),if_neg (hno_VX v hvV s hsX),if_neg (hno_WX w0 hwW s hsX),
       if_neg hsnQ,if_neg hsnNx];linarith
    ·have hsnR : s∉R:=(mem_sdiff.mp hsY).2
     have hsnNx : s∉Nx:=fun h=>hMax.1 x hxS b hbS s hs
      ⟨hxb,(mem_filter.mp (mem_sdiff.mp hsY).1).2,(mem_filter.mp h).2.symm⟩
     have hsnQ : s∉Q':=fun h=>hsnNx (mem_filter.mp h).1
     rw [if_neg hsnR,if_neg (hno_UY u huU s hsY),if_pos (hC5_Y s hsY),if_neg (hno_WY w0 hwW s hsY),
       if_neg hsnQ,if_neg hsnNx];linarith
    ·have hsnR : s∉R:=(mem_sdiff.mp hsZ).2
     have hsnNx : s∉Nx:=fun h=>hMax.1 x hxS c hcS s hs
      ⟨hxc,(mem_filter.mp (mem_sdiff.mp hsZ).1).2,(mem_filter.mp h).2.symm⟩
     have hsnQ : s∉Q':=fun h=>hsnNx (mem_filter.mp h).1
     rw [if_neg hsnR,if_neg (hno_UZ u huU s hsZ),if_neg (hno_VZ v hvV s hsZ),if_pos (hC5_Z s hsZ),
       if_neg hsnQ,if_neg hsnNx];linarith
   have hsum7:=sum_le_sum hpt7
   simp only [sum_add_distrib,hreg u huS,hreg v hvS,hreg w0 hwS,hw_sum] at hsum7
   have hSR : (∑ s∈S,if s∈R then w s else 0)=∑ r∈R,w r:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hR_sub]
   have hSNx : (∑ s∈S,if s∈Nx then w s else 0)=δ:=by
    rw [← hreg x hxS,← sum_filter,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hNx_sub]
   have hSQ' : (∑ s∈S,if s∈Q' then w s else 0)=∑ s∈Q',w s:=by
    rw [← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr ((filter_subset _ _).trans hNx_sub)]
   rw [hSR,hSNx,hSQ',hR_wt] at hsum7
   have hQ'lt : (∑ s∈Q',w s) < w x:=by linarith
   intro p hpNx
   by_contra hnot
   have hpQ' : p∈Q':=mem_filter.mpr ⟨hpNx,hnot⟩
   have hle1 : w p≤∑ s∈Q',w s :=
    single_le_sum (fun s hs=>hw_nn s (hNx_sub (mem_filter.mp hs).1)) hpQ'
   linarith [hx_min p (hNx_sub hpNx)]
 let A : Finset V:=Nx.filter fun p=>G.Adj p v∧G.Adj p w0∧¬ G.Adj p u
 let B : Finset V:=Nx.filter fun p=>G.Adj p u∧G.Adj p w0∧¬ G.Adj p v
 let C : Finset V:=Nx.filter fun p=>G.Adj p u∧G.Adj p v∧¬ G.Adj p w0
 have hAsub : A⊆S:=(filter_subset _ _).trans hNx_sub
 have hBsub : B⊆S:=(filter_subset _ _).trans hNx_sub
 have hCsub : C⊆S:=(filter_subset _ _).trans hNx_sub
 have hClaim8_BX : ∀ p∈B,∀ x'∈X,¬ G.Adj p x':=fun p hp x' hx' h =>
  hMax.1 p (hBsub hp) u huS x' (hXsub hx') ⟨(mem_filter.mp hp).2.1,hC5_X x' hx',h.symm⟩
 have hClaim8_CX : ∀ p∈C,∀ x'∈X,¬ G.Adj p x':=fun p hp x' hx' h =>
  hMax.1 p (hCsub hp) u huS x' (hXsub hx') ⟨(mem_filter.mp hp).2.1,hC5_X x' hx',h.symm⟩
 have hClaim8_AY : ∀ p∈A,∀ y'∈Y,¬ G.Adj p y':=fun p hp y' hy' h =>
  hMax.1 p (hAsub hp) v hvS y' (hYsub hy') ⟨(mem_filter.mp hp).2.1,hC5_Y y' hy',h.symm⟩
 have hClaim8_CY : ∀ p∈C,∀ y'∈Y,¬ G.Adj p y':=fun p hp y' hy' h =>
  hMax.1 p (hCsub hp) v hvS y' (hYsub hy') ⟨(mem_filter.mp hp).2.2.1,hC5_Y y' hy',h.symm⟩
 have hClaim8_AZ : ∀ p∈A,∀ z'∈Z,¬ G.Adj p z':=fun p hp z' hz' h =>
  hMax.1 p (hAsub hp) w0 hwS z' (hZsub hz') ⟨(mem_filter.mp hp).2.2.1,hC5_Z z' hz',h.symm⟩
 have hClaim8_BZ : ∀ p∈B,∀ z'∈Z,¬ G.Adj p z':=fun p hp z' hz' h =>
  hMax.1 p (hBsub hp) w0 hwS z' (hZsub hz') ⟨(mem_filter.mp hp).2.2.1,hC5_Z z' hz',h.symm⟩
 have hClaim9_AV : ∀ p∈A,∀ v'∈Vset,G.Adj p v':=fun p hp v' hv' =>
  hC4_V p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 v' hv'
 have hClaim9_AW : ∀ p∈A,∀ w'∈W,G.Adj p w':=fun p hp w' hw' =>
  hC4_W p (mem_filter.mp hp).1 (mem_filter.mp hp).2.2.1 w' hw'
 have hClaim9_BU : ∀ p∈B,∀ u'∈U,G.Adj p u':=fun p hp u' hu' =>
  hC4_U p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 u' hu'
 have hClaim9_BW : ∀ p∈B,∀ w'∈W,G.Adj p w':=fun p hp w' hw' =>
  hC4_W p (mem_filter.mp hp).1 (mem_filter.mp hp).2.2.1 w' hw'
 have hClaim9_CU : ∀ p∈C,∀ u'∈U,G.Adj p u':=fun p hp u' hu' =>
  hC4_U p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 u' hu'
 have hClaim9_CV : ∀ p∈C,∀ v'∈Vset,G.Adj p v':=fun p hp v' hv' =>
  hC4_V p (mem_filter.mp hp).1 (mem_filter.mp hp).2.2.1 v' hv'
 have hdisj_NxR : ∀ s∈Nx,s∉R:=fun s hs hr=>by
  rcases (mem_filter.mp hr).2 with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h1,_⟩
  ·exact hMax.1 x hxS a haS s (hNx_sub hs) ⟨hxa,h1,(mem_filter.mp hs).2.symm⟩
  ·exact hMax.1 x hxS a haS s (hNx_sub hs) ⟨hxa,h1,(mem_filter.mp hs).2.symm⟩
  ·exact hMax.1 x hxS b hbS s (hNx_sub hs) ⟨hxb,h1,(mem_filter.mp hs).2.symm⟩
 have hdisj_NxX : ∀ s∈Nx,s∉X:=fun s hs hX =>
  hMax.1 x hxS a haS s (hNx_sub hs) ⟨hxa,(mem_filter.mp (mem_sdiff.mp hX).1).2,(mem_filter.mp hs).2.symm⟩
 have hdisj_NxY : ∀ s∈Nx,s∉Y:=fun s hs hY =>
  hMax.1 x hxS b hbS s (hNx_sub hs) ⟨hxb,(mem_filter.mp (mem_sdiff.mp hY).1).2,(mem_filter.mp hs).2.symm⟩
 have hdisj_NxZ : ∀ s∈Nx,s∉Z:=fun s hs hZ =>
  hMax.1 x hxS c hcS s (hNx_sub hs) ⟨hxc,(mem_filter.mp (mem_sdiff.mp hZ).1).2,(mem_filter.mp hs).2.symm⟩
 have hdisj_XY : ∀ s∈X,s∉Y:=fun s hX hY =>
  (mem_sdiff.mp hX).2 (mem_filter.mpr ⟨hXsub hX,Or.inl ⟨(mem_filter.mp (mem_sdiff.mp hX).1).2,(mem_filter.mp (mem_sdiff.mp hY).1).2⟩⟩)
 have hdisj_XZ : ∀ s∈X,s∉Z:=fun s hX hZ =>
  (mem_sdiff.mp hX).2 (mem_filter.mpr ⟨hXsub hX,Or.inr (Or.inl ⟨(mem_filter.mp (mem_sdiff.mp hX).1).2,(mem_filter.mp (mem_sdiff.mp hZ).1).2⟩)⟩)
 have hdisj_YZ : ∀ s∈Y,s∉Z:=fun s hY hZ =>
  (mem_sdiff.mp hY).2 (mem_filter.mpr ⟨hYsub hY,Or.inr (Or.inr ⟨(mem_filter.mp (mem_sdiff.mp hY).1).2,(mem_filter.mp (mem_sdiff.mp hZ).1).2⟩)⟩)
 have hwNx : (∑ s∈Nx,w s)=δ:=by
  rw [← hreg x hxS,← sum_filter]
 have hwPart : (∑ s∈Nx,w s)+(∑ s∈R,w s)+(∑ s∈X,w s)+(∑ s∈Y,w s)+(∑ s∈Z,w s)=1:=by
  rw [← hw_sum]
  have hpt : ∀ s∈S,
    (if s∈Nx then w s else 0)+(if s∈R then w s else 0) +
    (if s∈X then w s else 0)+(if s∈Y then w s else 0) +
    (if s∈Z then w s else 0)=w s:=by
   intro s hs
   rcases hPart_cover s hs with h | h | h | h | h
   ·rw [if_pos h,if_neg (hdisj_NxR s h),if_neg (hdisj_NxX s h),if_neg (hdisj_NxY s h),if_neg (hdisj_NxZ s h)];ring
   ·rw [if_neg (fun hn=>hdisj_NxR s hn h),if_pos h,if_neg (fun hx=>(mem_sdiff.mp hx).2 h),
      if_neg (fun hy=>(mem_sdiff.mp hy).2 h),if_neg (fun hz=>(mem_sdiff.mp hz).2 h)];ring
   ·rw [if_neg (fun hn=>hdisj_NxX s hn h),if_neg (mem_sdiff.mp h).2,if_pos h,
      if_neg (hdisj_XY s h),if_neg (hdisj_XZ s h)];ring
   ·rw [if_neg (fun hn=>hdisj_NxY s hn h),if_neg (mem_sdiff.mp h).2,if_neg (fun hx=>hdisj_XY s hx h),
      if_pos h,if_neg (hdisj_YZ s h)];ring
   ·rw [if_neg (fun hn=>hdisj_NxZ s hn h),if_neg (mem_sdiff.mp h).2,if_neg (fun hx=>hdisj_XZ s hx h),
      if_neg (fun hy=>hdisj_YZ s hy h),if_pos h];ring
  have hsum:=sum_congr rfl hpt
  simp only [sum_add_distrib] at hsum
  have hfi : ∀ (T : Finset V),T⊆S→ (∑ s∈S,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
  rw [hfi Nx hNx_sub,hfi R hR_sub,hfi X hXsub,hfi Y hYsub,hfi Z hZsub] at hsum
  exact hsum
 have hClaim10_dom : ∀ y∈S,(∀ r∈R,G.Adj y r)→ y∈Nx∧w x=3*δ - 1∧w y=3*δ - 1:=by
  intro y hyS hydom
  have hyu : G.Adj y u:=hydom u (hUR u huU)
  have hyv : G.Adj y v:=hydom v (hVR v hvV)
  have hyw : G.Adj y w0:=hydom w0 (hWR w0 hwW)
  have hyNx : y∈Nx:=(hClaim6 y hyS hyu.symm hyv.symm hyw.symm).1
  have hNy_eq : ∀ s∈S,(if G.Adj y s then w s else 0)=(if s∈R then w s else 0):=by
   intro s hs
   rcases hPart_cover s hs with h | h | h | h | h
   ·rw [if_neg (hNx_ind y hyNx s h),if_neg (hdisj_NxR s h)]
   ·rw [if_pos (hydom s h),if_pos h]
   ·rw [if_neg (fun h'=>hMax.1 y hyS u huS s hs ⟨hyu,hC5_X s h,h'.symm⟩),if_neg (mem_sdiff.mp h).2]
   ·rw [if_neg (fun h'=>hMax.1 y hyS v hvS s hs ⟨hyv,hC5_Y s h,h'.symm⟩),if_neg (mem_sdiff.mp h).2]
   ·rw [if_neg (fun h'=>hMax.1 y hyS w0 hwS s hs ⟨hyw,hC5_Z s h,h'.symm⟩),if_neg (mem_sdiff.mp h).2]
  have hR_eq_δ : (∑ r∈R,w r)=δ:=by
   rw [← hreg y hyS,sum_congr rfl hNy_eq,← sum_filter,
     filter_mem_eq_inter,inter_eq_right.mpr hR_sub]
  have hwx : w x=3*δ - 1:=by linarith [hR_wt,hR_eq_δ]
  have hdom_uniq : ∀ p∈S,G.Adj u p→ G.Adj v p→ G.Adj w0 p→ p=y:=by
   intro p hpS hup hvp hwp
   have hpdom:=(hClaim6 p hpS hup hvp hwp).2
   have hpNx:=(hClaim6 p hpS hup hvp hwp).1
   by_contra hne
   apply hne
   apply hTF p hpS y hyS
   intro z hzS
   constructor<;>intro hz
   ·rcases hPart_cover z hzS with h | h | h | h | h
    ·exact (hNx_ind p hpNx z h hz).elim
    ·exact hydom z h
    ·exact (hMax.1 p hpS u huS z hzS ⟨hup.symm,hC5_X z h,hz.symm⟩).elim
    ·exact (hMax.1 p hpS v hvS z hzS ⟨hvp.symm,hC5_Y z h,hz.symm⟩).elim
    ·exact (hMax.1 p hpS w0 hwS z hzS ⟨hwp.symm,hC5_Z z h,hz.symm⟩).elim
   ·rcases hPart_cover z hzS with h | h | h | h | h
    ·exact (hNx_ind y hyNx z h hz).elim
    ·exact hpdom z h
    ·exact (hMax.1 y hyS u huS z hzS ⟨hyu,hC5_X z h,hz.symm⟩).elim
    ·exact (hMax.1 y hyS v hvS z hzS ⟨hyv,hC5_Y z h,hz.symm⟩).elim
    ·exact (hMax.1 y hyS w0 hwS z hzS ⟨hyw,hC5_Z z h,hz.symm⟩).elim
  have hpt_uvw : ∀ s∈S,
    (if G.Adj u s then w s else 0)+(if G.Adj v s then w s else 0)+(if G.Adj w0 s then w s else 0) =
    (if s∈Nx then 2*w s else 0)+(if s=y then w s else 0) +
    (if s∈X then w s else 0)+(if s∈Y then w s else 0)+(if s∈Z then w s else 0):=by
   intro s hs
   rcases hPart_cover s hs with h | h | h | h | h
   ·rw [if_pos h,if_neg (hdisj_NxX s h),if_neg (hdisj_NxY s h),if_neg (hdisj_NxZ s h)]
    by_cases hsy : s=y
    ·subst s;rw [if_pos hyu.symm,if_pos hyv.symm,if_pos hyw.symm,if_pos rfl];ring
    ·rw [if_neg hsy]
     rcases hClaim7 s h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
     ·have h3 : ¬ G.Adj w0 s:=fun h3=>hsy (hdom_uniq s hs h1.symm h2.symm h3)
      rw [if_pos h1.symm,if_pos h2.symm,if_neg h3];ring
     ·have h3 : ¬ G.Adj v s:=fun h3=>hsy (hdom_uniq s hs h1.symm h3 h2.symm)
      rw [if_pos h1.symm,if_neg h3,if_pos h2.symm];ring
     ·have h3 : ¬ G.Adj u s:=fun h3=>hsy (hdom_uniq s hs h3 h1.symm h2.symm)
      rw [if_neg h3,if_pos h1.symm,if_pos h2.symm];ring
   ·have hsy : s≠y:=fun heq=>hdisj_NxR y hyNx (heq ▸ h)
    rw [if_neg (hR_ind u (hUR u huU) s h),if_neg (hR_ind v (hVR v hvV) s h),
      if_neg (hR_ind w0 (hWR w0 hwW) s h),if_neg (fun hn=>hdisj_NxR s hn h),if_neg hsy,
      if_neg (fun hx=>(mem_sdiff.mp hx).2 h),if_neg (fun hy=>(mem_sdiff.mp hy).2 h),
      if_neg (fun hz=>(mem_sdiff.mp hz).2 h)];ring
   ·have hsy : s≠y:=fun heq=>hdisj_NxX y hyNx (heq ▸ h)
    rw [if_pos (hC5_X s h),if_neg (hno_VX v hvV s h),if_neg (hno_WX w0 hwW s h),
      if_neg (fun hn=>hdisj_NxX s hn h),if_neg hsy,if_pos h,
      if_neg (hdisj_XY s h),if_neg (hdisj_XZ s h)];ring
   ·have hsy : s≠y:=fun heq=>hdisj_NxY y hyNx (heq ▸ h)
    rw [if_neg (hno_UY u huU s h),if_pos (hC5_Y s h),if_neg (hno_WY w0 hwW s h),
      if_neg (fun hn=>hdisj_NxY s hn h),if_neg hsy,if_neg (fun hx=>hdisj_XY s hx h),
      if_pos h,if_neg (hdisj_YZ s h)];ring
   ·have hsy : s≠y:=fun heq=>hdisj_NxZ y hyNx (heq ▸ h)
    rw [if_neg (hno_UZ u huU s h),if_neg (hno_VZ v hvV s h),if_pos (hC5_Z s h),
      if_neg (fun hn=>hdisj_NxZ s hn h),if_neg hsy,if_neg (fun hx=>hdisj_XZ s hx h),
      if_neg (fun hy=>hdisj_YZ s hy h),if_pos h];ring
  have hsum_uvw:=sum_congr rfl hpt_uvw
  simp only [sum_add_distrib,hreg u huS,hreg v hvS,hreg w0 hwS] at hsum_uvw
  have hfi : ∀ (T : Finset V),T⊆S→ (∑ s∈S,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
  have h2Nx : (∑ s∈S,if s∈Nx then 2*w s else 0)=2*∑ s∈Nx,w s:=by
   have : ∀ s∈S,(if s∈Nx then 2*w s else 0)=2*(if s∈Nx then w s else 0):=fun s _=>by split_ifs<;>ring
   rw [sum_congr rfl this,← Finset.mul_sum,hfi Nx hNx_sub]
  have hsy_sum : (∑ s∈S,if s=y then w s else 0)=w y:=by simp [hyS]
  rw [h2Nx,hsy_sum,hfi X hXsub,hfi Y hYsub,hfi Z hZsub,hwNx] at hsum_uvw
  exact ⟨hyNx,hwx,by linarith [hwPart,hwNx,hR_eq_δ,hsum_uvw]⟩
 have hClaim10_nodom : (∀ y∈S,∃ r∈R,¬ G.Adj y r) →
   w x=6*δ - 2 ∧
   (∀ p∈Nx,p∈A∨p∈B∨p∈C) ∧
   (∑ t∈A,w t)=(∑ t∈X,w t) ∧
   (∑ t∈B,w t)=(∑ t∈Y,w t) ∧
   (∑ t∈C,w t)=(∑ t∈Z,w t) ∧
   (∑ t∈A,w t)=(∑ t∈U,w t)+w x / 2 ∧
   (∑ t∈B,w t)=(∑ t∈Vset,w t)+w x / 2 ∧
   (∑ t∈C,w t)=(∑ t∈W,w t)+w x / 2:=by
  intro hnodom
  have hno3 : ∀ s∈S,¬ (G.Adj u s∧G.Adj v s∧G.Adj w0 s):=fun s hs ⟨h1,h2,h3⟩=>by
   rcases hnodom s hs with ⟨r,hrR,hnsr⟩
   exact hnsr ((hClaim6 s hs h1 h2 h3).2 r hrR)
  have hNx_ABC : ∀ p∈Nx,p∈A∨p∈B∨p∈C:=by
   intro p hp
   rcases hClaim7 p hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·exact Or.inr (Or.inr (mem_filter.mpr ⟨hp,h1,h2,fun h3=>hno3 p (hNx_sub hp) ⟨h1.symm,h2.symm,h3.symm⟩⟩))
   ·exact Or.inr (Or.inl (mem_filter.mpr ⟨hp,h1,h2,fun h3=>hno3 p (hNx_sub hp) ⟨h1.symm,h3.symm,h2.symm⟩⟩))
   ·exact Or.inl (mem_filter.mpr ⟨hp,h1,h2,fun h3=>hno3 p (hNx_sub hp) ⟨h3.symm,h1.symm,h2.symm⟩⟩)
  have hfi : ∀ (T : Finset V),T⊆S→ (∑ s∈S,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
   rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
  have hNx_sum_ABC : (∑ t∈A,w t)+(∑ t∈B,w t)+(∑ t∈C,w t)=δ:=by
   rw [← hwNx]
   have hpt : ∀ p∈Nx,(if p∈A then w p else 0)+(if p∈B then w p else 0)+(if p∈C then w p else 0)=w p:=by
    intro p hp
    rcases hNx_ABC p hp with h | h | h
    ·rw [if_pos h,if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.1),
       if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.1)];ring
    ·rw [if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.1),if_pos h,
       if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.2.1)];ring
    ·rw [if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.2.1),
       if_neg (fun h'=>(mem_filter.mp h).2.2.2 (mem_filter.mp h').2.2.1),if_pos h];ring
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   have hfiN : ∀ (T : Finset V),T⊆Nx→ (∑ p∈Nx,if p∈T then w p else 0)=∑ p∈T,w p:=fun T hT=>by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
   rw [hfiN A (filter_subset _ _),hfiN B (filter_subset _ _),hfiN C (filter_subset _ _)] at hs
   exact hs
  have hu_eq : (∑ t∈B,w t)+(∑ t∈C,w t)+(∑ t∈X,w t)=δ:=by
   rw [← hreg u huS]
   have hpt : ∀ s∈S,(if s∈B then w s else 0)+(if s∈C then w s else 0)+(if s∈X then w s else 0) =
     (if G.Adj u s then w s else 0):=by
    intro s hs
    rcases hPart_cover s hs with h | h | h | h | h
    ·rw [if_neg (hdisj_NxX s h)]
     rcases hNx_ABC s h with hA | hB | hC
     ·rw [if_neg (fun h'=>(mem_filter.mp hA).2.2.2 (mem_filter.mp h').2.1),
        if_neg (fun h'=>(mem_filter.mp hA).2.2.2 (mem_filter.mp h').2.1),
        if_neg (fun h'=>(mem_filter.mp hA).2.2.2 h'.symm)];ring
     ·rw [if_pos hB,if_neg (fun h'=>(mem_filter.mp hB).2.2.2 (mem_filter.mp h').2.2.1),
        if_pos (mem_filter.mp hB).2.1.symm];ring
     ·rw [if_neg (fun h'=>(mem_filter.mp hC).2.2.2 (mem_filter.mp h').2.2.1),
        if_pos hC,if_pos (mem_filter.mp hC).2.1.symm];ring
    ·rw [if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>(mem_sdiff.mp h').2 h),if_neg (hR_ind u (hUR u huU) s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_pos h,if_pos (hC5_X s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_XY s h' h),if_neg (hno_UY u huU s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_XZ s h' h),if_neg (hno_UZ u huU s h)];ring
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi B hBsub,hfi C hCsub,hfi X hXsub] at hs;exact hs
  have hv_eq : (∑ t∈A,w t)+(∑ t∈C,w t)+(∑ t∈Y,w t)=δ:=by
   rw [← hreg v hvS]
   have hpt : ∀ s∈S,(if s∈A then w s else 0)+(if s∈C then w s else 0)+(if s∈Y then w s else 0) =
     (if G.Adj v s then w s else 0):=by
    intro s hs
    rcases hPart_cover s hs with h | h | h | h | h
    ·rw [if_neg (hdisj_NxY s h)]
     rcases hNx_ABC s h with hA | hB | hC
     ·rw [if_pos hA,if_neg (fun h'=>(mem_filter.mp hA).2.2.2 (mem_filter.mp h').2.1),
        if_pos (mem_filter.mp hA).2.1.symm];ring
     ·rw [if_neg (fun h'=>(mem_filter.mp hB).2.2.2 (mem_filter.mp h').2.1),
        if_neg (fun h'=>(mem_filter.mp hB).2.2.2 (mem_filter.mp h').2.2.1),
        if_neg (fun h'=>(mem_filter.mp hB).2.2.2 h'.symm)];ring
     ·rw [if_neg (fun h'=>(mem_filter.mp hC).2.2.2 (mem_filter.mp h').2.2.1),
        if_pos hC,if_pos (mem_filter.mp hC).2.2.1.symm];ring
    ·rw [if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>(mem_sdiff.mp h').2 h),if_neg (hR_ind v (hVR v hvV) s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_neg (hdisj_XY s h),if_neg (hno_VX v hvV s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_pos h,if_pos (hC5_Y s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_YZ s h' h),if_neg (hno_VZ v hvV s h)];ring
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi A hAsub,hfi C hCsub,hfi Y hYsub] at hs;exact hs
  have hw0_eq : (∑ t∈A,w t)+(∑ t∈B,w t)+(∑ t∈Z,w t)=δ:=by
   rw [← hreg w0 hwS]
   have hpt : ∀ s∈S,(if s∈A then w s else 0)+(if s∈B then w s else 0)+(if s∈Z then w s else 0) =
     (if G.Adj w0 s then w s else 0):=by
    intro s hs
    rcases hPart_cover s hs with h | h | h | h | h
    ·rw [if_neg (hdisj_NxZ s h)]
     rcases hNx_ABC s h with hA | hB | hC
     ·rw [if_pos hA,if_neg (fun h'=>(mem_filter.mp hA).2.2.2 (mem_filter.mp h').2.1),
        if_pos (mem_filter.mp hA).2.2.1.symm];ring
     ·rw [if_neg (fun h'=>(mem_filter.mp hB).2.2.2 (mem_filter.mp h').2.1),
        if_pos hB,if_pos (mem_filter.mp hB).2.2.1.symm];ring
     ·rw [if_neg (fun h'=>(mem_filter.mp hC).2.2.2 (mem_filter.mp h').2.2.1),
        if_neg (fun h'=>(mem_filter.mp hC).2.2.2 (mem_filter.mp h').2.2.1),
        if_neg (fun h'=>(mem_filter.mp hC).2.2.2 h'.symm)];ring
    ·rw [if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxR s (mem_filter.mp h').1 h),
       if_neg (fun h'=>(mem_sdiff.mp h').2 h),if_neg (hR_ind w0 (hWR w0 hwW) s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxX s (mem_filter.mp h').1 h),
       if_neg (hdisj_XZ s h),if_neg (hno_WX w0 hwW s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxY s (mem_filter.mp h').1 h),
       if_neg (hdisj_YZ s h),if_neg (hno_WY w0 hwW s h)];ring
    ·rw [if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_neg (fun h'=>hdisj_NxZ s (mem_filter.mp h').1 h),
       if_pos h,if_pos (hC5_Z s h)];ring
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi A hAsub,hfi B hBsub,hfi Z hZsub] at hs;exact hs
  have hAX : (∑ t∈A,w t)=∑ t∈X,w t:=by linarith
  have hBY : (∑ t∈B,w t)=∑ t∈Y,w t:=by linarith
  have hCZ : (∑ t∈C,w t)=∑ t∈Z,w t:=by linarith
  have hwx : w x=6*δ - 2:=by linarith [hwPart,hwNx,hR_wt,hNx_sum_ABC,hAX,hBY,hCZ]
  have ha_eq : δ+(∑ t∈U,w t)=(∑ t∈R,w t)+(∑ t∈X,w t):=by
   rw [← hreg a haS]
   have hpt : ∀ s∈S,(if G.Adj a s then w s else 0)+(if s∈U then w s else 0) =
     (if s∈R then w s else 0)+(if s∈X then w s else 0):=by
    intro s hs
    by_cases hsR : s∈R
    ·rw [if_pos hsR,if_neg (fun hX=>(mem_sdiff.mp hX).2 hsR)]
     rcases hR_cover s hsR with rfl | hU | hV | hW
     ·rw [if_pos hxa.symm,if_neg (notMem_erase _ _)]
     ·have hna : ¬ G.Adj a s:=fun h=>(mem_erase.mp hU).1
       (habc_inter s hs h (mem_filter.mp (mem_erase.mp hU).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.2)
      rw [if_neg hna,if_pos hU];ring
     ·have hnU : s∉U:=fun hU=>(mem_erase.mp hU).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hV).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hV).2).2.1,if_neg hnU]
     ·have hnU : s∉U:=fun hU=>(mem_erase.mp hU).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hW).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hW).2).2.1,if_neg hnU]
    ·rw [if_neg hsR,if_neg (fun hU=>hsR (hUR s hU))]
     by_cases has : G.Adj a s
     ·rw [if_pos has,if_pos (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,has⟩,hsR⟩)];ring
     ·rw [if_neg has,if_neg (fun hX=>has (mem_filter.mp (mem_sdiff.mp hX).1).2)]
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi U (fun r hr=>hR_sub (hUR r hr)),hfi R hR_sub,hfi X hXsub] at hs;exact hs
  have hb_eq : δ+(∑ t∈Vset,w t)=(∑ t∈R,w t)+(∑ t∈Y,w t):=by
   rw [← hreg b hbS]
   have hpt : ∀ s∈S,(if G.Adj b s then w s else 0)+(if s∈Vset then w s else 0) =
     (if s∈R then w s else 0)+(if s∈Y then w s else 0):=by
    intro s hs
    by_cases hsR : s∈R
    ·rw [if_pos hsR,if_neg (fun hY=>(mem_sdiff.mp hY).2 hsR)]
     rcases hR_cover s hsR with rfl | hU | hV | hW
     ·rw [if_pos hxb.symm,if_neg (notMem_erase _ _)]
     ·have hnV : s∉Vset:=fun hV=>(mem_erase.mp hV).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hV).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hU).2).2.1,if_neg hnV]
     ·have hnb : ¬ G.Adj b s:=fun h=>(mem_erase.mp hV).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hV).2).2.1 h
        (mem_filter.mp (mem_erase.mp hV).2).2.2)
      rw [if_neg hnb,if_pos hV];ring
     ·have hnV : s∉Vset:=fun hV=>(mem_erase.mp hV).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hV).2).2.1
        (mem_filter.mp (mem_erase.mp hW).2).2.2
        (mem_filter.mp (mem_erase.mp hV).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hW).2).2.2,if_neg hnV]
    ·rw [if_neg hsR,if_neg (fun hV=>hsR (hVR s hV))]
     by_cases hbs : G.Adj b s
     ·rw [if_pos hbs,if_pos (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hbs⟩,hsR⟩)];ring
     ·rw [if_neg hbs,if_neg (fun hY=>hbs (mem_filter.mp (mem_sdiff.mp hY).1).2)]
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi Vset (fun r hr=>hR_sub (hVR r hr)),hfi R hR_sub,hfi Y hYsub] at hs;exact hs
  have hc_eq : δ+(∑ t∈W,w t)=(∑ t∈R,w t)+(∑ t∈Z,w t):=by
   rw [← hreg c hcS]
   have hpt : ∀ s∈S,(if G.Adj c s then w s else 0)+(if s∈W then w s else 0) =
     (if s∈R then w s else 0)+(if s∈Z then w s else 0):=by
    intro s hs
    by_cases hsR : s∈R
    ·rw [if_pos hsR,if_neg (fun hZ=>(mem_sdiff.mp hZ).2 hsR)]
     rcases hR_cover s hsR with rfl | hU | hV | hW
     ·rw [if_pos hxc.symm,if_neg (notMem_erase _ _)]
     ·have hnW : s∉W:=fun hW=>(mem_erase.mp hW).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hW).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.1
        (mem_filter.mp (mem_erase.mp hU).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hU).2).2.2,if_neg hnW]
     ·have hnW : s∉W:=fun hW=>(mem_erase.mp hW).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hW).2).2.1
        (mem_filter.mp (mem_erase.mp hW).2).2.2
        (mem_filter.mp (mem_erase.mp hV).2).2.2)
      rw [if_pos (mem_filter.mp (mem_erase.mp hV).2).2.2,if_neg hnW]
     ·have hnc' : ¬ G.Adj c s:=fun h=>(mem_erase.mp hW).1
       (habc_inter s hs (mem_filter.mp (mem_erase.mp hW).2).2.1
        (mem_filter.mp (mem_erase.mp hW).2).2.2 h)
      rw [if_neg hnc',if_pos hW];ring
    ·rw [if_neg hsR,if_neg (fun hW=>hsR (hWR s hW))]
     by_cases hcs : G.Adj c s
     ·rw [if_pos hcs,if_pos (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hcs⟩,hsR⟩)];ring
     ·rw [if_neg hcs,if_neg (fun hZ=>hcs (mem_filter.mp (mem_sdiff.mp hZ).1).2)]
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   rw [hfi W (fun r hr=>hR_sub (hWR r hr)),hfi R hR_sub,hfi Z hZsub] at hs;exact hs
  exact ⟨hwx,hNx_ABC,hAX,hBY,hCZ,
   by linarith [hR_wt,hwx,hAX,ha_eq],
   by linarith [hR_wt,hwx,hBY,hb_eq],
   by linarith [hR_wt,hwx,hCZ,hc_eq]⟩
 exact ⟨{
  a:=a,b:=b,c:=c,u:=u,v:=v,w0:=w0,
  Nx:=Nx,R:=R,U:=U,Vset:=Vset,W:=W,X:=X,Y:=Y,Z:=Z,A:=A,B:=B,C:=C,
  hNx:=rfl,haNx:=haNx,hbNx:=hbNx,hcNx:=hcNx,habc_inter:=habc_inter,
  hR_def:=rfl,hU_def:=rfl,hV_def:=rfl,hW_def:=rfl,
  hX_def:=rfl,hY_def:=rfl,hZ_def:=rfl,
  hA_def:=rfl,hB_def:=rfl,hC_def:=rfl,
  huU:=huU,hvV:=hvV,hwW:=hwW,
  hR_wt:=hR_wt,hR_ind:=hR_ind,hR_max:=hR_max,
  hPart_cover:=hPart_cover,hR_cover:=hR_cover,
  hClaim4_U:=hC4_U,hClaim4_V:=hC4_V,hClaim4_W:=hC4_W,
  hClaim5_X:=hC5_X,hClaim5_Y:=hC5_Y,hClaim5_Z:=hC5_Z,
  hClaim6:=hClaim6,hClaim7:=hClaim7,
  hClaim8_BX:=hClaim8_BX,hClaim8_VX:=hno_VX,hClaim8_CX:=hClaim8_CX,hClaim8_WX:=hno_WX,
  hClaim8_AY:=hClaim8_AY,hClaim8_UY:=hno_UY,hClaim8_CY:=hClaim8_CY,hClaim8_WY:=hno_WY,
  hClaim8_AZ:=hClaim8_AZ,hClaim8_UZ:=hno_UZ,hClaim8_BZ:=hClaim8_BZ,hClaim8_VZ:=hno_VZ,
  hClaim9_AV:=hClaim9_AV,hClaim9_AW:=hClaim9_AW,
  hClaim9_BU:=hClaim9_BU,hClaim9_BW:=hClaim9_BW,
  hClaim9_CU:=hClaim9_CU,hClaim9_CV:=hClaim9_CV,
  hClaim10_dom:=hClaim10_dom,hClaim10_nodom:=hClaim10_nodom
 }⟩
end OMA.R3H2.BT_M5_Global
namespace OMA.R3H2.BT_M11_Deletion
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M5_Global
open OMA.R3H2.BT_M9_GammaFacts
open OMA.R3H2.BT_M10_RegularOrZero
lemma erase_nonempty_of_wDeg_gt_third {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (w : V→ ℝ)
  (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (x : V) (hxS : x∈S) :
  (S.erase x).Nonempty:=by
 by_contra hne
 rw [not_nonempty_iff_eq_empty] at hne
 have hS_eq : S={x}:=by
  ext v;constructor
  ·intro hv
   by_contra hvx
   have : v∈S.erase x:=mem_erase.mpr ⟨by simpa using hvx,hv⟩
   rw [hne] at this;exact notMem_empty v this
  ·intro hv;simp only [mem_singleton] at hv;exact hv ▸ hxS
 have h0:=hdeg x hxS
 rw [hS_eq] at h0
 simp only [sum_singleton,G.loopless.irrefl x,↓reduceIte] at h0
 linarith
theorem deletion_step {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hS : S.Nonempty)
  (hMax : MaxTF G S) (hTF : TwinFree G S) (hnc : ¬ HasCol3 G S)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0) :
  (∃ (w' : V→ ℝ) (δ : ℝ) (x : V),
    (1 / 3 : ℝ) < δ∧(∀ v∈S,0 < w' v)∧(∑ v∈S,w' v)=1 ∧
    (∀ v∈S,(∑ u∈S,if G.Adj v u then w' u else 0)=δ) ∧
    x∈S∧(∀ v∈S,w' x≤w' v) ∧
    (∀ v∈S,w' v=w' x→ (S.filter (G.Adj x)).card≤(S.filter (G.Adj v)).card) ∧
    ∃ d : GlobalDecomp G S w' δ x,∀ y∈S,∃ r∈d.R,¬ G.Adj y r) ∨
  (∃ t∈S,∃ w'' : V→ ℝ,
    MaxTF G (S.erase t)∧TwinFree G (S.erase t)∧¬ HasCol3 G (S.erase t) ∧
    (∀ v∈S.erase t,0≤w'' v)∧(∑ v∈S.erase t,w'' v)=1 ∧
    (∀ v∈S.erase t,(1 / 3 : ℝ) < ∑ u∈S.erase t,if G.Adj v u then w'' u else 0)):=by
 rcases exists_zero_or_regular_weight G S hS w hw_nn hw_sum (1 / 3) hdeg with hzero | hreg_case
 ·
  rcases hzero with ⟨w',hw'_nn,hw'_sum,hdeg',t,htS,hwt0⟩
  right
  have hS'ne : (S.erase t).Nonempty :=
   erase_nonempty_of_wDeg_gt_third G S w' hw'_nn hw'_sum hdeg' t htS
  have hMax' : MaxTF G (S.erase t):=by
   refine ⟨fun a ha b hb c hc=>hMax.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc),?_⟩
   intro z hz z' hz' hne hna
   by_contra hno
   push Not at hno
   have hzS:=mem_of_mem_erase hz
   have hz'S:=mem_of_mem_erase hz'
   have htz : G.Adj t z:=by
    rcases hMax.2 z hzS z' hz'S hne hna with ⟨p,hpS,hzp,hz'p⟩
    by_cases hpt : p=t
    ·exact hpt ▸ hzp.symm
    ·exact (hno p (mem_erase.mpr ⟨hpt,hpS⟩) hzp hz'p).elim
   have htz' : G.Adj t z':=by
    rcases hMax.2 z hzS z' hz'S hne hna with ⟨p,hpS,hzp,hz'p⟩
    by_cases hpt : p=t
    ·exact hpt ▸ hz'p.symm
    ·exact (hno p (mem_erase.mpr ⟨hpt,hpS⟩) hzp hz'p).elim
   have hpt_le : ∀ s∈S,
     (if G.Adj t s then w' s else 0)+(if G.Adj z s then w' s else 0)+(if G.Adj z' s then w' s else 0)≤w' s:=by
    intro s hs
    have hws:=hw'_nn s hs
    by_cases hst : s=t
    ·subst s;rw [if_neg (G.loopless.irrefl t),hwt0];split_ifs<;>linarith
    ·by_cases h1 : G.Adj t s
     ·have h2 : ¬ G.Adj z s:=fun h=>hMax.1 t htS z hzS s hs ⟨htz,h,h1.symm⟩
      have h3 : ¬ G.Adj z' s:=fun h=>hMax.1 t htS z' hz'S s hs ⟨htz',h,h1.symm⟩
      rw [if_pos h1,if_neg h2,if_neg h3];linarith
     ·by_cases h2 : G.Adj z s
      ·have h3 : ¬ G.Adj z' s:=fun h=>hno s (mem_erase.mpr ⟨hst,hs⟩) h2 h
       rw [if_neg h1,if_pos h2,if_neg h3];linarith
      ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
   have hsum:=sum_le_sum hpt_le
   simp only [sum_add_distrib,hw'_sum] at hsum
   linarith [hdeg' t htS,hdeg' z hzS,hdeg' z' hz'S]
  have hw'_sum_del : (∑ v∈S.erase t,w' v)=1:=by
   have h:=Finset.add_sum_erase S w' htS
   linarith
  have hdeg'_del : ∀ v∈S.erase t,(1 / 3 : ℝ) < ∑ u∈S.erase t,if G.Adj v u then w' u else 0:=by
   intro v hv
   have h:=Finset.add_sum_erase S (fun u=>if G.Adj v u then w' u else 0) htS
   have h0 : (if G.Adj v t then w' t else 0)=0:=by rw [hwt0];split_ifs<;>rfl
   linarith [hdeg' v (mem_of_mem_erase hv)]
  have hTF_nc:=erase_twinFree_and_not_col3 G S hMax hTF t htS hS'ne hMax' w'
   (fun v hv=>hw'_nn v (mem_of_mem_erase hv)) hw'_sum_del hdeg'_del
  exact ⟨t,htS,w',hMax',hTF_nc.1,hTF_nc.2,
   fun v hv=>hw'_nn v (mem_of_mem_erase hv),hw'_sum_del,hdeg'_del⟩
 ·
  rcases hreg_case with ⟨w',δ,hδ,hw'_pos,hw'_sum,hreg⟩
  have hw'_nn : ∀ v∈S,0≤w' v:=fun v hv=>le_of_lt (hw'_pos v hv)
  have hdeg' : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w' u else 0:=fun v hv=>by
   rw [hreg v hv];exact hδ
  rcases Finset.exists_min_image S w' hS with ⟨x0,hx0S,hx0min⟩
  let Smin : Finset V:=S.filter fun v=>w' v=w' x0
  have hSmin_ne : Smin.Nonempty:=⟨x0,mem_filter.mpr ⟨hx0S,rfl⟩⟩
  rcases Finset.exists_min_image Smin (fun v=>(S.filter (G.Adj v)).card) hSmin_ne with ⟨x,hxSmin,hxdeg⟩
  have hxS : x∈S:=(mem_filter.mp hxSmin).1
  have hwx_eq : w' x=w' x0:=(mem_filter.mp hxSmin).2
  have hx_min : ∀ v∈S,w' x≤w' v:=fun v hv=>hwx_eq ▸ hx0min v hv
  have hx_deg_min : ∀ v∈S,w' v=w' x→ (S.filter (G.Adj x)).card≤(S.filter (G.Adj v)).card:=fun v hv hveq =>
   hxdeg v (mem_filter.mpr ⟨hv,hveq.trans hwx_eq⟩)
  rcases build_global_decomp G S hMax hTF hnc w' δ hδ hw'_pos hw'_sum hreg x hxS hx_min with ⟨d⟩
  by_cases hdom : ∃ y∈S,∀ r∈d.R,G.Adj y r
  ·
   right
   rcases hdom with ⟨y,hyS,hydom⟩
   have h10:=d.hClaim10_dom y hyS hydom
   have hyNx : y∈d.Nx:=h10.1
   have hwx : w' x=3*δ - 1:=h10.2.1
   have hS'ne : (S.erase x).Nonempty :=
    erase_nonempty_of_wDeg_gt_third G S w' hw'_nn hw'_sum hdeg' x hxS
   have hUR : ∀ r∈d.U,r∈d.R:=fun r hr=>by
    rw [d.hU_def] at hr;rw [d.hR_def]
    rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
    exact mem_filter.mpr ⟨hrS,Or.inr (Or.inr ⟨h1,h2⟩)⟩
   have hVR : ∀ r∈d.Vset,r∈d.R:=fun r hr=>by
    rw [d.hV_def] at hr;rw [d.hR_def]
    rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
    exact mem_filter.mpr ⟨hrS,Or.inr (Or.inl ⟨h1,h2⟩)⟩
   have hWR : ∀ r∈d.W,r∈d.R:=fun r hr=>by
    rw [d.hW_def] at hr;rw [d.hR_def]
    rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
    exact mem_filter.mpr ⟨hrS,Or.inl ⟨h1,h2⟩⟩
   have huR : d.u∈d.R:=hUR d.u d.huU
   have hvR : d.v∈d.R:=hVR d.v d.hvV
   have hwR : d.w0∈d.R:=hWR d.w0 d.hwW
   have huS : d.u∈S:=by rw [d.hR_def] at huR;exact (mem_filter.mp huR).1
   have hvS : d.v∈S:=by rw [d.hR_def] at hvR;exact (mem_filter.mp hvR).1
   have hwS : d.w0∈S:=by rw [d.hR_def] at hwR;exact (mem_filter.mp hwR).1
   have hux : d.u≠x:=by have h:=d.huU;rw [d.hU_def] at h;exact (mem_erase.mp h).1
   have hvx : d.v≠x:=by have h:=d.hvV;rw [d.hV_def] at h;exact (mem_erase.mp h).1
   have hwx_ne : d.w0≠x:=by have h:=d.hwW;rw [d.hW_def] at h;exact (mem_erase.mp h).1
   have hyx : y≠x:=by
    rw [d.hNx] at hyNx;exact (G.ne_of_adj (mem_filter.mp hyNx).2).symm
   have huv : d.u≠d.v:=fun heq=>by
    have hu':=d.huU;rw [d.hU_def] at hu'
    have hv':=d.hvV;rw [d.hV_def] at hv'
    exact hux (d.habc_inter d.u huS (heq ▸ (mem_filter.mp (mem_erase.mp hv').2).2.1)
     (mem_filter.mp (mem_erase.mp hu').2).2.1
     (mem_filter.mp (mem_erase.mp hu').2).2.2)
   have huw : d.u≠d.w0:=fun heq=>by
    have hu':=d.huU;rw [d.hU_def] at hu'
    have hw':=d.hwW;rw [d.hW_def] at hw'
    exact hux (d.habc_inter d.u huS (heq ▸ (mem_filter.mp (mem_erase.mp hw').2).2.1)
     (mem_filter.mp (mem_erase.mp hu').2).2.1
     (mem_filter.mp (mem_erase.mp hu').2).2.2)
   have hvw : d.v≠d.w0:=fun heq=>by
    have hv':=d.hvV;rw [d.hV_def] at hv'
    have hw':=d.hwW;rw [d.hW_def] at hw'
    exact hvx (d.habc_inter d.v hvS (mem_filter.mp (mem_erase.mp hv').2).2.1
     (heq ▸ (mem_filter.mp (mem_erase.mp hw').2).2.2)
     (mem_filter.mp (mem_erase.mp hv').2).2.2)
   have huy : d.u≠y:=(G.ne_of_adj (hydom d.u huR)).symm
   have hvy : d.v≠y:=(G.ne_of_adj (hydom d.v hvR)).symm
   have hwy : d.w0≠y:=(G.ne_of_adj (hydom d.w0 hwR)).symm
   have hMax' : MaxTF G (S.erase x):=by
    refine ⟨fun a ha b hb c hc=>hMax.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc),?_⟩
    intro z hz z' hz' hne hna
    rcases hMax.2 z (mem_of_mem_erase hz) z' (mem_of_mem_erase hz') hne hna with ⟨p,hpS,hzp,hz'p⟩
    by_cases hpx : p=x
    ·subst p
     have hzNx : z∈d.Nx:=by rw [d.hNx];exact mem_filter.mpr ⟨mem_of_mem_erase hz,hzp.symm⟩
     have hz'Nx : z'∈d.Nx:=by rw [d.hNx];exact mem_filter.mpr ⟨mem_of_mem_erase hz',hz'p.symm⟩
     rcases d.hClaim7 z hzNx with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
     rcases d.hClaim7 z' hz'Nx with ⟨k1,k2⟩ | ⟨k1,k2⟩ | ⟨k1,k2⟩
     ·exact ⟨d.u,mem_erase.mpr ⟨hux,huS⟩,h1,k1⟩
     ·exact ⟨d.u,mem_erase.mpr ⟨hux,huS⟩,h1,k1⟩
     ·exact ⟨d.v,mem_erase.mpr ⟨hvx,hvS⟩,h2,k1⟩
     ·exact ⟨d.u,mem_erase.mpr ⟨hux,huS⟩,h1,k1⟩
     ·exact ⟨d.u,mem_erase.mpr ⟨hux,huS⟩,h1,k1⟩
     ·exact ⟨d.w0,mem_erase.mpr ⟨hwx_ne,hwS⟩,h2,k2⟩
     ·exact ⟨d.v,mem_erase.mpr ⟨hvx,hvS⟩,h1,k2⟩
     ·exact ⟨d.w0,mem_erase.mpr ⟨hwx_ne,hwS⟩,h2,k2⟩
     ·exact ⟨d.v,mem_erase.mpr ⟨hvx,hvS⟩,h1,k1⟩
    ·exact ⟨p,mem_erase.mpr ⟨hpx,hpS⟩,hzp,hz'p⟩
   let Δ : ℝ:=3*δ - 1
   have hΔ_pos : 0 < Δ:=by dsimp only [Δ];linarith
   let Q : Finset V:={d.u,d.v,d.w0,y}
   have hQ_sub : Q⊆S.erase x:=by
    intro s hs
    simp only [Q,mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    ·exact mem_erase.mpr ⟨hux,huS⟩
    ·exact mem_erase.mpr ⟨hvx,hvS⟩
    ·exact mem_erase.mpr ⟨hwx_ne,hwS⟩
    ·exact mem_erase.mpr ⟨hyx,hyS⟩
   have hQ_card : Q.card=4:=by
    simp [Q,huv,huw,huy,hvw,hvy,hwy]
   let w1 : V→ ℝ:=fun s=>w' s+(if s∈Q then Δ else 0)
   let tot : ℝ:=9*δ - 2
   have htot_pos : 0 < tot:=by dsimp only [tot];linarith
   let w'' : V→ ℝ:=fun s=>w1 s / tot
   have hw''_nn : ∀ s∈S.erase x,0≤w'' s:=fun s hs=>by
    dsimp only [w'',w1]
    have h1 : 0≤w' s:=hw'_nn s (mem_of_mem_erase hs)
    have h2 : 0≤(if s∈Q then Δ else 0):=by split_ifs<;>linarith
    exact div_nonneg (by linarith) (le_of_lt htot_pos)
   have hw1_sum : (∑ s∈S.erase x,w1 s)=tot:=by
    dsimp only [w1]
    rw [sum_add_distrib]
    have h1 : (∑ s∈S.erase x,w' s)=1 - w' x:=by
     linarith [Finset.add_sum_erase S w' hxS]
    have h2 : (∑ s∈S.erase x,if s∈Q then Δ else 0)=4*Δ:=by
     rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hQ_sub,
       Finset.sum_const,hQ_card];norm_num
    rw [h1,h2,hwx]
    dsimp only [Δ,tot];ring
   have hw''_sum : (∑ s∈S.erase x,w'' s)=1:=by
    dsimp only [w''];rw [← Finset.sum_div,hw1_sum,div_self (ne_of_gt htot_pos)]
   have hw1_deg : ∀ s∈S.erase x,4*δ - 1≤∑ t∈S.erase x,if G.Adj s t then w1 t else 0:=by
    intro s hs
    have hsS:=mem_of_mem_erase hs
    have hsplit : (∑ t∈S.erase x,if G.Adj s t then w1 t else 0) =
      (∑ t∈S.erase x,if G.Adj s t then w' t else 0) +
      (∑ t∈S.erase x,if G.Adj s t then (if t∈Q then Δ else 0) else 0):=by
     rw [← sum_add_distrib]
     refine sum_congr rfl fun t _=>by dsimp only [w1];split_ifs<;>ring
    rw [hsplit]
    have hbase : (∑ t∈S.erase x,if G.Adj s t then w' t else 0) =
      δ - (if G.Adj s x then w' x else 0):=by
     have h:=Finset.add_sum_erase S (fun t=>if G.Adj s t then w' t else 0) hxS
     linarith [hreg s hsS]
    rw [hbase]
    have hQsum : (∑ t∈S.erase x,if G.Adj s t then (if t∈Q then Δ else 0) else 0) =
      ((Q.filter (G.Adj s)).card : ℝ)*Δ:=by
     have hcon : ∀ t∈S.erase x,
       (if G.Adj s t then (if t∈Q then Δ else 0) else 0) =
       (if t∈Q.filter (G.Adj s) then Δ else 0):=fun t _=>by
      by_cases h1 : G.Adj s t<;>by_cases h2 : t∈Q<;>simp [h1,h2]
     rw [sum_congr rfl hcon,← sum_filter,filter_mem_eq_inter,
       inter_eq_right.mpr ((filter_subset _ _).trans hQ_sub),
       Finset.sum_const,nsmul_eq_mul]
    rw [hQsum]
    rcases d.hPart_cover s hsS with hNx | hR | hX | hY | hZ
    ·have hsx : G.Adj s x:=by rw [d.hNx] at hNx;exact (mem_filter.mp hNx).2.symm
     rw [if_pos hsx,hwx]
     have hcard2 : 2≤(Q.filter (G.Adj s)).card:=by
      rcases d.hClaim7 s hNx with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      ·have hsub : ({d.u,d.v} : Finset V)⊆Q.filter (G.Adj s):=fun t ht=>by
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        ·exact mem_filter.mpr ⟨by simp [Q],h1⟩
        ·exact mem_filter.mpr ⟨by simp [Q],h2⟩
       have hc : ({d.u,d.v} : Finset V).card=2:=by simp [huv]
       linarith [card_le_card hsub]
      ·have hsub : ({d.u,d.w0} : Finset V)⊆Q.filter (G.Adj s):=fun t ht=>by
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        ·exact mem_filter.mpr ⟨by simp [Q],h1⟩
        ·exact mem_filter.mpr ⟨by simp [Q],h2⟩
       have hc : ({d.u,d.w0} : Finset V).card=2:=by simp [huw]
       linarith [card_le_card hsub]
      ·have hsub : ({d.v,d.w0} : Finset V)⊆Q.filter (G.Adj s):=fun t ht=>by
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        ·exact mem_filter.mpr ⟨by simp [Q],h1⟩
        ·exact mem_filter.mpr ⟨by simp [Q],h2⟩
       have hc : ({d.v,d.w0} : Finset V).card=2:=by simp [hvw]
       linarith [card_le_card hsub]
     have hcard2R : (2 : ℝ)≤((Q.filter (G.Adj s)).card : ℝ):=by exact_mod_cast hcard2
     nlinarith [hΔ_pos]
    ·have hnsx : ¬ G.Adj s x:=fun h=>by
      have ha' : d.a∈S.filter (G.Adj x):=d.hNx ▸ d.haNx
      have hb' : d.b∈S.filter (G.Adj x):=d.hNx ▸ d.hbNx
      have h1:=d.hR_ind s hR x (by
       rw [d.hR_def]
       exact mem_filter.mpr ⟨hxS,Or.inl ⟨(mem_filter.mp ha').2.symm,(mem_filter.mp hb').2.symm⟩⟩)
      exact h1 h
     rw [if_neg hnsx]
     have hmem : y∈Q.filter (G.Adj s):=mem_filter.mpr ⟨by simp [Q],(hydom s hR).symm⟩
     have hcard1 : (1 : ℝ)≤((Q.filter (G.Adj s)).card : ℝ):=by
      exact_mod_cast Finset.one_le_card.mpr ⟨y,hmem⟩
     nlinarith [hΔ_pos]
    ·have hnsx : ¬ G.Adj s x:=fun h=>by
      have ha' : d.a∈S.filter (G.Adj x):=d.hNx ▸ d.haNx
      rw [d.hX_def] at hX
      exact hMax.1 x hxS d.a (mem_filter.mp ha').1 s hsS
       ⟨(mem_filter.mp ha').2,(mem_filter.mp (mem_sdiff.mp hX).1).2,h⟩
     rw [if_neg hnsx]
     have hmem : d.u∈Q.filter (G.Adj s):=mem_filter.mpr ⟨by simp [Q],(d.hClaim5_X s hX).symm⟩
     have hcard1 : (1 : ℝ)≤((Q.filter (G.Adj s)).card : ℝ):=by
      exact_mod_cast Finset.one_le_card.mpr ⟨d.u,hmem⟩
     nlinarith [hΔ_pos]
    ·have hnsx : ¬ G.Adj s x:=fun h=>by
      have hb' : d.b∈S.filter (G.Adj x):=d.hNx ▸ d.hbNx
      rw [d.hY_def] at hY
      exact hMax.1 x hxS d.b (mem_filter.mp hb').1 s hsS
       ⟨(mem_filter.mp hb').2,(mem_filter.mp (mem_sdiff.mp hY).1).2,h⟩
     rw [if_neg hnsx]
     have hmem : d.v∈Q.filter (G.Adj s):=mem_filter.mpr ⟨by simp [Q],(d.hClaim5_Y s hY).symm⟩
     have hcard1 : (1 : ℝ)≤((Q.filter (G.Adj s)).card : ℝ):=by
      exact_mod_cast Finset.one_le_card.mpr ⟨d.v,hmem⟩
     nlinarith [hΔ_pos]
    ·have hnsx : ¬ G.Adj s x:=fun h=>by
      have hc' : d.c∈S.filter (G.Adj x):=d.hNx ▸ d.hcNx
      rw [d.hZ_def] at hZ
      exact hMax.1 x hxS d.c (mem_filter.mp hc').1 s hsS
       ⟨(mem_filter.mp hc').2,(mem_filter.mp (mem_sdiff.mp hZ).1).2,h⟩
     rw [if_neg hnsx]
     have hmem : d.w0∈Q.filter (G.Adj s):=mem_filter.mpr ⟨by simp [Q],(d.hClaim5_Z s hZ).symm⟩
     have hcard1 : (1 : ℝ)≤((Q.filter (G.Adj s)).card : ℝ):=by
      exact_mod_cast Finset.one_le_card.mpr ⟨d.w0,hmem⟩
     nlinarith [hΔ_pos]
   have hdeg'' : ∀ s∈S.erase x,(1 / 3 : ℝ) < ∑ t∈S.erase x,if G.Adj s t then w'' t else 0:=by
    intro s hs
    have hcon : (∑ t∈S.erase x,if G.Adj s t then w'' t else 0) =
      (∑ t∈S.erase x,if G.Adj s t then w1 t else 0) / tot:=by
     rw [Finset.sum_div]
     refine sum_congr rfl fun t _=>by dsimp only [w''];split_ifs<;>simp
    rw [hcon,lt_div_iff₀ htot_pos]
    have h1:=hw1_deg s hs
    dsimp only [tot];linarith
   have hTF_nc:=erase_twinFree_and_not_col3 G S hMax hTF x hxS hS'ne hMax' w'' hw''_nn hw''_sum hdeg''
   exact ⟨x,hxS,w'',hMax',hTF_nc.1,hTF_nc.2,hw''_nn,hw''_sum,hdeg''⟩
  ·
   push Not at hdom
   left
   exact ⟨w',δ,x,hδ,hw'_pos,hw'_sum,hreg,hxS,hx_min,hx_deg_min,d,hdom⟩
end OMA.R3H2.BT_M11_Deletion
namespace OMA.R3H2.BT_M6_Tripartite
open Finset SimpleGraph
lemma twoK2_free_dominating_or_isolated {V : Type*} (G : SimpleGraph V)
  (X Y : Finset V) (hX : X.Nonempty)
  (h2 : ∀ x∈X,∀ x'∈X,∀ y∈Y,∀ y'∈Y,
   G.Adj x y→ G.Adj x' y'→ G.Adj x y'∨G.Adj x' y) :
  (∃ x∈X,∀ y∈Y,G.Adj x y)∨(∃ y∈Y,∀ x∈X,¬ G.Adj x y):=by
 classical
 obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image X (fun x=>(Y.filter (G.Adj x)).card) hX
 by_cases hdom : ∀ y∈Y,G.Adj x y
 ·exact Or.inl ⟨x,hx,hdom⟩
 ·right
  obtain ⟨y,hdom'⟩:=not_forall.mp hdom
  obtain ⟨hy,hxy⟩:=Classical.not_imp.mp hdom'
  refine ⟨y,hy,?_⟩
  intro x' hx' hx'y
  have hsubset : Y.filter (G.Adj x)⊆Y.filter (G.Adj x'):=by
   intro y' hy'
   obtain ⟨hy'Y,hxy'⟩:=mem_filter.mp hy'
   rcases h2 x hx x' hx' y' hy'Y y hy hxy' hx'y with h | h
   ·exact absurd h hxy
   ·exact mem_filter.mpr ⟨hy'Y,h⟩
  have hss : Y.filter (G.Adj x) ⊂ Y.filter (G.Adj x') :=
   (Finset.ssubset_iff_of_subset hsubset).mpr
    ⟨y,mem_filter.mpr ⟨hy,hx'y⟩,fun h=>hxy (mem_filter.mp h).2⟩
  exact absurd (card_lt_card hss) (not_lt.mpr (hmax x' hx'))
structure MaxSimpleTri {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V) : Prop where
 hXY_disj : Disjoint X Y
 hYZ_disj : Disjoint Y Z
 hZX_disj : Disjoint Z X
 hX_ind : ∀ x1∈X,∀ x2∈X,¬ G.Adj x1 x2
 hY_ind : ∀ y1∈Y,∀ y2∈Y,¬ G.Adj y1 y2
 hZ_ind : ∀ z1∈Z,∀ z2∈Z,¬ G.Adj z1 z2
 htf : ∀ x∈X,∀ y∈Y,∀ z∈Z,¬ (G.Adj x y∧G.Adj y z∧G.Adj z x)
 hmax_XY : ∀ x∈X,∀ y∈Y,¬ G.Adj x y→ ∃ z∈Z,G.Adj x z∧G.Adj y z
 hmax_YZ : ∀ y∈Y,∀ z∈Z,¬ G.Adj y z→ ∃ x∈X,G.Adj y x∧G.Adj z x
 hmax_ZX : ∀ z∈Z,∀ x∈X,¬ G.Adj z x→ ∃ y∈Y,G.Adj z y∧G.Adj x y
 h2K2_XY : ∀ x1∈X,∀ x2∈X,∀ y1∈Y,∀ y2∈Y,G.Adj x1 y1→ G.Adj x2 y2→ G.Adj x1 y2∨G.Adj x2 y1
 h2K2_YZ : ∀ y1∈Y,∀ y2∈Y,∀ z1∈Z,∀ z2∈Z,G.Adj y1 z1→ G.Adj y2 z2→ G.Adj y1 z2∨G.Adj y2 z1
 h2K2_ZX : ∀ z1∈Z,∀ z2∈Z,∀ x1∈X,∀ x2∈X,G.Adj z1 x1→ G.Adj z2 x2→ G.Adj z1 x2∨G.Adj z2 x1
structure TriTwinFree {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V) : Prop where
 hX : ∀ x1∈X,∀ x2∈X,(∀ y∈Y,G.Adj x1 y↔G.Adj x2 y)→ (∀ z∈Z,G.Adj x1 z↔G.Adj x2 z)→ x1=x2
 hY : ∀ y1∈Y,∀ y2∈Y,(∀ x∈X,G.Adj y1 x↔G.Adj y2 x)→ (∀ z∈Z,G.Adj y1 z↔G.Adj y2 z)→ y1=y2
 hZ : ∀ z1∈Z,∀ z2∈Z,(∀ x∈X,G.Adj z1 x↔G.Adj z2 x)→ (∀ y∈Y,G.Adj z1 y↔G.Adj z2 y)→ z1=z2
lemma non_twin_path3 {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) {x1 x2 : V} (hx1 : x1∈X) (hx2 : x2∈X)
  (hnt : ¬ ((∀ y∈Y,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z,G.Adj x1 z↔G.Adj x2 z))) :
  ∃ y∈Y,∃ z∈Z,
   (G.Adj x1 y∧G.Adj y z∧G.Adj z x2∧¬ G.Adj x2 y∧¬ G.Adj x1 z) ∨
   (G.Adj x2 y∧G.Adj y z∧G.Adj z x1∧¬ G.Adj x1 y∧¬ G.Adj x2 z):=by
 by_cases hY : ∀ y∈Y,G.Adj x1 y↔G.Adj x2 y
 ·have hZ : ¬ ∀ z∈Z,G.Adj x1 z↔G.Adj x2 z:=fun h=>hnt ⟨hY,h⟩
  push Not at hZ
  rcases hZ with ⟨z,hzZ,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
  ·rcases hM.hmax_ZX z hzZ x2 hx2 (fun h=>h2 h.symm) with ⟨y,hyY,hzy,hx2y⟩
   have h1y : ¬ G.Adj x1 y:=fun h=>hM.htf x1 hx1 y hyY z hzZ ⟨h,hzy.symm,h1.symm⟩
   exact ⟨y,hyY,z,hzZ,Or.inr ⟨hx2y,hzy.symm,h1.symm,h1y,h2⟩⟩
  ·rcases hM.hmax_ZX z hzZ x1 hx1 (fun h=>h1 h.symm) with ⟨y,hyY,hzy,hx1y⟩
   have h2y : ¬ G.Adj x2 y:=fun h=>hM.htf x2 hx2 y hyY z hzZ ⟨h,hzy.symm,h2.symm⟩
   exact ⟨y,hyY,z,hzZ,Or.inl ⟨hx1y,hzy.symm,h2.symm,h2y,h1⟩⟩
 ·push Not at hY
  rcases hY with ⟨y,hyY,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
  ·rcases hM.hmax_XY x2 hx2 y hyY h2 with ⟨z,hzZ,hx2z,hyz⟩
   have h1z : ¬ G.Adj x1 z:=fun h=>hM.htf x1 hx1 y hyY z hzZ ⟨h1,hyz,h.symm⟩
   exact ⟨y,hyY,z,hzZ,Or.inl ⟨h1,hyz,hx2z.symm,h2,h1z⟩⟩
  ·rcases hM.hmax_XY x1 hx1 y hyY h1 with ⟨z,hzZ,hx1z,hyz⟩
   have h2z : ¬ G.Adj x2 z:=fun h=>hM.htf x2 hx2 y hyY z hzZ ⟨h2,hyz,h.symm⟩
   exact ⟨y,hyY,z,hzZ,Or.inr ⟨h2,hyz,hx1z.symm,h1,h2z⟩⟩
lemma exists_central_vertex {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
  (∃ x∈X,(∀ y∈Y,G.Adj x y)∧(∀ z∈Z,¬ G.Adj x z)) ∨
  (∃ y∈Y,(∀ z∈Z,G.Adj y z)∧(∀ x∈X,¬ G.Adj y x)) ∨
  (∃ z∈Z,(∀ x∈X,G.Adj z x)∧(∀ y∈Y,¬ G.Adj z y)):=by
 have h1:=twoK2_free_dominating_or_isolated G X Y hX hM.h2K2_XY
 have h2:=twoK2_free_dominating_or_isolated G Y Z hY hM.h2K2_YZ
 have h3:=twoK2_free_dominating_or_isolated G Z X hZ hM.h2K2_ZX
 rcases h1 with ⟨x0,hx0,hdomX⟩ | ⟨y0,hy0,hisoY⟩
 ·rcases h2 with ⟨y0,hy0,hdomY⟩ | ⟨z0,hz0,hisoZ⟩
  ·rcases h3 with ⟨z0,hz0,hdomZ⟩ | ⟨x1,hx1,hisoX⟩
   ·exact (hM.htf x0 hx0 y0 hy0 z0 hz0 ⟨hdomX y0 hy0,hdomY z0 hz0,hdomZ x0 hx0⟩).elim
   ·left
    refine ⟨x1,hx1,?_,fun z hz h=>hisoX z hz h.symm⟩
    intro y hy
    by_contra hna
    rcases hM.hmax_XY x1 hx1 y hy hna with ⟨z,hzZ,hxz,_⟩
    exact hisoX z hzZ hxz.symm
  ·right;right
   refine ⟨z0,hz0,?_,fun y hy h=>hisoZ y hy h.symm⟩
   intro x hx
   by_contra hna
   rcases hM.hmax_ZX z0 hz0 x hx hna with ⟨y,hyY,hzy,_⟩
   exact hisoZ y hyY hzy.symm
 ·right;left
  refine ⟨y0,hy0,?_,fun x hx h=>hisoY x hx h.symm⟩
  intro z hz
  by_contra hna
  rcases hM.hmax_YZ y0 hy0 z hz hna with ⟨x,hxX,hyx,_⟩
  exact hisoY x hxX hyx.symm
lemma erase_central_X {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z)
  {v : V} (hvX : v∈X)
  (hcent : ((∀ y∈Y,G.Adj v y)∧(∀ z∈Z,¬ G.Adj v z)) ∨
       ((∀ z∈Z,G.Adj v z)∧(∀ y∈Y,¬ G.Adj v y))) :
  MaxSimpleTri G (X.erase v) Y Z∧TriTwinFree G (X.erase v) Y Z:=by
 have hsub : X.erase v⊆X:=Finset.erase_subset v X
 refine ⟨⟨Finset.disjoint_of_subset_left hsub hM.hXY_disj,hM.hYZ_disj,
   Finset.disjoint_of_subset_right hsub hM.hZX_disj,
   fun x1 h1 x2 h2=>hM.hX_ind x1 (hsub h1) x2 (hsub h2),
   hM.hY_ind,hM.hZ_ind,
   fun x hx=>hM.htf x (hsub hx),
   fun x hx=>hM.hmax_XY x (hsub hx),
   ?_,
   fun z hz x hx=>hM.hmax_ZX z hz x (hsub hx),
   fun x1 h1 x2 h2=>hM.h2K2_XY x1 (hsub h1) x2 (hsub h2),
   hM.h2K2_YZ,
   fun z1 h1 z2 h2 x1 hx1 x2 hx2=>hM.h2K2_ZX z1 h1 z2 h2 x1 (hsub hx1) x2 (hsub hx2)⟩,
  ⟨fun x1 h1 x2 h2=>hT.hX x1 (hsub h1) x2 (hsub h2),?_,?_⟩⟩
 ·intro y hy z hz hna
  rcases hM.hmax_YZ y hy z hz hna with ⟨x,hxX,hyx,hzx⟩
  have hxv : x≠v:=fun heq=>by
   subst heq
   rcases hcent with ⟨_,hnoZ⟩ | ⟨_,hnoY⟩
   ·exact hnoZ z hz hzx.symm
   ·exact hnoY y hy hyx.symm
  exact ⟨x,mem_erase.mpr ⟨hxv,hxX⟩,hyx,hzx⟩
 ·intro y1 h1 y2 h2 hXeq hZeq
  refine hT.hY y1 h1 y2 h2 (fun x hx=>?_) hZeq
  by_cases hxv : x=v
  ·subst hxv
   rcases hcent with ⟨hdomY,_⟩ | ⟨_,hnoY⟩
   ·exact ⟨fun _=>(hdomY y2 h2).symm,fun _=>(hdomY y1 h1).symm⟩
   ·exact ⟨fun h=>(hnoY y1 h1 h.symm).elim,fun h=>(hnoY y2 h2 h.symm).elim⟩
  ·exact hXeq x (mem_erase.mpr ⟨hxv,hx⟩)
 ·intro z1 h1 z2 h2 hXeq hYeq
  refine hT.hZ z1 h1 z2 h2 (fun x hx=>?_) hYeq
  by_cases hxv : x=v
  ·subst hxv
   rcases hcent with ⟨_,hnoZ⟩ | ⟨hdomZ,_⟩
   ·exact ⟨fun h=>(hnoZ z1 h1 h.symm).elim,fun h=>(hnoZ z2 h2 h.symm).elim⟩
   ·exact ⟨fun _=>(hdomZ z2 h2).symm,fun _=>(hdomZ z1 h1).symm⟩
  ·exact hXeq x (mem_erase.mpr ⟨hxv,hx⟩)
lemma maxSimpleTri_cycle {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) : MaxSimpleTri G Y Z X :=
 ⟨hM.hYZ_disj,hM.hZX_disj,hM.hXY_disj,hM.hY_ind,hM.hZ_ind,hM.hX_ind,
  fun y hy z hz x hx ⟨h1,h2,h3⟩=>hM.htf x hx y hy z hz ⟨h3,h1,h2⟩,
  hM.hmax_YZ,hM.hmax_ZX,hM.hmax_XY,hM.h2K2_YZ,hM.h2K2_ZX,hM.h2K2_XY⟩
lemma triTwinFree_cycle {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hT : TriTwinFree G X Y Z) : TriTwinFree G Y Z X :=
 ⟨fun y1 h1 y2 h2 hZ hX=>hT.hY y1 h1 y2 h2 hX hZ,
  fun z1 h1 z2 h2 hY hX=>hT.hZ z1 h1 z2 h2 hX hY,
  fun x1 h1 x2 h2 hY hZ=>hT.hX x1 h1 x2 h2 hY hZ⟩
structure TriModel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (X Y Z : Finset V) (a b c : ℕ) where
 fX : Fin a→ V
 fY : Fin b→ V
 fZ : Fin c→ V
 hfX_inj : Function.Injective fX
 hfY_inj : Function.Injective fY
 hfZ_inj : Function.Injective fZ
 hX_eq : Finset.univ.image fX=X
 hY_eq : Finset.univ.image fY=Y
 hZ_eq : Finset.univ.image fZ=Z
 hXY : ∀ (i : Fin a) (j : Fin b),G.Adj (fX i) (fY j)↔i.1≤j.1
 hYZ : ∀ (j : Fin b) (k : Fin c),G.Adj (fY j) (fZ k)↔j.1≤k.1
 hZX : ∀ (k : Fin c) (i : Fin a),G.Adj (fZ k) (fX i)↔k.1 < i.1
def Perm3 {V : Type*} (X Y Z X' Y' Z' : Finset V) : Prop :=
 (X'=X∧Y'=Y∧Z'=Z)∨(X'=X∧Y'=Z∧Z'=Y) ∨
 (X'=Y∧Y'=X∧Z'=Z)∨(X'=Y∧Y'=Z∧Z'=X) ∨
 (X'=Z∧Y'=X∧Z'=Y)∨(X'=Z∧Y'=Y∧Z'=X)
lemma perm3_trans {V : Type*} {X Y Z X1 Y1 Z1 X2 Y2 Z2 : Finset V}
  (h1 : Perm3 X Y Z X1 Y1 Z1) (h2 : Perm3 X1 Y1 Z1 X2 Y2 Z2) : Perm3 X Y Z X2 Y2 Z2:=by
 rcases h1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
 rcases h2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
 simp [Perm3]
lemma perm3_symm {V : Type*} {X Y Z X' Y' Z' : Finset V}
  (h : Perm3 X Y Z X' Y' Z') : Perm3 X' Y' Z' X Y Z:=by
 rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
 simp [Perm3]
lemma maxSimpleTri_swapYZ {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) : MaxSimpleTri G X Z Y :=
 ⟨hM.hZX_disj.symm,hM.hYZ_disj.symm,hM.hXY_disj.symm,hM.hX_ind,hM.hZ_ind,hM.hY_ind,
  fun x hx z hz y hy ⟨h1,h2,h3⟩=>hM.htf x hx y hy z hz ⟨h3.symm,h2.symm,h1.symm⟩,
  fun x hx z hz hna=>by
   rcases hM.hmax_ZX z hz x hx (fun h=>hna h.symm) with ⟨y,hy,h1,h2⟩;exact ⟨y,hy,h2,h1⟩,
  fun z hz y hy hna=>by
   rcases hM.hmax_YZ y hy z hz (fun h=>hna h.symm) with ⟨x,hx,h1,h2⟩;exact ⟨x,hx,h2,h1⟩,
  fun y hy x hx hna=>by
   rcases hM.hmax_XY x hx y hy (fun h=>hna h.symm) with ⟨z,hz,h1,h2⟩;exact ⟨z,hz,h2,h1⟩,
  fun x1 h1 x2 h2 z1 k1 z2 k2 e1 e2=>by
   rcases hM.h2K2_ZX z1 k1 z2 k2 x1 h1 x2 h2 e1.symm e2.symm with h | h
   ·exact Or.inr h.symm
   ·exact Or.inl h.symm,
  fun z1 k1 z2 k2 y1 h1 y2 h2 e1 e2=>by
   rcases hM.h2K2_YZ y1 h1 y2 h2 z1 k1 z2 k2 e1.symm e2.symm with h | h
   ·exact Or.inr h.symm
   ·exact Or.inl h.symm,
  fun y1 h1 y2 h2 x1 k1 x2 k2 e1 e2=>by
   rcases hM.h2K2_XY x1 k1 x2 k2 y1 h1 y2 h2 e1.symm e2.symm with h | h
   ·exact Or.inr h.symm
   ·exact Or.inl h.symm⟩
lemma triTwinFree_swapYZ {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
  (hT : TriTwinFree G X Y Z) : TriTwinFree G X Z Y :=
 ⟨fun x1 h1 x2 h2 hZ hY=>hT.hX x1 h1 x2 h2 hY hZ,
  hT.hZ,
  hT.hY⟩
lemma maxSimpleTri_perm3 {V : Type*} (G : SimpleGraph V) {X Y Z X' Y' Z' : Finset V}
  (hM : MaxSimpleTri G X Y Z) (hp : Perm3 X Y Z X' Y' Z') : MaxSimpleTri G X' Y' Z':=by
 rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
 ·exact hM
 ·exact maxSimpleTri_swapYZ G _ _ _ hM
 ·exact maxSimpleTri_cycle G _ _ _ (maxSimpleTri_swapYZ G _ _ _ (maxSimpleTri_cycle G _ _ _ (maxSimpleTri_cycle G _ _ _ hM)))
 ·exact maxSimpleTri_cycle G _ _ _ hM
 ·exact maxSimpleTri_cycle G _ _ _ (maxSimpleTri_cycle G _ _ _ hM)
 ·exact maxSimpleTri_swapYZ G _ _ _ (maxSimpleTri_cycle G _ _ _ (maxSimpleTri_cycle G _ _ _ hM))
lemma triTwinFree_perm3 {V : Type*} (G : SimpleGraph V) {X Y Z X' Y' Z' : Finset V}
  (hT : TriTwinFree G X Y Z) (hp : Perm3 X Y Z X' Y' Z') : TriTwinFree G X' Y' Z':=by
 rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
 ·exact hT
 ·exact triTwinFree_swapYZ G _ _ _ hT
 ·exact triTwinFree_cycle G _ _ _ (triTwinFree_swapYZ G _ _ _ (triTwinFree_cycle G _ _ _ (triTwinFree_cycle G _ _ _ hT)))
 ·exact triTwinFree_cycle G _ _ _ hT
 ·exact triTwinFree_cycle G _ _ _ (triTwinFree_cycle G _ _ _ hT)
 ·exact triTwinFree_swapYZ G _ _ _ (triTwinFree_cycle G _ _ _ (triTwinFree_cycle G _ _ _ hT))
private lemma extend_triModel_X {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (X Y Z : Finset V) (v : V) (hvX : v∈X)
  (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z)
  (hcent : ((∀ y∈Y,G.Adj v y)∧(∀ z∈Z,¬ G.Adj v z)) ∨
       ((∀ z∈Z,G.Adj v z)∧(∀ y∈Y,¬ G.Adj v y)))
  {a b c : ℕ} (hcb : c≤b) (hba : b≤a) (hac : a≤c+1)
  (m : TriModel G (X.erase v) Y Z a b c) :
  ∃ (X1 Y1 Z1 : Finset V) (a1 b1 c1 : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c1≤b1∧b1≤a1∧a1≤c1+1 ∧
   Nonempty (TriModel G X1 Y1 Z1 a1 b1 c1):=by
 have hXmem : ∀ i : Fin a,m.fX i∈X.erase v:=fun i=>(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ i))
 have hYmem : ∀ j : Fin b,m.fY j∈Y:=fun j=>(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ j))
 have hZmem : ∀ k : Fin c,m.fZ k∈Z:=fun k=>(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ k))
 rcases hcent with ⟨hdomY,hnoZ⟩ | ⟨hdomZ,hnoY⟩
 ·
  by_cases ha : a=0
  ·have hb : b=0:=by omega
   have hc : c=0:=by omega
   subst ha hb hc
   have hXeq : X={v}:=by
    ext u;constructor
    ·intro hu;by_contra huv
     have h1 : u∈X.erase v:=mem_erase.mpr ⟨by simpa using huv,hu⟩
     rw [← m.hX_eq] at h1;rcases mem_image.mp h1 with ⟨i,_,_⟩;exact Fin.elim0 i
    ·intro hu;simp only [mem_singleton] at hu;exact hu ▸ hvX
   refine ⟨X,Y,Z,1,0,0,Or.inl ⟨rfl,rfl,rfl⟩,by omega,by omega,by omega,⟨{
    fX:=fun _=>v,fY:=Fin.elim0,fZ:=Fin.elim0,
    hfX_inj:=fun i j _=>Subsingleton.elim i j,
    hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hXeq];ext u;simp,
    hY_eq:=by rw [← m.hY_eq];ext u;simp,
    hZ_eq:=by rw [← m.hZ_eq];ext u;simp,
    hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
  ·
   exfalso
   let x0 : V:=m.fX ⟨0,by omega⟩
   have hx0_er : x0∈X.erase v:=hXmem ⟨0,by omega⟩
   have hv_eq : v=x0:=hT.hX v hvX x0 (mem_of_mem_erase hx0_er)
    (fun y hy=>by
     rw [← m.hY_eq] at hy;rcases mem_image.mp hy with ⟨j,_,rfl⟩
     exact ⟨fun _=>(m.hXY ⟨0,by omega⟩ j).mpr (Nat.zero_le _),fun _=>hdomY _ (hYmem j)⟩)
    (fun z hz=>by
     rw [← m.hZ_eq] at hz;rcases mem_image.mp hz with ⟨k,_,rfl⟩
     exact ⟨fun h=>(hnoZ _ (hZmem k) h).elim,fun h=>by
      have hk:=(m.hZX k ⟨0,by omega⟩).mp h.symm;dsimp at hk;omega⟩)
   exact (mem_erase.mp hx0_er).1 hv_eq.symm
 ·
  by_cases hba_eq : a=c+1
  ·by_cases hbc_eq : b=c
   ·
    exfalso
    let xc : V:=m.fX ⟨c,by omega⟩
    have hxc_er : xc∈X.erase v:=hXmem ⟨c,by omega⟩
    have hv_eq : v=xc:=hT.hX v hvX xc (mem_of_mem_erase hxc_er)
     (fun y hy=>by
      rw [← m.hY_eq] at hy;rcases mem_image.mp hy with ⟨j,_,rfl⟩
      exact ⟨fun h=>(hnoY _ (hYmem j) h).elim,fun h=>by
       have hj:=(m.hXY ⟨c,by omega⟩ j).mp h;dsimp at hj;have:=j.2;omega⟩)
     (fun z hz=>by
      rw [← m.hZ_eq] at hz;rcases mem_image.mp hz with ⟨k,_,rfl⟩
      exact ⟨fun _=>((m.hZX k ⟨c,by omega⟩).mpr k.2).symm,fun _=>hdomZ _ (hZmem k)⟩)
    exact (mem_erase.mp hxc_er).1 hv_eq.symm
   ·
    exfalso
    let yc : V:=m.fY ⟨c,by omega⟩
    rcases hM.hmax_XY v hvX yc (hYmem ⟨c,by omega⟩) (hnoY yc (hYmem ⟨c,by omega⟩)) with ⟨z,hzZ,_,hycz⟩
    rw [← m.hZ_eq] at hzZ;rcases mem_image.mp hzZ with ⟨k,_,rfl⟩
    have hk:=(m.hYZ ⟨c,by omega⟩ k).mp hycz;dsimp at hk;have:=k.2;omega
  ·
   have ha_eq : a=c:=by omega
   have hb_eq : b=c:=by omega
   subst a;subst b
   let fX' : Fin (c+1)→ V:=fun i=>if h : i.1 < c then m.fX ⟨i.1,h⟩ else v
   have hfX'_inj : Function.Injective fX':=by
    intro i j hij
    dsimp only [fX'] at hij
    by_cases hi : i.1 < c<;>by_cases hj : j.1 < c
    ·simp only [hi,hj,↓reduceDIte] at hij
     have h:=congrArg Fin.val (m.hfX_inj hij);exact Fin.ext h
    ·simp only [hi,hj,↓reduceDIte] at hij
     exact ((mem_erase.mp (hXmem ⟨i.1,hi⟩)).1 hij).elim
    ·simp only [hi,hj,↓reduceDIte] at hij
     exact ((mem_erase.mp (hXmem ⟨j.1,hj⟩)).1 hij.symm).elim
    ·exact Fin.ext (by omega)
   have hX'_eq : Finset.univ.image fX'=X:=by
    ext u;simp only [mem_image,mem_univ,true_and]
    constructor
    ·rintro ⟨i,rfl⟩;dsimp only [fX'];split_ifs with hi
     ·exact mem_of_mem_erase (hXmem ⟨i.1,hi⟩)
     ·exact hvX
    ·intro hu
     by_cases huv : u=v
     ·exact ⟨⟨c,by omega⟩,by dsimp only [fX'];simp [huv]⟩
     ·have h1 : u∈X.erase v:=mem_erase.mpr ⟨huv,hu⟩
      rw [← m.hX_eq] at h1;rcases mem_image.mp h1 with ⟨i,_,rfl⟩
      exact ⟨⟨i.1,by omega⟩,by dsimp only [fX'];simp [i.2]⟩
   refine ⟨X,Y,Z,c+1,c,c,Or.inl ⟨rfl,rfl,rfl⟩,le_refl c,by omega,le_refl _,⟨{
    fX:=fX',fY:=m.fY,fZ:=m.fZ,
    hfX_inj:=hfX'_inj,hfY_inj:=m.hfY_inj,hfZ_inj:=m.hfZ_inj,
    hX_eq:=hX'_eq,hY_eq:=m.hY_eq,hZ_eq:=m.hZ_eq,
    hXY:=fun i j=>by
     dsimp only [fX'];split_ifs with hi
     ·exact m.hXY ⟨i.1,hi⟩ j
     ·exact ⟨fun h=>(hnoY _ (hYmem j) h).elim,fun h=>by omega⟩,
    hYZ:=m.hYZ,
    hZX:=fun k i=>by
     dsimp only [fX'];split_ifs with hi
     ·exact m.hZX k ⟨i.1,hi⟩
     ·exact ⟨fun _=>by omega,fun _=>(hdomZ _ (hZmem k)).symm⟩
   }⟩⟩
private lemma extend_triModel_Y {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (X Y Z : Finset V) (v : V) (hvY : v∈Y)
  (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z)
  (hcent : ((∀ x∈X,G.Adj v x)∧(∀ z∈Z,¬ G.Adj v z)) ∨
       ((∀ z∈Z,G.Adj v z)∧(∀ x∈X,¬ G.Adj v x)))
  {a b c : ℕ} (hcb : c≤b) (hba : b≤a) (hac : a≤c+1)
  (m : TriModel G X (Y.erase v) Z a b c) :
  ∃ (X1 Y1 Z1 : Finset V) (a1 b1 c1 : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c1≤b1∧b1≤a1∧a1≤c1+1 ∧
   Nonempty (TriModel G X1 Y1 Z1 a1 b1 c1):=by
 have hXmem : ∀ i : Fin a,m.fX i∈X:=fun i=>(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ i))
 have hYmem : ∀ j : Fin b,m.fY j∈Y.erase v:=fun j=>(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ j))
 have hZmem : ∀ k : Fin c,m.fZ k∈Z:=fun k=>(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ k))
 rcases hcent with ⟨hdomX,hnoZ⟩ | ⟨hdomZ,hnoX⟩
 ·
  by_cases hbc : b=c+1
  ·
   exfalso
   let yc : V:=m.fY ⟨c,by omega⟩
   have hyc_er : yc∈Y.erase v:=hYmem ⟨c,by omega⟩
   have hv_eq : v=yc:=hT.hY v hvY yc (mem_of_mem_erase hyc_er)
    (fun x hx=>by
     rw [← m.hX_eq] at hx;rcases mem_image.mp hx with ⟨i,_,rfl⟩
     exact ⟨fun _=>((m.hXY i ⟨c,by omega⟩).mpr (by dsimp;have:=i.2;omega)).symm,fun _=>hdomX _ (hXmem i)⟩)
    (fun z hz=>by
     rw [← m.hZ_eq] at hz;rcases mem_image.mp hz with ⟨k,_,rfl⟩
     exact ⟨fun h=>(hnoZ _ (hZmem k) h).elim,fun h=>by
      have hk:=(m.hYZ ⟨c,by omega⟩ k).mp h;dsimp at hk;have:=k.2;omega⟩)
   exact (mem_erase.mp hyc_er).1 hv_eq.symm
  ·have hb_eq : b=c:=by omega
   by_cases hac_eq : a=c+1
   ·
    subst b;subst a
    let fY' : Fin (c+1)→ V:=fun j=>if h : j.1 < c then m.fY ⟨j.1,h⟩ else v
    have hfY'_inj : Function.Injective fY':=by
     intro i j hij
     dsimp only [fY'] at hij
     by_cases hi : i.1 < c<;>by_cases hj : j.1 < c
     ·simp only [hi,hj,↓reduceDIte] at hij
      have h:=congrArg Fin.val (m.hfY_inj hij);exact Fin.ext h
     ·simp only [hi,hj,↓reduceDIte] at hij
      exact ((mem_erase.mp (hYmem ⟨i.1,hi⟩)).1 hij).elim
     ·simp only [hi,hj,↓reduceDIte] at hij
      exact ((mem_erase.mp (hYmem ⟨j.1,hj⟩)).1 hij.symm).elim
     ·exact Fin.ext (by omega)
    have hY'_eq : Finset.univ.image fY'=Y:=by
     ext u;simp only [mem_image,mem_univ,true_and]
     constructor
     ·rintro ⟨j,rfl⟩;dsimp only [fY'];split_ifs with hj
      ·exact mem_of_mem_erase (hYmem ⟨j.1,hj⟩)
      ·exact hvY
     ·intro hu
      by_cases huv : u=v
      ·exact ⟨⟨c,by omega⟩,by dsimp only [fY'];simp [huv]⟩
      ·have h1 : u∈Y.erase v:=mem_erase.mpr ⟨huv,hu⟩
       rw [← m.hY_eq] at h1;rcases mem_image.mp h1 with ⟨j,_,rfl⟩
       exact ⟨⟨j.1,by omega⟩,by dsimp only [fY'];simp [j.2]⟩
    refine ⟨X,Y,Z,c+1,c+1,c,Or.inl ⟨rfl,rfl,rfl⟩,by omega,le_refl _,le_refl _,⟨{
     fX:=m.fX,fY:=fY',fZ:=m.fZ,
     hfX_inj:=m.hfX_inj,hfY_inj:=hfY'_inj,hfZ_inj:=m.hfZ_inj,
     hX_eq:=m.hX_eq,hY_eq:=hY'_eq,hZ_eq:=m.hZ_eq,
     hXY:=fun i j=>by
      dsimp only [fY'];split_ifs with hj
      ·exact m.hXY i ⟨j.1,hj⟩
      ·exact ⟨fun _=>by omega,fun _=>(hdomX _ (hXmem i)).symm⟩,
     hYZ:=fun j k=>by
      dsimp only [fY'];split_ifs with hj
      ·exact m.hYZ ⟨j.1,hj⟩ k
      ·exact ⟨fun h=>(hnoZ _ (hZmem k) h).elim,fun h=>by omega⟩,
     hZX:=m.hZX
    }⟩⟩
   ·
    have ha_eq : a=c:=by omega
    subst a;subst b
    by_cases hc : c=0
    ·subst c
     have hYeq : Y={v}:=by
      ext u;constructor
      ·intro hu;by_contra huv
       have h1 : u∈Y.erase v:=mem_erase.mpr ⟨by simpa using huv,hu⟩
       rw [← m.hY_eq] at h1;rcases mem_image.mp h1 with ⟨j,_,_⟩;exact Fin.elim0 j
      ·intro hu;simp only [mem_singleton] at hu;exact hu ▸ hvY
     refine ⟨Y,Z,X,1,0,0,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),
      by omega,by omega,by omega,⟨{
      fX:=fun _=>v,fY:=Fin.elim0,fZ:=Fin.elim0,
      hfX_inj:=fun i j _=>Subsingleton.elim i j,
      hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
      hX_eq:=by rw [hYeq];ext u;simp,
      hY_eq:=by rw [← m.hZ_eq];ext u;simp,
      hZ_eq:=by rw [← m.hX_eq];ext u;simp,
      hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
     }⟩⟩
    ·
     exfalso
     let zlast : V:=m.fZ ⟨c - 1,by omega⟩
     rcases hM.hmax_YZ v hvY zlast (hZmem ⟨c - 1,by omega⟩) (hnoZ zlast (hZmem ⟨c - 1,by omega⟩)) with ⟨x,hxX,_,hzx⟩
     rw [← m.hX_eq] at hxX;rcases mem_image.mp hxX with ⟨i,_,rfl⟩
     have hi:=(m.hZX ⟨c - 1,by omega⟩ i).mp hzx;dsimp at hi;have:=i.2;omega
 ·
  by_cases ha : a=0
  ·have hb : b=0:=by omega
   have hc : c=0:=by omega
   subst ha hb hc
   have hYeq : Y={v}:=by
    ext u;constructor
    ·intro hu;by_contra huv
     have h1 : u∈Y.erase v:=mem_erase.mpr ⟨by simpa using huv,hu⟩
     rw [← m.hY_eq] at h1;rcases mem_image.mp h1 with ⟨j,_,_⟩;exact Fin.elim0 j
    ·intro hu;simp only [mem_singleton] at hu;exact hu ▸ hvY
   refine ⟨Y,Z,X,1,0,0,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),
    by omega,by omega,by omega,⟨{
    fX:=fun _=>v,fY:=Fin.elim0,fZ:=Fin.elim0,
    hfX_inj:=fun i j _=>Subsingleton.elim i j,
    hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hYeq];ext u;simp,
    hY_eq:=by rw [← m.hZ_eq];ext u;simp,
    hZ_eq:=by rw [← m.hX_eq];ext u;simp,
    hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
  ·
   exfalso
   let x0 : V:=m.fX ⟨0,by omega⟩
   rcases hM.hmax_XY x0 (hXmem ⟨0,by omega⟩) v hvY (fun h=>hnoX x0 (hXmem ⟨0,by omega⟩) h.symm) with ⟨z,hzZ,hx0z,_⟩
   rw [← m.hZ_eq] at hzZ;rcases mem_image.mp hzZ with ⟨k,_,rfl⟩
   have hk:=(m.hZX k ⟨0,by omega⟩).mp hx0z.symm;dsimp at hk;omega
private lemma extend_triModel_Z {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (X Y Z : Finset V) (v : V) (hvZ : v∈Z)
  (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z)
  (hcent : ((∀ x∈X,G.Adj v x)∧(∀ y∈Y,¬ G.Adj v y)) ∨
       ((∀ y∈Y,G.Adj v y)∧(∀ x∈X,¬ G.Adj v x)))
  {a b c : ℕ} (hcb : c≤b) (hba : b≤a) (hac : a≤c+1)
  (m : TriModel G X Y (Z.erase v) a b c) :
  ∃ (X1 Y1 Z1 : Finset V) (a1 b1 c1 : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c1≤b1∧b1≤a1∧a1≤c1+1 ∧
   Nonempty (TriModel G X1 Y1 Z1 a1 b1 c1):=by
 have hXmem : ∀ i : Fin a,m.fX i∈X:=fun i=>(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ i))
 have hYmem : ∀ j : Fin b,m.fY j∈Y:=fun j=>(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ j))
 have hZmem : ∀ k : Fin c,m.fZ k∈Z.erase v:=fun k=>(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ k))
 rcases hcent with ⟨hdomX,hnoY⟩ | ⟨hdomY,hnoX⟩
 ·
  let fX' : Fin (c+1)→ V:=fun i=>if h : i.1=0 then v else m.fZ ⟨i.1 - 1,by omega⟩
  have hfX'_inj : Function.Injective fX':=by
   intro i j hij
   dsimp only [fX'] at hij
   by_cases hi : i.1=0<;>by_cases hj : j.1=0
   ·exact Fin.ext (by omega)
   ·simp only [hi,hj,↓reduceDIte] at hij
    exact ((mem_erase.mp (hZmem ⟨j.1 - 1,by omega⟩)).1 hij.symm).elim
   ·simp only [hi,hj,↓reduceDIte] at hij
    exact ((mem_erase.mp (hZmem ⟨i.1 - 1,by omega⟩)).1 hij).elim
   ·simp only [hi,hj,↓reduceDIte] at hij
    have:=m.hfZ_inj hij
    have hv : i.1 - 1=j.1 - 1:=congrArg Fin.val this
    exact Fin.ext (by omega)
  have hX'_eq : Finset.univ.image fX'=Z:=by
   ext u;simp only [mem_image,mem_univ,true_and]
   constructor
   ·rintro ⟨i,rfl⟩;dsimp only [fX'];split_ifs with hi
    ·exact hvZ
    ·exact mem_of_mem_erase (hZmem ⟨i.1 - 1,by omega⟩)
   ·intro hu
    by_cases huv : u=v
    ·exact ⟨⟨0,by omega⟩,by dsimp only [fX'];simp [huv]⟩
    ·have h1 : u∈Z.erase v:=mem_erase.mpr ⟨huv,hu⟩
     rw [← m.hZ_eq] at h1;rcases mem_image.mp h1 with ⟨k,_,rfl⟩
     exact ⟨⟨k.1+1,by omega⟩,by dsimp only [fX'];simp⟩
  refine ⟨Z,X,Y,c+1,a,b,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))),
   hba,hac,by omega,⟨{
   fX:=fX',fY:=m.fX,fZ:=m.fY,
   hfX_inj:=hfX'_inj,hfY_inj:=m.hfX_inj,hfZ_inj:=m.hfY_inj,
   hX_eq:=hX'_eq,hY_eq:=m.hX_eq,hZ_eq:=m.hY_eq,
   hXY:=fun i j=>by
    dsimp only [fX'];split_ifs with hi
    ·exact ⟨fun _=>by omega,fun _=>hdomX _ (hXmem j)⟩
    ·rw [m.hZX ⟨i.1 - 1,by omega⟩ j];dsimp;exact ⟨fun h=>by omega,fun h=>by omega⟩,
   hYZ:=m.hXY,
   hZX:=fun k i=>by
    dsimp only [fX'];split_ifs with hi
    ·exact ⟨fun h=>(hnoY _ (hYmem k) h.symm).elim,fun h=>by omega⟩
    ·rw [m.hYZ k ⟨i.1 - 1,by omega⟩];dsimp;exact ⟨fun h=>by omega,fun h=>by omega⟩
  }⟩⟩
 ·
  by_cases hbc : b=c+1
  ·
   have ha_eq : a=c+1:=by omega
   subst a;subst b
   let fZ' : Fin (c+1)→ V:=fun k=>if h : k.1 < c then m.fZ ⟨k.1,h⟩ else v
   have hfZ'_inj : Function.Injective fZ':=by
    intro i j hij
    dsimp only [fZ'] at hij
    by_cases hi : i.1 < c<;>by_cases hj : j.1 < c
    ·simp only [hi,hj,↓reduceDIte] at hij
     have h:=congrArg Fin.val (m.hfZ_inj hij);exact Fin.ext h
    ·simp only [hi,hj,↓reduceDIte] at hij
     exact ((mem_erase.mp (hZmem ⟨i.1,hi⟩)).1 hij).elim
    ·simp only [hi,hj,↓reduceDIte] at hij
     exact ((mem_erase.mp (hZmem ⟨j.1,hj⟩)).1 hij.symm).elim
    ·exact Fin.ext (by omega)
   have hZ'_eq : Finset.univ.image fZ'=Z:=by
    ext u;simp only [mem_image,mem_univ,true_and]
    constructor
    ·rintro ⟨k,rfl⟩;dsimp only [fZ'];split_ifs with hk
     ·exact mem_of_mem_erase (hZmem ⟨k.1,hk⟩)
     ·exact hvZ
    ·intro hu
     by_cases huv : u=v
     ·exact ⟨⟨c,by omega⟩,by dsimp only [fZ'];simp [huv]⟩
     ·have h1 : u∈Z.erase v:=mem_erase.mpr ⟨huv,hu⟩
      rw [← m.hZ_eq] at h1;rcases mem_image.mp h1 with ⟨k,_,rfl⟩
      exact ⟨⟨k.1,by omega⟩,by dsimp only [fZ'];simp [k.2]⟩
   refine ⟨X,Y,Z,c+1,c+1,c+1,Or.inl ⟨rfl,rfl,rfl⟩,le_refl _,le_refl _,by omega,⟨{
    fX:=m.fX,fY:=m.fY,fZ:=fZ',
    hfX_inj:=m.hfX_inj,hfY_inj:=m.hfY_inj,hfZ_inj:=hfZ'_inj,
    hX_eq:=m.hX_eq,hY_eq:=m.hY_eq,hZ_eq:=hZ'_eq,
    hXY:=m.hXY,
    hYZ:=fun j k=>by
     dsimp only [fZ'];split_ifs with hk
     ·exact m.hYZ j ⟨k.1,hk⟩
     ·exact ⟨fun _=>by omega,fun _=>(hdomY _ (hYmem j)).symm⟩,
    hZX:=fun k i=>by
     dsimp only [fZ'];split_ifs with hk
     ·exact m.hZX ⟨k.1,hk⟩ i
     ·exact ⟨fun h=>(hnoX _ (hXmem i) h).elim,fun h=>by omega⟩
   }⟩⟩
  ·have hb_eq : b=c:=by omega
   by_cases ha_eq : a=c+1
   ·
    exfalso
    let xc : V:=m.fX ⟨c,by omega⟩
    rcases hM.hmax_ZX v hvZ xc (hXmem ⟨c,by omega⟩) (hnoX xc (hXmem ⟨c,by omega⟩)) with ⟨y,hyY,_,hxcy⟩
    rw [← m.hY_eq] at hyY;rcases mem_image.mp hyY with ⟨j,_,rfl⟩
    have hj:=(m.hXY ⟨c,by omega⟩ j).mp hxcy;dsimp at hj;have:=j.2;omega
   ·have ha' : a=c:=by omega
    subst a;subst b
    by_cases hc : c=0
    ·subst c
     have hZeq : Z={v}:=by
      ext u;constructor
      ·intro hu;by_contra huv
       have h1 : u∈Z.erase v:=mem_erase.mpr ⟨by simpa using huv,hu⟩
       rw [← m.hZ_eq] at h1;rcases mem_image.mp h1 with ⟨k,_,_⟩;exact Fin.elim0 k
      ·intro hu;simp only [mem_singleton] at hu;exact hu ▸ hvZ
     refine ⟨Z,X,Y,1,0,0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))),
      by omega,by omega,by omega,⟨{
      fX:=fun _=>v,fY:=Fin.elim0,fZ:=Fin.elim0,
      hfX_inj:=fun i j _=>Subsingleton.elim i j,
      hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
      hX_eq:=by rw [hZeq];ext u;simp,
      hY_eq:=by rw [← m.hX_eq];ext u;simp,
      hZ_eq:=by rw [← m.hY_eq];ext u;simp,
      hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
     }⟩⟩
    ·
     exfalso
     let zlast : V:=m.fZ ⟨c - 1,by omega⟩
     have hz_er : zlast∈Z.erase v:=hZmem ⟨c - 1,by omega⟩
     have hv_eq : v=zlast:=hT.hZ v hvZ zlast (mem_of_mem_erase hz_er)
      (fun x hx=>by
       rw [← m.hX_eq] at hx;rcases mem_image.mp hx with ⟨i,_,rfl⟩
       exact ⟨fun h=>(hnoX _ (hXmem i) h).elim,fun h=>by
        have hi:=(m.hZX ⟨c - 1,by omega⟩ i).mp h;dsimp at hi;have:=i.2;omega⟩)
      (fun y hy=>by
       rw [← m.hY_eq] at hy;rcases mem_image.mp hy with ⟨j,_,rfl⟩
       exact ⟨fun _=>((m.hYZ j ⟨c - 1,by omega⟩).mpr (by dsimp;have:=j.2;omega)).symm,fun _=>hdomY _ (hYmem j)⟩)
     exact (mem_erase.mp hz_er).1 hv_eq.symm
private lemma empty_Z_triModel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (X Y Z : Finset V) (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z) (hZ : Z=∅) :
  ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
   Nonempty (TriModel G X1 Y1 Z1 a b c):=by
 have hall : ∀ x∈X,∀ y∈Y,G.Adj x y:=fun x hx y hy=>by
  by_contra hna
  rcases hM.hmax_XY x hx y hy hna with ⟨z,hzZ,_,_⟩
  rw [hZ] at hzZ;exact notMem_empty z hzZ
 have hXle : ∀ x1∈X,∀ x2∈X,x1=x2:=fun x1 h1 x2 h2 =>
  hT.hX x1 h1 x2 h2 (fun y hy=>⟨fun _=>hall x2 h2 y hy,fun _=>hall x1 h1 y hy⟩)
   (fun z hz=>by rw [hZ] at hz;exact (notMem_empty z hz).elim)
 have hYle : ∀ y1∈Y,∀ y2∈Y,y1=y2:=fun y1 h1 y2 h2 =>
  hT.hY y1 h1 y2 h2 (fun x hx=>⟨fun _=>(hall x hx y2 h2).symm,fun _=>(hall x hx y1 h1).symm⟩)
   (fun z hz=>by rw [hZ] at hz;exact (notMem_empty z hz).elim)
 rcases X.eq_empty_or_nonempty with hXe | ⟨x0,hx0⟩
 ·rcases Y.eq_empty_or_nonempty with hYe | ⟨y0,hy0⟩
  ·refine ⟨X,Y,Z,0,0,0,Or.inl ⟨rfl,rfl,rfl⟩,le_refl 0,le_refl 0,by omega,⟨{
    fX:=Fin.elim0,fY:=Fin.elim0,fZ:=Fin.elim0,
    hfX_inj:=fun i=>Fin.elim0 i,hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hXe];ext u;simp,hY_eq:=by rw [hYe];ext u;simp,hZ_eq:=by rw [hZ];ext u;simp,
    hXY:=fun i=>Fin.elim0 i,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
  ·have hYeq : Y={y0}:=by
    ext u;simp only [mem_singleton]
    exact ⟨fun hu=>hYle u hu y0 hy0,fun hu=>hu ▸ hy0⟩
   refine ⟨Y,X,Z,1,0,0,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),
    le_refl 0,by omega,le_refl 1,⟨{
    fX:=fun _=>y0,fY:=Fin.elim0,fZ:=Fin.elim0,
    hfX_inj:=fun i j _=>Subsingleton.elim i j,
    hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hYeq];ext u;simp,hY_eq:=by rw [hXe];ext u;simp,hZ_eq:=by rw [hZ];ext u;simp,
    hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
 ·have hXeq : X={x0}:=by
   ext u;simp only [mem_singleton]
   exact ⟨fun hu=>hXle u hu x0 hx0,fun hu=>hu ▸ hx0⟩
  rcases Y.eq_empty_or_nonempty with hYe | ⟨y0,hy0⟩
  ·refine ⟨X,Y,Z,1,0,0,Or.inl ⟨rfl,rfl,rfl⟩,le_refl 0,by omega,le_refl 1,⟨{
    fX:=fun _=>x0,fY:=Fin.elim0,fZ:=Fin.elim0,
    hfX_inj:=fun i j _=>Subsingleton.elim i j,
    hfY_inj:=fun i=>Fin.elim0 i,hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hXeq];ext u;simp,hY_eq:=by rw [hYe];ext u;simp,hZ_eq:=by rw [hZ];ext u;simp,
    hXY:=fun _ j=>Fin.elim0 j,hYZ:=fun j=>Fin.elim0 j,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
  ·have hYeq : Y={y0}:=by
    ext u;simp only [mem_singleton]
    exact ⟨fun hu=>hYle u hu y0 hy0,fun hu=>hu ▸ hy0⟩
   refine ⟨X,Y,Z,1,1,0,Or.inl ⟨rfl,rfl,rfl⟩,by omega,le_refl 1,le_refl 1,⟨{
    fX:=fun _=>x0,fY:=fun _=>y0,fZ:=Fin.elim0,
    hfX_inj:=fun i j _=>Subsingleton.elim i j,
    hfY_inj:=fun i j _=>Subsingleton.elim i j,
    hfZ_inj:=fun i=>Fin.elim0 i,
    hX_eq:=by rw [hXeq];ext u;simp,hY_eq:=by rw [hYeq];ext u;simp,hZ_eq:=by rw [hZ];ext u;simp,
    hXY:=fun i j=>⟨fun _=>by have:=i.2;have:=j.2;omega,fun _=>hall x0 hx0 y0 hy0⟩,
    hYZ:=fun _ k=>Fin.elim0 k,hZX:=fun k=>Fin.elim0 k
   }⟩⟩
theorem maxSimpleTri_twinFree_classification {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) (hT : TriTwinFree G X Y Z) :
  ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
   Nonempty (TriModel G X1 Y1 Z1 a b c):=by
 suffices h : ∀ n : ℕ,∀ X Y Z : Finset V,
   X.card+Y.card+Z.card=n →
   MaxSimpleTri G X Y Z→ TriTwinFree G X Y Z →
   ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
    Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
    Nonempty (TriModel G X1 Y1 Z1 a b c) from h _ X Y Z rfl hM hT
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro X Y Z hcard hM hT
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  ·exact empty_Z_triModel G X Y Z hM hT hZe
  rcases Y.eq_empty_or_nonempty with hYe | hYne
  ·rcases empty_Z_triModel G Z X Y (maxSimpleTri_cycle G Y Z X (maxSimpleTri_cycle G X Y Z hM))
    (triTwinFree_cycle G Y Z X (triTwinFree_cycle G X Y Z hT)) hYe with ⟨X1,Y1,Z1,a,b,c,hp,h1,h2,h3,hm⟩
   exact ⟨X1,Y1,Z1,a,b,c,perm3_trans (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) hp,h1,h2,h3,hm⟩
  rcases X.eq_empty_or_nonempty with hXe | hXne
  ·rcases empty_Z_triModel G Y Z X (maxSimpleTri_cycle G X Y Z hM)
    (triTwinFree_cycle G X Y Z hT) hXe with ⟨X1,Y1,Z1,a,b,c,hp,h1,h2,h3,hm⟩
   exact ⟨X1,Y1,Z1,a,b,c,perm3_trans (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) hp,h1,h2,h3,hm⟩
  have hstep_X : ∀ (X0 Y0 Z0 : Finset V),Perm3 X Y Z X0 Y0 Z0 →
    X0.card+Y0.card+Z0.card=n →
    MaxSimpleTri G X0 Y0 Z0→ TriTwinFree G X0 Y0 Z0 →
    ∀ v∈X0,((∀ y∈Y0,G.Adj v y)∧(∀ z∈Z0,¬ G.Adj v z)) ∨
         ((∀ z∈Z0,G.Adj v z)∧(∀ y∈Y0,¬ G.Adj v y)) →
    ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
     Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
     Nonempty (TriModel G X1 Y1 Z1 a b c):=by
   intro X0 Y0 Z0 hp0 hcard0 hM0 hT0 v hvX0 hcent0
   have hdel:=erase_central_X G X0 Y0 Z0 hM0 hT0 hvX0 hcent0
   have hlt : (X0.erase v).card+Y0.card+Z0.card < n:=by
    have:=card_erase_lt_of_mem hvX0;omega
   rcases ih _ hlt (X0.erase v) Y0 Z0 rfl hdel.1 hdel.2 with ⟨X',Y',Z',a,b,c,hp',hcb,hba,hac,⟨m⟩⟩
   rcases hp' with ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩
   ·subst X';subst Y';subst Z'
    rcases extend_triModel_X G X0 Y0 Z0 v hvX0 hM0 hT0 hcent0 hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 hp1,h1,h2,h3,hm1⟩
   ·subst X';subst Y';subst Z'
    rcases extend_triModel_X G X0 Z0 Y0 v hvX0 (maxSimpleTri_swapYZ G X0 Y0 Z0 hM0)
     (triTwinFree_swapYZ G X0 Y0 Z0 hT0) (hcent0.symm) hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 (perm3_trans (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hp1),h1,h2,h3,hm1⟩
   ·subst X';subst Y';subst Z'
    have hcentY : ((∀ x∈Y0,G.Adj v x)∧(∀ z∈Z0,¬ G.Adj v z)) ∨
           ((∀ z∈Z0,G.Adj v z)∧(∀ x∈Y0,¬ G.Adj v x)):=hcent0
    rcases extend_triModel_Y G Y0 X0 Z0 v hvX0
     (maxSimpleTri_perm3 G hM0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
     (triTwinFree_perm3 G hT0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
     hcentY hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 (perm3_trans (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) hp1),h1,h2,h3,hm1⟩
   ·subst X';subst Y';subst Z'
    have hcentZ : ((∀ x∈Y0,G.Adj v x)∧(∀ y∈Z0,¬ G.Adj v y)) ∨
           ((∀ y∈Z0,G.Adj v y)∧(∀ x∈Y0,¬ G.Adj v x)):=hcent0
    rcases extend_triModel_Z G Y0 Z0 X0 v hvX0
     (maxSimpleTri_cycle G X0 Y0 Z0 hM0) (triTwinFree_cycle G X0 Y0 Z0 hT0)
     hcentZ hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 (perm3_trans (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) hp1),h1,h2,h3,hm1⟩
   ·subst X';subst Y';subst Z'
    have hcentY : ((∀ x∈Z0,G.Adj v x)∧(∀ z∈Y0,¬ G.Adj v z)) ∨
           ((∀ z∈Y0,G.Adj v z)∧(∀ x∈Z0,¬ G.Adj v x)):=hcent0.symm
    rcases extend_triModel_Y G Z0 X0 Y0 v hvX0
     (maxSimpleTri_cycle G Y0 Z0 X0 (maxSimpleTri_cycle G X0 Y0 Z0 hM0))
     (triTwinFree_cycle G Y0 Z0 X0 (triTwinFree_cycle G X0 Y0 Z0 hT0))
     hcentY hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 (perm3_trans (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) hp1),h1,h2,h3,hm1⟩
   ·subst X';subst Y';subst Z'
    have hcentZ : ((∀ x∈Z0,G.Adj v x)∧(∀ y∈Y0,¬ G.Adj v y)) ∨
           ((∀ y∈Y0,G.Adj v y)∧(∀ x∈Z0,¬ G.Adj v x)):=hcent0.symm
    rcases extend_triModel_Z G Z0 Y0 X0 v hvX0
     (maxSimpleTri_perm3 G hM0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))))
     (triTwinFree_perm3 G hT0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))))
     hcentZ hcb hba hac m with ⟨X1,Y1,Z1,a1,b1,c1,hp1,h1,h2,h3,hm1⟩
    exact ⟨X1,Y1,Z1,a1,b1,c1,perm3_trans hp0 (perm3_trans (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))) hp1),h1,h2,h3,hm1⟩
  rcases exists_central_vertex G X Y Z hM hXne hYne hZne with ⟨v,hv,hc⟩ | ⟨v,hv,hc⟩ | ⟨v,hv,hc⟩
  ·exact hstep_X X Y Z (Or.inl ⟨rfl,rfl,rfl⟩) hcard hM hT v hv (Or.inl hc)
  ·exact hstep_X Y Z X (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) (by omega)
    (maxSimpleTri_cycle G X Y Z hM) (triTwinFree_cycle G X Y Z hT) v hv (Or.inl hc)
  ·exact hstep_X Z X Y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) (by omega)
    (maxSimpleTri_cycle G Y Z X (maxSimpleTri_cycle G X Y Z hM))
    (triTwinFree_cycle G Y Z X (triTwinFree_cycle G X Y Z hT)) v hv (Or.inl hc)
structure TriBlowup {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V) (a b c : ℕ) where
 φX : V→ ℕ
 φY : V→ ℕ
 φZ : V→ ℕ
 hX_lt : ∀ x∈X,φX x < a
 hY_lt : ∀ y∈Y,φY y < b
 hZ_lt : ∀ z∈Z,φZ z < c
 hX_surj : ∀ i < a,∃ x∈X,φX x=i
 hY_surj : ∀ j < b,∃ y∈Y,φY y=j
 hZ_surj : ∀ k < c,∃ z∈Z,φZ z=k
 hXY : ∀ x∈X,∀ y∈Y,G.Adj x y↔φX x≤φY y
 hYZ : ∀ y∈Y,∀ z∈Z,G.Adj y z↔φY y≤φZ z
 hZX : ∀ z∈Z,∀ x∈X,G.Adj z x↔φZ z < φX x
theorem maxSimpleTri_blowup_classification {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) (X Y Z : Finset V)
  (hM : MaxSimpleTri G X Y Z) :
  ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
   Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
   Nonempty (TriBlowup G X1 Y1 Z1 a b c):=by
 suffices h : ∀ n : ℕ,∀ X Y Z : Finset V,
   X.card+Y.card+Z.card=n →
   MaxSimpleTri G X Y Z →
   ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
    Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
    Nonempty (TriBlowup G X1 Y1 Z1 a b c) from h _ X Y Z rfl hM
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro X Y Z hcard hM
  have htwin_X : ∀ (X0 Y0 Z0 : Finset V),Perm3 X Y Z X0 Y0 Z0 →
    X0.card+Y0.card+Z0.card=n→ MaxSimpleTri G X0 Y0 Z0 →
    ∀ x1∈X0,∀ x2∈X0,x1≠x2 →
    (∀ y∈Y0,G.Adj x1 y↔G.Adj x2 y)→ (∀ z∈Z0,G.Adj x1 z↔G.Adj x2 z) →
    ∃ (X1 Y1 Z1 : Finset V) (a b c : ℕ),
     Perm3 X Y Z X1 Y1 Z1∧c≤b∧b≤a∧a≤c+1 ∧
     Nonempty (TriBlowup G X1 Y1 Z1 a b c):=by
   intro X0 Y0 Z0 hp0 hcard0 hM0 x1 hx1 x2 hx2 hne hYeq hZeq
   have hsub : X0.erase x2⊆X0:=Finset.erase_subset x2 X0
   have hx1' : x1∈X0.erase x2:=mem_erase.mpr ⟨hne,hx1⟩
   have hMdel : MaxSimpleTri G (X0.erase x2) Y0 Z0 :=
    ⟨Finset.disjoint_of_subset_left hsub hM0.hXY_disj,hM0.hYZ_disj,
     Finset.disjoint_of_subset_right hsub hM0.hZX_disj,
     fun a ha b hb=>hM0.hX_ind a (hsub ha) b (hsub hb),hM0.hY_ind,hM0.hZ_ind,
     fun a ha=>hM0.htf a (hsub ha),fun a ha=>hM0.hmax_XY a (hsub ha),
     fun y hy z hz hna=>by
      rcases hM0.hmax_YZ y hy z hz hna with ⟨x,hx,hyx,hzx⟩
      by_cases hxx2 : x=x2
      ·subst hxx2;exact ⟨x1,hx1',((hYeq y hy).mpr hyx.symm).symm,((hZeq z hz).mpr hzx.symm).symm⟩
      ·exact ⟨x,mem_erase.mpr ⟨hxx2,hx⟩,hyx,hzx⟩,
     fun z hz a ha=>hM0.hmax_ZX z hz a (hsub ha),
     fun a1 h1 a2 h2=>hM0.h2K2_XY a1 (hsub h1) a2 (hsub h2),hM0.h2K2_YZ,
     fun z1 h1 z2 h2 a1 ha1 a2 ha2=>hM0.h2K2_ZX z1 h1 z2 h2 a1 (hsub ha1) a2 (hsub ha2)⟩
   have hlt : (X0.erase x2).card+Y0.card+Z0.card < n:=by
    have:=card_erase_lt_of_mem hx2;omega
   rcases ih _ hlt (X0.erase x2) Y0 Z0 rfl hMdel with ⟨X',Y',Z',a,b,c,hp',hcb,hba,hac,⟨B⟩⟩
   rcases hp' with ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩ | ⟨hX',hY',hZ'⟩
   ·subst X';subst Y';subst Z'
    refine ⟨X0,Y0,Z0,a,b,c,hp0,hcb,hba,hac,⟨{
     φX:=fun u=>if u=x2 then B.φX x1 else B.φX u,φY:=B.φY,φZ:=B.φZ,
     hX_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hX_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hX_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hY_lt:=B.hY_lt,hZ_lt:=B.hZ_lt,
     hX_surj:=fun i hi=>by rcases B.hX_surj i hi with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hY_surj:=B.hY_surj,hZ_surj:=B.hZ_surj,
     hXY:=fun u hu y hy=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hYeq y hy];exact B.hXY x1 hx1' y hy
      ·simp only [hux,↓reduceIte];exact B.hXY u (mem_erase.mpr ⟨hux,hu⟩) y hy,
     hYZ:=B.hYZ,
     hZX:=fun z hz u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hZeq z hz,adj_comm];exact B.hZX z hz x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hZX z hz u (mem_erase.mpr ⟨hux,hu⟩)
    }⟩⟩
   ·subst X';subst Y';subst Z'
    refine ⟨X0,Z0,Y0,a,b,c,perm3_trans hp0 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),hcb,hba,hac,⟨{
     φX:=fun u=>if u=x2 then B.φX x1 else B.φX u,φY:=B.φY,φZ:=B.φZ,
     hX_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hX_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hX_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hY_lt:=B.hY_lt,hZ_lt:=B.hZ_lt,
     hX_surj:=fun i hi=>by rcases B.hX_surj i hi with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hY_surj:=B.hY_surj,hZ_surj:=B.hZ_surj,
     hXY:=fun u hu z hz=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hZeq z hz];exact B.hXY x1 hx1' z hz
      ·simp only [hux,↓reduceIte];exact B.hXY u (mem_erase.mpr ⟨hux,hu⟩) z hz,
     hYZ:=B.hYZ,
     hZX:=fun y hy u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hYeq y hy,adj_comm];exact B.hZX y hy x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hZX y hy u (mem_erase.mpr ⟨hux,hu⟩)
    }⟩⟩
   ·subst X';subst Y';subst Z'
    refine ⟨Y0,X0,Z0,a,b,c,perm3_trans hp0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),hcb,hba,hac,⟨{
     φX:=B.φX,φY:=fun u=>if u=x2 then B.φY x1 else B.φY u,φZ:=B.φZ,
     hX_lt:=B.hX_lt,
     hY_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hY_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hY_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hZ_lt:=B.hZ_lt,
     hX_surj:=B.hX_surj,
     hY_surj:=fun j hj=>by rcases B.hY_surj j hj with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hZ_surj:=B.hZ_surj,
     hXY:=fun y hy u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hYeq y hy,adj_comm];exact B.hXY y hy x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hXY y hy u (mem_erase.mpr ⟨hux,hu⟩),
     hYZ:=fun u hu z hz=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hZeq z hz];exact B.hYZ x1 hx1' z hz
      ·simp only [hux,↓reduceIte];exact B.hYZ u (mem_erase.mpr ⟨hux,hu⟩) z hz,
     hZX:=B.hZX
    }⟩⟩
   ·subst X';subst Y';subst Z'
    refine ⟨Y0,Z0,X0,a,b,c,perm3_trans hp0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))),hcb,hba,hac,⟨{
     φX:=B.φX,φY:=B.φY,φZ:=fun u=>if u=x2 then B.φZ x1 else B.φZ u,
     hX_lt:=B.hX_lt,hY_lt:=B.hY_lt,
     hZ_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hZ_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hZ_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hX_surj:=B.hX_surj,hY_surj:=B.hY_surj,
     hZ_surj:=fun k hk=>by rcases B.hZ_surj k hk with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hXY:=B.hXY,
     hYZ:=fun z hz u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hZeq z hz,adj_comm];exact B.hYZ z hz x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hYZ z hz u (mem_erase.mpr ⟨hux,hu⟩),
     hZX:=fun u hu y hy=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hYeq y hy];exact B.hZX x1 hx1' y hy
      ·simp only [hux,↓reduceIte];exact B.hZX u (mem_erase.mpr ⟨hux,hu⟩) y hy
    }⟩⟩
   ·subst X';subst Y';subst Z'
    refine ⟨Z0,X0,Y0,a,b,c,perm3_trans hp0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))),hcb,hba,hac,⟨{
     φX:=B.φX,φY:=fun u=>if u=x2 then B.φY x1 else B.φY u,φZ:=B.φZ,
     hX_lt:=B.hX_lt,
     hY_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hY_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hY_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hZ_lt:=B.hZ_lt,
     hX_surj:=B.hX_surj,
     hY_surj:=fun j hj=>by rcases B.hY_surj j hj with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hZ_surj:=B.hZ_surj,
     hXY:=fun z hz u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hZeq z hz,adj_comm];exact B.hXY z hz x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hXY z hz u (mem_erase.mpr ⟨hux,hu⟩),
     hYZ:=fun u hu y hy=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hYeq y hy];exact B.hYZ x1 hx1' y hy
      ·simp only [hux,↓reduceIte];exact B.hYZ u (mem_erase.mpr ⟨hux,hu⟩) y hy,
     hZX:=B.hZX
    }⟩⟩
   ·subst X';subst Y';subst Z'
    refine ⟨Z0,Y0,X0,a,b,c,perm3_trans hp0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))),hcb,hba,hac,⟨{
     φX:=B.φX,φY:=B.φY,φZ:=fun u=>if u=x2 then B.φZ x1 else B.φZ u,
     hX_lt:=B.hX_lt,hY_lt:=B.hY_lt,
     hZ_lt:=fun u hu=>by
      by_cases hux : u=x2
      ·simp only [hux,↓reduceIte];exact B.hZ_lt x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hZ_lt u (mem_erase.mpr ⟨hux,hu⟩),
     hX_surj:=B.hX_surj,hY_surj:=B.hY_surj,
     hZ_surj:=fun k hk=>by rcases B.hZ_surj k hk with ⟨u,hu,hfu⟩;exact ⟨u,hsub hu,by simp [(mem_erase.mp hu).1,hfu]⟩,
     hXY:=B.hXY,
     hYZ:=fun y hy u hu=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [adj_comm,← hYeq y hy,adj_comm];exact B.hYZ y hy x1 hx1'
      ·simp only [hux,↓reduceIte];exact B.hYZ y hy u (mem_erase.mpr ⟨hux,hu⟩),
     hZX:=fun u hu z hz=>by
      by_cases hux : u=x2
      ·subst u;simp only [↓reduceIte];rw [← hZeq z hz];exact B.hZX x1 hx1' z hz
      ·simp only [hux,↓reduceIte];exact B.hZX u (mem_erase.mpr ⟨hux,hu⟩) z hz
    }⟩⟩
  by_cases hTX : ∀ x1∈X,∀ x2∈X,(∀ y∈Y,G.Adj x1 y↔G.Adj x2 y)→ (∀ z∈Z,G.Adj x1 z↔G.Adj x2 z)→ x1=x2
  ·by_cases hTY : ∀ y1∈Y,∀ y2∈Y,(∀ x∈X,G.Adj y1 x↔G.Adj y2 x)→ (∀ z∈Z,G.Adj y1 z↔G.Adj y2 z)→ y1=y2
   ·by_cases hTZ : ∀ z1∈Z,∀ z2∈Z,(∀ x∈X,G.Adj z1 x↔G.Adj z2 x)→ (∀ y∈Y,G.Adj z1 y↔G.Adj z2 y)→ z1=z2
    ·rcases maxSimpleTri_twinFree_classification G X Y Z hM ⟨hTX,hTY,hTZ⟩ with ⟨X1,Y1,Z1,a,b,c,hp,hcb,hba,hac,⟨m⟩⟩
     classical
     have hinvX : ∀ x∈X1,∃ i : Fin a,m.fX i=x:=fun x hx=>by
      rw [← m.hX_eq] at hx;rcases mem_image.mp hx with ⟨i,_,hi⟩;exact ⟨i,hi⟩
     have hinvY : ∀ y∈Y1,∃ j : Fin b,m.fY j=y:=fun y hy=>by
      rw [← m.hY_eq] at hy;rcases mem_image.mp hy with ⟨j,_,hj⟩;exact ⟨j,hj⟩
     have hinvZ : ∀ z∈Z1,∃ k : Fin c,m.fZ k=z:=fun z hz=>by
      rw [← m.hZ_eq] at hz;rcases mem_image.mp hz with ⟨k,_,hk⟩;exact ⟨k,hk⟩
     let φX : V→ ℕ:=fun x=>if hx : x∈X1 then (hinvX x hx).choose.1 else 0
     let φY : V→ ℕ:=fun y=>if hy : y∈Y1 then (hinvY y hy).choose.1 else 0
     let φZ : V→ ℕ:=fun z=>if hz : z∈Z1 then (hinvZ z hz).choose.1 else 0
     have hφX_eq : ∀ i : Fin a,φX (m.fX i)=i.1:=fun i=>by
      have hm' : m.fX i∈X1:=(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ i))
      dsimp only [φX];rw [dif_pos hm']
      exact congrArg Fin.val (m.hfX_inj (hinvX (m.fX i) hm').choose_spec)
     have hφY_eq : ∀ j : Fin b,φY (m.fY j)=j.1:=fun j=>by
      have hm' : m.fY j∈Y1:=(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ j))
      dsimp only [φY];rw [dif_pos hm']
      exact congrArg Fin.val (m.hfY_inj (hinvY (m.fY j) hm').choose_spec)
     have hφZ_eq : ∀ k : Fin c,φZ (m.fZ k)=k.1:=fun k=>by
      have hm' : m.fZ k∈Z1:=(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ k))
      dsimp only [φZ];rw [dif_pos hm']
      exact congrArg Fin.val (m.hfZ_inj (hinvZ (m.fZ k) hm').choose_spec)
     refine ⟨X1,Y1,Z1,a,b,c,hp,hcb,hba,hac,⟨{
      φX:=φX,φY:=φY,φZ:=φZ,
      hX_lt:=fun x hx=>by dsimp only [φX];rw [dif_pos hx];exact (hinvX x hx).choose.2,
      hY_lt:=fun y hy=>by dsimp only [φY];rw [dif_pos hy];exact (hinvY y hy).choose.2,
      hZ_lt:=fun z hz=>by dsimp only [φZ];rw [dif_pos hz];exact (hinvZ z hz).choose.2,
      hX_surj:=fun i hi=>⟨m.fX ⟨i,hi⟩,(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ _)),hφX_eq ⟨i,hi⟩⟩,
      hY_surj:=fun j hj=>⟨m.fY ⟨j,hj⟩,(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ _)),hφY_eq ⟨j,hj⟩⟩,
      hZ_surj:=fun k hk=>⟨m.fZ ⟨k,hk⟩,(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ _)),hφZ_eq ⟨k,hk⟩⟩,
      hXY:=fun x hx y hy=>by
       rcases hinvX x hx with ⟨i,rfl⟩;rcases hinvY y hy with ⟨j,rfl⟩
       rw [hφX_eq i,hφY_eq j];exact m.hXY i j,
      hYZ:=fun y hy z hz=>by
       rcases hinvY y hy with ⟨j,rfl⟩;rcases hinvZ z hz with ⟨k,rfl⟩
       rw [hφY_eq j,hφZ_eq k];exact m.hYZ j k,
      hZX:=fun z hz x hx=>by
       rcases hinvZ z hz with ⟨k,rfl⟩;rcases hinvX x hx with ⟨i,rfl⟩
       rw [hφZ_eq k,hφX_eq i];exact m.hZX k i
     }⟩⟩
    ·push Not at hTZ
     rcases hTZ with ⟨z1,hz1,z2,hz2,hXeq,hYeq,hne⟩
     exact htwin_X Z X Y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) (by omega)
      (maxSimpleTri_cycle G Y Z X (maxSimpleTri_cycle G X Y Z hM)) z1 hz1 z2 hz2 hne hXeq hYeq
   ·push Not at hTY
    rcases hTY with ⟨y1,hy1,y2,hy2,hXeq,hZeq,hne⟩
    exact htwin_X Y Z X (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) (by omega)
     (maxSimpleTri_cycle G X Y Z hM) y1 hy1 y2 hy2 hne hZeq hXeq
  ·push Not at hTX
   rcases hTX with ⟨x1,hx1,x2,hx2,hYeq,hZeq,hne⟩
   exact htwin_X X Y Z (Or.inl ⟨rfl,rfl,rfl⟩) hcard hM x1 hx1 x2 hx2 hne hYeq hZeq
end OMA.R3H2.BT_M6_Tripartite
namespace OMA.R3H2.BT_M7_Twins
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M4_C6Dom
open OMA.R3H2.BT_M5_Global
open OMA.R3H2.BT_M6_Tripartite
lemma maxSimpleTri_of_closed_common_nbrs {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S)
  (w : V→ ℝ) (hw_nn : ∀ v∈S,0≤w v) (hw_sum : (∑ v∈S,w v)=1)
  (hdeg : ∀ v∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj v u then w u else 0)
  (P Q T : Finset V) (hPsub : P⊆S) (hQsub : Q⊆S) (hTsub : T⊆S)
  (hPQ : Disjoint P Q) (hQT : Disjoint Q T) (hTP : Disjoint T P)
  (hPind : ∀ a∈P,∀ b∈P,¬ G.Adj a b)
  (hQind : ∀ a∈Q,∀ b∈Q,¬ G.Adj a b)
  (hTind : ∀ a∈T,∀ b∈T,¬ G.Adj a b)
  (hcl_PQ : ∀ p∈P,∀ q∈Q,∀ s∈S,G.Adj p s→ G.Adj q s→ s∈T)
  (hcl_QT : ∀ q∈Q,∀ t∈T,∀ s∈S,G.Adj q s→ G.Adj t s→ s∈P)
  (hcl_TP : ∀ t∈T,∀ p∈P,∀ s∈S,G.Adj t s→ G.Adj p s→ s∈Q) :
  MaxSimpleTri G P Q T:=by
 have hmax_PQ : ∀ p∈P,∀ q∈Q,¬ G.Adj p q→ ∃ t∈T,G.Adj p t∧G.Adj q t:=by
  intro p hp q hq hna
  have hne : p≠q:=fun h=>Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  rcases hMax.2 p (hPsub hp) q (hQsub hq) hne hna with ⟨s,hsS,hps,hqs⟩
  exact ⟨s,hcl_PQ p hp q hq s hsS hps hqs,hps,hqs⟩
 have hmax_QT : ∀ q∈Q,∀ t∈T,¬ G.Adj q t→ ∃ p∈P,G.Adj q p∧G.Adj t p:=by
  intro q hq t ht hna
  have hne : q≠t:=fun h=>Finset.disjoint_left.mp hQT hq (h ▸ ht)
  rcases hMax.2 q (hQsub hq) t (hTsub ht) hne hna with ⟨s,hsS,hqs,hts⟩
  exact ⟨s,hcl_QT q hq t ht s hsS hqs hts,hqs,hts⟩
 have hmax_TP : ∀ t∈T,∀ p∈P,¬ G.Adj t p→ ∃ q∈Q,G.Adj t q∧G.Adj p q:=by
  intro t ht p hp hna
  have hne : t≠p:=fun h=>Finset.disjoint_left.mp hTP ht (h ▸ hp)
  rcases hMax.2 t (hTsub ht) p (hPsub hp) hne hna with ⟨s,hsS,hts,hps⟩
  exact ⟨s,hcl_TP t ht p hp s hsS hts hps,hts,hps⟩
 have h2K2 : ∀ (A B C : Finset V),A⊆S→ B⊆S→ C⊆S →
   Disjoint A B→ Disjoint B C→ Disjoint C A →
   (∀ c1∈C,∀ c2∈C,¬ G.Adj c1 c2) →
   (∀ a∈A,∀ b∈B,¬ G.Adj a b→ ∃ c∈C,G.Adj a c∧G.Adj b c) →
   (∀ a∈A,∀ b∈B,∀ s∈S,G.Adj a s→ G.Adj b s→ s∈C) →
   ∀ a1∈A,∀ a2∈A,∀ b1∈B,∀ b2∈B,G.Adj a1 b1→ G.Adj a2 b2→ G.Adj a1 b2∨G.Adj a2 b1:=by
  intro A B C hAs hBs hCs hAB hBC hCA hCi hmaxAB hclAB a1 ha1 a2 ha2 b1 hb1 b2 hb2 e1 e2
  by_contra hno
  push Not at hno
  rcases hno with ⟨hn12,hn21⟩
  rcases hmaxAB a1 ha1 b2 hb2 hn12 with ⟨c1,hc1,ha1c1,hb2c1⟩
  rcases hmaxAB a2 ha2 b1 hb1 hn21 with ⟨c2,hc2,ha2c2,hb1c2⟩
  have ha12 : a1≠a2:=fun h=>hn21 (h ▸ e1)
  have hb12 : b1≠b2:=fun h=>hn12 (h ▸ e1)
  have hc12 : c1≠c2:=fun h=>hMax.1 a1 (hAs ha1) b1 (hBs hb1) c1 (hCs hc1) ⟨e1,h ▸ hb1c2,ha1c1.symm⟩
  let cyc : Fin 6→ V:=![a1,b1,c2,a2,b2,c1]
  have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by fin_cases i<;>first | exact hAs ha1 | exact hAs ha2 | exact hBs hb1 | exact hBs hb2 | exact hCs hc1 | exact hCs hc2
  have hneAB : ∀ a∈A,∀ b∈B,a≠b:=fun a ha b hb h=>Finset.disjoint_left.mp hAB ha (h ▸ hb)
  have hneBC : ∀ b∈B,∀ c∈C,b≠c:=fun b hb c hc h=>Finset.disjoint_left.mp hBC hb (h ▸ hc)
  have hneCA : ∀ c∈C,∀ a∈A,c≠a:=fun c hc a ha h=>Finset.disjoint_left.mp hCA hc (h ▸ ha)
  have hcinj : Function.Injective cyc:=by
   intro i j h
   fin_cases i<;>fin_cases j<;>dsimp [cyc] at h ⊢
   all_goals first | rfl |
    exact absurd h ha12 | exact absurd h.symm ha12 |
    exact absurd h hb12 | exact absurd h.symm hb12 |
    exact absurd h hc12 | exact absurd h.symm hc12 |
    exact absurd h (hneAB _ ha1 _ hb1) | exact absurd h.symm (hneAB _ ha1 _ hb1) |
    exact absurd h (hneAB _ ha1 _ hb2) | exact absurd h.symm (hneAB _ ha1 _ hb2) |
    exact absurd h (hneAB _ ha2 _ hb1) | exact absurd h.symm (hneAB _ ha2 _ hb1) |
    exact absurd h (hneAB _ ha2 _ hb2) | exact absurd h.symm (hneAB _ ha2 _ hb2) |
    exact absurd h (hneBC _ hb1 _ hc1) | exact absurd h.symm (hneBC _ hb1 _ hc1) |
    exact absurd h (hneBC _ hb1 _ hc2) | exact absurd h.symm (hneBC _ hb1 _ hc2) |
    exact absurd h (hneBC _ hb2 _ hc1) | exact absurd h.symm (hneBC _ hb2 _ hc1) |
    exact absurd h (hneBC _ hb2 _ hc2) | exact absurd h.symm (hneBC _ hb2 _ hc2) |
    exact absurd h (hneCA _ hc1 _ ha1) | exact absurd h.symm (hneCA _ hc1 _ ha1) |
    exact absurd h (hneCA _ hc1 _ ha2) | exact absurd h.symm (hneCA _ hc1 _ ha2) |
    exact absurd h (hneCA _ hc2 _ ha1) | exact absurd h.symm (hneCA _ hc2 _ ha1) |
    exact absurd h (hneCA _ hc2 _ ha2) | exact absurd h.symm (hneCA _ hc2 _ ha2)
  have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
   fin_cases i
   ·exact e1
   ·exact hb1c2
   ·exact ha2c2.symm
   ·exact e2
   ·exact hb2c1
   ·exact ha1c1.symm
  rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg cyc hcycS hcinj hcadj with ⟨s,hsS,hdom⟩
  rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
  ·dsimp [cyc] at h0 h2 h4
   exact hCi s (hclAB a1 ha1 b2 hb2 s hsS h0.symm h4.symm) c2 hc2 h2
  ·dsimp [cyc] at h1 h3 h5
   exact hCi s (hclAB a2 ha2 b1 hb1 s hsS h3.symm h1.symm) c1 hc1 h5
 exact ⟨hPQ,hQT,hTP,hPind,hQind,hTind,
  fun p hp q hq t ht=>hMax.1 p (hPsub hp) q (hQsub hq) t (hTsub ht),
  hmax_PQ,hmax_QT,hmax_TP,
  h2K2 P Q T hPsub hQsub hTsub hPQ hQT hTP hTind hmax_PQ hcl_PQ,
  h2K2 Q T P hQsub hTsub hPsub hQT hTP hPQ hPind hmax_QT hcl_QT,
  h2K2 T P Q hTsub hPsub hQsub hTP hPQ hQT hQind hmax_TP hcl_TP⟩
set_option maxHeartbeats 1600000 in
theorem non_dom_singletons {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S) (hTF : TwinFree G S)
  (w : V→ ℝ) (δ : ℝ) (hδ : (1 / 3 : ℝ) < δ)
  (hw_pos : ∀ s∈S,0 < w s) (hw_sum : (∑ s∈S,w s)=1)
  (hreg : ∀ s∈S,(∑ t∈S,if G.Adj s t then w t else 0)=δ)
  (x : V) (hxS : x∈S) (hx_min : ∀ s∈S,w x≤w s)
  (hx_deg_min : ∀ s∈S,w s=w x→ (S.filter (G.Adj x)).card≤(S.filter (G.Adj s)).card)
  (d : GlobalDecomp G S w δ x)
  (hnodom : ∀ y∈S,∃ r∈d.R,¬ G.Adj y r) :
  d.A={d.a}∧d.B={d.b}∧d.C={d.c} ∧
  d.U={d.u}∧d.Vset={d.v}∧d.W={d.w0} ∧
  MaxSimpleTri G d.X d.Y d.Z∧TriTwinFree G d.X d.Y d.Z:=by
 have hw_nn : ∀ s∈S,0≤w s:=fun s hs=>le_of_lt (hw_pos s hs)
 have hdeg_gt : ∀ s∈S,(1 / 3 : ℝ) < ∑ t∈S,if G.Adj s t then w t else 0:=fun s hs=>by
  rw [hreg s hs];exact hδ
 rcases d.hClaim10_nodom hnodom with ⟨hwx_eq,hNx_ABC,hAX_w,hBY_w,hCZ_w,hAU_w,hBV_w,hCW_w⟩
 have hNx_sub : d.Nx⊆S:=by rw [d.hNx];exact filter_subset _ _
 have hR_sub : d.R⊆S:=by rw [d.hR_def];exact filter_subset _ _
 have hX_sub : d.X⊆S:=by rw [d.hX_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have hY_sub : d.Y⊆S:=by rw [d.hY_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have hZ_sub : d.Z⊆S:=by rw [d.hZ_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have hA_sub : d.A⊆S:=by rw [d.hA_def];exact (filter_subset _ _).trans hNx_sub
 have hB_sub : d.B⊆S:=by rw [d.hB_def];exact (filter_subset _ _).trans hNx_sub
 have hC_sub : d.C⊆S:=by rw [d.hC_def];exact (filter_subset _ _).trans hNx_sub
 have hUR : ∀ r∈d.U,r∈d.R:=fun r hr=>by
  rw [d.hU_def] at hr;rw [d.hR_def]
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inr (Or.inr ⟨h1,h2⟩)⟩
 have hVR : ∀ r∈d.Vset,r∈d.R:=fun r hr=>by
  rw [d.hV_def] at hr;rw [d.hR_def]
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inr (Or.inl ⟨h1,h2⟩)⟩
 have hWR : ∀ r∈d.W,r∈d.R:=fun r hr=>by
  rw [d.hW_def] at hr;rw [d.hR_def]
  rcases mem_filter.mp (mem_erase.mp hr).2 with ⟨hrS,h1,h2⟩
  exact mem_filter.mpr ⟨hrS,Or.inl ⟨h1,h2⟩⟩
 have hU_sub : d.U⊆S:=fun r hr=>hR_sub (hUR r hr)
 have hV_sub : d.Vset⊆S:=fun r hr=>hR_sub (hVR r hr)
 have hW_sub : d.W⊆S:=fun r hr=>hR_sub (hWR r hr)
 have haS : d.a∈S:=hNx_sub d.haNx
 have hbS : d.b∈S:=hNx_sub d.hbNx
 have hcS : d.c∈S:=hNx_sub d.hcNx
 have huS : d.u∈S:=hU_sub d.huU
 have hvS : d.v∈S:=hV_sub d.hvV
 have hwS : d.w0∈S:=hW_sub d.hwW
 have hxa : G.Adj x d.a:=by have h:=d.haNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have hxb : G.Adj x d.b:=by have h:=d.hbNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have hxc : G.Adj x d.c:=by have h:=d.hcNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have hNx_ind : ∀ p∈d.Nx,∀ q∈d.Nx,¬ G.Adj p q:=fun p hp q hq h=>by
  rw [d.hNx] at hp hq
  exact hMax.1 x hxS p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
   ⟨(mem_filter.mp hp).2,h,(mem_filter.mp hq).2.symm⟩
 have hA_ind : ∀ p∈d.A,∀ q∈d.A,¬ G.Adj p q:=fun p hp q hq=>by
  rw [d.hA_def] at hp hq;exact hNx_ind p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
 have hB_ind : ∀ p∈d.B,∀ q∈d.B,¬ G.Adj p q:=fun p hp q hq=>by
  rw [d.hB_def] at hp hq;exact hNx_ind p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
 have hC_ind : ∀ p∈d.C,∀ q∈d.C,¬ G.Adj p q:=fun p hp q hq=>by
  rw [d.hC_def] at hp hq;exact hNx_ind p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
 have hU_ind : ∀ p∈d.U,∀ q∈d.U,¬ G.Adj p q:=fun p hp q hq=>d.hR_ind p (hUR p hp) q (hUR q hq)
 have hV_ind : ∀ p∈d.Vset,∀ q∈d.Vset,¬ G.Adj p q:=fun p hp q hq=>d.hR_ind p (hVR p hp) q (hVR q hq)
 have hW_ind : ∀ p∈d.W,∀ q∈d.W,¬ G.Adj p q:=fun p hp q hq=>d.hR_ind p (hWR p hp) q (hWR q hq)
 have hX_ind : ∀ x1∈d.X,∀ x2∈d.X,¬ G.Adj x1 x2:=fun x1 h1 x2 h2 h=>by
  rw [d.hX_def] at h1 h2
  exact hMax.1 d.a haS x1 (hX_sub (d.hX_def ▸ h1)) x2 (hX_sub (d.hX_def ▸ h2))
   ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
 have hY_ind : ∀ y1∈d.Y,∀ y2∈d.Y,¬ G.Adj y1 y2:=fun y1 h1 y2 h2 h=>by
  rw [d.hY_def] at h1 h2
  exact hMax.1 d.b hbS y1 (hY_sub (d.hY_def ▸ h1)) y2 (hY_sub (d.hY_def ▸ h2))
   ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
 have hZ_ind : ∀ z1∈d.Z,∀ z2∈d.Z,¬ G.Adj z1 z2:=fun z1 h1 z2 h2 h=>by
  rw [d.hZ_def] at h1 h2
  exact hMax.1 d.c hcS z1 (hZ_sub (d.hZ_def ▸ h1)) z2 (hZ_sub (d.hZ_def ▸ h2))
   ⟨(mem_filter.mp (mem_sdiff.mp h1).1).2,h,(mem_filter.mp (mem_sdiff.mp h2).1).2.symm⟩
 have haA : d.a∈d.A:=by
  rw [d.hA_def]
  have hv':=d.hvV;rw [d.hV_def] at hv'
  have hw':=d.hwW;rw [d.hW_def] at hw'
  have hu':=d.huU;rw [d.hU_def] at hu'
  refine mem_filter.mpr ⟨d.haNx,(mem_filter.mp (mem_erase.mp hv').2).2.1,
   (mem_filter.mp (mem_erase.mp hw').2).2.1,fun hau=>(mem_erase.mp hu').1
    (d.habc_inter d.u huS hau (mem_filter.mp (mem_erase.mp hu').2).2.1
     (mem_filter.mp (mem_erase.mp hu').2).2.2)⟩
 have hbB : d.b∈d.B:=by
  rw [d.hB_def]
  have hu':=d.huU;rw [d.hU_def] at hu'
  have hw':=d.hwW;rw [d.hW_def] at hw'
  have hv':=d.hvV;rw [d.hV_def] at hv'
  refine mem_filter.mpr ⟨d.hbNx,(mem_filter.mp (mem_erase.mp hu').2).2.1,
   (mem_filter.mp (mem_erase.mp hw').2).2.2,fun hbv=>(mem_erase.mp hv').1
    (d.habc_inter d.v hvS (mem_filter.mp (mem_erase.mp hv').2).2.1 hbv
     (mem_filter.mp (mem_erase.mp hv').2).2.2)⟩
 have hcC : d.c∈d.C:=by
  rw [d.hC_def]
  have hu':=d.huU;rw [d.hU_def] at hu'
  have hv':=d.hvV;rw [d.hV_def] at hv'
  have hw':=d.hwW;rw [d.hW_def] at hw'
  refine mem_filter.mpr ⟨d.hcNx,(mem_filter.mp (mem_erase.mp hu').2).2.2,
   (mem_filter.mp (mem_erase.mp hv').2).2.2,fun hcw=>(mem_erase.mp hw').1
    (d.habc_inter d.w0 hwS (mem_filter.mp (mem_erase.mp hw').2).2.1
     (mem_filter.mp (mem_erase.mp hw').2).2.2 hcw)⟩
 have hXne : d.X.Nonempty:=by
  by_contra h;rw [not_nonempty_iff_eq_empty] at h
  have h0 : (∑ t∈d.X,w t)=0:=by rw [h,sum_empty]
  have hpos : 0 < ∑ t∈d.A,w t:=lt_of_lt_of_le (hw_pos d.a haS)
   (single_le_sum (fun s hs=>hw_nn s (hA_sub hs)) haA)
  linarith
 have hYne : d.Y.Nonempty:=by
  by_contra h;rw [not_nonempty_iff_eq_empty] at h
  have h0 : (∑ t∈d.Y,w t)=0:=by rw [h,sum_empty]
  have hpos : 0 < ∑ t∈d.B,w t:=lt_of_lt_of_le (hw_pos d.b hbS)
   (single_le_sum (fun s hs=>hw_nn s (hB_sub hs)) hbB)
  linarith
 have hZne : d.Z.Nonempty:=by
  by_contra h;rw [not_nonempty_iff_eq_empty] at h
  have h0 : (∑ t∈d.Z,w t)=0:=by rw [h,sum_empty]
  have hpos : 0 < ∑ t∈d.C,w t:=lt_of_lt_of_le (hw_pos d.c hcS)
   (single_le_sum (fun s hs=>hw_nn s (hC_sub hs)) hcC)
  linarith
 have hno_xX : ∀ t∈d.X,¬ G.Adj x t:=fun t ht h=>by
  rw [d.hX_def] at ht;exact hMax.1 x hxS d.a haS t (hX_sub (d.hX_def ▸ ht)) ⟨hxa,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩
 have hno_xY : ∀ t∈d.Y,¬ G.Adj x t:=fun t ht h=>by
  rw [d.hY_def] at ht;exact hMax.1 x hxS d.b hbS t (hY_sub (d.hY_def ▸ ht)) ⟨hxb,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩
 have hno_xZ : ∀ t∈d.Z,¬ G.Adj x t:=fun t ht h=>by
  rw [d.hZ_def] at ht;exact hMax.1 x hxS d.c hcS t (hZ_sub (d.hZ_def ▸ ht)) ⟨hxc,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩
 have hdisj_XY : Disjoint d.X d.Y:=Finset.disjoint_left.mpr fun s hsX hsY=>by
  rw [d.hX_def] at hsX;rw [d.hY_def] at hsY
  exact (mem_sdiff.mp hsX).2 (by
   rw [d.hR_def]
   exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hsX).1).1,
    Or.inl ⟨(mem_filter.mp (mem_sdiff.mp hsX).1).2,(mem_filter.mp (mem_sdiff.mp hsY).1).2⟩⟩)
 have hdisj_YZ : Disjoint d.Y d.Z:=Finset.disjoint_left.mpr fun s hsY hsZ=>by
  rw [d.hY_def] at hsY;rw [d.hZ_def] at hsZ
  exact (mem_sdiff.mp hsY).2 (by
   rw [d.hR_def]
   exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hsY).1).1,
    Or.inr (Or.inr ⟨(mem_filter.mp (mem_sdiff.mp hsY).1).2,(mem_filter.mp (mem_sdiff.mp hsZ).1).2⟩)⟩)
 have hdisj_ZX : Disjoint d.Z d.X:=Finset.disjoint_left.mpr fun s hsZ hsX=>by
  rw [d.hZ_def] at hsZ;rw [d.hX_def] at hsX
  exact (mem_sdiff.mp hsZ).2 (by
   rw [d.hR_def]
   exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hsZ).1).1,
    Or.inr (Or.inl ⟨(mem_filter.mp (mem_sdiff.mp hsX).1).2,(mem_filter.mp (mem_sdiff.mp hsZ).1).2⟩)⟩)
 have hdisj_NxR : Disjoint d.Nx d.R:=Finset.disjoint_left.mpr fun s hsNx hsR=>by
  rw [d.hNx] at hsNx;rw [d.hR_def] at hsR
  rcases (mem_filter.mp hsR).2 with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h1,_⟩
  ·exact hMax.1 x hxS d.a haS s (mem_filter.mp hsNx).1 ⟨hxa,h1,(mem_filter.mp hsNx).2.symm⟩
  ·exact hMax.1 x hxS d.a haS s (mem_filter.mp hsNx).1 ⟨hxa,h1,(mem_filter.mp hsNx).2.symm⟩
  ·exact hMax.1 x hxS d.b hbS s (mem_filter.mp hsNx).1 ⟨hxb,h1,(mem_filter.mp hsNx).2.symm⟩
 have hdisj_NxX : Disjoint d.Nx d.X:=Finset.disjoint_left.mpr fun s hsNx hsX=>by
  rw [d.hNx] at hsNx;exact hno_xX s hsX (mem_filter.mp hsNx).2
 have hdisj_NxY : Disjoint d.Nx d.Y:=Finset.disjoint_left.mpr fun s hsNx hsY=>by
  rw [d.hNx] at hsNx;exact hno_xY s hsY (mem_filter.mp hsNx).2
 have hdisj_NxZ : Disjoint d.Nx d.Z:=Finset.disjoint_left.mpr fun s hsNx hsZ=>by
  rw [d.hNx] at hsNx;exact hno_xZ s hsZ (mem_filter.mp hsNx).2
 have hdisj_RX : Disjoint d.R d.X:=Finset.disjoint_left.mpr fun s hsR hsX=>by
  rw [d.hX_def] at hsX;exact (mem_sdiff.mp hsX).2 hsR
 have hdisj_RY : Disjoint d.R d.Y:=Finset.disjoint_left.mpr fun s hsR hsY=>by
  rw [d.hY_def] at hsY;exact (mem_sdiff.mp hsY).2 hsR
 have hdisj_RZ : Disjoint d.R d.Z:=Finset.disjoint_left.mpr fun s hsR hsZ=>by
  rw [d.hZ_def] at hsZ;exact (mem_sdiff.mp hsZ).2 hsR
 have hM_XYZ : MaxSimpleTri G d.X d.Y d.Z:=by
  refine maxSimpleTri_of_closed_common_nbrs G S hMax w hw_nn hw_sum hdeg_gt d.X d.Y d.Z hX_sub hY_sub hZ_sub
   hdisj_XY hdisj_YZ hdisj_ZX hX_ind hY_ind hZ_ind ?_ ?_ ?_
  ·intro x' hx' y' hy' s hsS hx's hy's
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·exact (d.hClaim8_AY s hA y' hy' hy's.symm).elim
    ·exact (d.hClaim8_BX s hB x' hx' hx's.symm).elim
    ·exact (d.hClaim8_CX s hC x' hx' hx's.symm).elim
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact (hno_xX x' hx' hx's.symm).elim
    ·exact (d.hClaim8_UY s hU y' hy' hy's.symm).elim
    ·exact (d.hClaim8_VX s hV x' hx' hx's.symm).elim
    ·exact (d.hClaim8_WX s hW x' hx' hx's.symm).elim
   ·exact (hX_ind x' hx' s h hx's).elim
   ·exact (hY_ind y' hy' s h hy's).elim
   ·exact h
  ·intro y' hy' z' hz' s hsS hy's hz's
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·exact (d.hClaim8_AY s hA y' hy' hy's.symm).elim
    ·exact (d.hClaim8_BZ s hB z' hz' hz's.symm).elim
    ·exact (d.hClaim8_CY s hC y' hy' hy's.symm).elim
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact (hno_xY y' hy' hy's.symm).elim
    ·exact (d.hClaim8_UY s hU y' hy' hy's.symm).elim
    ·exact (d.hClaim8_VZ s hV z' hz' hz's.symm).elim
    ·exact (d.hClaim8_WY s hW y' hy' hy's.symm).elim
   ·exact h
   ·exact (hY_ind y' hy' s h hy's).elim
   ·exact (hZ_ind z' hz' s h hz's).elim
  ·intro z' hz' x' hx' s hsS hz's hx's
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·exact (d.hClaim8_AZ s hA z' hz' hz's.symm).elim
    ·exact (d.hClaim8_BX s hB x' hx' hx's.symm).elim
    ·exact (d.hClaim8_CX s hC x' hx' hx's.symm).elim
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact (hno_xX x' hx' hx's.symm).elim
    ·exact (d.hClaim8_UZ s hU z' hz' hz's.symm).elim
    ·exact (d.hClaim8_VX s hV x' hx' hx's.symm).elim
    ·exact (d.hClaim8_WX s hW x' hx' hx's.symm).elim
   ·exact (hX_ind x' hx' s h hx's).elim
   ·exact h
   ·exact (hZ_ind z' hz' s h hz's).elim
 have hSector : ∀ (A1 B1 C1 U1 V1 W1 X1 Y1 Z1 : Finset V) (a1 u1 : V),
   A1⊆d.Nx→ B1⊆d.Nx→ C1⊆d.Nx →
   (∀ p∈d.Nx,p∈A1∨p∈B1∨p∈C1) →
   (∀ r∈U1,r∈d.R)→ (∀ r∈V1,r∈d.R)→ (∀ r∈W1,r∈d.R) →
   (∀ r∈d.R,r=x∨r∈U1∨r∈V1∨r∈W1) →
   X1⊆S→ Y1⊆S→ Z1⊆S →
   (∀ s∈S,s∈d.Nx∨s∈d.R∨s∈X1∨s∈Y1∨s∈Z1) →
   Disjoint d.Nx X1→ Disjoint d.R X1 →
   (∀ x1∈X1,∀ x2∈X1,¬ G.Adj x1 x2) →
   (∀ y1∈Y1,∀ y2∈Y1,¬ G.Adj y1 y2) →
   (∀ z1∈Z1,∀ z2∈Z1,¬ G.Adj z1 z2) →
   (∀ t∈X1,¬ G.Adj x t) →
   (∀ p∈B1,∀ t∈X1,¬ G.Adj p t)→ (∀ p∈C1,∀ t∈X1,¬ G.Adj p t) →
   (∀ r∈V1,∀ t∈X1,¬ G.Adj r t)→ (∀ r∈W1,∀ t∈X1,¬ G.Adj r t) →
   (∀ p∈A1,∀ t∈Y1,¬ G.Adj p t)→ (∀ p∈A1,∀ t∈Z1,¬ G.Adj p t) →
   (∀ r∈U1,∀ t∈Y1,¬ G.Adj r t)→ (∀ r∈U1,∀ t∈Z1,¬ G.Adj r t) →
   (∀ p∈A1,∀ r∈V1,G.Adj p r)→ (∀ p∈A1,∀ r∈W1,G.Adj p r) →
   (∀ p∈B1,∀ r∈U1,G.Adj p r)→ (∀ p∈C1,∀ r∈U1,G.Adj p r) →
   (∀ p∈B1,∀ t∈Z1,¬ G.Adj p t)→ (∀ p∈C1,∀ t∈Y1,¬ G.Adj p t) →
   (∀ r∈V1,∀ t∈Z1,¬ G.Adj r t)→ (∀ r∈W1,∀ t∈Y1,¬ G.Adj r t) →
   a1∈A1→ u1∈U1→ x∉U1→ X1.Nonempty →
   (∀ t∈X1,G.Adj a1 t)→ (∀ t∈X1,G.Adj u1 t) →
   MaxSimpleTri G X1 Y1 Z1 →
   MaxSimpleTri G A1 X1 U1 ∧
   ((∀ x1∈X1,∀ x2∈X1,(∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)) ∨
    (∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r))) ∧
   ((∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)) →
    A1={a1}∧U1={u1}) ∧
   ((¬ ∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)) →
    2≤A1.card∧2≤U1.card):=by
  intro A1 B1 C1 U1 V1 W1 X1 Y1 Z1 a1 u1 hA1N hB1N hC1N hNcov hU1R hV1R hW1R hRcov
   hX1S hY1S hZ1S hScov hNX1 hRX1 hX1i hY1i hZ1i hnxX1 hBX1 hCX1 hVX1 hWX1 hAY1 hAZ1 hUY1 hUZ1
   hAV1 hAW1 hBU1 hCU1 hBZ1 hCY1 hVZ1 hWY1 ha1 hu1 hnxU1 hX1ne ha1X1 hu1X1 hM1
  have hA1S : A1⊆S:=hA1N.trans hNx_sub
  have hU1S : U1⊆S:=fun r hr=>hR_sub (hU1R r hr)
  have hA1i : ∀ p∈A1,∀ q∈A1,¬ G.Adj p q:=fun p hp q hq=>hNx_ind p (hA1N hp) q (hA1N hq)
  have hU1i : ∀ p∈U1,∀ q∈U1,¬ G.Adj p q:=fun p hp q hq=>d.hR_ind p (hU1R p hp) q (hU1R q hq)
  have hM_AXU : MaxSimpleTri G A1 X1 U1:=by
   refine maxSimpleTri_of_closed_common_nbrs G S hMax w hw_nn hw_sum hdeg_gt A1 X1 U1 hA1S hX1S hU1S
    (Finset.disjoint_of_subset_left hA1N hNX1) (Finset.disjoint_of_subset_right hU1R hRX1.symm)
    (Finset.disjoint_of_subset_left hU1R (Finset.disjoint_of_subset_right hA1N hdisj_NxR.symm))
    hA1i hX1i hU1i ?_ ?_ ?_
   ·intro p hp x' hx' s hsS hps hx's
    rcases hScov s hsS with h | h | h | h | h
    ·exact (hNx_ind p (hA1N hp) s h hps).elim
    ·rcases hRcov s h with rfl | hU | hV | hW
     ·exact (hnxX1 x' hx' hx's.symm).elim
     ·exact hU
     ·exact (hVX1 s hV x' hx' hx's.symm).elim
     ·exact (hWX1 s hW x' hx' hx's.symm).elim
    ·exact (hX1i x' hx' s h hx's).elim
    ·exact (hAY1 p hp s h hps).elim
    ·exact (hAZ1 p hp s h hps).elim
   ·intro x' hx' r hr s hsS hx's hrs
    rcases hScov s hsS with h | h | h | h | h
    ·rcases hNcov s h with hA | hB | hC
     ·exact hA
     ·exact (hBX1 s hB x' hx' hx's.symm).elim
     ·exact (hCX1 s hC x' hx' hx's.symm).elim
    ·exact (d.hR_ind r (hU1R r hr) s h hrs).elim
    ·exact (hX1i x' hx' s h hx's).elim
    ·exact (hUY1 r hr s h hrs).elim
    ·exact (hUZ1 r hr s h hrs).elim
   ·intro r hr p hp s hsS hrs hps
    rcases hScov s hsS with h | h | h | h | h
    ·exact (hNx_ind p (hA1N hp) s h hps).elim
    ·exact (d.hR_ind r (hU1R r hr) s h hrs).elim
    ·exact h
    ·exact (hAY1 p hp s h hps).elim
    ·exact (hAZ1 p hp s h hps).elim
  have hno_both_nt : ∀ x1∈X1,∀ x2∈X1,
    ((∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)) ∨
    ((∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)):=by
   intro x1 hx1 x2 hx2
   by_contra hnot
   rcases not_or.mp hnot with ⟨hnt1,hnt2⟩
   have hnt1' : ¬ ((∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)):=hnt1
   have hnt2' : ¬ ((∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)∧(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)) :=
    fun h=>hnt2 ⟨h.2,h.1⟩
   rcases non_twin_path3 G X1 Y1 Z1 hM1 hx1 hx2 hnt1' with ⟨y0,hy0,z0,hz0,hP1⟩
   rcases non_twin_path3 G X1 U1 A1 (maxSimpleTri_cycle G A1 X1 U1 hM_AXU) hx1 hx2 hnt2' with ⟨u0,hu0,a0,ha0,hP2⟩
   have hcontra : ∀ (p1 p2 : V),p1∈X1→ p2∈X1→ p1≠p2 →
     G.Adj p1 y0→ G.Adj y0 z0→ G.Adj z0 p2 →
     ((G.Adj p1 u0∧G.Adj u0 a0∧G.Adj a0 p2)∨(G.Adj p1 a0∧G.Adj a0 u0∧G.Adj u0 p2))→ False:=by
    intro p1 p2 hp1 hp2 hp12 e1 e2 e3 hP2'
    have hne_X1Y1 : ∀ s∈X1,∀ t∈Y1,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hM1.hXY_disj hs (h ▸ ht)
    have hne_X1Z1 : ∀ s∈X1,∀ t∈Z1,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hM1.hZX_disj ht (h.symm ▸ hs)
    have hne_Y1Z1 : ∀ s∈Y1,∀ t∈Z1,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hM1.hYZ_disj hs (h ▸ ht)
    have hne_NX1 : ∀ s∈d.Nx,∀ t∈X1,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hNX1 hs (h ▸ ht)
    have hne_RX1 : ∀ s∈d.R,∀ t∈X1,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hRX1 hs (h ▸ ht)
    have hne_NR : ∀ s∈d.Nx,∀ r∈d.R,s≠r:=fun s hs r hr h=>Finset.disjoint_left.mp hdisj_NxR hs (h ▸ hr)
    have ha0y0 : a0≠y0:=fun h=>hUY1 u0 hu0 y0 hy0 (h ▸ (by rcases hP2' with ⟨_,h1,_⟩ | ⟨_,h1,_⟩;exact h1;exact h1.symm))
    have ha0z0 : a0≠z0:=fun h=>hUZ1 u0 hu0 z0 hz0 (h ▸ (by rcases hP2' with ⟨_,h1,_⟩ | ⟨_,h1,_⟩;exact h1;exact h1.symm))
    have hu0y0 : u0≠y0:=fun h=>hAY1 a0 ha0 y0 hy0 (h ▸ (by rcases hP2' with ⟨_,h1,_⟩ | ⟨_,h1,_⟩;exact h1.symm;exact h1))
    have hu0z0 : u0≠z0:=fun h=>hAZ1 a0 ha0 z0 hz0 (h ▸ (by rcases hP2' with ⟨_,h1,_⟩ | ⟨_,h1,_⟩;exact h1.symm;exact h1))
    rcases hP2' with ⟨f1,f2,f3⟩ | ⟨f1,f2,f3⟩
    ·let cyc : Fin 6→ V:=![p1,y0,z0,p2,a0,u0]
     have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by fin_cases i<;>first | exact hX1S hp1 | exact hX1S hp2 | exact hY1S hy0 | exact hZ1S hz0 | exact hA1S ha0 | exact hU1S hu0
     have hcinj : Function.Injective cyc:=by
      intro i j h;fin_cases i<;>fin_cases j<;>dsimp [cyc] at h ⊢
      all_goals first | rfl | exact absurd h hp12 | exact absurd h.symm hp12 |
       exact absurd h (hne_X1Y1 _ hp1 _ hy0) | exact absurd h.symm (hne_X1Y1 _ hp1 _ hy0) |
       exact absurd h (hne_X1Y1 _ hp2 _ hy0) | exact absurd h.symm (hne_X1Y1 _ hp2 _ hy0) |
       exact absurd h (hne_X1Z1 _ hp1 _ hz0) | exact absurd h.symm (hne_X1Z1 _ hp1 _ hz0) |
       exact absurd h (hne_X1Z1 _ hp2 _ hz0) | exact absurd h.symm (hne_X1Z1 _ hp2 _ hz0) |
       exact absurd h (hne_Y1Z1 _ hy0 _ hz0) | exact absurd h.symm (hne_Y1Z1 _ hy0 _ hz0) |
       exact absurd h (hne_NX1 _ (hA1N ha0) _ hp1) | exact absurd h.symm (hne_NX1 _ (hA1N ha0) _ hp1) |
       exact absurd h (hne_NX1 _ (hA1N ha0) _ hp2) | exact absurd h.symm (hne_NX1 _ (hA1N ha0) _ hp2) |
       exact absurd h (hne_RX1 _ (hU1R _ hu0) _ hp1) | exact absurd h.symm (hne_RX1 _ (hU1R _ hu0) _ hp1) |
       exact absurd h (hne_RX1 _ (hU1R _ hu0) _ hp2) | exact absurd h.symm (hne_RX1 _ (hU1R _ hu0) _ hp2) |
       exact absurd h (hne_NR _ (hA1N ha0) _ (hU1R _ hu0)) | exact absurd h.symm (hne_NR _ (hA1N ha0) _ (hU1R _ hu0)) |
       exact absurd h ha0y0 | exact absurd h.symm ha0y0 |
       exact absurd h ha0z0 | exact absurd h.symm ha0z0 |
       exact absurd h hu0y0 | exact absurd h.symm hu0y0 |
       exact absurd h hu0z0 | exact absurd h.symm hu0z0
     have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
      fin_cases i
      ·exact e1
      ·exact e2
      ·exact e3
      ·exact f3.symm
      ·exact f2.symm
      ·exact f1.symm
     rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcycS hcinj hcadj with ⟨s,hsS,hdom⟩
     rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
     ·dsimp [cyc] at h0 h2 h4
      rcases hScov s hsS with h | h | h | h | h
      ·exact hNx_ind s h a0 (hA1N ha0) h4
      ·rcases hRcov s h with rfl | hU | hV | hW
       ·exact hnxX1 p1 hp1 h0
       ·exact hUZ1 s hU z0 hz0 h2
       ·exact hVX1 s hV p1 hp1 h0
       ·exact hWX1 s hW p1 hp1 h0
      ·exact hX1i s h p1 hp1 h0
      ·exact hAY1 a0 ha0 s h h4.symm
      ·exact hZ1i s h z0 hz0 h2
     ·dsimp [cyc] at h1 h3 h5
      rcases hScov s hsS with h | h | h | h | h
      ·rcases hNcov s h with hA | hB | hC
       ·exact hAY1 s hA y0 hy0 h1
       ·exact hBX1 s hB p2 hp2 h3
       ·exact hCX1 s hC p2 hp2 h3
      ·exact d.hR_ind s h u0 (hU1R u0 hu0) h5
      ·exact hX1i s h p2 hp2 h3
      ·exact hY1i s h y0 hy0 h1
      ·exact hUZ1 u0 hu0 s h h5.symm
    ·let cyc : Fin 6→ V:=![p1,y0,z0,p2,u0,a0]
     have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by fin_cases i<;>first | exact hX1S hp1 | exact hX1S hp2 | exact hY1S hy0 | exact hZ1S hz0 | exact hA1S ha0 | exact hU1S hu0
     have hcinj : Function.Injective cyc:=by
      intro i j h;fin_cases i<;>fin_cases j<;>dsimp [cyc] at h ⊢
      all_goals first | rfl | exact absurd h hp12 | exact absurd h.symm hp12 |
       exact absurd h (hne_X1Y1 _ hp1 _ hy0) | exact absurd h.symm (hne_X1Y1 _ hp1 _ hy0) |
       exact absurd h (hne_X1Y1 _ hp2 _ hy0) | exact absurd h.symm (hne_X1Y1 _ hp2 _ hy0) |
       exact absurd h (hne_X1Z1 _ hp1 _ hz0) | exact absurd h.symm (hne_X1Z1 _ hp1 _ hz0) |
       exact absurd h (hne_X1Z1 _ hp2 _ hz0) | exact absurd h.symm (hne_X1Z1 _ hp2 _ hz0) |
       exact absurd h (hne_Y1Z1 _ hy0 _ hz0) | exact absurd h.symm (hne_Y1Z1 _ hy0 _ hz0) |
       exact absurd h (hne_NX1 _ (hA1N ha0) _ hp1) | exact absurd h.symm (hne_NX1 _ (hA1N ha0) _ hp1) |
       exact absurd h (hne_NX1 _ (hA1N ha0) _ hp2) | exact absurd h.symm (hne_NX1 _ (hA1N ha0) _ hp2) |
       exact absurd h (hne_RX1 _ (hU1R _ hu0) _ hp1) | exact absurd h.symm (hne_RX1 _ (hU1R _ hu0) _ hp1) |
       exact absurd h (hne_RX1 _ (hU1R _ hu0) _ hp2) | exact absurd h.symm (hne_RX1 _ (hU1R _ hu0) _ hp2) |
       exact absurd h (hne_NR _ (hA1N ha0) _ (hU1R _ hu0)) | exact absurd h.symm (hne_NR _ (hA1N ha0) _ (hU1R _ hu0)) |
       exact absurd h ha0y0 | exact absurd h.symm ha0y0 |
       exact absurd h ha0z0 | exact absurd h.symm ha0z0 |
       exact absurd h hu0y0 | exact absurd h.symm hu0y0 |
       exact absurd h hu0z0 | exact absurd h.symm hu0z0
     have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
      fin_cases i
      ·exact e1
      ·exact e2
      ·exact e3
      ·exact f3.symm
      ·exact f2.symm
      ·exact f1.symm
     rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcycS hcinj hcadj with ⟨s,hsS,hdom⟩
     rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
     ·dsimp [cyc] at h0 h2 h4
      rcases hScov s hsS with h | h | h | h | h
      ·rcases hNcov s h with hA | hB | hC
       ·exact hAZ1 s hA z0 hz0 h2
       ·exact hBX1 s hB p1 hp1 h0
       ·exact hCX1 s hC p1 hp1 h0
      ·exact d.hR_ind s h u0 (hU1R u0 hu0) h4
      ·exact hX1i s h p1 hp1 h0
      ·exact hUY1 u0 hu0 s h h4.symm
      ·exact hZ1i s h z0 hz0 h2
     ·dsimp [cyc] at h1 h3 h5
      rcases hScov s hsS with h | h | h | h | h
      ·exact hNx_ind s h a0 (hA1N ha0) h5
      ·rcases hRcov s h with rfl | hU | hV | hW
       ·exact hnxX1 p2 hp2 h3
       ·exact hUY1 s hU y0 hy0 h1
       ·exact hVX1 s hV p2 hp2 h3
       ·exact hWX1 s hW p2 hp2 h3
      ·exact hX1i s h p2 hp2 h3
      ·exact hY1i s h y0 hy0 h1
      ·exact hAZ1 a0 ha0 s h h5.symm
   have hx12 : x1≠x2:=fun h=>by subst h;exact hnt1' ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩
   rcases hP1 with ⟨e1,e2,e3,_,_⟩ | ⟨e1,e2,e3,_,_⟩
   ·rcases hP2 with ⟨f1,f2,f3,_,_⟩ | ⟨f1,f2,f3,_,_⟩
    ·exact hcontra x1 x2 hx1 hx2 hx12 e1 e2 e3 (Or.inl ⟨f1,f2,f3⟩)
    ·exact hcontra x1 x2 hx1 hx2 hx12 e1 e2 e3 (Or.inr ⟨f3.symm,f2.symm,f1.symm⟩)
   ·rcases hP2 with ⟨f1,f2,f3,_,_⟩ | ⟨f1,f2,f3,_,_⟩
    ·exact hcontra x2 x1 hx2 hx1 hx12.symm e1 e2 e3 (Or.inr ⟨f3.symm,f2.symm,f1.symm⟩)
    ·exact hcontra x2 x1 hx2 hx1 hx12.symm e1 e2 e3 (Or.inl ⟨f1,f2,f3⟩)
  have hLem9 : (∀ x1∈X1,∀ x2∈X1,(∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)) ∨
    (∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)):=by
   by_contra hnot
   rcases not_or.mp hnot with ⟨hn1,hn2⟩
   simp only [Classical.not_forall,Classical.not_imp] at hn1 hn2
   rcases hn1 with ⟨x1,hx1,x2,hx2,hnt1⟩
   rcases hn2 with ⟨x3,hx3,x4,hx4,hnt2⟩
   have hT12 : (∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r) :=
    (hno_both_nt x1 hx1 x2 hx2).resolve_left hnt1
   have hT34 : (∀ y∈Y1,G.Adj x3 y↔G.Adj x4 y)∧(∀ z∈Z1,G.Adj x3 z↔G.Adj x4 z) :=
    (hno_both_nt x3 hx3 x4 hx4).resolve_right hnt2
   have h13_or:=hno_both_nt x1 hx1 x3 hx3
   have h14_or:=hno_both_nt x1 hx1 x4 hx4
   have hnot_both_AU : ¬ (((∀ p∈A1,G.Adj x1 p↔G.Adj x3 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x3 r)) ∧
               ((∀ p∈A1,G.Adj x1 p↔G.Adj x4 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x4 r))):=by
    rintro ⟨⟨h13A,h13U⟩,⟨h14A,h14U⟩⟩
    exact hnt2 ⟨fun p hp=>(h13A p hp).symm.trans (h14A p hp),fun r hr=>(h13U r hr).symm.trans (h14U r hr)⟩
   have hex_z : ∃ z∈X1,((∀ y∈Y1,G.Adj x1 y↔G.Adj z y)∧(∀ w∈Z1,G.Adj x1 w↔G.Adj z w)) ∧
               ¬ ((∀ p∈A1,G.Adj x1 p↔G.Adj z p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj z r)):=by
    by_cases h13AU : (∀ p∈A1,G.Adj x1 p↔G.Adj x3 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x3 r)
    ·have hn14AU : ¬ ((∀ p∈A1,G.Adj x1 p↔G.Adj x4 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x4 r)) :=
      fun h=>hnot_both_AU ⟨h13AU,h⟩
     exact ⟨x4,hx4,h14_or.resolve_right hn14AU,hn14AU⟩
    ·exact ⟨x3,hx3,h13_or.resolve_right h13AU,h13AU⟩
   rcases hex_z with ⟨z,hz,h1z_YZ,hn1z_AU⟩
   rcases hno_both_nt x2 hx2 z hz with h2z_YZ | h2z_AU
   ·exact hnt1 ⟨fun y hy=>(h1z_YZ.1 y hy).trans (h2z_YZ.1 y hy).symm,
     fun w hw=>(h1z_YZ.2 w hw).trans (h2z_YZ.2 w hw).symm⟩
   ·exact hn1z_AU ⟨fun p hp=>(hT12.1 p hp).trans (h2z_AU.1 p hp),
     fun r hr=>(hT12.2 r hr).trans (h2z_AU.2 r hr)⟩
  have hU1_hit_X1 : ∀ r∈U1,∃ t∈X1,G.Adj r t:=by
   intro r hr
   by_contra hno;push Not at hno
   have hrx : r≠x:=fun h=>hnxU1 (h ▸ hr)
   refine not_nbr_subset_of_maxTF_twinFree G S hMax hTF (hU1S hr) hxS hrx fun s hsS hrs=>?_
   rcases hScov s hsS with h | h | h | h | h
   ·rw [d.hNx] at h;exact (mem_filter.mp h).2
   ·exact (d.hR_ind r (hU1R r hr) s h hrs).elim
   ·exact (hno s h hrs).elim
   ·exact (hUY1 r hr s h hrs).elim
   ·exact (hUZ1 r hr s h hrs).elim
  have ha1_miss_U1 : ∀ r∈U1,¬ G.Adj a1 r:=fun r hr h=>by
   rcases hU1_hit_X1 r hr with ⟨t,ht,hrt⟩
   exact hMax.1 a1 (hA1S ha1) r (hU1S hr) t (hX1S ht) ⟨h,hrt,(ha1X1 t ht).symm⟩
  have hA1_no_dom_U1 : ∀ p∈A1,∃ r∈U1,¬ G.Adj p r:=by
   intro p hp
   by_contra hdom;push Not at hdom
   rcases hnodom p (hA1S hp) with ⟨r,hrR,hnpr⟩
   rcases hRcov r hrR with rfl | hU | hV | hW
   ·have hpN:=hA1N hp;rw [d.hNx] at hpN;exact hnpr (mem_filter.mp hpN).2.symm
   ·exact hnpr (hdom r hU)
   ·exact hnpr (hAV1 p hp r hV)
   ·exact hnpr (hAW1 p hp r hW)
  have hex_u_miss_A1 : ∃ u'∈U1,∀ p∈A1,¬ G.Adj p u':=by
   have h2k : ∀ p1∈A1,∀ p2∈A1,∀ r1∈U1,∀ r2∈U1,G.Adj p1 r1→ G.Adj p2 r2→ G.Adj p1 r2∨G.Adj p2 r1 :=
    fun p1 h1 p2 h2 r1 k1 r2 k2 e1 e2=>by
     rcases hM_AXU.h2K2_ZX r1 k1 r2 k2 p1 h1 p2 h2 e1.symm e2.symm with h | h
     ·exact Or.inr h.symm
     ·exact Or.inl h.symm
   rcases twoK2_free_dominating_or_isolated G A1 U1 ⟨a1,ha1⟩ h2k with ⟨p,hp,hdom⟩ | ⟨u',hu',hiso⟩
   ·rcases hA1_no_dom_U1 p hp with ⟨r,hr,hn⟩;exact (hn (hdom r hr)).elim
   ·exact ⟨u',hu',fun p hp h=>hiso p hp h⟩
  rcases hex_u_miss_A1 with ⟨u',hu',hu'_miss⟩
  have hu'_dom_X1 : ∀ t∈X1,G.Adj u' t:=fun t ht=>by
   by_contra hna
   rcases hM_AXU.hmax_YZ t ht u' hu' (fun h=>hna h.symm) with ⟨p,hpA1,_,hu'p⟩
   exact hu'_miss p hpA1 hu'p.symm
  rcases maxSimpleTri_blowup_classification G A1 X1 U1 hM_AXU with ⟨P1,P2,P3,p,q,r,hp3,hrq,hqp,hpr,⟨B⟩⟩
  have hA1_pos : 0 < A1.card:=Finset.card_pos.mpr ⟨a1,ha1⟩
  have hX1_pos : 0 < X1.card:=Finset.card_pos.mpr hX1ne
  have hU1_pos : 0 < U1.card:=Finset.card_pos.mpr ⟨u1,hu1⟩
  have hr_pos : 1≤r:=by
   have hP3ne : P3.Nonempty:=by
    rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals first | exact ⟨a1,ha1⟩ | exact hX1ne | exact ⟨u1,hu1⟩
   rcases hP3ne with ⟨z,hz⟩;have:=B.hZ_lt z hz;omega
  have hB_char : P2=X1∧p=r∧q=r:=by
   have hno_P3_dom_P1 : ¬ ∃ z∈P3,∀ s∈P1,G.Adj z s:=by
    rintro ⟨z,hz,hdom⟩
    rcases B.hX_surj 0 (by omega) with ⟨s0,hs0,hfs0⟩
    have:=(B.hZX z hz s0 hs0).mp (hdom s0 hs0);omega
   have hno_P2_miss_P1 : ¬ ∃ y∈P2,∀ s∈P1,¬ G.Adj y s:=by
    rintro ⟨y,hy,hmiss⟩
    rcases B.hX_surj 0 (by omega) with ⟨s0,hs0,hfs0⟩
    exact hmiss s0 hs0 ((B.hXY s0 hs0 y hy).mpr (by omega)).symm
   have hP2_eq : P2=X1:=by
    rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·rfl
    ·exfalso;exact hno_P2_miss_P1 ⟨u',hu',fun s hs h=>hu'_miss s hs h.symm⟩
    ·exfalso;exact hno_P3_dom_P1 ⟨u',hu',fun s hs=>hu'_dom_X1 s hs⟩
    ·exfalso;exact hno_P3_dom_P1 ⟨a1,ha1,ha1X1⟩
    ·exfalso;exact hno_P2_miss_P1 ⟨a1,ha1,ha1_miss_U1⟩
    ·rfl
   have hex_P3 : ∃ z∈P3,(∀ y∈P2,G.Adj z y)∧(∀ s∈P1,¬ G.Adj z s):=by
    rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·exact ⟨u',hu',hu'_dom_X1,fun s hs h=>hu'_miss s hs h.symm⟩
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact ⟨a1,ha1,ha1X1,ha1_miss_U1⟩
   rcases hex_P3 with ⟨z,hz,hdom2,hmiss1⟩
   have hzk : B.φZ z < r:=B.hZ_lt z hz
   have hq_eq : q=r:=by
    rcases B.hY_surj (q - 1) (by omega) with ⟨yl,hyl,hfyl⟩
    have hle:=(B.hYZ yl hyl z hz).mp (hdom2 yl hyl).symm
    omega
   have hp_eq : p=r:=by
    by_contra hne
    have hp_r1 : p=r+1:=by omega
    rcases B.hX_surj r (by omega) with ⟨xr,hxr,hfxr⟩
    have hlt : B.φZ z < B.φX xr:=by omega
    exact hmiss1 xr hxr ((B.hZX z hz xr hxr).mpr hlt)
   exact ⟨hP2_eq,hp_eq,hq_eq⟩
  rcases hB_char with ⟨hP2_eq,hp_eq,hq_eq⟩
  have hA1_twin_eq : ∀ p1∈A1,∀ p2∈A1,(∀ t∈X1,G.Adj p1 t↔G.Adj p2 t)→ (∀ r∈U1,G.Adj p1 r↔G.Adj p2 r)→ p1=p2:=by
   intro p1 hp1 p2 hp2 hXeq hUeq
   refine hTF p1 (hA1S hp1) p2 (hA1S hp2) fun s hsS=>?_
   rcases hScov s hsS with h | h | h | h | h
   ·exact ⟨fun e=>(hNx_ind p1 (hA1N hp1) s h e).elim,fun e=>(hNx_ind p2 (hA1N hp2) s h e).elim⟩
   ·rcases hRcov s h with rfl | hU | hV | hW
    ·have h1:=hA1N hp1;have h2:=hA1N hp2;rw [d.hNx] at h1 h2
     exact ⟨fun _=>(mem_filter.mp h2).2.symm,fun _=>(mem_filter.mp h1).2.symm⟩
    ·exact hUeq s hU
    ·exact ⟨fun _=>hAV1 p2 hp2 s hV,fun _=>hAV1 p1 hp1 s hV⟩
    ·exact ⟨fun _=>hAW1 p2 hp2 s hW,fun _=>hAW1 p1 hp1 s hW⟩
   ·exact hXeq s h
   ·exact ⟨fun e=>(hAY1 p1 hp1 s h e).elim,fun e=>(hAY1 p2 hp2 s h e).elim⟩
   ·exact ⟨fun e=>(hAZ1 p1 hp1 s h e).elim,fun e=>(hAZ1 p2 hp2 s h e).elim⟩
  have hU1_twin_eq : ∀ r1∈U1,∀ r2∈U1,(∀ t∈X1,G.Adj r1 t↔G.Adj r2 t)→ (∀ p∈A1,G.Adj r1 p↔G.Adj r2 p)→ r1=r2:=by
   intro r1 hr1 r2 hr2 hXeq hAeq
   refine hTF r1 (hU1S hr1) r2 (hU1S hr2) fun s hsS=>?_
   rcases hScov s hsS with h | h | h | h | h
   ·rcases hNcov s h with hA | hB | hC
    ·exact hAeq s hA
    ·exact ⟨fun _=>(hBU1 s hB r2 hr2).symm,fun _=>(hBU1 s hB r1 hr1).symm⟩
    ·exact ⟨fun _=>(hCU1 s hC r2 hr2).symm,fun _=>(hCU1 s hC r1 hr1).symm⟩
   ·exact ⟨fun e=>(d.hR_ind r1 (hU1R r1 hr1) s h e).elim,fun e=>(d.hR_ind r2 (hU1R r2 hr2) s h e).elim⟩
   ·exact hXeq s h
   ·exact ⟨fun e=>(hUY1 r1 hr1 s h e).elim,fun e=>(hUY1 r2 hr2 s h e).elim⟩
   ·exact ⟨fun e=>(hUZ1 r1 hr1 s h e).elim,fun e=>(hUZ1 r2 hr2 s h e).elim⟩
  have hC12a : (∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)) →
    A1={a1}∧U1={u1}:=by
   intro hXtw
   have hr1 : r=1:=by
    by_contra hne
    have hr2 : 2≤r:=by omega
    rcases B.hY_surj 0 (by omega) with ⟨y0,hy0,hfy0⟩
    rcases B.hY_surj 1 (by omega) with ⟨y1,hy1,hfy1⟩
    rcases B.hZ_surj 0 (by omega) with ⟨z0,hz0,hfz0⟩
    have e0 : G.Adj y0 z0:=(B.hYZ y0 hy0 z0 hz0).mpr (by omega)
    have e1 : ¬ G.Adj y1 z0:=fun h=>by have:=(B.hYZ y1 hy1 z0 hz0).mp h;omega
    rw [hP2_eq] at hy0 hy1
    rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·exact e1 ((hXtw y0 hy0 y1 hy1).2 z0 hz0 |>.mp e0)
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact e1 ((hXtw y0 hy0 y1 hy1).1 z0 hz0 |>.mp e0)
   have hp1 : p=1:=by omega
   have hq1 : q=1:=by omega
   rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   ·constructor
    ·ext s;simp only [mem_singleton]
     refine ⟨fun hs=>hA1_twin_eq s hs a1 ha1 (fun t ht=>?_) (fun u' hu'=>?_),fun hs=>hs ▸ ha1⟩
     ·rw [B.hXY s hs t ht,B.hXY a1 ha1 t ht];have:=B.hX_lt s hs;have:=B.hX_lt a1 ha1;omega
     ·rw [adj_comm,B.hZX u' hu' s hs,adj_comm,B.hZX u' hu' a1 ha1]
      have:=B.hX_lt s hs;have:=B.hX_lt a1 ha1;omega
    ·ext s;simp only [mem_singleton]
     refine ⟨fun hs=>hU1_twin_eq s hs u1 hu1 (fun t ht=>?_) (fun p' hp'=>?_),fun hs=>hs ▸ hu1⟩
     ·rw [adj_comm,B.hYZ t ht s hs,adj_comm,B.hYZ t ht u1 hu1]
      have:=B.hZ_lt s hs;have:=B.hZ_lt u1 hu1;omega
     ·rw [B.hZX s hs p' hp',B.hZX u1 hu1 p' hp'];have:=B.hZ_lt s hs;have:=B.hZ_lt u1 hu1;omega
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
   ·constructor
    ·ext s;simp only [mem_singleton]
     refine ⟨fun hs=>hA1_twin_eq s hs a1 ha1 (fun t ht=>?_) (fun u' hu'=>?_),fun hs=>hs ▸ ha1⟩
     ·rw [adj_comm,B.hYZ t ht s hs,adj_comm,B.hYZ t ht a1 ha1]
      have:=B.hZ_lt s hs;have:=B.hZ_lt a1 ha1;omega
     ·rw [B.hZX s hs u' hu',B.hZX a1 ha1 u' hu'];have:=B.hZ_lt s hs;have:=B.hZ_lt a1 ha1;omega
    ·ext s;simp only [mem_singleton]
     refine ⟨fun hs=>hU1_twin_eq s hs u1 hu1 (fun t ht=>?_) (fun p' hp'=>?_),fun hs=>hs ▸ hu1⟩
     ·rw [B.hXY s hs t ht,B.hXY u1 hu1 t ht];have:=B.hX_lt s hs;have:=B.hX_lt u1 hu1;omega
     ·rw [adj_comm,B.hZX p' hp' s hs,adj_comm,B.hZX p' hp' u1 hu1]
      have:=B.hX_lt s hs;have:=B.hX_lt u1 hu1;omega
  have hC12b : (¬ ∀ x1∈X1,∀ x2∈X1,(∀ p∈A1,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈U1,G.Adj x1 r↔G.Adj x2 r)) →
    2≤A1.card∧2≤U1.card:=by
   intro hnt
   have hr2 : 2≤r:=by
    by_contra hlt
    have hr1 : r=1:=by omega
    apply hnt;intro x1 hx1 x2 hx2
    rw [← hP2_eq] at hx1 hx2
    have h1:=B.hY_lt x1 hx1;have h2:=B.hY_lt x2 hx2
    rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·exact ⟨fun p hp=>by rw [adj_comm,B.hXY p hp x1 hx1,adj_comm,B.hXY p hp x2 hx2];omega,
         fun r' hr'=>by rw [B.hYZ x1 hx1 r' hr',B.hYZ x2 hx2 r' hr'];omega⟩
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
    ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
    ·exact ⟨fun p hp=>by rw [B.hYZ x1 hx1 p hp,B.hYZ x2 hx2 p hp];omega,
         fun r' hr'=>by rw [adj_comm,B.hXY r' hr' x1 hx1,adj_comm,B.hXY r' hr' x2 hx2];omega⟩
   rcases B.hX_surj 0 (by omega) with ⟨p0,hp0,hfp0⟩
   rcases B.hX_surj 1 (by omega) with ⟨p1,hp1,hfp1⟩
   have hp01 : p0≠p1:=fun h=>by rw [h] at hfp0;omega
   have hP1c : 2≤P1.card:=Finset.one_lt_card.mpr ⟨p0,hp0,p1,hp1,hp01⟩
   rcases B.hZ_surj 0 (by omega) with ⟨q0,hq0,hfq0⟩
   rcases B.hZ_surj 1 (by omega) with ⟨q1,hq1,hfq1⟩
   have hq01 : q0≠q1:=fun h=>by rw [h] at hfq0;omega
   have hP3c : 2≤P3.card:=Finset.one_lt_card.mpr ⟨q0,hq0,q1,hq1,hq01⟩
   rcases hp3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   ·exact ⟨hP1c,hP3c⟩
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (h ▸ hu1))
   ·exact absurd hP2_eq (fun h=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (h ▸ ha1))
   ·exact ⟨hP3c,hP1c⟩
  exact ⟨hM_AXU,hLem9,hC12a,hC12b⟩
 have hA_dom_X : ∀ t∈d.X,G.Adj d.a t:=fun t ht=>by
  rw [d.hX_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2
 have hB_dom_Y : ∀ t∈d.Y,G.Adj d.b t:=fun t ht=>by
  rw [d.hY_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2
 have hC_dom_Z : ∀ t∈d.Z,G.Adj d.c t:=fun t ht=>by
  rw [d.hZ_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2
 have hSecX:=hSector d.A d.B d.C d.U d.Vset d.W d.X d.Y d.Z d.a d.u
  (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _)
  hNx_ABC hUR hVR hWR d.hR_cover hX_sub hY_sub hZ_sub d.hPart_cover hdisj_NxX hdisj_RX hX_ind hY_ind hZ_ind
  hno_xX d.hClaim8_BX d.hClaim8_CX d.hClaim8_VX d.hClaim8_WX d.hClaim8_AY d.hClaim8_AZ d.hClaim8_UY d.hClaim8_UZ
  d.hClaim9_AV d.hClaim9_AW d.hClaim9_BU d.hClaim9_CU d.hClaim8_BZ d.hClaim8_CY d.hClaim8_VZ d.hClaim8_WY
  haA d.huU (by rw [d.hU_def];exact notMem_erase x _) hXne hA_dom_X d.hClaim5_X hM_XYZ
 have hSecY:=hSector d.B d.A d.C d.Vset d.U d.W d.Y d.X d.Z d.b d.v
  (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _)
  (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inl h);exact Or.inl h;exact Or.inr (Or.inr h))
  hVR hUR hWR (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h)))
  hY_sub hX_sub hZ_sub
  (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  hdisj_NxY hdisj_RY hY_ind hX_ind hZ_ind
  hno_xY d.hClaim8_AY d.hClaim8_CY d.hClaim8_UY d.hClaim8_WY d.hClaim8_BX d.hClaim8_BZ d.hClaim8_VX d.hClaim8_VZ
  d.hClaim9_BU d.hClaim9_BW d.hClaim9_AV d.hClaim9_CV d.hClaim8_AZ d.hClaim8_CX d.hClaim8_UZ d.hClaim8_WX
  hbB d.hvV (by rw [d.hV_def];exact notMem_erase x _) hYne hB_dom_Y d.hClaim5_Y (maxSimpleTri_perm3 G hM_XYZ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
 have hSecZ:=hSector d.C d.A d.B d.W d.U d.Vset d.Z d.X d.Y d.c d.w0
  (by rw [d.hC_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _)
  (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr h);exact Or.inl h)
  hWR hUR hVR (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inl h))
  hZ_sub hX_sub hY_sub
  (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h)))
  hdisj_NxZ hdisj_RZ hZ_ind hX_ind hY_ind
  hno_xZ d.hClaim8_AZ d.hClaim8_BZ d.hClaim8_UZ d.hClaim8_VZ d.hClaim8_CX d.hClaim8_CY d.hClaim8_WX d.hClaim8_WY
  d.hClaim9_CU d.hClaim9_CV d.hClaim9_AW d.hClaim9_BW d.hClaim8_AY d.hClaim8_BX d.hClaim8_UY d.hClaim8_VX
  hcC d.hwW (by rw [d.hW_def];exact notMem_erase x _) hZne hC_dom_Z d.hClaim5_Z (maxSimpleTri_cycle G d.Y d.Z d.X (maxSimpleTri_cycle G d.X d.Y d.Z hM_XYZ))
 have hedge_between : ∀ (A1 B1 C1 U1 V1 W1 X1 Y1 Z1 : Finset V) (a1 c1 u1 w1 : V),
   a1∈A1→ c1∈C1→ u1∈U1→ w1∈W1→ X1.Nonempty→ Z1.Nonempty →
   A1⊆d.Nx→ C1⊆d.Nx→ (∀ r∈U1,r∈d.R)→ (∀ r∈W1,r∈d.R) →
   X1⊆S→ Z1⊆S →
   Disjoint d.Nx X1→ Disjoint d.Nx Z1→ Disjoint d.R X1→ Disjoint d.R Z1→ Disjoint X1 Z1 →
   (∀ t∈X1,G.Adj a1 t)→ (∀ t∈X1,G.Adj u1 t) →
   (∀ t∈Z1,G.Adj c1 t)→ (∀ t∈Z1,G.Adj w1 t) →
   G.Adj a1 w1→ G.Adj c1 u1 →
   (∀ s∈S,G.Adj a1 s→ G.Adj u1 s→ s∈X1) →
   (∀ s∈S,G.Adj c1 s→ G.Adj w1 s→ s∈Z1) →
   ∃ t1∈X1,∃ t2∈Z1,G.Adj t1 t2:=by
  intro A1 B1 C1 U1 V1 W1 X1 Y1 Z1 a1 c1 u1 w1 ha1 hc1 hu1 hw1 ⟨x0,hx0⟩ ⟨z0,hz0⟩
   hA1N hC1N hU1R hW1R hX1S hZ1S hNX1 hNZ1 hRX1 hRZ1 hX1Z1 ha1X hu1X hc1Z hw1Z ha1w1 hc1u1 hclAU hclCW
  by_contra hno;push Not at hno
  have ha1c1 : a1≠c1:=fun h=>by
   subst h;exact hMax.1 a1 (hNx_sub (hA1N ha1)) w1 (hR_sub (hW1R w1 hw1)) z0 (hZ1S hz0) ⟨ha1w1,hw1Z z0 hz0,(hc1Z z0 hz0).symm⟩
  have hu1w1 : u1≠w1:=fun h=>by
   subst h;exact hMax.1 c1 (hNx_sub (hC1N hc1)) u1 (hR_sub (hU1R u1 hu1)) z0 (hZ1S hz0) ⟨hc1u1,hw1Z z0 hz0,(hc1Z z0 hz0).symm⟩
  have hneNR : ∀ p∈d.Nx,∀ r∈d.R,p≠r:=fun p hp r hr h=>Finset.disjoint_left.mp hdisj_NxR hp (h ▸ hr)
  let cyc : Fin 6→ V:=![a1,x0,u1,c1,z0,w1]
  have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by
   fin_cases i<;>first | exact hNx_sub (hA1N ha1) | exact hNx_sub (hC1N hc1) | exact hR_sub (hU1R _ hu1) | exact hR_sub (hW1R _ hw1) | exact hX1S hx0 | exact hZ1S hz0
  have hcinj : Function.Injective cyc:=by
   intro i j h;fin_cases i<;>fin_cases j<;>dsimp [cyc] at h ⊢
   all_goals first | rfl | exact absurd h ha1c1 | exact absurd h.symm ha1c1 |
    exact absurd h hu1w1 | exact absurd h.symm hu1w1 |
    exact absurd h (fun e=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (e ▸ hx0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (e ▸ hx0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hNZ1 (hA1N ha1) (e ▸ hz0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNZ1 (hA1N ha1) (e ▸ hz0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hNX1 (hC1N hc1) (e ▸ hx0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNX1 (hC1N hc1) (e ▸ hx0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hNZ1 (hC1N hc1) (e ▸ hz0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNZ1 (hC1N hc1) (e ▸ hz0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hRX1 (hU1R _ hu1) (e ▸ hx0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRX1 (hU1R _ hu1) (e ▸ hx0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hRZ1 (hU1R _ hu1) (e ▸ hz0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRZ1 (hU1R _ hu1) (e ▸ hz0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hRX1 (hW1R _ hw1) (e ▸ hx0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRX1 (hW1R _ hw1) (e ▸ hx0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hRZ1 (hW1R _ hw1) (e ▸ hz0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRZ1 (hW1R _ hw1) (e ▸ hz0)) |
    exact absurd h (fun e=>Finset.disjoint_left.mp hX1Z1 hx0 (e ▸ hz0)) |
    exact absurd h.symm (fun e=>Finset.disjoint_left.mp hX1Z1 hx0 (e ▸ hz0)) |
    exact absurd h (hneNR _ (hA1N ha1) _ (hU1R _ hu1)) | exact absurd h.symm (hneNR _ (hA1N ha1) _ (hU1R _ hu1)) |
    exact absurd h (hneNR _ (hA1N ha1) _ (hW1R _ hw1)) | exact absurd h.symm (hneNR _ (hA1N ha1) _ (hW1R _ hw1)) |
    exact absurd h (hneNR _ (hC1N hc1) _ (hU1R _ hu1)) | exact absurd h.symm (hneNR _ (hC1N hc1) _ (hU1R _ hu1)) |
    exact absurd h (hneNR _ (hC1N hc1) _ (hW1R _ hw1)) | exact absurd h.symm (hneNR _ (hC1N hc1) _ (hW1R _ hw1))
  have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
   fin_cases i
   ·exact ha1X x0 hx0
   ·exact (hu1X x0 hx0).symm
   ·exact hc1u1.symm
   ·exact hc1Z z0 hz0
   ·exact (hw1Z z0 hz0).symm
   ·exact ha1w1.symm
  rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcycS hcinj hcadj with ⟨s,hsS,hdom⟩
  rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
  ·dsimp [cyc] at h0 h2 h4
   exact hno s (hclAU s hsS h0.symm h2.symm) z0 hz0 h4
  ·dsimp [cyc] at h1 h3 h5
   exact hno x0 hx0 s (hclCW s hsS h3.symm h5.symm) h1.symm
 have hedge_XZ : ∃ x0∈d.X,∃ z0∈d.Z,G.Adj x0 z0 :=
  hedge_between d.A d.B d.C d.U d.Vset d.W d.X d.Y d.Z d.a d.c d.u d.w0 haA hcC d.huU d.hwW hXne hZne
   (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _) hUR hWR
   hX_sub hZ_sub hdisj_NxX hdisj_NxZ hdisj_RX hdisj_RZ hdisj_ZX.symm
   hA_dom_X d.hClaim5_X hC_dom_Z d.hClaim5_Z (d.hClaim9_AW d.a haA d.w0 d.hwW) (d.hClaim9_CU d.c hcC d.u d.huU)
   (fun s hsS has hus=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.a d.haNx s h has).elim
    ·exact (d.hR_ind d.u (hUR d.u d.huU) s h hus).elim
    ·exact h
    ·exact (d.hClaim8_AY d.a haA s h has).elim
    ·exact (d.hClaim8_AZ d.a haA s h has).elim)
   (fun s hsS hcs hws=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.c d.hcNx s h hcs).elim
    ·exact (d.hR_ind d.w0 (hWR d.w0 d.hwW) s h hws).elim
    ·exact (d.hClaim8_CX d.c hcC s h hcs).elim
    ·exact (d.hClaim8_CY d.c hcC s h hcs).elim
    ·exact h)
 have hedge_XY : ∃ x0∈d.X,∃ y0∈d.Y,G.Adj x0 y0 :=
  hedge_between d.A d.C d.B d.U d.W d.Vset d.X d.Z d.Y d.a d.b d.u d.v haA hbB d.huU d.hvV hXne hYne
   (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _) hUR hVR
   hX_sub hY_sub hdisj_NxX hdisj_NxY hdisj_RX hdisj_RY hdisj_XY
   hA_dom_X d.hClaim5_X hB_dom_Y d.hClaim5_Y (d.hClaim9_AV d.a haA d.v d.hvV) (d.hClaim9_BU d.b hbB d.u d.huU)
   (fun s hsS has hus=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.a d.haNx s h has).elim
    ·exact (d.hR_ind d.u (hUR d.u d.huU) s h hus).elim
    ·exact h
    ·exact (d.hClaim8_AY d.a haA s h has).elim
    ·exact (d.hClaim8_AZ d.a haA s h has).elim)
   (fun s hsS hbs hvs=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.b d.hbNx s h hbs).elim
    ·exact (d.hR_ind d.v (hVR d.v d.hvV) s h hvs).elim
    ·exact (d.hClaim8_BX d.b hbB s h hbs).elim
    ·exact h
    ·exact (d.hClaim8_BZ d.b hbB s h hbs).elim)
 have hedge_YZ : ∃ y0∈d.Y,∃ z0∈d.Z,G.Adj y0 z0 :=
  hedge_between d.B d.A d.C d.Vset d.U d.W d.Y d.X d.Z d.b d.c d.v d.w0 hbB hcC d.hvV d.hwW hYne hZne
   (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _) hVR hWR
   hY_sub hZ_sub hdisj_NxY hdisj_NxZ hdisj_RY hdisj_RZ hdisj_YZ
   hB_dom_Y d.hClaim5_Y hC_dom_Z d.hClaim5_Z (d.hClaim9_BW d.b hbB d.w0 d.hwW) (d.hClaim9_CV d.c hcC d.v d.hvV)
   (fun s hsS hbs hvs=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.b d.hbNx s h hbs).elim
    ·exact (d.hR_ind d.v (hVR d.v d.hvV) s h hvs).elim
    ·exact (d.hClaim8_BX d.b hbB s h hbs).elim
    ·exact h
    ·exact (d.hClaim8_BZ d.b hbB s h hbs).elim)
   (fun s hsS hcs hws=>by
    rcases d.hPart_cover s hsS with h | h | h | h | h
    ·exact (hNx_ind d.c d.hcNx s h hcs).elim
    ·exact (d.hR_ind d.w0 (hWR d.w0 d.hwW) s h hws).elim
    ·exact (d.hClaim8_CX d.c hcC s h hcs).elim
    ·exact (d.hClaim8_CY d.c hcC s h hcs).elim
    ·exact h)
 rcases maxSimpleTri_blowup_classification G d.X d.Y d.Z hM_XYZ with ⟨P1,P2,P3,p,q,r,hpXYZ,hrq,hqp,hpr,⟨Bxyz⟩⟩
 have hP123_pos : 1≤r:=by
  have hP3ne : P3.Nonempty:=by
   rcases hpXYZ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   all_goals first | exact hXne | exact hYne | exact hZne
  rcases hP3ne with ⟨z,hz⟩;have:=Bxyz.hZ_lt z hz;omega
 have hp_ge2 : 2≤p:=by
  by_contra hlt
  have hp1 : p=1:=by omega
  have hq1 : q=1:=by omega
  have hr1 : r=1:=by omega
  have hno31 : ∀ z∈P3,∀ s∈P1,¬ G.Adj z s:=fun z hz s hs h=>by
   have:=(Bxyz.hZX z hz s hs).mp h;have:=Bxyz.hX_lt s hs;omega
  rcases hpXYZ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  ·rcases hedge_XZ with ⟨x0,hx0,z0,hz0,e⟩;exact hno31 z0 hz0 x0 hx0 e.symm
  ·rcases hedge_XY with ⟨x0,hx0,y0,hy0,e⟩;exact hno31 y0 hy0 x0 hx0 e.symm
  ·rcases hedge_YZ with ⟨y0,hy0,z0,hz0,e⟩;exact hno31 z0 hz0 y0 hy0 e.symm
  ·rcases hedge_XY with ⟨x0,hx0,y0,hy0,e⟩;exact hno31 x0 hx0 y0 hy0 e
  ·rcases hedge_YZ with ⟨y0,hy0,z0,hz0,e⟩;exact hno31 y0 hy0 z0 hz0 e
  ·rcases hedge_XZ with ⟨x0,hx0,z0,hz0,e⟩;exact hno31 x0 hx0 z0 hz0 e
 have hno_part_twins_XYZ : ∀ (A1 B1 C1 U1 V1 W1 X1 Y1 Z1 : Finset V) (a1 b1 c1 u1 v1 w1 : V),
   A1⊆d.Nx→ B1⊆d.Nx→ C1⊆d.Nx →
   (∀ s∈d.Nx,s∈A1∨s∈B1∨s∈C1) →
   Disjoint A1 B1→ Disjoint B1 C1→ Disjoint C1 A1 →
   (∀ t∈U1,t∈d.R)→ (∀ t∈V1,t∈d.R)→ (∀ t∈W1,t∈d.R) →
   (∀ t∈d.R,t=x∨t∈U1∨t∈V1∨t∈W1) →
   X1⊆S→ Y1⊆S→ Z1⊆S →
   (∀ s∈S,s∈d.Nx∨s∈d.R∨s∈X1∨s∈Y1∨s∈Z1) →
   Disjoint d.Nx X1→ Disjoint d.Nx Y1→ Disjoint d.Nx Z1 →
   Disjoint d.R X1→ Disjoint d.R Y1→ Disjoint d.R Z1 →
   Disjoint X1 Y1→ Disjoint Y1 Z1→ Disjoint Z1 X1 →
   (∀ x1∈X1,∀ x2∈X1,¬ G.Adj x1 x2) →
   (∀ y1∈Y1,∀ y2∈Y1,¬ G.Adj y1 y2) →
   (∀ z1∈Z1,∀ z2∈Z1,¬ G.Adj z1 z2) →
   (∀ t∈X1,¬ G.Adj x t)→ (∀ t∈Y1,¬ G.Adj x t)→ (∀ t∈Z1,¬ G.Adj x t) →
   (∀ s∈B1,∀ t∈X1,¬ G.Adj s t)→ (∀ s∈C1,∀ t∈X1,¬ G.Adj s t) →
   (∀ s∈V1,∀ t∈X1,¬ G.Adj s t)→ (∀ s∈W1,∀ t∈X1,¬ G.Adj s t) →
   (∀ s∈A1,∀ t∈Y1,¬ G.Adj s t)→ (∀ s∈C1,∀ t∈Y1,¬ G.Adj s t) →
   (∀ s∈U1,∀ t∈Y1,¬ G.Adj s t)→ (∀ s∈W1,∀ t∈Y1,¬ G.Adj s t) →
   (∀ s∈A1,∀ t∈Z1,¬ G.Adj s t)→ (∀ s∈B1,∀ t∈Z1,¬ G.Adj s t) →
   (∀ s∈U1,∀ t∈Z1,¬ G.Adj s t)→ (∀ s∈V1,∀ t∈Z1,¬ G.Adj s t) →
   (∀ s∈A1,∀ t∈V1,G.Adj s t)→ (∀ s∈A1,∀ t∈W1,G.Adj s t) →
   (∀ s∈B1,∀ t∈U1,G.Adj s t)→ (∀ s∈B1,∀ t∈W1,G.Adj s t) →
   (∀ s∈C1,∀ t∈U1,G.Adj s t)→ (∀ s∈C1,∀ t∈V1,G.Adj s t) →
   a1∈A1→ b1∈B1→ c1∈C1→ u1∈U1→ v1∈V1→ w1∈W1 →
   (∀ t∈X1,G.Adj a1 t)→ (∀ t∈X1,G.Adj u1 t) →
   (∀ t∈Y1,G.Adj b1 t)→ (∀ t∈Y1,G.Adj v1 t) →
   (∀ t∈Z1,G.Adj c1 t)→ (∀ t∈Z1,G.Adj w1 t) →
   (∑ t∈A1,w t)=(∑ t∈X1,w t)→ (∑ t∈B1,w t)=(∑ t∈Y1,w t)→ (∑ t∈C1,w t)=(∑ t∈Z1,w t) →
   (∑ t∈A1,w t)=(∑ t∈U1,w t)+w x / 2 →
   (∑ t∈B1,w t)=(∑ t∈V1,w t)+w x / 2 →
   (∑ t∈C1,w t)=(∑ t∈W1,w t)+w x / 2 →
   MaxSimpleTri G X1 Y1 Z1→ MaxSimpleTri G B1 Y1 V1→ MaxSimpleTri G C1 Z1 W1 →
   A1={a1}→ U1={u1} →
   (¬ ∀ x1∈X1,∀ x2∈X1,(∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)) →
   (∀ z1∈Z1,∀ z2∈Z1,(∀ x'∈X1,G.Adj z1 x'↔G.Adj z2 x')∧(∀ y∈Y1,G.Adj z1 y↔G.Adj z2 y)) →
   ((∀ y1∈Y1,∀ y2∈Y1,(∀ x'∈X1,G.Adj y1 x'↔G.Adj y2 x')∧(∀ z∈Z1,G.Adj y1 z↔G.Adj y2 z)) ∨
    (∀ y1∈Y1,∀ y2∈Y1,(∀ s∈B1,G.Adj y1 s↔G.Adj y2 s)∧(∀ t∈V1,G.Adj y1 t↔G.Adj y2 t))) →
   ((∀ y1∈Y1,∀ y2∈Y1,(∀ s∈B1,G.Adj y1 s↔G.Adj y2 s)∧(∀ t∈V1,G.Adj y1 t↔G.Adj y2 t))→ B1={b1}∧V1={v1}) →
   ((¬ ∀ z1∈Z1,∀ z2∈Z1,(∀ s∈C1,G.Adj z1 s↔G.Adj z2 s)∧(∀ t∈W1,G.Adj z1 t↔G.Adj z2 t))→ 2≤C1.card∧2≤W1.card) →
   (¬ ∀ z1∈Z1,∀ z2∈Z1,(∀ s∈C1,G.Adj z1 s↔G.Adj z2 s)∧(∀ t∈W1,G.Adj z1 t↔G.Adj z2 t)) →
   False:=by
  intro A1 B1 C1 U1 V1 W1 X1 Y1 Z1 a1 b1 c1 u1 v1 w1
   hA1N hB1N hC1N hNcov hAB hBC hCA hU1R hV1R hW1R hRcov
   hX1S hY1S hZ1S hScov hNX1 hNY1 hNZ1 hRX1 hRY1 hRZ1 hX1Y1 hY1Z1 hZ1X1
   hX1i hY1i hZ1i hnxX1 hnxY1 hnxZ1 hBX1 hCX1 hVX1 hWX1 hAY1 hCY1 hUY1 hWY1 hAZ1 hBZ1 hUZ1 hVZ1
   hAV1 hAW1 hBU1 hBW1 hCU1 hCV1 ha1 hb1 hc1 hu1 hv1 hw1 ha1X hu1X hb1Y hv1Y hc1Z hw1Z
   hAX1 hBY1 hCZ1 hAU1 hBV1 hCW1 hM1 hMB1 hMC1 hA1eq hU1eq hX1nt hZ1tw hY1_lem9 hY1_C12a hZ1_C12b hZ1ntCZW
  have hA1S : A1⊆S:=hA1N.trans hNx_sub
  have hB1S : B1⊆S:=hB1N.trans hNx_sub
  have hC1S : C1⊆S:=hC1N.trans hNx_sub
  have hU1S : U1⊆S:=fun s hs=>hR_sub (hU1R s hs)
  have hV1S : V1⊆S:=fun s hs=>hR_sub (hV1R s hs)
  have hW1S : W1⊆S:=fun s hs=>hR_sub (hW1R s hs)
  have hwABC : (∑ s∈A1,w s)+(∑ s∈B1,w s)+(∑ s∈C1,w s)=δ:=by
   have hwNx : (∑ s∈d.Nx,w s)=δ:=by rw [d.hNx,sum_filter,hreg x hxS]
   rw [← hwNx]
   have hpt : ∀ s∈d.Nx,(if s∈A1 then w s else 0)+(if s∈B1 then w s else 0)+(if s∈C1 then w s else 0)=w s:=by
    intro s hs
    rcases hNcov s hs with h | h | h
    ·rw [if_pos h,if_neg (Finset.disjoint_left.mp hAB h),if_neg (Finset.disjoint_right.mp hCA h)];ring
    ·rw [if_neg (Finset.disjoint_right.mp hAB h),if_pos h,if_neg (Finset.disjoint_left.mp hBC h)];ring
    ·rw [if_neg (Finset.disjoint_left.mp hCA h),if_neg (Finset.disjoint_right.mp hBC h),if_pos h];ring
   have hs:=sum_congr rfl hpt
   simp only [sum_add_distrib] at hs
   have hfi : ∀ T⊆d.Nx,(∑ s∈d.Nx,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
   rw [hfi A1 hA1N,hfi B1 hB1N,hfi C1 hC1N] at hs;exact hs
  have hX1_tf : ∀ x1∈X1,∀ x2∈X1,(∀ y∈Y1,G.Adj x1 y↔G.Adj x2 y)→ (∀ z∈Z1,G.Adj x1 z↔G.Adj x2 z)→ x1=x2:=by
   intro x1 hx1 x2 hx2 hYeq hZeq
   refine hTF x1 (hX1S hx1) x2 (hX1S hx2) fun s hsS=>?_
   rcases hScov s hsS with h | h | h | h | h
   ·rcases hNcov s h with hA | hB | hC
    ·rw [hA1eq,mem_singleton] at hA;subst hA
     exact ⟨fun _=>(ha1X x2 hx2).symm,fun _=>(ha1X x1 hx1).symm⟩
    ·exact ⟨fun e=>(hBX1 s hB x1 hx1 e.symm).elim,fun e=>(hBX1 s hB x2 hx2 e.symm).elim⟩
    ·exact ⟨fun e=>(hCX1 s hC x1 hx1 e.symm).elim,fun e=>(hCX1 s hC x2 hx2 e.symm).elim⟩
   ·rcases hRcov s h with rfl | hU | hV | hW
    ·exact ⟨fun e=>(hnxX1 x1 hx1 e.symm).elim,fun e=>(hnxX1 x2 hx2 e.symm).elim⟩
    ·rw [hU1eq,mem_singleton] at hU;subst hU
     exact ⟨fun _=>(hu1X x2 hx2).symm,fun _=>(hu1X x1 hx1).symm⟩
    ·exact ⟨fun e=>(hVX1 s hV x1 hx1 e.symm).elim,fun e=>(hVX1 s hV x2 hx2 e.symm).elim⟩
    ·exact ⟨fun e=>(hWX1 s hW x1 hx1 e.symm).elim,fun e=>(hWX1 s hW x2 hx2 e.symm).elim⟩
   ·exact ⟨fun e=>(hX1i x1 hx1 s h e).elim,fun e=>(hX1i x2 hx2 s h e).elim⟩
   ·exact hYeq s h
   ·exact hZeq s h
  rcases maxSimpleTri_blowup_classification G X1 Y1 Z1 hM1 with ⟨Q1,Q2,Q3,p1,q1,r1,hp1,hr1q1,hq1p1,hp1r1,⟨B1'⟩⟩
  have hX1ne' : X1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈X1,w t)=0:=by rw [h,sum_empty]
   have hpos : 0 < ∑ t∈A1,w t:=lt_of_lt_of_le (hw_pos a1 (hA1S ha1))
    (single_le_sum (fun s hs=>hw_nn s (hA1S hs)) ha1)
   linarith
  have hY1ne' : Y1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈Y1,w t)=0:=by rw [h,sum_empty]
   have hpos : 0 < ∑ t∈B1,w t:=lt_of_lt_of_le (hw_pos b1 (hB1S hb1))
    (single_le_sum (fun s hs=>hw_nn s (hB1S hs)) hb1)
   linarith
  have hZ1ne' : Z1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈Z1,w t)=0:=by rw [h,sum_empty]
   have hpos : 0 < ∑ t∈C1,w t:=lt_of_lt_of_le (hw_pos c1 (hC1S hc1))
    (single_le_sum (fun s hs=>hw_nn s (hC1S hs)) hc1)
   linarith
  have hr1_pos : 1≤r1:=by
   have hQ3ne : Q3.Nonempty:=by
    rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals first | exact hX1ne' | exact hY1ne' | exact hZ1ne'
   rcases hQ3ne with ⟨z,hz⟩;have:=B1'.hZ_lt z hz;omega
  have hparam_lt2_of_tw : ∀ (T1 : Finset V),(T1=Q1∧p1=1)∨(T1=Q2∧q1=1)∨(T1=Q3∧r1=1)→ True:=fun _ _=>trivial
  have hQ1_nt : 2≤p1→ ¬ ∀ s1∈Q1,∀ s2∈Q1,(∀ t∈Q2,G.Adj s1 t↔G.Adj s2 t)∧(∀ t∈Q3,G.Adj s1 t↔G.Adj s2 t):=by
   intro hp2 htw
   rcases B1'.hX_surj 0 (by omega) with ⟨s0,hs0,hf0⟩
   rcases B1'.hX_surj 1 (by omega) with ⟨s1,hs1,hf1⟩
   rcases B1'.hY_surj 0 (by omega) with ⟨t0,ht0,hft0⟩
   have e0 : G.Adj s0 t0:=(B1'.hXY s0 hs0 t0 ht0).mpr (by omega)
   have e1 : ¬ G.Adj s1 t0:=fun h=>by have:=(B1'.hXY s1 hs1 t0 ht0).mp h;omega
   exact e1 ((htw s0 hs0 s1 hs1).1 t0 ht0 |>.mp e0)
  have hQ2_nt : 2≤q1→ ¬ ∀ s1∈Q2,∀ s2∈Q2,(∀ t∈Q1,G.Adj s1 t↔G.Adj s2 t)∧(∀ t∈Q3,G.Adj s1 t↔G.Adj s2 t):=by
   intro hq2 htw
   rcases B1'.hY_surj 0 (by omega) with ⟨s0,hs0,hf0⟩
   rcases B1'.hY_surj 1 (by omega) with ⟨s1,hs1,hf1⟩
   rcases B1'.hZ_surj 0 (by omega) with ⟨t0,ht0,hft0⟩
   have e0 : G.Adj s0 t0:=(B1'.hYZ s0 hs0 t0 ht0).mpr (by omega)
   have e1 : ¬ G.Adj s1 t0:=fun h=>by have:=(B1'.hYZ s1 hs1 t0 ht0).mp h;omega
   exact e1 ((htw s0 hs0 s1 hs1).2 t0 ht0 |>.mp e0)
  have hQ3_nt : 2≤r1→ ¬ ∀ s1∈Q3,∀ s2∈Q3,(∀ t∈Q1,G.Adj s1 t↔G.Adj s2 t)∧(∀ t∈Q2,G.Adj s1 t↔G.Adj s2 t):=by
   intro hr2 htw
   rcases B1'.hZ_surj 0 (by omega) with ⟨s0,hs0,hf0⟩
   rcases B1'.hZ_surj 1 (by omega) with ⟨s1,hs1,hf1⟩
   rcases B1'.hX_surj 1 (by omega) with ⟨t1,ht1,hft1⟩
   have e0 : G.Adj s0 t1:=(B1'.hZX s0 hs0 t1 ht1).mpr (by omega)
   have e1 : ¬ G.Adj s1 t1:=fun h=>by have:=(B1'.hZX s1 hs1 t1 ht1).mp h;omega
   exact e1 ((htw s0 hs0 s1 hs1).1 t1 ht1 |>.mp e0)
  have hr1_eq : r1=1:=by
   by_contra hne
   have hr2 : 2≤r1:=by omega
   rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   ·exact hQ3_nt hr2 hZ1tw
   ·exact hQ2_nt (by omega) hZ1tw
   ·exact hQ3_nt hr2 (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)
   ·exact hQ2_nt (by omega) (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)
   ·exact hQ1_nt (by omega) hZ1tw
   ·exact hQ1_nt (by omega) (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)
  have hp1_eq : p1=2:=by
   by_contra hne
   have hp1_1 : p1=1:=by omega
   have hq1_1 : q1=1:=by omega
   apply hX1nt;intro x1 hx1 x2 hx2
   rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   ·have h1:=B1'.hX_lt x1 hx1;have h2:=B1'.hX_lt x2 hx2
    exact ⟨fun y hy=>by rw [B1'.hXY x1 hx1 y hy,B1'.hXY x2 hx2 y hy];omega,
        fun z hz=>by rw [adj_comm,B1'.hZX z hz x1 hx1,adj_comm,B1'.hZX z hz x2 hx2];omega⟩
   ·have h1:=B1'.hX_lt x1 hx1;have h2:=B1'.hX_lt x2 hx2
    exact ⟨fun y hy=>by rw [adj_comm,B1'.hZX y hy x1 hx1,adj_comm,B1'.hZX y hy x2 hx2];omega,
        fun z hz=>by rw [B1'.hXY x1 hx1 z hz,B1'.hXY x2 hx2 z hz];omega⟩
   ·have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
    exact ⟨fun y hy=>by rw [adj_comm,B1'.hXY y hy x1 hx1,adj_comm,B1'.hXY y hy x2 hx2];omega,
        fun z hz=>by rw [B1'.hYZ x1 hx1 z hz,B1'.hYZ x2 hx2 z hz];omega⟩
   ·have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
    exact ⟨fun y hy=>by rw [B1'.hZX x1 hx1 y hy,B1'.hZX x2 hx2 y hy];omega,
        fun z hz=>by rw [adj_comm,B1'.hYZ z hz x1 hx1,adj_comm,B1'.hYZ z hz x2 hx2];omega⟩
   ·have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
    exact ⟨fun y hy=>by rw [B1'.hYZ x1 hx1 y hy,B1'.hYZ x2 hx2 y hy];omega,
        fun z hz=>by rw [adj_comm,B1'.hXY z hz x1 hx1,adj_comm,B1'.hXY z hz x2 hx2];omega⟩
   ·have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
    exact ⟨fun y hy=>by rw [adj_comm,B1'.hYZ y hy x1 hx1,adj_comm,B1'.hYZ y hy x2 hx2];omega,
        fun z hz=>by rw [B1'.hZX x1 hx1 z hz,B1'.hZX x2 hx2 z hz];omega⟩
  by_cases hY1_BYV : ∀ y1∈Y1,∀ y2∈Y1,(∀ s∈B1,G.Adj y1 s↔G.Adj y2 s)∧(∀ t∈V1,G.Adj y1 t↔G.Adj y2 t)
  ·
   rcases hY1_C12a hY1_BYV with ⟨hB1eq,hV1eq⟩
   have hY1_tf : ∀ y1∈Y1,∀ y2∈Y1,(∀ x'∈X1,G.Adj y1 x'↔G.Adj y2 x')→ (∀ z∈Z1,G.Adj y1 z↔G.Adj y2 z)→ y1=y2:=by
    intro y1 hy1 y2 hy2 hXeq hZeq
    refine hTF y1 (hY1S hy1) y2 (hY1S hy2) fun s hsS=>?_
    rcases hScov s hsS with h | h | h | h | h
    ·rcases hNcov s h with hA | hB | hC
     ·exact ⟨fun e=>(hAY1 s hA y1 hy1 e.symm).elim,fun e=>(hAY1 s hA y2 hy2 e.symm).elim⟩
     ·rw [hB1eq,mem_singleton] at hB;subst hB
      exact ⟨fun _=>(hb1Y y2 hy2).symm,fun _=>(hb1Y y1 hy1).symm⟩
     ·exact ⟨fun e=>(hCY1 s hC y1 hy1 e.symm).elim,fun e=>(hCY1 s hC y2 hy2 e.symm).elim⟩
    ·rcases hRcov s h with rfl | hU | hV | hW
     ·exact ⟨fun e=>(hnxY1 y1 hy1 e.symm).elim,fun e=>(hnxY1 y2 hy2 e.symm).elim⟩
     ·exact ⟨fun e=>(hUY1 s hU y1 hy1 e.symm).elim,fun e=>(hUY1 s hU y2 hy2 e.symm).elim⟩
     ·rw [hV1eq,mem_singleton] at hV;subst hV
      exact ⟨fun _=>(hv1Y y2 hy2).symm,fun _=>(hv1Y y1 hy1).symm⟩
     ·exact ⟨fun e=>(hWY1 s hW y1 hy1 e.symm).elim,fun e=>(hWY1 s hW y2 hy2 e.symm).elim⟩
    ·exact hXeq s h
    ·exact ⟨fun e=>(hY1i y1 hy1 s h e).elim,fun e=>(hY1i y2 hy2 s h e).elim⟩
    ·exact hZeq s h
   have hfi : ∀ T⊆S,(∑ s∈S,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
   have hwa1 : w a1=∑ t∈A1,w t:=by rw [hA1eq,sum_singleton]
   have hwb1 : w b1=∑ t∈B1,w t:=by rw [hB1eq,sum_singleton]
   have hwu1 : w u1=∑ t∈U1,w t:=by rw [hU1eq,sum_singleton]
   have hwv1 : w v1=∑ t∈V1,w t:=by rw [hV1eq,sum_singleton]
   by_cases hq1_eq : q1=2
   ·
    have hex_pair : ∃ x_d∈X1,∃ x_m∈X1,∃ y_d∈Y1,∃ y_m∈Y1,
      (∀ y∈Y1,G.Adj x_d y↔y=y_m)∧(∀ z∈Z1,G.Adj x_d z) ∧
      (∀ x'∈X1,G.Adj y_d x'↔x'=x_m)∧(∀ z∈Z1,G.Adj y_d z):=by
     rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
     ·
      rcases B1'.hX_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
      rcases B1'.hX_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
      rcases B1'.hY_surj 0 (by omega) with ⟨y0,hy0,hfy0⟩
      rcases B1'.hY_surj 1 (by omega) with ⟨y1,hy1,hfy1⟩
      refine ⟨x1,hx1,x0,hx0,y0,hy0,y1,hy1,?_,?_,?_,?_⟩
      ·intro y hy;constructor
       ·intro h;have hle:=(B1'.hXY x1 hx1 y hy).mp h;have hlt:=B1'.hY_lt y hy
        refine hY1_tf y hy y1 hy1 (fun x' hx'=>?_) (fun z hz=>?_)
        ·rw [adj_comm,B1'.hXY x' hx' y hy,adj_comm,B1'.hXY x' hx' y1 hy1];omega
        ·rw [B1'.hYZ y hy z hz,B1'.hYZ y1 hy1 z hz];omega
       ·intro h;subst y;exact (B1'.hXY x1 hx1 y1 hy1).mpr (by omega)
      ·intro z hz;have:=B1'.hZ_lt z hz;exact ((B1'.hZX z hz x1 hx1).mpr (by omega)).symm
      ·intro x' hx';constructor
       ·intro h;have hle:=(B1'.hXY x' hx' y0 hy0).mp h.symm
        refine hX1_tf x' hx' x0 hx0 (fun y hy=>?_) (fun z hz=>?_)
        ·rw [B1'.hXY x' hx' y hy,B1'.hXY x0 hx0 y hy];omega
        ·rw [adj_comm,B1'.hZX z hz x' hx',adj_comm,B1'.hZX z hz x0 hx0];omega
       ·intro h;subst x';exact ((B1'.hXY x0 hx0 y0 hy0).mpr (by omega)).symm
      ·intro z hz;exact (B1'.hYZ y0 hy0 z hz).mpr (by omega)
     ·exact (hQ2_nt (by omega) hZ1tw).elim
     ·
      rcases B1'.hX_surj 0 (by omega) with ⟨y0,hy0,hfy0⟩
      rcases B1'.hX_surj 1 (by omega) with ⟨y1,hy1,hfy1⟩
      rcases B1'.hY_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
      rcases B1'.hY_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
      refine ⟨x0,hx0,x1,hx1,y1,hy1,y0,hy0,?_,?_,?_,?_⟩
      ·intro y hy;constructor
       ·intro h;have hle:=(B1'.hXY y hy x0 hx0).mp h.symm
        refine hY1_tf y hy y0 hy0 (fun x' hx'=>?_) (fun z hz=>?_)
        ·rw [B1'.hXY y hy x' hx',B1'.hXY y0 hy0 x' hx'];omega
        ·rw [adj_comm,B1'.hZX z hz y hy,adj_comm,B1'.hZX z hz y0 hy0];omega
       ·intro h;subst y;exact ((B1'.hXY y0 hy0 x0 hx0).mpr (by omega)).symm
      ·intro z hz;exact (B1'.hYZ x0 hx0 z hz).mpr (by omega)
      ·intro x' hx';constructor
       ·intro h;have hle:=(B1'.hXY y1 hy1 x' hx').mp h;have hlt:=B1'.hY_lt x' hx'
        refine hX1_tf x' hx' x1 hx1 (fun y hy=>?_) (fun z hz=>?_)
        ·rw [adj_comm,B1'.hXY y hy x' hx',adj_comm,B1'.hXY y hy x1 hx1];omega
        ·rw [B1'.hYZ x' hx' z hz,B1'.hYZ x1 hx1 z hz];omega
       ·intro h;subst x';exact (B1'.hXY y1 hy1 x1 hx1).mpr (by omega)
      ·intro z hz;have:=B1'.hZ_lt z hz;exact ((B1'.hZX z hz y1 hy1).mpr (by omega)).symm
     ·exact (hQ2_nt (by omega) (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)).elim
     ·exact (hQ1_nt (by omega) hZ1tw).elim
     ·exact (hQ1_nt (by omega) (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)).elim
    rcases hex_pair with ⟨x_d,hx_d,x_m,hx_m,y_d,hy_d,y_m,hy_m,hx_dY,hx_dZ,hy_dX,hy_dZ⟩
    have hdeg_xd : w a1+w u1+w y_m+(∑ t∈Z1,w t)=δ:=by
     rw [← hreg x_d (hX1S hx_d)]
     have hpt : ∀ s∈S,(if s=a1 then w s else 0)+(if s=u1 then w s else 0) +
       (if s=y_m then w s else 0)+(if s∈Z1 then w s else 0)=(if G.Adj x_d s then w s else 0):=by
      intro s hs
      rcases hScov s hs with h | h | h | h | h
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hNZ1 h
       have hsny : s≠y_m:=fun e=>Finset.disjoint_left.mp hNY1 h (e ▸ hy_m)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hdisj_NxR h (e ▸ hU1R u1 hu1)
       rw [if_neg hsnu,if_neg hsny,if_neg hsnZ]
       rcases hNcov s h with hA | hB | hC
       ·rw [hA1eq,mem_singleton] at hA;subst hA;rw [if_pos rfl,if_pos (ha1X x_d hx_d).symm];ring
       ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hAB (e ▸ ha1) hB
        rw [if_neg hsna,if_neg (fun e=>hBX1 s hB x_d hx_d e.symm)];ring
       ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hCA hC (e ▸ ha1)
        rw [if_neg hsna,if_neg (fun e=>hCX1 s hC x_d hx_d e.symm)];ring
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hRZ1 h
       have hsny : s≠y_m:=fun e=>Finset.disjoint_left.mp hRY1 h (e ▸ hy_m)
       have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hdisj_NxR (hA1N ha1) (e.symm ▸ h)
       rw [if_neg hsna,if_neg hsny,if_neg hsnZ]
       rcases hRcov s h with rfl | hU | hV | hW
       ·have hsnu : s≠u1:=fun e=>hnxX1 x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hnxX1 x_d hx_d e.symm)];ring
       ·rw [hU1eq,mem_singleton] at hU;subst hU;rw [if_pos rfl,if_pos (hu1X x_d hx_d).symm];ring
       ·have hsnu : s≠u1:=fun e=>hVX1 s hV x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hVX1 s hV x_d hx_d e.symm)];ring
       ·have hsnu : s≠u1:=fun e=>hWX1 s hW x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hWX1 s hW x_d hx_d e.symm)];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (e.symm ▸ h)
       have hsny : s≠y_m:=fun e=>Finset.disjoint_left.mp hX1Y1 h (e ▸ hy_m)
       have hsnZ : s∉Z1:=Finset.disjoint_right.mp hZ1X1 h
       rw [if_neg hsna,if_neg hsnu,if_neg hsny,if_neg hsnZ,if_neg (hX1i x_d hx_d s h)];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNY1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRY1 (hU1R u1 hu1) (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_left.mp hY1Z1 h
       rw [if_neg hsna,if_neg hsnu,if_neg hsnZ];by_cases hsy : s=y_m
       ·rw [if_pos hsy,if_pos ((hx_dY s h).mpr hsy)];ring
       ·rw [if_neg hsy,if_neg (fun e=>hsy ((hx_dY s h).mp e))];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNZ1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRZ1 (hU1R u1 hu1) (e.symm ▸ h)
       have hsny : s≠y_m:=fun e=>Finset.disjoint_left.mp hY1Z1 hy_m (e.symm ▸ h)
       rw [if_neg hsna,if_neg hsnu,if_neg hsny,if_pos h,if_pos (hx_dZ s h)];ring
     have hs:=sum_congr rfl hpt
     simp only [sum_add_distrib,sum_ite_eq',hA1S ha1,hU1S hu1,hY1S hy_m,↓reduceIte] at hs
     rw [hfi Z1 hZ1S] at hs;exact hs
    have hdeg_yd : w b1+w v1+w x_m+(∑ t∈Z1,w t)=δ:=by
     rw [← hreg y_d (hY1S hy_d)]
     have hpt : ∀ s∈S,(if s=b1 then w s else 0)+(if s=v1 then w s else 0) +
       (if s=x_m then w s else 0)+(if s∈Z1 then w s else 0)=(if G.Adj y_d s then w s else 0):=by
      intro s hs
      rcases hScov s hs with h | h | h | h | h
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hNZ1 h
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hNX1 h (e ▸ hx_m)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hdisj_NxR h (e ▸ hV1R v1 hv1)
       rw [if_neg hsnv,if_neg hsnx,if_neg hsnZ]
       rcases hNcov s h with hA | hB | hC
       ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hAB hA (e ▸ hb1)
        rw [if_neg hsnb,if_neg (fun e=>hAY1 s hA y_d hy_d e.symm)];ring
       ·rw [hB1eq,mem_singleton] at hB;subst hB;rw [if_pos rfl,if_pos (hb1Y y_d hy_d).symm];ring
       ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hBC (e ▸ hb1) hC
        rw [if_neg hsnb,if_neg (fun e=>hCY1 s hC y_d hy_d e.symm)];ring
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hRZ1 h
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hRX1 h (e ▸ hx_m)
       have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hdisj_NxR (hB1N hb1) (e.symm ▸ h)
       rw [if_neg hsnb,if_neg hsnx,if_neg hsnZ]
       rcases hRcov s h with rfl | hU | hV | hW
       ·have hsnv : s≠v1:=fun e=>hnxY1 y_d hy_d (e ▸ hv1Y y_d hy_d)
        rw [if_neg hsnv,if_neg (fun e=>hnxY1 y_d hy_d e.symm)];ring
       ·have hsnv : s≠v1:=fun e=>hUY1 s hU y_d hy_d (e ▸ hv1Y y_d hy_d)
        rw [if_neg hsnv,if_neg (fun e=>hUY1 s hU y_d hy_d e.symm)];ring
       ·rw [hV1eq,mem_singleton] at hV;subst hV;rw [if_pos rfl,if_pos (hv1Y y_d hy_d).symm];ring
       ·have hsnv : s≠v1:=fun e=>hWY1 s hW y_d hy_d (e ▸ hv1Y y_d hy_d)
        rw [if_neg hsnv,if_neg (fun e=>hWY1 s hW y_d hy_d e.symm)];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNX1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRX1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_right.mp hZ1X1 h
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnZ];by_cases hsx : s=x_m
       ·rw [if_pos hsx,if_pos ((hy_dX s h).mpr hsx)];ring
       ·rw [if_neg hsx,if_neg (fun e=>hsx ((hy_dX s h).mp e))];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNY1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRY1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hX1Y1 hx_m (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_left.mp hY1Z1 h
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnx,if_neg hsnZ,if_neg (hY1i y_d hy_d s h)];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNZ1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRZ1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hZ1X1 h (e ▸ hx_m)
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnx,if_pos h,if_pos (hy_dZ s h)];ring
     have hs:=sum_congr rfl hpt
     simp only [sum_add_distrib,sum_ite_eq',hB1S hb1,hV1S hv1,hX1S hx_m,↓reduceIte] at hs
     rw [hfi Z1 hZ1S] at hs;exact hs
    linarith [hw_pos x hxS,hx_min x_m (hX1S hx_m),hx_min y_m (hY1S hy_m),hwa1,hwb1,hwu1,hwv1,hAU1,hBV1,hCZ1,hwABC]
   ·
    have hq1_1 : q1=1:=by omega
    have hex_g2p : ∃ x_d∈X1,∃ x_m∈X1,∃ y0∈Y1,
      Y1={y0}∧(∀ y∈Y1,¬ G.Adj x_d y)∧(∀ z∈Z1,G.Adj x_d z) ∧
      (∀ x'∈X1,G.Adj y0 x'↔x'=x_m)∧(∀ z∈Z1,G.Adj y0 z) ∧
      (∀ z∈Z1,¬ G.Adj x_m z):=by
     rcases hp1 with ⟨hQ1,hQ2,hQ3⟩ | ⟨hQ1,hQ2,hQ3⟩ | ⟨hQ1,hQ2,hQ3⟩ | ⟨hQ1,hQ2,hQ3⟩ | ⟨hQ1,hQ2,hQ3⟩ | ⟨hQ1,hQ2,hQ3⟩
     ·
      subst Q1;subst Q2;subst Q3
      rcases B1'.hX_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
      rcases B1'.hX_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
      rcases B1'.hY_surj 0 (by omega) with ⟨y0,hy0,hfy0⟩
      have hYeq : Y1={y0}:=by
       ext y;simp only [mem_singleton]
       refine ⟨fun hy=>hY1_tf y hy y0 hy0 (fun x' hx'=>?_) (fun z hz=>?_),fun h=>h ▸ hy0⟩
       ·rw [adj_comm,B1'.hXY x' hx' y hy,adj_comm,B1'.hXY x' hx' y0 hy0]
        have:=B1'.hY_lt y hy;omega
       ·rw [B1'.hYZ y hy z hz,B1'.hYZ y0 hy0 z hz];have:=B1'.hY_lt y hy;omega
      refine ⟨x1,hx1,x0,hx0,y0,hy0,hYeq,?_,?_,?_,?_,?_⟩
      ·intro y hy h;have:=(B1'.hXY x1 hx1 y hy).mp h;have:=B1'.hY_lt y hy;omega
      ·intro z hz;have:=B1'.hZ_lt z hz;exact ((B1'.hZX z hz x1 hx1).mpr (by omega)).symm
      ·intro x' hx';constructor
       ·intro h;have hle:=(B1'.hXY x' hx' y0 hy0).mp h.symm
        refine hX1_tf x' hx' x0 hx0 (fun y hy=>?_) (fun z hz=>?_)
        ·rw [B1'.hXY x' hx' y hy,B1'.hXY x0 hx0 y hy];omega
        ·rw [adj_comm,B1'.hZX z hz x' hx',adj_comm,B1'.hZX z hz x0 hx0];omega
       ·intro h;subst x';exact ((B1'.hXY x0 hx0 y0 hy0).mpr (by omega)).symm
      ·intro z hz;exact (B1'.hYZ y0 hy0 z hz).mpr (by omega)
      ·intro z hz h;have:=(B1'.hZX z hz x0 hx0).mp h.symm;omega
     ·
      subst Q1;subst Q2;subst Q3
      rcases B1'.hX_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
      rcases B1'.hX_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
      rcases B1'.hZ_surj 0 (by omega) with ⟨y0,hy0,hfy0⟩
      have hYeq : Y1={y0}:=by
       ext y;simp only [mem_singleton]
       refine ⟨fun hy=>hY1_tf y hy y0 hy0 (fun x' hx'=>?_) (fun z hz=>?_),fun h=>h ▸ hy0⟩
       ·rw [B1'.hZX y hy x' hx',B1'.hZX y0 hy0 x' hx'];have:=B1'.hZ_lt y hy;omega
       ·rw [adj_comm,B1'.hYZ z hz y hy,adj_comm,B1'.hYZ z hz y0 hy0]
        have:=B1'.hZ_lt y hy;omega
      refine ⟨x0,hx0,x1,hx1,y0,hy0,hYeq,?_,?_,?_,?_,?_⟩
      ·intro y hy h;have:=(B1'.hZX y hy x0 hx0).mp h.symm;omega
      ·intro z hz;exact (B1'.hXY x0 hx0 z hz).mpr (by omega)
      ·intro x' hx';constructor
       ·intro h;have hlt:=(B1'.hZX y0 hy0 x' hx').mp h;have h2:=B1'.hX_lt x' hx'
        refine hX1_tf x' hx' x1 hx1 (fun y hy=>?_) (fun z hz=>?_)
        ·rw [adj_comm,B1'.hZX y hy x' hx',adj_comm,B1'.hZX y hy x1 hx1];omega
        ·rw [B1'.hXY x' hx' z hz,B1'.hXY x1 hx1 z hz];omega
       ·intro h;subst x';exact (B1'.hZX y0 hy0 x1 hx1).mpr (by omega)
      ·intro z hz;have:=B1'.hY_lt z hz;exact ((B1'.hYZ z hz y0 hy0).mpr (by omega)).symm
      ·intro z hz h;have:=(B1'.hXY x1 hx1 z hz).mp h;have:=B1'.hY_lt z hz;omega
     ·subst Q1;subst Q2;subst Q3;exfalso;apply hX1nt;intro x1 hx1 x2 hx2
      have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
      exact ⟨fun y hy=>by rw [adj_comm,B1'.hXY y hy x1 hx1,adj_comm,B1'.hXY y hy x2 hx2];omega,
          fun z hz=>by rw [B1'.hYZ x1 hx1 z hz,B1'.hYZ x2 hx2 z hz];omega⟩
     ·subst Q1;subst Q2;subst Q3;exfalso;apply hX1nt;intro x1 hx1 x2 hx2
      have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
      exact ⟨fun y hy=>by rw [B1'.hZX x1 hx1 y hy,B1'.hZX x2 hx2 y hy];omega,
          fun z hz=>by rw [adj_comm,B1'.hYZ z hz x1 hx1,adj_comm,B1'.hYZ z hz x2 hx2];omega⟩
     ·subst Q1;subst Q2;subst Q3;exfalso;apply hX1nt;intro x1 hx1 x2 hx2
      have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
      exact ⟨fun y hy=>by rw [B1'.hYZ x1 hx1 y hy,B1'.hYZ x2 hx2 y hy];omega,
          fun z hz=>by rw [adj_comm,B1'.hXY z hz x1 hx1,adj_comm,B1'.hXY z hz x2 hx2];omega⟩
     ·subst Q1;subst Q2;subst Q3;exfalso;apply hX1nt;intro x1 hx1 x2 hx2
      have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
      exact ⟨fun y hy=>by rw [adj_comm,B1'.hYZ y hy x1 hx1,adj_comm,B1'.hYZ y hy x2 hx2];omega,
          fun z hz=>by rw [B1'.hZX x1 hx1 z hz,B1'.hZX x2 hx2 z hz];omega⟩
    rcases hex_g2p with ⟨x_d,hx_d,x_m,hx_m,y0,hy0,hYeq,hx_dY,hx_dZ,hy0X,hy0Z,hx_mZ⟩
    have hdeg_xd : w a1+w u1+(∑ t∈Z1,w t)=δ:=by
     rw [← hreg x_d (hX1S hx_d)]
     have hpt : ∀ s∈S,(if s=a1 then w s else 0)+(if s=u1 then w s else 0) +
       (if s∈Z1 then w s else 0)=(if G.Adj x_d s then w s else 0):=by
      intro s hs
      rcases hScov s hs with h | h | h | h | h
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hNZ1 h
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hdisj_NxR h (e ▸ hU1R u1 hu1)
       rw [if_neg hsnu,if_neg hsnZ]
       rcases hNcov s h with hA | hB | hC
       ·rw [hA1eq,mem_singleton] at hA;subst hA;rw [if_pos rfl,if_pos (ha1X x_d hx_d).symm];ring
       ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hAB (e ▸ ha1) hB
        rw [if_neg hsna,if_neg (fun e=>hBX1 s hB x_d hx_d e.symm)];ring
       ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hCA hC (e ▸ ha1)
        rw [if_neg hsna,if_neg (fun e=>hCX1 s hC x_d hx_d e.symm)];ring
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hRZ1 h
       have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hdisj_NxR (hA1N ha1) (e.symm ▸ h)
       rw [if_neg hsna,if_neg hsnZ]
       rcases hRcov s h with rfl | hU | hV | hW
       ·have hsnu : s≠u1:=fun e=>hnxX1 x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hnxX1 x_d hx_d e.symm)];ring
       ·rw [hU1eq,mem_singleton] at hU;subst hU;rw [if_pos rfl,if_pos (hu1X x_d hx_d).symm];ring
       ·have hsnu : s≠u1:=fun e=>hVX1 s hV x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hVX1 s hV x_d hx_d e.symm)];ring
       ·have hsnu : s≠u1:=fun e=>hWX1 s hW x_d hx_d (e ▸ hu1X x_d hx_d)
        rw [if_neg hsnu,if_neg (fun e=>hWX1 s hW x_d hx_d e.symm)];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNX1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRX1 (hU1R u1 hu1) (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_right.mp hZ1X1 h
       rw [if_neg hsna,if_neg hsnu,if_neg hsnZ,if_neg (hX1i x_d hx_d s h)];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNY1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRY1 (hU1R u1 hu1) (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_left.mp hY1Z1 h
       rw [if_neg hsna,if_neg hsnu,if_neg hsnZ,if_neg (hx_dY s h)];ring
      ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNZ1 (hA1N ha1) (e.symm ▸ h)
       have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRZ1 (hU1R u1 hu1) (e.symm ▸ h)
       rw [if_neg hsna,if_neg hsnu,if_pos h,if_pos (hx_dZ s h)];ring
     have hs:=sum_congr rfl hpt
     simp only [sum_add_distrib,sum_ite_eq',hA1S ha1,hU1S hu1,↓reduceIte] at hs
     rw [hfi Z1 hZ1S] at hs;exact hs
    have hdeg_y0 : w b1+w v1+w x_m+(∑ t∈Z1,w t)=δ:=by
     rw [← hreg y0 (hY1S hy0)]
     have hpt : ∀ s∈S,(if s=b1 then w s else 0)+(if s=v1 then w s else 0) +
       (if s=x_m then w s else 0)+(if s∈Z1 then w s else 0)=(if G.Adj y0 s then w s else 0):=by
      intro s hs
      rcases hScov s hs with h | h | h | h | h
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hNZ1 h
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hNX1 h (e ▸ hx_m)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hdisj_NxR h (e ▸ hV1R v1 hv1)
       rw [if_neg hsnv,if_neg hsnx,if_neg hsnZ]
       rcases hNcov s h with hA | hB | hC
       ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hAB hA (e ▸ hb1)
        rw [if_neg hsnb,if_neg (fun e=>hAY1 s hA y0 hy0 e.symm)];ring
       ·rw [hB1eq,mem_singleton] at hB;subst hB;rw [if_pos rfl,if_pos (hb1Y y0 hy0).symm];ring
       ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hBC (e ▸ hb1) hC
        rw [if_neg hsnb,if_neg (fun e=>hCY1 s hC y0 hy0 e.symm)];ring
      ·have hsnZ : s∉Z1:=Finset.disjoint_left.mp hRZ1 h
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hRX1 h (e ▸ hx_m)
       have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hdisj_NxR (hB1N hb1) (e.symm ▸ h)
       rw [if_neg hsnb,if_neg hsnx,if_neg hsnZ]
       rcases hRcov s h with rfl | hU | hV | hW
       ·have hsnv : s≠v1:=fun e=>hnxY1 y0 hy0 (e ▸ hv1Y y0 hy0)
        rw [if_neg hsnv,if_neg (fun e=>hnxY1 y0 hy0 e.symm)];ring
       ·have hsnv : s≠v1:=fun e=>hUY1 s hU y0 hy0 (e ▸ hv1Y y0 hy0)
        rw [if_neg hsnv,if_neg (fun e=>hUY1 s hU y0 hy0 e.symm)];ring
       ·rw [hV1eq,mem_singleton] at hV;subst hV;rw [if_pos rfl,if_pos (hv1Y y0 hy0).symm];ring
       ·have hsnv : s≠v1:=fun e=>hWY1 s hW y0 hy0 (e ▸ hv1Y y0 hy0)
        rw [if_neg hsnv,if_neg (fun e=>hWY1 s hW y0 hy0 e.symm)];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNX1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRX1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_right.mp hZ1X1 h
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnZ];by_cases hsx : s=x_m
       ·rw [if_pos hsx,if_pos ((hy0X s h).mpr hsx)];ring
       ·rw [if_neg hsx,if_neg (fun e=>hsx ((hy0X s h).mp e))];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNY1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRY1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hX1Y1 hx_m (e.symm ▸ h)
       have hsnZ : s∉Z1:=Finset.disjoint_left.mp hY1Z1 h
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnx,if_neg hsnZ,if_neg (hY1i y0 hy0 s h)];ring
      ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNZ1 (hB1N hb1) (e.symm ▸ h)
       have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRZ1 (hV1R v1 hv1) (e.symm ▸ h)
       have hsnx : s≠x_m:=fun e=>Finset.disjoint_left.mp hZ1X1 h (e ▸ hx_m)
       rw [if_neg hsnb,if_neg hsnv,if_neg hsnx,if_pos h,if_pos (hy0Z s h)];ring
     have hs:=sum_congr rfl hpt
     simp only [sum_add_distrib,sum_ite_eq',hB1S hb1,hV1S hv1,hX1S hx_m,↓reduceIte] at hs
     rw [hfi Z1 hZ1S] at hs;exact hs
    have hwxm : w x_m=w x:=by linarith [hwa1,hwb1,hwu1,hwv1,hAU1,hBV1,hCZ1,hwABC]
    have hxm_sub : S.filter (G.Adj x_m)⊆{a1,u1,y0}:=by
     intro s hs
     rcases mem_filter.mp hs with ⟨hsS,hxm_s⟩
     simp only [mem_insert,mem_singleton]
     rcases hScov s hsS with h | h | h | h | h
     ·rcases hNcov s h with hA | hB | hC
      ·left;rw [hA1eq,mem_singleton] at hA;exact hA
      ·exact (hBX1 s hB x_m hx_m hxm_s.symm).elim
      ·exact (hCX1 s hC x_m hx_m hxm_s.symm).elim
     ·rcases hRcov s h with rfl | hU | hV | hW
      ·exact (hnxX1 x_m hx_m hxm_s.symm).elim
      ·right;left;rw [hU1eq,mem_singleton] at hU;exact hU
      ·exact (hVX1 s hV x_m hx_m hxm_s.symm).elim
      ·exact (hWX1 s hW x_m hx_m hxm_s.symm).elim
     ·exact (hX1i x_m hx_m s h hxm_s).elim
     ·right;right;rw [hYeq,mem_singleton] at h;exact h
     ·exact (hx_mZ s h hxm_s).elim
    have hdeg_xm_le3 : (S.filter (G.Adj x_m)).card≤3 :=
     (card_le_card hxm_sub).trans (Finset.card_le_three)
    have hC1_ge2 : 2≤C1.card:=(hZ1_C12b hZ1ntCZW).1
    have hNx_card : 4≤(S.filter (G.Adj x)).card:=by
     rw [← d.hNx]
     have hsub : A1 ∪ (B1 ∪ C1)⊆d.Nx:=Finset.union_subset hA1N (Finset.union_subset hB1N hC1N)
     have hdisj1 : Disjoint A1 (B1 ∪ C1):=disjoint_union_right.mpr ⟨hAB,hCA.symm⟩
     have hc_eq : (A1 ∪ (B1 ∪ C1)).card=A1.card+B1.card+C1.card:=by
      rw [card_union_of_disjoint hdisj1,card_union_of_disjoint hBC];omega
     have hA1c : A1.card=1:=by rw [hA1eq,Finset.card_singleton]
     have hB1c : B1.card=1:=by rw [hB1eq,Finset.card_singleton]
     linarith [card_le_card hsub]
    have hmin_d:=hx_deg_min x_m (hX1S hx_m) hwxm
    omega
  ·
   have hY1tw : ∀ y1∈Y1,∀ y2∈Y1,(∀ x'∈X1,G.Adj y1 x'↔G.Adj y2 x')∧(∀ z∈Z1,G.Adj y1 z↔G.Adj y2 z) :=
    hY1_lem9.resolve_right hY1_BYV
   have hq1_1 : q1=1:=by
    by_contra hne
    have hq2 : 2≤q1:=by omega
    rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·exact hQ2_nt hq2 hY1tw
    ·exact hQ2_nt hq2 hZ1tw
    ·exact hQ1_nt (by omega) hY1tw
    ·exact hQ1_nt (by omega) (fun y1 h1 y2 h2=>⟨(hY1tw y1 h1 y2 h2).2,(hY1tw y1 h1 y2 h2).1⟩)
    ·exact hQ1_nt (by omega) hZ1tw
    ·exact hQ1_nt (by omega) (fun z1 h1 z2 h2=>⟨(hZ1tw z1 h1 z2 h2).2,(hZ1tw z1 h1 z2 h2).1⟩)
   have hex_X12 : ∃ x1∈X1,∃ x2∈X1,x1≠x2∧X1={x1,x2} ∧
     (∀ z∈Z1,G.Adj x1 z)∧(∀ y∈Y1,¬ G.Adj x1 y) ∧
     (∀ y∈Y1,G.Adj x2 y)∧(∀ z∈Z1,¬ G.Adj x2 z) ∧
     (∀ y∈Y1,∀ z∈Z1,G.Adj y z):=by
    rcases hp1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·rcases B1'.hX_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
     rcases B1'.hX_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
     refine ⟨x1,hx1,x0,hx0,fun h=>by rw [h] at hfx1;omega,?_,
      fun z hz=>((B1'.hZX z hz x1 hx1).mpr (by have:=B1'.hZ_lt z hz;omega)).symm,
      fun y hy h=>by have:=(B1'.hXY x1 hx1 y hy).mp h;have:=B1'.hY_lt y hy;omega,
      fun y hy=>(B1'.hXY x0 hx0 y hy).mpr (by omega),
      fun z hz h=>by have:=(B1'.hZX z hz x0 hx0).mp h.symm;omega,
      fun y hy z hz=>(B1'.hYZ y hy z hz).mpr (by have:=B1'.hY_lt y hy;omega)⟩
     ext s;simp only [mem_insert,mem_singleton]
     refine ⟨fun hs=>?_,fun h=>by rcases h with rfl | rfl<;>assumption⟩
     have hlt:=B1'.hX_lt s hs
     by_cases h0 : B1'.φX s=0
     ·right;exact hX1_tf s hs x0 hx0 (fun y hy=>by rw [B1'.hXY s hs y hy,B1'.hXY x0 hx0 y hy];omega)
       (fun z hz=>by rw [adj_comm,B1'.hZX z hz s hs,adj_comm,B1'.hZX z hz x0 hx0];omega)
     ·left;exact hX1_tf s hs x1 hx1 (fun y hy=>by rw [B1'.hXY s hs y hy,B1'.hXY x1 hx1 y hy];omega)
       (fun z hz=>by rw [adj_comm,B1'.hZX z hz s hs,adj_comm,B1'.hZX z hz x1 hx1];omega)
    ·rcases B1'.hX_surj 0 (by omega) with ⟨x0,hx0,hfx0⟩
     rcases B1'.hX_surj 1 (by omega) with ⟨x1,hx1,hfx1⟩
     refine ⟨x0,hx0,x1,hx1,fun h=>by rw [h] at hfx0;omega,?_,
      fun z hz=>(B1'.hXY x0 hx0 z hz).mpr (by omega),
      fun y hy h=>by have:=(B1'.hZX y hy x0 hx0).mp h.symm;omega,
      fun y hy=>((B1'.hZX y hy x1 hx1).mpr (by have:=B1'.hZ_lt y hy;omega)).symm,
      fun z hz h=>by have:=(B1'.hXY x1 hx1 z hz).mp h;have:=B1'.hY_lt z hz;omega,
      fun y hy z hz=>((B1'.hYZ z hz y hy).mpr (by have:=B1'.hY_lt z hz;omega)).symm⟩
     ext s;simp only [mem_insert,mem_singleton]
     refine ⟨fun hs=>?_,fun h=>by rcases h with rfl | rfl<;>assumption⟩
     have hlt:=B1'.hX_lt s hs
     by_cases h0 : B1'.φX s=0
     ·left;exact hX1_tf s hs x0 hx0 (fun y hy=>by rw [adj_comm,B1'.hZX y hy s hs,adj_comm,B1'.hZX y hy x0 hx0];omega)
       (fun z hz=>by rw [B1'.hXY s hs z hz,B1'.hXY x0 hx0 z hz];omega)
     ·right;exact hX1_tf s hs x1 hx1 (fun y hy=>by rw [adj_comm,B1'.hZX y hy s hs,adj_comm,B1'.hZX y hy x1 hx1];omega)
       (fun z hz=>by rw [B1'.hXY s hs z hz,B1'.hXY x1 hx1 z hz];omega)
    ·exfalso;apply hX1nt;intro x1 hx1 x2 hx2
     have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
     exact ⟨fun y hy=>by rw [adj_comm,B1'.hXY y hy x1 hx1,adj_comm,B1'.hXY y hy x2 hx2];omega,
         fun z hz=>by rw [B1'.hYZ x1 hx1 z hz,B1'.hYZ x2 hx2 z hz];omega⟩
    ·exfalso;apply hX1nt;intro x1 hx1 x2 hx2
     have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
     exact ⟨fun y hy=>by rw [B1'.hZX x1 hx1 y hy,B1'.hZX x2 hx2 y hy];omega,
         fun z hz=>by rw [adj_comm,B1'.hYZ z hz x1 hx1,adj_comm,B1'.hYZ z hz x2 hx2];omega⟩
    ·exfalso;apply hX1nt;intro x1 hx1 x2 hx2
     have h1:=B1'.hY_lt x1 hx1;have h2:=B1'.hY_lt x2 hx2
     exact ⟨fun y hy=>by rw [B1'.hYZ x1 hx1 y hy,B1'.hYZ x2 hx2 y hy];omega,
         fun z hz=>by rw [adj_comm,B1'.hXY z hz x1 hx1,adj_comm,B1'.hXY z hz x2 hx2];omega⟩
    ·exfalso;apply hX1nt;intro x1 hx1 x2 hx2
     have h1:=B1'.hZ_lt x1 hx1;have h2:=B1'.hZ_lt x2 hx2
     exact ⟨fun y hy=>by rw [adj_comm,B1'.hYZ y hy x1 hx1,adj_comm,B1'.hYZ y hy x2 hx2];omega,
         fun z hz=>by rw [B1'.hZX x1 hx1 z hz,B1'.hZX x2 hx2 z hz];omega⟩
   rcases hex_X12 with ⟨x1,hx1,x2,hx2,hx12,hX1_eq,hx1Z,hx1nY,hx2Y,hx2nZ,hYZall⟩
   have hY1_nt_ex : ∃ y1∈Y1,∃ y2∈Y1,∃ b0∈B1,∃ v0∈V1,
     G.Adj y1 b0∧G.Adj b0 v0∧G.Adj v0 y2∧y1≠y2:=by
    simp only [Classical.not_forall,Classical.not_imp] at hY1_BYV
    rcases hY1_BYV with ⟨y1,hy1,y2,hy2,hnt⟩
    have hnt' : ¬ ((∀ t∈V1,G.Adj y1 t↔G.Adj y2 t)∧(∀ s∈B1,G.Adj y1 s↔G.Adj y2 s)) :=
     fun h=>hnt ⟨h.2,h.1⟩
    rcases non_twin_path3 G Y1 V1 B1 (maxSimpleTri_cycle G B1 Y1 V1 hMB1) hy1 hy2 hnt' with ⟨v0,hv0,b0,hb0,hP⟩
    have hy12 : y1≠y2:=fun h=>by subst h;exact hnt' ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩
    rcases hP with ⟨e1,e2,e3,_,_⟩ | ⟨e1,e2,e3,_,_⟩
    ·exact ⟨y2,hy2,y1,hy1,b0,hb0,v0,hv0,e3.symm,e2.symm,e1.symm,hy12.symm⟩
    ·exact ⟨y1,hy1,y2,hy2,b0,hb0,v0,hv0,e3.symm,e2.symm,e1.symm,hy12⟩
   have hZ1_nt_ex : ∃ z1∈Z1,∃ z2∈Z1,∃ c0∈C1,∃ w0'∈W1,
     G.Adj z1 c0∧G.Adj c0 w0'∧G.Adj w0' z2∧z1≠z2:=by
    simp only [Classical.not_forall,Classical.not_imp] at hZ1ntCZW
    rcases hZ1ntCZW with ⟨z1,hz1,z2,hz2,hnt⟩
    have hnt' : ¬ ((∀ t∈W1,G.Adj z1 t↔G.Adj z2 t)∧(∀ s∈C1,G.Adj z1 s↔G.Adj z2 s)) :=
     fun h=>hnt ⟨h.2,h.1⟩
    rcases non_twin_path3 G Z1 W1 C1 (maxSimpleTri_cycle G C1 Z1 W1 hMC1) hz1 hz2 hnt' with ⟨w0',hw0',c0,hc0,hP⟩
    have hz12 : z1≠z2:=fun h=>by subst h;exact hnt' ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩
    rcases hP with ⟨e1,e2,e3,_,_⟩ | ⟨e1,e2,e3,_,_⟩
    ·exact ⟨z2,hz2,z1,hz1,c0,hc0,w0',hw0',e3.symm,e2.symm,e1.symm,hz12.symm⟩
    ·exact ⟨z1,hz1,z2,hz2,c0,hc0,w0',hw0',e3.symm,e2.symm,e1.symm,hz12⟩
   rcases hY1_nt_ex with ⟨y1,hy1,y2,hy2,b0,hb0,v0,hv0,ey1,ebv,evy2,hy12⟩
   rcases hZ1_nt_ex with ⟨z1,hz1,z2,hz2,c0,hc0,w0',hw0',ez1,ecw,ewz2,hz12⟩
   have hxR : x∈d.R:=by
    have ha' : d.a∈S.filter (G.Adj x):=d.hNx ▸ d.haNx
    have hb' : d.b∈S.filter (G.Adj x):=d.hNx ▸ d.hbNx
    rw [d.hR_def]
    exact mem_filter.mpr ⟨hxS,Or.inl ⟨(mem_filter.mp ha').2.symm,(mem_filter.mp hb').2.symm⟩⟩
   have hpt10 : ∀ s∈S,
     (if G.Adj x1 s then w s else 0)+(if G.Adj x2 s then w s else 0) +
     (if G.Adj y1 s then w s else 0)+(if G.Adj y2 s then w s else 0) +
     (if G.Adj z1 s then w s else 0)+(if G.Adj z2 s then w s else 0) +
     (if G.Adj b0 s then w s else 0)+(if G.Adj v0 s then w s else 0) +
     (if G.Adj c0 s then w s else 0)+(if G.Adj w0' s then w s else 0) ≤
     3*w s+(if s∈A1 then w s else 0)+(if s∈U1 then w s else 0) +
     (if s∈Y1 then w s else 0)+(if s∈Z1 then w s else 0) -
     (if s∈X1 then w s else 0) - (if s=x then w s else 0):=by
    intro s hs
    have hws:=hw_nn s hs
    rcases hScov s hs with h | h | h | h | h
    ·have hsnU : s∉U1:=fun h'=>Finset.disjoint_left.mp hdisj_NxR h (hU1R s h')
     have hsnX : s∉X1:=Finset.disjoint_left.mp hNX1 h
     have hsnY : s∉Y1:=Finset.disjoint_left.mp hNY1 h
     have hsnZ : s∉Z1:=Finset.disjoint_left.mp hNZ1 h
     have hsnx : s≠x:=fun e=>by subst s;rw [d.hNx] at h;exact G.loopless.irrefl x (mem_filter.mp h).2
     have hnb0 : ¬ G.Adj b0 s:=hNx_ind b0 (hB1N hb0) s h
     have hnc0 : ¬ G.Adj c0 s:=hNx_ind c0 (hC1N hc0) s h
     rw [if_neg hnb0,if_neg hnc0,if_neg hsnU,if_neg hsnY,if_neg hsnZ,if_neg hsnX,if_neg hsnx]
     rcases hNcov s h with hA | hB | hC
     ·rw [if_pos hA,if_neg (show ¬ G.Adj y1 s from fun e=>hAY1 s hA y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hAY1 s hA y2 hy2 e.symm),
        if_neg (show ¬ G.Adj z1 s from fun e=>hAZ1 s hA z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hAZ1 s hA z2 hz2 e.symm)]
      split_ifs<;>linarith
     ·have hsnA : s∉A1:=Finset.disjoint_right.mp hAB hB
      have hnot_vy2 : ¬ (G.Adj v0 s∧G.Adj y2 s):=fun ⟨e1,e2⟩ =>
       hMax.1 v0 (hV1S hv0) y2 (hY1S hy2) s hs ⟨evy2,e2,e1.symm⟩
      rw [if_neg hsnA,if_neg (show ¬ G.Adj x1 s from fun e=>hBX1 s hB x1 hx1 e.symm),
        if_neg (show ¬ G.Adj x2 s from fun e=>hBX1 s hB x2 hx2 e.symm),
        if_neg (show ¬ G.Adj z1 s from fun e=>hBZ1 s hB z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hBZ1 s hB z2 hz2 e.symm)]
      by_cases h1 : G.Adj v0 s<;>by_cases h2 : G.Adj y2 s
      ·exact (hnot_vy2 ⟨h1,h2⟩).elim
      ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
      ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
      ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
     ·have hsnA : s∉A1:=Finset.disjoint_left.mp hCA hC
      have hnot_wz2 : ¬ (G.Adj w0' s∧G.Adj z2 s):=fun ⟨e1,e2⟩ =>
       hMax.1 w0' (hW1S hw0') z2 (hZ1S hz2) s hs ⟨ewz2,e2,e1.symm⟩
      rw [if_neg hsnA,if_neg (show ¬ G.Adj x1 s from fun e=>hCX1 s hC x1 hx1 e.symm),
        if_neg (show ¬ G.Adj x2 s from fun e=>hCX1 s hC x2 hx2 e.symm),
        if_neg (show ¬ G.Adj y1 s from fun e=>hCY1 s hC y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hCY1 s hC y2 hy2 e.symm)]
      by_cases h1 : G.Adj w0' s<;>by_cases h2 : G.Adj z2 s
      ·exact (hnot_wz2 ⟨h1,h2⟩).elim
      ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
      ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
      ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
    ·have hsnA : s∉A1:=fun h'=>Finset.disjoint_left.mp hdisj_NxR (hA1N h') h
     have hsnX : s∉X1:=Finset.disjoint_left.mp hRX1 h
     have hsnY : s∉Y1:=Finset.disjoint_left.mp hRY1 h
     have hsnZ : s∉Z1:=Finset.disjoint_left.mp hRZ1 h
     have hnv0 : ¬ G.Adj v0 s:=d.hR_ind v0 (hV1R v0 hv0) s h
     have hnw0 : ¬ G.Adj w0' s:=d.hR_ind w0' (hW1R w0' hw0') s h
     rw [if_neg hnv0,if_neg hnw0,if_neg hsnA,if_neg hsnY,if_neg hsnZ,if_neg hsnX]
     rcases hRcov s h with rfl | hU | hV | hW
     ·rw [if_pos rfl,if_neg (show ¬ G.Adj x1 s from fun e=>hnxX1 x1 hx1 e.symm),
        if_neg (show ¬ G.Adj x2 s from fun e=>hnxX1 x2 hx2 e.symm),
        if_neg (show ¬ G.Adj y1 s from fun e=>hnxY1 y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hnxY1 y2 hy2 e.symm),
        if_neg (show ¬ G.Adj z1 s from fun e=>hnxZ1 z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hnxZ1 z2 hz2 e.symm)]
      split_ifs<;>linarith
     ·rw [if_pos hU,if_neg (show ¬ G.Adj y1 s from fun e=>hUY1 s hU y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hUY1 s hU y2 hy2 e.symm),
        if_neg (show ¬ G.Adj z1 s from fun e=>hUZ1 s hU z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hUZ1 s hU z2 hz2 e.symm)]
      by_cases hsx : s=x
      ·subst s
       rw [if_pos rfl,if_neg (show ¬ G.Adj x1 x from fun e=>hnxX1 x1 hx1 e.symm),
         if_neg (show ¬ G.Adj x2 x from fun e=>hnxX1 x2 hx2 e.symm)]
       split_ifs<;>linarith
      ·rw [if_neg hsx];split_ifs<;>linarith
     ·have hnot_by1 : ¬ (G.Adj b0 s∧G.Adj y1 s):=fun ⟨e1,e2⟩ =>
       hMax.1 y1 (hY1S hy1) b0 (hB1S hb0) s hs ⟨ey1,e1,e2.symm⟩
      rw [if_neg (show ¬ G.Adj x1 s from fun e=>hVX1 s hV x1 hx1 e.symm),
        if_neg (show ¬ G.Adj x2 s from fun e=>hVX1 s hV x2 hx2 e.symm),
        if_neg (show ¬ G.Adj z1 s from fun e=>hVZ1 s hV z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hVZ1 s hV z2 hz2 e.symm)]
      by_cases hsx : s=x
      ·subst s
       rw [if_pos rfl,if_neg (show ¬ G.Adj y1 x from fun e=>hnxY1 y1 hy1 e.symm),
         if_neg (show ¬ G.Adj y2 x from fun e=>hnxY1 y2 hy2 e.symm)]
       split_ifs<;>linarith
      ·rw [if_neg hsx]
       by_cases h1 : G.Adj b0 s<;>by_cases h2 : G.Adj y1 s
       ·exact (hnot_by1 ⟨h1,h2⟩).elim
       ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
       ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
       ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
     ·have hnot_cz1 : ¬ (G.Adj c0 s∧G.Adj z1 s):=fun ⟨e1,e2⟩ =>
       hMax.1 z1 (hZ1S hz1) c0 (hC1S hc0) s hs ⟨ez1,e1,e2.symm⟩
      rw [if_neg (show ¬ G.Adj x1 s from fun e=>hWX1 s hW x1 hx1 e.symm),
        if_neg (show ¬ G.Adj x2 s from fun e=>hWX1 s hW x2 hx2 e.symm),
        if_neg (show ¬ G.Adj y1 s from fun e=>hWY1 s hW y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hWY1 s hW y2 hy2 e.symm)]
      by_cases hsx : s=x
      ·subst s
       rw [if_pos rfl,if_neg (show ¬ G.Adj z1 x from fun e=>hnxZ1 z1 hz1 e.symm),
         if_neg (show ¬ G.Adj z2 x from fun e=>hnxZ1 z2 hz2 e.symm)]
       split_ifs<;>linarith
      ·rw [if_neg hsx]
       by_cases h1 : G.Adj c0 s<;>by_cases h2 : G.Adj z1 s
       ·exact (hnot_cz1 ⟨h1,h2⟩).elim
       ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
       ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
       ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
    ·
     have hsnA : s∉A1:=fun h'=>Finset.disjoint_left.mp hNX1 (hA1N h') h
     have hsnU : s∉U1:=fun h'=>Finset.disjoint_left.mp hRX1 (hU1R s h') h
     have hsnY : s∉Y1:=Finset.disjoint_left.mp hX1Y1 h
     have hsnZ : s∉Z1:=Finset.disjoint_right.mp hZ1X1 h
     have hsnx : s≠x:=fun e=>Finset.disjoint_left.mp hRX1 hxR (e ▸ h)
     rw [if_neg hsnA,if_neg hsnU,if_neg hsnY,if_neg hsnZ,if_pos h,if_neg hsnx,
       if_neg (hX1i x1 hx1 s h),if_neg (hX1i x2 hx2 s h),
       if_neg (hBX1 b0 hb0 s h),if_neg (hVX1 v0 hv0 s h),
       if_neg (hCX1 c0 hc0 s h),if_neg (hWX1 w0' hw0' s h)]
     rw [hX1_eq,mem_insert,mem_singleton] at h
     rcases h with rfl | rfl
     ·rw [if_neg (show ¬ G.Adj y1 s from fun e=>hx1nY y1 hy1 e.symm),
        if_neg (show ¬ G.Adj y2 s from fun e=>hx1nY y2 hy2 e.symm)];split_ifs<;>linarith
     ·rw [if_neg (show ¬ G.Adj z1 s from fun e=>hx2nZ z1 hz1 e.symm),
        if_neg (show ¬ G.Adj z2 s from fun e=>hx2nZ z2 hz2 e.symm)];split_ifs<;>linarith
    ·
     have hsnA : s∉A1:=fun h'=>Finset.disjoint_left.mp hNY1 (hA1N h') h
     have hsnU : s∉U1:=fun h'=>Finset.disjoint_left.mp hRY1 (hU1R s h') h
     have hsnX : s∉X1:=Finset.disjoint_right.mp hX1Y1 h
     have hsnZ : s∉Z1:=Finset.disjoint_left.mp hY1Z1 h
     have hsnx : s≠x:=fun e=>Finset.disjoint_left.mp hRY1 hxR (e ▸ h)
     have hnot_bv : ¬ (G.Adj b0 s∧G.Adj v0 s):=fun ⟨e1,e2⟩ =>
      hMax.1 b0 (hB1S hb0) v0 (hV1S hv0) s hs ⟨ebv,e2,e1.symm⟩
     rw [if_neg hsnA,if_neg hsnU,if_pos h,if_neg hsnZ,if_neg hsnX,if_neg hsnx,
       if_neg (hx1nY s h),if_neg (hY1i y1 hy1 s h),if_neg (hY1i y2 hy2 s h),
       if_neg (hCY1 c0 hc0 s h),if_neg (hWY1 w0' hw0' s h)]
     by_cases h1 : G.Adj b0 s<;>by_cases h2 : G.Adj v0 s
     ·exact (hnot_bv ⟨h1,h2⟩).elim
     ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
     ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
     ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
    ·
     have hsnA : s∉A1:=fun h'=>Finset.disjoint_left.mp hNZ1 (hA1N h') h
     have hsnU : s∉U1:=fun h'=>Finset.disjoint_left.mp hRZ1 (hU1R s h') h
     have hsnX : s∉X1:=Finset.disjoint_left.mp hZ1X1 h
     have hsnY : s∉Y1:=Finset.disjoint_right.mp hY1Z1 h
     have hsnx : s≠x:=fun e=>Finset.disjoint_left.mp hRZ1 hxR (e ▸ h)
     have hnot_cw : ¬ (G.Adj c0 s∧G.Adj w0' s):=fun ⟨e1,e2⟩ =>
      hMax.1 c0 (hC1S hc0) w0' (hW1S hw0') s hs ⟨ecw,e2,e1.symm⟩
     rw [if_neg hsnA,if_neg hsnU,if_neg hsnY,if_pos h,if_neg hsnX,if_neg hsnx,
       if_neg (hx2nZ s h),if_neg (hZ1i z1 hz1 s h),if_neg (hZ1i z2 hz2 s h),
       if_neg (hBZ1 b0 hb0 s h),if_neg (hVZ1 v0 hv0 s h)]
     by_cases h1 : G.Adj c0 s<;>by_cases h2 : G.Adj w0' s
     ·exact (hnot_cw ⟨h1,h2⟩).elim
     ·rw [if_pos h1,if_neg h2];split_ifs<;>linarith
     ·rw [if_neg h1,if_pos h2];split_ifs<;>linarith
     ·rw [if_neg h1,if_neg h2];split_ifs<;>linarith
   have hsum10:=sum_le_sum hpt10
   simp only [sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hreg x1 (hX1S hx1),hreg x2 (hX1S hx2),hreg y1 (hY1S hy1),hreg y2 (hY1S hy2),
    hreg z1 (hZ1S hz1),hreg z2 (hZ1S hz2),hreg b0 (hB1S hb0),hreg v0 (hV1S hv0),
    hreg c0 (hC1S hc0),hreg w0' (hW1S hw0'),hw_sum,sum_ite_eq',hxS,↓reduceIte] at hsum10
   have hfi : ∀ T⊆S,(∑ s∈S,if s∈T then w s else 0)=∑ s∈T,w s:=fun T hT=>by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
   rw [hfi A1 hA1S,hfi U1 hU1S,hfi Y1 hY1S,hfi Z1 hZ1S,hfi X1 hX1S] at hsum10
   linarith [hδ,hw_pos x hxS,hAX1,hBY1,hCZ1,hAU1,hwABC]
 have hdisj_AB : Disjoint d.A d.B:=Finset.disjoint_left.mpr fun s hA hB=>by
  rw [d.hA_def] at hA;rw [d.hB_def] at hB;exact (mem_filter.mp hA).2.2.2 (mem_filter.mp hB).2.1
 have hdisj_BC : Disjoint d.B d.C:=Finset.disjoint_left.mpr fun s hB hC=>by
  rw [d.hB_def] at hB;rw [d.hC_def] at hC;exact (mem_filter.mp hB).2.2.2 (mem_filter.mp hC).2.2.1
 have hdisj_CA : Disjoint d.C d.A:=Finset.disjoint_left.mpr fun s hC hA=>by
  rw [d.hC_def] at hC;rw [d.hA_def] at hA;exact (mem_filter.mp hC).2.2.2 (mem_filter.mp hA).2.2.1
 have hP1_nt_XYZ : ¬ ∀ s1∈P1,∀ s2∈P1,(∀ t∈P2,G.Adj s1 t↔G.Adj s2 t)∧(∀ t∈P3,G.Adj s1 t↔G.Adj s2 t):=by
  intro htw
  rcases Bxyz.hX_surj 0 (by omega) with ⟨s0,hs0,hf0⟩
  rcases Bxyz.hX_surj 1 (by omega) with ⟨s1,hs1,hf1⟩
  rcases Bxyz.hY_surj 0 (by omega) with ⟨t0,ht0,hft0⟩
  have e0 : G.Adj s0 t0:=(Bxyz.hXY s0 hs0 t0 ht0).mpr (by omega)
  have e1 : ¬ G.Adj s1 t0:=fun h=>by have:=(Bxyz.hXY s1 hs1 t0 ht0).mp h;omega
  exact e1 ((htw s0 hs0 s1 hs1).1 t0 ht0 |>.mp e0)
 have hex_one_nt :
   (¬ ∀ x1∈d.X,∀ x2∈d.X,(∀ y∈d.Y,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈d.Z,G.Adj x1 z↔G.Adj x2 z)) ∨
   (¬ ∀ y1∈d.Y,∀ y2∈d.Y,(∀ x'∈d.X,G.Adj y1 x'↔G.Adj y2 x')∧(∀ z∈d.Z,G.Adj y1 z↔G.Adj y2 z)) ∨
   (¬ ∀ z1∈d.Z,∀ z2∈d.Z,(∀ x'∈d.X,G.Adj z1 x'↔G.Adj z2 x')∧(∀ y∈d.Y,G.Adj z1 y↔G.Adj z2 y)):=by
  rcases hpXYZ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  ·exact Or.inl hP1_nt_XYZ
  ·exact Or.inl fun h=>hP1_nt_XYZ fun s1 h1 s2 h2=>⟨(h s1 h1 s2 h2).2,(h s1 h1 s2 h2).1⟩
  ·exact Or.inr (Or.inl hP1_nt_XYZ)
  ·exact Or.inr (Or.inl fun h=>hP1_nt_XYZ fun s1 h1 s2 h2=>⟨(h s1 h1 s2 h2).2,(h s1 h1 s2 h2).1⟩)
  ·exact Or.inr (Or.inr hP1_nt_XYZ)
  ·exact Or.inr (Or.inr fun h=>hP1_nt_XYZ fun s1 h1 s2 h2=>⟨(h s1 h1 s2 h2).2,(h s1 h1 s2 h2).1⟩)
 have hX_nt_implies_all :
   (¬ ∀ x1∈d.X,∀ x2∈d.X,(∀ y∈d.Y,G.Adj x1 y↔G.Adj x2 y)∧(∀ z∈d.Z,G.Adj x1 z↔G.Adj x2 z)) →
   d.A={d.a}∧d.B={d.b}∧d.C={d.c}∧d.U={d.u}∧d.Vset={d.v}∧d.W={d.w0}:=by
  intro hXnt
  have hX_AXU:=hSecX.2.1.resolve_left hXnt
  rcases hSecX.2.2.1 hX_AXU with ⟨hAeq,hUeq⟩
  have hZ_CZW : ∀ z1∈d.Z,∀ z2∈d.Z,(∀ p∈d.C,G.Adj z1 p↔G.Adj z2 p)∧(∀ r∈d.W,G.Adj z1 r↔G.Adj z2 r):=by
   by_contra hZnt
   have hZ_XYZ:=hSecZ.2.1.resolve_right hZnt
   exact hno_part_twins_XYZ d.A d.B d.C d.U d.Vset d.W d.X d.Y d.Z d.a d.b d.c d.u d.v d.w0
    (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _)
    hNx_ABC hdisj_AB hdisj_BC hdisj_CA hUR hVR hWR d.hR_cover hX_sub hY_sub hZ_sub d.hPart_cover
    hdisj_NxX hdisj_NxY hdisj_NxZ hdisj_RX hdisj_RY hdisj_RZ hdisj_XY hdisj_YZ hdisj_ZX
    hX_ind hY_ind hZ_ind hno_xX hno_xY hno_xZ
    d.hClaim8_BX d.hClaim8_CX d.hClaim8_VX d.hClaim8_WX
    d.hClaim8_AY d.hClaim8_CY d.hClaim8_UY d.hClaim8_WY
    d.hClaim8_AZ d.hClaim8_BZ d.hClaim8_UZ d.hClaim8_VZ
    d.hClaim9_AV d.hClaim9_AW d.hClaim9_BU d.hClaim9_BW d.hClaim9_CU d.hClaim9_CV
    haA hbB hcC d.huU d.hvV d.hwW hA_dom_X d.hClaim5_X hB_dom_Y d.hClaim5_Y hC_dom_Z d.hClaim5_Z
    hAX_w hBY_w hCZ_w hAU_w hBV_w hCW_w hM_XYZ hSecY.1 hSecZ.1 hAeq hUeq hXnt hZ_XYZ hSecY.2.1 hSecY.2.2.1 hSecZ.2.2.2 hZnt
  have hY_BYV : ∀ y1∈d.Y,∀ y2∈d.Y,(∀ p∈d.B,G.Adj y1 p↔G.Adj y2 p)∧(∀ r∈d.Vset,G.Adj y1 r↔G.Adj y2 r):=by
   by_contra hYnt
   have hY_XYZ:=hSecY.2.1.resolve_right hYnt
   exact hno_part_twins_XYZ d.A d.C d.B d.U d.W d.Vset d.X d.Z d.Y d.a d.c d.b d.u d.w0 d.v
    (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _)
    (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inl h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h))
    hdisj_CA.symm hdisj_BC.symm hdisj_AB.symm hUR hWR hVR
    (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inr (Or.inl h)))
    hX_sub hZ_sub hY_sub
    (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    hdisj_NxX hdisj_NxZ hdisj_NxY hdisj_RX hdisj_RZ hdisj_RY hdisj_ZX.symm hdisj_YZ.symm hdisj_XY.symm
    hX_ind hZ_ind hY_ind hno_xX hno_xZ hno_xY
    d.hClaim8_CX d.hClaim8_BX d.hClaim8_WX d.hClaim8_VX
    d.hClaim8_AZ d.hClaim8_BZ d.hClaim8_UZ d.hClaim8_VZ
    d.hClaim8_AY d.hClaim8_CY d.hClaim8_UY d.hClaim8_WY
    d.hClaim9_AW d.hClaim9_AV d.hClaim9_CU d.hClaim9_CV d.hClaim9_BU d.hClaim9_BW
    haA hcC hbB d.huU d.hwW d.hvV hA_dom_X d.hClaim5_X hC_dom_Z d.hClaim5_Z hB_dom_Y d.hClaim5_Y
    hAX_w hCZ_w hBY_w hAU_w hCW_w hBV_w (maxSimpleTri_swapYZ G d.X d.Y d.Z hM_XYZ) hSecZ.1 hSecY.1 hAeq hUeq
    (fun h=>hXnt fun x1 h1 x2 h2=>⟨(h x1 h1 x2 h2).2,(h x1 h1 x2 h2).1⟩)
    (fun y1 h1 y2 h2=>⟨(hY_XYZ y1 h1 y2 h2).1,(hY_XYZ y1 h1 y2 h2).2⟩)
    hSecZ.2.1 hSecZ.2.2.1 hSecY.2.2.2 hYnt
  rcases hSecY.2.2.1 hY_BYV with ⟨hBeq,hVeq⟩
  rcases hSecZ.2.2.1 hZ_CZW with ⟨hCeq,hWeq⟩
  exact ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq⟩
 have hY_nt_implies_all :
   (¬ ∀ y1∈d.Y,∀ y2∈d.Y,(∀ x'∈d.X,G.Adj y1 x'↔G.Adj y2 x')∧(∀ z∈d.Z,G.Adj y1 z↔G.Adj y2 z)) →
   d.A={d.a}∧d.B={d.b}∧d.C={d.c}∧d.U={d.u}∧d.Vset={d.v}∧d.W={d.w0}:=by
  intro hYnt
  have hY_BYV:=hSecY.2.1.resolve_left hYnt
  rcases hSecY.2.2.1 hY_BYV with ⟨hBeq,hVeq⟩
  have hZ_CZW : ∀ z1∈d.Z,∀ z2∈d.Z,(∀ p∈d.C,G.Adj z1 p↔G.Adj z2 p)∧(∀ r∈d.W,G.Adj z1 r↔G.Adj z2 r):=by
   by_contra hZnt
   have hZ_XYZ:=hSecZ.2.1.resolve_right hZnt
   exact hno_part_twins_XYZ d.B d.A d.C d.Vset d.U d.W d.Y d.X d.Z d.b d.a d.c d.v d.u d.w0
    (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _)
    (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inl h);exact Or.inl h;exact Or.inr (Or.inr h))
    hdisj_AB.symm hdisj_CA.symm hdisj_BC.symm hVR hUR hWR
    (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h)))
    hY_sub hX_sub hZ_sub
    (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    hdisj_NxY hdisj_NxX hdisj_NxZ hdisj_RY hdisj_RX hdisj_RZ hdisj_XY.symm hdisj_ZX.symm hdisj_YZ.symm
    hY_ind hX_ind hZ_ind hno_xY hno_xX hno_xZ
    d.hClaim8_AY d.hClaim8_CY d.hClaim8_UY d.hClaim8_WY
    d.hClaim8_BX d.hClaim8_CX d.hClaim8_VX d.hClaim8_WX
    d.hClaim8_BZ d.hClaim8_AZ d.hClaim8_VZ d.hClaim8_UZ
    d.hClaim9_BU d.hClaim9_BW d.hClaim9_AV d.hClaim9_AW d.hClaim9_CV d.hClaim9_CU
    hbB haA hcC d.hvV d.huU d.hwW hB_dom_Y d.hClaim5_Y hA_dom_X d.hClaim5_X hC_dom_Z d.hClaim5_Z
    hBY_w hAX_w hCZ_w hBV_w hAU_w hCW_w (maxSimpleTri_perm3 G hM_XYZ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
    hSecX.1 hSecZ.1 hBeq hVeq hYnt (fun z1 h1 z2 h2=>⟨(hZ_XYZ z1 h1 z2 h2).2,(hZ_XYZ z1 h1 z2 h2).1⟩)
    hSecX.2.1 hSecX.2.2.1 hSecZ.2.2.2 hZnt
  have hX_AXU : ∀ x1∈d.X,∀ x2∈d.X,(∀ p∈d.A,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈d.U,G.Adj x1 r↔G.Adj x2 r):=by
   by_contra hXnt
   have hX_XYZ:=hSecX.2.1.resolve_right hXnt
   exact hno_part_twins_XYZ d.B d.C d.A d.Vset d.W d.U d.Y d.Z d.X d.b d.c d.a d.v d.w0 d.u
    (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hC_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _)
    (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inr h);exact Or.inl h;exact Or.inr (Or.inl h))
    hdisj_BC hdisj_CA hdisj_AB hVR hWR hUR
    (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inl h)))
    hY_sub hZ_sub hX_sub
    (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    hdisj_NxY hdisj_NxZ hdisj_NxX hdisj_RY hdisj_RZ hdisj_RX hdisj_YZ hdisj_ZX hdisj_XY
    hY_ind hZ_ind hX_ind hno_xY hno_xZ hno_xX
    d.hClaim8_CY d.hClaim8_AY d.hClaim8_WY d.hClaim8_UY
    d.hClaim8_BZ d.hClaim8_AZ d.hClaim8_VZ d.hClaim8_UZ
    d.hClaim8_BX d.hClaim8_CX d.hClaim8_VX d.hClaim8_WX
    d.hClaim9_BW d.hClaim9_BU d.hClaim9_CV d.hClaim9_CU d.hClaim9_AV d.hClaim9_AW
    hbB hcC haA d.hvV d.hwW d.huU hB_dom_Y d.hClaim5_Y hC_dom_Z d.hClaim5_Z hA_dom_X d.hClaim5_X
    hBY_w hCZ_w hAX_w hBV_w hCW_w hAU_w (maxSimpleTri_cycle G d.X d.Y d.Z hM_XYZ)
    hSecZ.1 hSecX.1 hBeq hVeq
    (fun h=>hYnt fun y1 h1 y2 h2=>⟨(h y1 h1 y2 h2).2,(h y1 h1 y2 h2).1⟩)
    hX_XYZ (by rcases hSecZ.2.1 with h | h;exact Or.inl fun z1 h1 z2 h2=>⟨(h z1 h1 z2 h2).2,(h z1 h1 z2 h2).1⟩;exact Or.inr h)
    hSecZ.2.2.1 hSecX.2.2.2 hXnt
  rcases hSecX.2.2.1 hX_AXU with ⟨hAeq,hUeq⟩
  rcases hSecZ.2.2.1 hZ_CZW with ⟨hCeq,hWeq⟩
  exact ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq⟩
 have hZ_nt_implies_all :
   (¬ ∀ z1∈d.Z,∀ z2∈d.Z,(∀ x'∈d.X,G.Adj z1 x'↔G.Adj z2 x')∧(∀ y∈d.Y,G.Adj z1 y↔G.Adj z2 y)) →
   d.A={d.a}∧d.B={d.b}∧d.C={d.c}∧d.U={d.u}∧d.Vset={d.v}∧d.W={d.w0}:=by
  intro hZnt
  have hZ_CZW:=hSecZ.2.1.resolve_left hZnt
  rcases hSecZ.2.2.1 hZ_CZW with ⟨hCeq,hWeq⟩
  have hX_AXU : ∀ x1∈d.X,∀ x2∈d.X,(∀ p∈d.A,G.Adj x1 p↔G.Adj x2 p)∧(∀ r∈d.U,G.Adj x1 r↔G.Adj x2 r):=by
   by_contra hXnt
   have hX_XYZ:=hSecX.2.1.resolve_right hXnt
   exact hno_part_twins_XYZ d.C d.B d.A d.W d.Vset d.U d.Z d.Y d.X d.c d.b d.a d.w0 d.v d.u
    (by rw [d.hC_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _)
    (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h);exact Or.inl h)
    hdisj_BC.symm hdisj_AB.symm hdisj_CA.symm hWR hVR hUR
    (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h))
    hZ_sub hY_sub hX_sub
    (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h)))
    hdisj_NxZ hdisj_NxY hdisj_NxX hdisj_RZ hdisj_RY hdisj_RX hdisj_YZ.symm hdisj_XY.symm hdisj_ZX.symm
    hZ_ind hY_ind hX_ind hno_xZ hno_xY hno_xX
    d.hClaim8_BZ d.hClaim8_AZ d.hClaim8_VZ d.hClaim8_UZ
    d.hClaim8_CY d.hClaim8_AY d.hClaim8_WY d.hClaim8_UY
    d.hClaim8_CX d.hClaim8_BX d.hClaim8_WX d.hClaim8_VX
    d.hClaim9_CV d.hClaim9_CU d.hClaim9_BW d.hClaim9_BU d.hClaim9_AW d.hClaim9_AV
    hcC hbB haA d.hwW d.hvV d.huU hC_dom_Z d.hClaim5_Z hB_dom_Y d.hClaim5_Y hA_dom_X d.hClaim5_X
    hCZ_w hBY_w hAX_w hCW_w hBV_w hAU_w (maxSimpleTri_perm3 G hM_XYZ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))))
    hSecY.1 hSecX.1 hCeq hWeq
    (fun h=>hZnt fun z1 h1 z2 h2=>⟨(h z1 h1 z2 h2).2,(h z1 h1 z2 h2).1⟩)
    (fun x1 h1 x2 h2=>⟨(hX_XYZ x1 h1 x2 h2).2,(hX_XYZ x1 h1 x2 h2).1⟩)
    (by rcases hSecY.2.1 with h | h;exact Or.inl fun y1 h1 y2 h2=>⟨(h y1 h1 y2 h2).2,(h y1 h1 y2 h2).1⟩;exact Or.inr h)
    hSecY.2.2.1 hSecX.2.2.2 hXnt
  have hY_BYV : ∀ y1∈d.Y,∀ y2∈d.Y,(∀ p∈d.B,G.Adj y1 p↔G.Adj y2 p)∧(∀ r∈d.Vset,G.Adj y1 r↔G.Adj y2 r):=by
   by_contra hYnt
   have hY_XYZ:=hSecY.2.1.resolve_right hYnt
   exact hno_part_twins_XYZ d.C d.A d.B d.W d.U d.Vset d.Z d.X d.Y d.c d.a d.b d.w0 d.u d.v
    (by rw [d.hC_def];exact filter_subset _ _) (by rw [d.hA_def];exact filter_subset _ _) (by rw [d.hB_def];exact filter_subset _ _)
    (fun p hp=>by rcases hNx_ABC p hp with h | h | h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr h);exact Or.inl h)
    hdisj_CA hdisj_AB hdisj_BC hWR hUR hVR
    (fun r hr=>by rcases d.hR_cover r hr with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inl h))
    hZ_sub hX_sub hY_sub
    (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h)))
    hdisj_NxZ hdisj_NxX hdisj_NxY hdisj_RZ hdisj_RX hdisj_RY hdisj_ZX hdisj_XY hdisj_YZ
    hZ_ind hX_ind hY_ind hno_xZ hno_xX hno_xY
    d.hClaim8_AZ d.hClaim8_BZ d.hClaim8_UZ d.hClaim8_VZ
    d.hClaim8_CX d.hClaim8_BX d.hClaim8_WX d.hClaim8_VX
    d.hClaim8_CY d.hClaim8_AY d.hClaim8_WY d.hClaim8_UY
    d.hClaim9_CU d.hClaim9_CV d.hClaim9_AW d.hClaim9_AV d.hClaim9_BW d.hClaim9_BU
    hcC haA hbB d.hwW d.huU d.hvV hC_dom_Z d.hClaim5_Z hA_dom_X d.hClaim5_X hB_dom_Y d.hClaim5_Y
    hCZ_w hAX_w hBY_w hCW_w hAU_w hBV_w (maxSimpleTri_cycle G d.Y d.Z d.X (maxSimpleTri_cycle G d.X d.Y d.Z hM_XYZ))
    hSecX.1 hSecY.1 hCeq hWeq hZnt
    (fun y1 h1 y2 h2=>⟨(hY_XYZ y1 h1 y2 h2).2,(hY_XYZ y1 h1 y2 h2).1⟩)
    (by rcases hSecX.2.1 with h | h;exact Or.inl fun x1 h1 x2 h2=>⟨(h x1 h1 x2 h2).2,(h x1 h1 x2 h2).1⟩;exact Or.inr h)
    hSecX.2.2.1 hSecY.2.2.2 hYnt
  rcases hSecX.2.2.1 hX_AXU with ⟨hAeq,hUeq⟩
  rcases hSecY.2.2.1 hY_BYV with ⟨hBeq,hVeq⟩
  exact ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq⟩
 have hall_sing : d.A={d.a}∧d.B={d.b}∧d.C={d.c}∧d.U={d.u}∧d.Vset={d.v}∧d.W={d.w0}:=by
  rcases hex_one_nt with h | h | h
  ·exact hX_nt_implies_all h
  ·exact hY_nt_implies_all h
  ·exact hZ_nt_implies_all h
 rcases hall_sing with ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq⟩
 have hT_XYZ : TriTwinFree G d.X d.Y d.Z:=by
  refine ⟨?_,?_,?_⟩
  ·intro x1 hx1 x2 hx2 hYeq hZeq
   refine hTF x1 (hX_sub hx1) x2 (hX_sub hx2) fun s hsS=>?_
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·rw [hAeq,mem_singleton] at hA;subst hA;exact ⟨fun _=>(hA_dom_X x2 hx2).symm,fun _=>(hA_dom_X x1 hx1).symm⟩
    ·exact ⟨fun e=>(d.hClaim8_BX s hB x1 hx1 e.symm).elim,fun e=>(d.hClaim8_BX s hB x2 hx2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_CX s hC x1 hx1 e.symm).elim,fun e=>(d.hClaim8_CX s hC x2 hx2 e.symm).elim⟩
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact ⟨fun e=>(hno_xX x1 hx1 e.symm).elim,fun e=>(hno_xX x2 hx2 e.symm).elim⟩
    ·rw [hUeq,mem_singleton] at hU;subst hU;exact ⟨fun _=>(d.hClaim5_X x2 hx2).symm,fun _=>(d.hClaim5_X x1 hx1).symm⟩
    ·exact ⟨fun e=>(d.hClaim8_VX s hV x1 hx1 e.symm).elim,fun e=>(d.hClaim8_VX s hV x2 hx2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_WX s hW x1 hx1 e.symm).elim,fun e=>(d.hClaim8_WX s hW x2 hx2 e.symm).elim⟩
   ·exact ⟨fun e=>(hX_ind x1 hx1 s h e).elim,fun e=>(hX_ind x2 hx2 s h e).elim⟩
   ·exact hYeq s h
   ·exact hZeq s h
  ·intro y1 hy1 y2 hy2 hXeq hZeq
   refine hTF y1 (hY_sub hy1) y2 (hY_sub hy2) fun s hsS=>?_
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·exact ⟨fun e=>(d.hClaim8_AY s hA y1 hy1 e.symm).elim,fun e=>(d.hClaim8_AY s hA y2 hy2 e.symm).elim⟩
    ·rw [hBeq,mem_singleton] at hB;subst hB;exact ⟨fun _=>(hB_dom_Y y2 hy2).symm,fun _=>(hB_dom_Y y1 hy1).symm⟩
    ·exact ⟨fun e=>(d.hClaim8_CY s hC y1 hy1 e.symm).elim,fun e=>(d.hClaim8_CY s hC y2 hy2 e.symm).elim⟩
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact ⟨fun e=>(hno_xY y1 hy1 e.symm).elim,fun e=>(hno_xY y2 hy2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_UY s hU y1 hy1 e.symm).elim,fun e=>(d.hClaim8_UY s hU y2 hy2 e.symm).elim⟩
    ·rw [hVeq,mem_singleton] at hV;subst hV;exact ⟨fun _=>(d.hClaim5_Y y2 hy2).symm,fun _=>(d.hClaim5_Y y1 hy1).symm⟩
    ·exact ⟨fun e=>(d.hClaim8_WY s hW y1 hy1 e.symm).elim,fun e=>(d.hClaim8_WY s hW y2 hy2 e.symm).elim⟩
   ·exact hXeq s h
   ·exact ⟨fun e=>(hY_ind y1 hy1 s h e).elim,fun e=>(hY_ind y2 hy2 s h e).elim⟩
   ·exact hZeq s h
  ·intro z1 hz1 z2 hz2 hXeq hYeq
   refine hTF z1 (hZ_sub hz1) z2 (hZ_sub hz2) fun s hsS=>?_
   rcases d.hPart_cover s hsS with h | h | h | h | h
   ·rcases hNx_ABC s h with hA | hB | hC
    ·exact ⟨fun e=>(d.hClaim8_AZ s hA z1 hz1 e.symm).elim,fun e=>(d.hClaim8_AZ s hA z2 hz2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_BZ s hB z1 hz1 e.symm).elim,fun e=>(d.hClaim8_BZ s hB z2 hz2 e.symm).elim⟩
    ·rw [hCeq,mem_singleton] at hC;subst hC;exact ⟨fun _=>(hC_dom_Z z2 hz2).symm,fun _=>(hC_dom_Z z1 hz1).symm⟩
   ·rcases d.hR_cover s h with rfl | hU | hV | hW
    ·exact ⟨fun e=>(hno_xZ z1 hz1 e.symm).elim,fun e=>(hno_xZ z2 hz2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_UZ s hU z1 hz1 e.symm).elim,fun e=>(d.hClaim8_UZ s hU z2 hz2 e.symm).elim⟩
    ·exact ⟨fun e=>(d.hClaim8_VZ s hV z1 hz1 e.symm).elim,fun e=>(d.hClaim8_VZ s hV z2 hz2 e.symm).elim⟩
    ·rw [hWeq,mem_singleton] at hW;subst hW;exact ⟨fun _=>(d.hClaim5_Z z2 hz2).symm,fun _=>(d.hClaim5_Z z1 hz1).symm⟩
   ·exact hXeq s h
   ·exact hYeq s h
   ·exact ⟨fun e=>(hZ_ind z1 hz1 s h e).elim,fun e=>(hZ_ind z2 hz2 s h e).elim⟩
 exact ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq,hM_XYZ,hT_XYZ⟩
end OMA.R3H2.BT_M7_Twins
namespace OMA.R3H2.BT_M8_Charact
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M4_C6Dom
open OMA.R3H2.BT_M5_Global
open OMA.R3H2.BT_M6_Tripartite
open OMA.R3H2.BT_M7_Twins
def vegaAdj (q : ℕ) :
  (Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool) →
  (Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)→ Prop
 | Sum.inl k,Sum.inl l =>
   q+1≤(l.1+(3*q+2) - k.1) % (3*q+2) ∧
   (l.1+(3*q+2) - k.1) % (3*q+2)≤2*q+1
 | Sum.inl k,Sum.inr (Sum.inl (_,c)) =>
   (if k.1≤q then (0 : Fin 3) else if k.1≤2*q+1 then 1 else 2)=c
 | Sum.inr (Sum.inl (_,c)),Sum.inl k =>
   (if k.1≤q then (0 : Fin 3) else if k.1≤2*q+1 then 1 else 2)=c
 | Sum.inr (Sum.inl (b1,c1)),Sum.inr (Sum.inl (b2,c2))=>b1≠b2∧c1≠c2
 | Sum.inr (Sum.inl (b1,_)),Sum.inr (Sum.inr b2)=>b1=b2
 | Sum.inr (Sum.inr b2),Sum.inr (Sum.inl (b1,_))=>b1=b2
 | Sum.inr (Sum.inr b1),Sum.inr (Sum.inr b2)=>b1≠b2
 | _,_=>False
def vegaPresent (q : ℕ) (delY delG : Bool) :
  (Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)→ Prop
 | Sum.inr (Sum.inr true)=>delY=false
 | Sum.inl k=>delG=false∨k.1≠2*q+1
 | _=>True
lemma vegaAdj_symm (q : ℕ) :
  ∀ t1 t2 : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool,vegaAdj q t1 t2↔vegaAdj q t2 t1:=by
 intro t1 t2
 rcases t1 with k | ⟨b1,c1⟩ | b1<;>rcases t2 with l | ⟨b2,c2⟩ | b2<;>simp only [vegaAdj]
 ·
  have hmod : ∀ a b : Fin (3*q+2),
    (q+1≤(b.1+(3*q+2) - a.1) % (3*q+2)∧(b.1+(3*q+2) - a.1) % (3*q+2)≤2*q+1) →
    (q+1≤(a.1+(3*q+2) - b.1) % (3*q+2)∧(a.1+(3*q+2) - b.1) % (3*q+2)≤2*q+1):=by
   intro a b ⟨h1,h2⟩
   by_cases hab : a.1≤b.1
   ·have he1 : (b.1+(3*q+2) - a.1) % (3*q+2)=b.1 - a.1:=by
     have hsub : b.1+(3*q+2) - a.1=(b.1 - a.1)+(3*q+2):=by omega
     rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [he1] at h1 h2
    have he2 : (a.1+(3*q+2) - b.1) % (3*q+2)=a.1+(3*q+2) - b.1 :=
     Nat.mod_eq_of_lt (by omega)
    rw [he2];omega
   ·have he1 : (b.1+(3*q+2) - a.1) % (3*q+2)=b.1+(3*q+2) - a.1 :=
     Nat.mod_eq_of_lt (by omega)
    rw [he1] at h1 h2
    have he2 : (a.1+(3*q+2) - b.1) % (3*q+2)=a.1 - b.1:=by
     have hsub : a.1+(3*q+2) - b.1=(a.1 - b.1)+(3*q+2):=by omega
     rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [he2];omega
  exact ⟨hmod k l,hmod l k⟩
 all_goals first | exact Iff.rfl |
  exact ⟨fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩,fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩⟩ |
  exact ⟨Ne.symm,Ne.symm⟩
structure IsVegaIso {V : Type*} (G : SimpleGraph V) (S : Finset V) (q : ℕ) (delY delG : Bool) where
 hq : 1≤q
 φ : V→ Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool
 hinj : ∀ u∈S,∀ v∈S,φ u=φ v→ u=v
 hAdj : ∀ u∈S,∀ v∈S,G.Adj u v↔vegaAdj q (φ u) (φ v)
 hSurj : ∀ t,vegaPresent q delY delG t↔∃ v∈S,φ v=t
set_option maxHeartbeats 1200000 in
theorem non_dom_vega_iso {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S) (hTF : TwinFree G S)
  (w : V→ ℝ) (δ : ℝ) (hδ : (1 / 3 : ℝ) < δ)
  (hw_pos : ∀ s∈S,0 < w s) (hw_sum : (∑ s∈S,w s)=1)
  (hreg : ∀ s∈S,(∑ t∈S,if G.Adj s t then w t else 0)=δ)
  (x : V) (hxS : x∈S) (hx_min : ∀ s∈S,w x≤w s)
  (hx_deg_min : ∀ s∈S,w s=w x→ (S.filter (G.Adj x)).card≤(S.filter (G.Adj s)).card)
  (d : GlobalDecomp G S w δ x)
  (hnodom : ∀ y∈S,∃ r∈d.R,¬ G.Adj y r) :
  ∃ q : ℕ,Nonempty (IsVegaIso G S q true true):=by
 have hw_nn : ∀ s∈S,0≤w s:=fun s hs=>le_of_lt (hw_pos s hs)
 have hdeg_gt : ∀ s∈S,(1 / 3 : ℝ) < ∑ t∈S,if G.Adj s t then w t else 0:=fun s hs=>by
  rw [hreg s hs];exact hδ
 rcases non_dom_singletons G S hMax hTF w δ hδ hw_pos hw_sum hreg x hxS hx_min hx_deg_min d hnodom
  with ⟨hAeq,hBeq,hCeq,hUeq,hVeq,hWeq,hM_XYZ,hT_XYZ⟩
 rcases d.hClaim10_nodom hnodom with ⟨hwx_eq,hNx_ABC,hAX_w,hBY_w,hCZ_w,hAU_w,hBV_w,hCW_w⟩
 rcases maxSimpleTri_twinFree_classification G d.X d.Y d.Z hM_XYZ hT_XYZ with
  ⟨X1,Y1,Z1,p,q,r,hpXYZ,hrq,hqp,hpr,⟨m⟩⟩
 have hNx_sub : d.Nx⊆S:=by rw [d.hNx];exact filter_subset _ _
 have hR_sub : d.R⊆S:=by rw [d.hR_def];exact filter_subset _ _
 have hX_sub : d.X⊆S:=by rw [d.hX_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have hY_sub : d.Y⊆S:=by rw [d.hY_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have hZ_sub : d.Z⊆S:=by rw [d.hZ_def];exact Finset.sdiff_subset.trans (filter_subset _ _)
 have haS : d.a∈S:=hNx_sub d.haNx;have hbS : d.b∈S:=hNx_sub d.hbNx;have hcS : d.c∈S:=hNx_sub d.hcNx
 have hUR : ∀ s∈d.U,s∈d.R:=fun s hs=>by rw [d.hU_def] at hs;rw [d.hR_def];rcases mem_filter.mp (mem_erase.mp hs).2 with ⟨h1,h2,h3⟩;exact mem_filter.mpr ⟨h1,Or.inr (Or.inr ⟨h2,h3⟩)⟩
 have hVR : ∀ s∈d.Vset,s∈d.R:=fun s hs=>by rw [d.hV_def] at hs;rw [d.hR_def];rcases mem_filter.mp (mem_erase.mp hs).2 with ⟨h1,h2,h3⟩;exact mem_filter.mpr ⟨h1,Or.inr (Or.inl ⟨h2,h3⟩)⟩
 have hWR : ∀ s∈d.W,s∈d.R:=fun s hs=>by rw [d.hW_def] at hs;rw [d.hR_def];rcases mem_filter.mp (mem_erase.mp hs).2 with ⟨h1,h2,h3⟩;exact mem_filter.mpr ⟨h1,Or.inl ⟨h2,h3⟩⟩
 have huS : d.u∈S:=hR_sub (hUR d.u d.huU);have hvS : d.v∈S:=hR_sub (hVR d.v d.hvV);have hwS : d.w0∈S:=hR_sub (hWR d.w0 d.hwW)
 have hxa : G.Adj x d.a:=by have h:=d.haNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have hxb : G.Adj x d.b:=by have h:=d.hbNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have hxc : G.Adj x d.c:=by have h:=d.hcNx;rw [d.hNx] at h;exact (mem_filter.mp h).2
 have haA : d.a∈d.A:=by rw [hAeq];exact mem_singleton_self _
 have hbB : d.b∈d.B:=by rw [hBeq];exact mem_singleton_self _
 have hcC : d.c∈d.C:=by rw [hCeq];exact mem_singleton_self _
 have hNx_ind : ∀ s1∈d.Nx,∀ s2∈d.Nx,¬ G.Adj s1 s2:=fun s1 h1 s2 h2 h=>by
  rw [d.hNx] at h1 h2;exact hMax.1 x hxS s1 (mem_filter.mp h1).1 s2 (mem_filter.mp h2).1
   ⟨(mem_filter.mp h1).2,h,(mem_filter.mp h2).2.symm⟩
 have hNx_eq3 : ∀ s∈d.Nx,s=d.a∨s=d.b∨s=d.c:=fun s hs=>by
  rcases hNx_ABC s hs with h | h | h
  ·left;rw [hAeq,mem_singleton] at h;exact h
  ·right;left;rw [hBeq,mem_singleton] at h;exact h
  ·right;right;rw [hCeq,mem_singleton] at h;exact h
 have hR_eq4 : ∀ s∈d.R,s=x∨s=d.u∨s=d.v∨s=d.w0:=fun s hs=>by
  rcases d.hR_cover s hs with rfl | h | h | h
  ·left;rfl
  ·right;left;rw [hUeq,mem_singleton] at h;exact h
  ·right;right;left;rw [hVeq,mem_singleton] at h;exact h
  ·right;right;right;rw [hWeq,mem_singleton] at h;exact h
 have hwaX : w d.a=∑ t∈d.X,w t:=by rw [← hAX_w,hAeq,sum_singleton]
 have hwbY : w d.b=∑ t∈d.Y,w t:=by rw [← hBY_w,hBeq,sum_singleton]
 have hwcZ : w d.c=∑ t∈d.Z,w t:=by rw [← hCZ_w,hCeq,sum_singleton]
 have hwuX : w d.u=w d.a - w x / 2:=by rw [hAeq,hUeq,sum_singleton,sum_singleton] at hAU_w;linarith
 have hwvY : w d.v=w d.b - w x / 2:=by rw [hBeq,hVeq,sum_singleton,sum_singleton] at hBV_w;linarith
 have hwwZ : w d.w0=w d.c - w x / 2:=by rw [hCeq,hWeq,sum_singleton,sum_singleton] at hCW_w;linarith
 have hab : d.a≠d.b:=fun h=>by
  have h1 : d.a∈d.B:=h ▸ hbB;rw [d.hA_def] at haA;rw [d.hB_def] at h1
  exact (mem_filter.mp haA).2.2.2 (mem_filter.mp h1).2.1
 have hac : d.a≠d.c:=fun h=>by
  have h1 : d.a∈d.C:=h ▸ hcC;rw [d.hA_def] at haA;rw [d.hC_def] at h1
  exact (mem_filter.mp haA).2.2.2 (mem_filter.mp h1).2.1
 have hbc : d.b≠d.c:=fun h=>by
  have h1 : d.b∈d.C:=h ▸ hcC;rw [d.hB_def] at hbB;rw [d.hC_def] at h1
  exact (mem_filter.mp hbB).2.2.2 (mem_filter.mp h1).2.2.1
 have hwabc : w d.a+w d.b+w d.c=δ:=by
  have hNx_eq : d.Nx={d.a,d.b,d.c}:=by
   ext s;simp only [mem_insert,mem_singleton]
   exact ⟨hNx_eq3 s,fun h=>by rcases h with rfl | rfl | rfl;exact d.haNx;exact d.hbNx;exact d.hcNx⟩
  have h1 : (∑ s∈d.Nx,w s)=δ:=by rw [d.hNx,sum_filter,hreg x hxS]
  rw [hNx_eq,sum_insert (by simp [hab,hac]),sum_insert (by simp [hbc]),sum_singleton] at h1
  linarith
 have hbuild : ∀ (a1 b1 c1 u1 v1 w1 : V),
   a1∈d.Nx→ b1∈d.Nx→ c1∈d.Nx →
   a1≠b1→ a1≠c1→ b1≠c1 →
   (∀ s∈d.Nx,s=a1∨s=b1∨s=c1) →
   u1∈d.R→ v1∈d.R→ w1∈d.R →
   u1≠x→ v1≠x→ w1≠x→ u1≠v1→ u1≠w1→ v1≠w1 →
   (∀ s∈d.R,s=x∨s=u1∨s=v1∨s=w1) →
   X1⊆S→ Y1⊆S→ Z1⊆S →
   (∀ s∈S,s∈d.Nx∨s∈d.R∨s∈X1∨s∈Y1∨s∈Z1) →
   Disjoint d.Nx X1→ Disjoint d.Nx Y1→ Disjoint d.Nx Z1 →
   Disjoint d.R X1→ Disjoint d.R Y1→ Disjoint d.R Z1 →
   Disjoint X1 Y1→ Disjoint Y1 Z1→ Disjoint Z1 X1 →
   (∀ s1∈X1,∀ s2∈X1,¬ G.Adj s1 s2) →
   (∀ s1∈Y1,∀ s2∈Y1,¬ G.Adj s1 s2) →
   (∀ s1∈Z1,∀ s2∈Z1,¬ G.Adj s1 s2) →
   (∀ t∈X1,G.Adj a1 t∧G.Adj u1 t∧¬ G.Adj b1 t∧¬ G.Adj c1 t∧¬ G.Adj v1 t∧¬ G.Adj w1 t∧¬ G.Adj x t) →
   (∀ t∈Y1,G.Adj b1 t∧G.Adj v1 t∧¬ G.Adj a1 t∧¬ G.Adj c1 t∧¬ G.Adj u1 t∧¬ G.Adj w1 t∧¬ G.Adj x t) →
   (∀ t∈Z1,G.Adj c1 t∧G.Adj w1 t∧¬ G.Adj a1 t∧¬ G.Adj b1 t∧¬ G.Adj u1 t∧¬ G.Adj v1 t∧¬ G.Adj x t) →
   G.Adj a1 v1∧G.Adj a1 w1∧¬ G.Adj a1 u1 ∧
   G.Adj b1 u1∧G.Adj b1 w1∧¬ G.Adj b1 v1 ∧
   G.Adj c1 u1∧G.Adj c1 v1∧¬ G.Adj c1 w1 →
   w a1=(∑ t∈X1,w t)→ w b1=(∑ t∈Y1,w t)→ w c1=(∑ t∈Z1,w t) →
   w u1=w a1 - w x / 2→ w v1=w b1 - w x / 2→ w w1=w c1 - w x / 2 →
   w a1+w b1+w c1=δ →
   ∃ q' : ℕ,Nonempty (IsVegaIso G S q' true true):=by
  intro a1 b1 c1 u1 v1 w1 ha1N hb1N hc1N ha1b1 ha1c1 hb1c1 hN3
   hu1R hv1R hw1R hu1x hv1x hw1x hu1v1 hu1w1 hv1w1 hR4
   hX1S hY1S hZ1S hScov hNX1 hNY1 hNZ1 hRX1 hRY1 hRZ1 hX1Y1 hY1Z1 hZ1X1
   hX1i hY1i hZ1i hX1adj hY1adj hZ1adj hHex
   hwa1 hwb1 hwc1 hwu1 hwv1 hww1 hw123
  rcases hHex with ⟨ha1v1,ha1w1,hna1u1,hb1u1,hb1w1,hnb1v1,hc1u1,hc1v1,hnc1w1⟩
  have ha1S:=hNx_sub ha1N;have hb1S:=hNx_sub hb1N;have hc1S:=hNx_sub hc1N
  have hu1S:=hR_sub hu1R;have hv1S:=hR_sub hv1R;have hw1S:=hR_sub hw1R
  have hX1ne : X1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈X1,w t)=0:=by rw [h,sum_empty]
   linarith [hw_pos a1 ha1S]
  have hY1ne : Y1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈Y1,w t)=0:=by rw [h,sum_empty]
   linarith [hw_pos b1 hb1S]
  have hZ1ne : Z1.Nonempty:=by
   by_contra h;rw [not_nonempty_iff_eq_empty] at h
   have h0 : (∑ t∈Z1,w t)=0:=by rw [h,sum_empty]
   linarith [hw_pos c1 hc1S]
  have hr_pos : 1≤r:=by
   rcases hZ1ne with ⟨z,hz⟩;rw [← m.hZ_eq] at hz
   rcases mem_image.mp hz with ⟨k,_,_⟩;have:=k.2;omega
  have hfX_mem : ∀ i : Fin p,m.fX i∈X1:=fun i=>(Finset.ext_iff.mp m.hX_eq _).mp (Finset.mem_image_of_mem m.fX (mem_univ i))
  have hfY_mem : ∀ j : Fin q,m.fY j∈Y1:=fun j=>(Finset.ext_iff.mp m.hY_eq _).mp (Finset.mem_image_of_mem m.fY (mem_univ j))
  have hfZ_mem : ∀ k : Fin r,m.fZ k∈Z1:=fun k=>(Finset.ext_iff.mp m.hZ_eq _).mp (Finset.mem_image_of_mem m.fZ (mem_univ k))
  have hdisj_NR : Disjoint d.Nx d.R:=Finset.disjoint_left.mpr fun s hsN hsR=>by
   rcases hR4 s hsR with rfl | rfl | rfl | rfl
   ·rw [d.hNx] at hsN;exact G.loopless.irrefl s (mem_filter.mp hsN).2
   ·exact hNx_ind b1 hb1N s hsN hb1u1
   ·exact hNx_ind a1 ha1N s hsN ha1v1
   ·exact hNx_ind a1 ha1N s hsN ha1w1
  have hp_ne_r : p≠r:=by
   intro hpeq
   have hqeq : q=r:=by omega
   let x0 : V:=m.fX ⟨0,by omega⟩
   let zr : V:=m.fZ ⟨r - 1,by omega⟩
   have hx0 : x0∈X1:=hfX_mem ⟨0,by omega⟩
   have hzr : zr∈Z1:=hfZ_mem ⟨r - 1,by omega⟩
   have hneNR : ∀ s∈d.Nx,∀ t∈d.R,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hdisj_NR hs (h ▸ ht)
   let cyc : Fin 6→ V:=![a1,x0,u1,c1,zr,w1]
   have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by
    fin_cases i<;>first | exact ha1S | exact hc1S | exact hu1S | exact hw1S | exact hX1S hx0 | exact hZ1S hzr
   have hcinj : Function.Injective cyc:=by
    intro i j h;fin_cases i<;>fin_cases j<;>dsimp [cyc] at h ⊢
    all_goals first | rfl | exact absurd h ha1c1 | exact absurd h.symm ha1c1 |
     exact absurd h hu1w1 | exact absurd h.symm hu1w1 |
     exact absurd h (fun e=>Finset.disjoint_left.mp hNX1 ha1N (e ▸ hx0)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNX1 ha1N (e ▸ hx0)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hNZ1 ha1N (e ▸ hzr)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNZ1 ha1N (e ▸ hzr)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hNX1 hc1N (e ▸ hx0)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNX1 hc1N (e ▸ hx0)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hNZ1 hc1N (e ▸ hzr)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hNZ1 hc1N (e ▸ hzr)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hRX1 hu1R (e ▸ hx0)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRX1 hu1R (e ▸ hx0)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hRZ1 hu1R (e ▸ hzr)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRZ1 hu1R (e ▸ hzr)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hRX1 hw1R (e ▸ hx0)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRX1 hw1R (e ▸ hx0)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hRZ1 hw1R (e ▸ hzr)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hRZ1 hw1R (e ▸ hzr)) |
     exact absurd h (fun e=>Finset.disjoint_left.mp hZ1X1 hzr (e.symm ▸ hx0)) |
     exact absurd h.symm (fun e=>Finset.disjoint_left.mp hZ1X1 hzr (e.symm ▸ hx0)) |
     exact absurd h (hneNR _ ha1N _ hu1R) | exact absurd h.symm (hneNR _ ha1N _ hu1R) |
     exact absurd h (hneNR _ ha1N _ hw1R) | exact absurd h.symm (hneNR _ ha1N _ hw1R) |
     exact absurd h (hneNR _ hc1N _ hu1R) | exact absurd h.symm (hneNR _ hc1N _ hu1R) |
     exact absurd h (hneNR _ hc1N _ hw1R) | exact absurd h.symm (hneNR _ hc1N _ hw1R)
   have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
    fin_cases i
    ·exact (hX1adj x0 hx0).1
    ·exact (hX1adj x0 hx0).2.1.symm
    ·exact hc1u1.symm
    ·exact (hZ1adj zr hzr).1
    ·exact (hZ1adj zr hzr).2.1.symm
    ·exact ha1w1.symm
   rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg_gt cyc hcycS hcinj hcadj with ⟨s,hsS,hdom⟩
   rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
   ·dsimp [cyc] at h0 h2 h4
    rcases hScov s hsS with h | h | h | h | h
    ·exact hNx_ind s h a1 ha1N h0
    ·exact d.hR_ind s h u1 hu1R h2
    ·rw [← m.hX_eq] at h;rcases mem_image.mp h with ⟨i,_,rfl⟩
     have hi:=(m.hZX ⟨r - 1,by omega⟩ i).mp h4.symm;dsimp at hi;have:=i.2;omega
    ·exact (hY1adj s h).2.2.1 h0.symm
    ·exact (hZ1adj s h).2.2.1 h0.symm
   ·dsimp [cyc] at h1 h3 h5
    rcases hScov s hsS with h | h | h | h | h
    ·exact hNx_ind s h c1 hc1N h3
    ·exact d.hR_ind s h w1 hw1R h5
    ·exact (hX1adj s h).2.2.2.1 h3.symm
    ·exact (hY1adj s h).2.2.2.1 h3.symm
    ·rw [← m.hZ_eq] at h;rcases mem_image.mp h with ⟨k,_,rfl⟩
     have hk:=(m.hZX k ⟨0,by omega⟩).mp h1;dsimp at hk;omega
  have hp_eq : p=r+1:=by omega
  have hq_ne_r1 : q≠r+1:=by
   intro hqeq
   have hsum_imgX : ∀ g : V→ ℝ,(∑ s∈X1,g s)=∑ i : Fin p,g (m.fX i):=fun g =>
    (sum_congr m.hX_eq.symm fun _ _=>rfl).trans (Finset.sum_image fun _ _ _ _ h=>m.hfX_inj h)
   have hsum_imgY : ∀ g : V→ ℝ,(∑ s∈Y1,g s)=∑ j : Fin q,g (m.fY j):=fun g =>
    (sum_congr m.hY_eq.symm fun _ _=>rfl).trans (Finset.sum_image fun _ _ _ _ h=>m.hfY_inj h)
   have hsum_imgZ : ∀ g : V→ ℝ,(∑ s∈Z1,g s)=∑ k : Fin r,g (m.fZ k):=fun g =>
    (sum_congr m.hZ_eq.symm fun _ _=>rfl).trans (Finset.sum_image fun _ _ _ _ h=>m.hfZ_inj h)
   have hwDeg_fX : ∀ i : Fin p,w a1+w u1 +
     (∑ j : Fin q,if i.1≤j.1 then w (m.fY j) else 0) +
     (∑ k : Fin r,if k.1 < i.1 then w (m.fZ k) else 0)=δ:=by
    intro i
    have hiX : m.fX i∈X1:=hfX_mem i
    rw [← hreg (m.fX i) (hX1S hiX)]
    have hpt : ∀ s∈S,(if s=a1 then w s else 0)+(if s=u1 then w s else 0) +
      (if s∈Y1∧G.Adj (m.fX i) s then w s else 0)+(if s∈Z1∧G.Adj (m.fX i) s then w s else 0) =
      (if G.Adj (m.fX i) s then w s else 0):=by
     intro s hs
     rcases hScov s hs with h | h | h | h | h
     ·have hsnY : ¬ (s∈Y1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hNY1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hNZ1 h e.1
      have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hdisj_NR h (e ▸ hu1R)
      rw [if_neg hsnu,if_neg hsnY,if_neg hsnZ]
      rcases hN3 s h with rfl | rfl | rfl
      ·rw [if_pos rfl,if_pos (hX1adj _ hiX).1.symm];ring
      ·rw [if_neg ha1b1.symm,if_neg (fun e=>(hX1adj _ hiX).2.2.1 e.symm)];ring
      ·rw [if_neg ha1c1.symm,if_neg (fun e=>(hX1adj _ hiX).2.2.2.1 e.symm)];ring
     ·have hsnY : ¬ (s∈Y1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hRY1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hRZ1 h e.1
      have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hdisj_NR ha1N (e.symm ▸ h)
      rw [if_neg hsna,if_neg hsnY,if_neg hsnZ]
      rcases hR4 s h with rfl | rfl | rfl | rfl
      ·rw [if_neg hu1x.symm,if_neg (fun e=>(hX1adj _ hiX).2.2.2.2.2.2 e.symm)];ring
      ·rw [if_pos rfl,if_pos (hX1adj _ hiX).2.1.symm];ring
      ·rw [if_neg hu1v1.symm,if_neg (fun e=>(hX1adj _ hiX).2.2.2.2.1 e.symm)];ring
      ·rw [if_neg hu1w1.symm,if_neg (fun e=>(hX1adj _ hiX).2.2.2.2.2.1 e.symm)];ring
     ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNX1 ha1N (e.symm ▸ h)
      have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRX1 hu1R (e.symm ▸ h)
      have hsnY : ¬ (s∈Y1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hX1Y1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_right.mp hZ1X1 h e.1
      rw [if_neg hsna,if_neg hsnu,if_neg hsnY,if_neg hsnZ,if_neg (hX1i _ hiX s h)];ring
     ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNY1 ha1N (e.symm ▸ h)
      have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRY1 hu1R (e.symm ▸ h)
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_left.mp hY1Z1 h e.1
      rw [if_neg hsna,if_neg hsnu,if_neg hsnZ];by_cases e : G.Adj (m.fX i) s<;>simp [h,e]
     ·have hsna : s≠a1:=fun e=>Finset.disjoint_left.mp hNZ1 ha1N (e.symm ▸ h)
      have hsnu : s≠u1:=fun e=>Finset.disjoint_left.mp hRZ1 hu1R (e.symm ▸ h)
      have hsnY : ¬ (s∈Y1∧G.Adj (m.fX i) s):=fun e=>Finset.disjoint_right.mp hY1Z1 h e.1
      rw [if_neg hsna,if_neg hsnu,if_neg hsnY];by_cases e : G.Adj (m.fX i) s<;>simp [h,e]
    have hs:=sum_congr rfl hpt
    simp only [sum_add_distrib,sum_ite_eq',ha1S,hu1S,↓reduceIte] at hs
    have hYsum : (∑ s∈S,if s∈Y1∧G.Adj (m.fX i) s then w s else 0) =
      ∑ j : Fin q,if i.1≤j.1 then w (m.fY j) else 0:=by
     have h1 : (∑ s∈S,if s∈Y1∧G.Adj (m.fX i) s then w s else 0) =
       ∑ s∈Y1,if G.Adj (m.fX i) s then w s else 0:=by
      rw [← sum_filter]
      have hf : (S.filter fun s=>s∈Y1∧G.Adj (m.fX i) s)=Y1.filter (G.Adj (m.fX i)):=by
       ext s;simp only [mem_filter];exact ⟨fun ⟨_,h1,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨hY1S h1,h1,h2⟩⟩
      rw [hf,sum_filter]
     rw [h1,hsum_imgY]
     refine sum_congr rfl fun j _=>by simp only [m.hXY i j]
    have hZsum : (∑ s∈S,if s∈Z1∧G.Adj (m.fX i) s then w s else 0) =
      ∑ k : Fin r,if k.1 < i.1 then w (m.fZ k) else 0:=by
     have h1 : (∑ s∈S,if s∈Z1∧G.Adj (m.fX i) s then w s else 0) =
       ∑ s∈Z1,if G.Adj (m.fX i) s then w s else 0:=by
      rw [← sum_filter]
      have hf : (S.filter fun s=>s∈Z1∧G.Adj (m.fX i) s)=Z1.filter (G.Adj (m.fX i)):=by
       ext s;simp only [mem_filter];exact ⟨fun ⟨_,h1,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨hZ1S h1,h1,h2⟩⟩
      rw [hf,sum_filter]
     rw [h1,hsum_imgZ]
     refine sum_congr rfl fun k _=>if_congr ((G.adj_comm _ _).trans (m.hZX k i)) rfl rfl
    rw [hYsum,hZsum] at hs;exact hs
   have hwDeg_fY : ∀ j : Fin q,w b1+w v1 +
     (∑ i : Fin p,if i.1≤j.1 then w (m.fX i) else 0) +
     (∑ k : Fin r,if j.1≤k.1 then w (m.fZ k) else 0)=δ:=by
    intro j
    have hjY : m.fY j∈Y1:=hfY_mem j
    rw [← hreg (m.fY j) (hY1S hjY)]
    have hpt : ∀ s∈S,(if s=b1 then w s else 0)+(if s=v1 then w s else 0) +
      (if s∈X1∧G.Adj (m.fY j) s then w s else 0)+(if s∈Z1∧G.Adj (m.fY j) s then w s else 0) =
      (if G.Adj (m.fY j) s then w s else 0):=by
     intro s hs
     rcases hScov s hs with h | h | h | h | h
     ·have hsnX : ¬ (s∈X1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hNX1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hNZ1 h e.1
      have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hdisj_NR h (e ▸ hv1R)
      rw [if_neg hsnv,if_neg hsnX,if_neg hsnZ]
      rcases hN3 s h with rfl | rfl | rfl
      ·rw [if_neg ha1b1,if_neg (fun e=>(hY1adj _ hjY).2.2.1 e.symm)];ring
      ·rw [if_pos rfl,if_pos (hY1adj _ hjY).1.symm];ring
      ·rw [if_neg hb1c1.symm,if_neg (fun e=>(hY1adj _ hjY).2.2.2.1 e.symm)];ring
     ·have hsnX : ¬ (s∈X1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hRX1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hRZ1 h e.1
      have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hdisj_NR hb1N (e.symm ▸ h)
      rw [if_neg hsnb,if_neg hsnX,if_neg hsnZ]
      rcases hR4 s h with rfl | rfl | rfl | rfl
      ·rw [if_neg hv1x.symm,if_neg (fun e=>(hY1adj _ hjY).2.2.2.2.2.2 e.symm)];ring
      ·rw [if_neg hu1v1,if_neg (fun e=>(hY1adj _ hjY).2.2.2.2.1 e.symm)];ring
      ·rw [if_pos rfl,if_pos (hY1adj _ hjY).2.1.symm];ring
      ·rw [if_neg hv1w1.symm,if_neg (fun e=>(hY1adj _ hjY).2.2.2.2.2.1 e.symm)];ring
     ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNX1 hb1N (e.symm ▸ h)
      have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRX1 hv1R (e.symm ▸ h)
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_right.mp hZ1X1 h e.1
      rw [if_neg hsnb,if_neg hsnv,if_neg hsnZ];by_cases e : G.Adj (m.fY j) s<;>simp [h,e]
     ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNY1 hb1N (e.symm ▸ h)
      have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRY1 hv1R (e.symm ▸ h)
      have hsnX : ¬ (s∈X1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_right.mp hX1Y1 h e.1
      have hsnZ : ¬ (s∈Z1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hY1Z1 h e.1
      rw [if_neg hsnb,if_neg hsnv,if_neg hsnX,if_neg hsnZ,if_neg (hY1i _ hjY s h)];ring
     ·have hsnb : s≠b1:=fun e=>Finset.disjoint_left.mp hNZ1 hb1N (e.symm ▸ h)
      have hsnv : s≠v1:=fun e=>Finset.disjoint_left.mp hRZ1 hv1R (e.symm ▸ h)
      have hsnX : ¬ (s∈X1∧G.Adj (m.fY j) s):=fun e=>Finset.disjoint_left.mp hZ1X1 h e.1
      rw [if_neg hsnb,if_neg hsnv,if_neg hsnX];by_cases e : G.Adj (m.fY j) s<;>simp [h,e]
    have hs:=sum_congr rfl hpt
    simp only [sum_add_distrib,sum_ite_eq',hb1S,hv1S,↓reduceIte] at hs
    have hXsum : (∑ s∈S,if s∈X1∧G.Adj (m.fY j) s then w s else 0) =
      ∑ i : Fin p,if i.1≤j.1 then w (m.fX i) else 0:=by
     have h1 : (∑ s∈S,if s∈X1∧G.Adj (m.fY j) s then w s else 0) =
       ∑ s∈X1,if G.Adj (m.fY j) s then w s else 0:=by
      rw [← sum_filter]
      have hf : (S.filter fun s=>s∈X1∧G.Adj (m.fY j) s)=X1.filter (G.Adj (m.fY j)):=by
       ext s;simp only [mem_filter];exact ⟨fun ⟨_,h1,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨hX1S h1,h1,h2⟩⟩
      rw [hf,sum_filter]
     rw [h1,hsum_imgX]
     refine sum_congr rfl fun i _=>if_congr ((G.adj_comm _ _).trans (m.hXY i j)) rfl rfl
    have hZsum : (∑ s∈S,if s∈Z1∧G.Adj (m.fY j) s then w s else 0) =
      ∑ k : Fin r,if j.1≤k.1 then w (m.fZ k) else 0:=by
     have h1 : (∑ s∈S,if s∈Z1∧G.Adj (m.fY j) s then w s else 0) =
       ∑ s∈Z1,if G.Adj (m.fY j) s then w s else 0:=by
      rw [← sum_filter]
      have hf : (S.filter fun s=>s∈Z1∧G.Adj (m.fY j) s)=Z1.filter (G.Adj (m.fY j)):=by
       ext s;simp only [mem_filter];exact ⟨fun ⟨_,h1,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨hZ1S h1,h1,h2⟩⟩
      rw [hf,sum_filter]
     rw [h1,hsum_imgZ]
     refine sum_congr rfl fun k _=>by simp only [m.hYZ j k]
    rw [hXsum,hZsum] at hs;exact hs
   have hwyz : ∀ k : Fin r,w (m.fY ⟨k.1,by omega⟩)=w (m.fZ k):=fun k=>by
    have h0:=hwDeg_fX ⟨k.1,by omega⟩
    have h1:=hwDeg_fX ⟨k.1+1,by omega⟩
    have hdiffY : (∑ j : Fin q,if k.1≤j.1 then w (m.fY j) else 0) -
      (∑ j : Fin q,if k.1+1≤j.1 then w (m.fY j) else 0)=w (m.fY ⟨k.1,by omega⟩):=by
     rw [← Finset.sum_sub_distrib]
     have hc : ∀ j : Fin q,(if k.1≤j.1 then w (m.fY j) else 0) -
       (if k.1+1≤j.1 then w (m.fY j) else 0)=if j=⟨k.1,by omega⟩ then w (m.fY j) else 0:=fun j=>by
      by_cases hjk : j=⟨k.1,by omega⟩
      ·subst hjk;simp
      ·have hv : j.1≠k.1:=fun e=>hjk (Fin.ext e)
       rw [if_neg hjk];by_cases hle : k.1≤j.1
       ·rw [if_pos hle,if_pos (by omega)];ring
       ·rw [if_neg hle,if_neg (by omega)];ring
     rw [sum_congr rfl fun j _=>hc j,sum_ite_eq',if_pos (mem_univ _)]
    have hdiffZ : (∑ t : Fin r,if t.1 < k.1+1 then w (m.fZ t) else 0) -
      (∑ t : Fin r,if t.1 < k.1 then w (m.fZ t) else 0)=w (m.fZ k):=by
     rw [← Finset.sum_sub_distrib]
     have hc : ∀ t : Fin r,(if t.1 < k.1+1 then w (m.fZ t) else 0) -
       (if t.1 < k.1 then w (m.fZ t) else 0)=if t=k then w (m.fZ t) else 0:=fun t=>by
      by_cases htk : t=k
      ·subst htk;simp
      ·have hv : t.1≠k.1:=fun e=>htk (Fin.ext e)
       rw [if_neg htk];by_cases hlt : t.1 < k.1
       ·rw [if_pos (by omega),if_pos hlt];ring
       ·rw [if_neg (by omega),if_neg hlt];ring
     rw [sum_congr rfl fun t _=>hc t,sum_ite_eq',if_pos (mem_univ _)]
    linarith
   have hwxz : ∀ k : Fin r,w (m.fX ⟨k.1+1,by omega⟩)=w (m.fZ k):=fun k=>by
    have h0:=hwDeg_fY ⟨k.1,by omega⟩
    have h1:=hwDeg_fY ⟨k.1+1,by omega⟩
    have hdiffX : (∑ i : Fin p,if i.1≤k.1+1 then w (m.fX i) else 0) -
      (∑ i : Fin p,if i.1≤k.1 then w (m.fX i) else 0)=w (m.fX ⟨k.1+1,by omega⟩):=by
     rw [← Finset.sum_sub_distrib]
     have hc : ∀ i : Fin p,(if i.1≤k.1+1 then w (m.fX i) else 0) -
       (if i.1≤k.1 then w (m.fX i) else 0)=if i=⟨k.1+1,by omega⟩ then w (m.fX i) else 0:=fun i=>by
      by_cases hik : i=⟨k.1+1,by omega⟩
      ·subst hik;simp
      ·have hv : i.1≠k.1+1:=fun e=>hik (Fin.ext e)
       rw [if_neg hik];by_cases hle : i.1≤k.1
       ·rw [if_pos (by omega),if_pos hle];ring
       ·rw [if_neg (by omega),if_neg hle];ring
     rw [sum_congr rfl fun i _=>hc i,sum_ite_eq',if_pos (mem_univ _)]
    have hdiffZ : (∑ t : Fin r,if k.1≤t.1 then w (m.fZ t) else 0) -
      (∑ t : Fin r,if k.1+1≤t.1 then w (m.fZ t) else 0)=w (m.fZ k):=by
     rw [← Finset.sum_sub_distrib]
     have hc : ∀ t : Fin r,(if k.1≤t.1 then w (m.fZ t) else 0) -
       (if k.1+1≤t.1 then w (m.fZ t) else 0)=if t=k then w (m.fZ t) else 0:=fun t=>by
      by_cases htk : t=k
      ·subst htk;simp
      ·have hv : t.1≠k.1:=fun e=>htk (Fin.ext e)
       rw [if_neg htk];by_cases hle : k.1≤t.1
       ·rw [if_pos hle,if_pos (by omega)];ring
       ·rw [if_neg hle,if_neg (by omega)];ring
     rw [sum_congr rfl fun t _=>hc t,sum_ite_eq',if_pos (mem_univ _)]
    linarith
   have hwX1_sum : (∑ t∈X1,w t)=w (m.fX ⟨0,by omega⟩)+∑ t∈Z1,w t:=by
    rw [hsum_imgX,hsum_imgZ]
    subst p
    rw [Fin.sum_univ_succ]
    congr 1;refine sum_congr rfl fun k _=>hwxz k
   have hwY1_sum : (∑ t∈Y1,w t)=(∑ t∈Z1,w t)+w (m.fY ⟨r,by omega⟩):=by
    rw [hsum_imgY,hsum_imgZ]
    subst q
    rw [Fin.sum_univ_castSucc]
    congr 1;refine sum_congr rfl fun k _=>hwyz k
   have hdeg0:=hwDeg_fX ⟨0,by omega⟩
   have hYall : (∑ j : Fin q,if (0 : ℕ)≤j.1 then w (m.fY j) else 0)=∑ t∈Y1,w t:=by
    rw [hsum_imgY]
    refine sum_congr rfl fun j _=>by simp
   have hZnone : (∑ k : Fin r,if k.1 < (0 : ℕ) then w (m.fZ k) else 0)=0:=by simp
   rw [hYall,hZnone] at hdeg0
   have hdegr:=hwDeg_fY ⟨r,by omega⟩
   have hXall : (∑ i : Fin p,if i.1≤r then w (m.fX i) else 0)=∑ t∈X1,w t:=by
    rw [hsum_imgX]
    refine sum_congr rfl fun i _=>by rw [if_pos (by have:=i.2;omega)]
   have hZnone2 : (∑ k : Fin r,if r≤k.1 then w (m.fZ k) else 0)=0:=by
    refine sum_eq_zero fun k _=>by rw [if_neg (by have:=k.2;omega)]
   rw [hXall,hZnone2] at hdegr
   have hle1 : w x≤w (m.fX ⟨0,by omega⟩):=hx_min _ (hX1S (hfX_mem ⟨0,by omega⟩))
   have hle2 : w x≤w (m.fY ⟨r,by omega⟩):=hx_min _ (hY1S (hfY_mem ⟨r,by omega⟩))
   linarith [hw_pos x hxS,hwa1,hwb1,hwc1,hwu1,hwv1,hw123]
  have hq_eq : q=r:=by omega
  subst p;subst q
  classical
  have hinvX : ∀ s∈X1,∃ i : Fin (r+1),m.fX i=s:=fun s hs=>by
   rw [← m.hX_eq] at hs;rcases mem_image.mp hs with ⟨i,_,hi⟩;exact ⟨i,hi⟩
  have hinvY : ∀ s∈Y1,∃ j : Fin r,m.fY j=s:=fun s hs=>by
   rw [← m.hY_eq] at hs;rcases mem_image.mp hs with ⟨j,_,hj⟩;exact ⟨j,hj⟩
  have hinvZ : ∀ s∈Z1,∃ k : Fin r,m.fZ k=s:=fun s hs=>by
   rw [← m.hZ_eq] at hs;rcases mem_image.mp hs with ⟨k,_,hk⟩;exact ⟨k,hk⟩
  let φ : V→ Fin (3*r+2) ⊕ (Bool × Fin 3) ⊕ Bool:=fun s =>
   if s=x then Sum.inr (Sum.inr false)
   else if s=a1 then Sum.inr (Sum.inl (false,0))
   else if s=b1 then Sum.inr (Sum.inl (false,1))
   else if s=c1 then Sum.inr (Sum.inl (false,2))
   else if s=u1 then Sum.inr (Sum.inl (true,0))
   else if s=v1 then Sum.inr (Sum.inl (true,1))
   else if s=w1 then Sum.inr (Sum.inl (true,2))
   else if hx : s∈X1 then Sum.inl ⟨(hinvX s hx).choose.1,by have:=(hinvX s hx).choose.2;omega⟩
   else if hy : s∈Y1 then Sum.inl ⟨r+1+(hinvY s hy).choose.1,by have:=(hinvY s hy).choose.2;omega⟩
   else if hz : s∈Z1 then Sum.inl ⟨2*r+2+(hinvZ s hz).choose.1,by have:=(hinvZ s hz).choose.2;omega⟩
   else Sum.inr (Sum.inr false)
  have hxR : x∈d.R:=by
   have ha' : d.a∈S.filter (G.Adj x):=d.hNx ▸ d.haNx
   have hb' : d.b∈S.filter (G.Adj x):=d.hNx ▸ d.hbNx
   rw [d.hR_def]
   exact mem_filter.mpr ⟨hxS,Or.inl ⟨(mem_filter.mp ha').2.symm,(mem_filter.mp hb').2.symm⟩⟩
  have hneNR : ∀ s∈d.Nx,∀ t∈d.R,s≠t:=fun s hs t ht h=>Finset.disjoint_left.mp hdisj_NR hs (h ▸ ht)
  have hφ_x : φ x=Sum.inr (Sum.inr false):=by simp [φ]
  have hφ_a1 : φ a1=Sum.inr (Sum.inl (false,0)):=by simp [φ,hneNR a1 ha1N x hxR]
  have hφ_b1 : φ b1=Sum.inr (Sum.inl (false,1)):=by simp [φ,hneNR b1 hb1N x hxR,ha1b1.symm]
  have hφ_c1 : φ c1=Sum.inr (Sum.inl (false,2)):=by simp [φ,hneNR c1 hc1N x hxR,ha1c1.symm,hb1c1.symm]
  have hφ_u1 : φ u1=Sum.inr (Sum.inl (true,0)):=by
   simp [φ,hu1x,(hneNR a1 ha1N u1 hu1R).symm,(hneNR b1 hb1N u1 hu1R).symm,(hneNR c1 hc1N u1 hu1R).symm]
  have hφ_v1 : φ v1=Sum.inr (Sum.inl (true,1)):=by
   simp [φ,hv1x,(hneNR a1 ha1N v1 hv1R).symm,(hneNR b1 hb1N v1 hv1R).symm,(hneNR c1 hc1N v1 hv1R).symm,hu1v1.symm]
  have hφ_w1 : φ w1=Sum.inr (Sum.inl (true,2)):=by
   simp [φ,hw1x,(hneNR a1 ha1N w1 hw1R).symm,(hneNR b1 hb1N w1 hw1R).symm,(hneNR c1 hc1N w1 hw1R).symm,hu1w1.symm,hv1w1.symm]
  have hφ_fX : ∀ i : Fin (r+1),φ (m.fX i)=Sum.inl ⟨i.1,by omega⟩:=fun i=>by
   have hm:=hfX_mem i
   have h1 : m.fX i≠x:=fun e=>Finset.disjoint_left.mp hRX1 hxR (e ▸ hm)
   have h2 : m.fX i≠a1:=fun e=>Finset.disjoint_left.mp hNX1 ha1N (e ▸ hm)
   have h3 : m.fX i≠b1:=fun e=>Finset.disjoint_left.mp hNX1 hb1N (e ▸ hm)
   have h4 : m.fX i≠c1:=fun e=>Finset.disjoint_left.mp hNX1 hc1N (e ▸ hm)
   have h5 : m.fX i≠u1:=fun e=>Finset.disjoint_left.mp hRX1 hu1R (e ▸ hm)
   have h6 : m.fX i≠v1:=fun e=>Finset.disjoint_left.mp hRX1 hv1R (e ▸ hm)
   have h7 : m.fX i≠w1:=fun e=>Finset.disjoint_left.mp hRX1 hw1R (e ▸ hm)
   dsimp only [φ]
   rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,dif_pos hm]
   congr 1;apply Fin.ext;dsimp
   exact congrArg Fin.val (m.hfX_inj (hinvX (m.fX i) hm).choose_spec)
  have hφ_fY : ∀ j : Fin r,φ (m.fY j)=Sum.inl ⟨r+1+j.1,by omega⟩:=fun j=>by
   have hm:=hfY_mem j
   have h1 : m.fY j≠x:=fun e=>Finset.disjoint_left.mp hRY1 hxR (e ▸ hm)
   have h2 : m.fY j≠a1:=fun e=>Finset.disjoint_left.mp hNY1 ha1N (e ▸ hm)
   have h3 : m.fY j≠b1:=fun e=>Finset.disjoint_left.mp hNY1 hb1N (e ▸ hm)
   have h4 : m.fY j≠c1:=fun e=>Finset.disjoint_left.mp hNY1 hc1N (e ▸ hm)
   have h5 : m.fY j≠u1:=fun e=>Finset.disjoint_left.mp hRY1 hu1R (e ▸ hm)
   have h6 : m.fY j≠v1:=fun e=>Finset.disjoint_left.mp hRY1 hv1R (e ▸ hm)
   have h7 : m.fY j≠w1:=fun e=>Finset.disjoint_left.mp hRY1 hw1R (e ▸ hm)
   have h8 : m.fY j∉X1:=Finset.disjoint_right.mp hX1Y1 hm
   dsimp only [φ]
   rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,dif_neg h8,dif_pos hm]
   congr 1;apply Fin.ext;dsimp
   have:=congrArg Fin.val (m.hfY_inj (hinvY (m.fY j) hm).choose_spec);omega
  have hφ_fZ : ∀ k : Fin r,φ (m.fZ k)=Sum.inl ⟨2*r+2+k.1,by omega⟩:=fun k=>by
   have hm:=hfZ_mem k
   have h1 : m.fZ k≠x:=fun e=>Finset.disjoint_left.mp hRZ1 hxR (e ▸ hm)
   have h2 : m.fZ k≠a1:=fun e=>Finset.disjoint_left.mp hNZ1 ha1N (e ▸ hm)
   have h3 : m.fZ k≠b1:=fun e=>Finset.disjoint_left.mp hNZ1 hb1N (e ▸ hm)
   have h4 : m.fZ k≠c1:=fun e=>Finset.disjoint_left.mp hNZ1 hc1N (e ▸ hm)
   have h5 : m.fZ k≠u1:=fun e=>Finset.disjoint_left.mp hRZ1 hu1R (e ▸ hm)
   have h6 : m.fZ k≠v1:=fun e=>Finset.disjoint_left.mp hRZ1 hv1R (e ▸ hm)
   have h7 : m.fZ k≠w1:=fun e=>Finset.disjoint_left.mp hRZ1 hw1R (e ▸ hm)
   have h8 : m.fZ k∉X1:=Finset.disjoint_left.mp hZ1X1 hm
   have h9 : m.fZ k∉Y1:=Finset.disjoint_right.mp hY1Z1 hm
   dsimp only [φ]
   rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,dif_neg h8,dif_neg h9,dif_pos hm]
   congr 1;apply Fin.ext;dsimp
   have:=congrArg Fin.val (m.hfZ_inj (hinvZ (m.fZ k) hm).choose_spec);omega
  have hS_cases : ∀ s∈S,s=x∨s=a1∨s=b1∨s=c1∨s=u1∨s=v1∨s=w1 ∨
    (∃ i : Fin (r+1),s=m.fX i)∨(∃ j : Fin r,s=m.fY j)∨(∃ k : Fin r,s=m.fZ k):=by
   intro s hs
   rcases hScov s hs with h | h | h | h | h
   ·rcases hN3 s h with rfl | rfl | rfl;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr (Or.inl rfl));exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
   ·rcases hR4 s h with rfl | rfl | rfl | rfl;exact Or.inl rfl;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
   ·rcases hinvX s h with ⟨i,hi⟩;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi.symm⟩)))))))
   ·rcases hinvY s h with ⟨j,hj⟩;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj.symm⟩))))))))
   ·rcases hinvZ s h with ⟨k,hk⟩;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,hk.symm⟩))))))))
  have hmod_XY : ∀ (i : Fin (r+1)) (j : Fin r),
    vegaAdj r (Sum.inl ⟨i.1,by omega⟩) (Sum.inl ⟨r+1+j.1,by omega⟩)↔i.1≤j.1:=fun i j=>by
   simp only [vegaAdj]
   have h1 : (r+1+j.1+(3*r+2) - i.1) % (3*r+2)=r+1+j.1 - i.1:=by
    have hsub : r+1+j.1+(3*r+2) - i.1=(r+1+j.1 - i.1)+(3*r+2):=by omega
    rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [h1];omega
  have hmod_YZ : ∀ (j : Fin r) (k : Fin r),
    vegaAdj r (Sum.inl ⟨r+1+j.1,by omega⟩) (Sum.inl ⟨2*r+2+k.1,by omega⟩)↔j.1≤k.1:=fun j k=>by
   simp only [vegaAdj]
   have h1 : (2*r+2+k.1+(3*r+2) - (r+1+j.1)) % (3*r+2)=r+1+k.1 - j.1:=by
    have hsub : 2*r+2+k.1+(3*r+2) - (r+1+j.1)=(r+1+k.1 - j.1)+(3*r+2):=by omega
    rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [h1];omega
  have hmod_ZX : ∀ (k : Fin r) (i : Fin (r+1)),
    vegaAdj r (Sum.inl ⟨2*r+2+k.1,by omega⟩) (Sum.inl ⟨i.1,by omega⟩)↔k.1 < i.1:=fun k i=>by
   simp only [vegaAdj]
   have h1 : (i.1+(3*r+2) - (2*r+2+k.1)) % (3*r+2)=r+i.1 - k.1:=by
    have hsub : i.1+(3*r+2) - (2*r+2+k.1)=r+i.1 - k.1:=by omega
    rw [hsub,Nat.mod_eq_of_lt (by omega)]
   rw [h1];omega
  have hmod_same : ∀ (a b : Fin (3*r+2)),(a.1≤r∧b.1≤r) ∨
    (r+1≤a.1∧a.1≤2*r∧r+1≤b.1∧b.1≤2*r) ∨
    (2*r+2≤a.1∧2*r+2≤b.1)→ ¬ vegaAdj r (Sum.inl a) (Sum.inl b):=fun a b h=>by
   simp only [vegaAdj];rintro ⟨h1,h2⟩
   by_cases hab : a.1≤b.1
   ·have he : (b.1+(3*r+2) - a.1) % (3*r+2)=b.1 - a.1:=by
     have hsub : b.1+(3*r+2) - a.1=(b.1 - a.1)+(3*r+2):=by omega
     rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [he] at h1 h2;rcases h with ⟨_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩<;>omega
   ·have he : (b.1+(3*r+2) - a.1) % (3*r+2)=b.1+(3*r+2) - a.1:=Nat.mod_eq_of_lt (by omega)
    rw [he] at h1 h2;rcases h with ⟨_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩<;>omega
  have hxa1 : G.Adj x a1:=by rw [d.hNx] at ha1N;exact (mem_filter.mp ha1N).2
  have hxb1 : G.Adj x b1:=by rw [d.hNx] at hb1N;exact (mem_filter.mp hb1N).2
  have hxc1 : G.Adj x c1:=by rw [d.hNx] at hc1N;exact (mem_filter.mp hc1N).2
  refine ⟨r,⟨{
   hq:=hr_pos,
   φ:=φ,
   hinj:=fun s1 hs1 s2 hs2 hφ=>by
    rcases hS_cases s1 hs1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨i1,h1⟩ | ⟨j1,h1⟩ | ⟨k1,h1⟩ <;>
    rcases hS_cases s2 hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | ⟨i2,h2⟩ | ⟨j2,h2⟩ | ⟨k2,h2⟩
    all_goals subst s1;subst s2
    all_goals simp only [hφ_x,hφ_a1,hφ_b1,hφ_c1,hφ_u1,hφ_v1,hφ_w1,hφ_fX,hφ_fY,hφ_fZ] at hφ
    all_goals first | rfl | (exfalso;cases hφ) |
     (have hv:=congrArg Fin.val (Sum.inl.inj hφ);dsimp at hv;exact congrArg m.fX (Fin.ext (by omega))) |
     (have hv:=congrArg Fin.val (Sum.inl.inj hφ);dsimp at hv;exact congrArg m.fY (Fin.ext (by omega))) |
     (have hv:=congrArg Fin.val (Sum.inl.inj hφ);dsimp at hv;exact congrArg m.fZ (Fin.ext (by omega))) |
     (exfalso;have hv:=congrArg Fin.val (Sum.inl.inj hφ);dsimp at hv;omega)
   ,
   hAdj:=fun s1 hs1 s2 hs2=>by
    have hsym_goal : ∀ u v : V,(G.Adj u v↔vegaAdj r (φ u) (φ v))→ (G.Adj v u↔vegaAdj r (φ v) (φ u)) :=
     fun u v h=>by rw [adj_comm,vegaAdj_symm];exact h
    rcases hS_cases s1 hs1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨i1,h1⟩ | ⟨j1,h1⟩ | ⟨k1,h1⟩ <;>
    rcases hS_cases s2 hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | ⟨i2,h2⟩ | ⟨j2,h2⟩ | ⟨k2,h2⟩
    all_goals subst s1;subst s2
    all_goals simp only [hφ_x,hφ_a1,hφ_b1,hφ_c1,hφ_u1,hφ_v1,hφ_w1,hφ_fX,hφ_fY,hφ_fZ]
    ·simp [vegaAdj]
    ·simp [vegaAdj,hxa1]
    ·simp [vegaAdj,hxb1]
    ·simp [vegaAdj,hxc1]
    ·simp [vegaAdj,d.hR_ind x hxR u1 hu1R]
    ·simp [vegaAdj,d.hR_ind x hxR v1 hv1R]
    ·simp [vegaAdj,d.hR_ind x hxR w1 hw1R]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.2.2.2.2.2]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.2.2.2.2.2]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.2.2.2.2.2]
    ·simp [vegaAdj,hxa1.symm]
    ·simp [vegaAdj]
    ·simp [vegaAdj,hNx_ind a1 ha1N b1 hb1N]
    ·simp [vegaAdj,hNx_ind a1 ha1N c1 hc1N]
    ·simp [vegaAdj,hna1u1]
    ·simp [vegaAdj,ha1v1]
    ·simp [vegaAdj,ha1w1]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.2.1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.2.1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·simp [vegaAdj,hxb1.symm]
    ·simp [vegaAdj,hNx_ind b1 hb1N a1 ha1N]
    ·simp [vegaAdj]
    ·simp [vegaAdj,hNx_ind b1 hb1N c1 hc1N]
    ·simp [vegaAdj,hb1u1]
    ·simp [vegaAdj,hnb1v1]
    ·simp [vegaAdj,hb1w1]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.2.1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.2.2.1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·simp [vegaAdj,hxc1.symm]
    ·simp [vegaAdj,hNx_ind c1 hc1N a1 ha1N]
    ·simp [vegaAdj,hNx_ind c1 hc1N b1 hb1N]
    ·simp [vegaAdj]
    ·simp [vegaAdj,hc1u1]
    ·simp [vegaAdj,hc1v1]
    ·simp [vegaAdj,hnc1w1]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.2.2.1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.2.2.1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·simp [vegaAdj,d.hR_ind u1 hu1R x hxR]
    ·rw [adj_comm];simp [vegaAdj,hna1u1]
    ·simp [vegaAdj,hb1u1.symm]
    ·simp [vegaAdj,hc1u1.symm]
    ·simp [vegaAdj]
    ·simp [vegaAdj,d.hR_ind u1 hu1R v1 hv1R]
    ·simp [vegaAdj,d.hR_ind u1 hu1R w1 hw1R]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.2.2.2.1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.2.2.2.1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·simp [vegaAdj,d.hR_ind v1 hv1R x hxR]
    ·simp [vegaAdj,ha1v1.symm]
    ·rw [adj_comm];simp [vegaAdj,hnb1v1]
    ·simp [vegaAdj,hc1v1.symm]
    ·simp [vegaAdj,d.hR_ind v1 hv1R u1 hu1R]
    ·simp [vegaAdj]
    ·simp [vegaAdj,d.hR_ind v1 hv1R w1 hw1R]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.2.2.2.1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.2.2.2.2.1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·simp [vegaAdj,d.hR_ind w1 hw1R x hxR]
    ·simp [vegaAdj,ha1w1.symm]
    ·simp [vegaAdj,hb1w1.symm]
    ·rw [adj_comm];simp [vegaAdj,hnc1w1]
    ·simp [vegaAdj,d.hR_ind w1 hw1R u1 hu1R]
    ·simp [vegaAdj,d.hR_ind w1 hw1R v1 hv1R]
    ·simp [vegaAdj]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i2)).2.2.2.2.2.1,show i2.1≤r by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j2)).2.2.2.2.2.1,show ¬ (r+1+j2.1≤r) by omega,show r+1+j2.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k2)).2.1,show ¬ (2*r+2+k2.1≤r) by omega,show ¬ (2*r+2+k2.1≤2*r+1) by omega]
    ·rw [adj_comm];simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.2.2.2.2.2]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i1)).1.symm,show i1.1≤r by omega]
    ·rw [adj_comm];simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.2.1,show i1.1≤r by omega]
    ·rw [adj_comm];simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.2.2.1,show i1.1≤r by omega]
    ·simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.1.symm,show i1.1≤r by omega]
    ·rw [adj_comm];simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.2.2.2.1,show i1.1≤r by omega]
    ·rw [adj_comm];simp [vegaAdj,(hX1adj _ (hfX_mem i1)).2.2.2.2.2.1,show i1.1≤r by omega]
    ·exact ⟨fun h=>(hX1i _ (hfX_mem i1) _ (hfX_mem i2) h).elim,
         fun h=>(hmod_same _ _ (Or.inl ⟨by dsimp;omega,by dsimp;omega⟩) h).elim⟩
    ·rw [m.hXY i1 j2,hmod_XY i1 j2]
    ·rw [adj_comm,m.hZX k2 i1,vegaAdj_symm,hmod_ZX k2 i1]
    ·rw [adj_comm];simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.2.2.2.2.2]
    ·rw [adj_comm];simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.2.1,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j1)).1.symm,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·rw [adj_comm];simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.2.2.1,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·rw [adj_comm];simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.2.2.2.1,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.1.symm,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·rw [adj_comm];simp [vegaAdj,(hY1adj _ (hfY_mem j1)).2.2.2.2.2.1,show ¬ (r+1+j1.1≤r) by omega,show r+1+j1.1≤2*r+1 by omega]
    ·rw [adj_comm,m.hXY i2 j1,vegaAdj_symm,hmod_XY i2 j1]
    ·exact ⟨fun h=>(hY1i _ (hfY_mem j1) _ (hfY_mem j2) h).elim,
         fun h=>(hmod_same _ _ (Or.inr (Or.inl ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩)) h).elim⟩
    ·rw [m.hYZ j1 k2,hmod_YZ j1 k2]
    ·rw [adj_comm];simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.2.2.2.2.2]
    ·rw [adj_comm];simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.2.1,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·rw [adj_comm];simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.2.2.1,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).1.symm,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·rw [adj_comm];simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.2.2.2.1,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·rw [adj_comm];simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.2.2.2.2.1,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·simp [vegaAdj,(hZ1adj _ (hfZ_mem k1)).2.1.symm,show ¬ (2*r+2+k1.1≤r) by omega,show ¬ (2*r+2+k1.1≤2*r+1) by omega]
    ·rw [m.hZX k1 i2,hmod_ZX k1 i2]
    ·rw [adj_comm,m.hYZ j2 k1,vegaAdj_symm,hmod_YZ j2 k1]
    ·exact ⟨fun h=>(hZ1i _ (hfZ_mem k1) _ (hfZ_mem k2) h).elim,
         fun h=>(hmod_same _ _ (Or.inr (Or.inr ⟨by dsimp;omega,by dsimp;omega⟩)) h).elim⟩
   ,
   hSurj:=fun t=>by
    constructor
    ·intro ht
     rcases t with k | ⟨b,c⟩ | b
     ·simp only [vegaPresent,Bool.true_eq_false,false_or] at ht
      by_cases h1 : k.1≤r
      ·exact ⟨m.fX ⟨k.1,by omega⟩,hX1S (hfX_mem _),by rw [hφ_fX]⟩
      ·by_cases h2 : k.1≤2*r
       ·exact ⟨m.fY ⟨k.1 - (r+1),by omega⟩,hY1S (hfY_mem _),by rw [hφ_fY];congr 1;apply Fin.ext;dsimp;omega⟩
       ·exact ⟨m.fZ ⟨k.1 - (2*r+2),by omega⟩,hZ1S (hfZ_mem _),by rw [hφ_fZ];congr 1;apply Fin.ext;dsimp;omega⟩
     ·cases b<;>fin_cases c
      ·exact ⟨a1,ha1S,hφ_a1⟩
      ·exact ⟨b1,hb1S,hφ_b1⟩
      ·exact ⟨c1,hc1S,hφ_c1⟩
      ·exact ⟨u1,hu1S,hφ_u1⟩
      ·exact ⟨v1,hv1S,hφ_v1⟩
      ·exact ⟨w1,hw1S,hφ_w1⟩
     ·cases b
      ·exact ⟨x,hxS,hφ_x⟩
      ·simp [vegaPresent] at ht
    ·rintro ⟨s,hsS,rfl⟩
     rcases hS_cases s hsS with h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨i,h1⟩ | ⟨j,h1⟩ | ⟨k,h1⟩
     all_goals subst s
     all_goals simp only [hφ_x,hφ_a1,hφ_b1,hφ_c1,hφ_u1,hφ_v1,hφ_w1,hφ_fX,hφ_fY,hφ_fZ,vegaPresent]
     all_goals first | trivial | (right;omega)
  }⟩⟩
 have hX_adj : ∀ t∈d.X,G.Adj d.a t∧G.Adj d.u t∧¬ G.Adj d.b t∧¬ G.Adj d.c t∧¬ G.Adj d.v t∧¬ G.Adj d.w0 t∧¬ G.Adj x t :=
  fun t ht=>⟨by rw [d.hX_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2,
   d.hClaim5_X t ht,d.hClaim8_BX d.b hbB t ht,d.hClaim8_CX d.c hcC t ht,d.hClaim8_VX d.v d.hvV t ht,
   d.hClaim8_WX d.w0 d.hwW t ht,fun h=>by
    rw [d.hX_def] at ht;exact hMax.1 x hxS d.a haS t (hX_sub (d.hX_def ▸ ht)) ⟨hxa,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩⟩
 have hY_adj : ∀ t∈d.Y,G.Adj d.b t∧G.Adj d.v t∧¬ G.Adj d.a t∧¬ G.Adj d.c t∧¬ G.Adj d.u t∧¬ G.Adj d.w0 t∧¬ G.Adj x t :=
  fun t ht=>⟨by rw [d.hY_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2,
   d.hClaim5_Y t ht,d.hClaim8_AY d.a haA t ht,d.hClaim8_CY d.c hcC t ht,d.hClaim8_UY d.u d.huU t ht,
   d.hClaim8_WY d.w0 d.hwW t ht,fun h=>by
    rw [d.hY_def] at ht;exact hMax.1 x hxS d.b hbS t (hY_sub (d.hY_def ▸ ht)) ⟨hxb,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩⟩
 have hZ_adj : ∀ t∈d.Z,G.Adj d.c t∧G.Adj d.w0 t∧¬ G.Adj d.a t∧¬ G.Adj d.b t∧¬ G.Adj d.u t∧¬ G.Adj d.v t∧¬ G.Adj x t :=
  fun t ht=>⟨by rw [d.hZ_def] at ht;exact (mem_filter.mp (mem_sdiff.mp ht).1).2,
   d.hClaim5_Z t ht,d.hClaim8_AZ d.a haA t ht,d.hClaim8_BZ d.b hbB t ht,d.hClaim8_UZ d.u d.huU t ht,
   d.hClaim8_VZ d.v d.hvV t ht,fun h=>by
    rw [d.hZ_def] at ht;exact hMax.1 x hxS d.c hcS t (hZ_sub (d.hZ_def ▸ ht)) ⟨hxc,(mem_filter.mp (mem_sdiff.mp ht).1).2,h.symm⟩⟩
 have hux : d.u≠x:=by have h:=d.huU;rw [d.hU_def] at h;exact (mem_erase.mp h).1
 have hvx : d.v≠x:=by have h:=d.hvV;rw [d.hV_def] at h;exact (mem_erase.mp h).1
 have hwx_ne : d.w0≠x:=by have h:=d.hwW;rw [d.hW_def] at h;exact (mem_erase.mp h).1
 have huv : d.u≠d.v:=fun e=>by
  have h1:=haA;rw [d.hA_def] at h1;exact (mem_filter.mp h1).2.2.2 (e ▸ (mem_filter.mp h1).2.1)
 have huw : d.u≠d.w0:=fun e=>by
  have h1:=haA;rw [d.hA_def] at h1;exact (mem_filter.mp h1).2.2.2 (e ▸ (mem_filter.mp h1).2.2.1)
 have hvw : d.v≠d.w0:=fun e=>by
  have h1:=hbB;rw [d.hB_def] at h1;exact (mem_filter.mp h1).2.2.2 (e ▸ (mem_filter.mp h1).2.2.1)
 have hna_u : ¬ G.Adj d.a d.u:=by have h1:=haA;rw [d.hA_def] at h1;exact (mem_filter.mp h1).2.2.2
 have hnb_v : ¬ G.Adj d.b d.v:=by have h1:=hbB;rw [d.hB_def] at h1;exact (mem_filter.mp h1).2.2.2
 have hnc_w : ¬ G.Adj d.c d.w0:=by have h1:=hcC;rw [d.hC_def] at h1;exact (mem_filter.mp h1).2.2.2
 have hdisj_NX : Disjoint d.Nx d.X:=Finset.disjoint_left.mpr fun s hsN hsX=>by rw [d.hNx] at hsN;exact (hX_adj s hsX).2.2.2.2.2.2 (mem_filter.mp hsN).2
 have hdisj_NY : Disjoint d.Nx d.Y:=Finset.disjoint_left.mpr fun s hsN hsY=>by rw [d.hNx] at hsN;exact (hY_adj s hsY).2.2.2.2.2.2 (mem_filter.mp hsN).2
 have hdisj_NZ : Disjoint d.Nx d.Z:=Finset.disjoint_left.mpr fun s hsN hsZ=>by rw [d.hNx] at hsN;exact (hZ_adj s hsZ).2.2.2.2.2.2 (mem_filter.mp hsN).2
 have hdisj_RX : Disjoint d.R d.X:=Finset.disjoint_left.mpr fun s hsR hsX=>by rw [d.hX_def] at hsX;exact (mem_sdiff.mp hsX).2 hsR
 have hdisj_RY : Disjoint d.R d.Y:=Finset.disjoint_left.mpr fun s hsR hsY=>by rw [d.hY_def] at hsY;exact (mem_sdiff.mp hsY).2 hsR
 have hdisj_RZ : Disjoint d.R d.Z:=Finset.disjoint_left.mpr fun s hsR hsZ=>by rw [d.hZ_def] at hsZ;exact (mem_sdiff.mp hsZ).2 hsR
 rcases hpXYZ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
 ·exact hbuild d.a d.b d.c d.u d.v d.w0 d.haNx d.hbNx d.hcNx hab hac hbc hNx_eq3
   (hUR _ d.huU) (hVR _ d.hvV) (hWR _ d.hwW) hux hvx hwx_ne huv huw hvw hR_eq4
   hX_sub hY_sub hZ_sub d.hPart_cover hdisj_NX hdisj_NY hdisj_NZ hdisj_RX hdisj_RY hdisj_RZ
   hM_XYZ.hXY_disj hM_XYZ.hYZ_disj hM_XYZ.hZX_disj hM_XYZ.hX_ind hM_XYZ.hY_ind hM_XYZ.hZ_ind
   hX_adj hY_adj hZ_adj
   ⟨d.hClaim9_AV d.a haA d.v d.hvV,d.hClaim9_AW d.a haA d.w0 d.hwW,hna_u,
    d.hClaim9_BU d.b hbB d.u d.huU,d.hClaim9_BW d.b hbB d.w0 d.hwW,hnb_v,
    d.hClaim9_CU d.c hcC d.u d.huU,d.hClaim9_CV d.c hcC d.v d.hvV,hnc_w⟩
   hwaX hwbY hwcZ hwuX hwvY hwwZ hwabc
 ·exact hbuild d.a d.c d.b d.u d.w0 d.v d.haNx d.hcNx d.hbNx hac hab hbc.symm
   (fun s hs=>by rcases hNx_eq3 s hs with h | h | h;exact Or.inl h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h))
   (hUR _ d.huU) (hWR _ d.hwW) (hVR _ d.hvV) hux hwx_ne hvx huw huv hvw.symm
   (fun s hs=>by rcases hR_eq4 s hs with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inr (Or.inl h)))
   hX_sub hZ_sub hY_sub
   (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
   hdisj_NX hdisj_NZ hdisj_NY hdisj_RX hdisj_RZ hdisj_RY
   hM_XYZ.hZX_disj.symm hM_XYZ.hYZ_disj.symm hM_XYZ.hXY_disj.symm hM_XYZ.hX_ind hM_XYZ.hZ_ind hM_XYZ.hY_ind
   (fun t ht=>by rcases hX_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hZ_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h3,h4,h5,h6,h7⟩)
   (fun t ht=>by rcases hY_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h3,h4,h5,h6,h7⟩)
   ⟨d.hClaim9_AW d.a haA d.w0 d.hwW,d.hClaim9_AV d.a haA d.v d.hvV,hna_u,
    d.hClaim9_CU d.c hcC d.u d.huU,d.hClaim9_CV d.c hcC d.v d.hvV,hnc_w,
    d.hClaim9_BU d.b hbB d.u d.huU,d.hClaim9_BW d.b hbB d.w0 d.hwW,hnb_v⟩
   hwaX hwcZ hwbY hwuX hwwZ hwvY (by linarith)
 ·exact hbuild d.b d.a d.c d.v d.u d.w0 d.hbNx d.haNx d.hcNx hab.symm hbc hac
   (fun s hs=>by rcases hNx_eq3 s hs with h | h | h;exact Or.inr (Or.inl h);exact Or.inl h;exact Or.inr (Or.inr h))
   (hVR _ d.hvV) (hUR _ d.huU) (hWR _ d.hwW) hvx hux hwx_ne huv.symm hvw huw
   (fun s hs=>by rcases hR_eq4 s hs with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h)))
   hY_sub hX_sub hZ_sub
   (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inr h))))
   hdisj_NY hdisj_NX hdisj_NZ hdisj_RY hdisj_RX hdisj_RZ
   hM_XYZ.hXY_disj.symm hM_XYZ.hZX_disj.symm hM_XYZ.hYZ_disj.symm hM_XYZ.hY_ind hM_XYZ.hX_ind hM_XYZ.hZ_ind
   hY_adj hX_adj
   (fun t ht=>by rcases hZ_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   ⟨d.hClaim9_BU d.b hbB d.u d.huU,d.hClaim9_BW d.b hbB d.w0 d.hwW,hnb_v,
    d.hClaim9_AV d.a haA d.v d.hvV,d.hClaim9_AW d.a haA d.w0 d.hwW,hna_u,
    d.hClaim9_CV d.c hcC d.v d.hvV,d.hClaim9_CU d.c hcC d.u d.huU,hnc_w⟩
   hwbY hwaX hwcZ hwvY hwuX hwwZ (by linarith)
 ·exact hbuild d.b d.c d.a d.v d.w0 d.u d.hbNx d.hcNx d.haNx hbc hab.symm hac.symm
   (fun s hs=>by rcases hNx_eq3 s hs with h | h | h;exact Or.inr (Or.inr h);exact Or.inl h;exact Or.inr (Or.inl h))
   (hVR _ d.hvV) (hWR _ d.hwW) (hUR _ d.huU) hvx hwx_ne hux hvw huv.symm huw.symm
   (fun s hs=>by rcases hR_eq4 s hs with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inl h)))
   hY_sub hZ_sub hX_sub
   (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr (Or.inl h))))
   hdisj_NY hdisj_NZ hdisj_NX hdisj_RY hdisj_RZ hdisj_RX
   hM_XYZ.hYZ_disj hM_XYZ.hZX_disj hM_XYZ.hXY_disj hM_XYZ.hY_ind hM_XYZ.hZ_ind hM_XYZ.hX_ind
   (fun t ht=>by rcases hY_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hZ_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hX_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h3,h4,h5,h6,h7⟩)
   ⟨d.hClaim9_BW d.b hbB d.w0 d.hwW,d.hClaim9_BU d.b hbB d.u d.huU,hnb_v,
    d.hClaim9_CV d.c hcC d.v d.hvV,d.hClaim9_CU d.c hcC d.u d.huU,hnc_w,
    d.hClaim9_AV d.a haA d.v d.hvV,d.hClaim9_AW d.a haA d.w0 d.hwW,hna_u⟩
   hwbY hwcZ hwaX hwvY hwwZ hwuX (by linarith)
 ·exact hbuild d.c d.a d.b d.w0 d.u d.v d.hcNx d.haNx d.hbNx hac.symm hbc.symm hab
   (fun s hs=>by rcases hNx_eq3 s hs with h | h | h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr h);exact Or.inl h)
   (hWR _ d.hwW) (hUR _ d.huU) (hVR _ d.hvV) hwx_ne hux hvx huw.symm hvw.symm huv
   (fun s hs=>by rcases hR_eq4 s hs with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inl h))
   hZ_sub hX_sub hY_sub
   (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inl h)))
   hdisj_NZ hdisj_NX hdisj_NY hdisj_RZ hdisj_RX hdisj_RY
   hM_XYZ.hZX_disj hM_XYZ.hXY_disj hM_XYZ.hYZ_disj hM_XYZ.hZ_ind hM_XYZ.hX_ind hM_XYZ.hY_ind
   hZ_adj
   (fun t ht=>by rcases hX_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hY_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   ⟨d.hClaim9_CU d.c hcC d.u d.huU,d.hClaim9_CV d.c hcC d.v d.hvV,hnc_w,
    d.hClaim9_AW d.a haA d.w0 d.hwW,d.hClaim9_AV d.a haA d.v d.hvV,hna_u,
    d.hClaim9_BW d.b hbB d.w0 d.hwW,d.hClaim9_BU d.b hbB d.u d.huU,hnb_v⟩
   hwcZ hwaX hwbY hwwZ hwuX hwvY (by linarith)
 ·exact hbuild d.c d.b d.a d.w0 d.v d.u d.hcNx d.hbNx d.haNx hbc.symm hac.symm hab.symm
   (fun s hs=>by rcases hNx_eq3 s hs with h | h | h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h);exact Or.inl h)
   (hWR _ d.hwW) (hVR _ d.hvV) (hUR _ d.huU) hwx_ne hvx hux hvw.symm huw.symm huv.symm
   (fun s hs=>by rcases hR_eq4 s hs with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inr h));exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h))
   hZ_sub hY_sub hX_sub
   (fun s hs=>by rcases d.hPart_cover s hs with h | h | h | h | h;exact Or.inl h;exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr (Or.inr h)));exact Or.inr (Or.inr (Or.inr (Or.inl h)));exact Or.inr (Or.inr (Or.inl h)))
   hdisj_NZ hdisj_NY hdisj_NX hdisj_RZ hdisj_RY hdisj_RX
   hM_XYZ.hYZ_disj.symm hM_XYZ.hXY_disj.symm hM_XYZ.hZX_disj.symm hM_XYZ.hZ_ind hM_XYZ.hY_ind hM_XYZ.hX_ind
   (fun t ht=>by rcases hZ_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hY_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   (fun t ht=>by rcases hX_adj t ht with ⟨h1,h2,h3,h4,h5,h6,h7⟩;exact ⟨h1,h2,h4,h3,h6,h5,h7⟩)
   ⟨d.hClaim9_CV d.c hcC d.v d.hvV,d.hClaim9_CU d.c hcC d.u d.huU,hnc_w,
    d.hClaim9_BW d.b hbB d.w0 d.hwW,d.hClaim9_BU d.b hbB d.u d.huU,hnb_v,
    d.hClaim9_AW d.a haA d.w0 d.hwW,d.hClaim9_AV d.a haA d.v d.hvV,hna_u⟩
   hwcZ hwbY hwaX hwwZ hwvY hwuX (by linarith)
end OMA.R3H2.BT_M8_Charact
namespace OMA.R3H2.BT_M12_Induction
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.VegaHomInterface (vegaAndAdj vegaInnerCol)
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M4_C6Dom
open OMA.R3H2.BT_M8_Charact
open OMA.R3H2.BT_M9_GammaFacts
private def colK (q : ℕ) (k : Fin (3*q+2)) : Fin 3 :=
 if k.1≤q then 0 else if k.1≤2*q+1 then 1 else 2
private lemma colK_eq_vegaInnerCol (q : ℕ) (k : Fin (3*q+2)) :
  colK q k=vegaInnerCol q k:=rfl
private lemma vegaAdj_inl_iff_and (q : ℕ) (k l : Fin (3*q+2)) :
  vegaAdj q (Sum.inl k) (Sum.inl l)↔vegaAndAdj q k l:=Iff.rfl
private def swapYZ_code (q : ℕ) :
  (Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)→ (Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)
 | Sum.inl k =>
   if h1 : k.1≤q then Sum.inl ⟨q - k.1,by omega⟩
   else if h2 : k.1≤2*q then Sum.inl ⟨3*q+1 - (k.1 - (q+1)),by omega⟩
   else if h3 : k.1=2*q+1 then Sum.inl ⟨2*q+1,by omega⟩
   else Sum.inl ⟨2*q - (k.1 - (2*q+2)),by omega⟩
 | Sum.inr (Sum.inl (b,c))=>Sum.inr (Sum.inl (b,if c=0 then 0 else if c=1 then 2 else 1))
 | Sum.inr (Sum.inr b)=>Sum.inr (Sum.inr b)
private lemma swapYZ_code_invol (q : ℕ) (z : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool) :
  swapYZ_code q (swapYZ_code q z)=z:=by
 rcases z with k | ⟨b,c⟩ | b
 ·dsimp only [swapYZ_code]
  by_cases h1 : k.1≤q
  ·rw [dif_pos h1];dsimp only [swapYZ_code];rw [dif_pos (by omega)]
   congr 1;apply Fin.ext;dsimp;omega
  ·rw [dif_neg h1]
   by_cases h2 : k.1≤2*q
   ·rw [dif_pos h2];dsimp only [swapYZ_code]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
    congr 1;apply Fin.ext;dsimp;omega
   ·rw [dif_neg h2]
    by_cases h3 : k.1=2*q+1
    ·rw [dif_pos h3];dsimp only [swapYZ_code]
     rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1;apply Fin.ext;dsimp;omega
    ·rw [dif_neg h3];dsimp only [swapYZ_code]
     have hk:=k.2
     rw [dif_neg (by omega),dif_pos (by omega)]
     congr 1;apply Fin.ext;dsimp;omega
 ·dsimp only [swapYZ_code];fin_cases c<;>rfl
 ·rfl
private lemma swapYZ_code_adj (q : ℕ) (hq : 1≤q)
  (z1 z2 : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)
  (h1 : ∀ k : Fin (3*q+2),z1=Sum.inl k→ k.1≠2*q+1)
  (h2 : ∀ k : Fin (3*q+2),z2=Sum.inl k→ k.1≠2*q+1) :
  vegaAdj q (swapYZ_code q z1) (swapYZ_code q z2)↔vegaAdj q z1 z2:=by
 have hmod_iff : ∀ (a b : Fin (3*q+2)),a.1≠2*q+1→ b.1≠2*q+1 →
   (vegaAdj q (swapYZ_code q (Sum.inl a)) (swapYZ_code q (Sum.inl b))↔vegaAdj q (Sum.inl a) (Sum.inl b)):=by
  intro a b ha hb
  let N:=3*q+2
  have hsw : ∀ (u : Fin (3*q+2)),u.1≠2*q+1 →
    ∃ u' : Fin (3*q+2),swapYZ_code q (Sum.inl u)=Sum.inl u'∧(u'.1+u.1) % N=q:=by
   intro u hu;have hu2:=u.2
   dsimp only [swapYZ_code]
   by_cases c1 : u.1≤q
   ·rw [dif_pos c1]
    refine ⟨⟨q - u.1,by omega⟩,rfl,?_⟩
    dsimp;rw [show q - u.1+u.1=q by omega,Nat.mod_eq_of_lt (by omega)]
   ·rw [dif_neg c1]
    by_cases c2 : u.1≤2*q
    ·rw [dif_pos c2]
     refine ⟨⟨3*q+1 - (u.1 - (q+1)),by omega⟩,rfl,?_⟩
     dsimp;rw [show 3*q+1 - (u.1 - (q+1))+u.1=q+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    ·rw [dif_neg c2,dif_neg hu]
     refine ⟨⟨2*q - (u.1 - (2*q+2)),by omega⟩,rfl,?_⟩
     dsimp;rw [show 2*q - (u.1 - (2*q+2))+u.1=q+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rcases hsw a ha with ⟨a',ha',ha'sum⟩
  rcases hsw b hb with ⟨b',hb',hb'sum⟩
  have hdiff : (b'.1+N - a'.1) % N=(a.1+N - b.1) % N:=by
   have ha'2:=a'.2;have hb'2:=b'.2;have ha2:=a.2;have hb2:=b.2
   have hmod_eq : (b'.1+b.1) % N=(a'.1+a.1) % N:=hb'sum.trans ha'sum.symm
   set x:=(b'.1+N - a'.1) % N
   set y:=(a.1+N - b.1) % N
   have hxN : x < N:=Nat.mod_lt _ (by omega)
   have hyN : y < N:=Nat.mod_lt _ (by omega)
   have h1' : (x+(a'.1+b.1)) % N=(b'.1+b.1) % N:=by
    calc
     (x+(a'.1+b.1)) % N
      = (((b'.1+N - a'.1) % N) % N+(a'.1+b.1) % N) % N:=Nat.add_mod _ _ N
     _ = ((b'.1+N - a'.1) % N+(a'.1+b.1) % N) % N:=by rw [Nat.mod_mod (b'.1+N - a'.1) N]
     _ = (b'.1+N - a'.1+(a'.1+b.1)) % N:=(Nat.add_mod _ _ N).symm
     _ = (b'.1+b.1+N) % N:=by congr 1;omega
     _ = (b'.1+b.1) % N:=Nat.add_mod_right _ N
   have h2' : (y+(a'.1+b.1)) % N=(a'.1+a.1) % N:=by
    calc
     (y+(a'.1+b.1)) % N
      = (((a.1+N - b.1) % N) % N+(a'.1+b.1) % N) % N:=Nat.add_mod _ _ N
     _ = ((a.1+N - b.1) % N+(a'.1+b.1) % N) % N:=by rw [Nat.mod_mod (a.1+N - b.1) N]
     _ = (a.1+N - b.1+(a'.1+b.1)) % N:=(Nat.add_mod _ _ N).symm
     _ = (a'.1+a.1+N) % N:=by congr 1;omega
     _ = (a'.1+a.1) % N:=Nat.add_mod_right _ N
   have hxy : (x+(a'.1+b.1)) % N=(y+(a'.1+b.1)) % N:=h1'.trans (hmod_eq.trans h2'.symm)
   set k:=(a'.1+b.1) % N
   have hkN : k < N:=Nat.mod_lt _ (by omega)
   have hxy2 : (x+k) % N=(y+k) % N:=by
    calc (x+k) % N=(x % N+k % N) % N:=Nat.add_mod _ _ N
     _ = (x % N+(a'.1+b.1) % N) % N:=by rw [Nat.mod_mod (a'.1+b.1) N]
     _ = (x+(a'.1+b.1)) % N:=(Nat.add_mod _ _ N).symm
     _ = (y+(a'.1+b.1)) % N:=hxy
     _ = (y % N+(a'.1+b.1) % N) % N:=Nat.add_mod _ _ N
     _ = (y % N+k % N) % N:=by rw [Nat.mod_mod (a'.1+b.1) N]
     _ = (y+k) % N:=(Nat.add_mod _ _ N).symm
   rcases lt_or_ge (x+k) N with c1 | c1<;>rcases lt_or_ge (y+k) N with c2 | c2
   ·rw [Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt c2] at hxy2;omega
   ·rw [Nat.mod_eq_of_lt c1,show y+k=(y+k - N)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : y+k - N < N)] at hxy2;omega
   ·rw [show x+k=(x+k - N)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x+k - N < N),Nat.mod_eq_of_lt c2] at hxy2;omega
   ·rw [show x+k=(x+k - N)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x+k - N < N),
      show y+k=(y+k - N)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : y+k - N < N)] at hxy2;omega
  rw [ha',hb']
  calc vegaAdj q (Sum.inl a') (Sum.inl b')
    ↔ vegaAdj q (Sum.inl b) (Sum.inl a):=by simp only [vegaAdj];dsimp only [N] at hdiff;rw [hdiff]
   _↔vegaAdj q (Sum.inl a) (Sum.inl b):=vegaAdj_symm q _ _
 rcases z1 with k | ⟨b1,c1⟩ | b1<;>rcases z2 with l | ⟨b2,c2⟩ | b2
 ·exact hmod_iff k l (h1 k rfl) (h2 l rfl)
 ·have hk:=k.2;have hkne:=h1 k rfl
  dsimp only [swapYZ_code,vegaAdj]
  by_cases c_1 : k.1≤q
  ·rw [dif_pos c_1];dsimp only [vegaAdj];rw [if_pos (by omega),if_pos c_1];fin_cases c2<;>decide
  ·rw [dif_neg c_1]
   by_cases c_2 : k.1≤2*q
   ·rw [dif_pos c_2];dsimp only [vegaAdj]
    rw [if_neg (show ¬ (3*q+1 - (k.1 - (q+1))≤q) by omega),
      if_neg (show ¬ (3*q+1 - (k.1 - (q+1))≤2*q+1) by omega),
      if_neg c_1,if_pos (show k.1≤2*q+1 by omega)];fin_cases c2<;>decide
   ·rw [dif_neg c_2,dif_neg hkne];dsimp only [vegaAdj]
    rw [if_neg (show ¬ (2*q - (k.1 - (2*q+2))≤q) by omega),
      if_pos (show 2*q - (k.1 - (2*q+2))≤2*q+1 by omega),
      if_neg c_1,if_neg (show ¬ (k.1≤2*q+1) by omega)];fin_cases c2<;>decide
 ·simp [swapYZ_code,vegaAdj];by_cases c_1 : k.1≤q<;>simp [c_1,vegaAdj]
  by_cases c_2 : k.1≤2*q<;>simp [c_2,vegaAdj]
  by_cases c_3 : k.1=2*q+1<;>simp [c_3,vegaAdj]
 ·rw [vegaAdj_symm,vegaAdj_symm q (Sum.inr (Sum.inl (b1,c1))) (Sum.inl l)]
  have hl:=l.2;have hlne:=h2 l rfl
  dsimp only [swapYZ_code,vegaAdj]
  by_cases c_1 : l.1≤q
  ·rw [dif_pos c_1];dsimp only [vegaAdj];rw [if_pos (by omega),if_pos c_1];fin_cases c1<;>decide
  ·rw [dif_neg c_1]
   by_cases c_2 : l.1≤2*q
   ·rw [dif_pos c_2];dsimp only [vegaAdj]
    rw [if_neg (show ¬ (3*q+1 - (l.1 - (q+1))≤q) by omega),
      if_neg (show ¬ (3*q+1 - (l.1 - (q+1))≤2*q+1) by omega),
      if_neg c_1,if_pos (show l.1≤2*q+1 by omega)];fin_cases c1<;>decide
   ·rw [dif_neg c_2,dif_neg hlne];dsimp only [vegaAdj]
    rw [if_neg (show ¬ (2*q - (l.1 - (2*q+2))≤q) by omega),
      if_pos (show 2*q - (l.1 - (2*q+2))≤2*q+1 by omega),
      if_neg c_1,if_neg (show ¬ (l.1≤2*q+1) by omega)];fin_cases c1<;>decide
 ·dsimp only [swapYZ_code,vegaAdj];fin_cases c1<;>fin_cases c2<;>simp
 ·simp [swapYZ_code,vegaAdj]
 ·simp [swapYZ_code,vegaAdj];by_cases c_1 : l.1≤q<;>simp [c_1,vegaAdj]
  by_cases c_2 : l.1≤2*q<;>simp [c_2,vegaAdj]
  by_cases c_3 : l.1=2*q+1<;>simp [c_3,vegaAdj]
 ·simp [swapYZ_code,vegaAdj]
 ·simp [swapYZ_code,vegaAdj]
private def decVegaAdj (q : ℕ) (z1 z2 : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool) : Decidable (vegaAdj q z1 z2):=by
 rcases z1 with k | ⟨b1,c1⟩ | b1<;>rcases z2 with l | ⟨b2,c2⟩ | b2 <;>
  dsimp only [vegaAdj]<;>infer_instance
private def decVegaPresent (q : ℕ) (dy dg : Bool) (z : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool) :
  Decidable (vegaPresent q dy dg z):=by
 rcases z with k | ⟨b,c⟩ | b<;>dsimp only [vegaPresent]
 ·infer_instance
 ·exact isTrue trivial
 ·cases b;exact isTrue trivial;infer_instance
private instance (q : ℕ) : DecidableRel (vegaAdj q):=decVegaAdj q
private instance (q : ℕ) (dy dg : Bool) (z) : Decidable (vegaPresent q dy dg z):=decVegaPresent q dy dg z
private def perm12 : (Fin (3*1+2) ⊕ (Bool × Fin 3) ⊕ Bool)→ (Fin (3*1+2) ⊕ (Bool × Fin 3) ⊕ Bool)
 | Sum.inr (Sum.inl (false,0))=>Sum.inr (Sum.inl (false,0))
 | Sum.inr (Sum.inl (false,1))=>Sum.inl ⟨2,by decide⟩
 | Sum.inr (Sum.inl (false,2))=>Sum.inr (Sum.inl (false,2))
 | Sum.inr (Sum.inl (true,0))=>Sum.inl ⟨4,by decide⟩
 | Sum.inr (Sum.inl (true,1))=>Sum.inr (Sum.inr false)
 | Sum.inr (Sum.inl (true,2))=>Sum.inl ⟨0,by decide⟩
 | Sum.inr (Sum.inr false)=>Sum.inr (Sum.inl (true,1))
 | Sum.inr (Sum.inr true)=>Sum.inr (Sum.inr true)
 | Sum.inl ⟨0,_⟩=>Sum.inr (Sum.inl (true,2))
 | Sum.inl ⟨1,_⟩=>Sum.inl ⟨1,by decide⟩
 | Sum.inl ⟨2,_⟩=>Sum.inr (Sum.inl (false,1))
 | Sum.inl ⟨3,_⟩=>Sum.inl ⟨3,by decide⟩
 | Sum.inl ⟨4,_⟩=>Sum.inr (Sum.inl (true,0))
private lemma perm12_inj : ∀ z1 z2,vegaPresent 1 true true z1→ vegaPresent 1 true true z2 →
  perm12 z1=perm12 z2→ z1=z2:=by
 have h : ∀ z1 z2,vegaPresent 1 true true z1→ vegaPresent 1 true true z2 →
   (perm12 z1=perm12 z2↔z1=z2):=by decide
 intro z1 z2 h1 h2 heq;exact (h z1 z2 h1 h2).mp heq
private lemma perm12_adj : ∀ z1 z2,vegaPresent 1 true true z1→ vegaPresent 1 true true z2 →
  (vegaAdj 1 (perm12 z1) (perm12 z2)↔vegaAdj 1 z1 z2):=by decide
private lemma perm12_ney : ∀ z,vegaPresent 1 true true z→ perm12 z≠Sum.inr (Sum.inr true):=by decide
private lemma perm12_pres : ∀ z,vegaPresent 1 true true z→ vegaPresent 1 false true (perm12 z):=by decide
private lemma perm12_surj : ∀ z',vegaPresent 1 false true z'→ z'≠Sum.inr (Sum.inr true) →
  ∃ z,vegaPresent 1 true true z∧perm12 z=z':=by decide
private def perm13 : (Fin (3*1+2) ⊕ (Bool × Fin 3) ⊕ Bool)→ (Fin (3*1+2) ⊕ (Bool × Fin 3) ⊕ Bool)
 | Sum.inr (Sum.inl (false,0))=>Sum.inr (Sum.inl (false,0))
 | Sum.inr (Sum.inl (false,1))=>Sum.inr (Sum.inl (false,1))
 | Sum.inr (Sum.inl (false,2))=>Sum.inl ⟨4,by decide⟩
 | Sum.inr (Sum.inl (true,0))=>Sum.inl ⟨2,by decide⟩
 | Sum.inr (Sum.inl (true,1))=>Sum.inl ⟨1,by decide⟩
 | Sum.inr (Sum.inl (true,2))=>Sum.inr (Sum.inr false)
 | Sum.inr (Sum.inr false)=>Sum.inr (Sum.inl (true,2))
 | Sum.inr (Sum.inr true)=>Sum.inr (Sum.inr true)
 | Sum.inl ⟨0,_⟩=>Sum.inl ⟨0,by decide⟩
 | Sum.inl ⟨1,_⟩=>Sum.inr (Sum.inl (true,1))
 | Sum.inl ⟨2,_⟩=>Sum.inr (Sum.inl (true,0))
 | Sum.inl ⟨3,_⟩=>Sum.inl ⟨3,by decide⟩
 | Sum.inl ⟨4,_⟩=>Sum.inr (Sum.inl (false,2))
private lemma perm13_inj : ∀ dg z1 z2,vegaPresent 1 true dg z1→ vegaPresent 1 true dg z2 →
  perm13 z1=perm13 z2→ z1=z2:=by
 have h : ∀ dg z1 z2,vegaPresent 1 true dg z1→ vegaPresent 1 true dg z2 →
   (perm13 z1=perm13 z2↔z1=z2):=by decide
 intro dg z1 z2 h1 h2 heq;exact (h dg z1 z2 h1 h2).mp heq
private lemma perm13_adj : ∀ dg z1 z2,vegaPresent 1 true dg z1→ vegaPresent 1 true dg z2 →
  (vegaAdj 1 (perm13 z1) (perm13 z2)↔vegaAdj 1 z1 z2):=by decide
private lemma perm13_ney : ∀ dg z,vegaPresent 1 true dg z→ perm13 z≠Sum.inr (Sum.inr true):=by decide
private lemma perm13_pres : ∀ dg z,vegaPresent 1 true dg z→ vegaPresent 1 false dg (perm13 z):=by decide
private lemma perm13_surj : ∀ dg z',vegaPresent 1 false dg z'→ z'≠Sum.inr (Sum.inr true) →
  ∃ z,vegaPresent 1 true dg z∧perm13 z=z':=by decide
set_option maxHeartbeats 1600000 in
theorem vega_induction_step {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hMax : MaxTF G S) (hTF : TwinFree G S)
  (w : V→ ℝ) (hw_nn : ∀ s∈S,0≤w s) (hw_sum : (∑ s∈S,w s)=1)
  (hdeg : ∀ s∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj s u then w u else 0)
  (t : V) (htS : t∈S) (q : ℕ) (delY delG : Bool)
  (iso : IsVegaIso G (S.erase t) q delY delG) :
  ∃ (delY' delG' : Bool),Nonempty (IsVegaIso G S q delY' delG'):=by
 classical
 have hq : 1≤q:=iso.hq
 let S' : Finset V:=S.erase t
 have hS'sub : S'⊆S:=Finset.erase_subset t S
 let pre : ∀ z,vegaPresent q delY delG z→ V:=fun z hz=>((iso.hSurj z).mp hz).choose
 have hpre_mem : ∀ z hz,pre z hz∈S':=fun z hz=>((iso.hSurj z).mp hz).choose_spec.1
 have hpre_S : ∀ z hz,pre z hz∈S:=fun z hz=>hS'sub (hpre_mem z hz)
 have hpre_ne : ∀ z hz,pre z hz≠t:=fun z hz=>(mem_erase.mp (hpre_mem z hz)).1
 have hpre_φ : ∀ z hz,iso.φ (pre z hz)=z:=fun z hz=>((iso.hSurj z).mp hz).choose_spec.2
 have hφ_pres : ∀ s∈S',vegaPresent q delY delG (iso.φ s):=fun s hs=>(iso.hSurj (iso.φ s)).mpr ⟨s,hs,rfl⟩
 have hpre_adj : ∀ z1 h1 z2 h2,G.Adj (pre z1 h1) (pre z2 h2)↔vegaAdj q z1 z2:=fun z1 h1 z2 h2=>by
  rw [iso.hAdj _ (hpre_mem z1 h1) _ (hpre_mem z2 h2),hpre_φ z1 h1,hpre_φ z2 h2]
 let hA : Fin 3→ V:=fun c=>pre (Sum.inr (Sum.inl (false,c))) trivial
 let hB : Fin 3→ V:=fun c=>pre (Sum.inr (Sum.inl (true,c))) trivial
 let x : V:=pre (Sum.inr (Sum.inr false)) trivial
 have hA_mem : ∀ c,hA c∈S':=fun c=>hpre_mem (Sum.inr (Sum.inl (false,c))) trivial
 have hB_mem : ∀ c,hB c∈S':=fun c=>hpre_mem (Sum.inr (Sum.inl (true,c))) trivial
 have hx_mem : x∈S':=hpre_mem (Sum.inr (Sum.inr false)) trivial
 have hA_S : ∀ c,hA c∈S:=fun c=>hS'sub (hA_mem c)
 have hB_S : ∀ c,hB c∈S:=fun c=>hS'sub (hB_mem c)
 have hx_S : x∈S:=hS'sub hx_mem
 have hA_ne : ∀ c,hA c≠t:=fun c=>(mem_erase.mp (hA_mem c)).1
 have hB_ne : ∀ c,hB c≠t:=fun c=>(mem_erase.mp (hB_mem c)).1
 have hx_ne : x≠t:=(mem_erase.mp hx_mem).1
 have hA_φ : ∀ c,iso.φ (hA c)=Sum.inr (Sum.inl (false,c)):=fun c=>hpre_φ (Sum.inr (Sum.inl (false,c))) trivial
 have hB_φ : ∀ c,iso.φ (hB c)=Sum.inr (Sum.inl (true,c)):=fun c=>hpre_φ (Sum.inr (Sum.inl (true,c))) trivial
 have hx_φ : iso.φ x=Sum.inr (Sum.inr false):=hpre_φ (Sum.inr (Sum.inr false)) trivial
 have hno_sub : ∀ s∈S',(∀ u∈S',G.Adj t u→ G.Adj s u)→ ¬ G.Adj t s→ False:=fun s hs hsub hnts =>
  not_nbr_subset_of_maxTF_twinFree G S hMax hTF htS (hS'sub hs) (mem_erase.mp hs).1.symm fun u hu htu=>by
   have hut : u≠t:=(G.ne_of_adj htu).symm
   exact hsub u (mem_erase.mpr ⟨hut,hu⟩) htu
 have hc6_bad : ∀ (z1 z2 z3 z4 z5 : Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool)
   (p1 : vegaPresent q delY delG z1) (p2 : vegaPresent q delY delG z2)
   (p3 : vegaPresent q delY delG z3) (p4 : vegaPresent q delY delG z4) (p5 : vegaPresent q delY delG z5),
   z1≠z2→ z1≠z3→ z1≠z4→ z1≠z5→ z2≠z3→ z2≠z4→ z2≠z5→ z3≠z4→ z3≠z5→ z4≠z5 →
   G.Adj t (pre z1 p1)→ vegaAdj q z1 z2→ vegaAdj q z2 z3→ vegaAdj q z3 z4→ vegaAdj q z4 z5→ G.Adj (pre z5 p5) t →
   (∀ u∈S',G.Adj t u→ ¬ (vegaAdj q (iso.φ u) z2∧vegaAdj q (iso.φ u) z4)) →
   (∀ u∈S',¬ (vegaAdj q (iso.φ u) z1∧vegaAdj q (iso.φ u) z3∧vegaAdj q (iso.φ u) z5)) →
   ¬ (G.Adj t (pre z3 p3)) →
   False:=by
  intro z1 z2 z3 z4 z5 p1 p2 p3 p4 p5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 et1 e12 e23 e34 e45 e5t hno_even hno_odd hnt3
  let cyc : Fin 6→ V:=![t,pre z1 p1,pre z2 p2,pre z3 p3,pre z4 p4,pre z5 p5]
  have hcycS : ∀ i : Fin 6,cyc i∈S:=fun i=>by
   fin_cases i
   ·exact htS
   ·exact hpre_S z1 p1
   ·exact hpre_S z2 p2
   ·exact hpre_S z3 p3
   ·exact hpre_S z4 p4
   ·exact hpre_S z5 p5
  have hpre_inj : ∀ za ha zb hb,za≠zb→ pre za ha≠pre zb hb:=fun za ha zb hb hne heq =>
   hne (by rw [← hpre_φ za ha,← hpre_φ zb hb,heq])
  have hcinj : Function.Injective cyc:=by
   have hlt : ∀ i j : Fin 6,i < j→ cyc i≠cyc j:=by
    intro i j hij
    fin_cases i<;>fin_cases j<;>simp at hij<;>dsimp [cyc]
    ·exact (hpre_ne z1 p1).symm
    ·exact (hpre_ne z2 p2).symm
    ·exact (hpre_ne z3 p3).symm
    ·exact (hpre_ne z4 p4).symm
    ·exact (hpre_ne z5 p5).symm
    ·exact hpre_inj z1 p1 z2 p2 h12
    ·exact hpre_inj z1 p1 z3 p3 h13
    ·exact hpre_inj z1 p1 z4 p4 h14
    ·exact hpre_inj z1 p1 z5 p5 h15
    ·exact hpre_inj z2 p2 z3 p3 h23
    ·exact hpre_inj z2 p2 z4 p4 h24
    ·exact hpre_inj z2 p2 z5 p5 h25
    ·exact hpre_inj z3 p3 z4 p4 h34
    ·exact hpre_inj z3 p3 z5 p5 h35
    ·exact hpre_inj z4 p4 z5 p5 h45
   intro i j h
   rcases lt_trichotomy i j with hij | rfl | hij
   ·exact absurd h (hlt i j hij)
   ·rfl
   ·exact absurd h.symm (hlt j i hij)
  have hcadj : ∀ i : Fin 6,G.Adj (cyc i) (cyc (i+1)):=fun i=>by
   fin_cases i
   ·exact et1
   ·exact (hpre_adj z1 p1 z2 p2).mpr e12
   ·exact (hpre_adj z2 p2 z3 p3).mpr e23
   ·exact (hpre_adj z3 p3 z4 p4).mpr e34
   ·exact (hpre_adj z4 p4 z5 p5).mpr e45
   ·exact e5t
  rcases c6_dominates_alternating_triple G S hMax.1 w hw_nn hw_sum hdeg cyc hcycS hcinj hcadj with ⟨u,huS,hdom⟩
  by_cases hut : u=t
  ·subst hut
   rcases hdom with ⟨h0,_,_⟩ | ⟨_,h3,_⟩
   ·exact G.loopless.irrefl u h0
   ·exact hnt3 h3
  ·have huS' : u∈S':=mem_erase.mpr ⟨hut,huS⟩
   rcases hdom with ⟨h0,h2,h4⟩ | ⟨h1,h3,h5⟩
   ·dsimp [cyc] at h0 h2 h4
    rw [iso.hAdj u huS' _ (hpre_mem z2 p2),hpre_φ z2 p2] at h2
    rw [iso.hAdj u huS' _ (hpre_mem z4 p4),hpre_φ z4 p4] at h4
    exact hno_even u huS' h0.symm ⟨h2,h4⟩
   ·dsimp [cyc] at h1 h3 h5
    rw [iso.hAdj u huS' _ (hpre_mem z1 p1),hpre_φ z1 p1] at h1
    rw [iso.hAdj u huS' _ (hpre_mem z3 p3),hpre_φ z3 p3] at h3
    rw [iso.hAdj u huS' _ (hpre_mem z5 p5),hpre_φ z5 p5] at h5
    exact hno_odd u huS' ⟨h1,h3,h5⟩
 have hno_AB : ∀ c1 c2 : Fin 3,c1≠c2→ ¬ (G.Adj t (hA c1)∧G.Adj t (hB c2)):=fun c1 c2 hne ⟨h1,h2⟩ =>
  hMax.1 t htS (hA c1) (hA_S c1) (hB c2) (hB_S c2)
   ⟨h1,(hpre_adj (Sum.inr (Sum.inl (false,c1))) trivial (Sum.inr (Sum.inl (true,c2))) trivial).mpr ⟨Bool.false_ne_true,hne⟩,h2.symm⟩
 have hmiss_col_of_A : ∀ c s,s∈S'→ ∀ k,iso.φ s=Sum.inl k→ colK q k=c→ G.Adj t (hA c)→ ¬ G.Adj t s:=by
  intro c s hs k hφs hkc hta hts
  exact hMax.1 t htS (hA c) (hA_S c) s (hS'sub hs)
   ⟨hta,(iso.hAdj _ (hA_mem c) s hs).mpr (by simp only [hA_φ,hB_φ,hx_φ,hpre_φ,hφs];simp [vegaAdj,colK] at hkc ⊢;exact hkc),hts.symm⟩
 have hmiss_col_of_B : ∀ c s,s∈S'→ ∀ k,iso.φ s=Sum.inl k→ colK q k=c→ G.Adj t (hB c)→ ¬ G.Adj t s:=by
  intro c s hs k hφs hkc htb hts
  exact hMax.1 t htS (hB c) (hB_S c) s (hS'sub hs)
   ⟨htb,(iso.hAdj _ (hB_mem c) s hs).mpr (by simp only [hA_φ,hB_φ,hx_φ,hpre_φ,hφs];simp [vegaAdj,colK] at hkc ⊢;exact hkc),hts.symm⟩
 have hmiss_x_of_A : ∀ c,G.Adj t (hA c)→ ¬ G.Adj t x:=fun c hta htx =>
  hMax.1 t htS (hA c) (hA_S c) x hx_S ⟨hta,(hpre_adj (Sum.inr (Sum.inl (false,c))) trivial (Sum.inr (Sum.inr false)) trivial).mpr rfl,htx.symm⟩
 have hmiss_y_of_B : ∀ c u,u∈S'→ iso.φ u=Sum.inr (Sum.inr true)→ G.Adj t (hB c)→ ¬ G.Adj t u:=fun c u hu hφu htb htu =>
  hMax.1 t htS (hB c) (hB_S c) u (hS'sub hu) ⟨htb,(iso.hAdj _ (hB_mem c) u hu).mpr (by simp only [hA_φ,hB_φ,hx_φ,hpre_φ,hφu];rfl),htu.symm⟩
 have hcase_pairA : ∀ c1 c2 c3 : Fin 3,c1≠c2→ c1≠c3→ c2≠c3 →
   G.Adj t (hA c1)→ G.Adj t (hA c2)→ ¬ G.Adj t (hA c3) →
   (∀ c : Fin 3,¬ G.Adj t (hB c))→ False:=by
  intro c1 c2 c3 h12 h13 h23 hta1 hta2 hnta3 hnoB
  refine hno_sub (hB c3) (hB_mem c3) (fun u hu htu=>?_) (hnoB c3)
  rw [iso.hAdj _ (hB_mem c3) u hu];simp only [hA_φ,hB_φ,hx_φ,hpre_φ]
  rcases hφ : iso.φ u with k | ⟨b,c⟩ | b
  ·simp only [vegaAdj]
   change colK q k=c3
   have hne1 : colK q k≠c1:=fun h=>hmiss_col_of_A c1 u hu k hφ h hta1 htu
   have hne2 : colK q k≠c2:=fun h=>hmiss_col_of_A c2 u hu k hφ h hta2 htu
   fin_cases c1<;>fin_cases c2<;>fin_cases c3<;>(try exact (h12 rfl).elim) <;>
    (try exact (h13 rfl).elim)<;>(try exact (h23 rfl).elim) <;>
    (have:=colK q k;revert hne1 hne2;generalize colK q k=ck;fin_cases ck<;>simp)
  ·cases b
   ·simp only [vegaAdj,ne_eq,Bool.true_eq_false,not_false_eq_true,true_and]
    intro hc3;subst c3
    have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by rw [hφ,hA_φ])
    exact hnta3 (hu_eq ▸ htu)
   ·have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφ,hA_φ,hB_φ,hx_φ,hpre_φ])
    exact (hnoB c (hu_eq ▸ htu)).elim
  ·cases b
   ·have hu_eq : u=x:=iso.hinj u hu x hx_mem (by simp only [hφ,hA_φ,hB_φ,hx_φ,hpre_φ])
    exact (hmiss_x_of_A c1 hta1 (hu_eq ▸ htu)).elim
   ·simp [vegaAdj]
 have hcase_pairB : ∀ c1 c2 c3 : Fin 3,c1≠c2→ c1≠c3→ c2≠c3 →
   G.Adj t (hB c1)→ G.Adj t (hB c2)→ ¬ G.Adj t (hB c3) →
   (∀ c : Fin 3,¬ G.Adj t (hA c))→ False:=by
  intro c1 c2 c3 h12 h13 h23 htb1 htb2 hntb3 hnoA
  refine hno_sub (hA c3) (hA_mem c3) (fun u hu htu=>?_) (hnoA c3)
  rw [iso.hAdj _ (hA_mem c3) u hu];simp only [hA_φ,hB_φ,hx_φ,hpre_φ]
  rcases hφ : iso.φ u with k | ⟨b,c⟩ | b
  ·simp only [vegaAdj]
   change colK q k=c3
   have hne1 : colK q k≠c1:=fun h=>hmiss_col_of_B c1 u hu k hφ h htb1 htu
   have hne2 : colK q k≠c2:=fun h=>hmiss_col_of_B c2 u hu k hφ h htb2 htu
   fin_cases c1<;>fin_cases c2<;>fin_cases c3<;>(try exact (h12 rfl).elim) <;>
    (try exact (h13 rfl).elim)<;>(try exact (h23 rfl).elim) <;>
    (revert hne1 hne2;generalize colK q k=ck;fin_cases ck<;>simp)
  ·cases b
   ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφ,hA_φ,hB_φ,hx_φ,hpre_φ])
    exact (hnoA c (hu_eq ▸ htu)).elim
   ·simp only [vegaAdj,ne_eq,Bool.false_eq_true,not_false_eq_true,true_and]
    intro hc3;subst c3
    have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by rw [hφ,hB_φ])
    exact hntb3 (hu_eq ▸ htu)
  ·cases b
   ·simp [vegaAdj]
   ·exact (hmiss_y_of_B c1 u hu hφ htb1 htu).elim
 have hcase_opp : ∀ c0 : Fin 3,
   G.Adj t (hA c0)→ G.Adj t (hB c0) →
   (∀ c : Fin 3,c≠c0→ ¬ G.Adj t (hA c)) →
   (∀ c : Fin 3,c≠c0→ ¬ G.Adj t (hB c)) →
   ∃ delY' delG',Nonempty (IsVegaIso G S q delY' delG'):=by
  intro c0 hta0 htb0 hnoA hnoB
  have hntx : ¬ G.Adj t x:=hmiss_x_of_A c0 hta0
  let J : Finset (Fin (3*q+2)) :=
   Finset.univ.filter fun k=>∃ u∈S',iso.φ u=Sum.inl k∧G.Adj t u
  have hJind : ∀ k1∈J,∀ k2∈J,¬ vegaAndAdj q k1 k2:=by
   intro k1 hk1 k2 hk2 hadj
   rcases (mem_filter.mp hk1).2 with ⟨u1,hu1,hφ1,htu1⟩
   rcases (mem_filter.mp hk2).2 with ⟨u2,hu2,hφ2,htu2⟩
   have hu12 : G.Adj u1 u2:=(iso.hAdj u1 hu1 u2 hu2).mpr (by rw [hφ1,hφ2];exact hadj)
   exact hMax.1 t htS u1 (hS'sub hu1) u2 (hS'sub hu2) ⟨htu1,hu12,htu2.symm⟩
  have hJ_nocol : ∀ k∈J,colK q k≠c0:=fun k hk hcol=>by
   rcases (mem_filter.mp hk).2 with ⟨u,hu,hφu,htu⟩
   exact hmiss_col_of_A c0 u hu k hφu hcol hta0 htu
  have hkill_by_v0 : ∀ v0 : Fin (3*q+2),vegaPresent q delY delG (Sum.inl v0) →
    colK q v0=c0→ (∀ k∈J,vegaAndAdj q v0 k)→ False:=by
   intro v0 hv0p hv0c hv0dom
   refine hno_sub (pre (Sum.inl v0) hv0p) (hpre_mem _ hv0p) (fun u hu htu=>?_)
    (hmiss_col_of_A c0 _ (hpre_mem _ hv0p) v0 (hpre_φ _ hv0p) hv0c hta0)
   rw [iso.hAdj _ (hpre_mem _ hv0p) u hu];simp only [hA_φ,hB_φ,hx_φ,hpre_φ]
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·exact hv0dom k (mem_filter.mpr ⟨mem_univ k,⟨u,hu,hφu,htu⟩⟩)
   ·cases b
    ·have hc : c=c0:=by
      by_contra hne
      have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      exact hnoA c hne (hu_eq ▸ htu)
     subst hc;exact hv0c
    ·have hc : c=c0:=by
      by_contra hne
      have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      exact hnoB c hne (hu_eq ▸ htu)
     subst hc;exact hv0c
   ·cases b
    ·have hu_eq : u=x:=iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
     exact (hntx (hu_eq ▸ htu)).elim
    ·exact (hmiss_y_of_B c0 u hu hφu htb0 htu).elim
  have hbuild_2q1_Y : delG=true→ c0=1→ (∀ k∈J,colK q k=0) →
    ∃ delY' delG',Nonempty (IsVegaIso G S q delY' delG'):=by
   intro hdelG hc0 hJ0
   subst hc0
   have ht_dom_X : ∀ u∈S',∀ k : Fin (3*q+2),iso.φ u=Sum.inl k→ k.1≤q→ G.Adj t u:=by
    intro u hu k hφu hkq
    by_contra hntu
    rcases hMax.2 t htS u (hS'sub hu) (mem_erase.mp hu).1.symm hntu with ⟨p,hpS,htp,hup⟩
    have hpt : p≠t:=(G.ne_of_adj htp).symm
    have hpS' : p∈S':=mem_erase.mpr ⟨hpt,hpS⟩
    rw [iso.hAdj u hu p hpS',hφu] at hup
    rcases hφp : iso.φ p with l | ⟨b,c⟩ | b
    ·rw [hφp] at hup
     have hl0 : colK q l=0:=hJ0 l (mem_filter.mpr ⟨mem_univ l,⟨p,hpS',hφp,htp⟩⟩)
     have hlq : l.1≤q:=by unfold colK at hl0;split_ifs at hl0 with h1 h2;exact h1;cases hl0;cases hl0
     simp only [vegaAdj] at hup
     by_cases hkl : k.1≤l.1
     ·have hm : (l.1+(3*q+2) - k.1) % (3*q+2)=l.1 - k.1:=by
       rw [show l.1+(3*q+2) - k.1=(l.1 - k.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hup;omega
     ·have hm : (l.1+(3*q+2) - k.1) % (3*q+2)=l.1+(3*q+2) - k.1:=Nat.mod_eq_of_lt (by omega)
      rw [hm] at hup;omega
    ·rw [hφp] at hup;simp only [vegaAdj,hkq,↓reduceIte] at hup
     subst hup
     cases b
     ·exact hnoA 0 (by decide) ((iso.hinj p hpS' (hA 0) (hA_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
     ·exact hnoB 0 (by decide) ((iso.hinj p hpS' (hB 0) (hB_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
    ·rw [hφp] at hup;exact hup
   let k2q1 : Fin (3*q+2):=⟨2*q+1,by omega⟩
   let φ' : V→ Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool:=fun s=>if s=t then Sum.inl k2q1 else iso.φ s
   have ht_adj_iff : ∀ u∈S',G.Adj t u↔vegaAdj q (Sum.inl k2q1) (iso.φ u):=by
    intro u hu
    rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
    ·have hkne : k.1≠2*q+1:=by
      have hp:=hφ_pres u hu;rw [hφu] at hp;simp [vegaPresent,hdelG] at hp;exact hp
     have hadj_k : vegaAdj q (Sum.inl k2q1) (Sum.inl k)↔k.1≤q:=by
      simp only [vegaAdj,k2q1]
      have hk2:=k.2
      by_cases hkq : k.1≤q
      ·have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1+q+1:=by
        rw [show k.1+(3*q+2) - (2*q+1)=k.1+q+1 by omega,Nat.mod_eq_of_lt (by omega)]
       rw [hm];omega
      ·by_cases hkl : k.1 < 2*q+1
       ·have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1+q+1:=by
         rw [show k.1+(3*q+2) - (2*q+1)=k.1+q+1 by omega,Nat.mod_eq_of_lt (by omega)]
        rw [hm];omega
       ·have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1 - (2*q+1):=by
         rw [show k.1+(3*q+2) - (2*q+1)=(k.1 - (2*q+1))+(3*q+2) by omega,
           Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [hm];omega
     rw [hadj_k]
     constructor
     ·intro htu
      have h0:=hJ0 k (mem_filter.mpr ⟨mem_univ k,⟨u,hu,hφu,htu⟩⟩)
      unfold colK at h0;split_ifs at h0 with h1 h2;exact h1;cases h0;cases h0
     ·exact ht_dom_X u hu k hφu
    ·simp only [vegaAdj,k2q1,show ¬ (2*q+1≤q) by omega,show 2*q+1≤2*q+1 by omega,↓reduceIte]
     cases b
     ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c
      ·simp [hnoA 0 (by decide)]
      ·simp [hta0]
      ·simp [hnoA 2 (by decide)]
     ·have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c
      ·simp [hnoB 0 (by decide)]
      ·simp [htb0]
      ·simp [hnoB 2 (by decide)]
    ·simp only [vegaAdj,iff_false]
     cases b
     ·exact (iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ hntx
     ·exact hmiss_y_of_B 1 u hu hφu htb0
   refine ⟨delY,false,⟨{
    hq:=hq,φ:=φ',
    hinj:=fun u hu v hv hφ=>by
     dsimp only [φ'] at hφ
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·exact hut.trans hvt.symm
     ·rw [if_pos hut,if_neg hvt] at hφ
      have hp:=hφ_pres v (mem_erase.mpr ⟨hvt,hv⟩);rw [← hφ] at hp
      simp [vegaPresent,hdelG,k2q1] at hp
     ·rw [if_neg hut,if_pos hvt] at hφ
      have hp:=hφ_pres u (mem_erase.mpr ⟨hut,hu⟩);rw [hφ] at hp
      simp [vegaPresent,hdelG,k2q1] at hp
     ·rw [if_neg hut,if_neg hvt] at hφ
      exact iso.hinj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩) hφ,
    hAdj:=fun u hu v hv=>by
     dsimp only [φ']
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·subst hut hvt;simp [vegaAdj,k2q1]
     ·subst hut;rw [if_pos rfl,if_neg hvt];exact ht_adj_iff v (mem_erase.mpr ⟨hvt,hv⟩)
     ·subst hvt;rw [if_neg hut,if_pos rfl,adj_comm,vegaAdj_symm]
      exact ht_adj_iff u (mem_erase.mpr ⟨hut,hu⟩)
     ·rw [if_neg hut,if_neg hvt]
      exact iso.hAdj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩),
    hSurj:=fun z=>by
     constructor
     ·intro hz
      by_cases hzk : z=Sum.inl k2q1
      ·subst hzk;exact ⟨t,htS,by simp [φ']⟩
      ·have hzp : vegaPresent q delY delG z:=by
        rcases z with k | ⟨b,c⟩ | b
        ·right;intro hk;exact hzk (congrArg Sum.inl (Fin.ext hk))
        ·trivial
        ·cases b;trivial;exact hz
       exact ⟨pre z hzp,hpre_S z hzp,by simp [φ',hpre_ne z hzp,hpre_φ z hzp]⟩
     ·rintro ⟨s,hs,rfl⟩
      dsimp only [φ'];split_ifs with hst
      ·simp [vegaPresent]
      ·have hp:=hφ_pres s (mem_erase.mpr ⟨hst,hs⟩)
       rcases hφs : iso.φ s with k | ⟨b,c⟩ | b
       ·simp [vegaPresent]
       ·simp [vegaPresent]
       ·rw [hφs] at hp;cases b;simp [vegaPresent];exact hp
   }⟩⟩
  have hbuild_2q1_Z : delG=true→ c0=2→ (∀ k∈J,colK q k=0) →
    ∃ delY' delG',Nonempty (IsVegaIso G S q delY' delG'):=by
   intro hdelG hc0 hJ0
   subst hc0
   have ht_dom_X : ∀ u∈S',∀ k : Fin (3*q+2),iso.φ u=Sum.inl k→ k.1≤q→ G.Adj t u:=by
    intro u hu k hφu hkq
    by_contra hntu
    rcases hMax.2 t htS u (hS'sub hu) (mem_erase.mp hu).1.symm hntu with ⟨p,hpS,htp,hup⟩
    have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
    rw [iso.hAdj u hu p hpS',hφu] at hup
    rcases hφp : iso.φ p with l | ⟨b,c⟩ | b
    ·rw [hφp] at hup
     have hl0:=hJ0 l (mem_filter.mpr ⟨mem_univ l,⟨p,hpS',hφp,htp⟩⟩)
     have hlq : l.1≤q:=by unfold colK at hl0;split_ifs at hl0 with h1 h2;exact h1;cases hl0;cases hl0
     simp only [vegaAdj] at hup
     by_cases hkl : k.1≤l.1
     ·have hm : (l.1+(3*q+2) - k.1) % (3*q+2)=l.1 - k.1:=by
       rw [show l.1+(3*q+2) - k.1=(l.1 - k.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hup;omega
     ·have hm : (l.1+(3*q+2) - k.1) % (3*q+2)=l.1+(3*q+2) - k.1:=Nat.mod_eq_of_lt (by omega)
      rw [hm] at hup;omega
    ·rw [hφp] at hup;simp only [vegaAdj,hkq,↓reduceIte] at hup;subst hup
     cases b
     ·exact hnoA 0 (by decide) ((iso.hinj p hpS' (hA 0) (hA_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
     ·exact hnoB 0 (by decide) ((iso.hinj p hpS' (hB 0) (hB_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
    ·rw [hφp] at hup;exact hup
   let k2q1 : Fin (3*q+2):=⟨2*q+1,by omega⟩
   let φ' : V→ Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool:=fun s =>
    if s=t then Sum.inl k2q1 else swapYZ_code q (iso.φ s)
   have hne2q1 : ∀ s∈S',∀ k : Fin (3*q+2),iso.φ s=Sum.inl k→ k.1≠2*q+1:=by
    intro s hs k hφs;have hp:=hφ_pres s hs;rw [hφs] at hp;simp [vegaPresent,hdelG] at hp;exact hp
   have hsw_ne2q1 : ∀ z,(∀ k : Fin (3*q+2),z=Sum.inl k→ k.1≠2*q+1) →
     swapYZ_code q z≠Sum.inl k2q1:=by
    intro z hz heq
    have:=congrArg (swapYZ_code q) heq
    rw [swapYZ_code_invol] at this
    have hk : swapYZ_code q (Sum.inl k2q1)=Sum.inl k2q1:=by
     dsimp only [swapYZ_code,k2q1];rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
    rw [hk] at this;exact hz k2q1 this rfl
   have ht_adj_iff : ∀ u∈S',G.Adj t u↔vegaAdj q (Sum.inl k2q1) (swapYZ_code q (iso.φ u)):=by
    intro u hu
    rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
    ·have hkne:=hne2q1 u hu k hφu
     have hsw_adj : vegaAdj q (Sum.inl k2q1) (swapYZ_code q (Sum.inl k))↔k.1≤q:=by
      have hk2:=k.2;dsimp only [swapYZ_code]
      by_cases h1 : k.1≤q
      ·rw [dif_pos h1];simp only [vegaAdj,k2q1]
       have hm : (q - k.1+(3*q+2) - (2*q+1)) % (3*q+2)=2*q+1 - k.1:=by
        rw [show q - k.1+(3*q+2) - (2*q+1)=2*q+1 - k.1 by omega,Nat.mod_eq_of_lt (by omega)]
       rw [hm];omega
      ·rw [dif_neg h1]
       by_cases h2 : k.1≤2*q
       ·rw [dif_pos h2];simp only [vegaAdj,k2q1]
        have hm : (3*q+1 - (k.1 - (q+1))+(3*q+2) - (2*q+1)) % (3*q+2)=2*q+1 - k.1:=by
         rw [show 3*q+1 - (k.1 - (q+1))+(3*q+2) - (2*q+1)=(2*q+1 - k.1)+(3*q+2) by omega,
           Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [hm];omega
       ·rw [dif_neg h2,dif_neg hkne];simp only [vegaAdj,k2q1]
        have hm : (2*q - (k.1 - (2*q+2))+(3*q+2) - (2*q+1)) % (3*q+2)=5*q+3 - k.1:=by
         rw [show 2*q - (k.1 - (2*q+2))+(3*q+2) - (2*q+1)=5*q+3 - k.1 by omega,
           Nat.mod_eq_of_lt (by omega)]
        rw [hm];omega
     rw [hsw_adj]
     constructor
     ·intro htu
      have h0:=hJ0 k (mem_filter.mpr ⟨mem_univ k,⟨u,hu,hφu,htu⟩⟩)
      unfold colK at h0;split_ifs at h0 with h1 h2;exact h1;cases h0;cases h0
     ·exact ht_dom_X u hu k hφu
    ·dsimp only [swapYZ_code,vegaAdj,k2q1]
     rw [if_neg (by omega),if_pos (by omega)]
     cases b
     ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c
      ·simp [hnoA 0 (by decide)]
      ·simp [hnoA 1 (by decide)]
      ·simp [hta0]
     ·have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c
      ·simp [hnoB 0 (by decide)]
      ·simp [hnoB 1 (by decide)]
      ·simp [htb0]
    ·dsimp only [swapYZ_code,vegaAdj];simp only [iff_false]
     cases b
     ·exact (iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ hntx
     ·exact hmiss_y_of_B 2 u hu hφu htb0
   refine ⟨delY,false,⟨{
    hq:=hq,φ:=φ',
    hinj:=fun u hu v hv hφ=>by
     dsimp only [φ'] at hφ
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·exact hut.trans hvt.symm
     ·rw [if_pos hut,if_neg hvt] at hφ
      exact (hsw_ne2q1 _ (hne2q1 v (mem_erase.mpr ⟨hvt,hv⟩)) hφ.symm).elim
     ·rw [if_neg hut,if_pos hvt] at hφ
      exact (hsw_ne2q1 _ (hne2q1 u (mem_erase.mpr ⟨hut,hu⟩)) hφ).elim
     ·rw [if_neg hut,if_neg hvt] at hφ
      have h1:=congrArg (swapYZ_code q) hφ
      rw [swapYZ_code_invol,swapYZ_code_invol] at h1
      exact iso.hinj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩) h1,
    hAdj:=fun u hu v hv=>by
     dsimp only [φ']
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·subst hut hvt;simp [vegaAdj,k2q1]
     ·subst hut;rw [if_pos rfl,if_neg hvt];exact ht_adj_iff v (mem_erase.mpr ⟨hvt,hv⟩)
     ·subst hvt;rw [if_neg hut,if_pos rfl,adj_comm,vegaAdj_symm]
      exact ht_adj_iff u (mem_erase.mpr ⟨hut,hu⟩)
     ·rw [if_neg hut,if_neg hvt,
        swapYZ_code_adj q hq _ _ (hne2q1 u (mem_erase.mpr ⟨hut,hu⟩)) (hne2q1 v (mem_erase.mpr ⟨hvt,hv⟩))]
      exact iso.hAdj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩),
    hSurj:=fun z=>by
     constructor
     ·intro hz
      by_cases hzk : z=Sum.inl k2q1
      ·subst hzk;exact ⟨t,htS,by simp [φ']⟩
      ·have hzp : vegaPresent q delY delG (swapYZ_code q z):=by
        rcases z with k | ⟨b,c⟩ | b
        ·have hkne : k.1≠2*q+1:=fun hk=>hzk (congrArg Sum.inl (Fin.ext hk))
         have hk2:=k.2;dsimp only [swapYZ_code]
         by_cases h1 : k.1≤q
         ·rw [dif_pos h1];right;dsimp;omega
         ·rw [dif_neg h1];by_cases h2 : k.1≤2*q
          ·rw [dif_pos h2];right;dsimp;omega
          ·rw [dif_neg h2,dif_neg hkne];right;dsimp;omega
        ·trivial
        ·cases b;trivial;exact hz
       refine ⟨pre _ hzp,hpre_S _ hzp,?_⟩
       simp [φ',hpre_ne _ hzp,hpre_φ _ hzp,swapYZ_code_invol]
     ·rintro ⟨s,hs,rfl⟩
      dsimp only [φ'];split_ifs with hst
      ·simp [vegaPresent]
      ·have hp:=hφ_pres s (mem_erase.mpr ⟨hst,hs⟩)
       rcases hφs : iso.φ s with k | ⟨b,c⟩ | b
       ·dsimp only [swapYZ_code];split_ifs<;>simp [vegaPresent]
       ·simp [swapYZ_code,vegaPresent]
       ·rw [hφs] at hp;cases b;simp [swapYZ_code,vegaPresent];exact hp
   }⟩⟩
  rcases and_indep_subset_nbr q J hJind with ⟨v0,hv0dom⟩
  by_cases hvc0 : colK q v0=c0
  ·by_cases hvp : vegaPresent q delY delG (Sum.inl v0)
   ·exact (hkill_by_v0 v0 hvp hvc0 hv0dom).elim
   ·
    simp only [vegaPresent,not_or,not_ne_iff] at hvp
    have hdelG : delG=true:=by cases delG;exact (hvp.1 rfl).elim;rfl
    have hv0val : v0.1=2*q+1:=hvp.2
    have hc0_1 : c0=1:=by
     rw [← hvc0];unfold colK;rw [if_neg (by omega),if_pos (by omega)]
    refine hbuild_2q1_Y hdelG hc0_1 fun k hk=>?_
    have hadj:=hv0dom k hk
    unfold vegaAndAdj at hadj
    have hk2:=k.2
    have hkne : k.1≠2*q+1:=by
     rcases (mem_filter.mp hk).2 with ⟨u,hu,hφu,_⟩
     have hp:=hφ_pres u hu;rw [hφu] at hp;simp [vegaPresent,hdelG] at hp;exact hp
    have hkq : k.1≤q:=by
     rw [hv0val] at hadj
     by_cases hkl : k.1 < 2*q+1
     ·have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1+q+1:=by
       rw [show k.1+(3*q+2) - (2*q+1)=k.1+q+1 by omega,Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hadj;omega
     ·have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1 - (2*q+1):=by
       rw [show k.1+(3*q+2) - (2*q+1)=(k.1 - (2*q+1))+(3*q+2) by omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hadj;omega
    unfold colK;rw [if_pos hkq]
  ·
   have hJ_avoid_v0 : ∀ k∈J,colK q k≠colK q v0:=fun k hk hcol=>by
    have hadj:=hv0dom k hk
    unfold vegaAndAdj at hadj
    have hv2:=v0.2;have hk2:=k.2
    unfold colK at hcol
    have hsame : (v0.1≤q∧k.1≤q)∨(q+1≤v0.1∧v0.1≤2*q+1∧q+1≤k.1∧k.1≤2*q+1) ∨
      (2*q+2≤v0.1∧2*q+2≤k.1):=by
     by_cases a1 : k.1≤q<;>by_cases a2 : k.1≤2*q+1 <;>
     by_cases b1 : v0.1≤q<;>by_cases b2 : v0.1≤2*q+1
     all_goals simp only [a1,a2,b1,b2,↓reduceIte] at hcol
     all_goals first | omega | cases hcol
    by_cases hle : v0.1≤k.1
    ·have hm : (k.1+(3*q+2) - v0.1) % (3*q+2)=k.1 - v0.1:=by
      rw [show k.1+(3*q+2) - v0.1=(k.1 - v0.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm] at hadj;rcases hsame with ⟨_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩<;>omega
    ·have hm : (k.1+(3*q+2) - v0.1) % (3*q+2)=k.1+(3*q+2) - v0.1:=Nat.mod_eq_of_lt (by omega)
     rw [hm] at hadj;rcases hsame with ⟨_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩<;>omega
   fin_cases c0
   ·
    have hvc : colK q v0=1∨colK q v0=2:=by
     revert hvc0;generalize colK q v0=cv;fin_cases cv<;>simp
    rcases hvc with hv1 | hv2
    ·
     exfalso
     refine hkill_by_v0 ⟨q,by omega⟩ (Or.inr (by dsimp;omega))
      (by unfold colK;simp) fun k hk=>?_
     have hk2 : colK q k=2:=by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv1] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     have hk_bd : 2*q+2≤k.1∧k.1 < 3*q+2:=by
      have:=k.2;unfold colK at hk2;split_ifs at hk2 with a1 a2;cases hk2;cases hk2;omega
     unfold vegaAndAdj
     have hm : (k.1+(3*q+2) - q) % (3*q+2)=k.1 - q:=by
      rw [show k.1+(3*q+2) - q=(k.1 - q)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
    ·
     exfalso
     refine hkill_by_v0 ⟨0,by omega⟩ (Or.inr (by dsimp;omega))
      (by unfold colK;simp) fun k hk=>?_
     have hk1 : colK q k=1:=by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv2] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     have hk_bd : q+1≤k.1∧k.1≤2*q+1:=by
      unfold colK at hk1;split_ifs at hk1 with a1 a2;cases hk1;omega;cases hk1
     unfold vegaAndAdj
     have hm : (k.1+(3*q+2) - 0) % (3*q+2)=k.1:=by
      rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt k.2]
     rw [hm];omega
   ·
    have hvc : colK q v0=0∨colK q v0=2:=by
     revert hvc0;generalize colK q v0=cv;fin_cases cv<;>simp
    rcases hvc with hv0 | hv2
    ·
     exfalso
     refine hkill_by_v0 ⟨q+1,by omega⟩ (Or.inr (by dsimp;omega))
      (by unfold colK;dsimp;rw [if_neg (by omega),if_pos (by omega)]) fun k hk=>?_
     have hk2 : colK q k=2:=by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv0] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     have hk_bd : 2*q+2≤k.1∧k.1 < 3*q+2:=by
      have:=k.2;unfold colK at hk2;split_ifs at hk2 with a1 a2;cases hk2;cases hk2;omega
     unfold vegaAndAdj
     have hm : (k.1+(3*q+2) - (q+1)) % (3*q+2)=k.1 - (q+1):=by
      rw [show k.1+(3*q+2) - (q+1)=(k.1 - (q+1))+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
    ·
     have hJ0 : ∀ k∈J,colK q k=0:=fun k hk=>by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv2] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     cases hdg : delG
     ·exfalso
      refine hkill_by_v0 ⟨2*q+1,by omega⟩ (Or.inl hdg)
       (by unfold colK;dsimp;rw [if_neg (by omega),if_pos (by omega)]) fun k hk=>?_
      have hk0:=hJ0 k hk
      have hk_bd : k.1≤q:=by unfold colK at hk0;split_ifs at hk0 with a1 a2;exact a1;cases hk0;cases hk0
      unfold vegaAndAdj
      have hm : (k.1+(3*q+2) - (2*q+1)) % (3*q+2)=k.1+q+1:=by
       rw [show k.1+(3*q+2) - (2*q+1)=k.1+q+1 by omega,Nat.mod_eq_of_lt (by omega)]
      rw [hm];omega
     ·exact hbuild_2q1_Y hdg rfl hJ0
   ·
    have hvc : colK q v0=0∨colK q v0=1:=by
     revert hvc0;generalize colK q v0=cv;fin_cases cv<;>simp
    rcases hvc with hv0 | hv1
    ·
     have hJ1 : ∀ k∈J,colK q k=1:=fun k hk=>by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv0] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     cases hdg : delG
     ·
      exfalso
      have hp0 : vegaPresent q delY delG (Sum.inl ⟨0,by omega⟩):=Or.inl hdg
      refine hc6_bad (Sum.inr (Sum.inl (true,2))) (Sum.inr (Sum.inl (false,0))) (Sum.inl ⟨0,by omega⟩)
       (Sum.inr (Sum.inl (true,0))) (Sum.inr (Sum.inl (false,2)))
       trivial trivial hp0 trivial trivial
       (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
       htb0 ⟨by decide,by decide⟩ (by simp [vegaAdj]) (by simp [vegaAdj]) ⟨by decide,by decide⟩ hta0.symm
       ?_ ?_ (fun h=>by
        have h1:=hJ1 ⟨0,by omega⟩ (mem_filter.mpr ⟨mem_univ _,⟨pre _ hp0,hpre_mem _ hp0,hpre_φ _ hp0,h⟩⟩)
        unfold colK at h1;dsimp at h1;exact (by decide : (0 : Fin 3)≠1) h1)
      ·intro u hu htu ⟨h1,h2⟩
       rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
       ·rw [hφu] at h1 h2;simp only [vegaAdj] at h1
        have hk1:=hJ1 k (mem_filter.mpr ⟨mem_univ k,⟨u,hu,hφu,htu⟩⟩)
        change colK q k=0 at h1;rw [hk1] at h1;cases h1
       ·rw [hφu] at h1 h2;cases b;exact h1.1 rfl;exact h2.1 rfl
       ·rw [hφu] at h1 h2;cases b;cases h2;cases h1
      ·intro u hu ⟨h1,h2,h3⟩
       rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
       ·rw [hφu] at h1 h2 h3;simp only [vegaAdj] at h1 h2
        change colK q k=2 at h1
        have hk_bd : 2*q+2≤k.1∧k.1 < 3*q+2:=by
         have:=k.2;unfold colK at h1;split_ifs at h1 with a1 a2;cases h1;cases h1;omega
        have hm : (0+(3*q+2) - k.1) % (3*q+2)=3*q+2 - k.1:=by
         rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
        rw [hm] at h2;omega
       ·rw [hφu] at h1 h2 h3;cases b;exact h3.1 rfl;exact h1.1 rfl
       ·rw [hφu] at h1 h2 h3;exact h2
     ·
      exfalso
      refine hkill_by_v0 ⟨3*q+1,by omega⟩ (Or.inr (by dsimp;omega))
       (by unfold colK;dsimp;rw [if_neg (by omega),if_neg (by omega)]) fun k hk=>?_
      have hk1:=hJ1 k hk
      have hkne : k.1≠2*q+1:=by
       rcases (mem_filter.mp hk).2 with ⟨u,hu,hφu,_⟩
       have hp:=hφ_pres u hu;rw [hφu] at hp;simp [vegaPresent,hdg] at hp;exact hp
      have hk_bd : q+1≤k.1∧k.1≤2*q:=by
       unfold colK at hk1;split_ifs at hk1 with a1 a2;cases hk1;omega;cases hk1
      unfold vegaAndAdj
      have hm : (k.1+(3*q+2) - (3*q+1)) % (3*q+2)=k.1+1:=by
       rw [show k.1+(3*q+2) - (3*q+1)=k.1+1 by omega,Nat.mod_eq_of_lt (by omega)]
      rw [hm];omega
    ·
     have hJ0 : ∀ k∈J,colK q k=0:=fun k hk=>by
      have h1:=hJ_nocol k hk;have h2:=hJ_avoid_v0 k hk;rw [hv1] at h2
      revert h1 h2;generalize colK q k=ck;fin_cases ck<;>simp
     cases hdg : delG
     ·
      exfalso
      have hp21 : vegaPresent q delY delG (Sum.inl ⟨2*q+1,by omega⟩):=Or.inl hdg
      have hnt21 : ¬ G.Adj t (pre _ hp21):=fun h=>by
       have h0:=hJ0 ⟨2*q+1,by omega⟩ (mem_filter.mpr ⟨mem_univ _,⟨pre _ hp21,hpre_mem _ hp21,hpre_φ _ hp21,h⟩⟩)
       unfold colK at h0;dsimp at h0;rw [if_neg (by omega),if_pos (by omega)] at h0;cases h0
      refine hc6_bad (Sum.inr (Sum.inl (true,2))) (Sum.inr (Sum.inl (false,1))) (Sum.inl ⟨2*q+1,by omega⟩)
       (Sum.inr (Sum.inl (true,1))) (Sum.inr (Sum.inl (false,2)))
       trivial trivial hp21 trivial trivial
       (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
       htb0 ⟨by decide,by decide⟩ (by simp [vegaAdj,show ¬ (2*q+1≤q) by omega])
       (by simp [vegaAdj,show ¬ (2*q+1≤q) by omega]) ⟨by decide,by decide⟩ hta0.symm
       ?_ ?_ hnt21
      ·intro u hu htu ⟨h1,h2⟩
       rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
       ·rw [hφu] at h1 h2;simp only [vegaAdj] at h1
        have hk0:=hJ0 k (mem_filter.mpr ⟨mem_univ k,⟨u,hu,hφu,htu⟩⟩)
        change colK q k=1 at h1;rw [hk0] at h1;cases h1
       ·rw [hφu] at h1 h2;cases b;exact h1.1 rfl;exact h2.1 rfl
       ·rw [hφu] at h1 h2;cases b;cases h2;cases h1
      ·intro u hu ⟨h1,h2,h3⟩
       rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
       ·rw [hφu] at h1 h2 h3;simp only [vegaAdj] at h1 h2
        change colK q k=2 at h1
        have hk_bd : 2*q+2≤k.1∧k.1 < 3*q+2:=by
         have:=k.2;unfold colK at h1;split_ifs at h1 with a1 a2;cases h1;cases h1;omega
        have hm : (2*q+1+(3*q+2) - k.1) % (3*q+2)=5*q+3 - k.1:=by
         rw [show 2*q+1+(3*q+2) - k.1=5*q+3 - k.1 by omega,Nat.mod_eq_of_lt (by omega)]
        rw [hm] at h2;omega
       ·rw [hφu] at h1 h2 h3;cases b;exact h3.1 rfl;exact h1.1 rfl
       ·rw [hφu] at h1 h2 h3;exact h2
     ·exact hbuild_2q1_Z hdg rfl hJ0
 have hcase_singA : ∀ c0 c1 c2 : Fin 3,c0≠c1→ c0≠c2→ c1≠c2 →
   G.Adj t (hA c0)→ ¬ G.Adj t (hA c1)→ ¬ G.Adj t (hA c2) →
   (∀ c : Fin 3,¬ G.Adj t (hB c))→ False:=by
  intro c0 c1 c2 h01 h02 h12 hta0 hnta1 hnta2 hnoB
  have hntx : ¬ G.Adj t x:=hmiss_x_of_A c0 hta0
  have hex_col : ∀ cj : Fin 3,cj≠c0→ ¬ G.Adj t (hA cj) →
    ∃ k : Fin (3*q+2),∃ hp : vegaPresent q delY delG (Sum.inl k),colK q k=cj∧G.Adj t (pre (Sum.inl k) hp):=by
   intro cj hcj hntaj
   rcases hMax.2 t htS (hA cj) (hA_S cj) (hA_ne cj).symm hntaj with ⟨u,huS,htu,huaj⟩
   have huS' : u∈S':=mem_erase.mpr ⟨(G.ne_of_adj htu).symm,huS⟩
   rw [adj_comm,iso.hAdj u huS' (hA cj) (hA_mem cj)] at huaj;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at huaj
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·rw [hφu] at huaj
    have hp : vegaPresent q delY delG (Sum.inl k):=hφu ▸ hφ_pres u huS'
    have hu_eq : u=pre (Sum.inl k) hp:=iso.hinj u huS' _ (hpre_mem _ hp) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
    exact ⟨k,hp,huaj,hu_eq ▸ htu⟩
   ·rw [hφu] at huaj;cases b
    ·exact (huaj.1 rfl).elim
    ·exact (hnoB c ((iso.hinj u huS' (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)).elim
   ·rw [hφu] at huaj;cases b
    ·exact (hntx ((iso.hinj u huS' x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)).elim
    ·cases huaj
  rcases hex_col c1 h01.symm hnta1 with ⟨k1,hp1,hk1c,htk1⟩
  rcases hex_col c2 h02.symm hnta2 with ⟨k2,hp2,hk2c,htk2⟩
  have hk12 : k1≠k2:=fun h=>h12 (by rw [← hk1c,← hk2c,h])
  refine hc6_bad (Sum.inl k1) (Sum.inr (Sum.inl (false,c1))) (Sum.inr (Sum.inr false))
   (Sum.inr (Sum.inl (false,c2))) (Sum.inl k2) hp1 trivial trivial trivial hp2
   (by simp) (by simp) (by simp) (by intro h;cases h;exact hk12 rfl)
   (by simp) (by intro h;cases h;exact h12 rfl) (by simp)
   (by simp) (by simp) (by simp)
   htk1 hk1c rfl rfl hk2c htk2.symm ?_ ?_ hntx
  ·intro u hu htu ⟨h1,h2⟩
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·rw [hφu] at h1 h2;exact h12 (h1.symm.trans h2)
   ·rw [hφu] at h1 h2;cases b
    ·exact h1.1 rfl
    ·exact hnoB c ((iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)
   ·rw [hφu] at h1 h2;cases b
    ·exact hntx ((iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)
    ·cases h1
  ·intro u hu ⟨h1,h2,h3⟩
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·rw [hφu] at h2;exact h2
   ·rw [hφu] at h1 h2 h3;cases b
    ·exact h12 ((hk1c.symm.trans h1).trans (h3.symm.trans hk2c))
    ·cases h2
   ·rw [hφu] at h1;exact h1
 have hcase_singB_c6 : ∀ (c0 : Fin 3),
   G.Adj t (hB c0)→ (∀ c : Fin 3,¬ G.Adj t (hA c))→ (∀ c : Fin 3,c≠c0→ ¬ G.Adj t (hB c)) →
   G.Adj t x →
   ∀ (k0 r0 m0 : Fin (3*q+2))
    (pk : vegaPresent q delY delG (Sum.inl k0))
    (pr : vegaPresent q delY delG (Sum.inl r0))
    (pm : vegaPresent q delY delG (Sum.inl m0)),
    colK q k0≠c0→ colK q r0≠c0→ colK q m0=c0→ colK q k0≠colK q r0 →
    G.Adj t (pre (Sum.inl k0) pk)→ vegaAdj q (Sum.inl k0) (Sum.inl r0)→ vegaAdj q (Sum.inl r0) (Sum.inl m0) →
    False:=by
  intro c0 htb0 hnoA hnoB htx k0 r0 m0 pk pr pm hkc hrc hmc hkr htk0 ekr erm
  have hkr_ne : k0≠r0:=fun h=>hkr (congrArg (colK q) h)
  have hkm_ne : k0≠m0:=fun h=>hkc (h ▸ hmc)
  have hrm_ne : r0≠m0:=fun h=>hrc (h ▸ hmc)
  have hntm : ¬ G.Adj t (pre (Sum.inl m0) pm):=hmiss_col_of_B c0 _ (hpre_mem _ pm) m0 (hpre_φ _ pm) hmc htb0
  refine hc6_bad (Sum.inl k0) (Sum.inl r0) (Sum.inl m0) (Sum.inr (Sum.inl (false,c0))) (Sum.inr (Sum.inr false))
   pk pr pm trivial trivial
   (fun h=>by cases h;exact hkr_ne rfl) (fun h=>by cases h;exact hkm_ne rfl) (by simp) (by simp)
   (fun h=>by cases h;exact hrm_ne rfl) (by simp) (by simp) (by simp) (by simp) (by simp)
   htk0 ekr erm hmc rfl htx.symm ?_ ?_ hntm
  ·intro u hu htu ⟨h1,h2⟩
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·rw [hφu] at h1 h2;exact hmiss_col_of_B c0 u hu k hφu h2 htb0 htu
   ·rw [hφu] at h1 h2;cases b
    ·exact hnoA c ((iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)
    ·have hc : c=c0:=by
      by_contra hne;exact hnoB c hne ((iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)
     exact h2.2 hc
   ·rw [hφu] at h1;exact h1
  ·intro u hu ⟨h1,h2,h3⟩
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·rw [hφu] at h3;exact h3
   ·rw [hφu] at h1 h2 h3;cases b
    ·exact hkc (h1.trans h2.symm |>.trans hmc)
    ·cases h3
   ·rw [hφu] at h1;exact h1
 by_cases ha0 : G.Adj t (hA 0)<;>by_cases ha1 : G.Adj t (hA 1)<;>by_cases ha2 : G.Adj t (hA 2) <;>
 by_cases hb0 : G.Adj t (hB 0)<;>by_cases hb1 : G.Adj t (hB 1)<;>by_cases hb2 : G.Adj t (hB 2)
 all_goals try exact (hno_AB 0 1 (by decide) ⟨ha0,hb1⟩).elim
 all_goals try exact (hno_AB 0 2 (by decide) ⟨ha0,hb2⟩).elim
 all_goals try exact (hno_AB 1 0 (by decide) ⟨ha1,hb0⟩).elim
 all_goals try exact (hno_AB 1 2 (by decide) ⟨ha1,hb2⟩).elim
 all_goals try exact (hno_AB 2 0 (by decide) ⟨ha2,hb0⟩).elim
 all_goals try exact (hno_AB 2 1 (by decide) ⟨ha2,hb1⟩).elim
 ·exfalso
  refine hno_sub x hx_mem (fun u hu htu=>?_) (hmiss_x_of_A 0 ha0)
  rw [iso.hAdj x hx_mem u hu];simp only [hA_φ,hB_φ,hx_φ,hpre_φ]
  rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
  ·have hc:=colK q k
   have h0:=hmiss_col_of_A 0 u hu k hφu
   have h1:=hmiss_col_of_A 1 u hu k hφu
   have h2:=hmiss_col_of_A 2 u hu k hφu
   revert h0 h1 h2;generalize colK q k=ck;fin_cases ck<;>simp [ha0,ha1,ha2,htu]
  ·cases b
   ·rfl
   ·have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
    rw [hu_eq] at htu;fin_cases c<;>first | exact (hb0 htu).elim | exact (hb1 htu).elim | exact (hb2 htu).elim
  ·cases b
   ·exact (hmiss_x_of_A 0 ha0 ((iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htu)).elim
   ·simp [vegaAdj]
 ·exact (hcase_pairA 0 1 2 (by decide) (by decide) (by decide) ha0 ha1 ha2 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact (hcase_pairA 0 2 1 (by decide) (by decide) (by decide) ha0 ha2 ha1 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact hcase_opp 0 ha0 hb0 (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
 ·exact (hcase_singA 0 1 2 (by decide) (by decide) (by decide) ha0 ha1 ha2 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact (hcase_pairA 1 2 0 (by decide) (by decide) (by decide) ha1 ha2 ha0 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact hcase_opp 1 ha1 hb1 (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
 ·exact (hcase_singA 1 0 2 (by decide) (by decide) (by decide) ha1 ha0 ha2 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact hcase_opp 2 ha2 hb2 (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
 ·exact (hcase_singA 2 0 1 (by decide) (by decide) (by decide) ha2 ha0 ha1 (fun c=>by fin_cases c<;>assumption)).elim
 ·cases hdy : delY
  ·
   exfalso
   have hyp : vegaPresent q delY delG (Sum.inr (Sum.inr true)):=hdy
   let y:=pre (Sum.inr (Sum.inr true)) hyp
   refine hno_sub y (hpre_mem _ hyp) (fun u hu htu=>?_) (hmiss_y_of_B 0 y (hpre_mem _ hyp) (hpre_φ _ hyp) hb0)
   rw [iso.hAdj y (hpre_mem _ hyp) u hu];simp only [y,hpre_φ]
   rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
   ·have h0:=hmiss_col_of_B 0 u hu k hφu
    have h1:=hmiss_col_of_B 1 u hu k hφu
    have h2:=hmiss_col_of_B 2 u hu k hφu
    revert h0 h1 h2;generalize colK q k=ck;fin_cases ck<;>simp [hb0,hb1,hb2,htu]
   ·cases b
    ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hu_eq] at htu;fin_cases c<;>first | exact (ha0 htu).elim | exact (ha1 htu).elim | exact (ha2 htu).elim
    ·rfl
   ·cases b
    ·simp [vegaAdj]
    ·exact (hmiss_y_of_B 0 u hu hφu hb0 htu).elim
  ·
   have htx : G.Adj t x:=by
    by_contra hntx
    rcases hMax.2 t htS x hx_S hx_ne.symm hntx with ⟨p,hpS,htp,hxp⟩
    have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
    rw [iso.hAdj x hx_mem p hpS'] at hxp;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hxp
    rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
    ·rw [hφp] at hxp;exact hxp
    ·rw [hφp] at hxp;cases b
     ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hp_eq] at htp;fin_cases c<;>first | exact ha0 htp | exact ha1 htp | exact ha2 htp
     ·cases hxp
    ·rw [hφp] at hxp;cases b
     ·exact hxp rfl
     ·have hp:=hφ_pres p hpS';rw [hφp] at hp;simp [vegaPresent,hdy] at hp
   let φ' : V→ Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool:=fun s=>if s=t then Sum.inr (Sum.inr true) else iso.φ s
   have ht_adj_iff : ∀ u∈S',G.Adj t u↔vegaAdj q (Sum.inr (Sum.inr true)) (iso.φ u):=by
    intro u hu
    rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
    ·simp only [vegaAdj,iff_false]
     have h0:=hmiss_col_of_B 0 u hu k hφu
     have h1:=hmiss_col_of_B 1 u hu k hφu
     have h2:=hmiss_col_of_B 2 u hu k hφu
     revert h0 h1 h2;generalize colK q k=ck;fin_cases ck<;>simp [hb0,hb1,hb2]
    ·cases b
     ·simp only [vegaAdj,Bool.false_eq_true,iff_false]
      have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c<;>assumption
     ·simp only [vegaAdj,iff_true]
      have hu_eq : u=hB c:=iso.hinj u hu (hB c) (hB_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hu_eq];fin_cases c<;>assumption
    ·cases b
     ·simp only [vegaAdj,ne_eq,Bool.true_eq_false,not_false_eq_true,iff_true]
      exact (iso.hinj u hu x hx_mem (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htx
     ·have hp:=hφ_pres u hu;rw [hφu] at hp;simp [vegaPresent,hdy] at hp
   refine ⟨false,delG,⟨{
    hq:=hq,φ:=φ',
    hinj:=fun u hu v hv hφ=>by
     dsimp only [φ'] at hφ
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·exact hut.trans hvt.symm
     ·rw [if_pos hut,if_neg hvt] at hφ
      have hp:=hφ_pres v (mem_erase.mpr ⟨hvt,hv⟩);rw [← hφ] at hp;simp [vegaPresent,hdy] at hp
     ·rw [if_neg hut,if_pos hvt] at hφ
      have hp:=hφ_pres u (mem_erase.mpr ⟨hut,hu⟩);rw [hφ] at hp;simp [vegaPresent,hdy] at hp
     ·rw [if_neg hut,if_neg hvt] at hφ
      exact iso.hinj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩) hφ,
    hAdj:=fun u hu v hv=>by
     dsimp only [φ']
     by_cases hut : u=t<;>by_cases hvt : v=t
     ·subst hut hvt;simp [vegaAdj]
     ·subst hut;rw [if_pos rfl,if_neg hvt];exact ht_adj_iff v (mem_erase.mpr ⟨hvt,hv⟩)
     ·subst hvt;rw [if_neg hut,if_pos rfl,adj_comm,vegaAdj_symm]
      exact ht_adj_iff u (mem_erase.mpr ⟨hut,hu⟩)
     ·rw [if_neg hut,if_neg hvt]
      exact iso.hAdj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩),
    hSurj:=fun z=>by
     constructor
     ·intro hz
      by_cases hzy : z=Sum.inr (Sum.inr true)
      ·subst hzy;exact ⟨t,htS,by simp [φ']⟩
      ·have hzp : vegaPresent q delY delG z:=by
        rcases z with k | ⟨b,c⟩ | b
        ·exact hz
        ·trivial
        ·cases b;trivial;exact (hzy rfl).elim
       exact ⟨pre z hzp,hpre_S z hzp,by simp [φ',hpre_ne z hzp,hpre_φ z hzp]⟩
     ·rintro ⟨s,hs,rfl⟩
      dsimp only [φ'];split_ifs with hst
      ·simp [vegaPresent]
      ·have hp:=hφ_pres s (mem_erase.mpr ⟨hst,hs⟩)
       rcases hφs : iso.φ s with k | ⟨b,c⟩ | b
       ·rw [hφs] at hp;exact hp
       ·trivial
       ·rw [hφs] at hp;cases b;trivial;simp [vegaPresent,hdy] at hp
   }⟩⟩
 ·exact (hcase_pairB 0 1 2 (by decide) (by decide) (by decide) hb0 hb1 hb2 (fun c=>by fin_cases c<;>assumption)).elim
 ·exact (hcase_pairB 0 2 1 (by decide) (by decide) (by decide) hb0 hb2 hb1 (fun c=>by fin_cases c<;>assumption)).elim
 ·exfalso
  have htx : G.Adj t x:=by
   by_contra hntx
   rcases hMax.2 t htS x hx_S hx_ne.symm hntx with ⟨p,hpS,htp,hxp⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [iso.hAdj x hx_mem p hpS'] at hxp;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hxp
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hxp;exact hxp
   ·rw [hφp] at hxp;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact ha0 htp | exact ha1 htp | exact ha2 htp
    ·cases hxp
   ·rw [hφp] at hxp;cases b
    ·exact hxp rfl
    ·exact hmiss_y_of_B 0 p hpS' hφp hb0 htp
  rcases hMax.2 t htS (hB 2) (hB_S 2) (hB_ne 2).symm hb2 with ⟨p,hpS,htp,hpw⟩
  have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
  rw [adj_comm,iso.hAdj p hpS' (hB 2) (hB_mem 2)] at hpw;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpw
  rcases hφp : iso.φ p with k0 | ⟨b,c⟩ | b
  ·rw [hφp] at hpw
   have hpk : vegaPresent q delY delG (Sum.inl k0):=hφp ▸ hφ_pres p hpS'
   have hp_eq : p=pre (Sum.inl k0) hpk:=iso.hinj p hpS' _ (hpre_mem _ hpk) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
   change colK q k0=2 at hpw
   have hk0_bd : 2*q+2≤k0.1∧k0.1 < 3*q+2:=by
    have:=k0.2;unfold colK at hpw;split_ifs at hpw with a1 a2;cases hpw;cases hpw;omega
   let r0 : Fin (3*q+2):=⟨q+1,by omega⟩
   let m0 : Fin (3*q+2):=⟨0,by omega⟩
   have hpr : vegaPresent q delY delG (Sum.inl r0):=Or.inr (by dsimp [r0];omega)
   have hpm : vegaPresent q delY delG (Sum.inl m0):=Or.inr (by dsimp [m0];omega)
   refine hcase_singB_c6 0 hb0 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
    htx k0 r0 m0 hpk hpr hpm (by rw [hpw];decide)
    (by unfold colK;dsimp [r0];rw [if_neg (by omega),if_pos (by omega)];decide)
    rfl
    (by rw [hpw];unfold colK;dsimp [r0];rw [if_neg (by omega),if_pos (by omega)];decide)
    (hp_eq ▸ htp) ?_ ?_
   ·simp only [vegaAdj,r0]
    have hm : (q+1+(3*q+2) - k0.1) % (3*q+2)=4*q+3 - k0.1:=by
     rw [show q+1+(3*q+2) - k0.1=4*q+3 - k0.1 by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
   ·simp only [vegaAdj,r0,m0]
    have hm : (0+(3*q+2) - (q+1)) % (3*q+2)=2*q+1:=by
     rw [show 0+(3*q+2) - (q+1)=2*q+1 by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
  ·rw [hφp] at hpw;cases b
   ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
    rw [hp_eq] at htp;fin_cases c<;>first | exact ha0 htp | exact ha1 htp | exact ha2 htp
   ·exact hpw.1 rfl
  ·rw [hφp] at hpw;cases b
   ·cases hpw
   ·exact hmiss_y_of_B 0 p hpS' hφp hb0 htp
 ·exact (hcase_pairB 1 2 0 (by decide) (by decide) (by decide) hb1 hb2 hb0 (fun c=>by fin_cases c<;>assumption)).elim
 ·have htx : G.Adj t x:=by
   by_contra hntx
   rcases hMax.2 t htS x hx_S hx_ne.symm hntx with ⟨p,hpS,htp,hxp⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [iso.hAdj x hx_mem p hpS'] at hxp;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hxp
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hxp;exact hxp
   ·rw [hφp] at hxp;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact ha0 htp | exact ha1 htp | exact ha2 htp
    ·cases hxp
   ·rw [hφp] at hxp;cases b
    ·exact hxp rfl
    ·exact hmiss_y_of_B 1 p hpS' hφp hb1 htp
  have hex_X : ∃ kx : Fin (3*q+2),∃ pkx : vegaPresent q delY delG (Sum.inl kx),colK q kx=0∧G.Adj t (pre (Sum.inl kx) pkx):=by
   rcases hMax.2 t htS (hB 0) (hB_S 0) (hB_ne 0).symm hb0 with ⟨p,hpS,htp,hpu⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [adj_comm,iso.hAdj p hpS' (hB 0) (hB_mem 0)] at hpu;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpu
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hpu
    have hpk : vegaPresent q delY delG (Sum.inl k):=hφp ▸ hφ_pres p hpS'
    exact ⟨k,hpk,hpu,(iso.hinj p hpS' _ (hpre_mem _ hpk) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp⟩
   ·rw [hφp] at hpu;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact (ha0 htp).elim | exact (ha1 htp).elim | exact (ha2 htp).elim
    ·exact (hpu.1 rfl).elim
   ·rw [hφp] at hpu;cases b;cases hpu;exact (hmiss_y_of_B 1 p hpS' hφp hb1 htp).elim
  have hex_Z : ∃ kz : Fin (3*q+2),∃ pkz : vegaPresent q delY delG (Sum.inl kz),colK q kz=2∧G.Adj t (pre (Sum.inl kz) pkz):=by
   rcases hMax.2 t htS (hB 2) (hB_S 2) (hB_ne 2).symm hb2 with ⟨p,hpS,htp,hpw⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [adj_comm,iso.hAdj p hpS' (hB 2) (hB_mem 2)] at hpw;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpw
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hpw
    have hpk : vegaPresent q delY delG (Sum.inl k):=hφp ▸ hφ_pres p hpS'
    exact ⟨k,hpk,hpw,(iso.hinj p hpS' _ (hpre_mem _ hpk) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp⟩
   ·rw [hφp] at hpw;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact (ha0 htp).elim | exact (ha1 htp).elim | exact (ha2 htp).elim
    ·exact (hpw.1 rfl).elim
   ·rw [hφp] at hpw;cases b;cases hpw;exact (hmiss_y_of_B 1 p hpS' hφp hb1 htp).elim
  rcases hex_X with ⟨kx,pkx,hkx0,htkx⟩
  rcases hex_Z with ⟨kz,pkz,hkz2,htkz⟩
  cases hdg : delG
  ·
   exfalso
   have hkz_bd : 2*q+2≤kz.1∧kz.1 < 3*q+2:=by
    have:=kz.2;unfold colK at hkz2;split_ifs at hkz2 with a1 a2;cases hkz2;cases hkz2;omega
   let r0 : Fin (3*q+2):=⟨q,by omega⟩
   let m0 : Fin (3*q+2):=⟨2*q+1,by omega⟩
   refine hcase_singB_c6 1 hb1 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
    htx kz r0 m0 pkz (Or.inl hdg) (Or.inl hdg) (by rw [hkz2];decide)
    (by unfold colK;dsimp [r0];simp) (by unfold colK;dsimp [m0];rw [if_neg (by omega),if_pos (by omega)])
    (by rw [hkz2];unfold colK;dsimp [r0];simp) htkz ?_ ?_
   ·simp only [vegaAdj,r0]
    have hm : (q+(3*q+2) - kz.1) % (3*q+2)=4*q+2 - kz.1:=by
     rw [show q+(3*q+2) - kz.1=4*q+2 - kz.1 by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
   ·simp only [vegaAdj,r0,m0]
    have hm : (2*q+1+(3*q+2) - q) % (3*q+2)=q+1:=by
     rw [show 2*q+1+(3*q+2) - q=(q+1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
  ·
   have hall_X_0 : ∀ k : Fin (3*q+2),∀ pk : vegaPresent q delY delG (Sum.inl k),
     colK q k=0→ G.Adj t (pre (Sum.inl k) pk)→ k.1=0:=by
    intro k pk hk0 htk
    by_contra hk_pos
    have hk_le : k.1≤q:=by unfold colK at hk0;split_ifs at hk0 with a1 a2;exact a1;cases hk0;cases hk0
    let r0 : Fin (3*q+2):=⟨2*q+2,by omega⟩
    let m0 : Fin (3*q+2):=⟨q+1,by omega⟩
    refine hcase_singB_c6 1 hb1 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
     htx k r0 m0 pk (Or.inr (by dsimp [r0];omega)) (Or.inr (by dsimp [m0];omega))
     (by rw [hk0];decide) (by unfold colK;dsimp [r0];rw [if_neg (by omega),if_neg (by omega)];decide)
     (by unfold colK;dsimp [m0];rw [if_neg (by omega),if_pos (by omega)])
     (by rw [hk0];unfold colK;dsimp [r0];rw [if_neg (by omega),if_neg (by omega)];decide) htk ?_ ?_
    ·simp only [vegaAdj,r0]
     have hm : (2*q+2+(3*q+2) - k.1) % (3*q+2)=2*q+2 - k.1:=by
      rw [show 2*q+2+(3*q+2) - k.1=(2*q+2 - k.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
    ·simp only [vegaAdj,r0,m0]
     have hm : (q+1+(3*q+2) - (2*q+2)) % (3*q+2)=2*q+1:=by
      rw [show q+1+(3*q+2) - (2*q+2)=2*q+1 by omega,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
   have hall_Z_last : ∀ k : Fin (3*q+2),∀ pk : vegaPresent q delY delG (Sum.inl k),
     colK q k=2→ G.Adj t (pre (Sum.inl k) pk)→ k.1=3*q+1:=by
    intro k pk hk2 htk
    by_contra hk_lt
    have hk_bd : 2*q+2≤k.1∧k.1 < 3*q+1:=by
     have:=k.2;unfold colK at hk2;split_ifs at hk2 with a1 a2;cases hk2;cases hk2;omega
    let r0 : Fin (3*q+2):=⟨k.1 - (2*q+1),by omega⟩
    let m0 : Fin (3*q+2):=⟨2*q,by omega⟩
    refine hcase_singB_c6 1 hb1 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
     htx k r0 m0 pk (Or.inr (by dsimp [r0];omega)) (Or.inr (by dsimp [m0];omega))
     (by rw [hk2];decide) (by unfold colK;dsimp [r0];rw [if_pos (by omega)];decide)
     (by unfold colK;dsimp [m0];rw [if_neg (by omega),if_pos (by omega)])
     (by rw [hk2];unfold colK;dsimp [r0];rw [if_pos (by omega)];decide) htk ?_ ?_
    ·simp only [vegaAdj,r0]
     have hm : (k.1 - (2*q+1)+(3*q+2) - k.1) % (3*q+2)=q+1:=by
      rw [show k.1 - (2*q+1)+(3*q+2) - k.1=q+1 by omega,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
    ·simp only [vegaAdj,r0,m0]
     have hm : (2*q+(3*q+2) - (k.1 - (2*q+1))) % (3*q+2)=4*q+1 - k.1:=by
      rw [show 2*q+(3*q+2) - (k.1 - (2*q+1))=(4*q+1 - k.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
   by_cases hq2 : 2≤q
   ·
    exfalso
    let k1 : Fin (3*q+2):=⟨1,by omega⟩
    have hk1v : k1.1=1:=rfl
    have pk1 : vegaPresent q delY delG (Sum.inl k1):=Or.inr (by rw [hk1v];omega)
    have hnt1 : ¬ G.Adj t (pre (Sum.inl k1) pk1):=fun h=>by
     have:=hall_X_0 k1 pk1 (by unfold colK;rw [hk1v,if_pos (by omega)]) h;rw [hk1v] at this;omega
    rcases hMax.2 t htS (pre (Sum.inl k1) pk1) (hpre_S _ pk1) (hpre_ne _ pk1).symm hnt1 with ⟨p,hpS,htp,hp1⟩
    have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
    rw [adj_comm,iso.hAdj p hpS' _ (hpre_mem _ pk1)] at hp1;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hp1
    rcases hφp : iso.φ p with l | ⟨b,c⟩ | b
    ·rw [hφp] at hp1
     have hpl : vegaPresent q delY delG (Sum.inl l):=hφp ▸ hφ_pres p hpS'
     have hp_eq : p=pre (Sum.inl l) hpl:=iso.hinj p hpS' _ (hpre_mem _ hpl) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     have hlc : colK q l=2:=by
      have hne1 : colK q l≠1:=fun h=>hmiss_col_of_B 1 p hpS' l hφp h hb1 htp
      have hne0 : colK q l≠0:=fun h=>by
       have hl0:=hall_X_0 l hpl h (hp_eq ▸ htp)
       simp only [vegaAdj,k1,hl0] at hp1
       have hm : (1+(3*q+2) - 0) % (3*q+2)=1:=by
        rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
       rw [hm] at hp1;omega
      revert hne0 hne1;generalize colK q l=cl;fin_cases cl<;>simp
     have hl_last:=hall_Z_last l hpl hlc (hp_eq ▸ htp)
     simp only [vegaAdj,k1,hl_last] at hp1
     have hm : (1+(3*q+2) - (3*q+1)) % (3*q+2)=2:=by
      rw [show 1+(3*q+2) - (3*q+1)=2 by omega,Nat.mod_eq_of_lt (by omega)]
     rw [hm] at hp1;omega
    ·rw [hφp] at hp1;simp only [vegaAdj,k1,show 1≤q by omega,↓reduceIte] at hp1;subst hp1
     cases b
     ·exact ha0 ((iso.hinj p hpS' (hA 0) (hA_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
     ·exact hb0 ((iso.hinj p hpS' (hB 0) (hB_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
    ·rw [hφp] at hp1;exact hp1
   ·
    have hq1 : q=1:=by omega
    subst hq1
    have hkx_eq : kx=⟨0,by decide⟩:=Fin.ext (hall_X_0 kx pkx hkx0 htkx)
    have hkz_eq : kz=⟨4,by decide⟩:=Fin.ext (hall_Z_last kz pkz hkz2 htkz)
    subst hkx_eq hkz_eq
    cases hdy : delY
    ·
     exfalso
     have hyp : vegaPresent 1 delY delG (Sum.inr (Sum.inr true)):=hdy
     have hnty : ¬ G.Adj t (pre _ hyp):=hmiss_y_of_B 1 _ (hpre_mem _ hyp) (hpre_φ _ hyp) hb1
     refine hc6_bad (Sum.inl ⟨0,by decide⟩) (Sum.inr (Sum.inl (true,0))) (Sum.inr (Sum.inr true))
      (Sum.inr (Sum.inl (true,2))) (Sum.inl ⟨4,by decide⟩) pkx trivial hyp trivial pkz
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      htkx (by simp [vegaAdj]) rfl rfl (by simp [vegaAdj]) htkz.symm ?_ ?_ hnty
     ·intro u hu htu ⟨h1,h2⟩
      rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
      ·rw [hφu] at h1 h2;simp only [vegaAdj] at h1 h2
       have : colK 1 k=0:=h1;have : colK 1 k=2:=h2;omega
      ·rw [hφu] at h1 h2;cases b
       ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
        rw [hu_eq] at htu;fin_cases c<;>first | exact ha0 htu | exact ha1 htu | exact ha2 htu
       ·exact h1.1 rfl
      ·rw [hφu] at h1;cases b;cases h1;exact hmiss_y_of_B 1 u hu hφu hb1 htu
     ·intro u hu ⟨h1,h2,h3⟩
      rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
      ·rw [hφu] at h2;exact h2
      ·rw [hφu] at h1 h2 h3;cases b
       ·cases h2
       ·have : (0 : Fin 3)=c:=h1;have : (2 : Fin 3)=c:=h3;omega
      ·rw [hφu] at h1;exact h1
    ·
     have hpres12 : ∀ s∈S',vegaPresent 1 true true (iso.φ s):=fun s hs=>by
      have h:=hφ_pres s hs;generalize iso.φ s=z at h ⊢;rwa [hdy,hdg] at h
     let φ' : V→ Fin 5 ⊕ (Bool × Fin 3) ⊕ Bool:=fun s =>
      if s=t then Sum.inr (Sum.inr true) else perm12 (iso.φ s)
     have ht_adj_iff : ∀ u∈S',G.Adj t u↔vegaAdj 1 (Sum.inr (Sum.inr true)) (perm12 (iso.φ u)):=by
      intro u hu
      have hp:=hpres12 u hu
      rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
      ·fin_cases k<;>dsimp only at hφu ⊢
       ·have hu_eq : u=pre (Sum.inl ⟨0,by decide⟩) pkx:=iso.hinj u hu _ (hpre_mem _ pkx) (by simp only [hφu,hpre_φ])
        rw [hu_eq];simp only [perm12,vegaAdj,iff_true];exact htkx
       ·simp only [perm12,vegaAdj,iff_false];intro htu
        have hp1 : vegaPresent 1 delY delG (Sum.inl ⟨1,by decide⟩):=hφu ▸ hφ_pres u hu
        have hu_eq : u=pre (Sum.inl ⟨1,by decide⟩) hp1:=iso.hinj u hu _ (hpre_mem _ hp1) (by simp only [hφu,hpre_φ])
        exact absurd (hall_X_0 ⟨1,by decide⟩ hp1 (by simp [colK]) (hu_eq ▸ htu)) (by decide)
       ·simp only [perm12,vegaAdj,Bool.false_eq_true,iff_false]
        exact hmiss_col_of_B 1 u hu ⟨2,by decide⟩ hφu (by simp [colK]) hb1
       ·rw [hφu] at hp;simp [vegaPresent] at hp
       ·have hu_eq : u=pre (Sum.inl ⟨4,by decide⟩) pkz:=iso.hinj u hu _ (hpre_mem _ pkz) (by simp only [hφu,hpre_φ])
        rw [hu_eq];simp only [perm12,vegaAdj,iff_true];exact htkz
      ·cases b<;>fin_cases c<;>dsimp only at hφu ⊢
       ·have hu_eq : u=hA 0:=iso.hinj u hu (hA 0) (hA_mem 0) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,ha0]
       ·have hu_eq : u=hA 1:=iso.hinj u hu (hA 1) (hA_mem 1) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,ha1]
       ·have hu_eq : u=hA 2:=iso.hinj u hu (hA 2) (hA_mem 2) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,ha2]
       ·have hu_eq : u=hB 0:=iso.hinj u hu (hB 0) (hB_mem 0) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,hb0]
       ·have hu_eq : u=hB 1:=iso.hinj u hu (hB 1) (hB_mem 1) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,hb1]
       ·have hu_eq : u=hB 2:=iso.hinj u hu (hB 2) (hB_mem 2) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm12,vegaAdj,hb2]
      ·cases b
       ·have hu_eq : u=x:=iso.hinj u hu x hx_mem (by rw [hφu,hx_φ]);rw [hu_eq];simp [perm12,vegaAdj,htx]
       ·rw [hφu] at hp;simp [vegaPresent] at hp
     refine ⟨false,true,⟨{
      hq:=le_refl 1,φ:=φ',
      hinj:=fun u hu v hv hφ=>by
       dsimp only [φ'] at hφ
       by_cases hut : u=t<;>by_cases hvt : v=t
       ·exact hut.trans hvt.symm
       ·rw [if_pos hut,if_neg hvt] at hφ
        exact (perm12_ney _ (hpres12 v (mem_erase.mpr ⟨hvt,hv⟩)) hφ.symm).elim
       ·rw [if_neg hut,if_pos hvt] at hφ
        exact (perm12_ney _ (hpres12 u (mem_erase.mpr ⟨hut,hu⟩)) hφ).elim
       ·rw [if_neg hut,if_neg hvt] at hφ
        have h1:=perm12_inj _ _ (hpres12 u (mem_erase.mpr ⟨hut,hu⟩))
         (hpres12 v (mem_erase.mpr ⟨hvt,hv⟩)) hφ
        exact iso.hinj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩) h1,
      hAdj:=fun u hu v hv=>by
       dsimp only [φ']
       by_cases hut : u=t<;>by_cases hvt : v=t
       ·subst hut hvt;simp [vegaAdj]
       ·subst hut;rw [if_pos rfl,if_neg hvt];exact ht_adj_iff v (mem_erase.mpr ⟨hvt,hv⟩)
       ·subst hvt;rw [if_neg hut,if_pos rfl,adj_comm,vegaAdj_symm]
        exact ht_adj_iff u (mem_erase.mpr ⟨hut,hu⟩)
       ·rw [if_neg hut,if_neg hvt,
          perm12_adj _ _ (hpres12 u (mem_erase.mpr ⟨hut,hu⟩))
           (hpres12 v (mem_erase.mpr ⟨hvt,hv⟩))]
        exact iso.hAdj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩),
      hSurj:=fun z'=>by
       constructor
       ·intro hz'
        by_cases hzy : z'=Sum.inr (Sum.inr true)
        ·subst hzy;exact ⟨t,htS,by simp [φ']⟩
        ·rcases perm12_surj z' hz' hzy with ⟨z,hzp,rfl⟩
         have hzp' : vegaPresent 1 delY delG z:=by rw [hdy,hdg];exact hzp
         exact ⟨pre z hzp',hpre_S z hzp',by simp [φ',hpre_ne z hzp',hpre_φ z hzp']⟩
       ·rintro ⟨s,hs,rfl⟩
        dsimp only [φ'];split_ifs with hst
        ·simp [vegaPresent]
        ·exact perm12_pres _ (hpres12 s (mem_erase.mpr ⟨hst,hs⟩))
     }⟩⟩
 ·have htx : G.Adj t x:=by
   by_contra hntx
   rcases hMax.2 t htS x hx_S hx_ne.symm hntx with ⟨p,hpS,htp,hxp⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [iso.hAdj x hx_mem p hpS'] at hxp;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hxp
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hxp;exact hxp
   ·rw [hφp] at hxp;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact ha0 htp | exact ha1 htp | exact ha2 htp
    ·cases hxp
   ·rw [hφp] at hxp;cases b
    ·exact hxp rfl
    ·exact hmiss_y_of_B 2 p hpS' hφp hb2 htp
  have hex_X : ∃ kx : Fin (3*q+2),∃ pkx : vegaPresent q delY delG (Sum.inl kx),colK q kx=0∧G.Adj t (pre (Sum.inl kx) pkx):=by
   rcases hMax.2 t htS (hB 0) (hB_S 0) (hB_ne 0).symm hb0 with ⟨p,hpS,htp,hpu⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [adj_comm,iso.hAdj p hpS' (hB 0) (hB_mem 0)] at hpu;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpu
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hpu
    have hpk : vegaPresent q delY delG (Sum.inl k):=hφp ▸ hφ_pres p hpS'
    exact ⟨k,hpk,hpu,(iso.hinj p hpS' _ (hpre_mem _ hpk) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp⟩
   ·rw [hφp] at hpu;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact (ha0 htp).elim | exact (ha1 htp).elim | exact (ha2 htp).elim
    ·exact (hpu.1 rfl).elim
   ·rw [hφp] at hpu;cases b;cases hpu;exact (hmiss_y_of_B 2 p hpS' hφp hb2 htp).elim
  have hex_Y : ∃ ky : Fin (3*q+2),∃ pky : vegaPresent q delY delG (Sum.inl ky),colK q ky=1∧G.Adj t (pre (Sum.inl ky) pky):=by
   rcases hMax.2 t htS (hB 1) (hB_S 1) (hB_ne 1).symm hb1 with ⟨p,hpS,htp,hpv⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [adj_comm,iso.hAdj p hpS' (hB 1) (hB_mem 1)] at hpv;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpv
   rcases hφp : iso.φ p with k | ⟨b,c⟩ | b
   ·rw [hφp] at hpv
    have hpk : vegaPresent q delY delG (Sum.inl k):=hφp ▸ hφ_pres p hpS'
    exact ⟨k,hpk,hpv,(iso.hinj p hpS' _ (hpre_mem _ hpk) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp⟩
   ·rw [hφp] at hpv;cases b
    ·have hp_eq : p=hA c:=iso.hinj p hpS' (hA c) (hA_mem c) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
     rw [hp_eq] at htp;fin_cases c<;>first | exact (ha0 htp).elim | exact (ha1 htp).elim | exact (ha2 htp).elim
    ·exact (hpv.1 rfl).elim
   ·rw [hφp] at hpv;cases b;cases hpv;exact (hmiss_y_of_B 2 p hpS' hφp hb2 htp).elim
  rcases hex_X with ⟨kx,pkx,hkx0,htkx⟩
  rcases hex_Y with ⟨ky,pky,hky1,htky⟩
  have hall_X_q : ∀ k : Fin (3*q+2),∀ pk : vegaPresent q delY delG (Sum.inl k),
    colK q k=0→ G.Adj t (pre (Sum.inl k) pk)→ k.1=q:=by
   intro k pk hk0 htk
   by_contra hk_lt
   have hk_le : k.1 < q:=by unfold colK at hk0;split_ifs at hk0 with a1 a2;omega;cases hk0;cases hk0
   let r0 : Fin (3*q+2):=⟨q+1+k.1,by omega⟩
   let m0 : Fin (3*q+2):=⟨3*q+1,by omega⟩
   refine hcase_singB_c6 2 hb2 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
    htx k r0 m0 pk (Or.inr (by dsimp [r0];omega)) (Or.inr (by dsimp [m0];omega))
    (by rw [hk0];decide) (by unfold colK;dsimp [r0];rw [if_neg (by omega),if_pos (by omega)];decide)
    (by unfold colK;dsimp [m0];rw [if_neg (by omega),if_neg (by omega)])
    (by rw [hk0];unfold colK;dsimp [r0];rw [if_neg (by omega),if_pos (by omega)];decide) htk ?_ ?_
   ·simp only [vegaAdj,r0]
    have hm : (q+1+k.1+(3*q+2) - k.1) % (3*q+2)=q+1:=by
     rw [show q+1+k.1+(3*q+2) - k.1=(q+1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
   ·simp only [vegaAdj,r0,m0]
    have hm : (3*q+1+(3*q+2) - (q+1+k.1)) % (3*q+2)=2*q - k.1:=by
     rw [show 3*q+1+(3*q+2) - (q+1+k.1)=(2*q - k.1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
  have hall_Y_q1 : ∀ k : Fin (3*q+2),∀ pk : vegaPresent q delY delG (Sum.inl k),
    colK q k=1→ G.Adj t (pre (Sum.inl k) pk)→ k.1=q+1:=by
   intro k pk hk1 htk
   by_contra hk_gt
   have hk_bd : q+2≤k.1∧k.1≤2*q+1:=by
    unfold colK at hk1;split_ifs at hk1 with a1 a2;cases hk1;omega;cases hk1
   let r0 : Fin (3*q+2):=⟨1,by omega⟩
   have hr0v : r0.1=1:=rfl
   let m0 : Fin (3*q+2):=⟨2*q+2,by omega⟩
   refine hcase_singB_c6 2 hb2 (fun c=>by fin_cases c<;>assumption) (fun c hc=>by fin_cases c<;>first | exact absurd rfl hc | assumption)
    htx k r0 m0 pk (Or.inr (by rw [hr0v];omega)) (Or.inr (by dsimp [m0];omega))
    (by rw [hk1];decide) (by unfold colK;rw [hr0v,if_pos (by omega)];decide)
    (by unfold colK;dsimp [m0];rw [if_neg (by omega),if_neg (by omega)])
    (by rw [hk1];unfold colK;rw [hr0v,if_pos (by omega)];decide) htk ?_ ?_
   ·simp only [vegaAdj,hr0v]
    have hm : (1+(3*q+2) - k.1) % (3*q+2)=3*q+3 - k.1:=by
     rw [show 1+(3*q+2) - k.1=3*q+3 - k.1 by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
   ·simp only [vegaAdj,hr0v,m0]
    have hm : (2*q+2+(3*q+2) - 1) % (3*q+2)=2*q+1:=by
     rw [show 2*q+2+(3*q+2) - 1=(2*q+1)+(3*q+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm];omega
  by_cases hq2 : 2≤q
  ·
   exfalso
   let k1 : Fin (3*q+2):=⟨1,by omega⟩
   have hk1v : k1.1=1:=rfl
   have pk1 : vegaPresent q delY delG (Sum.inl k1):=Or.inr (by rw [hk1v];omega)
   have hnt1 : ¬ G.Adj t (pre (Sum.inl k1) pk1):=fun h=>by
    have:=hall_X_q k1 pk1 (by unfold colK;rw [hk1v,if_pos (by omega)]) h;rw [hk1v] at this;omega
   rcases hMax.2 t htS (pre (Sum.inl k1) pk1) (hpre_S _ pk1) (hpre_ne _ pk1).symm hnt1 with ⟨p,hpS,htp,hp1⟩
   have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
   rw [adj_comm,iso.hAdj p hpS' _ (hpre_mem _ pk1)] at hp1;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hp1
   rcases hφp : iso.φ p with l | ⟨b,c⟩ | b
   ·rw [hφp] at hp1
    have hpl : vegaPresent q delY delG (Sum.inl l):=hφp ▸ hφ_pres p hpS'
    have hp_eq : p=pre (Sum.inl l) hpl:=iso.hinj p hpS' _ (hpre_mem _ hpl) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
    have hlc : colK q l=1:=by
     have hne2 : colK q l≠2:=fun h=>hmiss_col_of_B 2 p hpS' l hφp h hb2 htp
     have hne0 : colK q l≠0:=fun h=>by
      have hlq:=hall_X_q l hpl h (hp_eq ▸ htp)
      simp only [vegaAdj,k1,hlq] at hp1
      have hm : (1+(3*q+2) - q) % (3*q+2)=2*q+3:=by
       rw [show 1+(3*q+2) - q=2*q+3 by omega,Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hp1;omega
     revert hne0 hne2;generalize colK q l=cl;fin_cases cl<;>simp
    have hlq1:=hall_Y_q1 l hpl hlc (hp_eq ▸ htp)
    simp only [vegaAdj,k1,hlq1] at hp1
    have hm : (1+(3*q+2) - (q+1)) % (3*q+2)=2*q+2:=by
     rw [show 1+(3*q+2) - (q+1)=2*q+2 by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hp1;omega
   ·rw [hφp] at hp1;simp only [vegaAdj,k1,show 1≤q by omega,↓reduceIte] at hp1;subst hp1
    cases b
    ·exact ha0 ((iso.hinj p hpS' (hA 0) (hA_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
    ·exact hb0 ((iso.hinj p hpS' (hB 0) (hB_mem 0) (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)
   ·rw [hφp] at hp1;exact hp1
  ·
   have hq1 : q=1:=by omega
   subst hq1
   have hkx_eq : kx=⟨1,by decide⟩:=Fin.ext (hall_X_q kx pkx hkx0 htkx)
   have hky_eq : ky=⟨2,by decide⟩:=Fin.ext (hall_Y_q1 ky pky hky1 htky)
   subst hkx_eq hky_eq
   cases hdy : delY
   ·
    exfalso
    have hyp : vegaPresent 1 delY delG (Sum.inr (Sum.inr true)):=hdy
    have hnty : ¬ G.Adj t (pre _ hyp):=hmiss_y_of_B 2 _ (hpre_mem _ hyp) (hpre_φ _ hyp) hb2
    refine hc6_bad (Sum.inl ⟨1,by decide⟩) (Sum.inr (Sum.inl (true,0))) (Sum.inr (Sum.inr true))
     (Sum.inr (Sum.inl (true,1))) (Sum.inl ⟨2,by decide⟩) pkx trivial hyp trivial pky
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     htkx (by simp [vegaAdj]) rfl rfl (by simp [vegaAdj]) htky.symm ?_ ?_ hnty
    ·intro u hu htu ⟨h1,h2⟩
     rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
     ·rw [hφu] at h1 h2;simp only [vegaAdj] at h1 h2
      have : colK 1 k=0:=h1;have : colK 1 k=1:=h2;omega
     ·rw [hφu] at h1 h2;cases b
      ·have hu_eq : u=hA c:=iso.hinj u hu (hA c) (hA_mem c) (by simp only [hφu,hA_φ,hB_φ,hx_φ,hpre_φ])
       rw [hu_eq] at htu;fin_cases c<;>first | exact ha0 htu | exact ha1 htu | exact ha2 htu
      ·exact h1.1 rfl
     ·rw [hφu] at h1;cases b;cases h1;exact hmiss_y_of_B 2 u hu hφu hb2 htu
    ·intro u hu ⟨h1,h2,h3⟩
     rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
     ·rw [hφu] at h2;exact h2
     ·rw [hφu] at h1 h2 h3;cases b
      ·cases h2
      ·have : (0 : Fin 3)=c:=h1;have : (1 : Fin 3)=c:=h3;omega
     ·rw [hφu] at h1;exact h1
   ·
    have hpres13 : ∀ s∈S',vegaPresent 1 true delG (iso.φ s):=fun s hs=>by
     have h:=hφ_pres s hs;generalize iso.φ s=z at h ⊢;rwa [hdy] at h
    let φ' : V→ Fin 5 ⊕ (Bool × Fin 3) ⊕ Bool:=fun s =>
     if s=t then Sum.inr (Sum.inr true) else perm13 (iso.φ s)
    have ht_adj_iff : ∀ u∈S',G.Adj t u↔vegaAdj 1 (Sum.inr (Sum.inr true)) (perm13 (iso.φ u)):=by
     intro u hu
     have hp:=hpres13 u hu
     rcases hφu : iso.φ u with k | ⟨b,c⟩ | b
     ·fin_cases k<;>dsimp only at hφu ⊢
      ·simp only [perm13,vegaAdj,iff_false];intro htu
       have hp0 : vegaPresent 1 delY delG (Sum.inl ⟨0,by decide⟩):=hφu ▸ hφ_pres u hu
       have hu_eq : u=pre (Sum.inl ⟨0,by decide⟩) hp0:=iso.hinj u hu _ (hpre_mem _ hp0) (by simp only [hφu,hpre_φ])
       exact absurd (hall_X_q ⟨0,by decide⟩ hp0 (by simp [colK]) (hu_eq ▸ htu)) (by decide)
      ·have hu_eq : u=pre (Sum.inl ⟨1,by decide⟩) pkx:=iso.hinj u hu _ (hpre_mem _ pkx) (by simp only [hφu,hpre_φ])
       rw [hu_eq];simp only [perm13,vegaAdj,iff_true];exact htkx
      ·have hu_eq : u=pre (Sum.inl ⟨2,by decide⟩) pky:=iso.hinj u hu _ (hpre_mem _ pky) (by simp only [hφu,hpre_φ])
       rw [hu_eq];simp only [perm13,vegaAdj,iff_true];exact htky
      ·simp only [perm13,vegaAdj,iff_false];intro htu
       have hp3 : vegaPresent 1 delY delG (Sum.inl ⟨3,by decide⟩):=hφu ▸ hφ_pres u hu
       have hu_eq : u=pre (Sum.inl ⟨3,by decide⟩) hp3:=iso.hinj u hu _ (hpre_mem _ hp3) (by simp only [hφu,hpre_φ])
       exact absurd (hall_Y_q1 ⟨3,by decide⟩ hp3 (by simp [colK]) (hu_eq ▸ htu)) (by decide)
      ·simp only [perm13,vegaAdj,Bool.false_eq_true,iff_false]
       exact hmiss_col_of_B 2 u hu ⟨4,by decide⟩ hφu (by simp [colK]) hb2
     ·cases b<;>fin_cases c<;>dsimp only at hφu ⊢
      ·have hu_eq : u=hA 0:=iso.hinj u hu (hA 0) (hA_mem 0) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,ha0]
      ·have hu_eq : u=hA 1:=iso.hinj u hu (hA 1) (hA_mem 1) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,ha1]
      ·have hu_eq : u=hA 2:=iso.hinj u hu (hA 2) (hA_mem 2) (by rw [hφu,hA_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,ha2]
      ·have hu_eq : u=hB 0:=iso.hinj u hu (hB 0) (hB_mem 0) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,hb0]
      ·have hu_eq : u=hB 1:=iso.hinj u hu (hB 1) (hB_mem 1) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,hb1]
      ·have hu_eq : u=hB 2:=iso.hinj u hu (hB 2) (hB_mem 2) (by rw [hφu,hB_φ];rfl);rw [hu_eq];simp [perm13,vegaAdj,hb2]
     ·cases b
      ·have hu_eq : u=x:=iso.hinj u hu x hx_mem (by rw [hφu,hx_φ]);rw [hu_eq];simp [perm13,vegaAdj,htx]
      ·rw [hφu] at hp;simp [vegaPresent] at hp
    refine ⟨false,delG,⟨{
     hq:=le_refl 1,φ:=φ',
     hinj:=fun u hu v hv hφ=>by
      dsimp only [φ'] at hφ
      by_cases hut : u=t<;>by_cases hvt : v=t
      ·exact hut.trans hvt.symm
      ·rw [if_pos hut,if_neg hvt] at hφ
       exact (perm13_ney delG _ (hpres13 v (mem_erase.mpr ⟨hvt,hv⟩)) hφ.symm).elim
      ·rw [if_neg hut,if_pos hvt] at hφ
       exact (perm13_ney delG _ (hpres13 u (mem_erase.mpr ⟨hut,hu⟩)) hφ).elim
      ·rw [if_neg hut,if_neg hvt] at hφ
       have h1:=perm13_inj delG _ _ (hpres13 u (mem_erase.mpr ⟨hut,hu⟩))
        (hpres13 v (mem_erase.mpr ⟨hvt,hv⟩)) hφ
       exact iso.hinj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩) h1,
     hAdj:=fun u hu v hv=>by
      dsimp only [φ']
      by_cases hut : u=t<;>by_cases hvt : v=t
      ·subst hut hvt;simp [vegaAdj]
      ·subst hut;rw [if_pos rfl,if_neg hvt];exact ht_adj_iff v (mem_erase.mpr ⟨hvt,hv⟩)
      ·subst hvt;rw [if_neg hut,if_pos rfl,adj_comm,vegaAdj_symm]
       exact ht_adj_iff u (mem_erase.mpr ⟨hut,hu⟩)
      ·rw [if_neg hut,if_neg hvt,
         perm13_adj delG _ _ (hpres13 u (mem_erase.mpr ⟨hut,hu⟩))
          (hpres13 v (mem_erase.mpr ⟨hvt,hv⟩))]
       exact iso.hAdj u (mem_erase.mpr ⟨hut,hu⟩) v (mem_erase.mpr ⟨hvt,hv⟩),
     hSurj:=fun z'=>by
      constructor
      ·intro hz'
       by_cases hzy : z'=Sum.inr (Sum.inr true)
       ·subst hzy;exact ⟨t,htS,by simp [φ']⟩
       ·rcases perm13_surj delG z' hz' hzy with ⟨z,hzp,rfl⟩
        have hzp' : vegaPresent 1 delY delG z:=by rw [hdy];exact hzp
        exact ⟨pre z hzp',hpre_S z hzp',by simp [φ',hpre_ne z hzp',hpre_φ z hzp']⟩
      ·rintro ⟨s,hs,rfl⟩
       dsimp only [φ'];split_ifs with hst
       ·simp [vegaPresent]
       ·exact perm13_pres delG _ (hpres13 s (mem_erase.mpr ⟨hst,hs⟩))
    }⟩⟩
 ·exfalso
  let J : Finset (Fin (3*q+2)) :=
   Finset.univ.filter fun k=>∃ u∈S',iso.φ u=Sum.inl k∧G.Adj t u
  have hJind : ∀ k1∈J,∀ k2∈J,¬ vegaAndAdj q k1 k2:=by
   intro k1 hk1 k2 hk2 hadj
   rcases (mem_filter.mp hk1).2 with ⟨u1,hu1,hφ1,htu1⟩
   rcases (mem_filter.mp hk2).2 with ⟨u2,hu2,hφ2,htu2⟩
   exact hMax.1 t htS u1 (hS'sub hu1) u2 (hS'sub hu2)
    ⟨htu1,(iso.hAdj u1 hu1 u2 hu2).mpr (by rw [hφ1,hφ2];exact hadj),htu2.symm⟩
  have hhit : ∀ c : Fin 3,∃ k∈J,vegaInnerCol q k=c:=by
   intro c
   by_cases htx : G.Adj t x
   ·
    have hntb : ¬ G.Adj t (hB c):=by fin_cases c<;>assumption
    rcases hMax.2 t htS (hB c) (hB_S c) (hB_ne c).symm hntb with ⟨p,hpS,htp,hpb⟩
    have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
    rw [adj_comm,iso.hAdj p hpS' (hB c) (hB_mem c)] at hpb;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpb
    rcases hφp : iso.φ p with k | ⟨b,c'⟩ | b
    ·rw [hφp] at hpb
     exact ⟨k,mem_filter.mpr ⟨mem_univ k,⟨p,hpS',hφp,htp⟩⟩,hpb⟩
    ·rw [hφp] at hpb;cases b
     ·have hp_eq : p=hA c':=iso.hinj p hpS' (hA c') (hA_mem c') (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hp_eq] at htp;fin_cases c'<;>first | exact (ha0 htp).elim | exact (ha1 htp).elim | exact (ha2 htp).elim
     ·exact (hpb.1 rfl).elim
    ·rw [hφp] at hpb;cases b
     ·cases hpb
     ·exact (hMax.1 t htS x hx_S p hpS ⟨htx,(iso.hAdj x hx_mem p hpS').mpr (by simp only [hx_φ,hφp,vegaAdj];decide),htp.symm⟩).elim
   ·
    have hnta : ¬ G.Adj t (hA c):=by fin_cases c<;>assumption
    rcases hMax.2 t htS (hA c) (hA_S c) (hA_ne c).symm hnta with ⟨p,hpS,htp,hpa⟩
    have hpS' : p∈S':=mem_erase.mpr ⟨(G.ne_of_adj htp).symm,hpS⟩
    rw [adj_comm,iso.hAdj p hpS' (hA c) (hA_mem c)] at hpa;simp only [hA_φ,hB_φ,hx_φ,hpre_φ] at hpa
    rcases hφp : iso.φ p with k | ⟨b,c'⟩ | b
    ·rw [hφp] at hpa
     exact ⟨k,mem_filter.mpr ⟨mem_univ k,⟨p,hpS',hφp,htp⟩⟩,hpa⟩
    ·rw [hφp] at hpa;cases b
     ·exact (hpa.1 rfl).elim
     ·have hp_eq : p=hB c':=iso.hinj p hpS' (hB c') (hB_mem c') (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])
      rw [hp_eq] at htp;fin_cases c'<;>first | exact (hb0 htp).elim | exact (hb1 htp).elim | exact (hb2 htp).elim
    ·rw [hφp] at hpa;cases b
     ·exact (htx ((iso.hinj p hpS' x hx_mem (by simp only [hφp,hA_φ,hB_φ,hx_φ,hpre_φ])) ▸ htp)).elim
     ·cases hpa
  exact and_no_rainbow_indep q J hJind ⟨hhit 0,hhit 1,hhit 2⟩
end OMA.R3H2.BT_M12_Induction
namespace OMA.R3H2.BT_M13_Assembly
open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.BT_M0_M1_Transfer
open OMA.R3H2.BT_M8_Charact
open OMA.R3H2.BT_M11_Deletion
open OMA.R3H2.BT_M12_Induction
theorem good_weighted_is_vega {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V) (hS : S.Nonempty)
  (hMax : MaxTF G S) (hTF : TwinFree G S) (hnc : ¬ HasCol3 G S)
  (w : V→ ℝ) (hw_nn : ∀ s∈S,0≤w s) (hw_sum : (∑ s∈S,w s)=1)
  (hdeg : ∀ s∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj s u then w u else 0) :
  ∃ (q : ℕ) (delY delG : Bool),Nonempty (IsVegaIso G S q delY delG):=by
 suffices h : ∀ n : ℕ,∀ S : Finset V,S.card=n→ S.Nonempty →
   MaxTF G S→ TwinFree G S→ ¬ HasCol3 G S →
   ∀ w : V→ ℝ,(∀ s∈S,0≤w s)→ (∑ s∈S,w s)=1 →
   (∀ s∈S,(1 / 3 : ℝ) < ∑ u∈S,if G.Adj s u then w u else 0) →
   ∃ (q : ℕ) (delY delG : Bool),Nonempty (IsVegaIso G S q delY delG) from
  h S.card S rfl hS hMax hTF hnc w hw_nn hw_sum hdeg
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro S hcard hS hMax hTF hnc w hw_nn hw_sum hdeg
  rcases deletion_step G S hS hMax hTF hnc w hw_nn hw_sum hdeg with hreg_nd | hdel
  ·rcases hreg_nd with ⟨w',δ,x,hδ,hw'_pos,hw'_sum,hreg,hxS,hx_min,hx_deg_min,d,hnodom⟩
   rcases non_dom_vega_iso G S hMax hTF w' δ hδ hw'_pos hw'_sum hreg x hxS hx_min hx_deg_min d hnodom with ⟨q,⟨iso⟩⟩
   exact ⟨q,true,true,⟨iso⟩⟩
  ·rcases hdel with ⟨t,htS,w'',hMax',hTF',hnc',hw''_nn,hw''_sum,hdeg''⟩
   have hS'ne : (S.erase t).Nonempty :=
    erase_nonempty_of_wDeg_gt_third G S w hw_nn hw_sum hdeg t htS
   have hlt : (S.erase t).card < n:=by
    rw [← hcard];exact card_erase_lt_of_mem htS
   rcases ih _ hlt (S.erase t) rfl hS'ne hMax' hTF' hnc' w'' hw''_nn hw''_sum hdeg'' with ⟨q,delY,delG,⟨iso⟩⟩
   rcases vega_induction_step G S hMax hTF w hw_nn hw_sum hdeg t htS q delY delG iso with ⟨delY',delG',⟨iso'⟩⟩
   exact ⟨q,delY',delG',⟨iso'⟩⟩
theorem OMA_BT_H1 :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
   G.CliqueFree 3→ ¬ G.Colorable 3 →
   (∀ v : V,Fintype.card V < 3*(G.neighborSet v).ncard) →
   ∃ (q : ℕ) (delY delG : Bool) (φ : V→ Fin (3*q+2) ⊕ (Bool × Fin 3) ⊕ Bool),
    1≤q ∧
    (∀ u v,G.Adj u v →
     match φ u,φ v with
     | Sum.inl k,Sum.inl l =>
       q+1≤(l.1+(3*q+2) - k.1) % (3*q+2)∧(l.1+(3*q+2) - k.1) % (3*q+2)≤2*q+1
     | Sum.inl k,Sum.inr (Sum.inl (_,c)) | Sum.inr (Sum.inl (_,c)),Sum.inl k =>
       (if k.1≤q then (0 : Fin 3) else if k.1≤2*q+1 then 1 else 2)=c
     | Sum.inr (Sum.inl (b1,c1)),Sum.inr (Sum.inl (b2,c2))=>b1≠b2∧c1≠c2
     | Sum.inr (Sum.inl (b1,_)),Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2),Sum.inr (Sum.inl (b1,_))=>b1=b2
     | Sum.inr (Sum.inr b1),Sum.inr (Sum.inr b2)=>b1≠b2
     | _,_=>False) ∧
    (∀ t,(match t with
     | Sum.inr (Sum.inr true)=>delY=false
     | Sum.inl k=>delG=false∨k.1≠2*q+1
     | _=>True)↔∃ v,φ v=t):=by
 intro V _ G hTF hnc hdeg
 classical
 rcases reduce_to_good_weighted_graph G hTF hnc hdeg with
  ⟨G',hDec,S,π,w,hGsub,hG'TF,hS_ne,hπ_mem,hπ_fix,hπ_twin,hG_π,hMax,hTF',hnc',hw_pos,hw_sum,hdeg'⟩
 let : DecidableRel G'.Adj:=hDec
 rcases good_weighted_is_vega G' S hS_ne hMax hTF' hnc' w (fun s hs=>le_of_lt (hw_pos s hs)) hw_sum hdeg'
  with ⟨q,delY,delG,⟨iso⟩⟩
 refine ⟨q,delY,delG,fun v=>iso.φ (π v),iso.hq,?_,?_⟩
 ·intro u v huv
  have hadj : G'.Adj (π u) (π v):=hG_π u v huv
  exact (iso.hAdj (π u) (hπ_mem u) (π v) (hπ_mem v)).mp hadj
 ·intro z
  change vegaPresent q delY delG z↔∃ v,iso.φ (π v)=z
  rw [iso.hSurj z]
  constructor
  ·rintro ⟨s,hs,hφs⟩;exact ⟨s,by rw [hπ_fix s hs,hφs]⟩
  ·rintro ⟨v,hφv⟩;exact ⟨π v,hπ_mem v,hφv⟩
end OMA.R3H2.BT_M13_Assembly
theorem OMA_H1_standalone :
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  G.CliqueFree 3 → ¬ G.Colorable 3 →
  (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
  ∃ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
   1 ≤ q ∧
   (∀ u v, G.Adj u v →
    match φ u, φ v with
    | Sum.inl k, Sum.inl l =>
     q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
    | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
     (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
    | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
    | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
    | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
    | _, _ => False) ∧
   (∀ t, (match t with
    | Sum.inr (Sum.inr true) => delY = false
    | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
    | _ => True) ↔ ∃ v, φ v = t) :=
 OMA.R3H2.BT_M13_Assembly.OMA_BT_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H1_R1.H1 := OMA_H1_standalone
