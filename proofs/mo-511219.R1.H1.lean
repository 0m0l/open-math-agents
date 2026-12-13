import OMAReductions.R_mo_511219_R1

/-! Distances from a fan and from a triangulation adjacent to the fan.
The fan-distance statistic is classical, see e.g. Ceballos et al.,
https://dmtcs.episciences.org/articles/2540 and the original question
https://mathoverflow.net/questions/511219 . For the adjacent triangulation,
the correction records the flipped vertex's degree. The proofs below use
only ordered endpoints, maximality, and induction along diagonal exchanges. -/

namespace EarDistance

theorem certify {V : Type*} (G : SimpleGraph V) (r : V) (p : V → ℤ)
    (nonneg : ∀ v, 0 ≤ p v) (zero : p r=0)
    (lip : ∀ x y, G.Adj x y → p y ≤ p x+1)
    (desc : ∀ x, x≠r → ∃ y, G.Adj x y ∧ p y < p x) (x : V) :
    G.Reachable r x ∧ (G.dist r x : ℤ)=p x := by
  classical
  have short (z : V) : ∃ w : G.Walk z r, w.length ≤ (p z).toNat := by
    induction h : (p z).toNat using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases e : z=r
      · subst z
        exact ⟨.nil, by simp⟩
      · obtain ⟨y,hy,less⟩ := desc z e
        have small : (p y).toNat<n := by have := nonneg y; have := nonneg z; omega
        obtain ⟨w,hw⟩ := ih _ small y rfl
        refine ⟨.cons hy w, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
  have lower {u v : V} (w : G.Walk u v) : p v ≤ p u+w.length := by
    induction w with
    | nil => simp
    | cons h w ih =>
      have e := lip _ _ h
      simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  obtain ⟨w,hw⟩ := short x
  have reach : G.Reachable r x := ⟨w.reverse⟩
  obtain ⟨q,hq⟩ := reach.exists_walk_length_eq_dist
  have lo := lower q
  rw [zero,zero_add,hq] at lo
  have hi := G.dist_le w.reverse
  rw [SimpleGraph.Walk.length_reverse] at hi
  exact ⟨reach,by have := nonneg x; omega⟩

end EarDistance

open OMA.S_mo_511219
namespace EarDistance

theorem crosses_short {n : ℕ} (j l r : Fin n) (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {d : Fin n × Fin n} (hd : IsDiag n d) :
    Crosses (l,r) d ↔ d.1=j ∨ d.2=j := by
  rcases d with ⟨a,b⟩
  simp only [Crosses, IsDiag, Fin.lt_def, Fin.ext_iff] at hd ⊢
  omega

theorem no_incident {n : ℕ} [NeZero n] (j l r : Fin n) (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) (U : Tri n) :
    (l,r) ∈ U.val ↔ (U.val.filter (fun d => d.1=j ∨ d.2=j)).card=0 := by
  classical
  have short : IsDiag n (l,r) := by
    have := hj.1
    change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    simp only [Fin.val_zero] at this
    omega
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro ear d hd hit
    exact U.prop.2.1 _ ear d hd ((crosses_short j l r hl hr (U.prop.1 d hd)).mpr hit)
  · intro h
    by_contra miss
    obtain ⟨d,hd,hd'⟩ := U.prop.2.2 (l,r) short miss
    exact h hd ((crosses_short j l r hl hr (U.prop.1 d hd)).mp hd')

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

def raw {n : ℕ} (U : Tri n) := (U.val.filter (fun d => d.1.val ≠ 0)).card
def deg {n : ℕ} (j : Fin n) (U : Tri n) := (U.val.filter (fun d => d.1=j ∨ d.2=j)).card
def score {n : ℕ} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  (raw U : ℤ)+1-((if (0,j) ∈ U.val then 0 else 2-deg j U : ℕ) : ℤ)
noncomputable def fan (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun d => IsDiag n d ∧ d.1.val=0)

theorem fan_empty (n : ℕ) {S : Finset (Fin n × Fin n)} (h : S ⊆ fan n) :
    S.filter (fun d => d.1.val ≠ 0)=∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd
  exact not_not_intro (Finset.mem_filter.mp (h hd)).2.2

theorem not_leftzero {n : ℕ} [NeZero n] {j l : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) : l.val≠0 := by
  have h := hj.1
  simp only [Fin.val_zero] at h
  omega

theorem nonnegative {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j))
    (ear : ∀ U : Tri n, (l,r)∈U.val ↔ deg j U=0) (U : Tri n) : 0 ≤ score j U := by
  unfold score
  by_cases hit : (0,j)∈U.val
  · simp [hit]
    positivity
  · rw [if_neg hit]
    by_cases zero : deg j U=0
    · have d : 0 < raw U := Finset.card_pos.mpr
        ⟨(l,r),Finset.mem_filter.mpr ⟨(ear U).mpr zero,not_leftzero hl hj⟩⟩
      omega
    · omega

theorem at_near {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (ear : (l,r)∈T.val ↔ deg j T=0) : score j T=0 := by
  have hleft := not_leftzero hl hj
  have hne : (0,j)≠(l,r) := by
    intro he
    have eq := congrArg (fun d : Fin n × Fin n => d.1.val) he
    simp only [Fin.val_zero] at eq
    exact hleft eq.symm
  have miss : (0,j)∉T.val := by simp [root,hne]
  have hdeg := ear.mp (by simp [root])
  have hraw : raw T=1 := by
    unfold raw
    rw [root,Finset.filter_insert]
    rw [if_pos hleft,fan_empty n (Finset.erase_subset _ _)]
    simp
  simp [score,hraw,hdeg,miss]

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem filter_step {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {d : α} {B : Finset α} (hd : d∉B) :
    ((insert d B).filter p).card=(B.filter p).card+if p d then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem (fun hm => hd (Finset.mem_filter.mp hm).1)
  · simp

theorem flip_bound {n : ℕ} [NeZero n] {U V : Tri n}
    (B : Finset (Fin n × Fin n)) (d e : Fin n × Fin n)
    (hu : U.val=insert d B) (hv : V.val=insert e B) (hd : d∉B) (he : e∉B)
    (cross : Crosses d e)
    (side : ∀ j : Fin n, IsDiag n (0,j) → (0,j)∉U.val → (0,j)∉V.val →
      d.1.val=0 → e.1≠j ∧ e.2≠j) :
    raw V ≤ raw U+1 ∧ ∀ j : Fin n, IsDiag n (0,j) → score j V ≤ score j U+1 := by
  have ur : raw U = (B.filter (fun z => z.1.val≠0)).card + if d.1.val≠0 then 1 else 0 := by
    unfold raw
    rw [hu,filter_step _ hd]
  have vr : raw V = (B.filter (fun z => z.1.val≠0)).card + if e.1.val≠0 then 1 else 0 := by
    unfold raw
    rw [hv,filter_step _ he]
  have raw1 : raw V ≤ raw U+1 := by split_ifs at ur vr <;> omega
  refine ⟨raw1,?_⟩
  intro j hj
  by_cases hit : (0,j)∈U.val
  · simp only [score,if_pos hit]
    split_ifs <;> omega
  · by_cases entered : (0,j)∈V.val
    · have hb : (0,j)∉B := by intro h; exact hit (hu ▸ Finset.mem_insert_of_mem h)
      have eq : e=(0,j) := by have g := hv ▸ entered; simpa [hb,eq_comm] using g
      have left : d.1.val≠0 := by
        rw [eq] at cross
        simp only [Crosses,Fin.lt_def,Fin.val_zero] at cross
        omega
      have drop : raw V+1=raw U := by simp [left,eq] at ur vr; omega
      simp [score,hit,entered]
      omega
    · have ud : deg j U = (B.filter (fun z => z.1=j ∨ z.2=j)).card +
          if d.1=j ∨ d.2=j then 1 else 0 := by unfold deg; rw [hu,filter_step _ hd]
      have vd : deg j V = (B.filter (fun z => z.1=j ∨ z.2=j)).card +
          if e.1=j ∨ e.2=j then 1 else 0 := by unfold deg; rw [hv,filter_step _ he]
      have deg1 : deg j V≤deg j U+1 := by split_ifs at ud vd <;> omega
      have joint : raw U<raw V → deg j V≤deg j U := by
        intro inc
        by_cases h : d.1.val=0
        · obtain ⟨e1,e2⟩ := side j hj hit entered h
          simp only [e1,e2,or_self,if_false,add_zero] at vd
          split_ifs at ud <;> omega
        · rw [if_pos h] at ur
          split_ifs at vr <;> omega
      simp only [score,if_neg hit,if_neg entered]
      by_cases inc : raw U<raw V
      · have := joint inc
        omega
      · omega

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem cross_sym {n : ℕ} {x y : Fin n × Fin n} (h : Crosses x y) : Crosses y x :=
  h.symm

theorem side_cut {n : ℕ} [NeZero n] {d e g : Fin n × Fin n} {j : Fin n}
    (hd : d.1.val=0) (hit : e.1=j ∨ e.2=j) (h : Crosses d e)
    (hg : Crosses (0,j) g) : Crosses d g ∨ Crosses e g := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨c,f⟩
  rcases g with ⟨u,v⟩
  simp only [Crosses, Fin.lt_def, Fin.val_zero, Fin.ext_iff] at *
  omega

theorem lip_of_size {n : ℕ} [NeZero n] (U V : Tri n) (ad : (assoc n).Adj U V)
    (eqc : U.val.card=V.val.card) :
    raw V ≤ raw U+1 ∧ ∀ j : Fin n, IsDiag n (0,j) → score j V ≤ score j U+1 := by
  let B := U.val ∩ V.val
  have h := Finset.card_sdiff_comm eqc
  obtain ⟨ne,one | one⟩ := (SimpleGraph.fromRel_adj _ _ _).mp ad <;>
    change _ = 1 at one
  all_goals
    have oneU : (U.val \ V.val).card=1 := by omega
    have oneV : (V.val \ U.val).card=1 := by omega
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp oneU
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp oneV
    have dmem : d ∈ U.val \ V.val := hd ▸ Finset.mem_singleton_self d
    have emem : e ∈ V.val \ U.val := he ▸ Finset.mem_singleton_self e
    obtain ⟨du,dv⟩ := Finset.mem_sdiff.mp dmem
    obtain ⟨ev,eu⟩ := Finset.mem_sdiff.mp emem
    have hu : U.val=insert d B := by
      change U.val=insert d (U.val ∩ V.val)
      rw [←Finset.singleton_union, ←hd, Finset.sdiff_union_inter]
    have hv : V.val=insert e B := by
      change V.val=insert e (U.val ∩ V.val)
      rw [Finset.inter_comm,←Finset.singleton_union, ←he, Finset.sdiff_union_inter]
    have cross : Crosses d e := by
      obtain ⟨z,hz,hcross⟩ := U.prop.2.2 e (V.prop.1 e ev) eu
      rcases Finset.mem_insert.mp (hu ▸ hz) with rfl | bz
      · exact cross_sym hcross
      · exact False.elim (V.prop.2.1 e ev z (Finset.mem_inter.mp bz).2 hcross)
    apply flip_bound B d e hu hv (fun z => dv (Finset.mem_inter.mp z).2)
      (fun z => eu (Finset.mem_inter.mp z).1) cross
    intro j hj miss _ old
    have no : ¬ (e.1=j ∨ e.2=j) := by
      intro hit
      obtain ⟨g,gu,cg⟩ := U.prop.2.2 (0,j) hj miss
      rcases Finset.mem_insert.mp (hu ▸ gu) with eq | bg
      · subst g
        simp only [Crosses,Fin.lt_def,Fin.val_zero, old] at cg
        omega
      · rcases side_cut old hit cross cg with a | b
        · exact U.prop.2.1 d du g gu a
        · exact V.prop.2.1 e ev g (Finset.mem_inter.mp bg).2 b
    exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

end EarDistance

open OMA.S_mo_511219
namespace EarDistance

theorem valid_of_cross {n : ℕ} {h g : Fin n × Fin n} (cross : Crosses h g) : IsDiag n h := by
  have := g.1.isLt
  have := g.2.isLt
  simp only [Crosses,Fin.lt_def,IsDiag] at *
  omega

theorem separating_side {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (g : Fin n × Fin n) (cross : Crosses g (a,c) ∨ Crosses g (b,d))
    (ne1 : g≠(a,c)) (ne2 : g≠(b,d)) :
    ∃ h : Fin n × Fin n, Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
  have pairne (u v x y : Fin n) (h : ¬(u.val=x.val ∧ v.val=y.val)) : (u,v)≠(x,y) := by
    intro e
    exact h ⟨congrArg (fun w : Fin n × Fin n => w.1.val) e,
      congrArg (fun w : Fin n × Fin n => w.2.val) e⟩
  have side (u v : Fin n) (what : (u=a ∧ v=b) ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=d) ∨ (u=a ∧ v=d))
      (cut : Crosses g (u,v)) : ∃ h : Fin n × Fin n, Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
    refine ⟨(u,v),cut,pairne u v a c ?_,pairne u v b d ?_,?_,?_,?_⟩
    all_goals
      simp only [Crosses, Fin.lt_def, Fin.ext_iff] at *
    all_goals omega
  by_cases c1 : Crosses g (a,b)
  · exact side a b (.inl ⟨rfl,rfl⟩) c1
  by_cases c2 : Crosses g (b,c)
  · exact side b c (.inr (.inl ⟨rfl,rfl⟩)) c2
  by_cases c3 : Crosses g (c,d)
  · exact side c d (.inr (.inr (.inl ⟨rfl,rfl⟩))) c3
  apply side a d (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  rcases g with ⟨u,v⟩
  have n1 : ¬(u.val=a.val ∧ v.val=c.val) := fun h => ne1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have n2 : ¬(u.val=b.val ∧ v.val=d.val) := fun h => ne2 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [Crosses,Fin.lt_def,Fin.ext_iff] at *
  omega

theorem barrier {n : ℕ} {d f g : Fin n × Fin n} (old : Crosses d f) (cg : Crosses g d)
    (ne : g≠f) : ∃ h, Crosses g h ∧ h≠d ∧ ¬Crosses h d ∧
      ∀ z, Crosses h z → Crosses d z ∨ Crosses f z := by
  have gn : g≠d := by rintro rfl; simp [Crosses] at cg
  rcases d with ⟨a,c⟩
  rcases f with ⟨b,e⟩
  rcases old with ⟨ab,bc,ce⟩ | ⟨ba,ae,ec⟩
  · obtain ⟨h,cut,nd,_,nc,_,cov⟩ := separating_side ab bc ce g (.inl cg) gn ne
    exact ⟨h,cut,nd,nc,cov⟩
  · obtain ⟨h,cut,_,nd,_,nc,cov⟩ := separating_side ba ae ec g (.inr cg) ne gn
    exact ⟨h,cut,nd,nc,fun z hz => (cov z hz).symm⟩

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem only_spokes {n : ℕ} (U : Tri n) (z : raw U=0) : U.val=fan n := by
  have all : ∀ d∈U.val, d.1.val=0 := by
    have empty := Finset.card_eq_zero.mp z
    intro d hd
    by_contra neg
    have mem : d∈U.val.filter (fun d => d.1.val≠0) := Finset.mem_filter.mpr ⟨hd,neg⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  ext d
  constructor
  · intro hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.prop.1 d hd, all d hd⟩
  · intro hf
    obtain ⟨dg,fst⟩ := (Finset.mem_filter.mp hf).2
    by_contra miss
    obtain ⟨e,he,hc⟩ := U.prop.2.2 d dg miss
    have ef := all e he
    simp only [Crosses,Fin.lt_def,fst,ef] at hc
    omega

theorem near_is_adj {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T U : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (uf : U.val=fan n) : (assoc n).Adj U T := by
  have hle := not_leftzero hl hj
  have mem : (0,j)∈fan n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,rfl⟩
  have neq : (0,j)≠(l,r) := by
    intro eq
    have h := congrArg (fun z : Fin n × Fin n => z.1.val) eq
    exact hle h.symm
  have miss : (0,j)∉T.val := by simp [root,neq]
  have diff : U.val \ T.val = {(0,j)} := by
    ext d
    by_cases e : d=(0,j)
    · subst d
      simp [uf,mem,miss]
    · simp [uf,root,e]
      tauto
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  constructor
  · intro eq
    exact miss (eq ▸ uf ▸ mem)
  · exact Or.inl (by rw [diff]; simp)

theorem descending_from_moves {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (ear : ∀ U : Tri n, (l,r)∈U.val ↔ deg j U=0)
    (greedy : ∀ U : Tri n, 0<raw U → ∃ V, (assoc n).Adj U V ∧ raw V<raw U)
    (keep : ∀ U : Tri n, U≠T → (l,r)∈U.val →
      ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V<raw U)
    (add : ∀ U : Tri n, (0,j)∉U.val → deg j U=1 →
      ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V≤raw U)
    (U : Tri n) (ne : U≠T) : ∃ V, (assoc n).Adj U V ∧ score j V<score j U := by
  have forEar (V : Tri n) (mem : (l,r)∈V.val) : score j V=(raw V:ℤ)-1 := by
    have zero := (ear V).mp mem
    have missedSpoke : (0,j)∉V.val := by
      intro hit
      have pos : 0 < deg j V := Finset.card_pos.mpr
        ⟨(0,j), Finset.mem_filter.mpr ⟨hit,Or.inr rfl⟩⟩
      omega
    simp [score,missedSpoke,zero]
    omega
  by_cases hasEar : (l,r)∈U.val
  · obtain ⟨V,hv,hmem,hraw⟩ := keep U ne hasEar
    exact ⟨V,hv,by rw [forEar V hmem,forEar U hasEar];omega⟩
  · by_cases single : (0,j)∉U.val ∧ deg j U=1
    · obtain ⟨V,hv,hmem,hraw⟩ := add U single.1 single.2
      refine ⟨V,hv,?_⟩
      rw [forEar V hmem]
      simp [score,single.1,single.2]
      omega
    · have big : score j U=(raw U:ℤ)+1 := by
        have nd : deg j U≠0 := fun x => hasEar ((ear U).mpr x)
        by_cases hit : (0,j)∈U.val
        · simp [score,hit]
        · have other : deg j U≠1 := fun x => single ⟨hit,x⟩
          simp [score,hit, show 2-deg j U=0 by omega]
      by_cases z : raw U=0
      · refine ⟨T,near_is_adj hl hj T U root (only_spokes U z),?_⟩
        rw [big,z,at_near hl hj T root (ear T)]
        decide
      · obtain ⟨V,hv,small⟩ := greedy U (by omega)
        refine ⟨V,hv,?_⟩
        rw [big]
        unfold score
        split_ifs <;> omega

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem exposed {n : ℕ} [NeZero n] (U : Tri n) {d : Fin n × Fin n}
    (mem : d∈U.val) (left : d.1.val≠0)
    (wide : ∀ z∈U.val, z.1.val≠0 → z.2.val-z.1.val ≤ d.2.val-d.1.val) :
    ∃ p : Fin n, IsDiag n (0,p) ∧ ∀ z∈U.val, Crosses (0,p) z ↔ z=d := by
  have len := (U.prop.1 d mem).1
  let smaller := U.val.filter (fun z => z.1=d.1 ∧ z.2.val<d.2.val)
  have pick : ∃ p : Fin n, d.1.val<p.val ∧ p.val<d.2.val ∧
      (p.val=d.1.val+1 ∨ (d.1,p)∈U.val) ∧
      ∀ z∈smaller, z.2.val ≤ p.val := by
    by_cases ex : smaller.Nonempty
    · obtain ⟨z,hz,top⟩ := Finset.exists_max_image smaller (fun z => z.2.val) ex
      obtain ⟨inU,hl,hr⟩ := Finset.mem_filter.mp hz
      have l := (U.prop.1 z inU).1
      have fst : z.1.val=d.1.val := congrArg Fin.val hl
      refine ⟨z.2,by omega,hr,.inr ?_,top⟩
      simpa only [←hl,Prod.mk.eta] using inU
    · let p : Fin n := ⟨d.1.val+1,by have := d.2.isLt; omega⟩
      refine ⟨p,by dsimp [p]; omega,by dsimp [p]; omega,.inl rfl,?_⟩
      intro z hz
      exact False.elim (ex ⟨z,hz⟩)
  obtain ⟨p,lo,hi,edge,top⟩ := pick
  have vp : IsDiag n (0,p) := by
    change 0+2 ≤ p.val ∧ ¬(0=0 ∧ p.val+1=n)
    have := d.2.isLt
    omega
  refine ⟨p,vp,?_⟩
  intro z hz
  constructor
  · intro cross
    have c : 0<z.1.val ∧ z.1.val<p.val ∧ p.val<z.2.val := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at cross
      omega
    have w := wide z hz (by omega)
    have nc := U.prop.2.1 d mem z hz
    simp only [Crosses,Fin.lt_def] at nc
    have eq1 : z.1.val=d.1.val := by
      by_cases h : z.1.val ≤ d.1.val
      · omega
      · rcases edge with near | onEdge
        · omega
        · have e := U.prop.2.1 (d.1,p) onEdge z hz
          simp only [Crosses,Fin.lt_def] at e
          omega
    have eq2 : z.2.val=d.2.val := by
      by_cases less : z.2.val<d.2.val
      · have t := top z (Finset.mem_filter.mpr ⟨hz,Fin.ext eq1,less⟩)
        omega
      · omega
    exact Prod.ext (Fin.ext eq1) (Fin.ext eq2)
  · rintro rfl
    simp only [Crosses,Fin.lt_def,Fin.val_zero]
    omega

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem exact_swap {n : ℕ} (U : Tri n)
    {d f : Fin n × Fin n} (hd : d∈U.val) (vf : IsDiag n f)
    (conflict : ∀ z∈U.val, Crosses f z ↔ z=d) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ V.val=insert f (U.val.erase d) := by
  classical
  let A := insert f (U.val.erase d)
  have fin : f∉U.val := fun hf => U.prop.2.1 f hf d hd ((conflict d hd).mpr rfl)
  have ne : d≠f := fun e => fin (e ▸ hd)
  have va : ∀ z∈A, IsDiag n z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact vf
    · exact U.prop.1 _ (Finset.mem_of_mem_erase h)
  have nc : ∀ z∈A, ∀ w∈A, ¬Crosses z w := by
    intro z hz w hw
    rcases Finset.mem_insert.mp hz with e | bz <;> rcases Finset.mem_insert.mp hw with e' | bw
    · subst z; subst w; simp [Crosses]
    · subst z; exact fun hc => (Finset.mem_erase.mp bw).1 ((conflict w (Finset.mem_of_mem_erase bw)).mp hc)
    · subst w; exact fun hc => (Finset.mem_erase.mp bz).1 ((conflict z (Finset.mem_of_mem_erase bz)).mp (cross_sym hc))
    · exact U.prop.2.1 _ (Finset.mem_of_mem_erase bz) _ (Finset.mem_of_mem_erase bw)
  have full : ∀ g, IsDiag n g → g∉A → ∃ h∈A, Crosses g h := by
    intro g vg miss
    have gf : g≠f := by intro eq; exact miss (eq ▸ Finset.mem_insert_self ..)
    have oldcross := (conflict d hd).mpr rfl
    by_cases gd : g=d
    · subst g
      exact ⟨f,Finset.mem_insert_self ..,cross_sym oldcross⟩
    have gu : g∉U.val := fun h => miss (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨gd,h⟩))
    obtain ⟨o,ou,co⟩ := U.prop.2.2 g vg gu
    by_cases od : o=d
    · subst o
      obtain ⟨h,ch,nd,nhd,covers⟩ := barrier (cross_sym oldcross) co gf
      have hin : h∈U.val := by
        by_contra out
        obtain ⟨z,hz,hcross⟩ := U.prop.2.2 h (valid_of_cross (cross_sym ch)) out
        rcases covers z hcross with old | fresh
        · exact U.prop.2.1 d hd z hz old
        · exact nhd ((conflict z hz).mp fresh ▸ hcross)
      exact ⟨h,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨nd,hin⟩),ch⟩
    · exact ⟨o,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨od,ou⟩),co⟩
  let V : Tri n := ⟨A,va,nc,full⟩
  have hv : V.val=A := rfl
  refine ⟨V,?_,hv⟩
  have fd : U.val \ V.val={d} := by
    ext z
    by_cases e : z=d
    · subst z
      simp [hv,A,hd,ne]
    · simp [hv,A,e]
      tauto
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · intro eq
    have fmem : f∈V.val := by simp [hv,A]
    exact fin (eq ▸ fmem)
  · rw [fd]
    simp

end EarDistance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem tally_swap {n : ℕ} {U V : Tri n} {d f : Fin n × Fin n} (hd : d∈U.val)
    (miss : f∉U.val) (result : V.val=insert f (U.val.erase d)) :
    V.val.card=U.val.card ∧ raw V + (if d.1.val≠0 then 1 else 0) =
      raw U + (if f.1.val≠0 then 1 else 0) := by
  have e : f∉U.val.erase d := fun h => miss (Finset.mem_of_mem_erase h)
  constructor
  · rw [result,Finset.card_insert_of_notMem e,Finset.card_erase_of_mem hd]
    have := Finset.card_pos.mpr ⟨d,hd⟩
    omega
  · have a := filter_step (fun z : Fin n × Fin n => z.1.val≠0) (Finset.notMem_erase d U.val)
    rw [Finset.insert_erase hd] at a
    have b := filter_step (fun z : Fin n × Fin n => z.1.val≠0) e
    rw [←result] at b
    change _ = _ at a
    unfold raw
    omega

theorem do_spoke {n : ℕ} [NeZero n] (U : Tri n) {d : Fin n × Fin n}
    (hd : d∈U.val) (l : d.1.val≠0)
    (w : ∀ z∈U.val, z.1.val≠0 → z.2.val-z.1.val ≤ d.2.val-d.1.val) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ raw V<raw U ∧ V.val.card=U.val.card ∧
      ∀ z∈U.val, z≠d → z∈V.val := by
  obtain ⟨p,vp,conf⟩ := exposed U hd l w
  obtain ⟨V,adj,res⟩ := exact_swap U hd vp conf
  have miss : (0,p)∉U.val := fun h => U.prop.2.1 _ h _ hd ((conf d hd).mpr rfl)
  obtain ⟨size,rawEq⟩ := tally_swap hd miss res
  simp only [if_pos l,Fin.val_zero,ne_self_iff_false,if_false,add_zero] at rawEq
  refine ⟨V,adj,by omega,size,?_⟩
  intro z hz ne
  rw [res]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hz⟩)

theorem greedy {n : ℕ} [NeZero n] (U : Tri n) (h : 0<raw U) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ raw V<raw U ∧ V.val.card=U.val.card := by
  let R := U.val.filter (fun d => d.1.val≠0)
  have nonempty : R.Nonempty := Finset.card_pos.mp h
  obtain ⟨d,hd,w⟩ := Finset.exists_max_image R (fun z => z.2.val-z.1.val) nonempty
  obtain ⟨du,ld⟩ := Finset.mem_filter.mp hd
  obtain ⟨V,hv,hr,hc,_⟩ := do_spoke U du ld (fun z hz l => w z (Finset.mem_filter.mpr ⟨hz,l⟩))
  exact ⟨V,hv,hr,hc⟩

theorem uniform {n : ℕ} [NeZero n] (U : Tri n) : U.val.card=(fan n).card := by
  induction h : raw U using Nat.strong_induction_on generalizing U with
  | h r ih =>
    by_cases z : raw U=0
    · rw [only_spokes U z]
    · obtain ⟨V,_,small,hc⟩ := greedy U (by omega)
      exact hc.symm.trans (ih (raw V) (by omega) V rfl)

theorem equal_of_included {n : ℕ} (U V : Tri n) (sub : U.val ⊆ V.val) : U=V := by
  apply Subtype.ext
  apply Finset.Subset.antisymm sub
  intro d hd
  by_contra miss
  obtain ⟨e,he,hc⟩ := U.prop.2.2 d (V.prop.1 d hd) miss
  exact V.prop.2.1 d hd e (sub he) hc

theorem keep_ear {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (_hj : IsDiag n (0,j)) (T : Tri n)
    (target : T.val=insert (l,r) ((fan n).erase (0,j)))
    (U : Tri n) (ne : U≠T) (ear : (l,r)∈U.val) :
    ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V<raw U := by
  let R := (U.val.filter (fun z => z.1.val≠0)).erase (l,r)
  have ex : R.Nonempty := by
    by_contra none
    apply ne
    apply equal_of_included U T
    intro z hz
    rw [target]
    by_cases e : z=(l,r)
    · exact e ▸ Finset.mem_insert_self ..
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      have zero : z.1.val=0 := by
        by_contra nz
        exact none ⟨z,Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨hz,nz⟩⟩⟩
      refine ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,U.prop.1 z hz,zero⟩⟩
      intro eq
      have cross := (crosses_short j l r hl hr (U.prop.1 z hz)).mpr (Or.inr (by rw [eq]))
      exact U.prop.2.1 (l,r) ear z hz cross
  obtain ⟨d,hd,w⟩ := Finset.exists_max_image R (fun z => z.2.val-z.1.val) ex
  obtain ⟨ed,hd'⟩ := Finset.mem_erase.mp hd
  obtain ⟨du,ld⟩ := Finset.mem_filter.mp hd'
  have global (z) (hz : z∈U.val) (nz : z.1.val≠0) : z.2.val-z.1.val ≤ d.2.val-d.1.val := by
    by_cases e : z=(l,r)
    · subst z
      have len := (U.prop.1 d du).1
      change r.val-l.val ≤ d.2.val-d.1.val
      omega
    · exact w z (Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨hz,nz⟩⟩)
  obtain ⟨V,hv,hr,_,keep⟩ := do_spoke U du ld global
  exact ⟨V,hv,keep _ ear ed.symm,hr⟩

theorem add_ear {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) (U : Tri n)
    (miss : (0,j)∉U.val) (one : deg j U=1) :
    ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V≤raw U := by
  obtain ⟨d,equal⟩ := Finset.card_eq_one.mp one
  have dmem : d∈U.val.filter (fun z => z.1=j ∨ z.2=j) := equal ▸ Finset.mem_singleton_self _
  obtain ⟨du,hit⟩ := Finset.mem_filter.mp dmem
  have nz : d.1.val≠0 := by
    intro z
    have hz : d.1=0 := Fin.ext z
    have jnz : j.val≠0 := by have := hj.1; simp only [Fin.val_zero] at this; omega
    rcases hit with h | h
    · exact jnz (h ▸ z)
    · exact miss ((Prod.ext hz h : d=(0,j)) ▸ du)
  have len := not_leftzero hl hj
  have val : IsDiag n (l,r) := by change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n); omega
  have conf (z) (hz : z∈U.val) : Crosses (l,r) z ↔ z=d := by
    rw [crosses_short j l r hl hr (U.prop.1 z hz)]
    constructor
    · intro hit
      have hz' : z∈U.val.filter (fun q => q.1=j ∨ q.2=j) := Finset.mem_filter.mpr ⟨hz,hit⟩
      exact Finset.mem_singleton.mp (equal ▸ hz')
    · rintro rfl
      exact hit
  obtain ⟨V,hv,res⟩ := exact_swap U du val conf
  have om : (l,r)∉U.val := fun h => U.prop.2.1 _ h _ du ((conf d du).mpr rfl)
  have t := (tally_swap du om res).2
  simp only [if_pos nz,if_pos len] at t
  exact ⟨V,hv,res ▸ Finset.mem_insert_self ..,by omega⟩

end EarDistance

open OMA.S_mo_511219 EarDistance
open scoped Classical

theorem OMA.solution : OMA.R_mo_511219_R1.H1 := by
  intro n _ _hn
  have localFlips (U V : Tri n) (ad : (assoc n).Adj U V) :
      raw V ≤ raw U+1 ∧ ∀ j : Fin n, IsDiag n (0,j) → score j V≤ score j U+1 :=
    lip_of_size U V ad ((uniform U).trans (uniform V).symm)
  have goFan (U : Tri n) (h : 0<raw U) : ∃ V, (assoc n).Adj U V ∧ raw V<raw U := by
    obtain ⟨V,hv,hs,_⟩ := greedy U h
    exact ⟨V,hv,hs⟩
  constructor
  · intro T hT k
    have root : T.val=fan n := hT
    have zero : raw T=0 := by
      unfold raw
      rw [root,fan_empty n (by rfl),Finset.card_empty]
    have lower (x y : Tri n) (h : (assoc n).Adj x y) : (raw y : ℤ) ≤ raw x+1 := by
      exact_mod_cast (localFlips x y h).1
    have step (x : Tri n) (hx : x≠T) : ∃ y, (assoc n).Adj x y ∧ (raw y:ℤ)<raw x := by
      have pos : 0<raw x := by
        by_contra no
        exact hx (Subtype.ext ((only_spokes x (by omega)).trans root.symm))
      obtain ⟨y,hy,hs⟩ := goFan x pos
      exact ⟨y,hy,by exact_mod_cast hs⟩
    apply congrArg Set.ncard
    ext x
    obtain ⟨reach,dist⟩ := certify (assoc n) T (fun v => (raw v:ℤ)) (fun v => by positivity)
      (by exact_mod_cast zero) lower step x
    change ((assoc n).Reachable T x ∧ (assoc n).dist T x=k) ↔ raw x=k
    simp [reach,show (assoc n).dist T x=raw x by exact_mod_cast dist]
  · intro T j l r hl hr hj hT k
    have root : T.val=insert (l,r) ((fan n).erase (0,j)) := hT
    have ear (x : Tri n) : (l,r)∈x.val ↔ deg j x=0 := no_incident j l r hl hr hj x
    have steps := descending_from_moves hl hj T root ear goFan (keep_ear hl hr hj T root)
      (add_ear hl hr hj)
    apply congrArg Set.ncard
    ext x
    obtain ⟨reach,dist⟩ := certify (assoc n) T (score j) (nonnegative hl hj ear)
      (at_near hl hj T root (ear T)) (fun u v a => (localFlips u v a).2 j hj)
      steps x
    change ((assoc n).Reachable T x ∧ (assoc n).dist T x=k) ↔ score j x=(k:ℤ)
    rw [←dist]
    simp [reach]
