import OMAReductions.R_mo_511219_R1_H4_R1

/-! A uniform estimate for metric shells at every triangulation, motivated by
https://mathoverflow.net/questions/511219 . Each original diagonal has a unique
flip and its replacement conflicts with at most four other replacements.
Pairwise compatible original flips therefore embed Boolean faces isometrically
from the root. A size-k compatible set has at least D−5k fresh extensions,
where D=n−3. Charging all exceptional endpoints to their predecessors gives
binomial(D,k) − 4 D^(k−1) ≤ s_k ≤ binomial(D,k) + 5 k² D^(k−1).
These estimates imply strict log-concavity at each fixed distance for the
explicit range of polygon sizes in the statement. The first shell bound
uses regularity and counting non-backtracking walks of length two. -/

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

/-! Existence of a flip at any marked diagonal: choose a crossing diagonal with
as few blocking diagonals as possible. A side of a crossing quadrilateral removes
a second blocker without introducing any new one. -/
open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem nearer_side {n : ℕ} {f z e : Fin n × Fin n} (fz : Crosses f z)
    (ef : Crosses e f) (ne : e≠z) :
    ∃ h,Crosses e h ∧ ¬Crosses h z ∧ ∀t,Crosses h t → Crosses f t ∨ Crosses z t := by
  have en : e≠f := by rintro rfl;simp [Crosses] at ef
  rcases f with ⟨a,c⟩
  rcases z with ⟨b,d⟩
  rcases fz with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · obtain ⟨h,side,_,_,_,safe,bound⟩:=separating_side ab bc cd e (.inl ef) en ne
    exact ⟨h,side,safe,bound⟩
  · obtain ⟨h,side,_,_,safe,_,bound⟩:=separating_side ba ad dc e (.inr ef) ne en
    exact ⟨h,side,safe,fun t ht=>(bound t ht).symm⟩

theorem alternative {n : ℕ} (U : Tri n) {e s : Fin n × Fin n} (ee : e∈U.val)
    (seed : Crosses e s) : ∃f,Crosses e f ∧ ∀z∈U.val,Crosses f z ↔ z=e := by
  classical
  let F:=(univ : Finset (Fin n × Fin n)).filter (Crosses e)
  let blocked (f : Fin n × Fin n) := U.val.filter (Crosses f)
  have non : F.Nonempty:=⟨s,mem_filter.mpr ⟨mem_univ _,seed⟩⟩
  obtain ⟨f,hf,minf⟩:=exists_min_image F (fun t=>(blocked t).card) non
  have ef:Crosses e f:=(mem_filter.mp hf).2
  refine ⟨f,ef,?_⟩
  intro z hz
  constructor
  · intro fz
    by_contra ze
    obtain ⟨h,eh,nhz,cover⟩:=nearer_side fz ef (Ne.symm ze)
    have hh : h∈F:=mem_filter.mpr ⟨mem_univ _,eh⟩
    have sub : blocked h⊂blocked f := by
      apply ssubset_iff_subset_ne.mpr
      constructor
      · intro t ht
        obtain ⟨inU,hit⟩:=mem_filter.mp ht
        exact mem_filter.mpr ⟨inU,(cover t hit).resolve_right (U.prop.2.1 z hz t inU)⟩
      · intro eq
        have bz : z∈blocked f:=mem_filter.mpr ⟨hz,fz⟩
        exact nhz (mem_filter.mp (eq ▸ bz : z∈blocked h)).2
    exact (Nat.not_lt_of_ge (minf h hh)) (card_lt_card sub)
  · rintro rfl
    exact ef.symm

def Flip {n : ℕ} (e : Fin n × Fin n) (U V : Tri n) : Prop :=
  e∈U.val ∧ ∃f,Crosses e f ∧ V.val=insert f (U.val.erase e)

theorem exists_flip {n : ℕ} (U : Tri n) {e s : Fin n × Fin n} (ee : e∈U.val)
    (seed : Crosses e s) : ∃V,Flip e U V := by
  obtain ⟨f,ef,conf⟩:=alternative U ee seed
  obtain ⟨V,_,hv⟩:=exact_swap U ee (valid_of_cross ef.symm) conf
  exact ⟨V,ee,f,ef,hv⟩

private theorem incident_noncross {n : ℕ} {j : Fin n} {f g : Fin n × Fin n}
    (fj : f.1=j ∨ f.2=j) (gj : g.1=j ∨ g.2=j) : ¬Crosses f g := by
  simp only [Crosses,Fin.lt_def,Fin.ext_iff] at *
  omega

theorem flip_unique_target {n : ℕ} {j l r : Fin n} (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {U V W : Tri n} (mv : Flip (l,r) U V) (mw : Flip (l,r) U W) : V=W := by
  obtain ⟨_,f,ef,vEq⟩:=mv
  obtain ⟨_,g,eg,wEq⟩:=mw
  have fj:=(crosses_short j l r hl hr (valid_of_cross ef.symm)).mp ef
  have gj:=(crosses_short j l r hl hr (valid_of_cross eg.symm)).mp eg
  have fV : f∈V.val:=vEq ▸ mem_insert_self ..
  have fW : f∈W.val := by
    by_contra missing
    obtain ⟨t,tw,hit⟩:=W.prop.2.2 f (valid_of_cross ef.symm) missing
    rw [wEq] at tw
    rcases mem_insert.mp tw with rfl|rest
    · exact incident_noncross fj gj hit
    · exact V.prop.2.1 f fV t (vEq ▸ mem_insert_of_mem rest) hit
  apply equal_of_included
  intro t ht
  rw [vEq] at ht
  rcases mem_insert.mp ht with rfl|rest
  · exact fW
  · exact wEq ▸ mem_insert_of_mem rest

end AssocMarked

end

section

/-! The greedy spoke-flip invariant identifies the number of diagonals in every polygon. -/
open OMA.S_mo_511219 EarDistance Finset
namespace AssocEnum

theorem fan_size {n : ℕ} [NeZero n] : (fan n).card=n-3 := by
  classical
  let back (i : ℕ) (hi : i∈range (n-3)) : Fin n × Fin n :=
    (0,⟨i+2,by have h := mem_range.mp hi;omega⟩)
  rw [←card_range (n-3)]
  refine card_bij' (fun e _ => e.2.val-2) back ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨_,⟨inc,edge⟩,zero⟩ := mem_filter.mp he
    exact mem_range.mpr (by have h := e.2.isLt;omega)
  · intro s hs
    have h := mem_range.mp hs
    apply mem_filter.mpr
    exact ⟨mem_univ _,⟨by change 0+2 ≤ s+2;omega,by change ¬(0=0 ∧ s+2+1=n);omega⟩,rfl⟩
  · intro e he
    obtain ⟨_,⟨inc,_⟩,zero⟩ := mem_filter.mp he
    apply Prod.ext
    · exact Fin.ext zero.symm
    · apply Fin.ext
      change e.2.val-2+2=e.2.val
      omega
  · intro s _
    change s+2-2=s
    omega

theorem size_tri {n : ℕ} (hn : 2≤n) (U : Tri n) : U.val.card=n-3 := by
  let _ : NeZero n := ⟨by omega⟩
  exact (uniform U).trans fan_size

end AssocEnum

end

section

open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem crossing_seed {n : ℕ} {e : Fin n × Fin n} (he : IsDiag n e) :
    ∃s,Crosses e s := by
  rcases e with ⟨a,b⟩
  change a.val+2≤b.val ∧ ¬(a.val=0 ∧ b.val+1=n) at he
  let u : Fin n := ⟨a.val+1,by omega⟩
  by_cases last : b.val+1=n
  · let v : Fin n := ⟨a.val-1,by omega⟩
    refine ⟨(v,u),Or.inr ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,u,v] <;> omega
  · let v : Fin n := ⟨b.val+1,by omega⟩
    refine ⟨(u,v),Or.inl ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,u,v] <;> omega

theorem flip_at {n : ℕ} (U : Tri n) {e} (ee : e∈U.val) : ∃V,Flip e U V := by
  obtain ⟨s,h⟩:=crossing_seed (U.prop.1 e ee)
  exact exists_flip U ee h

private theorem exclusive {n : ℕ} {e f : Fin n × Fin n} {U V : Tri n}
    (vEq : V.val=insert f (U.val.erase e)) (ef : Crosses e f) (z) (hz : z∈U.val) :
    Crosses f z ↔ z=e := by
  constructor
  · intro hit
    by_contra ne
    exact V.prop.2.1 f (vEq ▸ mem_insert_self ..) z
      (vEq ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne,hz⟩)) hit
  · rintro rfl;exact ef.symm

theorem flip_deterministic {n : ℕ} {e : Fin n × Fin n} {U V W : Tri n}
    (mv : Flip e U V) (mw : Flip e U W) : V=W := by
  obtain ⟨ee,f,ef,vEq⟩:=mv
  obtain ⟨_,g,eg,wEq⟩:=mw
  have fg : g=f := by
    by_contra ne
    obtain ⟨h,gh,he,nhe,cover⟩:=barrier ef eg.symm ne
    have hin : h∈U.val := by
      by_contra miss
      obtain ⟨z,zu,cross⟩:=U.prop.2.2 h (valid_of_cross gh.symm) miss
      rcases cover z cross with ez|fz
      · exact U.prop.2.1 _ ee _ zu ez
      · exact nhe ((exclusive vEq ef z zu).mp fz ▸ cross)
    exact he ((exclusive wEq eg h hin).mp gh)
  apply Subtype.ext
  rw [vEq,wEq,fg]

private theorem flip_diff {n : ℕ} {e : Fin n × Fin n} {U V : Tri n} (mv : Flip e U V) :
    U.val \ V.val = {e} := by
  obtain ⟨ee,f,ef,vEq⟩:=mv
  have ne : e≠f := by rintro rfl;simp [Crosses] at ef
  ext z
  by_cases ze : z=e
  · subst z;simp [vEq,ee,ne]
  · simp [vEq,ze];tauto

theorem flip_adj {n : ℕ} {e : Fin n × Fin n} {U V : Tri n} (mv : Flip e U V) :
    (assoc n).Adj U V := by
  have hd:=flip_diff mv
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · rintro rfl;simp at hd
  · rw [hd,card_singleton]

theorem flip_of_adj {n : ℕ} (hn : 2≤n) {U V : Tri n} (ad : (assoc n).Adj U V) :
    ∃e,Flip e U V := by
  classical
  have eqc : U.val.card=V.val.card := (AssocEnum.size_tri hn U).trans (AssocEnum.size_tri hn V).symm
  have symm:=card_sdiff_comm eqc
  have one : (U.val \ V.val).card=1 := by
    obtain ⟨_,h|h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp ad <;> change _=1 at h <;> omega
  obtain ⟨e,he⟩:=card_eq_one.mp one
  obtain ⟨f,hf⟩:=card_eq_one.mp (show (V.val \ U.val).card=1 by omega)
  have ⟨eu,ev⟩:=mem_sdiff.mp (he ▸ mem_singleton_self e : e∈U.val \ V.val)
  have ⟨fv,fu⟩:=mem_sdiff.mp (hf ▸ mem_singleton_self f : f∈V.val \ U.val)
  have keep {z} (zu : z∈U.val) (ne : z≠e) : z∈V.val := by
    by_contra miss
    exact ne (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨zu,miss⟩))
  obtain ⟨z,zu,fz⟩:=U.prop.2.2 f (V.prop.1 f fv) fu
  have ze : z=e := by by_contra ne;exact V.prop.2.1 _ fv _ (keep zu ne) fz
  refine ⟨e,eu,f,ze ▸ fz.symm,?_⟩
  ext z
  constructor
  · intro ind
    by_cases oldu : z∈U.val
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h=>ev (h ▸ ind),oldu⟩)
    · exact mem_insert.mpr (.inl (mem_singleton.mp (hf ▸ mem_sdiff.mpr ⟨ind,oldu⟩)))
  · intro ind
    rcases mem_insert.mp ind with rfl|old
    · exact fv
    · exact keep (mem_of_mem_erase old) (mem_erase.mp old).1

theorem neighbors_count {n : ℕ} (hn : 2≤n) (U : Tri n) :
    (Set.ncard {V : Tri n | (assoc n).Adj U V})=n-3 := by
  classical
  rw [←AssocEnum.size_tri hn U,←Set.ncard_coe_finset]
  symm
  let go (e) (he : e∈(U.val : Set (Fin n × Fin n))) := choose (flip_at U he)
  have mv (e) (he) : Flip e U (go e he) := choose_spec (flip_at U he)
  apply Set.ncard_congr go
  · intro e he;exact flip_adj (mv e he)
  · intro e f he hf eq
    have de:=flip_diff (mv e he)
    have df:=flip_diff (mv f hf)
    rw [eq] at de
    exact singleton_inj.mp (de.symm.trans df)
  · intro V adj
    obtain ⟨e,step⟩:=flip_of_adj hn adj
    exact ⟨e,step.1,flip_deterministic (mv e step.1) step⟩

end AssocMarked

end

section

open OMA.S_mo_511219
namespace AssocCuts

abbrev Diag (n : ℕ) := Fin n × Fin n

def lift {a n : ℕ} (e : Fin a ↪o Fin n) : Diag a ↪ Diag n := e.toEmbedding.prodMap e.toEmbedding

@[simp] theorem lift_mk {a n : ℕ} (e : Fin a ↪o Fin n) (x y : Fin a) :
    lift e (x,y)=(e x,e y) := rfl

theorem lift_cross {a n : ℕ} (e : Fin a ↪o Fin n) (x y : Diag a) :
    Crosses (lift e x) (lift e y) ↔ Crosses x y := by
  rcases x with ⟨p,q⟩
  rcases y with ⟨r,s⟩
  simp only [lift_mk,Crosses,e.lt_iff_lt]

structure Frame (n a b : ℕ) where
  left : Fin a ↪o Fin n
  right : Fin b ↪o Fin n
  walls : Finset (Diag n)
  walls_ok : ∀w∈walls,IsDiag n w
  walls_compat : ∀u∈walls,∀v∈walls,¬Crosses u v
  left_ok : ∀ x, IsDiag a x → IsDiag n (lift left x)
  right_ok : ∀ x, IsDiag b x → IsDiag n (lift right x)
  left_clear : ∀ x, IsDiag a x → ∀w∈walls,¬Crosses (lift left x) w
  right_clear : ∀ x, IsDiag b x → ∀w∈walls,¬Crosses (lift right x) w
  separated : ∀ x, IsDiag a x → ∀ y, IsDiag b y → ¬Crosses (lift left x) (lift right y)
  left_no_wall : ∀x, IsDiag a x → lift left x ∉ walls
  right_no_wall : ∀x, IsDiag b x → lift right x ∉ walls
  disjoint : ∀x, IsDiag a x → ∀y, IsDiag b y → lift left x ≠ lift right y
  classes : ∀d, IsDiag n d → (∀w∈walls,¬Crosses d w) →
    d∈walls ∨ (∃x, IsDiag a x ∧ lift left x=d) ∨ (∃y, IsDiag b y ∧ lift right y=d)

namespace Frame

variable {n a b : ℕ} (E : Frame n a b)

def joined (A : Tri a) (B : Tri b) : Finset (Diag n) :=
    E.walls ∪ (A.val.map (lift E.left)) ∪ (B.val.map (lift E.right))

theorem mem_joined (A : Tri a) (B : Tri b) (d : Diag n) :
    d ∈ E.joined A B ↔ d∈E.walls ∨ (∃x∈A.val,lift E.left x=d) ∨ (∃y∈B.val,lift E.right y=d) := by
  simp only [joined,Finset.mem_union,Finset.mem_map,or_assoc]

theorem joined_valid (A : Tri a) (B : Tri b) : IsTriangulation n (E.joined A B) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases (E.mem_joined A B d).mp hd with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact E.walls_ok _ hw
    · exact E.left_ok _ (A.prop.1 _ hx)
    · exact E.right_ok _ (B.prop.1 _ hy)
  · intro d hd f hf
    rw [E.mem_joined] at hd hf
    rcases hd with hd|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩ <;> rcases hf with hf|⟨u,hu,rfl⟩|⟨v,hv,rfl⟩
    · exact E.walls_compat _ hd _ hf
    · exact fun c => E.left_clear _ (A.prop.1 _ hu) _ hd c.symm
    · exact fun c => E.right_clear _ (B.prop.1 _ hv) _ hd c.symm
    · exact E.left_clear _ (A.prop.1 _ hx) _ hf
    · exact fun c => A.prop.2.1 _ hx _ hu ((lift_cross ..).mp c)
    · exact E.separated _ (A.prop.1 _ hx) _ (B.prop.1 _ hv)
    · exact E.right_clear _ (B.prop.1 _ hy) _ hf
    · exact fun c => E.separated _ (A.prop.1 _ hu) _ (B.prop.1 _ hy) c.symm
    · exact fun c => B.prop.2.1 _ hy _ hv ((lift_cross ..).mp c)
  · intro d hd missing
    by_cases hit : ∃w∈E.walls,Crosses d w
    · obtain ⟨w,hw,c⟩:=hit
      exact ⟨w,(E.mem_joined ..).mpr (.inl hw),c⟩
    have clear : ∀w∈E.walls,¬Crosses d w := fun w hw c => hit ⟨w,hw,c⟩
    rw [E.mem_joined] at missing
    rcases E.classes _ hd clear with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact False.elim (missing (.inl hw))
    · obtain ⟨u,hu,c⟩:=A.prop.2.2 x hx (fun h => missing (.inr (.inl ⟨x,h,rfl⟩)))
      exact ⟨_,(E.mem_joined ..).mpr (.inr (.inl ⟨u,hu,rfl⟩)),(lift_cross ..).mpr c⟩
    · obtain ⟨v,hv,c⟩:=B.prop.2.2 y hy (fun h => missing (.inr (.inr ⟨y,h,rfl⟩)))
      exact ⟨_,(E.mem_joined ..).mpr (.inr (.inr ⟨v,hv,rfl⟩)),(lift_cross ..).mpr c⟩

noncomputable def restrict {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) : Finset (Diag v) := by
  classical
  exact Finset.univ.filter (fun d => IsDiag v d ∧ lift e d∈T.val)

theorem mem_restrict {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) (x : Diag v) :
     x∈restrict e T ↔ IsDiag v x ∧ lift e x∈T.val := by
  classical
  simp [restrict]

theorem restrict_valid {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) (_forced : E.walls⊆T.val)
    (ok : ∀x,IsDiag v x → IsDiag n (lift e x))
    (coverage : ∀x,IsDiag v x → ∀d∈T.val,Crosses (lift e x) d → ∃y,IsDiag v y ∧ lift e y=d) :
    IsTriangulation v (restrict e T) := by
  refine ⟨fun d hd => ((mem_restrict ..).mp hd).1,?_,?_⟩
  · intro d hd f hf c
    exact T.prop.2.1 _ ((mem_restrict ..).mp hd).2 _ ((mem_restrict ..).mp hf).2 ((lift_cross ..).mpr c)
  · intro d hd om
    obtain ⟨z,hz,c⟩:=T.prop.2.2 _ (ok _ hd) (fun h => om ((mem_restrict ..).mpr ⟨hd,h⟩))
    obtain ⟨y,hy,rfl⟩:=coverage d hd z hz c
    exact ⟨y,(mem_restrict ..).mpr ⟨hy,hz⟩,(lift_cross ..).mp c⟩

theorem left_valid (T : Tri n) (forced : E.walls⊆T.val) :
    IsTriangulation a (restrict E.left T) := by
  apply E.restrict_valid E.left T forced E.left_ok
  intro x hx d hd c
  rcases E.classes d (T.prop.1 _ hd) (fun w hw => T.prop.2.1 _ hd _ (forced hw)) with hw|h|⟨y,hy,rfl⟩
  · exact False.elim (E.left_clear _ hx _ hw c)
  · exact h
  · exact False.elim (E.separated _ hx _ hy c)

theorem right_valid (T : Tri n) (forced : E.walls⊆T.val) :
    IsTriangulation b (restrict E.right T) := by
  apply E.restrict_valid E.right T forced E.right_ok
  intro y hy d hd c
  rcases E.classes d (T.prop.1 _ hd) (fun w hw => T.prop.2.1 _ hd _ (forced hw)) with hw|⟨x,hx,rfl⟩|h
  · exact False.elim (E.right_clear _ hy _ hw c)
  · exact False.elim (E.separated _ hx _ hy c.symm)
  · exact h

noncomputable def equiv : (Tri a × Tri b) ≃ {T : Tri n // E.walls⊆T.val} where
  toFun P := ⟨⟨E.joined P.1 P.2,E.joined_valid ..⟩,fun d hd => (E.mem_joined ..).mpr (.inl hd)⟩
  invFun T := (⟨restrict E.left T.1,E.left_valid _ T.2⟩,⟨restrict E.right T.1,E.right_valid _ T.2⟩)
  left_inv P := by
    apply Prod.ext <;> apply Subtype.ext <;> ext d
    · change d∈restrict E.left ⟨E.joined P.1 P.2,_⟩ ↔ _
      rw [mem_restrict E.left (show Tri n from ⟨_,E.joined_valid P.1 P.2⟩) d]
      change IsDiag a d ∧ lift E.left d∈E.joined P.1 P.2 ↔ _
      rw [E.mem_joined]
      constructor
      · rintro ⟨hd,hw|⟨x,hx,h⟩|⟨y,hy,h⟩⟩
        · exact False.elim (E.left_no_wall _ hd hw)
        · exact (lift E.left).injective h ▸ hx
        · exact False.elim (E.disjoint _ hd _ (P.2.prop.1 _ hy) h.symm)
      · exact fun h => ⟨P.1.prop.1 d h,.inr (.inl ⟨d,h,rfl⟩)⟩
    · change d∈restrict E.right ⟨E.joined P.1 P.2,_⟩ ↔ _
      rw [mem_restrict E.right (show Tri n from ⟨_,E.joined_valid P.1 P.2⟩) d]
      change IsDiag b d ∧ lift E.right d∈E.joined P.1 P.2 ↔ _
      rw [E.mem_joined]
      constructor
      · rintro ⟨hd,hw|⟨x,hx,h⟩|⟨y,hy,h⟩⟩
        · exact False.elim (E.right_no_wall _ hd hw)
        · exact False.elim (E.disjoint _ (P.1.prop.1 _ hx) _ hd h)
        · exact (lift E.right).injective h ▸ hy
      · exact fun h => ⟨P.2.prop.1 d h,.inr (.inr ⟨d,h,rfl⟩)⟩
  right_inv T := by
    apply Subtype.ext; apply Subtype.ext;ext d
    change d∈E.joined _ _ ↔ d∈T.1.val
    rw [E.mem_joined]
    constructor
    · rintro (hw | ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact T.2 hw
      · exact ((mem_restrict ..).mp hx).2
      · exact ((mem_restrict ..).mp hy).2
    · intro hd
      rcases E.classes d (T.1.prop.1 _ hd) (fun w hw => T.1.prop.2.1 _ hd _ (T.2 hw)) with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
      · exact .inl hw
      · exact .inr (.inl ⟨x,(mem_restrict ..).mpr ⟨hx,hd⟩,rfl⟩)
      · exact .inr (.inr ⟨y,(mem_restrict ..).mpr ⟨hy,hd⟩,rfl⟩)

end Frame
end AssocCuts

end

section

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

noncomputable def replacement {n : ℕ} (T : Tri n) (e : Diag n) : Diag n :=
    if h : e∈T.val then choose (choose_spec (flip_at T h)).2 else e

theorem exclusive {n : ℕ} (T : Tri n) (e : Diag n) (he : e∈T.val)
    (z : Diag n) (hz : z∈T.val) : Crosses (replacement T e) z ↔ z=e := by
  let U:=choose (flip_at T he)
  have step : Flip e T U:=choose_spec (flip_at T he)
  let f:=choose step.2
  have spec : Crosses e f ∧ U.val=insert f (T.val.erase e):=choose_spec step.2
  have eq : replacement T e=f := by simp only [replacement,dif_pos he];rfl
  rw [eq]
  constructor
  · intro c
    by_contra ne
    exact U.prop.2.1 _ (spec.2 ▸ mem_insert_self ..) _ (spec.2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne,hz⟩)) c
  · rintro rfl;exact spec.1.symm

theorem repl_notMem {n : ℕ} (T : Tri n) {e : Diag n} (he : e∈T.val) : replacement T e∉T.val := by
  intro h
  exact T.prop.2.1 _ h _ he ((exclusive T e he e he).mpr rfl)

theorem repl_inj {n : ℕ} (T : Tri n) {a b : Diag n} (ha : a∈T.val) (hb : b∈T.val)
    (eq : replacement T a=replacement T b) : a=b := by
  have h:=(exclusive T a ha a ha).mpr rfl
  rw [eq] at h
  exact (exclusive T b hb a ha).mp h

def clean {n : ℕ} (T : Tri n) (A : Finset (Diag n)) : Prop :=
    A⊆T.val ∧ ∀a∈A,∀b∈A,¬Crosses (replacement T a) (replacement T b)

theorem clean_mono {n : ℕ} {T : Tri n} {A B : Finset (Diag n)} (h : clean T A) (sub : B⊆A) : clean T B :=
    ⟨sub.trans h.1,fun _ ha _ hb => h.2 _ (sub ha) _ (sub hb)⟩

theorem extend_valid {n : ℕ} (A : Finset (Diag n)) (ok : ∀e∈A,IsDiag n e)
    (safe : ∀e∈A,∀f∈A,¬Crosses e f) : ∃T:Tri n,A⊆T.val := by
  classical
  let Q:=(univ : Finset (Diag n)).powerset.filter (fun S => A⊆S ∧ (∀e∈S, IsDiag n e) ∧ ∀e∈S,∀f∈S,¬Crosses e f)
  have am : A∈Q := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,ok,safe⟩
  obtain ⟨S,hs,top⟩:=exists_max_image Q card ⟨A,am⟩
  obtain ⟨_,as,vs,ss⟩:=mem_filter.mp hs
  refine ⟨⟨S,vs,ss,?_⟩,as⟩
  intro e he missing
  by_contra! never
  have larger : insert e S∈Q := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),as.trans (subset_insert ..),?_,?_⟩
    · intro f hf;rcases mem_insert.mp hf with rfl|hf
      · exact he
      · exact vs _ hf
    · intro f hf g hg
      rcases mem_insert.mp hf with rfl|hinF <;> rcases mem_insert.mp hg with rfl|hinG
      · simp [Crosses]
      · exact never _ hinG
      · exact fun c=>never _ hinF c.symm
      · exact ss _ hinF _ hinG
  have bound:=top _ larger
  rw [card_insert_of_notMem missing] at bound
  omega

noncomputable def changed {n : ℕ} (T : Tri n) (A : Finset (Diag n)) :=
    (T.val\A) ∪ A.image (replacement T)

theorem changed_card {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (h : clean T A) :
    (changed T A).card=T.val.card := by
  classical
  have dis : Disjoint (T.val\A) (A.image (replacement T)) := by
    apply disjoint_left.mpr
    intro z hz hi;obtain ⟨e,he,rfl⟩:=mem_image.mp hi
    exact repl_notMem T (h.1 he) (mem_sdiff.mp hz).1
  have inj : Set.InjOn (replacement T) (A:Set _) := fun _ hx _ hy eq => repl_inj T (h.1 hx) (h.1 hy) eq
  rw [changed,card_union_of_disjoint dis,card_image_of_injOn inj,card_sdiff_add_card_eq_card h.1]

theorem changed_valid {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (h : clean T A) :
    IsTriangulation n (changed T A) := by
  classical
  have ok : ∀e∈changed T A,IsDiag n e := by
    intro e he
    rcases mem_union.mp he with orig|new
    · exact T.prop.1 _ (mem_sdiff.mp orig).1
    · obtain ⟨f,hf,rfl⟩:=mem_image.mp new
      exact valid_of_cross ((exclusive T f (h.1 hf) f (h.1 hf)).mpr rfl)
  have safe : ∀e∈changed T A,∀f∈changed T A,¬Crosses e f := by
    intro e he f hf
    rcases mem_union.mp he with oe|ne <;> rcases mem_union.mp hf with ofr|nf
    · exact T.prop.2.1 _ (mem_sdiff.mp oe).1 _ (mem_sdiff.mp ofr).1
    · obtain ⟨b,hb,rfl⟩:=mem_image.mp nf
      exact fun c => (mem_sdiff.mp oe).2 ((exclusive T b (h.1 hb) e (mem_sdiff.mp oe).1).mp c.symm ▸ hb)
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp ne
      exact fun c => (mem_sdiff.mp ofr).2 ((exclusive T a (h.1 ha) f (mem_sdiff.mp ofr).1).mp c ▸ ha)
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp ne
      obtain ⟨b,hb,rfl⟩:=mem_image.mp nf
      exact h.2 a ha b hb
  obtain ⟨U,contains⟩:=extend_valid _ ok safe
  have size : U.val.card=(changed T A).card := by rw [changed_card h,AssocEnum.size_tri hn U,AssocEnum.size_tri hn T]
  have eq:=(eq_of_subset_of_card_le contains size.le)
  exact eq.symm ▸ U.prop

noncomputable def state {n : ℕ} (hn : 2≤n) (T : Tri n) (A : Finset (Diag n)) (h : clean T A) : Tri n :=
   ⟨changed T A,changed_valid hn h⟩

theorem lost {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (h : clean T A) : T.val\changed T A=A := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨ht,notin⟩:=mem_sdiff.mp he
    by_contra no
    exact notin (mem_union_left _ (mem_sdiff.mpr ⟨ht,no⟩))
  · intro he
    apply mem_sdiff.mpr
    refine ⟨h.1 he,?_⟩
    intro z
    rcases mem_union.mp z with old|new
    · exact (mem_sdiff.mp old).2 he
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp new
      exact repl_notMem T (h.1 ha) (h.1 he)

theorem state_inj {n : ℕ} {hn : 2≤n} {T : Tri n} {A B : Finset (Diag n)}
    {ha : clean T A} {hb : clean T B} (eq : state hn T A ha=state hn T B hb) : A=B := by
  have e:=congrArg (fun U:Tri n=>T.val\U.val) eq
  change T.val\changed T A=T.val\changed T B at e
  simpa only [lost ha,lost hb] using e

end AssocFar

end

section

/-! A flip can conflict only with flips of the four sides of its quadrilateral. -/
open scoped Classical
open Finset OMA.S_mo_511219 EarDistance
namespace AssocFar

private theorem separating_wall {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (g : Fin n × Fin n) (cross : Crosses g (a,c) ∨ Crosses g (b,d))
    (ne1 : g≠(a,c)) (ne2 : g≠(b,d)) :
    ∃ h ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)), Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
  have pairne (u v x y : Fin n) (h : ¬(u.val=x.val ∧ v.val=y.val)) : (u,v)≠(x,y) := by
    intro e
    exact h ⟨congrArg (fun w : Fin n × Fin n => w.1.val) e,
      congrArg (fun w : Fin n × Fin n => w.2.val) e⟩
  have side (u v : Fin n) (what : (u=a ∧ v=b) ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=d) ∨ (u=a ∧ v=d))
      (cut : Crosses g (u,v)) : ∃ h ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)), Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
    have mem : (u,v) ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)) := by
      rcases what with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    refine ⟨(u,v),mem,cut,pairne u v a c ?_,pairne u v b d ?_,?_,?_,?_⟩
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

private theorem four_walls {n : ℕ} {e f : Fin n × Fin n} (ef : Crosses e f) :
    ∃ Q : Finset (Fin n × Fin n), Q.card ≤ 4 ∧
      ∀ g, Crosses f g → g ≠ e → g ≠ f →
        ∃ s ∈ Q, Crosses g s ∧ ¬Crosses s e ∧
          ∀z, Crosses s z → Crosses e z ∨ Crosses f z := by
  rcases e with ⟨a,c⟩
  rcases f with ⟨b,d⟩
  rcases ef with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · refine ⟨{(a,b),(b,c),(c,d),(a,d)},card_le_four,?_⟩
    intro g fg ge gf
    obtain ⟨s,sm,gs,_,_,se,_,cover⟩ := separating_wall ab bc cd g (.inr fg.symm) ge gf
    exact ⟨s,sm,gs,se,cover⟩
  · refine ⟨{(b,a),(a,d),(d,c),(b,c)},card_le_four,?_⟩
    intro g fg ge gf
    obtain ⟨s,sm,gs,_,_,_,se,cover⟩ := separating_wall ba ad dc g (.inl fg.symm) gf ge
    exact ⟨s,sm,gs,se,fun z hit => (cover z hit).symm⟩

theorem conflict_degree {n : ℕ} (T : Tri n) (φ : (Fin n × Fin n) → (Fin n × Fin n))
    (hφ : ∀e ∈ T.val, ∀z ∈ T.val, Crosses (φ e) z ↔ z=e)
    (e : Fin n × Fin n) (he : e∈T.val) :
    (T.val.filter (fun b => Crosses (φ e) (φ b))).card ≤ 4 := by
  classical
  have crosses (i) (hi : i∈T.val) : Crosses (φ i) i := (hφ i hi i hi).mpr rfl
  obtain ⟨Q,small,walls⟩ := four_walls (crosses e he).symm
  apply (Finset.card_le_card ?_).trans small
  intro b hb
  have ⟨bt,cross⟩ := Finset.mem_filter.mp hb
  have be : φ b ≠ e := by
    intro eq
    exact T.prop.2.1 _ he _ bt (eq ▸ crosses b bt)
  have bf : φ b ≠ φ e := by
    intro eq
    rw [eq] at cross
    simp [Crosses] at cross
  obtain ⟨s,sm,bs,se,cover⟩ := walls _ cross be bf
  have st : s∈T.val := by
    by_contra miss
    obtain ⟨z,zt,sz⟩ := T.prop.2.2 s (valid_of_cross bs.symm) miss
    rcases cover z sz with ez|fz
    · exact T.prop.2.1 _ he _ zt ez
    · exact se ((hφ e he z zt).mp fz ▸ sz)
  exact (hφ b bt s st).mp bs ▸ sm

end AssocFar

end

section

open Classical Finset OMA.S_mo_511219
namespace AssocMarked

theorem deleted_of_adj {n : ℕ} (hn : 2≤n) {U V : Tri n} (adj : (assoc n).Adj U V) :
    (U.val \ V.val).card=1 := by
  have hc : U.val.card=V.val.card := (AssocEnum.size_tri hn U).trans (AssocEnum.size_tri hn V).symm
  have symm:=card_sdiff_comm hc
  obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp adj <;> change _=1 at h <;> omega

private theorem deleted_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨xa,xc⟩:=mem_sdiff.mp hx
    by_cases xb : x∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨xb,xc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xa,xb⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem deleted_le_walk {n : ℕ} (hn : 2≤n) {U V : Tri n} (p : (assoc n).Walk U V) :
    (U.val \ V.val).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U W V adj rest ih =>
    have bound:=deleted_triangle U.val W.val V.val
    rw [deleted_of_adj hn adj] at bound
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem deleted_le_dist {n : ℕ} (hn : 2≤n) {U V : Tri n} (reach : (assoc n).Reachable U V) :
    (U.val \ V.val).card ≤ (assoc n).dist U V := by
  obtain ⟨p,hp⟩:=reach.exists_walk_length_eq_dist
  exact hp ▸ deleted_le_walk hn p

end AssocMarked

end

section

/-! Compatible initial flips may be taken in any order and realize their deletion distance. -/
open Finset OMA.S_mo_511219 AssocCuts
open scoped Classical

namespace AssocFar

theorem state_adj {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)}
    (ha : clean T A) {e : Diag n} (fresh : e∉A) (next : clean T (insert e A)) :
    (assoc n).Adj (state hn T A ha) (state hn T (insert e A) next) := by
  classical
  have old : e∈changed T A :=
    mem_union_left _ (mem_sdiff.mpr ⟨next.1 (mem_insert_self ..),fresh⟩)
  have gone : e∉changed T (insert e A) := (mem_sdiff.mp
    ((lost next).symm ▸ mem_insert_self e A : e∈T.val\changed T (insert e A))).2
  have keep {z} (hz : z∈changed T A) (ne : z≠e) : z∈changed T (insert e A) := by
    rcases mem_union.mp hz with orig|new
    · obtain ⟨zt,za⟩:=mem_sdiff.mp orig
      exact mem_union_left _ (mem_sdiff.mpr ⟨zt,fun q => (mem_insert.mp q).elim ne za⟩)
    · obtain ⟨b,hb,rfl⟩:=mem_image.mp new
      exact mem_union_right _ (mem_image_of_mem _ (mem_insert_of_mem hb))
  have diff : changed T A\changed T (insert e A) = {e} := by
    ext z
    constructor
    · intro h
      obtain ⟨o,q⟩ := mem_sdiff.mp h
      exact mem_singleton.mpr (by_contra fun ne => q (keep o ne))
    · rintro h
      obtain rfl:=mem_singleton.mp h
      exact mem_sdiff.mpr ⟨old,gone⟩
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · intro eq
    have same : changed T A = changed T (insert e A) := congrArg Subtype.val eq
    exact gone (same ▸ old)
  · change (changed T A\changed T (insert e A)).card=1
    rw [diff,card_singleton]

theorem state_walk {n : ℕ} (hn : 2≤n) {T : Tri n} (A : Finset (Diag n)) (ha : clean T A) :
    ∃p : (assoc n).Walk T (state hn T A ha), p.length=A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have start : state hn T ∅ ha = T := by
      apply Subtype.ext
      simp [state,changed]
    rw [start]
    exact ⟨.nil,rfl⟩
  | @insert e A fresh ih =>
    have hA := clean_mono ha (subset_insert e A)
    obtain ⟨p,lp⟩:=ih hA
    exact ⟨p.concat (state_adj hn hA fresh ha),by
      rw [SimpleGraph.Walk.length_concat,lp,card_insert_of_notMem fresh]⟩

theorem state_reachable {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    (assoc n).Reachable T (state hn T A ha) := ⟨(state_walk hn A ha).choose⟩

theorem state_dist {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    (assoc n).dist T (state hn T A ha) = A.card := by
  obtain ⟨p,len⟩:=state_walk hn A ha
  refine le_antisymm (len ▸ (assoc n).dist_le p) ?_
  have low:=AssocMarked.deleted_le_dist hn (state_reachable hn ha)
  change (T.val\changed T A).card ≤ _ at low
  simpa only [lost ha] using low

noncomputable def extendable {n : ℕ} (T : Tri n) (A : Finset (Diag n)) : Finset (Diag n) :=
  (T.val\A).filter (fun e => ∀a∈A,¬Crosses (replacement T a) (replacement T e))

theorem extendable_spec {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (ha : clean T A)
    {e : Diag n} (h : e∈extendable T A) : e∈T.val\A ∧ clean T (insert e A) := by
  obtain ⟨fresh,ok⟩:=mem_filter.mp h
  refine ⟨fresh,insert_subset (mem_sdiff.mp fresh).1 ha.1,?_⟩
  intro a ah b bh
  rcases mem_insert.mp ah with rfl|oldA <;> rcases mem_insert.mp bh with rfl|oldB
  · simp [Crosses]
  · exact fun cross => ok _ oldB cross.symm
  · exact ok _ oldA
  · exact ha.2 _ oldA _ oldB

theorem extendable_budget {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    T.val.card ≤ (extendable T A).card+5*A.card := by
  classical
  let bad a := T.val.filter fun b => Crosses (replacement T a) (replacement T b)
  have cover : T.val ⊆ extendable T A ∪ (A ∪ A.biUnion bad) := by
    intro e et
    by_cases ea : e∈A
    · exact mem_union_right _ (mem_union_left _ ea)
    by_cases allclear : ∀a∈A,¬Crosses (replacement T a) (replacement T e)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨et,ea⟩,allclear⟩)
    push Not at allclear
    obtain ⟨a,aa,hit⟩:=allclear
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_filter.mpr ⟨et,hit⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have size' := card_union_le A (A.biUnion bad)
  have bound := card_biUnion_le_card_mul A bad 4 fun a aa =>
    conflict_degree T (replacement T) (exclusive T) a (ha.1 aa)
  omega

theorem insert_state_inj {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)}
    (ha : clean T A) {a b : Diag n} (aa : a∈extendable T A) (bb : b∈extendable T A)
    (eq : state hn T (insert a A) (extendable_spec ha aa).2 =
      state hn T (insert b A) (extendable_spec ha bb).2) : a=b := by
  have eqs:=state_inj eq
  have hit : a∈insert b A := eqs ▸ mem_insert_self a A
  exact (mem_insert.mp hit).resolve_right (mem_sdiff.mp (extendable_spec ha aa).1).2

end AssocFar

end

section

open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocFar

noncomputable def families {n : ℕ} (T : Tri n) (k : ℕ) : Finset (Finset (Diag n)) :=
    (T.val.powersetCard k).filter (clean T)

theorem mem_families {n : ℕ} (T : Tri n) (k : ℕ) (A : Finset (Diag n)) :
    A∈families T k ↔ A.card=k ∧ clean T A := by
  classical
  simp only [families,mem_filter,mem_powersetCard]
  exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨h.2.1,h.1⟩,h.2⟩⟩

theorem families_upper {n : ℕ} (T : Tri n) (k : ℕ) : (families T k).card ≤ T.val.card.choose k :=
   (card_le_card (filter_subset ..)).trans_eq (card_powersetCard ..)

theorem families_lower {n : ℕ} (T : Tri n) {k : ℕ} (hk : 1 ≤ k) :
    T.val.card.choose k ≤ (families T k).card+4*T.val.card^(k-1) := by
  classical
  let D:=T.val.card
  let full:=T.val.powersetCard k
  let bad:=full\families T k
  have inside : families T k ⊆ full := filter_subset ..
  have split : T.val.card.choose k=bad.card+(families T k).card :=
    (card_powersetCard ..).symm.trans (card_sdiff_add_card_eq_card inside).symm
  have witness {A : Finset (Diag n)} (ha : A∈bad) :
      ∃e∈A,∃f∈A, e≠f ∧ Crosses (replacement T e) (replacement T f) := by
    obtain ⟨orig,fail⟩:=mem_sdiff.mp ha
    obtain ⟨sub,size⟩:=mem_powersetCard.mp orig
    by_contra! no
    apply fail
    apply (mem_families ..).mpr
    refine ⟨size,sub,?_⟩
    intro e he f hf c
    by_cases eq : e=f
    · subst f;simp [Crosses] at c
    · exact no e he f hf eq c
  by_cases large : 2 ≤ k
  · let NB (a : Diag n):=T.val.filter (fun b=>Crosses (replacement T a) (replacement T b))
    let rems:=T.val.powersetCard (k-2)
    let covers (e f : Diag n):=rems.image (fun X=>insert e (insert f X))
    let cover:=T.val.biUnion (fun e=>(NB e).biUnion (covers e))
    have covered : bad⊆cover := by
      intro A hA
      obtain ⟨sub,size⟩:=mem_powersetCard.mp (mem_sdiff.mp hA).1
      obtain ⟨e,he,f,hf,ne,c⟩:=witness hA
      let B:=(A.erase e).erase f
      have f' : f∈A.erase e:=mem_erase.mpr ⟨ne.symm,hf⟩
      have bsub : B⊆T.val := (erase_subset ..).trans ((erase_subset ..).trans sub)
      have bsize : B.card=k-2 := by dsimp only [B];rw [card_erase_of_mem f',card_erase_of_mem he,size];omega
      have restore : insert e (insert f B)=A := by dsimp only [B];rw [insert_erase f',insert_erase he]
      apply mem_biUnion.mpr
      refine ⟨e,sub he,mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨sub hf,c⟩,?_⟩⟩
      exact mem_image.mpr ⟨B,mem_powersetCard.mpr ⟨bsub,bsize⟩,restore⟩
    have bound (e : Diag n) (he : e∈T.val) : (NB e).card ≤4 :=
      conflict_degree T (replacement T) (exclusive T) e he
    have bcard : bad.card ≤ D*(4*D^(k-2)) := by
      calc
        _ ≤ cover.card := card_le_card covered
        _ ≤ ∑e∈T.val,((NB e).biUnion (covers e)).card := card_biUnion_le
        _ ≤ ∑_e∈T.val,4*D^(k-2) := by
          apply sum_le_sum
          intro e he
          calc
            _ ≤ ∑f∈NB e,(covers e f).card := card_biUnion_le
            _ ≤ ∑_f∈NB e,D^(k-2) := by
              apply sum_le_sum
              intro f _
              exact card_image_le.trans ((card_powersetCard ..).le.trans (Nat.choose_le_pow ..))
            _ = (NB e).card * D^(k-2) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (bound e he)
        _ = _ := by simp [D]
    have pw : D^(k-1)=D^(k-2)*D := by rw [show k-1=k-2+1 by omega,pow_succ]
    change D.choose k ≤ _+4*D^(k-1)
    rw [pw]
    change D.choose k=bad.card+(families T k).card at split
    nlinarith only [split,bcard]
  · have empty : bad=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨e,he,f,hf,ne,_⟩:=witness ha
      have size:=(mem_powersetCard.mp (mem_sdiff.mp ha).1).2
      have b : 1<A.card := one_lt_card.mpr ⟨e,he,f,hf,ne⟩
      omega
    rw [empty,card_empty,zero_add] at split
    omega

end AssocFar

end

section

open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocFar

noncomputable def endpoints {n : ℕ} (hn : 2 ≤ n) (T : Tri n) (k : ℕ) : Finset (Tri n) :=
  (families T k).attach.image (fun a => state hn T a.val ((mem_families ..).mp a.property).2)

theorem endpoints_card {n : ℕ} (hn : 2 ≤ n) (T : Tri n) (k : ℕ) :
    (endpoints hn T k).card = (families T k).card := by
  classical
  rw [endpoints,card_image_of_injective,card_attach]
  intro a b eq
  exact Subtype.ext (state_inj eq)

theorem in_endpoints {n : ℕ} (hn : 2 ≤ n) (T : Tri n) (k : ℕ) (V : Tri n) :
    V∈endpoints hn T k ↔ ∃ A, ∃ h : clean T A, A.card=k ∧ state hn T A h=V := by
  classical
  constructor
  · intro hit
    obtain ⟨a,_,rfl⟩:=mem_image.mp hit
    exact ⟨a.val,((mem_families ..).mp a.property).2,((mem_families ..).mp a.property).1,rfl⟩
  · rintro ⟨A,h,sz,rfl⟩
    let a : ↥(families T k) := ⟨A,(mem_families ..).mpr ⟨sz,h⟩⟩
    exact mem_image.mpr ⟨a,mem_attach _ _,rfl⟩

theorem endpoint_neighbors {n : ℕ} (hn : 2 ≤ n) (T : Tri n) {k : ℕ} {V : Tri n}
    (hv : V∈endpoints hn T k) (N : Finset (Tri n))
    (hN : ∀U, U∈N ↔ (assoc n).Adj V U) (size : N.card=T.val.card) :
    (N \ endpoints hn T (k+1)).card ≤ 5*k := by
  classical
  obtain ⟨A,hA,sz,rfl⟩:=(in_endpoints ..).mp hv
  let E:=extendable T A
  let f (e : ↥E) := state hn T (insert e.val A) (extendable_spec hA e.property).2
  let im:= E.attach.image f
  have cnt : im.card=E.card := by
    rw [show im=E.attach.image f from rfl,card_image_of_injective,card_attach]
    intro a b eq
    exact Subtype.ext (insert_state_inj hn hA a.property b.property eq)
  have included : im ⊆ N ∩ endpoints hn T (k+1) := by
    intro v hv
    obtain ⟨e,_,rfl⟩:=mem_image.mp hv
    have spec:=extendable_spec hA e.property
    have fresh:=(mem_sdiff.mp spec.1).2
    refine mem_inter.mpr ⟨(hN _).mpr (state_adj hn hA fresh spec.2),(in_endpoints ..).mpr ?_⟩
    exact ⟨_,spec.2,by rw [card_insert_of_notMem fresh,sz],rfl⟩
  have cells:=card_le_card included
  have all := card_sdiff_add_card_inter N (endpoints hn T (k+1))
  have budget:=extendable_budget hA
  rw [cnt] at cells
  change T.val.card ≤ E.card + 5*A.card at budget
  omega

end AssocFar

end

section

/-! Finite distance shells record reachability, including the shell at distance zero. -/
namespace AssocFar

variable {α : Type*} [Finite α]

noncomputable def layer (G : SimpleGraph α) (u : α) (k : ℕ) : Finset α :=
  (Set.toFinite {x | G.Reachable u x ∧ G.dist u x=k}).toFinset

noncomputable def neighbors (G : SimpleGraph α) (x : α) : Finset α :=
  (Set.toFinite {y | G.Adj x y}).toFinset

@[simp] theorem mem_layer {G : SimpleGraph α} {u x : α} {k : ℕ} :
    x∈layer G u k ↔ G.Reachable u x ∧ G.dist u x=k := Set.Finite.mem_toFinset _

@[simp] theorem mem_neighbors {G : SimpleGraph α} {x y : α} :
    y∈neighbors G x ↔ G.Adj x y := Set.Finite.mem_toFinset _

theorem layer_zero (G : SimpleGraph α) (u : α) : layer G u 0 = {u} := by
  ext x
  simp only [mem_layer,Finset.mem_singleton]
  constructor
  · rintro ⟨reach,eq⟩
    exact (reach.dist_eq_zero_iff.mp eq).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl _, SimpleGraph.dist_self⟩

theorem layer_step {G : SimpleGraph α} {u x : α} {k : ℕ} (hx : x∈layer G u (k+1)) :
    ∃ y∈layer G u k, x∈neighbors G y := by
  obtain ⟨reach,dist⟩ := mem_layer.mp hx
  obtain ⟨p,len⟩ := reach.symm.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm,dist] at len
  cases p with
  | nil => simp at len
  | @cons _ y _ xy rest =>
    have tail := G.dist_le rest
    rw [SimpleGraph.dist_comm] at tail
    have back := xy.symm.reachable.dist_triangle_right u
    rw [dist,SimpleGraph.dist_eq_one_iff_adj.mpr xy.symm] at back
    simp only [SimpleGraph.Walk.length_cons] at len
    exact ⟨y,mem_layer.mpr ⟨rest.reachable.symm,by omega⟩,mem_neighbors.mpr xy.symm⟩

theorem layer_card (G : SimpleGraph α) (u : α) (k : ℕ) :
    (layer G u k).card = Set.ncard {x | G.Reachable u x ∧ G.dist u x=k} :=
  (Set.ncard_eq_toFinset_card _).symm

theorem neighbor_card (G : SimpleGraph α) (x : α) :
    (neighbors G x).card = Set.ncard {y | G.Adj x y} :=
  (Set.ncard_eq_toFinset_card _).symm

end AssocFar

end

section

open Finset
namespace AssocFar

theorem count_by_extension {α : Type*} [DecidableEq α] (D : ℕ)
    (L G : ℕ → Finset α) (N : α → Finset α)
    (reg : ∀ v, (N v).card = D) (base : L 0 ⊆ G 0)
    (sub : ∀ k, G k ⊆ L k) (good : ∀ k, (G k).card ≤ D.choose k)
    (step : ∀ k x, x ∈ L (k+1) → ∃ y ∈ L k, x ∈ N y)
    (exc : ∀ k y, y∈G k → (N y \ G (k+1)).card ≤ 5*k)
    {k : ℕ} (hk : 1≤k) : (L k).card ≤ D.choose k+5*k*k*D^(k-1) := by
  classical
  let B i := L i \ G i
  have b0 : (B 0).card = 0 := by simp [B,sdiff_eq_empty_iff_subset.mpr base]
  have stepBound (j : ℕ) : (B (j+1)).card ≤ (B j).card*D+5*j*D^j := by
    have cover : B (j+1) ⊆ (B j).biUnion N ∪ (G j).biUnion (fun y=>N y \ G (j+1)) := by
      intro x hx
      obtain ⟨live,out⟩:=mem_sdiff.mp hx
      obtain ⟨y,hy,hxy⟩:=step j x live
      by_cases h : y∈G j
      · exact mem_union_right _ (mem_biUnion.mpr ⟨y,h,mem_sdiff.mpr ⟨hxy,out⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,h⟩,hxy⟩)
    have one := card_biUnion_le_card_mul (B j) N D (fun a _ => (reg a).le)
    have two := card_biUnion_le_card_mul (G j) _ (5*j) (exc j)
    have total := (card_le_card cover).trans (card_union_le _ _)
    have size := (good j).trans (Nat.choose_le_pow D j)
    have up := Nat.mul_le_mul_right (5*j) size
    exact total.trans (Nat.add_le_add one (two.trans (by simpa only [mul_comm (5*j) (D^j)] using up)))
  have b (j : ℕ) : (B (j+1)).card ≤ 5*(j+1)*(j+1)*D^j := by
    induction j with
    | zero =>
      have h:=stepBound 0
      rw [b0] at h
      simp at h
      simp [h]
    | succ j ih =>
      have h:=stepBound (j+1)
      have cap:= Nat.mul_le_mul_right D ih
      have factor : 5*(j+1)*(j+1)+5*(j+1)≤5*(j+2)*(j+2) := by nlinarith
      calc
        _ ≤ (B (j+1)).card*D + 5*(j+1)*D^(j+1) := h
        _ ≤ 5*(j+1)*(j+1)*D^j*D + 5*(j+1)*D^(j+1) := Nat.add_le_add_right cap _
        _ = (5*(j+1)*(j+1)+5*(j+1))*D^(j+1) := by rw [pow_succ];ring
        _ ≤ _ := Nat.mul_le_mul_right _ factor
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have total : (B (j+1)).card+(G (j+1)).card=(L (j+1)).card := card_sdiff_add_card_eq_card (sub _)
  have bc:= b j
  have gc:=good (j+1)
  simpa only [Nat.succ_sub_one] using (by omega : (L (j+1)).card ≤ D.choose (j+1)+5*(j+1)*(j+1)*D^j)

end AssocFar

end

section

/-! A uniform explicit size threshold for strict log-concavity at a fixed positive shell. -/
namespace AssocFar

private theorem desc_lower (D : ℕ) (j : ℕ) (h : j+1≤D) :
    D^(j+1) ≤ D.descFactorial (j+1)+(j+1)^2*D^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le : j+1≤D := by omega
    have main := Nat.mul_le_mul_right D (ih le)
    have remainder := Nat.mul_le_mul_left (j+1) (Nat.descFactorial_le_pow D (j+1))
    have split : (D-(j+1))+(j+1)=D := Nat.sub_add_cancel le
    calc D^(j+1+1) ≤ (D.descFactorial (j+1)+(j+1)^2*D^j)*D := by rw [pow_succ D (j+1)];exact main
         _ = (D-(j+1))*D.descFactorial (j+1)+(j+1)*D.descFactorial (j+1)+(j+1)^2*D^(j+1) := by
           conv_lhs => rw [add_mul,mul_comm (D.descFactorial _) D,← split]
           simp only [add_mul]
           rw [split,pow_succ]
           ring
         _ ≤ D.descFactorial (j+1+1)+(j+1+1)^2*D^(j+1) := by
           rw [Nat.descFactorial_succ D (j+1)]
           nlinarith [Nat.zero_le (D^(j+1)),Nat.zero_le (j * D^(j+1))]

def errorCoeff (K : ℕ) := 4*K.factorial+K^2+5*K^2*K.factorial

def shellThreshold (k : ℕ) := (8*(k+1)+1)*(errorCoeff (k+1)+(k+1)+1)

private theorem scaled {D K t x : ℕ} (tp : 1≤t) (tk : t≤K)
    (big : (8*K+1)*(errorCoeff K+K+1)≤D)
    (low : D.choose t ≤ x+4*D^(t-1))
    (high : x ≤ D.choose t+5*t*t*D^(t-1)) :
    8*K*D^t ≤ (8*K+1)*t.factorial*x ∧
    (8*K+1)*t.factorial*x ≤ (8*K+2)*D^t := by
  let H := errorCoeff K+K+1
  have kD : K≤D := le_trans (by dsimp [H];nlinarith [Nat.zero_le (errorCoeff K)] : K≤(8*K+1)*H) big
  have fac := Nat.factorial_le tk
  have square : t^2≤K^2 := Nat.pow_le_pow_left tk _
  have el : 4*t.factorial+t^2≤H := by
    dsimp [H,errorCoeff]
    omega
  have eh : 5*t*t*t.factorial≤H := by
    have q : 5*t^2*t.factorial≤5*K^2*K.factorial := by gcongr
    dsimp [H,errorCoeff]
    rw [show 5*t*t*t.factorial=5*t^2*t.factorial by ring]
    omega
  have pw : D^(t-1)*D=D^t := by rw [←pow_succ,show t-1+1=t by omega]
  have err (u : ℕ) (hu : u≤H) : (8*K+1)*u*D^(t-1)≤D^t := by
    rw [←pw,mul_comm (D^(t-1)) D]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hu).trans big)
  have lower : D^t ≤ t.factorial*x+(4*t.factorial+t^2)*D^(t-1) := by
    have z:=desc_lower D (t-1) (by omega)
    rw [show t-1+1=t by omega,Nat.descFactorial_eq_factorial_mul_choose] at z
    have l := Nat.mul_le_mul_left t.factorial low
    nlinarith
  have upper : t.factorial*x ≤ D^t+(5*t*t*t.factorial)*D^(t-1) := by
    have l := Nat.mul_le_mul_left t.factorial high
    have b := Nat.descFactorial_le_pow D t
    rw [Nat.descFactorial_eq_factorial_mul_choose] at b
    nlinarith
  constructor
  · have l:=Nat.mul_le_mul_left (8*K+1) lower
    have e:=err _ el
    nlinarith
  · have l:=Nat.mul_le_mul_left (8*K+1) upper
    have e:=err _ eh
    nlinarith

theorem fixed_shell_strict {D k : ℕ} (s : ℕ→ℕ) (hk : 2≤k) (big : shellThreshold k ≤ D)
    (low : ∀t, k-1≤t → t≤k+1 → D.choose t ≤ s t+4*D^(t-1))
    (high : ∀t, k-1≤t → t≤k+1 → s t ≤ D.choose t+5*t*t*D^(t-1)) :
    s (k-1)*s (k+1) < s k ^ 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  let k := j+1
  let m := 8*(k+1)
  let v (t : ℕ) := (m+1)*t.factorial*s t
  have bounds (t : ℕ) (h1 : j≤t) (h2 : t≤k+1) :
      m*D^t ≤ v t ∧ v t ≤ (m+2)*D^t := by
    apply scaled (by omega) h2 big (low t (by omega) h2) (high t (by omega) h2)
  have a:=(bounds j le_rfl (by dsimp [k];omega)).2
  have b:=(bounds k (by dsimp [k];omega) (by omega)).1
  have c:=(bounds (k+1) (by dsimp [k];omega) le_rfl).2
  have dp : 0<D := by
    have h : 0<shellThreshold (j+1) := by unfold shellThreshold;positivity
    exact h.trans_le big
  have strict : k*(m+2)^2 < (k+1)*m^2 := by dsimp [m];nlinarith [Nat.zero_le (k^2)]
  have scales : (k+1)*(v k)^2 ≤ k*(v j*v (k+1)) → False := by
    intro order
    have bl := Nat.pow_le_pow_left b 2
    have up := Nat.mul_le_mul a c
    have prod : D^j*D^(k+1)=(D^k)^2 := by rw [←pow_add,←pow_mul,show j+(k+1)=k*2 by dsimp [k];omega]
    have up' : v j*v (k+1) ≤ (m+2)^2*(D^k)^2 := by
      calc _ ≤ ((m+2)*D^j)*((m+2)*D^(k+1)) := up
           _ = (m+2)^2*(D^j*D^(k+1)) := by ring
           _ = _ := by rw [prod]
    have chain := (Nat.mul_le_mul_left (k+1) bl).trans (order.trans (Nat.mul_le_mul_left k up'))
    rw [mul_pow] at chain
    have str := Nat.mul_lt_mul_of_pos_right strict (by positivity : 0<(D^k)^2)
    nlinarith
  by_contra! h
  apply scales
  change (s (j+1))^2 ≤ s j*s (j+1+1) at h
  dsimp [v,k]
  rw [Nat.factorial_succ (j+1),Nat.factorial_succ j]
  calc _ = ((j+1+1)*(m+1)^2*(j+1)^2*j.factorial^2) * (s (j+1))^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ h
       _ = _ := by ring

end AssocFar

end

section

open Classical Finset OMA.S_mo_511219
namespace AssocMarked

private instance finiteTriFirstShell (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance

/-- Two successive edges can reach at most D(D-1) distinct points at distance two. -/
theorem regular_second_shell {α : Type*} [Finite α] (G : SimpleGraph α) (D : ℕ)
    (reg : ∀v, (Set.ncard {u | G.Adj v u})=D) (v : α) :
    Set.ncard {w | G.Reachable v w ∧ G.dist v w=2} ≤ D*(D-1) := by
  classical
  let := Fintype.ofFinite α
  let neighbors (w : α) := (univ : Finset α).filter (G.Adj w)
  have card (w : α) : (neighbors w).card = D := by
    have h : {u | G.Adj w u} = ((neighbors w : Finset α) : Set α) := by ext; simp [neighbors]
    simpa only [h,Set.ncard_coe_finset] using reg w
  let shell := univ.filter (fun w=>G.Reachable v w ∧ G.dist v w=2)
  have bind : shell ⊆ (neighbors v).biUnion (fun w=>(neighbors w).erase v) := by
    intro x hx
    obtain ⟨reach,hx2⟩:=(mem_filter.mp hx).2
    have ed : G.edist v x=2 := by rw [←reach.coe_dist_eq_edist,hx2]; rfl
    obtain ⟨vx,_,w,hw⟩:=SimpleGraph.edist_eq_two_iff.mp ed
    obtain ⟨vw,xw⟩:=G.mem_commonNeighbors.mp hw
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,vw⟩,
      mem_erase.mpr ⟨vx.symm,mem_filter.mpr ⟨mem_univ _,xw.symm⟩⟩⟩
  have heq : {w | G.Reachable v w ∧ G.dist v w=2} = (shell : Set α) := by ext; simp [shell]
  rw [heq,Set.ncard_coe_finset]
  calc
    shell.card ≤ ((neighbors v).biUnion (fun w=>(neighbors w).erase v)).card := card_le_card bind
    _ ≤ ∑w∈neighbors v,((neighbors w).erase v).card := card_biUnion_le
    _ = ∑_w∈neighbors v,(D-1) := by
      apply sum_congr rfl
      intro w hw
      have wv:= (mem_filter.mp hw).2.symm
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,wv⟩),card]
    _ = D*(D-1) := by simp [card v]

theorem first_shell_counts {n : ℕ} (hn : 2≤n) (U : Tri n) :
    s n U 0=1 ∧ s n U 1=n-3 ∧ s n U 2≤(n-3)*(n-4) := by
  have zero : {V : Tri n | (assoc n).Reachable U V ∧ (assoc n).dist U V=0}= {U} := by
    ext V
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨reach,h⟩
      exact (reach.dist_eq_zero_iff.mp h).symm
    · rintro rfl;exact ⟨SimpleGraph.Reachable.refl _,SimpleGraph.dist_self⟩
  have one : {V : Tri n | (assoc n).Reachable U V ∧ (assoc n).dist U V=1}=
      {V : Tri n | (assoc n).Adj U V} := by
    ext V
    simp only [Set.mem_ofPred_eq,SimpleGraph.dist_eq_one_iff_adj]
    exact ⟨And.right,fun a=>⟨a.reachable,a⟩⟩
  refine ⟨by simp only [s,zero,Set.ncard_singleton],by simpa only [s,one] using neighbors_count hn U,?_⟩
  exact regular_second_shell (assoc n) (n-3) (neighbors_count hn) U

theorem all_roots_first_log_concavity {n : ℕ} (hn : 2≤n) (U : Tri n) :
    s n U 0*s n U 2 ≤ (s n U 1)^2 := by
  obtain ⟨zero,one,two⟩:=first_shell_counts hn U
  rw [zero,one,one_mul,pow_two]
  exact two.trans (Nat.mul_le_mul_left _ (by omega))

end AssocMarked

end

section

open Classical Finset OMA.S_mo_511219
namespace AssocFar

private instance finiteTriUniformShells (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

/-- Uniform, two-sided comparison with the Boolean lattice of the initial diagonals. -/
theorem shell_estimate {n : ℕ} (hn : 2 ≤ n) (T : Tri n) {k : ℕ} (hk : 1≤k) :
    (n-3).choose k ≤ s n T k + 4*(n-3)^(k-1) ∧
    s n T k ≤ (n-3).choose k+5*k*k*(n-3)^(k-1) := by
  classical
  let D:=T.val.card
  let L:=layer (assoc n) T
  let G:=endpoints hn T
  let N:=neighbors (assoc n)
  have cardL (j : ℕ) : (L j).card=s n T j := layer_card .. 
  have cardG (j : ℕ) : (G j).card=(families T j).card := endpoints_card ..
  have sub (j : ℕ) : G j⊆L j := by
    intro v h
    obtain ⟨A,ha,sz,rfl⟩:=(in_endpoints ..).mp h
    exact mem_layer.mpr ⟨state_reachable hn ha,(state_dist hn ha).trans sz⟩
  have good (j : ℕ) : (G j).card≤D.choose j := (cardG j).le.trans (families_upper T j)
  have reg (v) : (N v).card = D := (neighbor_card _ v).trans
    ((AssocMarked.neighbors_count hn v).trans (AssocEnum.size_tri hn T).symm)
  have base : L 0⊆G 0 := by
    intro x hx
    rw [show L 0={T} from layer_zero ..] at hx
    have eq : x=T := mem_singleton.mp hx
    subst x
    have hc : clean T ∅ := by simp [clean]
    exact (in_endpoints ..).mpr ⟨∅,hc,rfl,Subtype.ext (by simp [state,changed])⟩
  have lo:=(families_lower T hk).trans (Nat.add_le_add_right ((cardG k).symm.le.trans (card_le_card (sub k))) _)
  have hi:=count_by_extension D L G N reg base sub good (fun _ _ h => layer_step h)
    (fun _ _ h => endpoint_neighbors hn T h _ (fun _ => mem_neighbors) (reg _)) hk
  rw [cardL] at lo hi
  dsimp only [D] at hi
  rw [AssocEnum.size_tri hn T] at lo hi
  exact ⟨lo,hi⟩

theorem eventual_strict {n : ℕ} (hn : 2 ≤ n) (T : Tri n) {k : ℕ} (hk : 2≤k)
    (large : shellThreshold k ≤ n-3) : s n T (k-1)*s n T (k+1) < s n T k^2 :=
  fixed_shell_strict (s n T) hk large
    (fun _ h _ => (shell_estimate hn T (by omega)).1)
    (fun _ h _ => (shell_estimate hn T (by omega)).2)

end AssocFar

end

theorem OMA.solution : OMA.R_mo_511219_R1_H4_R1.H1 := by
  intro n hn T
  exact ⟨AssocMarked.all_roots_first_log_concavity (by omega) T,
    fun k hk large => AssocFar.eventual_strict (by omega) T hk large⟩
