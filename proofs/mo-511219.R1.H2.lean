import OMAReductions.R_mo_511219_R1

/-! Enumeration of the fan and one-flip distance classes. The fan ballot formula
is recorded in the original question https://mathoverflow.net/questions/511219 .
The equivalent fixed-vertex degree distribution is Lemma 1 of Devroye,
Flajolet, Hurtado, Noy and Steiger, https://doi.org/10.1007/PL00009444 .
The boundary-edge triangle gives a weighted first-return recurrence and the
Catalan count of the discarded subpolygon. At the marked vertex, flipping its
short ear chord pairs degree-zero and degree-one configurations. A flip that
introduces a spoke to the origin fixes two independent side polygons; their
ordinary product gives the subtraction term. All cut and gluing bijections
use the stated maximal noncrossing sets of diagonals. -/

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

open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem short_valid {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) : IsDiag n (l,r) := by
  have left:=not_leftzero hl hj
  change l.val+2≤r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
  omega

theorem forward {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) {U : Tri n}
    (zero : deg j U=0) : ∃V,Flip (l,r) U V := by
  have e:=(no_incident j l r hl hr hj U).mpr zero
  have seed:= (crosses_short j l r hl hr hj).mpr (.inr rfl)
  exact exists_flip U e seed

theorem flip_data {n : ℕ} {j l r : Fin n} (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {U V : Tri n} (mv : Flip (l,r) U V) :
    ∃f,f∈V.val ∧ (f.1=j ∨ f.2=j) ∧
      V.val.filter (fun d=>d.1=j ∨ d.2=j)={f} ∧ U.val=insert (l,r) (V.val.erase f) := by
  classical
  obtain ⟨ee,f,ef,vEq⟩:=mv
  have fj:=(crosses_short j l r hl hr (valid_of_cross ef.symm)).mp ef
  have fnot : f∉U.val := fun h=>U.prop.2.1 _ ee _ h ef
  have none : (U.val.erase (l,r)).filter (fun d=>d.1=j ∨ d.2=j)=∅ := by
    apply filter_eq_empty_iff.mpr
    intro d hd hit
    have du:=mem_of_mem_erase hd
    exact U.prop.2.1 _ ee _ du ((crosses_short j l r hl hr (U.prop.1 d du)).mpr hit)
  have fresh : f∉U.val.erase (l,r):=fun h=>fnot (mem_of_mem_erase h)
  refine ⟨f,vEq ▸ mem_insert_self ..,fj,?_,?_⟩
  · rw [vEq,filter_insert,if_pos fj,none]
    rfl
  · rw [vEq,erase_insert fresh,insert_erase ee]

theorem flip_unique_source {n : ℕ} {j l r : Fin n} (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {U V W : Tri n} (mv : Flip (l,r) U V) (mw : Flip (l,r) W V) : U=W := by
  obtain ⟨f,_,_,fv,uv⟩:=flip_data hl hr mv
  obtain ⟨g,_,_,gv,wv⟩:=flip_data hl hr mw
  have eq : f=g := singleton_inj.mp (fv.symm.trans gv)
  apply Subtype.ext
  rw [uv,wv,eq]

theorem flip_profile {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    (hj : IsDiag n (0,j)) {U V : Tri n} (mv : Flip (l,r) U V) :
    deg j U=0 ∧ deg j V=1 ∧ (raw U:ℤ)=(raw V:ℤ)+(if (0,j)∈V.val then 1 else 0) := by
  classical
  obtain ⟨g,_,_,one,_⟩:=flip_data hl hr mv
  have d1 : deg j V=1 := by unfold deg;rw [one,card_singleton]
  obtain ⟨ee,f,ef,vEq⟩:=mv
  refine ⟨(no_incident j l r hl hr hj U).mp ee,d1,?_⟩
  have fnot : f∉U.val:=fun h=>U.prop.2.1 _ ee _ h ef
  have fj:=(crosses_short j l r hl hr (valid_of_cross ef.symm)).mp ef
  have rawEq:=(tally_swap ee fnot vEq).2
  have len:=not_leftzero hl hj
  have rawBase : raw V+1=raw U+(if f.1.val≠0 then 1 else 0) := by
    simpa only [if_pos len] using rawEq
  have notSp : (0,j)∉U.val := fun h=>U.prop.2.1 _ ee _ h ((crosses_short j l r hl hr hj).mpr (.inr rfl))
  by_cases sp : (0,j)∈V.val
  · have old:=sp
    rw [vEq] at old
    have eq: (0,j)=f := (mem_insert.mp old).resolve_right (fun z=>notSp (mem_of_mem_erase z))
    subst f
    simp only [Fin.val_zero,ne_self_iff_false,if_false,add_zero] at rawBase
    rw [if_pos sp]
    omega
  · have f0 : f.1.val≠0 := by
      intro z
      have jz : j.val≠0 := by have t:=hj.1;change 0+2≤j.val at t;omega
      rcases fj with first|second
      · exact jz (first ▸ z)
      · have eq : f=(0,j) := Prod.ext (Fin.ext z) second
        exact sp (eq ▸ (vEq ▸ mem_insert_self .. : f∈V.val))
    rw [if_pos f0] at rawBase
    rw [if_neg sp]
    omega

theorem backward {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) {V : Tri n}
    (one : deg j V=1) : ∃U,Flip (l,r) U V := by
  classical
  obtain ⟨f,only⟩:=card_eq_one.mp one
  have fh : f∈V.val.filter (fun d=>d.1=j ∨ d.2=j) := only ▸ mem_singleton_self _
  obtain ⟨fv,fj⟩:=mem_filter.mp fh
  have ef:=(crosses_short j l r hl hr (V.prop.1 f fv)).mpr fj
  have conflict (z) (hz : z∈V.val) : Crosses (l,r) z ↔ z=f := by
    rw [crosses_short j l r hl hr (V.prop.1 z hz)]
    constructor
    · intro hit
      have h : z∈V.val.filter (fun d=>d.1=j ∨ d.2=j) := mem_filter.mpr ⟨hz,hit⟩
      exact mem_singleton.mp (only ▸ h)
    · rintro rfl;exact fj
  obtain ⟨U,_,uEq⟩:=exact_swap V fv (short_valid hl hr hj) conflict
  have enot : (l,r)∉V.val := fun h=>V.prop.2.1 _ h _ fv ef
  have fresh : (l,r)∉V.val.erase f := fun h=>enot (mem_of_mem_erase h)
  refine ⟨U,uEq ▸ mem_insert_self ..,f,ef,?_⟩
  rw [uEq,erase_insert fresh,insert_erase fv]

end AssocMarked

end

section

open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private instance finiteTriMarkedCounts (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance

noncomputable def markedEquiv {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) :
    {U : Tri n // deg j U=0} ≃ {V : Tri n // deg j V=1} := by
  classical
  let f (U : {U : Tri n // deg j U=0}) := choose (forward hl hr hj U.prop)
  let g (V : {V : Tri n // deg j V=1}) := choose (backward hl hr hj V.prop)
  have hf (U) : Flip (l,r) U.val (f U) := choose_spec (forward hl hr hj U.prop)
  have hg (V) : Flip (l,r) (g V) V.val := choose_spec (backward hl hr hj V.prop)
  let F (U : {U : Tri n // deg j U=0}) : {V : Tri n // deg j V=1} :=
    ⟨f U,(flip_profile hl hr hj (hf U)).2.1⟩
  let G (V : {V : Tri n // deg j V=1}) : {U : Tri n // deg j U=0} :=
    ⟨g V,(flip_profile hl hr hj (hg V)).1⟩
  exact ⟨F,G,fun U=>Subtype.ext (flip_unique_source hl hr (hg (F U)) (hf U)),
    fun V=>Subtype.ext (flip_unique_target hl hr (hf (G V)) (hg V))⟩

theorem marked_counts {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) (d : ℤ) :
    Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d} =
      Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∉U.val ∧ (raw U:ℤ)=d} +
      Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d-1} := by
  classical
  let Z := {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d}
  let N := {U : Tri n | deg j U=1 ∧ (0,j)∉U.val ∧ (raw U:ℤ)=d}
  let S := {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d-1}
  change Z.ncard=N.ncard+S.ncard
  have dis : Disjoint N S := Set.disjoint_left.mpr (fun U hN hS=>hN.2.1 hS.2.1)
  rw [←Set.ncard_union_eq dis]
  let go (U : Tri n) (hU : U∈Z) := choose (forward hl hr hj hU.1)
  have goes (U) (hu : U∈Z) : Flip (l,r) U (go U hu) := choose_spec (forward hl hr hj hu.1)
  apply Set.ncard_congr go
  · intro U hu
    obtain ⟨_,v1,rawEq⟩:=flip_profile hl hr hj (goes U hu)
    have ud : (raw U:ℤ)=d := hu.2
    by_cases sp : (0,j)∈(go U hu).val
    · exact Or.inr ⟨v1,sp,by rw [if_pos sp] at rawEq;omega⟩
    · exact Or.inl ⟨v1,sp,by rw [if_neg sp] at rawEq;omega⟩
  · intro U W hU hW eq
    have next:=goes W hW
    rw [←eq] at next
    exact flip_unique_source hl hr (goes U hU) next
  · intro V hv
    change V∈N ∨ V∈S at hv
    have v1 : deg j V=1 := hv.elim (fun h=>h.1) (fun h=>h.1)
    obtain ⟨U,mv⟩:=backward hl hr hj v1
    obtain ⟨zu,_,eq⟩:=flip_profile hl hr hj mv
    have hu : U∈Z := by
      refine ⟨zu,?_⟩
      rcases hv with no|yes
      · rw [if_neg no.2.1] at eq
        have vd : (raw V:ℤ)=d := no.2.2
        omega
      · rw [if_pos yes.2.1] at eq
        have vd : (raw V:ℤ)=d-1 := yes.2.2
        omega
    exact ⟨U,hu,flip_unique_target hl hr (goes U hu) mv⟩

end AssocMarked

end

section

namespace AssocShell

def F (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

private theorem ballot_dvd (m k : ℕ) : m+1 ∣ (m+1-k) * (m+k).choose k := by
  rw [Nat.sub_mul]
  apply Nat.dvd_sub
  · exact dvd_mul_right _ _
  · cases k with
    | zero => simp
    | succ t =>
      rw [mul_comm, Nat.choose_succ_right_eq, show m+(t+1)-t = m+1 by omega]
      exact dvd_mul_left _ _

theorem uncancel (m k : ℕ) (hk : k ≤ m) :
    ((m+1 : ℕ) : ℤ) * F (m+3) k = ((m+1-k : ℕ) : ℤ) * ((m+k).choose k : ℤ) := by
  simp only [F, show ¬ m+3 ≤ 2 by omega, if_false,
    show m+3-3 = m by omega, hk, if_true, show m+3-2 = m+1 by omega]
  exact_mod_cast (mul_comm _ _).trans (Nat.div_mul_cancel (ballot_dvd m k))

private theorem choose_log (m t : ℕ) :
    (m+t).choose t * (m+(t+2)).choose (t+2) ≤ ((m+(t+1)).choose (t+1))^2 := by
  let a := (m+t).choose t
  let b := (m+(t+1)).choose (t+1)
  let c := (m+(t+2)).choose (t+2)
  change a*c ≤ b^2
  have ab : (m+t+1)*a = b*(t+1) := Nat.add_one_mul_choose_eq (m+t) t
  have bc : (m+t+2)*b = c*(t+2) := Nat.add_one_mul_choose_eq (m+(t+1)) (t+1)
  have h : (t+1)*(m+t+2) ≤ (t+2)*(m+t+1) := by nlinarith
  apply (Nat.le_of_mul_le_mul_left · (show 0 < (t+1)*(t+2) by positivity))
  calc
    (t+1)*(t+2)*(a*c) = (t+1)*a*(c*(t+2)) := by ring
    _ = (t+1)*(m+t+2)*(a*b) := by rw [←bc]; ring
    _ ≤ (t+2)*(m+t+1)*(a*b) := Nat.mul_le_mul_right _ h
    _ = (t+2)*b*((m+t+1)*a) := by ring
    _ = (t+1)*(t+2)*b^2 := by rw [ab]; ring

theorem fan_log (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    F n (k-1) * F n (k+1) ≤ F n k ^ 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3, by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases h : t+2 ≤ m
  · have ua := uncancel m t (by omega)
    have ub := uncancel m (t+1) (by omega)
    have uc := uncancel m (t+2) h
    have hc : ((m+t).choose t : ℤ)*((m+(t+2)).choose (t+2) : ℤ) ≤
        ((m+(t+1)).choose (t+1) : ℤ)^2 := by exact_mod_cast choose_log m t
    have hw : ((m+1-t : ℕ) : ℤ)*((m+1-(t+2) : ℕ) : ℤ) ≤
        ((m+1-(t+1) : ℕ) : ℤ)^2 := by
      rw [Nat.cast_sub (show t ≤ m+1 by omega),
        Nat.cast_sub (show t+2 ≤ m+1 by omega), Nat.cast_sub (show t+1 ≤ m+1 by omega)]
      push_cast
      nlinarith
    apply (le_of_mul_le_mul_left · (show 0 < ((m+1 : ℕ) : ℤ)^2 by positivity))
    calc
      ((m+1 : ℕ) : ℤ)^2 * (F (m+3) t * F (m+3) (t+2)) =
        (((m+1 : ℕ) : ℤ)*F (m+3) t)*(((m+1 : ℕ) : ℤ)*F (m+3) (t+2)) := by ring
      _ = _ := by rw [ua, uc]; exact mul_mul_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul hw hc (by positivity) (by positivity)
      _ = (((m+1 : ℕ) : ℤ)*F (m+3) (t+1))^2 := by rw [ub, mul_pow]
      _ = _ := mul_pow _ _ _
  · have z : F (m+3) (t+2)=0 := by simp [F, show ¬ m+3≤2 by omega, h]
    rw [show t+1+1=t+2 by omega,z,mul_zero]
    positivity

end AssocShell

end

section

open Classical Finset OMA.S_mo_511219 EarDistance AssocShell
namespace AssocMarked

private instance finiteTriProfileAssembly (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance

private theorem fiber_sum {α : Type*} [Fintype α] (p : α→Prop) :
    ((Set.ncard {x | p x} : ℕ) : ℤ) = ∑ x : α, (if p x then (1:ℤ) else 0) := by
  classical
  have he : {x | p x} = ((Finset.univ.filter p : Finset α) : Set α) := by ext; simp
  rw [he,Set.ncard_coe_finset]
  simp [Finset.sum_boole]

private theorem score_balance {n : ℕ} [NeZero n] (j : Fin n) (k : ℤ) :
    (Set.ncard {U : Tri n | score j U=k} : ℤ) +
      (Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=k-1} : ℤ) +
      (Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∉U.val ∧ (raw U:ℤ)=k-1} : ℤ) =
    (Set.ncard {U : Tri n | (raw U:ℤ)=k-1} : ℤ) +
      (Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=k+1} : ℤ) +
      (Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∉U.val ∧ (raw U:ℤ)=k} : ℤ) := by
  classical
  let := Fintype.ofFinite (Tri n)
  simp only [fiber_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  by_cases sp : (0,j)∈U.val
  · have hz : deg j U ≠ 0 := by
      have pos : 0 < deg j U := Finset.card_pos.mpr
        ⟨(0,j),Finset.mem_filter.mpr ⟨sp,Or.inr rfl⟩⟩
      omega
    simp only [score,hz,not_true_eq_false,sp,and_false,false_and,if_false,add_zero]
    split_ifs <;> omega
  · by_cases hz : deg j U=0
    · simp [score,sp,hz]
      split_ifs <;> omega
    · by_cases hone : deg j U=1
      · simp [score,sp,hone]
        split_ifs <;> omega
      · have hd : 2-deg j U = 0 := by omega
        simp [score,sp,hz,hone,hd]
        split_ifs <;> omega

/-- The score distribution from the raw, ear, and single root-spoke distributions. -/
theorem score_counts {n : ℕ} [NeZero n] {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hj : IsDiag n (0,j))
    (fanCounts : ∀d : ℤ, (Set.ncard {U : Tri n | (raw U:ℤ)=d} : ℤ) =
      if 0≤d then F n d.toNat else 0)
    (earCounts : ∀d : ℤ, (Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d} : ℤ) =
      if 1≤d then F (n-1) (d-1).toNat else 0)
    (spokeCounts : ∀d : ℤ, (Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d} : ℤ) =
      if 0≤d then P n j.val d.toNat else 0)
    (k : ℕ) : (Set.ncard {U : Tri n | score j U=(k:ℤ)} : ℤ)=N n j.val k := by
  classical
  let E (d : ℤ) : ℤ := Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d}
  let M (d : ℤ) : ℤ := Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∉U.val ∧ (raw U:ℤ)=d}
  let X (d : ℤ) : ℤ := Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d}
  let A (d : ℤ) : ℤ := Set.ncard {U : Tri n | (raw U:ℤ)=d}
  let B : ℤ := Set.ncard {U : Tri n | score j U=(k:ℤ)}
  have mark (d : ℤ) : E d=M d+X (d-1) := by
    dsimp only [E,M,X]
    exact_mod_cast marked_counts hl hr hj d
  have bal : B+E (k-1)+M (k-1)=A (k-1)+E (k+1)+M k := score_balance j k
  have id : B=A (k-1)+E (k+1)+E k-2*E (k-1)-X (k-1)+X (k-2) := by
    have mk:=mark k
    have mp:=mark (k-1)
    rw [show (k:ℤ)-1-1=k-2 by ring] at mp
    linarith
  change B=_
  rw [id]
  simp only [A,E,X,fanCounts,earCounts,spokeCounts,N,shift]
  rcases k with _|_ |k
  · norm_num
  · norm_num
  · have h1 : ((k:ℤ)+1+1).toNat=k+1+1 := by omega
    have h2 : ((k:ℤ)+1+1-2).toNat=k := by omega
    simp [h1,h2,show (0:ℤ)≤k+1 by omega,show (0:ℤ)≤k+1+1 by omega,
      show (2:ℤ)≤k+1+1 by omega]

/-- Native fan fibers are naturally indexed; the ear and exceptional fibers use signed indices. -/
theorem score_counts_native {n : ℕ} [NeZero n] {j : Fin n} (hj : IsDiag n (0,j))
    (fanCounts : ∀k : ℕ, (Set.ncard {U : Tri n | raw U=k} : ℤ)=F n k)
    (earCounts : ∀d : ℤ, (Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d} : ℤ) =
      if 1≤d then F (n-1) (d-1).toNat else 0)
    (spokeCounts : ∀d : ℤ, (Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d} : ℤ) =
      if 0≤d then P n j.val d.toNat else 0)
    (k : ℕ) : (Set.ncard {U : Tri n | score j U=(k:ℤ)} : ℤ)=N n j.val k := by
  have hD := hj
  change 0+2≤j.val ∧ ¬(0=0 ∧ j.val+1=n) at hD
  let l : Fin n := ⟨j.val-1,by omega⟩
  let r : Fin n := ⟨j.val+1,by omega⟩
  apply score_counts (j:=j) (l:=l) (r:=r) (by dsimp [l];omega) rfl hj _ earCounts spokeCounts k
  intro d
  by_cases hd : 0≤d
  · rw [if_pos hd,←fanCounts]
    congr 2
    ext U
    simp only [Set.mem_ofPred_eq]
    omega
  · rw [if_neg hd]
    have he : {U : Tri n | (raw U:ℤ)=d}=∅ := by
      ext U
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      omega
    simp [he]

/-- Assembly with the exact official target. -/
theorem h2_of_profiles
    (fanCounts : ∀ {n : ℕ}, 3≤n → ∀ k, (Set.ncard {U : Tri n | raw U=k} : ℤ)=F n k)
    (earCounts : ∀ {n : ℕ} [NeZero n] {j : Fin n}, IsDiag n (0,j) → ∀ d : ℤ,
      (Set.ncard {U : Tri n | deg j U=0 ∧ (raw U:ℤ)=d} : ℤ) =
        if 1≤d then F (n-1) (d-1).toNat else 0)
    (spokeCounts : ∀ {n : ℕ} [NeZero n] {j : Fin n}, IsDiag n (0,j) → ∀ d : ℤ,
      (Set.ncard {U : Tri n | deg j U=1 ∧ (0,j)∈U.val ∧ (raw U:ℤ)=d} : ℤ) =
        if 0≤d then P n j.val d.toNat else 0) : OMA.R_mo_511219_R1.H2 := by
  intro n _ hn
  exact ⟨fanCounts hn,fun j hj k=>score_counts_native hj (fanCounts hn) (earCounts hj) (spokeCounts hj) k⟩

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

/-! The triangle adjacent to the boundary edge joining the first and last vertices. -/
open Finset OMA.S_mo_511219
namespace AssocEnum

def Tip {n : ℕ} [NeZero n] (U : Tri n) (t : Fin n) : Prop :=
  1 ≤ t.val ∧ t.val+1<n ∧ (t.val=1 ∨ (0,t)∈U.val) ∧ ∀ j : Fin n,(0,j)∈U.val → j.val ≤ t.val

theorem tip_exists {n : ℕ} [NeZero n] (hn : 3≤n) (U : Tri n) : ∃ t : Fin n,Tip U t := by
  classical
  let first : Fin n := ⟨1,by omega⟩
  let vertices := insert first ((U.val.filter (fun e => e.1=0)).image Prod.snd)
  obtain ⟨t,ht,maximum⟩ := exists_max_image vertices Fin.val (insert_nonempty ..)
  have lo := maximum first (mem_insert_self ..)
  change 1 ≤ t.val at lo
  have choice : t.val=1 ∨ (0,t)∈U.val := by
    rcases mem_insert.mp ht with eq|more
    · exact Or.inl (congrArg Fin.val eq)
    · obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp more
      obtain ⟨inc,eq⟩ := mem_filter.mp ij
      exact Or.inr (eq ▸ inc)
  have hi : t.val+1<n := by
    rcases choice with eq|mem
    · omega
    · have diag := U.prop.1 _ mem
      simp only [IsDiag,Fin.val_zero,true_and] at diag
      have h := t.isLt
      omega
  refine ⟨t,lo,hi,choice,?_⟩
  intro j hj
  apply maximum _ (Finset.mem_insert_of_mem (mem_image.mpr ⟨(0,j),mem_filter.mpr ⟨hj,rfl⟩,rfl⟩))

theorem tip_unique {n : ℕ} [NeZero n] {U : Tri n} {t s : Fin n} (ht : Tip U t) (hs : Tip U s) : t=s := by
  apply Fin.ext
  obtain ⟨lt,_,tmem,tmax⟩ := ht
  obtain ⟨ls,_,smem,smax⟩ := hs
  exact le_antisymm (tmem.elim (fun eq => eq ▸ ls) (smax _)) (smem.elim (fun eq => eq ▸ lt) (tmax _))

theorem tip_classify {n : ℕ} [NeZero n] {U : Tri n} {t : Fin n} (tip : Tip U t)
    {d : Fin n × Fin n} (hd : d∈U.val) : d.2.val ≤ t.val ∨ t.val ≤ d.1.val := by
  obtain ⟨_,_,edge,bound⟩ := tip
  by_cases zero : d.1=0
  · exact Or.inl (bound d.2 (by simpa only [←zero,Prod.mk.eta] using hd))
  · have pos : 0<d.1.val := by have h : d.1.val≠0 := fun eq => zero (Fin.ext eq);omega
    rcases edge with one|mem
    · exact Or.inr (by omega)
    · have no := U.prop.2.1 _ mem _ hd
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at no
      omega

theorem tip_right {n : ℕ} [NeZero n] {U : Tri n} {t last : Fin n}
    (ht : Tip U t) (hl : last.val+1=n) :
    t.val+1=last.val ∨ (t,last)∈U.val := by
  have tlo := ht.1
  have thi := ht.2.1
  by_cases adj : t.val+1=last.val
  · exact Or.inl adj
  right
  by_contra miss
  have diag : IsDiag n (t,last) := by change t.val+2 ≤ last.val ∧ ¬(t.val=0 ∧ last.val+1=n);omega
  obtain ⟨e,he,cross⟩ := U.prop.2.2 _ diag miss
  have pos := tip_classify ht he
  have fin := e.2.isLt
  have inc := (U.prop.1 _ he).1
  simp only [Crosses,Fin.lt_def] at cross
  omega

end AssocEnum

end

section

/-! A two-wall frame at the root triangle separates its left and right subpolygons. -/
open OMA.S_mo_511219 Finset AssocCuts
namespace AssocEnum.Root

def firstEmb (a b : ℕ) : Fin (a+2) ↪o Fin (a+b+3) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val,by have := i.isLt;omega⟩) (fun _ _ lt => lt)
def secondEmb (a b : ℕ) : Fin (b+2) ↪o Fin (a+b+3) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨a+1+i.val,by have := i.isLt;omega⟩)
    (fun i j lt => by change a+1+i.val<a+1+j.val;exact Nat.add_lt_add_left lt _)

def tip (a b : ℕ) : Fin (a+b+3) := ⟨a+1,by omega⟩
def last (a b : ℕ) : Fin (a+b+3) := ⟨a+b+2,by omega⟩
def wl (a b : ℕ) : Diag (a+b+3) := (0,tip a b)
def wr (a b : ℕ) : Diag (a+b+3) := (tip a b,last a b)
def walls (a b : ℕ) : Finset (Diag (a+b+3)) :=
  (if a=0 then ∅ else {wl a b}) ∪ (if b=0 then ∅ else {wr a b})

theorem mem_walls {a b : ℕ} {d : Diag (a+b+3)} : d∈walls a b ↔
    (a≠0 ∧ d=wl a b) ∨ (b≠0 ∧ d=wr a b) := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [walls,ha,hb]

theorem first_val (a b : ℕ) (x : Fin (a+2)) : (firstEmb a b x).val=x.val := rfl
theorem second_val (a b : ℕ) (x : Fin (b+2)) : (secondEmb a b x).val=a+1+x.val := rfl

theorem classify {a b : ℕ} (d : Diag (a+b+3)) (hd : IsDiag _ d)
    (clear : ∀w∈walls a b,¬Crosses d w) :
    d∈walls a b ∨ (∃x,IsDiag (a+2) x ∧ lift (firstEmb a b) x=d) ∨
      ∃y,IsDiag (b+2) y ∧ lift (secondEmb a b) y=d := by
  rcases d with ⟨u,v⟩
  have uv := u.isLt
  have vv := v.isLt
  change u.val+2 ≤ v.val ∧ ¬(u.val=0 ∧ v.val+1=a+b+3) at hd
  by_cases lw : (u,v)=wl a b
  · exact .inl (mem_walls.mpr (.inl ⟨by (simp only [Crosses, Fin.lt_def, wl, tip, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega),lw⟩))
  by_cases rw : (u,v)=wr a b
  · exact .inl (mem_walls.mpr (.inr ⟨by (simp only [Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega),rw⟩))
  by_cases l : v.val ≤ a+1
  · refine .inr (.inl ⟨(⟨u.val,by omega⟩,⟨v.val,by omega⟩),?_,rfl⟩)
    (simp only [IsDiag, Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega)
  have r : a+1 ≤ u.val := by
    by_contra! low
    by_cases uz : u.val=0
    · have hb : b≠0 := by omega
      have h := clear _ (mem_walls.mpr (.inr ⟨hb,rfl⟩))
      (simp only [Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega)
    · have ha : a≠0 := by omega
      have h := clear _ (mem_walls.mpr (.inl ⟨ha,rfl⟩))
      (simp only [Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega)
  refine .inr (.inr ⟨(⟨u.val-(a+1),by omega⟩,⟨v.val-(a+1),by omega⟩),?_,?_⟩)
  · (simp only [IsDiag, Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff] at *; omega)
  · apply Prod.ext <;> apply Fin.ext
    · change a+1+(u.val-(a+1))=u.val;omega
    · change a+1+(v.val-(a+1))=v.val;omega

def frame (a b : ℕ) : Frame (a+b+3) (a+2) (b+2) where
  left := firstEmb a b
  right := secondEmb a b
  walls := walls a b
  walls_ok := by
    intro w hw
    rcases mem_walls.mp hw with ⟨h,rfl⟩|⟨h,rfl⟩ <;> (simp only [IsDiag, wl, wr, tip, last, Fin.val_zero] at *; omega)
  walls_compat := by
    intro u hu v hv
    rcases mem_walls.mp hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      rcases mem_walls.mp hv with ⟨_,rfl⟩|⟨_,rfl⟩ <;> (simp only [Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero] at *; omega)
  left_ok := by
    rintro ⟨u,v⟩ h
    have _h := v.isLt;(simp only [IsDiag, lift_mk, first_val] at *; omega)
  right_ok := by
    rintro ⟨u,v⟩ h
    have _h := v.isLt;(simp only [IsDiag, lift_mk, second_val] at *; omega)
  left_clear := by
    rintro ⟨u,v⟩ hd w hw
    have _u := u.isLt;have _v := v.isLt
    rcases mem_walls.mp hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> (simp only [IsDiag, Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, lift_mk, first_val] at *; omega)
  right_clear := by
    rintro ⟨u,v⟩ hd w hw
    have _u := u.isLt;have _v := v.isLt
    rcases mem_walls.mp hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> (simp only [IsDiag, Crosses, Fin.lt_def, wl, wr, tip, last, Fin.val_zero, lift_mk, second_val] at *; omega)
  separated := by
    rintro ⟨u,v⟩ hd ⟨x,y⟩ he
    have _u := u.isLt;have _v := v.isLt;(simp only [IsDiag, Crosses, Fin.lt_def, lift_mk, first_val, second_val] at *; omega)
  left_no_wall := by
    rintro ⟨u,v⟩ hd h
    have _v := v.isLt
    rcases mem_walls.mp h with ⟨_,eq⟩|⟨_,eq⟩ <;> (simp only [IsDiag, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff, lift_mk, first_val] at *; omega)
  right_no_wall := by
    rintro ⟨u,v⟩ hd h
    have _v := v.isLt
    rcases mem_walls.mp h with ⟨_,eq⟩|⟨_,eq⟩ <;> (simp only [IsDiag, wl, wr, tip, last, Fin.val_zero, Prod.mk.injEq, Fin.ext_iff, lift_mk, second_val] at *; omega)
  disjoint := by
    rintro ⟨u,v⟩ hd ⟨x,y⟩ he eq
    have _u := u.isLt;have _v := v.isLt;(simp only [IsDiag, Prod.mk.injEq, Fin.ext_iff, lift_mk, first_val, second_val] at *; omega)
  classes := classify
end AssocEnum.Root

end

section

open OMA.S_mo_511219 EarDistance
namespace AssocCuts.Frame

theorem filter_card {n a b : ℕ} (E : AssocCuts.Frame n a b) (A : Tri a) (B : Tri b)
    (p : Diag n → Prop) [DecidablePred p] :
    ((E.joined A B).filter p).card =
      (E.walls.filter p).card+(A.val.filter (p ∘ lift E.left)).card + (B.val.filter (p ∘ lift E.right)).card := by
  classical
  have wl : Disjoint E.walls (A.val.map (lift E.left)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hs;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hs
    exact E.left_no_wall _ (A.prop.1 _ hx) hd
  have wr : Disjoint E.walls (B.val.map (lift E.right)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hs;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hs
    exact E.right_no_wall _ (B.prop.1 _ hx) hd
  have lr : Disjoint (A.val.map (lift E.left)) (B.val.map (lift E.right)) := by
    apply Finset.disjoint_left.mpr
    intro d ha hb;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨y,hy,e⟩:=Finset.mem_map.mp hb
    exact E.disjoint x (A.prop.1 _ hx) y (B.prop.1 _ hy) e.symm
  have add (s t : Finset (Diag n)) (d : Disjoint s t) :
      ((s∪t).filter p).card=(s.filter p).card+(t.filter p).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    exact d.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  rw [joined,add _ _ (Finset.disjoint_union_left.mpr ⟨wr,lr⟩),add _ _ wl]
  rw [Finset.filter_map,Finset.filter_map,Finset.card_map, Finset.card_map]

theorem raw_eq {n a b : ℕ} (E : AssocCuts.Frame n a b) (A : Tri a) (B : Tri b) :
    raw (E.equiv (A,B)).1 =
    (E.walls.filter (fun d => d.1.val ≠ 0)).card+
    (A.val.filter (fun d => (E.left d.1).val ≠ 0)).card+
    (B.val.filter (fun d => (E.right d.1).val ≠ 0)).card := by
  exact E.filter_card A B (fun d => d.1.val ≠ 0)

end AssocCuts.Frame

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

open PowerSeries
open AssocShell
namespace AssocInterior

def binRow (m k : ℕ) : ℤ := (m+k).choose k
noncomputable def invSeries (d : ℕ) : PowerSeries ℤ := (invOneSubPow ℤ d).val
noncomputable def fs (v : ℕ) : PowerSeries ℤ := (1-2*X)*invSeries (v-1)

theorem coeff_inv (m k : ℕ) : coeff k (invSeries (m+1)) = binRow m k := by
  simp [invSeries, invOneSubPow_val_succ_eq_mk_add_choose, binRow]
  exact Nat.choose_symm_add

theorem inv_peel (r : ℕ) : (1-X)*invSeries (r+1) = invSeries r := by
  simpa [invSeries] using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ r 1

theorem coeff_shift (s : PowerSeries ℤ) (i k : ℕ) :
    coeff k (X^i*s)=shift (fun d => coeff d s) i k := coeff_X_pow_mul' s i k

theorem scalar_fan (m k : ℕ) (hk : k ≤ m+1) :
    ((m:ℤ)+1)*F (m+3) k = ((m:ℤ)+1-k)*binRow m k := by
  by_cases h : k ≤ m
  · simpa [Nat.cast_sub (show k ≤ m+1 by omega), binRow] using uncancel m k h
  · have eq : k=m+1 := by omega
    subst k
    simp [F, show ¬m+3≤2 by omega]

theorem coeff_fan {v k : ℕ} (hv : 3 ≤ v) (hk : k ≤ v-2) : coeff k (fs v)=F v k := by
  obtain ⟨m,rfl⟩ : ∃ m,v=m+3 := ⟨v-3,by omega⟩
  have f : fs (m+3) = invSeries (m+1) - X*invSeries ((m+1)+1) := by
    change (1-2*X)*invSeries ((m+1)+1)=_
    rw [←inv_peel (m+1)]
    ring
  rw [f, map_sub, coeff_inv]
  cases k with
  | zero =>
    have u := scalar_fan m 0 (by omega)
    simp [binRow] at u ⊢
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    simpa using u.symm
  | succ t =>
    rw [coeff_succ_X_mul,coeff_inv]
    have h := scalar_fan m (t+1) (by omega)
    have raw := Nat.choose_succ_right_eq (m+(t+1)) t
    rw [show m+(t+1)-t=m+1 by omega] at raw
    have c : binRow m (t+1) * ((t:ℤ)+1) = binRow (m+1) t * ((m:ℤ)+1) := by
      simp only [binRow, show m+1+t=m+(t+1) by omega]
      exact_mod_cast raw
    push_cast at h
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    linear_combination -h + c

theorem coeff_pair {n j s : ℕ} (hl : 3 ≤ j) (hr : j+3 ≤ n)
    (hj : s ≤ j-2) (hj' : s ≤ n-j-2) :
    coeff s (fs j*fs (n-j))=P n j s := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold P
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [coeff_fan hl (by omega),coeff_fan (v := n-j) (by omega) (by omega)]

theorem fan_step (m : ℕ) : fs (m+2)=(1-X)*fs (m+3) := by
  unfold fs
  rw [show m+2-1=m+1 by omega,show m+3-1=(m+1)+1 by omega, ←inv_peel (m+1)]
  ring

theorem product_fs {m j : ℕ} (hj : 1 ≤ j) (hr : j+1 ≤ m+3) :
    fs j * fs (m+3-j)=(1-2*X)^2*invSeries (m+1) := by
  unfold fs
  have h : invSeries (m+1)=invSeries (j-1)*invSeries (m+3-j-1) := by
    unfold invSeries
    rw [←Units.val_mul, ←invOneSubPow_add, show j-1+(m+3-j-1)=m+1 by omega]
  rw [h]
  ring

theorem closed {m j s : ℕ} (hs : 2 ≤ s) (hl : s+1 ≤ j) (hr : j+s+1 ≤ m+3) :
    N (m+3) j s = F (m+3) s + shift (binRow m) 2 s -
      4*shift (binRow m) 3 s +4*shift (binRow m) 4 s := by
  let a := fs (m+3)
  let b := fs (m+2)
  let c := fs j*fs (m+3-j)
  have ca : ∀ u ≤ s, coeff u a=F (m+3) u :=
    fun u hu => coeff_fan (by omega) (by omega)
  have cb : ∀ u ≤ s, coeff u b=F (m+2) u :=
    fun u hu => coeff_fan (by omega) (by omega)
  have cc : ∀ u < s, coeff u c=P (m+3) j u :=
    fun u hu => coeff_pair (by omega) (by omega) (by omega) (by omega)
  have x1 (y : PowerSeries ℤ) : coeff s (X*y)=coeff (s-1) y := by
    simpa [shift, show 1 ≤ s by omega] using coeff_shift y 1 s
  have x2 (y : PowerSeries ℤ) : coeff s (X^2*y)=coeff (s-2) y := by
    simpa [shift,hs] using coeff_shift y 2 s
  let y := X*a+b+X*b-(X^2*b+X^2*b)-X*c+X^2*c
  have cy : coeff s y = N (m+3) j s := by
    simp only [y, map_add,map_sub,x1,x2,N,shift,if_pos (show 1 ≤ s by omega),if_pos hs,
      show m+3-1=m+2 by omega, ca (s-1) (by omega), cb s le_rfl, cb (s-1) (by omega), cb (s-2) (by omega),
      cc (s-1) (by omega), cc (s-2) (by omega), two_mul]
  have ba : b=(1-X)*a := fan_step m
  have cb' : c=(1-2*X)*b := by
    rw [show c=(1-2*X)^2*invSeries (m+1) from product_fs (by omega) (by omega)]
    change _ = (1-2*X)*((1-2*X)*invSeries (m+1))
    ring
  have yy : y=a+X^2*c := by dsimp only [y]; rw [cb',ba]; ring
  have expandX : X^2*c = X^2*invSeries (m+1) -
      ((X^3*invSeries (m+1) + X^3*invSeries (m+1))+
       (X^3*invSeries (m+1) + X^3*invSeries (m+1))) +
      ((X^4*invSeries (m+1) + X^4*invSeries (m+1))+
       (X^4*invSeries (m+1) + X^4*invSeries (m+1))) := by
    rw [show c=(1-2*X)^2*invSeries (m+1) from product_fs (by omega) (by omega)]
    ring
  rw [←cy,yy,expandX]
  simp only [map_add,map_sub,ca _ le_rfl,coeff_shift,coeff_inv]
  ring

end AssocInterior

end

section

namespace AssocShell

theorem positive_F (n k : ℕ) : 0 ≤ F n k := by
  unfold F
  split_ifs <;> positivity

theorem positive_P (n j k : ℕ) : 0 ≤ P n j k :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (positive_F _ _) (positive_F _ _))

theorem fan_cap {v k : ℕ} (_h : 2 ≤ v) (hk : v-2 < k) : F v k=0 := by
  unfold F
  split_ifs <;> omega

theorem pair_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-4 < k) :
    P n j k=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases small : i ≤ j-2
  · rw [fan_cap (v := n-j) (by omega) (by omega), mul_zero]
  · rw [fan_cap hj (by omega : j-2 < i), zero_mul]

theorem near_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-2 < k) :
    N n j k=0 := by
  simp only [N, shift, if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega)]
  have kill {v u : ℕ} (hv : 3 ≤ v) (hu : v-3 < u) : F v u=0 := by
    simp [F, show ¬v ≤ 2 by omega, show ¬u ≤ v-3 by omega]
  rw [kill (by omega : 3≤n) (by omega), kill (by omega : 3≤n-1) (by omega : n-1-3<k),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-1),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-2),
    pair_cap hj hr (by omega : n-4<k-1), pair_cap hj hr (by omega : n-4<k-2)]
  norm_num

theorem pair_reflect (n j k : ℕ) (hj : j ≤ n) : P n j k = P n (n-j) k := by
  unfold P
  rw [show n-(n-j)=j by omega, ←Finset.sum_range_reflect (fun i => F j i * F (n-j) (k-i))]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, show k-(k-i)=i by omega]
  ring

theorem near_reflect (n j k : ℕ) (hj : j ≤ n) : N n j k=N n (n-j) k := by
  unfold N
  rw [show P n j = P n (n-j) from funext (fun k => pair_reflect n j k hj)]

theorem F_zero (n : ℕ) : F n 0=1 := by
  by_cases h : n ≤ 2
  · simp [F,h]
  · have hdiv := Nat.div_self (show 0<n-2 by omega)
    simp only [F, h, if_false, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.sub_zero,
      Nat.add_zero, mul_one, hdiv, Nat.cast_one]

theorem F_one (n : ℕ) : F n 1=(n-3 : ℕ) := by
  by_cases h : 4 ≤ n
  · simp only [F, show ¬n≤2 by omega, if_false, show 1≤n-3 by omega, if_true,
      Nat.choose_one_right, show n-3+1=n-2 by omega, show n-2-1=n-3 by omega,
      Nat.mul_div_cancel _ (show 0<n-2 by omega)]
  · interval_cases n <;> decide

theorem P_zero (n j : ℕ) : P n j 0=1 := by simp [P,F_zero]

theorem N_zero {n j : ℕ} : N n j 0=1 := by simp [N, shift, F_zero]

theorem N_one {n j : ℕ} (hn : 4 ≤ n) : N n j 1=(n-3 : ℕ) := by
  simp [N, shift, F_zero,F_one,P_zero]
  omega

end AssocShell

end

section

open PowerSeries AssocShell AssocInterior
namespace AssocTail

def cat (i : ℕ) : ℤ := catalan i

theorem cat_nonneg (i : ℕ) : 0 ≤ cat i := by unfold cat; positivity

theorem cat_product (a b : ℕ) : cat a * cat b ≤ cat (a+b) := by
  have vand : a.centralBinom*b.centralBinom ≤ (a+b).centralBinom := by
    unfold Nat.centralBinom
    rw [mul_add,Nat.add_choose_eq]
    exact Finset.single_le_sum (f := fun p : ℕ×ℕ => (2*a).choose p.1 * (2*b).choose p.2)
      (fun _ _ => Nat.zero_le _) (show (a,b)∈Finset.HasAntidiagonal.antidiagonal (a+b) from Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom,
    ←succ_mul_catalan_eq_centralBinom] at vand
  have h : a+b+1 ≤ (a+1)*(b+1) := by nlinarith
  have z := Nat.mul_le_mul_right (catalan a*catalan b) h
  have t : catalan a*catalan b ≤ catalan (a+b) := by
    apply (Nat.le_of_mul_le_mul_left · (show 0 < a+b+1 by omega))
    nlinarith only [z,vand]
  unfold cat
  exact_mod_cast t

theorem cat_rule (i : ℕ) : ((i:ℤ)+2)*cat (i+1)=2*(2*i+1)*cat i := by
  have r := Nat.succ_mul_centralBinom_succ i
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at r
  have h : ((i:ℤ)+1)*(((i:ℤ)+2)*cat (i+1)) = 2*(2*i+1)*(((i:ℤ)+1)*cat i) := by
    unfold cat
    exact_mod_cast r
  apply mul_left_cancel₀ (show (i:ℤ)+1 ≠ 0 by positivity)
  linear_combination h

theorem cat_ge_three {i : ℕ} (large : 4 ≤ i) : 3*cat i ≤ cat (i+1) := by
  have h : ((i:ℤ)+2)*3 ≤ 2*(2*i+1) := by omega
  have b := mul_le_mul_of_nonneg_right h (cat_nonneg i)
  apply (le_of_mul_le_mul_left · (show 0 < (i:ℤ)+2 by positivity))
  rw [←mul_assoc,cat_rule]
  exact b

theorem top_F (i : ℕ) : F (i+3) i=cat i := by
  have a := scalar_fan i i (by omega)
  have c := succ_mul_catalan_eq_centralBinom i
  apply mul_left_cancel₀ (show (i:ℤ)+1≠0 by positivity)
  simp only [add_sub_cancel_left,one_mul] at a
  rw [a]
  unfold binRow cat
  simpa [Nat.centralBinom,two_mul] using (show ((i:ℤ)+1)*(catalan i:ℤ)=(i.centralBinom:ℤ) by exact_mod_cast c).symm

theorem row_step (m t : ℕ) (h : t+1 ≤ m) :
    F (m+3) t=F (m+3) (t+1)-F (m+2) (t+1) := by
  have eq := congrArg (coeff (t+1)) (fan_step m)
  rw [sub_mul, one_mul,map_sub,coeff_succ_X_mul] at eq
  rw [coeff_fan (by omega) (by omega), coeff_fan (by omega) (by omega),
    coeff_fan (by omega) (by omega)] at eq
  omega

theorem dead {a t : ℕ} (h : a<t) : F (a+3) t=0 := by simp [F, show ¬a+3≤2 by omega, show ¬t≤a by omega]

theorem tail1 (i : ℕ) : F (i+4) i=cat (i+1) := by
  have e := row_step (i+1) i (by omega)
  rw [top_F (i+1), dead (a:=i) (by omega)] at e
  simpa using e

theorem tail2 (i : ℕ) : F (i+5) i=cat (i+2)-cat (i+1) := by
  have e := row_step (i+2) i (by omega)
  rw [tail1 (i+1),top_F (i+1)] at e
  exact e

theorem tail3 (i : ℕ) : F (i+6) i=cat (i+3)-2*cat (i+2) := by
  have e := row_step (i+3) i (by omega)
  rw [tail2 (i+1),tail1 (i+1)] at e
  linarith

end AssocTail

end

section

/-! The first-return convolution and the ballot triangle have the same Pascal
recurrence and agree on the Catalan diagonal. -/
open Finset AssocShell AssocTail
namespace AssocFirstReturn

private def conv (v u : ℕ) : ℤ := ∑ s∈range (u+1), cat s*F (v-s-1) (u-s)

private theorem pascal {v u : ℕ} (bound : u+3≤v) :
    F (v+1) (u+1)=F v (u+1)+F (v+1) u := by
  let m := v-2
  have e := row_step m u (by dsimp [m]; omega)
  rw [show m+3=v+1 by dsimp [m];omega,show m+2=v by dsimp [m];omega] at e
  linarith

private theorem diagonal (u : ℕ) : conv (u+3) u=F (u+3) u := by
  unfold conv
  rw [top_F,sum_range_succ]
  have rest : (∑ s∈range u,cat s*F (u+3-s-1) (u-s))=0 := by
    apply sum_eq_zero
    intro s hs
    have lt := mem_range.mp hs
    rw [show u+3-s-1=(u-s-1)+3 by omega,dead (by omega : u-s-1<u-s),mul_zero]
  rw [rest,Nat.sub_self,F_zero]
  ring

private theorem conv_pascal {v u : ℕ} (bound : u+4≤v) :
    conv (v+1) (u+1)=conv v (u+1)+conv (v+1) u := by
  unfold conv
  rw [sum_range_succ (n:=u+1),sum_range_succ (n:=u+1)]
  simp only [Nat.sub_self,F_zero,mul_one]
  have main : (∑ s∈range (u+1),cat s*F (v+1-s-1) (u+1-s)) =
      (∑ s∈range (u+1),cat s*F (v-s-1) (u+1-s))+
      (∑ s∈range (u+1),cat s*F (v+1-s-1) (u-s)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have small := mem_range.mp hs
    have step := pascal (v:=v-s-1) (u:=u-s) (by omega)
    rw [show v-s-1+1=v+1-s-1 by omega,show u-s+1=u+1-s by omega] at step
    rw [step,mul_add]
  rw [main]
  ring

theorem first_return {v u : ℕ} (bound : u+3≤v) :
    ∑ s∈range (u+1),cat s*F (v-s-1) (u-s) = F v u := by
  change conv v u=F v u
  induction u generalizing v with
  | zero => simp [conv,cat,F_zero]
  | succ u outer =>
    induction v, bound using Nat.le_induction with
    | base => exact diagonal _
    | succ v bound inner =>
      rw [conv_pascal (by omega),inner,outer (by omega),pascal (by omega)]

end AssocFirstReturn

end

section

/-! The rooted boundary triangle determines the fan-distance distribution by the ballot first-return sum. -/
open Finset OMA.S_mo_511219 EarDistance AssocShell
namespace AssocEnum

abbrev Pieces (m : ℕ) := Σ s : Fin (m+1), Tri (m+2-s.val) × Tri (s.val+2)

structure RootSplit (m : ℕ) where
  split : Tri (m+3) ≃ Pieces m
  raw_eq : ∀ U,raw U=raw (split U).2.1+(split U).1.val

private instance finiteTriFanRecurrence (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

private theorem noDiag2 (d : Fin 2 × Fin 2) : ¬IsDiag 2 d := by
  intro h; have inc := h.1; have fin := d.2.isLt; omega

private def base : Tri 2 := ⟨∅,by
  refine ⟨by simp,by simp,?_⟩
  intro d hd;exact (noDiag2 _ hd).elim⟩

private theorem empty2 (U : Tri 2) : U.val=∅ := eq_empty_iff_forall_notMem.mpr
  (fun d hd => noDiag2 d (U.prop.1 _ hd))

private theorem base_unique (U : Tri 2) : U=base := Subtype.ext (empty2 U)

theorem polygon_card (splits : ∀m,RootSplit m) (a : ℕ) : Nat.card (Tri (a+2))=catalan a := by
  classical
  induction a using Nat.strong_induction_on with
  | h a smaller =>
    cases a with
    | zero =>
      rw [catalan_zero]
      apply Nat.card_eq_one_iff_unique.mpr
      exact ⟨⟨fun x y => (base_unique x).trans (base_unique y).symm⟩,⟨base⟩⟩
    | succ m =>
      change Nat.card (Tri (m+3))=_
      rw [Nat.card_congr (splits m).split,Nat.card_sigma,catalan_succ]
      apply sum_congr rfl
      intro s _
      have hs := s.isLt
      rw [Nat.card_prod,show m+2-s.val=m-s.val+2 by omega,smaller _ (by omega),smaller _ (by omega)]
      exact mul_comm _ _

private def fiberSigma {ι : Type*} {B : ι→Type*} (p : ∀i,B i→Prop) :
    {x : Sigma B // p x.1 x.2} ≃ Σ i,{b : B i // p i b} where
  toFun x := ⟨x.val.1,x.val.2,x.property⟩
  invFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fiberPair (a b s k : ℕ) :
    Nat.card {x : Tri a × Tri b // raw x.1+s=k} =
    if s≤k then Nat.card {U : Tri a // raw U=k-s}*Nat.card (Tri b) else 0 := by
  classical
  split_ifs with le
  · let e : {x : Tri a × Tri b // raw x.1+s=k} ≃ {U : Tri a // raw U=k-s} × Tri b :=
      { toFun := fun x => ⟨⟨x.val.1,by have h := x.property;omega⟩,x.val.2⟩
        invFun := fun x => ⟨(x.1.val,x.2),by have h := x.1.property; change raw x.1.val+s=k; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_prod _ _)
  · let _ : IsEmpty {x : Tri a × Tri b // raw x.1+s=k} := ⟨fun x => by have h := x.property;omega⟩
    exact Nat.card_of_isEmpty

private theorem fan_rec (splits : ∀m,RootSplit m) (m k : ℕ) :
    Nat.card {U : Tri (m+3) // raw U=k} =
      ∑ s∈range (m+1), if s≤k then Nat.card {U : Tri (m+2-s) // raw U=k-s}*catalan s else 0 := by
  classical
  let es := (splits m).split.subtypeEquiv (p:=fun U => raw U=k)
    (q:=fun x => raw x.2.1+x.1.val=k) (fun U => by rw [(splits m).raw_eq])
  rw [Nat.card_congr es,Nat.card_congr (fiberSigma (fun (s : Fin (m+1)) (x : Tri (m+2-s.val) × Tri (s.val+2)) => raw x.1+s.val=k)),Nat.card_sigma]
  simp_rw [fiberPair,polygon_card splits]
  rw [←Fin.sum_univ_eq_sum_range]

theorem fan_of_splits (splits : ∀m,RootSplit m) {n : ℕ} (hn : 2≤n) (k : ℕ) :
    (Set.ncard {U : Tri n | raw U=k} : ℤ)=F n k := by
  classical
  change (Nat.card {U : Tri n // raw U=k} : ℤ)=F n k
  induction n using Nat.strong_induction_on generalizing k with
  | h n smaller =>
    by_cases two : n=2
    · subst n
      have raw0 (x : Tri 2) : raw x=0 := by simp [raw,empty2 x]
      by_cases zero : k=0
      · subst k; rw [F_zero]
        exact_mod_cast (Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun x y => Subtype.ext ((base_unique x.val).trans (base_unique y.val).symm)⟩,
            ⟨⟨base,raw0 base⟩⟩⟩ : Nat.card {U : Tri 2 // raw U=0}=1)
      · let _ : IsEmpty {U : Tri 2 // raw U=k} := ⟨fun u => zero (u.property.symm.trans (raw0 _))⟩
        simp [F,zero,Nat.card_of_isEmpty]
    obtain ⟨m,rfl⟩ : ∃m,n=m+3 := ⟨n-3,by omega⟩
    by_cases excess : m<k
    · have no (U : Tri (m+3)) : raw U≠k := by
        have bound := card_le_card (filter_subset (fun e : Fin (m+3) × Fin (m+3) => e.1.val≠0) U.val)
        rw [size_tri (by omega)] at bound
        change raw U ≤ _ at bound
        omega
      let _ : IsEmpty {U : Tri (m+3) // raw U=k} := ⟨fun u => no _ u.property⟩
      rw [Nat.card_of_isEmpty,AssocTail.dead excess];rfl
    rw [fan_rec splits,Nat.cast_sum]
    have sub : range (k+1)⊆range (m+1) := range_mono (by omega)
    have crop := sum_subset sub (f:=fun s => ((if s≤k then Nat.card {U : Tri (m+2-s) // raw U=k-s}*catalan s else 0 : ℕ):ℤ))
      (fun s _ miss => by have ns : ¬s≤k := fun h => miss (mem_range.mpr (by omega));simp [ns])
    rw [←crop]
    apply Eq.trans _ (AssocFirstReturn.first_return (v:=m+3) (u:=k) (by omega))
    apply sum_congr rfl
    intro s hs
    have lt := mem_range.mp hs
    rw [if_pos (by omega : s≤k),Nat.cast_mul,smaller _ (by omega) (by omega)]
    rw [show m+3-s-1=m+2-s by omega]
    exact mul_comm _ _
end AssocEnum

end

section

/-! The root-triangle walls select exactly one tip, and the right side contributes one unit per triangle. -/
open Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocEnum.Root

theorem has_walls {a b : ℕ} (U : Tri (a+b+3)) :
    (frame a b).walls⊆U.val ↔ Tip U (tip a b) := by
  constructor
  · intro on
    have hi : (tip a b).val+1<a+b+3 := by dsimp [tip];omega
    refine ⟨by dsimp [tip];omega,hi,?_,?_⟩
    · by_cases ha : a=0
      · left;simp [ha,tip]
      · exact Or.inr (on (mem_walls.mpr (.inl ⟨ha,rfl⟩)))
    · intro j hj
      have d := U.prop.1 _ hj
      change 0+2≤j.val ∧ ¬(0=0 ∧ j.val+1=a+b+3) at d
      have fin := j.isLt
      by_contra! less
      have hb : b≠0 := by dsimp [tip] at less;omega
      have hr : wr a b∈U.val := on (mem_walls.mpr (.inr ⟨hb,rfl⟩))
      have no := U.prop.2.1 _ hj _ hr
      simp only [Crosses,Fin.lt_def,wr,tip,last,Fin.val_zero] at no less
      omega
  · intro ht w hw
    rcases mem_walls.mp hw with ⟨ha,rfl⟩|⟨hb,rfl⟩
    · exact ht.2.2.1.resolve_left (by dsimp [tip];omega)
    · exact (tip_right (last:=last a b) ht rfl).resolve_left (by dsimp [tip,last];omega)

theorem joined_raw (a b : ℕ) (A : Tri (a+2)) (B : Tri (b+2)) :
    raw (((frame a b).equiv (A,B)).val)=raw A+b := by
  let p := fun e : Diag (a+b+3) => e.1.val≠0
  have eq := (frame a b).filter_card A B p
  have wpart : ((walls a b).filter p).card=(if b=0 then 0 else 1) := by
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [walls,ha,hb,p,wl,wr,tip,filter_singleton,filter_insert]
  have rpart : (B.val.filter (p∘lift (secondEmb a b)))=B.val := by
    apply filter_true_of_mem
    intro e _
    change a+1+e.1.val≠0
    omega
  change (((frame a b).joined A B).filter p).card=raw A+b
  rw [eq]
  change ((walls a b).filter p).card + raw A + (B.val.filter (p∘lift (secondEmb a b))).card = _
  rw [wpart,rpart,size_tri (by omega)]
  split <;> omega

noncomputable def rightIndex {m : ℕ} (U : Tri (m+3)) : Fin (m+1) :=
  let t := Classical.choose (tip_exists (n:=m+3) (by omega) U)
  ⟨m+1-t.val,by have h := (Classical.choose_spec (tip_exists (n:=m+3) (by omega) U)).1;dsimp [t];omega⟩

theorem index_eq {a b : ℕ} (U : Tri (a+b+3)) :
    (rightIndex U).val=b ↔ Tip U (tip a b) := by
  let T := Classical.choose (tip_exists (n:=a+b+3) (by omega) U)
  have ht : Tip U T := Classical.choose_spec (tip_exists (n:=a+b+3) (by omega) U)
  change a+b+1-T.val=b ↔ _
  have hi := ht.2.1
  constructor
  · intro eq
    have id : T=tip a b := Fin.ext (by change T.val=a+1;omega)
    exact id ▸ ht
  · intro h
    have eq := congrArg Fin.val (tip_unique ht h)
    change T.val=a+1 at eq
    omega

noncomputable def piecesEquiv (a b : ℕ) : (Tri (a+2) × Tri (b+2)) ≃
    {U : Tri (a+b+3) // (rightIndex U).val=b} := (frame a b).equiv.trans
      (Equiv.subtypeEquivRight (fun U => (has_walls U).trans (index_eq U).symm))

theorem pieces_raw (a b : ℕ) (P : Tri (a+2) × Tri (b+2)) :
    raw ((piecesEquiv a b P).val)=raw P.1+b := joined_raw a b P.1 P.2

end AssocEnum.Root

end

section

/-! Enumeration of every fan shell in the native maximal-noncrossing-diagonal model. -/
open OMA.S_mo_511219 EarDistance AssocShell
namespace AssocEnum

private theorem fiber_equiv (m : ℕ) (s : Fin (m+1)) : ∃ e :
    (Tri (m+2-s.val) × Tri (s.val+2)) ≃ {U : Tri (m+3) // Root.rightIndex U=s},
    ∀P,raw (e P).val=raw P.1+s.val := by
  rcases s with ⟨b,lt⟩
  obtain ⟨a,rfl⟩ : ∃a,m=a+b := ⟨m-b,by omega⟩
  change ∃e : (Tri (a+b+2-b) × Tri (b+2)) ≃ {U : Tri (a+b+3) // Root.rightIndex U=⟨b,lt⟩},
    ∀P,raw (e P).val=raw P.1+b
  rw [show a+b+2-b=a+2 by omega]
  let eqv := (Root.piecesEquiv a b).trans (Equiv.subtypeEquivRight
    (q:=fun U : Tri (a+b+3) => Root.rightIndex U=⟨b,lt⟩) (fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩))
  exact ⟨eqv,Root.pieces_raw a b⟩

noncomputable def splitRoot (m : ℕ) : RootSplit m := by
  choose E mass using fiber_equiv m
  let e : Pieces m ≃ Tri (m+3) := (Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv Root.rightIndex)
  refine ⟨e.symm,?_⟩
  intro U
  obtain ⟨x,rfl⟩ := e.surjective U
  rw [e.symm_apply_apply]
  exact mass x.1 x.2

theorem fan_count (n k : ℕ) (hn : 2≤n) :
    (Set.ncard {U : Tri n | raw U=k}:ℤ)=F n k := fan_of_splits splitRoot hn k

theorem fan_integer (n : ℕ) (hn : 2≤n) (d : ℤ) :
    (Set.ncard {U : Tri n | (raw U:ℤ)=d}:ℤ) = if 0≤d then F n d.toNat else 0 := by
  cases d with
  | ofNat k => simpa using fan_count n k hn
  | negSucc k => simp

theorem triangulation_count (s : ℕ) : Nat.card (Tri (s+2))=catalan s :=
  polygon_card splitRoot s

end AssocEnum

end

section

open OMA.S_mo_511219
namespace AssocCuts

structure Cut (n : ℕ) where
  l : Fin n
  r : Fin n
  ordered : l.val < r.val

namespace Cut
variable {n : ℕ} (C : Cut n)

abbrev iSize := C.r.val-C.l.val+1
abbrev gap := C.r.val-C.l.val-1
abbrev oSize := n-C.gap

def inside : Fin C.iSize ↪o Fin n := OrderEmbedding.ofStrictMono
  (fun x => ⟨C.l.val+x.val,by have := x.isLt;have := C.r.isLt;have := C.ordered;dsimp [iSize] at *;omega⟩)
  (fun x y h => by change C.l.val+x.val < C.l.val+y.val;exact Nat.add_lt_add_left h _)

def outside : Fin C.oSize ↪o Fin n := OrderEmbedding.ofStrictMono
  (fun x => ⟨if x.val ≤ C.l.val then x.val else x.val+C.gap,by
    have := x.isLt; have := C.l.isLt; have := C.r.isLt;have := C.ordered
    dsimp [oSize,gap] at *;split_ifs <;> omega⟩)
  (fun x y h => by
    change (if x.val ≤ C.l.val then x.val else x.val+C.gap) < (if y.val ≤ C.l.val then y.val else y.val+C.gap)
    have xy : x.val < y.val:=h
    split_ifs <;> omega)

@[simp] theorem inside_val (x : Fin C.iSize) : (C.inside x).val=C.l.val+x.val := rfl
@[simp] theorem outside_val (x : Fin C.oSize) : (C.outside x).val=if x.val ≤ C.l.val then x.val else x.val+C.gap := rfl

theorem in_bounds (x : Fin C.iSize) : C.l.val ≤ (C.inside x).val ∧ (C.inside x).val ≤ C.r.val := by
  have := x.isLt;have := C.ordered;dsimp [iSize] at *;omega

theorem out_bounds (x : Fin C.oSize) : (C.outside x).val ≤ C.l.val ∨ C.r.val ≤ (C.outside x).val := by
  rw [outside_val];dsimp [gap];split_ifs <;> omega

theorem inside_of (x : Fin n) (lo : C.l.val ≤ x.val) (hi : x.val ≤ C.r.val) : ∃p,C.inside p=x := by
  let p : Fin C.iSize:=⟨x.val-C.l.val,by dsimp [iSize];omega⟩
  exact ⟨p,Fin.ext (by rw [inside_val];dsimp only [p];omega)⟩

theorem outside_of (x : Fin n) (side : x.val ≤ C.l.val ∨ C.r.val ≤ x.val) : ∃p,C.outside p=x := by
  have order:=C.ordered
  have xn:=x.isLt
  have rn:=C.r.isLt
  by_cases h : x.val ≤ C.l.val
  · let p : Fin C.oSize:=⟨x.val,by dsimp [oSize,gap];omega⟩
    exact ⟨p,Fin.ext (by rw [outside_val,if_pos h])⟩
  · let p : Fin C.oSize:=⟨x.val-C.gap,by dsimp [oSize,gap];omega⟩
    exact ⟨p,Fin.ext (by rw [outside_val];dsimp only [p,gap];split_ifs <;> omega)⟩

def chord : Diag n := (C.l,C.r)

noncomputable def walls : Finset (Diag n) := by
  classical
  exact ({C.chord}:Finset _).filter (IsDiag n)

theorem mem_walls (d : Diag n) : d∈C.walls ↔ d=C.chord ∧ IsDiag n d := by
  classical
  simp [walls]

theorem inside_ok (x : Diag C.iSize) :
    IsDiag C.iSize x ↔ IsDiag n (lift C.inside x) ∧ lift C.inside x ≠ C.chord := by
  rcases x with ⟨a,b⟩
  have ha:=a.isLt;have hb:=b.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt;have ho:=C.ordered
  simp only [IsDiag,lift_mk,chord,ne_eq,Prod.mk.injEq,Fin.ext_iff,inside_val,iSize] at *
  omega

theorem outside_ok (x : Diag C.oSize) :
    IsDiag C.oSize x ↔ IsDiag n (lift C.outside x) ∧ lift C.outside x ≠ C.chord := by
  rcases x with ⟨a,b⟩
  have ha:=a.isLt;have hb:=b.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt;have ho:=C.ordered
  simp only [IsDiag,lift_mk,chord,ne_eq,Prod.mk.injEq,Fin.ext_iff,outside_val,oSize,gap] at *
  split_ifs <;> omega

theorem inside_clear (x : Diag C.iSize) : ¬Crosses (lift C.inside x) C.chord := by
  rcases x with ⟨a,b⟩;have h1:=C.in_bounds a;have h2:=C.in_bounds b
  simp only [Crosses,lift_mk,chord,Fin.lt_def];omega

theorem outside_clear (x : Diag C.oSize) : ¬Crosses (lift C.outside x) C.chord := by
  rcases x with ⟨a,b⟩;have h1:=C.out_bounds a;have h2:=C.out_bounds b
  simp only [Crosses,lift_mk,chord,Fin.lt_def];omega

theorem apart (x : Diag C.iSize) (y : Diag C.oSize) :
    ¬Crosses (lift C.inside x) (lift C.outside y) := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have h1:=C.in_bounds a;have h2:=C.in_bounds b;have h3:=C.out_bounds c;have h4:=C.out_bounds d
  simp only [Crosses,lift_mk,Fin.lt_def];omega

theorem distinct (x : Diag C.iSize) (hx : IsDiag C.iSize x) (y : Diag C.oSize) :
    lift C.inside x≠lift C.outside y := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have h1:=C.in_bounds a;have h2:=C.in_bounds b;have h3:=C.out_bounds c;have h4:=C.out_bounds d
  have ok:=(C.inside_ok _).mp hx
  simp only [IsDiag,lift_mk,Prod.mk.injEq,Fin.ext_iff,chord,ne_eq] at ok ⊢
  omega

theorem classes (d : Diag n) (hd : IsDiag n d) (clear : ∀w∈C.walls,¬Crosses d w) :
    d∈C.walls ∨ (∃x,IsDiag C.iSize x ∧ lift C.inside x=d) ∨ (∃y,IsDiag C.oSize y ∧ lift C.outside y=d) := by
  by_cases same : d=C.chord
  · exact .inl ((C.mem_walls d).mpr ⟨same,hd⟩)
  have cross : ¬Crosses d C.chord := by
    intro h
    have hc : IsDiag n C.chord := by
      obtain ⟨u,v⟩:=d
      have hu:=u.isLt;have hv:=v.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt
      simp only [Crosses,chord,IsDiag,Fin.lt_def] at h ⊢
      omega
    exact clear _ ((C.mem_walls _).mpr ⟨rfl,hc⟩) h
  rcases d with ⟨p,q⟩
  by_cases inside : C.l.val ≤ p.val ∧ q.val ≤ C.r.val
  · have order : p.val+2 ≤ q.val:=hd.1
    obtain ⟨x,hx⟩:=C.inside_of p inside.1 (by omega)
    obtain ⟨y,hy⟩:=C.inside_of q (by omega) inside.2
    have e : lift C.inside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inl ⟨(x,y),(C.inside_ok _).mpr (e.symm ▸ ⟨hd,same⟩),e⟩)
  · have ord : p.val+2 ≤ q.val:=hd.1
    simp only [Crosses,chord,Fin.lt_def] at cross
    obtain ⟨x,hx⟩:=C.outside_of p (by omega)
    obtain ⟨y,hy⟩:=C.outside_of q (by omega)
    have e : lift C.outside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inr ⟨(x,y),(C.outside_ok _).mpr (e.symm ▸ ⟨hd,same⟩),e⟩)

noncomputable def frame : Frame n C.iSize C.oSize where
  left:=C.inside
  right:=C.outside
  walls:=C.walls
  walls_ok:=fun d h => ((C.mem_walls d).mp h).2
  walls_compat:=by
    intro a ha b hb
    rw [((C.mem_walls a).mp ha).1,((C.mem_walls b).mp hb).1]
    simp [Crosses,chord]
  left_ok:=fun x hx => ((C.inside_ok x).mp hx).1
  right_ok:=fun x hx => ((C.outside_ok x).mp hx).1
  left_clear:=fun x _ w hw => ((C.mem_walls w).mp hw).1.symm ▸ C.inside_clear x
  right_clear:=fun x _ w hw => ((C.mem_walls w).mp hw).1.symm ▸ C.outside_clear x
  separated:=fun x _ y _ => C.apart x y
  left_no_wall:=fun x hx hw => ((C.inside_ok x).mp hx).2 (((C.mem_walls _).mp hw).1)
  right_no_wall:=fun x hx hw => ((C.outside_ok x).mp hx).2 (((C.mem_walls _).mp hw).1)
  disjoint:=fun x hx y _ => C.distinct x hx y
  classes:=C.classes

end Cut
end AssocCuts

end

section

open OMA.S_mo_511219 EarDistance
namespace AssocCuts

structure Mark (n : ℕ) [NeZero n] where
  j : Fin n
  l : Fin n
  r : Fin n
  left_step : l.val+1=j.val
  right_step : j.val+1=r.val
  ok : IsDiag n (0,j)

namespace Mark
variable {n : ℕ} [NeZero n] (M : Mark n)

def ofDiag (j : Fin n) (ok : IsDiag n (0,j)) : Mark n where
  j:=j
  l:=⟨j.val-1,by have := j.isLt;omega⟩
  r:=⟨j.val+1,by have h:=ok.2;have := j.isLt;simp only [Fin.val_zero,true_and] at h;omega⟩
  left_step:=by change j.val-1+1=j.val;have h:=ok.1;simp only [Fin.val_zero] at h;omega
  right_step:=rfl
  ok:=ok

theorem lpos : 0<M.l.val := by
  have h:=M.ok.1;have s:=M.left_step
  simp only [Fin.val_zero] at h;omega

def L : Cut n := ⟨0,M.l,M.lpos⟩
def R : Cut n := ⟨0,M.r,by have h:=M.lpos;have e:=M.left_step;have f:=M.right_step;change 0 < M.r.val;omega⟩
def ear : Cut n := ⟨M.l,M.r,by have h:=M.left_step;have e:=M.right_step;omega⟩

theorem left_size : M.L.iSize=M.j.val := by
  change M.l.val-0+1=M.j.val;rw [Nat.sub_zero,M.left_step]
theorem right_size : M.R.oSize=n-M.j.val := by
  change n-(M.r.val-0-1)=n-M.j.val;rw [Nat.sub_zero,←M.right_step,Nat.add_sub_cancel]

noncomputable def spokes : Finset (Diag n) := by
  classical
  exact ({(0,M.l),(0,M.j),(0,M.r)}:Finset _).filter (IsDiag n)

theorem mem_spokes (d : Diag n) :
    d∈M.spokes ↔ (d=(0,M.l) ∨ d=(0,M.j) ∨ d=(0,M.r)) ∧ IsDiag n d := by
  classical
  simp [spokes]

theorem l_out (x : Fin M.L.iSize) : (M.L.inside x).val=x.val := by
  rw [Cut.inside_val];exact Nat.zero_add _
theorem r_out (x : Fin M.R.oSize) :
    (M.R.outside x).val=if x.val=0 then 0 else x.val+M.j.val := by
  have h:=M.right_step
  rw [Cut.outside_val]
  change (if x.val≤0 then x.val else x.val+(M.r.val-0-1))=_
  split_ifs <;> omega

theorem left_no_spoke (x : Diag M.L.iSize) (hx : IsDiag M.L.iSize x) : lift M.L.inside x∉M.spokes := by
  intro mem
  have q:=((M.L.inside_ok _).mp hx).2
  have b:=(M.L.in_bounds x.2).2
  have e:=M.left_step;have f:=M.right_step
  rcases (M.mem_spokes _).mp mem |>.1 with h|h|h
  · exact q h
  · have := congrArg (fun p:Diag n=>p.2.val) h;change (M.L.inside x.2).val=M.j.val at this;change _ ≤ M.l.val at b;omega
  · have := congrArg (fun p:Diag n=>p.2.val) h;change (M.L.inside x.2).val=M.r.val at this;change _ ≤ M.l.val at b;omega

theorem right_no_spoke (x : Diag M.R.oSize) (hx : IsDiag M.R.oSize x) : lift M.R.outside x∉M.spokes := by
  intro mem
  have q:=((M.R.outside_ok _).mp hx).2
  have b:=M.R.out_bounds x.2
  have e:=M.left_step;have f:=M.right_step;have l:=M.lpos
  change (M.R.outside x.2).val≤0 ∨ M.r.val≤(M.R.outside x.2).val at b
  rcases (M.mem_spokes _).mp mem |>.1 with h|h|h
  · have := congrArg (fun p:Diag n=>p.2.val) h;change (M.R.outside x.2).val=M.l.val at this;omega
  · have := congrArg (fun p:Diag n=>p.2.val) h;change (M.R.outside x.2).val=M.j.val at this;omega
  · exact q h

theorem zones (d : Diag n) (hd : IsDiag n d) (clear : ∀w∈M.spokes,¬Crosses d w) :
    d∈M.spokes ∨ (∃x,IsDiag M.L.iSize x ∧ lift M.L.inside x=d) ∨
      (∃y,IsDiag M.R.oSize y ∧ lift M.R.outside y=d) := by
  by_cases hit : d∈M.spokes
  · exact .inl hit
  have no (v : Fin n) (hv : v=M.l ∨ v=M.j ∨ v=M.r) : ¬Crosses d (0,v) := by
    intro c
    have ok : IsDiag n (0,v) := by
      rcases d with ⟨u,w⟩
      have :=w.isLt
      simp only [IsDiag,Crosses,Fin.val_zero,Fin.lt_def] at c ⊢
      omega
    have m : (0,v)∈M.spokes := by
      apply (M.mem_spokes _).mpr
      rcases hv with rfl|rfl|rfl <;> simp [ok]
    exact clear _ m c
  have neq (v : Fin n) (hv : v=M.l ∨ v=M.j ∨ v=M.r) : d≠(0,v) := by
    intro e;subst d
    apply hit
    rcases hv with rfl|rfl|rfl <;> simp [mem_spokes,hd]
  have sl:=no M.l (.inl rfl)
  have sj:=no M.j (.inr (.inl rfl))
  have sr:=no M.r (.inr (.inr rfl))
  have ni:=neq M.l (.inl rfl)
  have nj:=neq M.j (.inr (.inl rfl))
  have nr:=neq M.r (.inr (.inr rfl))
  rcases d with ⟨p,q⟩
  have ord : p.val+2 ≤ q.val :=hd.1
  have st:=M.left_step;have st':=M.right_step
  by_cases small : q.val ≤ M.l.val
  · obtain ⟨x,hx⟩:=M.L.inside_of p (Nat.zero_le _) (by change p.val≤M.l.val;omega)
    obtain ⟨y,hy⟩:=M.L.inside_of q (Nat.zero_le _) small
    have e : lift M.L.inside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inl ⟨(x,y),(M.L.inside_ok _).mpr (e.symm ▸ ⟨hd,ni⟩),e⟩)
  · have a : p.val=0 ∨ M.r.val ≤ p.val := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at sl sj sr
      omega
    have b : q.val=0 ∨ M.r.val ≤ q.val := by
      simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero,ne_eq] at nj
      omega
    obtain ⟨x,hx⟩:=M.R.outside_of p (by change p.val≤0 ∨ M.r.val≤p.val;omega)
    obtain ⟨y,hy⟩:=M.R.outside_of q (by change q.val≤0 ∨ M.r.val≤q.val;omega)
    have e : lift M.R.outside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inr ⟨(x,y),(M.R.outside_ok _).mpr (e.symm ▸ ⟨hd,nr⟩),e⟩)

end Mark
end AssocCuts

end

section

/-! Removing a degree-zero marked ear deletes one non-fan diagonal. -/
open OMA.S_mo_511219 EarDistance Finset AssocShell
namespace AssocCuts.Mark
variable {n : ℕ} [NeZero n] (M : Mark n)

private theorem ear_inside_size : M.ear.iSize=3 := by
  have := M.left_step
  have := M.right_step
  change M.r.val-M.l.val+1=3
  omega

private theorem ear_outside_size : M.ear.oSize=n-1 := by
  have := M.left_step
  have := M.right_step
  change n-(M.r.val-M.l.val-1)=n-1
  omega

private theorem no_inside_diag (x : Diag M.ear.iSize) : ¬ IsDiag M.ear.iSize x := by
  have h := M.ear_inside_size
  have hx := x.2.isLt
  unfold IsDiag
  omega

private def ear_triangle : Tri M.ear.iSize := ⟨∅,by
  refine ⟨by simp,by simp,?_⟩
  intro d hd
  exact (M.no_inside_diag d hd).elim⟩

private theorem ear_triangle_unique (A : Tri M.ear.iSize) : A=M.ear_triangle := by
  apply Subtype.ext
  exact eq_empty_iff_forall_notMem.mpr (fun d hd => M.no_inside_diag d (A.prop.1 d hd))

private theorem ear_walls : M.ear.walls={M.ear.chord} := by
  classical
  have valid : IsDiag n M.ear.chord := by
    have := M.lpos
    have := M.left_step
    have := M.right_step
    change M.l.val+2≤M.r.val ∧ ¬(M.l.val=0 ∧ M.r.val+1=n)
    omega
  ext d
  simp only [Cut.mem_walls,mem_singleton]
  exact ⟨And.left,fun e => ⟨e,e.symm ▸ valid⟩⟩

private theorem joined_raw (B : Tri M.ear.oSize) :
    raw (M.ear.frame.equiv (M.ear_triangle,B)).val=raw B+1 := by
  classical
  rw [Frame.raw_eq]
  change (M.ear.walls.filter (fun d => d.1.val ≠ 0)).card +
    ((∅ : Finset (Diag M.ear.iSize)).filter _).card + (B.val.filter (fun d => (M.ear.outside d.1).val≠0)).card = _
  rw [M.ear_walls]
  have nonzero : M.ear.chord.1.val ≠ 0 := M.lpos.ne'
  have f : (B.val.filter (fun d => (M.ear.outside d.1).val ≠ 0)) = B.val.filter (fun d => d.1.val≠0) := by
    apply filter_congr
    intro d _
    rw [Cut.outside_val]
    split_ifs <;> omega
  rw [f,Finset.filter_eq_self.mpr (by simpa only [Finset.mem_singleton,forall_eq] using nonzero : ∀ d ∈ ({M.ear.chord} : Finset (Diag n)),d.1.val ≠ 0)]
  simp only [card_singleton,filter_empty,card_empty,raw,Nat.add_comm]

private theorem walls_deg (U : Tri n) : M.ear.frame.walls⊆U.val ↔ deg M.j U=0 := by
  change M.ear.walls⊆U.val ↔ _
  rw [M.ear_walls,singleton_subset_iff]
  exact no_incident M.j M.l M.r M.left_step M.right_step M.ok U

private theorem shifted_fiber (d : ℤ) :
    Set.ncard {U : Tri n | deg M.j U=0 ∧ (raw U:ℤ)=d} =
    Set.ncard {B : Tri M.ear.oSize | (raw B:ℤ)+1=d} := by
  classical
  symm
  apply Set.ncard_congr (fun B _ => (M.ear.frame.equiv (M.ear_triangle,B)).val)
  · intro B hb
    refine ⟨(M.walls_deg _).mp (M.ear.frame.equiv (M.ear_triangle,B)).property,?_⟩
    change (raw B:ℤ)+1=d at hb
    rw [M.joined_raw]
    omega
  · intro B C _ _ eq
    have e := M.ear.frame.equiv.injective (Subtype.ext eq)
    exact congrArg Prod.snd e
  · intro U hu
    obtain ⟨z,h⟩ := M.ear.frame.equiv.surjective ⟨U,(M.walls_deg U).mpr hu.1⟩
    obtain ⟨A,B⟩ := z
    rw [M.ear_triangle_unique A] at h
    have e := congrArg Subtype.val h
    have eq := M.joined_raw B
    rw [e] at eq
    refine ⟨B,?_,e⟩
    change raw U=raw B+1 at eq
    have hd : (raw U:ℤ)=d := hu.2
    change (raw B:ℤ)+1=d
    omega

theorem ear_count (fan : ∀ (v k : ℕ), 2≤v → (Set.ncard {U : Tri v | raw U=k}:ℤ)=F v k)
    (d : ℤ) : (Set.ncard {U : Tri n | deg M.j U=0 ∧ (raw U:ℤ)=d}:ℤ) =
      if 1≤d then F (n-1) (d-1).toNat else 0 := by
  rw [M.shifted_fiber]
  by_cases hd : 1≤d
  · rw [if_pos hd]
    have ss : {B : Tri M.ear.oSize | (raw B:ℤ)+1=d} =
        {B : Tri M.ear.oSize | raw B=(d-1).toNat} := by ext; simp only [Set.mem_ofPred_eq];omega
    rw [ss,fan M.ear.oSize _ (by rw [M.ear_outside_size];have :=M.r.isLt;have :=M.lpos;have :=M.right_step;have :=M.left_step;omega),M.ear_outside_size]
  · have ss : {B : Tri M.ear.oSize | (raw B:ℤ)+1=d} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x
      change ¬(raw x:ℤ)+1=d
      omega
    simp [ss,hd]

end AssocCuts.Mark

end

section

open OMA.S_mo_511219 EarDistance
namespace AssocCuts.Mark
variable {n : ℕ} [NeZero n] (M : Mark n)

theorem left_clear (x : Diag M.L.iSize) {w : Diag n} (hw : w∈M.spokes) : ¬Crosses (lift M.L.inside x) w := by
  rcases x with ⟨a,b⟩
  have ha:=(M.L.in_bounds a).2;have hb:=(M.L.in_bounds b).2
  change _≤M.l.val at ha hb
  have s:=M.left_step;have t:=M.right_step
  rcases (M.mem_spokes _).mp hw |>.1 with rfl|rfl|rfl <;>
    simp only [lift_mk,Crosses,Fin.lt_def,Fin.val_zero] <;> omega

theorem right_clear (x : Diag M.R.oSize) {w : Diag n} (hw : w∈M.spokes) : ¬Crosses (lift M.R.outside x) w := by
  rcases x with ⟨a,b⟩
  have ha:=M.R.out_bounds a;have hb:=M.R.out_bounds b
  change (M.R.outside a).val≤0 ∨ M.r.val≤_ at ha
  change (M.R.outside b).val≤0 ∨ M.r.val≤_ at hb
  have s:=M.left_step;have t:=M.right_step
  rcases (M.mem_spokes _).mp hw |>.1 with rfl|rfl|rfl <;>
    simp only [lift_mk,Crosses,Fin.lt_def,Fin.val_zero] <;> omega

theorem pieces_apart (x : Diag M.L.iSize) (y : Diag M.R.oSize) :
    ¬Crosses (lift M.L.inside x) (lift M.R.outside y) := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have ha:=(M.L.in_bounds a).2;have hb:=(M.L.in_bounds b).2
  change _≤M.l.val at ha hb
  have hc:=M.R.out_bounds c;have hd:=M.R.out_bounds d
  change (M.R.outside c).val≤0 ∨ M.r.val≤_ at hc
  change (M.R.outside d).val≤0 ∨ M.r.val≤_ at hd
  have s:=M.left_step;have t:=M.right_step
  simp only [lift_mk,Crosses,Fin.lt_def];omega

theorem pieces_distinct (x : Diag M.L.iSize) (hx : IsDiag M.L.iSize x) (y : Diag M.R.oSize) :
    lift M.L.inside x ≠ lift M.R.outside y := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have hb:=(M.L.in_bounds b).2;change _≤M.l.val at hb
  have hd:=M.R.out_bounds d;change (M.R.outside d).val≤0 ∨ M.r.val≤_ at hd
  have s:=M.left_step;have t:=M.right_step
  have ord : (M.L.inside a).val+2 ≤ (M.L.inside b).val:=((M.L.inside_ok _).mp hx).1.1
  simp only [lift_mk,Prod.mk.injEq,Fin.ext_iff,ne_eq];omega

noncomputable def spokeFrame : Frame n M.L.iSize M.R.oSize where
  left:=M.L.inside
  right:=M.R.outside
  walls:=M.spokes
  walls_ok:=fun d h => ((M.mem_spokes d).mp h).2
  walls_compat:=by
    intro a ha b hb
    rcases (M.mem_spokes _).mp ha |>.1 with rfl|rfl|rfl <;>
      rcases (M.mem_spokes _).mp hb |>.1 with rfl|rfl|rfl <;> simp [Crosses]
  left_ok:=fun x hx => ((M.L.inside_ok x).mp hx).1
  right_ok:=fun x hx => ((M.R.outside_ok x).mp hx).1
  left_clear:=fun x _ _ hw => M.left_clear x hw
  right_clear:=fun x _ _ hw => M.right_clear x hw
  separated:=fun x _ y _ => M.pieces_apart x y
  left_no_wall:=M.left_no_spoke
  right_no_wall:=M.right_no_spoke
  disjoint:=fun x hx y _ => M.pieces_distinct x hx y
  classes:=M.zones

theorem raw_spokeFrame (A : Tri M.L.iSize) (B : Tri M.R.oSize) :
    raw (M.spokeFrame.equiv (A,B)).1=raw A+raw B := by
  classical
  have w0 : (M.spokes.filter (fun d => d.1.val ≠ 0))=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro d hd
    rcases (M.mem_spokes _).mp hd |>.1 with rfl|rfl|rfl <;> simp
  have zr (v : Fin M.R.oSize) : (M.R.outside v).val≠0 ↔ v.val≠0 := by
    rw [M.r_out];split_ifs <;> omega
  have id:=M.spokeFrame.raw_eq A B
  change raw _ = (M.spokes.filter (fun d => d.1.val≠0)).card+
    (A.val.filter (fun d => (M.L.inside d.1).val≠0)).card+
    (B.val.filter (fun d => (M.R.outside d.1).val≠0)).card at id
  simpa only [w0,Finset.card_empty,zero_add,M.l_out,zr,raw] using id

theorem one_spoke (T : Tri n) (h : deg M.j T=1) (sp : (0,M.j)∈T.val) {d : Diag n}
    (hd : d∈T.val) (incident : d.1=M.j ∨ d.2=M.j) : d=(0,M.j) := by
  classical
  let s:=T.val.filter (fun z => z.1=M.j ∨ z.2=M.j)
  have hs : s.card=1 := h
  obtain ⟨u,eq⟩:=Finset.card_eq_one.mp hs
  have hd' : d∈s := Finset.mem_filter.mpr ⟨hd,incident⟩
  have hsp : (0,M.j)∈s := Finset.mem_filter.mpr ⟨sp,Or.inr rfl⟩
  rw [eq,Finset.mem_singleton] at hd' hsp
  exact hd'.trans hsp.symm

theorem force_neighbor (T : Tri n) (h : deg M.j T=1) (sp : (0,M.j)∈T.val)
    (v : Fin n) (adj : v=M.l ∨ v=M.r) (ok : IsDiag n (0,v)) : (0,v)∈T.val := by
  by_contra absent
  obtain ⟨d,hd,c⟩:=T.prop.2.2 _ ok absent
  have sc:=T.prop.2.1 _ sp _ hd
  have l:=M.left_step;have r:=M.right_step
  rcases d with ⟨x,y⟩
  have incident : x=M.j ∨ y=M.j := by
    rcases adj with rfl|rfl <;>
      simp only [Crosses,Fin.lt_def,Fin.val_zero,Fin.ext_iff] at c sc ⊢ <;> omega
  have e:=M.one_spoke T h sp hd incident
  rw [e] at c
  simp [Crosses] at c

theorem characterized (T : Tri n) : M.spokes ⊆ T.val ↔ deg M.j T=1 ∧ (0,M.j)∈T.val := by
  classical
  constructor
  · intro holds
    have sp : (0,M.j)∈T.val := holds ((M.mem_spokes _).mpr ⟨.inr (.inl rfl),M.ok⟩)
    refine ⟨?_,sp⟩
    apply Finset.card_eq_one.mpr
    refine ⟨(0,M.j),?_⟩
    ext d
    constructor
    · intro mem
      obtain ⟨hd,inc⟩:=Finset.mem_filter.mp mem
      rcases M.zones d (T.prop.1 _ hd) (fun w hw => T.prop.2.1 _ hd _ (holds hw)) with wall|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
      · apply Finset.mem_singleton.mpr
        rcases (M.mem_spokes _).mp wall |>.1 with e|e|e
        · subst d
          have s:=M.left_step;have p:=M.lpos
          simp only [Fin.ext_iff,Fin.val_zero] at inc
          omega
        · exact e
        · subst d
          have s:=M.left_step;have t:=M.right_step;have p:=M.lpos
          simp only [Fin.ext_iff,Fin.val_zero] at inc
          omega
      · have a:=(M.L.in_bounds x.1).2;have b:=(M.L.in_bounds x.2).2
        change _≤M.l.val at a b
        have e:=M.left_step
        change M.L.inside x.1=M.j ∨ M.L.inside x.2=M.j at inc
        simp only [Fin.ext_iff] at inc
        omega
      · have a:=M.R.out_bounds y.1;have b:=M.R.out_bounds y.2
        change (M.R.outside y.1).val≤0 ∨ M.r.val≤_ at a
        change (M.R.outside y.2).val≤0 ∨ M.r.val≤_ at b
        change M.R.outside y.1=M.j ∨ M.R.outside y.2=M.j at inc
        simp only [Fin.ext_iff] at inc
        have e:=M.right_step;have l:=M.left_step;have p:=M.lpos
        omega
    · intro h;rw [Finset.mem_singleton] at h;subst d
      exact Finset.mem_filter.mpr ⟨sp,Or.inr rfl⟩
  · rintro ⟨h,sp⟩ d hd
    obtain ⟨e,ok⟩:=(M.mem_spokes _).mp hd
    rcases e with rfl|rfl|rfl
    · exact M.force_neighbor T h sp _ (.inl rfl) ok
    · exact sp
    · exact M.force_neighbor T h sp _ (.inr rfl) ok

end AssocCuts.Mark

end

section

open Classical Finset OMA.S_mo_511219 EarDistance AssocShell
namespace AssocMarked

private instance finiteTriRawProduct (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance

private def splitSum {α β : Type*} (f : α→ℕ) (g : β→ℕ) (k : ℕ) :
    {z : α×β // f z.1+g z.2=k} ≃ Σ i : Fin (k+1), {x : α // f x=i.val} × {y : β // g y=k-i.val} where
  toFun z := ⟨⟨f z.val.1,by have h:=z.prop;omega⟩,⟨z.val.1,rfl⟩,⟨z.val.2,by change g z.val.2=k-f z.val.1;have h:=z.prop;omega⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),by
    change f z.2.1.val+g z.2.2.val=k
    rw [z.2.1.prop,z.2.2.prop]
    have hi:=z.1.isLt;omega⟩
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨i,hi⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    change f x=i at hx
    subst i
    rfl

theorem raw_product (a b k : ℕ) (ha : 2≤a) (hb : 2≤b) :
    (Set.ncard {UV : Tri a × Tri b | raw UV.1+raw UV.2=k} : ℤ) =
      ∑ i∈Finset.range (k+1),F a i * F b (k-i) := by
  classical
  change (Nat.card {UV : Tri a × Tri b // raw UV.1+raw UV.2=k} : ℤ)=_
  rw [Nat.card_congr (splitSum (@raw a) (@raw b) k),Nat.card_sigma,Nat.cast_sum]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_prod,Nat.cast_mul]
  exact congrArg₂ (·*·) (AssocEnum.fan_count a i.val ha) (AssocEnum.fan_count b (k-i.val) hb)

theorem raw_product_integer (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (d : ℤ) :
    (Set.ncard {UV : Tri a × Tri b | ((raw UV.1 + raw UV.2 : ℕ) : ℤ)=d} : ℤ) =
      if 0≤d then ∑ i∈Finset.range (d.toNat+1),F a i * F b (d.toNat-i) else 0 := by
  cases d with
  | ofNat k =>
    have eq : {UV : Tri a × Tri b | ((raw UV.1+raw UV.2 : ℕ):ℤ)=Int.ofNat k} =
        {UV : Tri a × Tri b | raw UV.1+raw UV.2=k} := by
      ext UV
      exact Int.ofNat_inj
    rw [eq]
    simpa using raw_product a b k ha hb
  | negSucc k =>
    have eq : {UV : Tri a × Tri b | ((raw UV.1+raw UV.2 : ℕ):ℤ)=Int.negSucc k}=∅ := by
      ext UV
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      omega
    rw [eq]
    simp

end AssocMarked

end

section

open OMA.S_mo_511219 EarDistance AssocShell
namespace AssocCuts.Mark
variable {n : ℕ} [NeZero n] (M : Mark n)

theorem product_fiber (k : ℕ) :
    Set.ncard {uv : Tri M.L.iSize × Tri M.R.oSize | raw uv.1+raw uv.2=k} =
     Set.ncard {T : Tri n | deg M.j T=1 ∧ (0,M.j)∈T.val ∧ raw T=k} := by
  classical
  let e:=M.spokeFrame.equiv
  apply Set.ncard_congr (fun uv _ => (e uv).1)
  · intro uv hu
    have sc:= (M.characterized (e uv).1).mp (e uv).2
    refine ⟨sc.1,sc.2,?_⟩
    exact (M.raw_spokeFrame uv.1 uv.2).trans hu
  · intro uv xy _ _ eq
    exact e.injective (Subtype.ext eq)
  · intro T hT
    let y : {T : Tri n // M.spokeFrame.walls⊆T.val}:=⟨T,(M.characterized T).mpr ⟨hT.1,hT.2.1⟩⟩
    let x:=e.symm y
    have back : (e x).1=T:=congrArg Subtype.val (e.apply_symm_apply y)
    refine ⟨x,?_,back⟩
    change raw x.1+raw x.2=k
    rw [←M.raw_spokeFrame x.1 x.2]
    exact back ▸ hT.2.2

theorem spoke_count (d : ℤ) :
    (Set.ncard {T : Tri n | deg M.j T=1 ∧ (0,M.j)∈T.val ∧ (raw T:ℤ)=d}:ℤ) =
       if 0≤d then P n M.j.val d.toNat else 0 := by
  classical
  by_cases h : 0≤d
  · rw [if_pos h]
    have eq : {T : Tri n | deg M.j T=1 ∧ (0,M.j)∈T.val ∧ (raw T:ℤ)=d} =
      {T : Tri n | deg M.j T=1 ∧ (0,M.j)∈T.val ∧ raw T=d.toNat} := by
      ext T
      simp only [Set.mem_ofPred_eq]
      have iff : ((raw T:ℤ)=d) ↔ raw T=d.toNat := by omega
      rw [iff]
    rw [eq,←M.product_fiber]
    have hl : 2≤M.L.iSize := by rw [M.left_size];have h:=M.ok.1;simp only [Fin.val_zero] at h;omega
    have hr : 2≤M.R.oSize := by rw [M.right_size];have h:=M.r.isLt;have e:=M.right_step;omega
    have res:=AssocMarked.raw_product M.L.iSize M.R.oSize d.toNat hl hr
    calc
      _ = _ := res
      _ = P n M.j.val d.toNat := by unfold P;rw [M.left_size,M.right_size]
  · rw [if_neg h]
    have empty : {T : Tri n | deg M.j T=1 ∧ (0,M.j)∈T.val ∧ (raw T:ℤ)=d}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro T ht
      have eq : (raw T:ℤ)=d:=ht.2.2
      omega
    rw [empty,Set.ncard_empty,Nat.cast_zero]

end AssocCuts.Mark

end

section

open AssocShell OMA.S_mo_511219 EarDistance
namespace AssocEnumeration

theorem enumeration : OMA.R_mo_511219_R1.H2 := by
  apply AssocMarked.h2_of_profiles (fun hn k => AssocEnum.fan_count _ k (by omega))
  · intro n _ j hj d
    exact (AssocCuts.Mark.ofDiag j hj).ear_count (fun v k h => AssocEnum.fan_count v k h) d
  · intro n _ j hj d
    exact (AssocCuts.Mark.ofDiag j hj).spoke_count d

end AssocEnumeration

end

theorem OMA.solution : OMA.R_mo_511219_R1.H2 := by
  exact AssocEnumeration.enumeration
