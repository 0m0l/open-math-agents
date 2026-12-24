import OMAReductions.R_mo_210811_R1_H2_R1_H2_R1
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
namespace DirectedEar
universe u v
variable {V : Type u} {E : Type v} (tail head : E →  V)
inductive Walk : V →  V →  List E →  Prop where
  | nil (a : V) : Walk a a []
  | cons (e : E) {b : V} {es : List E} :
      Walk (head e) b es →  Walk (tail e) b (e::es)
def Reach (A : E →  Prop) (a b : V) : Prop :=
  ∃ es : List E, Walk tail head a b es ∧ ∀ e∈es, A e
theorem walk_append {a b c : V} {es fs : List E}
    (h : Walk tail head a b es) (h' : Walk tail head b c fs) :
    Walk tail head a c (es++fs) := by
  induction h with
  | nil => exact h'
  | cons e h ih => exact Walk.cons e (ih h')
theorem walk_split {a b : V} {es fs : List E}
    (h : Walk tail head a b (es++fs)) :
    ∃ c, Walk tail head a c es ∧ Walk tail head c b fs := by
  induction es generalizing a with
  | nil => exact ⟨a,Walk.nil _,h⟩
  | cons e es ih =>
    cases h with
    | cons e' h =>
      obtain ⟨c,hc,hb⟩ := ih h
      exact ⟨c,Walk.cons _ hc,hb⟩
theorem walk_first {a b : V} {e : E} {es : List E}
    (h : Walk tail head a b (e::es)) : a=tail e ∧ Walk tail head (head e) b es := by
  cases h
  exact ⟨rfl,‹_›⟩
theorem reach_trans (A : E →  Prop) {a b c : V}
    (h : Reach tail head A a b) (h' : Reach tail head A b c) :
    Reach tail head A a c := by
  obtain ⟨es,he,ha⟩ := h
  obtain ⟨fs,hf,hb⟩ := h'
  refine ⟨es++fs,walk_append tail head he hf,?_⟩
  intro e hem
  rcases List.mem_append.mp hem with hem|hem
  · exact ha e hem
  · exact hb e hem
theorem min_nat {P : Nat →  Prop} (h : ∃ n,P n) :
    ∃ n,P n ∧ ∀ m, P m →  n≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m,m< n ∧ P m
    · obtain ⟨m,hm,hp⟩ := hlt
      exact ih m hm hp
    · refine ⟨n,hn,?_⟩
      intro m hm
      apply Nat.le_of_not_gt
      intro hh
      exact hlt ⟨m,by omega,hm⟩
theorem walk_closed {C : V→ Prop} {a b : V} {es : List E}
    (h : Walk tail head a b es)
    (hC : ∀ e∈es, C (tail e) →  C (head e)) (ha : C a) : C b := by
  induction h with
  | nil => exact ha
  | cons e h ih =>
    exact ih (fun e' he' => hC e' (List.mem_cons_of_mem _ he'))
      (hC e (List.mem_cons_self ..) ha)
theorem exit_edge (C : V→ Prop) {a b : V} {es : List E}
    (h : Walk tail head a b es) (ha : C a) (hb : ¬C b) :
    ∃ e∈es, C (tail e) ∧ ¬C (head e) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hb
  apply walk_closed tail head h _ ha
  intro e he ht
  apply Classical.byContradiction
  intro hh
  exact hn ⟨e,he,ht,hh⟩
def Return (C : V→ Prop) (A : E→ Prop) (a : V) (es : List E) : Prop :=
  ∃ b, C b ∧ Walk tail head a b es ∧ ∀ e∈es, A e
theorem min_return (C : V→ Prop) (A : E→ Prop) (a : V)
    (h : ∃ es,Return tail head C A a es) :
    ∃ es, Return tail head C A a es ∧
      ∀ fs,Return tail head C A a fs →  es.length≤ fs.length := by
  obtain ⟨es,he⟩ := h
  obtain ⟨n,⟨fs,hf,hn⟩,hmin⟩ :=
    min_nat (P:=fun n => ∃ fs,Return tail head C A a fs ∧ fs.length=n) ⟨es.length,es,he,rfl⟩
  refine ⟨fs,hf,?_⟩
  intro gs hg
  rw [hn]
  exact hmin gs.length ⟨gs,hg,rfl⟩
theorem min_return_shape (C : V→ Prop) (A : E→ Prop) {a : V} {es : List E}
    (h : Return tail head C A a es)
    (hmin : ∀ fs,Return tail head C A a fs →  es.length≤ fs.length) :
    (∀ e∈es, ¬C (tail e)) ∧ (es.map tail).Nodup := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨b,hb,hw,ha⟩ := h
    obtain ⟨he,htail⟩ := walk_first tail head hw
    subst a
    have hno : ¬C (tail e) := by
      intro hc
      have hh := hmin [] ⟨tail e,hc,Walk.nil _,by simp⟩
      simp at hh
    have hr : Return tail head C A (head e) es :=
      ⟨b,hb,htail,fun f hf => ha f (List.mem_cons_of_mem _ hf)⟩
    have hmin' : ∀ fs, Return tail head C A (head e) fs →  es.length≤ fs.length := by
      intro fs hfs
      obtain ⟨b',hb',hw',ha'⟩ := hfs
      have hh := hmin (e::fs) ⟨b',hb',Walk.cons _ hw',by
        intro f hf
        rcases List.mem_cons.mp hf with hfe|hf
        · subst f
          exact ha _ (by simp)
        · exact ha' f hf⟩
      simpa using hh
    obtain ⟨hnot,hnodup⟩ := ih hr hmin'
    constructor
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact hno
      · exact hnot f hf
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,hnodup⟩
      intro hmem
      obtain ⟨f,hf,heq⟩ := List.mem_map.mp hmem
      obtain ⟨pre,post,hp⟩ := List.append_of_mem hf
      rw [hp] at htail
      obtain ⟨c,_,hw'⟩ := walk_split tail head htail
      obtain ⟨hc,_⟩ := walk_first tail head hw'
      have he : c=tail e := hc.trans heq
      rw [he] at hw'
      have hret : Return tail head C A (tail e) (f::post) :=
        ⟨b,hb,hw',fun g hg => ha g (List.mem_cons_of_mem _ (hp ▸ List.mem_append.mpr (Or.inr hg)))⟩
      have hh := hmin _ hret
      simp [hp] at hh
      omega
theorem walk_vertex_chain {a b : V} {es : List E}
    (h : Walk tail head a b es) :
    a :: es.map head = es.map tail ++ [b] := by
  induction h with
  | nil => rfl
  | cons e h ih => simp [ih]
theorem reach_refl (A : E→ Prop) (a : V) : Reach tail head A a a :=
  ⟨[],Walk.nil _,by simp⟩
theorem reach_mono {A B : E→ Prop} (hAB : ∀ e,A e→ B e)
    {a b : V} (h : Reach tail head A a b) : Reach tail head B a b := by
  obtain ⟨es,hw,ha⟩ := h
  exact ⟨es,hw,fun e he => hAB e (ha e he)⟩
theorem walk_reach_at {A : E→ Prop} {a b : V} {es : List E}
    (hw : Walk tail head a b es) (ha : ∀ e∈es,A e)
    {f : E} (hf : f∈es) :
    Reach tail head A a (tail f) ∧ Reach tail head A (head f) b := by
  obtain ⟨pre,post,hp⟩ := List.append_of_mem hf
  rw [hp] at hw
  obtain ⟨c,hpre,hpost⟩ := walk_split tail head hw
  obtain ⟨hc,hpost'⟩ := walk_first tail head hpost
  subst c
  exact ⟨⟨pre,hpre,fun e he => ha _ (hp ▸ List.mem_append.mpr (Or.inl he))⟩,
    ⟨post,hpost',fun e he => ha _ (hp ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ he)))⟩⟩
theorem reach_edge (A : E→ Prop) (e : E) (ha : A e) :
    Reach tail head A (tail e) (head e) :=
  ⟨[e],Walk.cons _ (Walk.nil _),by intro f hf; simp at hf; exact hf ▸ ha⟩
def StrongOn (A : E→ Prop) (C : V→ Prop) : Prop :=
  ∀ a b, C a →  C b →  Reach tail head (fun e => A e ∧ C (tail e) ∧ C (head e)) a b
def Strong (A : E→ Prop) : Prop := ∀ a b, Reach tail head A a b
def MinimalStrong (A : E→ Prop) : Prop :=
  Strong tail head A ∧ ∀ B : E→ Prop,
    (∀ e,B e→ A e) →  Strong tail head B →  ∀ e,A e→ B e
noncomputable def count (U : List V) (C : V→ Prop) : Nat :=
  (U.filter (fun a => @decide (C a) (Classical.propDecidable _))).length
theorem count_max (U : List V) (C : V→ Prop) : count U C ≤  U.length := by
  unfold count
  exact List.length_filter_le _ _
theorem count_mono (U : List V)
    {C D : V→ Prop} (hCD : ∀ a,C a→  D a) :
    count U C ≤  count U D := by
  classical
  unfold count
  induction U with
  | nil => simp
  | cons x U ih =>
    by_cases hx : C x
    · have hx' := hCD x hx
      simp [hx,hx',ih]
    · by_cases hx' : D x  <;> simp [hx,hx']  <;> omega
theorem count_strict (U : List V) {C D : V→ Prop} (hCD : ∀ a,C a→  D a)
    (a : V) (hm : a∈U) (ha : ¬C a) (ha' : D a) :
    count U C <  count U D := by
  classical
  unfold count at *
  induction U with
  | nil => simp at hm
  | cons x U ih =>
    have hmono := count_mono U hCD
    unfold count at hmono
    rcases List.mem_cons.mp hm with he|he
    · subst x
      simp [ha,ha']
      omega
    · have hlt := ih he
      by_cases hx : C x
      · have hx' := hCD x hx
        simp [hx,hx']
        omega
      · by_cases hx' : D x  <;> simp [hx,hx']  <;> omega
theorem strongOn_singleton (A : E→ Prop) (r : V) :
    StrongOn tail head A (fun v => v=r) := by
  intro a b ha hb
  subst a
  subst b
  exact reach_refl tail head _ _
theorem maximal_proper (U : List V) (r z : V) (hrz : z≠r) (A : E→ Prop) :
    ∃ C : V→ Prop, C r ∧ (∃ z,¬C z) ∧ StrongOn tail head A C ∧
      ∀ D : V→ Prop, D r →  (∃ z,¬D z) →  StrongOn tail head A D →  count U D≤ count U C := by
  let P := fun n : Nat => ∃ C : V→ Prop, C r ∧ (∃ z,¬C z) ∧
    StrongOn tail head A C ∧ U.length-count U C=n
  have hex : ∃ n,P n := ⟨_,fun v => v=r,rfl,⟨z,hrz⟩,strongOn_singleton tail head A r,rfl⟩
  obtain ⟨n,⟨C,hr,hproper,hstrong,hn⟩,hm⟩ := min_nat hex
  refine ⟨C,hr,hproper,hstrong,?_⟩
  intro D hDr hDp hDs
  have h := hm _ ⟨D,hDr,hDp,hDs,rfl⟩
  have h1 := count_max U C
  have h2 := count_max U D
  omega
theorem unique_map {α : Type v} {β : Type u} (f : α→ β) {xs : List α} (hn : (xs.map f).Nodup)
    {a b : α} (ha : a∈xs) (hb : b∈xs) (he : f a=f b) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with hax|ha
    · subst a
      rcases List.mem_cons.mp hb with hbx|hb
      · exact hbx.symm
      · exact False.elim (hn.1 (List.mem_map.mpr ⟨b,hb,he.symm⟩))
    · rcases List.mem_cons.mp hb with hbx|hb
      · subst b
        exact False.elim (hn.1 (List.mem_map.mpr ⟨a,ha,he⟩))
      · exact ih hn.2 ha hb
theorem ear_extension (A : E→ Prop) (C : V→ Prop) (r a b : V)
    (hr : C r) (ha : C a) (hb : C b)
    (hstrong : StrongOn tail head A C)
    (ps : List E) (hw : Walk tail head a b ps) (hall : ∀ f∈ps,A f) :
    let D := fun v => C v ∨ v∈ps.map tail ∨ v∈ps.map head
    let B := fun f => (A f ∧ C (tail f) ∧ C (head f)) ∨ f∈ps
    (∀ v,D v →  Reach tail head B r v ∧ Reach tail head B v r) ∧
    (∀ f,B f →  A f ∧ D (tail f) ∧ D (head f)) := by
  dsimp
  let B : E→ Prop := fun f => (A f ∧ C (tail f) ∧ C (head f)) ∨ f∈ps
  have hlift : ∀ u v, C u →  C v →  Reach tail head B u v :=
    fun u v hu hv => reach_mono tail head (fun _ h => Or.inl h) (hstrong u v hu hv)
  have hpath : ∀ f∈ps,B f := fun f hf => Or.inr hf
  constructor
  · intro v hv
    rcases hv with hv|hv|hv
    · exact ⟨hlift r v hr hv,hlift v r hv hr⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hp,hq⟩ := walk_reach_at tail head hw hpath hf
      have hstep := reach_edge tail head B f (hpath f hf)
      exact ⟨reach_trans tail head B (hlift r a hr ha) hp,
        reach_trans tail head B hstep (reach_trans tail head B hq (hlift b r hb hr))⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hp,hq⟩ := walk_reach_at tail head hw hpath hf
      have hstep := reach_edge tail head B f (hpath f hf)
      exact ⟨reach_trans tail head B (reach_trans tail head B (hlift r a hr ha) hp) hstep,
        reach_trans tail head B hq (hlift b r hb hr)⟩
  · intro f hf
    rcases hf with hf|hf
    · exact ⟨hf.1,Or.inl hf.2.1,Or.inl hf.2.2⟩
    · exact ⟨hall f hf,Or.inr (Or.inl (List.mem_map.mpr ⟨f,hf,rfl⟩)),
         Or.inr (Or.inr (List.mem_map.mpr ⟨f,hf,rfl⟩))⟩
theorem one_linear (U : List V) (hU : ∀ v : V,v∈U)
    (r z : V) (hrz : z≠r) (A : E→ Prop) (hA : MinimalStrong tail head A) :
    ∃ x : V, x≠r ∧ ∃ eIn eOut : E,
      A eIn ∧ A eOut ∧ head eIn=x ∧ tail eOut=x ∧
      (∀ f, A f →  head f=x →  f=eIn) ∧
      (∀ f, A f →  tail f=x →  f=eOut) := by
  classical
  obtain ⟨C,hr,⟨w,hw⟩,hstrong,hmax⟩ := maximal_proper tail head U r z hrz A
  obtain ⟨es,hes,ha⟩ := hA.1 r w
  obtain ⟨e,he,heC,hneC⟩ := exit_edge tail head C hes hr hw
  have heA := ha e he
  obtain ⟨fs,hfs,hall⟩ := hA.1 (head e) r
  obtain ⟨fs,hret,hmin⟩ := min_return tail head C A (head e) ⟨fs,r,hr,hfs,hall⟩
  obtain ⟨houtside,hnodup⟩ := min_return_shape tail head C A hret hmin
  obtain ⟨b,hb,hfw,hfa⟩ := hret
  let ps := e::fs
  have hpw : Walk tail head (tail e) b ps := Walk.cons e hfw
  have hpa : ∀ f∈ps,A f := by
    intro f hf
    rcases List.mem_cons.mp hf with hf|hf
    · subst f; exact heA
    · exact hfa f hf
  let D := fun v => C v ∨ v∈ps.map tail ∨ v∈ps.map head
  let B := fun f => (A f ∧ C (tail f) ∧ C (head f)) ∨ f∈ps
  have hD : D (head e) := Or.inr (Or.inr (List.mem_map.mpr ⟨e,by simp [ps],rfl⟩))
  obtain ⟨hreach,hsub⟩ := ear_extension tail head A C r (tail e) b hr heC hb hstrong ps hpw hpa
  have hsD : StrongOn tail head A D := by
    intro u v hu hv
    exact reach_mono tail head hsub (reach_trans tail head B (hreach u hu).2 (hreach v hv).1)
  have hDall : ∀ v,D v := by
    intro v
    apply Classical.byContradiction
    intro hv
    have hlo := count_strict U (fun a ha => (Or.inl ha : D a)) (head e) (hU _) hneC hD
    have hhi := hmax D (Or.inl hr) ⟨v,hv⟩ hsD
    change count U C <  count U D at hlo
    omega
  have hBs : Strong tail head B :=
    fun u v => reach_trans tail head B (hreach u (hDall u)).2 (hreach v (hDall v)).1
  have hBA : ∀ f,A f→ B f :=
    hA.2 B (fun f hf => (hsub f hf).1) hBs
  have hin : (ps.map head).Nodup := by
    have hwchain := walk_vertex_chain tail head hpw
    have heq : ps.map head = fs.map tail ++ [b] := by
      apply (List.cons.inj (show tail e :: ps.map head = tail e :: (fs.map tail ++ [b]) from hwchain)).2
    rw [heq,List.nodup_append]
    refine ⟨hnodup,by simp,?_⟩
    intro y hy v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    have hvb : v=b := by simpa using hv
    subst v
    intro heq
    exact houtside f hf (heq.symm ▸ hb)
  have hout : ∃ f∈fs, tail f=head e := by
    cases fs with
    | nil =>
      have heq := walk_vertex_chain tail head hfw
      simp at heq
      exact False.elim (hneC (heq.symm ▸ hb))
    | cons f fs =>
      exact ⟨f,by simp,(walk_first tail head hfw).1.symm⟩
  obtain ⟨f,hf,hft⟩ := hout
  refine ⟨head e,fun h => hneC (h.symm ▸ hr),e,f,heA,hfa f hf,rfl,hft,?_,?_⟩
  · intro g hg hgh
    have hgmem : g∈ps := by
      rcases hBA g hg with h|h
      · exact False.elim (hneC (hgh ▸ h.2.2))
      · exact h
    exact unique_map head hin hgmem (by simp [ps]) hgh
  · intro g hg hgt
    have hgmem : g∈ps := by
      rcases hBA g hg with h|h
      · exact False.elim (hneC (hgt ▸ h.2.1))
      · exact h
    have hgfs : g∈fs := by
      rcases List.mem_cons.mp hgmem with h|h
      · subst g
        exact False.elim (hneC (hgt ▸ heC))
      · exact h
    exact unique_map tail hnodup hgfs hf (hgt.trans hft.symm)
universe w
open Classical
noncomputable def ind (P : Prop) : Int := if P then 1 else 0
noncomputable def revTail (P : List E) (e : E) : V :=
  if e∈P then head e else tail e
noncomputable def revHead (P : List E) (e : E) : V :=
  if e∈P then tail e else head e
noncomputable def enter (S : V→ Prop) (e : E) : Int :=
  ind (¬ S (tail e) ∧ S (head e))
noncomputable def leave (S : V→ Prop) (e : E) : Int :=
  ind (S (tail e) ∧ ¬S (head e))
noncomputable def sumI {α : Type w} (l : List α) (f : α→ Int) : Int :=
  (l.map f).sum
theorem ind_nonneg (P : Prop) : 0≤  ind P := by
  classical
  by_cases h : P  <;> simp [ind,h]
theorem enter_diff (S : V→ Prop) (e : E) :
    leave tail head S e - enter tail head S e = ind (S (tail e)) - ind (S (head e)) := by
  classical
  by_cases h1 : S (tail e)  <;> by_cases h2 : S (head e)  <;> simp [enter,leave,ind,h1,h2]
theorem walk_telescopes (S : V→ Prop) {a b : V} {P : List E}
    (h : Walk tail head a b P) :
    sumI P (fun e => ind (S (tail e)) - ind (S (head e))) =
    ind (S a) - ind (S b) := by
  induction h with
  | nil => simp [sumI]
  | cons e h ih =>
    simp only [sumI,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem sumI_congr {α : Type w} {l : List α} {f g : α→ Int}
    (h : ∀ a∈l,f a=g a) : sumI l f = sumI l g := by
  unfold sumI
  rw [(List.map_inj_left).mpr h]
theorem sumI_add {α : Type w} (l : List α) (f g : α→ Int) :
    sumI l (fun a => f a+g a) = sumI l f + sumI l g := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
    simp only [sumI,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem sumI_sub {α : Type w} (l : List α) (f g : α→ Int) :
    sumI l (fun a => f a-g a) = sumI l f - sumI l g := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
    simp only [sumI,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem sumI_perm {α : Type w} {l m : List α} (h : l.Perm m) (f : α→ Int) :
    sumI l f = sumI m f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [sumI] at ih ⊢; omega
  | swap a b l => simp [sumI]; omega
  | trans h h' ih ih' => exact ih.trans ih'
theorem sumI_nonneg {α : Type w} (l : List α) (f : α→ Int)
    (hf : ∀ a∈l,0≤ f a) : 0≤ sumI l f := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
    have hh := ih (fun v hv => hf v (List.mem_cons_of_mem _ hv))
    have ha := hf a (by simp)
    simp only [sumI,List.map_cons,List.sum_cons] at hh ⊢
    omega
theorem sumI_subset_filter {α : Type w} (U P : List α)
    (hU : U.Nodup) (hP : P.Nodup) (hsub : ∀ e∈P,e∈U) (f : α→ Int) :
    sumI U (fun e => if e∈P then f e else 0) = sumI P f := by
  classical
  induction P generalizing U with
  | nil =>
    induction U with
    | nil => rfl
    | cons a U ih => simp [sumI] at ih ⊢  <;> exact ih (List.nodup_cons.mp hU).2
  | cons e P ih =>
    obtain ⟨pre,post,hUeq⟩ := List.append_of_mem (hsub e (by simp))
    let R := pre++post
    have hp : U.Perm (e::R) := hUeq ▸ List.perm_middle
    have hnr := List.nodup_cons.mp (hp.nodup_iff.mp hU)
    have hP' := List.nodup_cons.mp hP
    have hsub' : ∀ a∈P,a∈R := by
      intro a ha
      rcases List.mem_cons.mp (hp.mem_iff.mp (hsub a (List.mem_cons_of_mem _ ha))) with he|he
      · subst a
        exact False.elim (hP'.1 ha)
      · exact he
    have hrec := ih R hnr.2 hP'.2 hsub'
    rw [sumI_perm hp]
    simp only [sumI,List.map_cons,List.sum_cons]
    simp only [List.mem_cons_self,if_true]
    have heq : (R.map (fun a => if a∈e::P then f a else 0)).sum =
        (R.map (fun a => if a∈P then f a else 0)).sum := by
      congr 1
      apply List.map_inj_left.mpr
      intro a ha
      have hne : a≠e := fun he => hnr.1 (he ▸ ha)
      simp [hne]
    rw [heq]
    change (R.map (fun a => if a∈P then f a else 0)).sum = (P.map f).sum at hrec
    rw [hrec]
theorem nodup_of_map {α : Type v} {β : Type u} {f : α→ β} {P : List α}
    (h : (P.map f).Nodup) : P.Nodup := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun he => h.1 (List.mem_map.mpr ⟨e,he,rfl⟩),ih h.2⟩
theorem reverse_incoming (U P : List E)
    (hU : U.Nodup) (hP : P.Nodup) (hsub : ∀ e∈P,e∈U)
    {a b : V} (hw : Walk tail head a b P) (S : V→ Prop) :
    sumI U (enter (revTail tail head P) (revHead tail head P) S) =
    sumI U (enter tail head S) + ind (S a) - ind (S b) := by
  classical
  have hdelta : ∀ e∈U,
    enter (revTail tail head P) (revHead tail head P) S e - enter tail head S e =
    if e∈P then ind (S (tail e)) - ind (S (head e)) else 0 := by
    intro e he
    by_cases hh : e∈P
    · simp only [hh,if_true,enter,revTail,revHead]
      simpa [enter,leave,And.comm] using enter_diff tail head S e
    · simp [enter,revTail,revHead,hh]
  have h := sumI_congr hdelta
  rw [sumI_sub] at h
  rw [sumI_subset_filter U P hU hP hsub] at h
  rw [walk_telescopes tail head S hw] at h
  omega
theorem reverse_outdegree (U P : List E)
    (hU : U.Nodup) (hP : P.Nodup) (hsub : ∀ e∈P,e∈U)
    {a b : V} (hw : Walk tail head a b P) (v : V) :
    sumI U (fun e => ind (revTail tail head P e=v)) =
    sumI U (fun e => ind (tail e=v)) + ind (b=v) - ind (a=v) := by
  classical
  have hdelta : ∀ e∈U,
    ind (tail e=v) - ind (revTail tail head P e=v) =
    if e∈P then ind (tail e=v) - ind (head e=v) else 0 := by
    intro e he
    by_cases hh : e∈P  <;> simp [revTail,hh]
  have h := sumI_congr hdelta
  rw [sumI_sub] at h
  rw [sumI_subset_filter U P hU hP hsub] at h
  have htel := walk_telescopes tail head (fun x => x=v) hw
  change sumI P (fun e => ind (tail e=v)-ind (head e=v)) = _ at htel
  rw [htel] at h
  omega
theorem sumI_le {α : Type w} (U : List α) (f g : α→ Int)
    (hle : ∀ a∈U,f a≤ g a) : sumI U f≤ sumI U g := by
  have h := sumI_nonneg U (fun a => g a-f a) (fun a ha => Int.sub_nonneg.mpr (hle a ha))
  rw [sumI_sub] at h
  omega
theorem sumI_strict {α : Type w} (U : List α) (f g : α→ Int)
    (hle : ∀ a∈U,f a≤ g a) (a : α) (ha : a∈U) (hlt : f a< g a) :
    sumI U f< sumI U g := by
  obtain ⟨pre,post,hp⟩ := List.append_of_mem ha
  have h1 := sumI_le pre f g (fun b hb => hle b (hp ▸ List.mem_append.mpr (Or.inl hb)))
  have h2 := sumI_le post f g (fun b hb => hle b (hp ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hb))))
  simp only [sumI,hp,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
  omega
theorem sumI_zero {α : Type w} (U : List α) : sumI U (fun _ => 0)=0 := by
  induction U with
  | nil => rfl
  | cons a U ih => simp [sumI] at ih ⊢  <;> exact ih
theorem incoming_pos (U : List E) (S : V→ Prop)
    (hs : ∃ a,S a) (ht : ∃ b,¬S b)
    (h : Strong tail head (fun e => e∈U)) :
    1≤ sumI U (enter tail head S) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  obtain ⟨P,hw,hsub⟩ := h b a
  obtain ⟨e,he,he1,he2⟩ := exit_edge tail head (fun v => ¬S v) hw hb (by simp [ha])
  have he2' : S (head e) := Classical.byContradiction he2
  have heval : enter tail head S e=1 := by simp [enter,ind,he1,he2']
  have hlt := sumI_strict U (fun _ => 0) (enter tail head S)
    (fun f _ => ind_nonneg _) e (hsub e he) (by omega)
  have hz := sumI_zero U
  omega
theorem nonstrong_cut (U : List E) (h : ¬Strong tail head (fun e => e∈U)) :
    ∃ S : V→ Prop, (∃ a,S a) ∧ (∃ b,¬S b) ∧ sumI U (enter tail head S)=0 := by
  have hbad : ∃ a b, ¬Reach tail head (fun e => e∈U) a b := by
    apply Classical.byContradiction
    intro hbad
    apply h
    intro a b
    exact Classical.byContradiction (fun hab => hbad ⟨a,b,hab⟩)
  obtain ⟨a,b,hab⟩ := hbad
  let S : V→ Prop := fun v => ¬Reach tail head (fun e => e∈U) a v
  refine ⟨S,⟨b,hab⟩,⟨a,fun h => h (reach_refl tail head _ _)⟩,?_⟩
  have hz : ∀ e∈U,enter tail head S e=0 := by
    intro e he
    have hn : ¬(¬S (tail e) ∧ S (head e)) := by
      intro hp
      have hreach : Reach tail head (fun e => e∈U) a (tail e) := Classical.byContradiction hp.1
      exact hp.2 (reach_trans tail head _ hreach (reach_edge tail head _ e he))
    simp [enter,ind,hn]
  rw [sumI_congr hz]
  exact sumI_zero U
noncomputable def outdegree (U : List E) (v : V) : Int :=
  sumI U (fun e => ind (tail e=v))
noncomputable def surplus (U : List E) (cap : V→ Nat) (v : V) : Int :=
  max (outdegree tail U v - cap v) 0
noncomputable def totalSurplus (U : List E) (L : List V) (cap : V→ Nat) : Int :=
  sumI L (surplus tail U cap)
theorem reverse_surplus_improves (U P : List E) (L : List V) (cap : V→ Nat)
    (hU : U.Nodup) (hP : P.Nodup) (hsub : ∀ e∈P,e∈U)
    {a b : V} (hab : a≠b) (haL : a∈L)
    (hw : Walk tail head a b P)
    (ha : outdegree tail U a > cap a)
    (hb : outdegree tail U b <  cap b) :
    totalSurplus (revTail tail head P) U L cap <  totalSurplus tail U L cap := by
  have hdeg : ∀ v, outdegree (revTail tail head P) U v =
      outdegree tail U v + ind (b=v) - ind (a=v) :=
    reverse_outdegree tail head U P hU hP hsub hw
  apply sumI_strict L
  · intro v hv
    have h := hdeg v
    by_cases hva : a=v
    · subst v
      simp [ind,hab.symm] at h
      unfold surplus
      omega
    · by_cases hvb : b=v
      · subst v
        simp [ind,hab] at h
        unfold surplus
        omega
      · simp [ind,hva,hvb] at h
        unfold surplus
        rw [h]  <;> exact Int.le_refl _
  · exact haL
  · have h := hdeg a
    simp [ind,hab.symm] at h
    unfold surplus
    omega
theorem bad_cut_for_slack (U : List E) (L : List V) (cap : V→ Nat)
    (hU : U.Nodup) (hstrong : Strong tail head (fun e => e∈U))
    (a b : V) (hab : a≠b) (haL : a∈L)
    (ha : outdegree tail U a > cap a) (hb : outdegree tail U b <  cap b)
    (hmin : ∀ P : List E, Strong (revTail tail head P) (revHead tail head P) (fun e => e∈U) → 
      totalSurplus tail U L cap ≤  totalSurplus (revTail tail head P) U L cap) :
    ∃ S : V→ Prop, S b ∧ ¬S a ∧ sumI U (enter tail head S)=1 := by
  obtain ⟨P,hw,hsub⟩ := hstrong a b
  obtain ⟨P,hret,hminP⟩ := min_return tail head (fun v => v=b) (fun e => e∈U) a
    ⟨P,b,rfl,hw,hsub⟩
  have hP := nodup_of_map (min_return_shape tail head (fun v => v=b) (fun e => e∈U) hret hminP).2
  obtain ⟨z,hz,hw,hsub⟩ := hret
  subst z
  have hbetter := reverse_surplus_improves tail head U P L cap hU hP hsub hab haL hw ha hb
  have hn : ¬ Strong (revTail tail head P) (revHead tail head P) (fun e => e∈U) :=
    fun h => (Int.not_le.mpr hbetter) (hmin P h)
  obtain ⟨S,hs,ht,hzero⟩ := nonstrong_cut (revTail tail head P) (revHead tail head P) U hn
  have hpos := incoming_pos tail head U S hs ht hstrong
  have hrev := reverse_incoming tail head U P hU hP hsub hw S
  rw [hzero] at hrev
  refine ⟨S,?_,?_,?_⟩
  · by_cases h1 : S a  <;> by_cases h2 : S b  <;> simp [ind,h1,h2] at hrev  <;> omega
  · by_cases h1 : S a  <;> by_cases h2 : S b  <;> simp [ind,h1,h2] at hrev  <;> omega
  · by_cases h1 : S a  <;> by_cases h2 : S b  <;> simp [ind,h1,h2] at hrev  <;> omega
noncomputable def rho (U : List E) (S : V→ Prop) : Int := sumI U (enter tail head S)
theorem rho_submod (U : List E) (S T : V→ Prop) :
    rho tail head U (fun v => S v ∧ T v) + rho tail head U (fun v => S v ∨ T v) ≤ 
      rho tail head U S + rho tail head U T := by
  unfold rho
  rw [←sumI_add,←sumI_add]
  apply sumI_le U
  intro e he
  by_cases h1 : S (tail e)  <;> by_cases h2 : T (tail e)  <;>
    by_cases h3 : S (head e)  <;> by_cases h4 : T (head e)  <;>
    simp [enter,ind,h1,h2,h3,h4]
theorem rho_union_strict (U : List E) (S T : V→ Prop)
    (hdisj : ∀ v, S v→ ¬T v)
    (e : E) (he : e∈U) (hcross : S (tail e) ∧ T (head e) ∨ T (tail e) ∧ S (head e)) :
    rho tail head U (fun v => S v ∨ T v) <  rho tail head U S + rho tail head U T := by
  unfold rho
  rw [←sumI_add]
  apply sumI_strict U
  · intro f hf
    by_cases h1 : S (tail f)  <;> by_cases h2 : T (tail f)  <;>
      by_cases h3 : S (head f)  <;> by_cases h4 : T (head f)  <;>
      simp [enter,ind,h1,h2,h3,h4]  <;>
      exact False.elim ((hdisj _ (by assumption)) (by assumption))
  · exact he
  · rcases hcross with ⟨hs,ht⟩|⟨ht,hs⟩
    · have hnt := hdisj _ hs
      have hns : ¬S (head e) := fun h => hdisj _ h ht
      simp [enter,ind,hs,ht,hnt,hns]
    · have hnt := hdisj _ hs
      have hns : ¬S (tail e) := fun h => hdisj _ h ht
      simp [enter,ind,hs,ht,hnt,hns]
def GoodCut (U : List E) (a : V) (S : V→ Prop) : Prop :=
  (∃ v,S v) ∧ ¬S a ∧ rho tail head U S=1
def MaxCut (U : List E) (a : V) (S : V→ Prop) : Prop :=
  GoodCut tail head U a S ∧
    ∀ T : V→ Prop, GoodCut tail head U a T →  (∀ v,S v→ T v) →  ∀ v,T v→ S v
theorem extend_max_cut (U : List E) (L : List V) (hL : ∀ v : V,v∈L)
    (a : V) (S : V→ Prop) (hS : GoodCut tail head U a S) :
    ∃ T : V→ Prop, MaxCut tail head U a T ∧ ∀ v,S v→ T v := by
  let P := fun n : Nat => ∃ T : V→ Prop, GoodCut tail head U a T ∧
    (∀ v,S v→ T v) ∧ L.length-count L T=n
  have hex : ∃ n,P n := ⟨_,S,hS,fun v hv => hv,rfl⟩
  obtain ⟨n,⟨T,hT,hST,hn⟩,hm⟩ := min_nat hex
  refine ⟨T,⟨hT,?_⟩,hST⟩
  intro Q hQ hTQ v hv
  apply Classical.byContradiction
  intro hnT
  have hstrict := count_strict L hTQ v (hL _) hnT hv
  have h := hm _ ⟨Q,hQ,fun w hw => hTQ w (hST w hw),rfl⟩
  have h1 := count_max L T
  have h2 := count_max L Q
  omega
theorem maxcuts_intersect (U : List E) (a : V) (S T : V→ Prop)
    (hs : MaxCut tail head U a S) (ht : MaxCut tail head U a T)
    (hstrong : Strong tail head (fun e => e∈U)) (hinter : ∃ v,S v ∧ T v) :
    ∀ v,S v↔T v := by
  let R := fun v => S v ∨ T v
  let Q := fun v => S v ∧ T v
  have hnR : ¬R a := fun h => h.elim hs.1.2.1 ht.1.2.1
  have hnQ : ¬Q a := fun h => hs.1.2.1 h.1
  obtain ⟨v,hv⟩ := hinter
  have hr : 1≤ rho tail head U R :=
    incoming_pos tail head U R ⟨v,Or.inl hv.1⟩ ⟨a,hnR⟩ hstrong
  have hq : 1≤ rho tail head U Q :=
    incoming_pos tail head U Q ⟨v,hv⟩ ⟨a,hnQ⟩ hstrong
  have h := rho_submod tail head U S T
  change rho tail head U Q + rho tail head U R ≤  _ at h
  have hs1 := hs.1.2.2
  have ht1 := ht.1.2.2
  have hR : GoodCut tail head U a R := ⟨⟨v,Or.inl hv.1⟩,hnR,by omega⟩
  intro x
  exact ⟨fun hx => ht.2 R hR (fun y hy => Or.inr hy) x (Or.inl hx),
    fun hx => hs.2 R hR (fun y hy => Or.inl hy) x (Or.inr hx)⟩
theorem maxcuts_no_edge (U : List E) (a : V) (S T : V→ Prop)
    (hs : MaxCut tail head U a S) (ht : MaxCut tail head U a T)
    (hstrong : Strong tail head (fun e => e∈U))
    (hdisj : ∀ v, S v→ ¬T v) (e : E) (he : e∈U) :
    ¬(S (tail e) ∧ T (head e) ∨ T (tail e) ∧ S (head e)) := by
  intro hcross
  let R := fun v => S v ∨ T v
  have hnR : ¬R a := fun h => h.elim hs.1.2.1 ht.1.2.1
  obtain ⟨v,hv⟩ := hs.1.1
  have hr : 1≤ rho tail head U R :=
    incoming_pos tail head U R ⟨v,Or.inl hv⟩ ⟨a,hnR⟩ hstrong
  have h := rho_union_strict tail head U S T hdisj e he hcross
  change rho tail head U R <  _ at h
  have hs1 := hs.1.2.2
  have ht1 := ht.1.2.2
  have hR : GoodCut tail head U a R := ⟨⟨v,Or.inl hv⟩,hnR,by omega⟩
  obtain ⟨w,hw⟩ := ht.1.1
  have hws := hs.2 R hR (fun y hy => Or.inl hy) w (Or.inr hw)
  exact hdisj w hws hw
theorem sumI_indicator_eq {α : Type w} (U : List α) (hU : U.Nodup) (e : α) :
    sumI U (fun f => ind (f=e)) = ind (e∈U) := by
  induction U with
  | nil => simp [sumI,ind]
  | cons a U ih =>
    have hn := List.nodup_cons.mp hU
    have hh := ih hn.2
    simp only [sumI,List.map_cons,List.sum_cons] at hh ⊢
    rw [hh]
    by_cases he : a=e
    · subst a
      simp [ind,hn.1]
    · simp [ind,he,Ne.symm he]
def Enters (S : V→ Prop) (e : E) : Prop := ¬S (tail e) ∧ S (head e)
theorem unique_entrant (U : List E) (hU : U.Nodup) (S : V→ Prop)
    (hS : rho tail head U S=1) :
    ∃ e∈U, Enters tail head S e ∧ ∀ f∈U, Enters tail head S f →  f=e := by
  have hex : ∃ e∈U, Enters tail head S e := by
    apply Classical.byContradiction
    intro hn
    have hz : ∀ e∈U, enter tail head S e=0 := by
      intro e he
      have hh : ¬ Enters tail head S e := fun h => hn ⟨e,he,h⟩
      unfold Enters at hh
      simp [enter,ind,hh]
    have h := sumI_congr hz
    rw [sumI_zero] at h
    unfold rho at hS
    omega
  obtain ⟨e,he,heS⟩ := hex
  refine ⟨e,he,heS,?_⟩
  intro f hf hfS
  apply Classical.byContradiction
  intro hfe
  have hle : ∀ a∈U, ind (a=e)≤ enter tail head S a := by
    intro a ha
    by_cases h : a=e
    · subst a
      unfold Enters at heS
      simp [ind,enter,heS]
    · simp [ind,h]
      exact ind_nonneg _
  have hlt : ind (f=e)< enter tail head S f := by
    unfold Enters at hfS
    simp [ind,enter,hfe,hfS]
  have hh := sumI_strict U (fun a => ind (a=e)) (enter tail head S) hle f hf hlt
  rw [sumI_indicator_eq U hU e] at hh
  simp [ind,he] at hh
  unfold rho at hS
  omega
noncomputable def outsideCut (U : List E) (a : V) (v : V) : Prop :=
  ∃ S : V→ Prop, MaxCut tail head U a S ∧ S v
theorem outside_exists_unique_cut (U : List E) (a : V) (v : V)
    (hv : outsideCut tail head U a v)
    (hstrong : Strong tail head (fun e => e∈U)) :
    ∃ S : V→ Prop, MaxCut tail head U a S ∧ S v ∧
      ∀ T : V→ Prop, MaxCut tail head U a T →  T v →  ∀ w,S w↔T w := by
  obtain ⟨S,hS,hv⟩ := hv
  exact ⟨S,hS,hv,fun T hT hTv => maxcuts_intersect tail head U a S T hS hT hstrong ⟨v,hv,hTv⟩⟩
theorem outside_no_cross (U : List E) (a : V) (S T : V→ Prop)
    (hS : MaxCut tail head U a S) (hT : MaxCut tail head U a T)
    (hstrong : Strong tail head (fun e => e∈U))
    (e : E) (he : e∈U)
    (hc : S (tail e) ∧ T (head e) ∨ T (tail e) ∧ S (head e)) :
    ∀ v,S v↔T v := by
  apply Classical.byContradiction
  intro hn
  have hd : ∀ v,S v→ ¬T v := by
    intro v hv ht
    exact hn (maxcuts_intersect tail head U a S T hS hT hstrong ⟨v,hv,ht⟩)
  exact maxcuts_no_edge tail head U a S T hS hT hstrong hd e he hc
noncomputable def label (U : List E) (a v : V) : Option E :=
  if h : outsideCut tail head U a v then
    let S := Classical.choose h
    if h' : ∃ e∈U, Enters tail head S e then some (Classical.choose h') else none
  else none
theorem label_correct (U : List E) (hU : U.Nodup) (a v : V) (S : V→ Prop)
    (hstrong : Strong tail head (fun e=>e∈U))
    (hS : MaxCut tail head U a S) (hv : S v)
    (e : E) (he : e∈U) (heS : Enters tail head S e) :
    label tail head U a v=some e := by
  have hv' : outsideCut tail head U a v := ⟨S,hS,hv⟩
  unfold label
  rw [dif_pos hv']
  let T := Classical.choose hv'
  have hT : MaxCut tail head U a T ∧ T v := Classical.choose_spec hv'
  have heq := maxcuts_intersect tail head U a S T hS hT.1 hstrong ⟨v,hv,hT.2⟩
  have heT : Enters tail head T e := ⟨fun ht => heS.1 ((heq _).mpr ht),(heq _).mp heS.2⟩
  have hex : ∃ f∈U,Enters tail head T f := ⟨e,he,heT⟩
  dsimp only
  rw [dif_pos hex]
  obtain ⟨f,hf,hfT,huniq⟩ := unique_entrant tail head U hU T hT.1.1.2.2
  have hc := Classical.choose_spec hex
  change some (Classical.choose hex)=some e
  rw [huniq _ hc.1 hc.2,huniq _ he heT]
theorem label_stable (U : List E) (hU : U.Nodup) (a : V)
    (hstrong : Strong tail head (fun e=>e∈U))
    (e : E) (he : e∈U)
    (h1 : outsideCut tail head U a (tail e))
    (h2 : outsideCut tail head U a (head e)) :
    label tail head U a (tail e)=label tail head U a (head e) := by
  obtain ⟨S,hS,hst⟩ := h1
  obtain ⟨T,hT,hth⟩ := h2
  have heq := outside_no_cross tail head U a S T hS hT hstrong e he (Or.inl ⟨hst,hth⟩)
  obtain ⟨f,hf,hfS,_⟩ := unique_entrant tail head U hU S hS.1.2.2
  rw [label_correct tail head U hU a _ S hstrong hS hst f hf hfS,
    label_correct tail head U hU a _ S hstrong hS ((heq _).mpr hth) f hf hfS]
theorem label_entering (U : List E) (hU : U.Nodup) (a : V)
    (hstrong : Strong tail head (fun e=>e∈U))
    (e : E) (he : e∈U)
    (h1 : ¬outsideCut tail head U a (tail e))
    (h2 : outsideCut tail head U a (head e)) :
    label tail head U a (head e)=some e := by
  obtain ⟨S,hS,hsh⟩ := h2
  exact label_correct tail head U hU a _ S hstrong hS hsh e he
    ⟨fun ht => h1 ⟨S,hS,ht⟩,hsh⟩
noncomputable def maskI (T : V→ Prop) (f : V→ Int) (v : V) : Int := if T v then f v else 0
def LabelCap (U : List E) (L : List V) (cap : V→ Nat) : Prop :=
  ∀ (T : V→ Prop) (label : V→ Option E), (∃ v,T v) → 
    (∀ e∈U, ¬T (tail e) →  ¬T (head e) →  label (tail e)=label (head e)) → 
    (∀ e∈U, T (tail e) →  ¬T (head e) →  label (head e)=some e) → 
    sumI L (maskI T (outdegree tail U)) ≤ 
      sumI L (maskI T (fun v => (cap v:Int)))
theorem local_min_feasible (U : List E) (L : List V) (cap : V→ Nat)
    (hU : U.Nodup) (hL : ∀ v : V,v∈L)
    (hstrong : Strong tail head (fun e=>e∈U))
    (hcap : LabelCap tail head U L cap)
    (hmin : ∀ P : List E, Strong (revTail tail head P) (revHead tail head P) (fun e=>e∈U) → 
      totalSurplus tail U L cap≤ totalSurplus (revTail tail head P) U L cap) :
    ∀ v, outdegree tail U v≤ cap v := by
  intro a
  apply Int.le_of_not_gt
  intro ha
  let T := fun v => ¬outsideCut tail head U a v
  have hTa : T a := by
    rintro ⟨S,hS,ha⟩
    exact hS.1.2.1 ha
  have hTdeg : ∀ v,T v→ (cap v : Int)≤ outdegree tail U v := by
    intro v hv
    apply Int.le_of_not_gt
    intro hlo
    have hav : a≠v := by
      intro he
      subst v
      omega
    obtain ⟨S,hSv,hSa,hS1⟩ := bad_cut_for_slack tail head U L cap hU hstrong a v hav (hL a) ha hlo hmin
    obtain ⟨Q,hQ,hSQ⟩ := extend_max_cut tail head U L hL a S ⟨⟨v,hSv⟩,hSa,hS1⟩
    exact hv ⟨Q,hQ,hSQ v hSv⟩
  have hc := hcap T (label tail head U a) ⟨a,hTa⟩
    (fun e he ht hh => label_stable tail head U hU a hstrong e he
      (Classical.byContradiction ht) (Classical.byContradiction hh))
    (fun e he ht hh => label_entering tail head U hU a hstrong e he ht
      (Classical.byContradiction hh))
  have hle : ∀ v∈L, maskI T (fun v=>(cap v:Int)) v ≤  maskI T (outdegree tail U) v := by
    intro v hv
    by_cases hh : T v
    · simpa [maskI,hh] using hTdeg v hh
    · simp [maskI,hh]
  have hlt : maskI T (fun v=>(cap v:Int)) a <  maskI T (outdegree tail U) a := by
    simpa [maskI,hTa] using ha
  have h := sumI_strict L (maskI T (fun v => (cap v:Int)))
    (maskI T (outdegree tail U)) hle a (hL a) hlt
  exact (Int.not_le.mpr h) hc
def IsOrientation (origTail origHead t h : E→ V) : Prop :=
  ∀ e, (t e=origTail e ∧ h e=origHead e) ∨ (t e=origHead e ∧ h e=origTail e)
theorem reversal_is_orientation (origTail origHead : E→ V)
    (hor : IsOrientation origTail origHead tail head) (P : List E) :
    IsOrientation origTail origHead (revTail tail head P) (revHead tail head P) := by
  intro e
  by_cases hp : e∈P
  · simp [revTail,revHead,hp]
    rcases hor e with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  · simpa [revTail,revHead,hp] using hor e
theorem totalSurplus_nonneg (U : List E) (L : List V) (cap : V→ Nat) :
    0≤ totalSurplus tail U L cap := by
  apply sumI_nonneg
  intro v _
  unfold surplus
  omega
theorem feasible_orientation_from_initial (U : List E) (L : List V)
    (cap : V→ Nat) (origTail origHead : E→ V)
    (hU : U.Nodup) (hL : ∀ v : V,v∈L)
    (initial : ∃ t h : E→ V, IsOrientation origTail origHead t h ∧
      Strong t h (fun e=>e∈U))
    (hcap : ∀ t h : E→ V, IsOrientation origTail origHead t h →  LabelCap t h U L cap) :
    ∃ t h : E→ V, IsOrientation origTail origHead t h ∧
      Strong t h (fun e=>e∈U) ∧ ∀ v,outdegree t U v≤ cap v := by
  obtain ⟨t,h,hor,hs⟩ := initial
  let P := fun n : Nat => ∃ t h : E→ V, IsOrientation origTail origHead t h ∧
    Strong t h (fun e=>e∈U) ∧ (totalSurplus t U L cap).toNat=n
  have hex : ∃ n,P n := ⟨_,t,h,hor,hs,rfl⟩
  obtain ⟨n,⟨t,h,hor,hs,hn⟩,hm⟩ := min_nat hex
  refine ⟨t,h,hor,hs,?_⟩
  apply local_min_feasible t h U L cap hU hL hs (hcap t h hor)
  intro Q hQ
  have hnew := reversal_is_orientation t h origTail origHead hor Q
  have hh := hm _ ⟨revTail t h Q,revHead t h Q,hnew,hQ,rfl⟩
  have h1 := totalSurplus_nonneg t U L cap
  have h2 := totalSurplus_nonneg (revTail t h Q) U L cap
  rw [←hn] at hh
  omega
theorem walk_map_edges {F : Type w} (tail' head' : F→ V) (f : E→ F)
    {a b : V} {P : List E}
    (hw : Walk tail head a b P)
    (hagree : ∀ e∈P,tail' (f e)=tail e ∧ head' (f e)=head e) :
    Walk tail' head' a b (P.map f) := by
  induction hw with
  | nil => exact Walk.nil _
  | cons e hw ih =>
    have hh := hagree e (by simp)
    have hi := ih (fun g hg => hagree g (List.mem_cons_of_mem _ hg))
    rw [←hh.2] at hi
    simpa only [List.map_cons,hh.1] using Walk.cons (f e) hi
theorem reach_transport (tail' head' : E→ V)
    {A B : E→ Prop} (hagree : ∀ e,A e→ tail' e=tail e ∧ head' e=head e)
    (hAB : ∀ e,A e→ B e) {a b : V} (hr : Reach tail head A a b) :
    Reach tail' head' B a b := by
  obtain ⟨P,hw,hP⟩ := hr
  have hw' := walk_map_edges tail head tail' head' id hw (fun e he => hagree e (hP e he))
  exact ⟨P,by simpa only [List.map_id] using hw',fun e he => hAB e (hP e he)⟩
theorem min_return_project_nodup {F : Type w} (proj : E→ F)
    (hproj : ∀ e f,proj e=proj f → 
      tail e=tail f ∧ head e=head f ∨ tail e=head f ∧ head e=tail f)
    (C : V→ Prop) (A : E→ Prop) {a : V} {P : List E}
    (h : Return tail head C A a P)
    (hm : ∀ Q, Return tail head C A a Q →  P.length≤ Q.length) :
    (P.map proj).Nodup := by
  induction P generalizing a with
  | nil => simp
  | cons e P ih =>
    obtain ⟨b,hb,hw,hA⟩ := h
    obtain ⟨heq,hw'⟩ := walk_first tail head hw
    subst a
    have hret : Return tail head C A (head e) P :=
      ⟨b,hb,hw',fun f hf => hA f (List.mem_cons_of_mem _ hf)⟩
    have hm' : ∀ Q, Return tail head C A (head e) Q →  P.length≤ Q.length := by
      intro Q hQ
      obtain ⟨c,hc,hq,hqa⟩ := hQ
      have hh := hm (e::Q) ⟨c,hc,Walk.cons e hq,by
        intro f hf
        rcases List.mem_cons.mp hf with hfe|hf
        · subst f
          exact hA _ (by simp)
        · exact hqa f hf⟩
      simpa using hh
    have hn := (min_return_shape tail head C A (show Return tail head C A (tail e) (e::P) from
      ⟨b,hb,hw,hA⟩) hm).2
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hret hm'⟩
    intro hmem
    obtain ⟨f,hf,hef⟩ := List.mem_map.mp hmem
    rcases hproj e f hef.symm with hsame|hswap
    · exact hn.1 (List.mem_map.mpr ⟨f,hf,hsame.1.symm⟩)
    · obtain ⟨pre,post,hp⟩ := List.append_of_mem hf
      rw [hp] at hw'
      obtain ⟨c,_,ht⟩ := walk_split tail head hw'

      obtain ⟨_,hpost⟩ := walk_first tail head ht
      rw [←hswap.1] at hpost
      have hret' : Return tail head C A (tail e) post :=
        ⟨b,hb,hpost,fun g hg => hA g (List.mem_cons_of_mem _ (hp ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hg))))⟩
      have hh := hm post hret'
      simp [hp] at hh
      omega
def doubleTail (e : E×Bool) : V := if e.2 then head e.1 else tail e.1
def doubleHead (e : E×Bool) : V := if e.2 then tail e.1 else head e.1
theorem double_same_id (e f : E×Bool) (h : e.1=f.1) :
    doubleTail tail head e=doubleTail tail head f ∧ doubleHead tail head e=doubleHead tail head f ∨
    doubleTail tail head e=doubleHead tail head f ∧ doubleHead tail head e=doubleTail tail head f := by
  obtain ⟨e,x⟩ := e
  obtain ⟨f,y⟩ := f
  change e=f at h
  subst f
  cases x  <;> cases y  <;> simp [doubleTail,doubleHead]
def UndirStrong (U : List E) : Prop :=
  Strong (doubleTail tail head) (doubleHead tail head) (fun e => e.1∈U)
def NoBridge (U : List E) : Prop :=
  ∀ e∈U, Strong (doubleTail tail head) (doubleHead tail head) (fun f => f.1∈U ∧ f.1≠e)
theorem undir_ear (U : List E) (C : V→ Prop) (r z : V)
    (hr : C r) (hz : ¬C z)
    (hs : UndirStrong tail head U) (hb : NoBridge tail head U) :
    ∃ e : E×Bool, ∃ P : List (E×Bool), ∃ b,
      C (doubleTail tail head e) ∧ ¬C (doubleHead tail head e) ∧ C b ∧
      Walk (doubleTail tail head) (doubleHead tail head) (doubleTail tail head e) b (e::P) ∧
      (∀ f∈e::P, f.1∈U) ∧ (∀ f∈P, ¬C (doubleTail tail head f)) ∧
      ((e::P).map Prod.fst).Nodup := by
  obtain ⟨P,hw,hP⟩ := hs r z
  obtain ⟨e,he,heC,heNC⟩ := exit_edge (doubleTail tail head) (doubleHead tail head) C hw hr hz
  obtain ⟨Q,hQ,hQA⟩ := hb e.1 (hP e he) (doubleHead tail head e) r
  obtain ⟨Q,hret,hmin⟩ := min_return (doubleTail tail head) (doubleHead tail head) C
    (fun f => f.1∈U ∧ f.1≠e.1) (doubleHead tail head e) ⟨Q,r,hr,hQ,hQA⟩
  have hn := min_return_project_nodup (doubleTail tail head) (doubleHead tail head) Prod.fst
    (double_same_id tail head) C _ hret hmin
  have hno := (min_return_shape (doubleTail tail head) (doubleHead tail head) C _ hret hmin).1
  obtain ⟨b,hb,hw',hQa⟩ := hret
  refine ⟨e,Q,b,heC,heNC,hb,Walk.cons e hw',?_,hno,?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with h|h
    · subst f
      exact hP e he
    · exact (hQa f h).1
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,hn⟩
    intro hh
    obtain ⟨f,hf,hfe⟩ := List.mem_map.mp hh
    exact (hQa f hf).2 hfe
noncomputable def orientTail (old : E→ V) (P : List (E×Bool)) (e:E) : V :=
  if h : ∃ f∈P,f.1=e then doubleTail tail head (Classical.choose h) else old e
noncomputable def orientHead (old : E→ V) (P : List (E×Bool)) (e:E) : V :=
  if h : ∃ f∈P,f.1=e then doubleHead tail head (Classical.choose h) else old e
theorem orient_ear_agree (t h : E→ V) (P : List (E×Bool))
    (hn : (P.map Prod.fst).Nodup) (f : E×Bool) (hf : f∈P) :
    orientTail tail head t P f.1=doubleTail tail head f ∧
    orientHead tail head h P f.1=doubleHead tail head f := by
  have hex : ∃ g∈P,g.1=f.1 := ⟨f,hf,rfl⟩
  have hs := Classical.choose_spec hex
  have he := unique_map Prod.fst hn hs.1 hf hs.2
  unfold orientTail orientHead
  rw [dif_pos hex,dif_pos hex,he]
  exact ⟨rfl,rfl⟩
theorem orient_ear_is_orientation (t h : E→ V) (P : List (E×Bool))
    (hor : IsOrientation tail head t h) :
    IsOrientation tail head (orientTail tail head t P) (orientHead tail head h P) := by
  intro e
  by_cases hex : ∃ f∈P,f.1=e
  · have hf := (Classical.choose_spec hex).2
    unfold orientTail orientHead
    rw [dif_pos hex,dif_pos hex]
    generalize Classical.choose hex = f at hf ⊢
    obtain ⟨g,b⟩ := f
    change g=e at hf
    subst e
    cases b  <;> simp [doubleTail,doubleHead]
  · simpa [orientTail,orientHead,hex] using hor e
theorem orient_ear_preserve (C : V→ Prop) (t h : E→ V)
    (e : E×Bool) (P : List (E×Bool))
    (hfirst : ¬C (doubleHead tail head e)) (hrest : ∀ f∈P,¬C (doubleTail tail head f))
    (hor : IsOrientation tail head t h) (f : E)
    (ht : C (t f)) (hh : C (h f)) :
    orientTail tail head t (e::P) f=t f ∧ orientHead tail head h (e::P) f=h f := by
  have hn : ¬∃ g∈e::P,g.1=f := by
    rintro ⟨g,hg,hgf⟩
    have hbase : C (tail f) ∧ C (head f) := by
      rcases hor f with h|h
      · exact ⟨h.1 ▸ ht,h.2 ▸ hh⟩
      · exact ⟨h.2 ▸ hh,h.1 ▸ ht⟩
    have hdouble : C (doubleTail tail head g) ∧ C (doubleHead tail head g) := by
      obtain ⟨g,b⟩ := g
      change g=f at hgf
      subst g
      cases b  <;> simp [doubleTail,doubleHead,hbase.1,hbase.2]
    rcases List.mem_cons.mp hg with he|he
    · subst g
      exact hfirst hdouble.2
    · exact hrest g he hdouble.1
  unfold orientTail orientHead
  rw [dif_neg hn,dif_neg hn]
  exact ⟨rfl,rfl⟩
theorem initial_orientation (U : List E) (L : List V) (hL : ∀ v : V,v∈L)
    (r : V) (hs : UndirStrong tail head U) (hb : NoBridge tail head U) :
    ∃ t h : E→ V, IsOrientation tail head t h ∧ Strong t h (fun e => e∈U) := by
  let P := fun n : Nat => ∃ t h : E→ V, ∃ C : V→ Prop, IsOrientation tail head t h ∧ C r ∧
    StrongOn t h (fun e=>e∈U) C ∧ L.length-count L C=n
  have hex : ∃ n,P n :=
    ⟨_,tail,head,fun v => v=r,fun e=>Or.inl ⟨rfl,rfl⟩,rfl,strongOn_singleton tail head _ _,rfl⟩
  obtain ⟨n,⟨t,h,C,hor,hr,hC,hn⟩,hm⟩ := min_nat hex
  have hall : ∀ v,C v := by
    intro z
    apply Classical.byContradiction
    intro hz
    obtain ⟨e,Q,b,heC,heNC,hbC,hew,heU,hno,hnQ⟩ := undir_ear tail head U C r z hr hz hs hb
    let t' := orientTail tail head t (e::Q)
    let h' := orientHead tail head h (e::Q)
    have hor' := orient_ear_is_orientation tail head t h (e::Q) hor
    have hC' : StrongOn t' h' (fun e=>e∈U) C := by
      intro a b ha hb
      have hpres : ∀ f, (f∈U ∧ C (t f) ∧ C (h f)) → 
        t' f=t f ∧ h' f=h f := fun f hf => orient_ear_preserve tail head C t h e Q heNC hno hor f hf.2.1 hf.2.2
      exact reach_transport t h t' h' hpres (fun f hf => ⟨hf.1,(hpres f hf).1.symm ▸ hf.2.1,(hpres f hf).2.symm ▸ hf.2.2⟩)
        (hC a b ha hb)
    let R := (e::Q).map Prod.fst
    have hw' : Walk t' h' (doubleTail tail head e) b R :=
      walk_map_edges (doubleTail tail head) (doubleHead tail head) t' h' Prod.fst hew
        (fun f hf => orient_ear_agree tail head t h _ hnQ f hf)
    have hR : ∀ f∈R,f∈U := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact heU g hg
    let D := fun v=> C v ∨ v∈R.map t' ∨ v∈R.map h'
    let B := fun f=> (f∈U ∧ C (t' f) ∧ C (h' f)) ∨ f∈R
    obtain ⟨hreach,hsub⟩ := ear_extension t' h' (fun e=>e∈U) C r
      (doubleTail tail head e) b hr heC hbC hC' R hw' hR
    have hD : StrongOn t' h' (fun e=>e∈U) D := by
      intro a b ha hb
      exact reach_mono t' h' hsub (reach_trans t' h' B (hreach a ha).2 (hreach b hb).1)
    have heD : D (doubleHead tail head e) := by
      apply Or.inr
      apply Or.inr
      refine List.mem_map.mpr ⟨e.1,?_,?_⟩
      · exact List.mem_map.mpr ⟨e,by simp,rfl⟩
      · exact (orient_ear_agree tail head t h _ hnQ e (by simp)).2
    have hlt := count_strict L (fun a ha => (Or.inl ha : D a))
      (doubleHead tail head e) (hL _) heNC heD
    have hmax := hm _ ⟨t',h',D,hor',Or.inl hr,hD,rfl⟩
    change count L C< count L D at hlt
    have h1 := count_max L C
    have h2 := count_max L D
    omega
  refine ⟨t,h,hor,?_⟩
  intro a b
  exact reach_mono t h (fun f hf => hf.1) (hC a b (hall a) (hall b))
theorem feasible_orientation (U : List E) (L : List V) (hL : ∀ v : V,v∈L)
    (r : V) (cap : V→ Nat) (hU : U.Nodup)
    (hs : UndirStrong tail head U) (hb : NoBridge tail head U)
    (hcap : ∀ t h : E→ V, IsOrientation tail head t h →  LabelCap t h U L cap) :
    ∃ t h : E→ V, IsOrientation tail head t h ∧ Strong t h (fun e=>e∈U) ∧
      ∀ v,outdegree t U v≤ cap v :=
  feasible_orientation_from_initial U L cap tail head hU hL
    (initial_orientation tail head U L hL r hs hb) hcap
noncomputable def innerCount (U : List E) (T : V→ Prop) : Int :=
  sumI U (fun e => ind (T (tail e) ∧ T (head e)))
def SepCap (U : List E) (L : List V) (cap : V→ Nat) : Prop :=
  ∀ (T : V→ Prop) (K : List V), (∃ v,T v) →  (∀ v∈K,¬T v) → 
    K.Pairwise (fun u v => ¬Reach (doubleTail tail head) (doubleHead tail head)
      (fun e=>e.1∈U ∧ ¬T (doubleTail tail head e) ∧ ¬T (doubleHead tail head e)) u v) → 
    innerCount tail head U T + (K.length : Int)≤ sumI L (maskI T (fun v => (cap v:Int)))
theorem sumI_swap {α : Type u} {β : Type v} (L : List α) (U : List β) (f : α→ β→ Int) :
    sumI L (fun v => sumI U (f v)) = sumI U (fun e => sumI L (fun v => f v e)) := by
  induction L with
  | nil =>
    simp only [sumI,List.map_nil,List.sum_nil]
    exact (sumI_zero U).symm
  | cons v L ih =>
    simp only [sumI,List.map_cons,List.sum_cons]
    change sumI U (f v) + sumI L (fun v => sumI U (f v)) =
      sumI U (fun e => f v e + sumI L (fun v => f v e))
    rw [sumI_add,ih]
theorem masked_outdegree_eq (U : List E) (L : List V) (hL : L.Nodup)
    (hcover : ∀ v : V,v∈L) (T : V→ Prop) :
    sumI L (maskI T (outdegree tail U)) = sumI U (fun e => ind (T (tail e))) := by
  have h1 : ∀ v∈L,maskI T (outdegree tail U) v =
      sumI U (fun e => maskI T (fun v=>ind (tail e=v)) v) := by
    intro v hv
    by_cases ht : T v
    · simp [maskI,ht,outdegree]
    · have hh : sumI U (fun e => maskI T (fun v=>ind (tail e=v)) v) = sumI U (fun _=>0) :=
        sumI_congr (fun e he => by simp [maskI,ht])
      rw [hh,sumI_zero]
      simp [maskI,ht]
  rw [sumI_congr h1,sumI_swap]
  apply sumI_congr
  intro e he
  have h : ∀ v∈L, maskI T (fun v=>ind (tail e=v)) v = if T (tail e) then ind (v=tail e) else 0 := by
    intro v hv
    by_cases hv' : v=tail e
    · subst v
      simp [maskI,ind]
    · simp [maskI,ind,hv',Ne.symm hv']
  rw [sumI_congr h]
  by_cases ht : T (tail e)
  · simp only [if_pos ht]
    rw [sumI_indicator_eq L hL]
    simp [ind,hcover _,ht]
  · simp only [if_neg ht]
    rw [sumI_zero]
    simp [ind,ht]
theorem filter_count_int {α : Type w} (U : List α) (P : α→ Prop) :
    ((U.filter (fun e => @decide (P e) (Classical.propDecidable _))).length:Int) = sumI U (fun e=>ind (P e)) := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    by_cases h : P a  <;> simp [h,sumI,ind] at ih ⊢  <;> omega
theorem stable_double_transport (t h : E→ V) (hor : IsOrientation tail head t h)
    (U : List E) (T : V→ Prop) (label : V→ Option E)
    (hstab : ∀ e∈U, ¬T (t e) →  ¬T (h e) →  label (t e)=label (h e))
    (e : E×Bool) (he : e.1∈U) (h1 : ¬T (doubleTail tail head e)) (h2 : ¬T (doubleHead tail head e)) :
    label (doubleTail tail head e)=label (doubleHead tail head e) := by
  obtain ⟨e,b⟩ := e
  cases b  <;> simp only [doubleTail,doubleHead,Bool.false_eq_true,if_false,if_true] at h1 h2 ⊢
  · rcases hor e with hr|hr
    · exact hr.1 ▸ hr.2 ▸ hstab e he (hr.1.symm ▸ h1) (hr.2.symm ▸ h2)
    · exact (hr.1 ▸ hr.2 ▸ hstab e he (hr.1.symm ▸ h2) (hr.2.symm ▸ h1)).symm
  · rcases hor e with hr|hr
    · exact (hr.1 ▸ hr.2 ▸ hstab e he (hr.1.symm ▸ h2) (hr.2.symm ▸ h1)).symm
    · exact hr.1 ▸ hr.2 ▸ hstab e he (hr.1.symm ▸ h1) (hr.2.symm ▸ h2)
theorem sepCap_labelCap (U : List E) (L : List V) (cap : V→ Nat)
    (hU : U.Nodup) (hL : L.Nodup) (hcover : ∀ v : V,v∈L)
    (hcap : SepCap tail head U L cap) (t h : E→ V) (hor : IsOrientation tail head t h) :
    LabelCap t h U L cap := by
  intro T label hT hstab hentry
  let X := U.filter (fun e => @decide (T (t e) ∧ ¬T (h e)) (Classical.propDecidable _))
  let K := X.map h
  have hXm : ∀ f, f∈X ↔ f∈U ∧ T (t f) ∧ ¬T (h f) := by
    intro f
    simp [X,List.mem_filter]
  have hKn : ∀ v∈K, ¬T v := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    exact ((hXm f).mp hf).2.2
  have hXn : X.Nodup := List.filter_sublist.nodup hU
  have hp : ∀ f g, f∈X →  g∈X → 
      Reach (doubleTail tail head) (doubleHead tail head)
        (fun e=>e.1∈U ∧ ¬T (doubleTail tail head e) ∧ ¬T (doubleHead tail head e)) (h f) (h g) → 
      f=g := by
    intro f g hf hg hw
    have hfm := (hXm f).mp hf
    have hgm := (hXm g).mp hg
    obtain ⟨P,hwalk,hP⟩ := hw
    have hlabels := walk_closed (doubleTail tail head) (doubleHead tail head)
      (C:=fun v=>label v=some f) hwalk
      (fun e he ht => (stable_double_transport tail head t h hor U T label hstab e
        (hP e he).1 (hP e he).2.1 (hP e he).2.2).symm.trans ht)
      (hentry f hfm.1 hfm.2.1 hfm.2.2)
    exact Option.some.inj ((hentry g hgm.1 hgm.2.1 hgm.2.2).symm.trans hlabels).symm
  have hpair : K.Pairwise (fun u v=>¬Reach (doubleTail tail head) (doubleHead tail head)
      (fun e=>e.1∈U ∧ ¬T (doubleTail tail head e) ∧ ¬T (doubleHead tail head e)) u v) := by
    have hpair' : X.Pairwise (fun f g=> ¬Reach (doubleTail tail head) (doubleHead tail head)
      (fun e=>e.1∈U ∧ ¬T (doubleTail tail head e) ∧ ¬T (doubleHead tail head e)) (h f) (h g)) := by
      revert hXn hp
      induction X with
      | nil => simp
      | cons f X ih =>
        intro hn hp
        rw [List.pairwise_cons]
        refine ⟨?_,ih (List.nodup_cons.mp hn).2 (fun a b ha hb => hp a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩
        intro g hg hreach
        have heq := hp f g (by simp) (List.mem_cons_of_mem _ hg) hreach
        exact (List.nodup_cons.mp hn).1 (heq.symm ▸ hg)
    exact List.pairwise_map.mpr hpair'
  have hc := hcap T K hT hKn hpair
  have hi : innerCount tail head U T = innerCount t h U T := by
    apply sumI_congr
    intro e he
    rcases hor e with hh|hh
    · simp [hh.1,hh.2]
    · simp [hh.1,hh.2,And.comm]
  have hlen : (K.length : Int) = sumI U (fun e=>ind (T (t e) ∧ ¬T (h e))) := by
    simp only [K,List.length_map]
    exact filter_count_int U _
  have hout := masked_outdegree_eq t U L hL hcover T
  have hsplit : sumI U (fun e=>ind (T (t e))) =
      innerCount t h U T + sumI U (fun e=>ind (T (t e) ∧ ¬T (h e))) := by
    unfold innerCount
    rw [←sumI_add]
    apply sumI_congr
    intro e he
    by_cases ht : T (t e)  <;> by_cases hh : T (h e)  <;> simp [ind,ht,hh]
  rw [hi,hlen,←hsplit,←hout] at hc
  exact hc
theorem frank_gyarfas (U : List E) (L : List V) (hL : L.Nodup) (hcover : ∀ v : V,v∈L)
    (r : V) (cap : V→ Nat) (hU : U.Nodup)
    (hs : UndirStrong tail head U) (hb : NoBridge tail head U)
    (hcap : SepCap tail head U L cap) :
    ∃ t h : E→ V, IsOrientation tail head t h ∧ Strong t h (fun e=>e∈U) ∧
      ∀ v,outdegree t U v≤ cap v :=
  feasible_orientation tail head U L hcover r cap hU hs hb
    (sepCap_labelCap tail head U L cap hU hL hcover hcap)
def Connects (A : E→ Prop) (H : V→ Prop) : Prop :=
  ∀ a b,H a→  H b→ Reach tail head A a b
def MinimalConnects (A : E→ Prop) (H : V→ Prop) : Prop :=
  Connects tail head A H ∧
    ∀ B : E→ Prop, (∀ e,B e→ A e) →  Connects tail head B H →  ∀ e,A e→ B e
theorem maximal_missing (U : List V) (r z : V) (hrz : z≠r) (H : V→ Prop)
    (hz : H z) (A : E→ Prop) :
    ∃ C : V→ Prop, C r ∧ (∃ z,H z ∧ ¬C z) ∧ StrongOn tail head A C ∧
      ∀ D : V→ Prop, D r →  (∃ z,H z ∧ ¬D z) →  StrongOn tail head A D →  count U D≤ count U C := by
  let P := fun n : Nat => ∃ C : V→ Prop, C r ∧ (∃ z,H z ∧ ¬C z) ∧
    StrongOn tail head A C ∧ U.length-count U C=n
  have hex : ∃ n,P n := ⟨_,fun v => v=r,rfl,⟨z,hz,hrz⟩,strongOn_singleton tail head A r,rfl⟩
  obtain ⟨n,⟨C,hr,hproper,hstrong,hn⟩,hm⟩ := min_nat hex
  refine ⟨C,hr,hproper,hstrong,?_⟩
  intro D hDr hDp hDs
  have h := hm _ ⟨D,hDr,hDp,hDs,rfl⟩
  have h1 := count_max U C
  have h2 := count_max U D
  omega
theorem one_linear_retained (U : List V) (hU : ∀ v : V,v∈U)
    (r z : V) (hrz : z≠r) (H : V→ Prop) (_hrH : H r) (hzH : H z)
    (A : E→ Prop) (hA : Strong tail head A) (hminA : MinimalConnects tail head A H) :
    ∃ x : V, H x ∧ x≠r ∧ ∃ eIn eOut : E,
      A eIn ∧ A eOut ∧ head eIn=x ∧ tail eOut=x ∧
      (∀ f, A f →  head f=x →  f=eIn) ∧
      (∀ f, A f →  tail f=x →  f=eOut) := by
  classical
  obtain ⟨C,hr,⟨w,hwH,hw⟩,hstrong,hmax⟩ := maximal_missing tail head U r z hrz H hzH A
  obtain ⟨es,hes,ha⟩ := hA r w
  obtain ⟨e,he,heC,hneC⟩ := exit_edge tail head C hes hr hw
  have heA := ha e he
  obtain ⟨fs,hfs,hall⟩ := hA (head e) r
  obtain ⟨fs,hret,hmin⟩ := min_return tail head C A (head e) ⟨fs,r,hr,hfs,hall⟩
  obtain ⟨houtside,hnodup⟩ := min_return_shape tail head C A hret hmin
  obtain ⟨b,hb,hfw,hfa⟩ := hret
  let ps := e::fs
  have hpw : Walk tail head (tail e) b ps := Walk.cons e hfw
  have hpa : ∀ f∈ps,A f := by
    intro f hf
    rcases List.mem_cons.mp hf with hf|hf
    · subst f; exact heA
    · exact hfa f hf
  let D := fun v => C v ∨ v∈ps.map tail ∨ v∈ps.map head
  let B := fun f => (A f ∧ C (tail f) ∧ C (head f)) ∨ f∈ps
  have hD : D (head e) := Or.inr (Or.inr (List.mem_map.mpr ⟨e,by simp [ps],rfl⟩))
  obtain ⟨hreach,hsub⟩ := ear_extension tail head A C r (tail e) b hr heC hb hstrong ps hpw hpa
  have hsD : StrongOn tail head A D := by
    intro u v hu hv
    exact reach_mono tail head hsub (reach_trans tail head B (hreach u hu).2 (hreach v hv).1)
  have hDall : ∀ v,H v→  D v := by
    intro v hvH
    apply Classical.byContradiction
    intro hv
    have hlo := count_strict U (fun a ha => (Or.inl ha : D a)) (head e) (hU _) hneC hD
    have hhi := hmax D (Or.inl hr) ⟨v,hvH,hv⟩ hsD
    change count U C <  count U D at hlo
    omega
  have hBs : Connects tail head B H :=
    fun u v hu hv => reach_trans tail head B (hreach u (hDall u hu)).2 (hreach v (hDall v hv)).1
  have hBA : ∀ f,A f→ B f :=
    hminA.2 B (fun f hf => (hsub f hf).1) hBs
  have heq : ps.map head = fs.map tail ++ [b] := by
    have hwchain := walk_vertex_chain tail head hpw
    exact (List.cons.inj (show tail e :: ps.map head = tail e :: (fs.map tail ++ [b]) from hwchain)).2
  have hin : (ps.map head).Nodup := by
    rw [heq,List.nodup_append]
    refine ⟨hnodup,by simp,?_⟩
    intro y hy v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    have hvb : v=b := by simpa using hv
    subst v
    intro heq
    exact houtside f hf (heq.symm ▸ hb)
  have hwfs : w∈fs.map tail := by
    rcases hDall w hwH with hc|ht|hh
    · exact False.elim (hw hc)
    · change w∈tail e::fs.map tail at ht
      rcases List.mem_cons.mp ht with heq'|heq'
      · exact False.elim (hw (heq'.symm ▸ heC))
      · exact heq'
    · rw [heq] at hh
      rcases List.mem_append.mp hh with h|h
      · exact h
      · have h' : w=b := by simpa using h
        exact False.elim (hw (h'.symm ▸ hb))
  have hwh : w∈ps.map head := by rw [heq]; exact List.mem_append.mpr (Or.inl hwfs)
  obtain ⟨f,hf,hft⟩ := List.mem_map.mp hwfs
  obtain ⟨g,hg,hgh⟩ := List.mem_map.mp hwh
  refine ⟨w,hwH,fun h=>hw (h.symm ▸ hr),g,f,hpa g hg,hfa f hf,hgh,hft,?_,?_⟩
  · intro k hk hkh
    have hkmem : k∈ps := by
      rcases hBA k hk with h|h
      · exact False.elim (hw (hkh ▸ h.2.2))
      · exact h
    exact unique_map head hin hkmem hg (hkh.trans hgh.symm)
  · intro k hk hkt
    have hkmem : k∈ps := by
      rcases hBA k hk with h|h
      · exact False.elim (hw (hkt ▸ h.2.1))
      · exact h
    have hkfs : k∈fs := by
      rcases List.mem_cons.mp hkmem with h|h
      · subst k
        exact False.elim (hw (hkt ▸ heC))
      · exact h
    exact unique_map tail hnodup hkfs hf (hkt.trans hft.symm)
def Used (B : E→ Prop) (H : V→ Prop) (e : E) : Prop :=
  ∃ a b : V, ∃ P : List E, H a ∧ H b ∧ Walk tail head a b P ∧ (∀ f∈P,B f) ∧ e∈P
theorem used_connects (B : E→ Prop) (H : V→ Prop)
    (h : Connects tail head B H) : Connects tail head (Used tail head B H) H := by
  intro a b ha hb
  obtain ⟨P,hw,hP⟩ := h a b ha hb
  exact ⟨P,hw,fun e he=>⟨a,b,P,ha,hb,hw,hP,he⟩⟩
theorem used_subset (B : E→ Prop) (H : V→ Prop) (e : E) :
    Used tail head B H e →  B e := by
  rintro ⟨a,b,P,ha,hb,hw,hP,he⟩
  exact hP e he
theorem used_predecessor (A B : E→ Prop) (H : V→ Prop)
    (hsub : ∀ e,B e→ A e)
    (e f : E) (_heA : A e) (_hef : head e=tail f) (hlo : ¬H (tail f))
    (huniq : ∀ g, A g →  head g=tail f →  g=e)
    (hf : Used tail head B H f) :
    Used tail head B H e := by
  obtain ⟨a,b,P,ha,hb,hw,hP,hfP⟩ := hf
  obtain ⟨pre,post,hp⟩ := List.append_of_mem hfP
  rw [hp] at hw
  obtain ⟨c,hpre,hpost⟩ := walk_split tail head hw
  have hc := (walk_first tail head hpost).1
  subst c
  have hh := walk_vertex_chain tail head hpre
  have hh' : tail f ∈ a::pre.map head := by
    rw [hh]
    exact List.mem_append.mpr (Or.inr (by simp))
  have hmem : tail f∈pre.map head := by
    rcases List.mem_cons.mp hh' with heq|hm
    · exact False.elim (hlo (heq.symm ▸ ha))
    · exact hm
  obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hmem
  have hgP : g∈P := hp ▸ List.mem_append.mpr (Or.inl hg)
  have hge := huniq g (hsub g (hP g hgP)) hgf
  exact ⟨a,b,P,ha,hb,hp.symm ▸ hw,hP,hge ▸ hgP⟩
theorem mandatory_propagate (A B : E→ Prop) (H : V→ Prop)
    (hsub : ∀ e,B e→ A e)
    (hlin : ∀ v, ¬H v →  ∀ e f, A e→ A f→ head e=v→ head f=v→ e=f)
    (hm : ∀ e,A e→  H (head e)→ Used tail head B H e)
    {a b : V} {P : List E} (hw : Walk tail head a b P)
    (hb : H b) (hP : ∀ f∈P,A f) (hno : ∀ f∈P,¬H (tail f))
    (e : E) (heA : A e) (hea : head e=a) :
    Used tail head B H e := by
  induction hw generalizing e with
  | nil =>
    exact hm e heA (hea.symm ▸ hb)
  | cons f hw ih =>
    have hfA := hP f (by simp)
    have hfno := hno f (by simp)
    have hfu := ih hb (fun g hg=>hP g (List.mem_cons_of_mem _ hg))
      (fun g hg=>hno g (List.mem_cons_of_mem _ hg)) f hfA rfl
    exact used_predecessor tail head A B H hsub e f heA hea hfno
      (fun g hg hgf=>hlin _ hfno g e hg heA hgf hea) hfu
theorem mandatory_head_implies_minimal (A : E→ Prop) (H : V→ Prop)
    (hA : Strong tail head A) (r : V) (hr : H r)
    (hlin : ∀ v, ¬H v →  ∀ e f, A e→ A f→ head e=v→ head f=v→ e=f)
    (hm : ∀ e,A e→  H (head e)→ ∀ B : E→ Prop, (∀ e,B e→ A e) → 
      Connects tail head B H →  B e) :
    MinimalConnects tail head A H := by
  refine ⟨fun a b _ _ => hA a b,?_⟩
  intro B hsub hB e he
  have hu := used_connects tail head B H hB
  have hsu : ∀ e, Used tail head B H e→ A e := fun e he=>hsub e (used_subset tail head B H e he)
  have hm' : ∀ e,A e→  H (head e)→ Used tail head B H e :=
    fun e he heH => hm e he heH _ hsu hu
  obtain ⟨P,hw,hP⟩ := hA (head e) r
  obtain ⟨P,hret,hmin⟩ := min_return tail head H A (head e) ⟨P,r,hr,hw,hP⟩
  have hno := (min_return_shape tail head H A hret hmin).1
  obtain ⟨b,hb,hw,hP⟩ := hret
  exact used_subset tail head B H e (mandatory_propagate tail head A B H hsub hlin hm' hw hb hP hno e he rfl)
theorem mandatory_of_split (A : E→ Prop) (H S K D : V→ Prop)
    (e : E) (_he : A e) (hstrong : Strong tail head A)
    (hS : ∃ v,H v ∧ S v) (hKD : ∀ v,D v→  K v) (hKS : ∀ v,K v→ ¬S v)
    (het : K (tail e) ∧ ¬D (tail e)) (heh : D (head e) ∧ H (head e))
    (huniq : ∀ f g, A f→ A g→ ¬K (tail f)→  K (head f)→ ¬K (tail g)→  K (head g)→ f=g)
    (hsplit : ∀ f,A f→  K (tail f)→  K (head f)→ 
      (D (tail f) ∧ ¬D (head f) ∨ ¬D (tail f) ∧ D (head f))→  f=e)
    (B : E→ Prop) (hsub : ∀ f,B f→ A f) (hB : Connects tail head B H) :
    B e := by
  classical
  obtain ⟨a,haH,haS⟩ := hS
  have haK : ¬K a := fun h=>hKS a h haS
  let L := fun v => K v ∧ ¬D v
  obtain ⟨P,hw,hP⟩ := hstrong a (tail e)
  obtain ⟨f,hf,hft,hfh⟩ := exit_edge tail head (fun v=>¬L v) hw
    (fun hv=>haK hv.1) (by simp [L,het.1,het.2])
  have hfL : L (head f) := Classical.byContradiction hfh
  have hfA := hP f hf
  have hftK : ¬K (tail f) := by
    intro hk
    have hd : D (tail f) := by
      apply Classical.byContradiction
      intro hn
      exact hft ⟨hk,hn⟩
    have heq := hsplit f hfA hk hfL.1 (Or.inl ⟨hd,hfL.2⟩)
    subst f
    exact het.2 hd
  have henterD : ∀ g,A g→ ¬D (tail g)→  D (head g)→  g=e := by
    intro g hg hgt hgh
    by_cases hgK : K (tail g)
    · exact hsplit g hg hgK (hKD _ hgh) (Or.inr ⟨hgt,hgh⟩)
    · have heq := huniq g f hg hfA hgK (hKD _ hgh) hftK hfL.1
      subst g
      exact False.elim (hfL.2 hgh)
  apply Classical.byContradiction
  intro hne
  obtain ⟨P2,hw2,hP2⟩ := hB a (head e) haH heh.2
  have hn : ¬D a := fun hd=>haK (hKD a hd)
  have hh := walk_closed tail head hw2 (C:=fun v=>¬D v)
    (fun g hg hgt => fun hgh=>hne ((henterD g (hsub g (hP2 g hg)) hgt hgh) ▸ hP2 g hg)) hn
  exact hh heh.1
def ColorClass {C : Type w} (S : V→ Prop) (color : V→ C) (c : C) (v : V) : Prop :=
  ¬S v ∧ color v=c
theorem sumI_const {α : Type w} (U : List α) (k : Int) :
    sumI U (fun _=>k) = (U.length:Int)*k := by
  induction U with
  | nil => simp [sumI]
  | cons a U ih =>
    simp only [sumI,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *
    rw [ih,Int.add_mul]
    omega
theorem class_entry_sum {C : Type u} (U : List E) (Cs : List C) (S : V→ Prop)
    (color : V→ C) (hCs : Cs.Nodup) (hcover : ∀ v,¬S v→  color v∈Cs)
    (hstable : ∀ e∈U,¬S (tail e)→ ¬S (head e)→  color (tail e)=color (head e)) :
    sumI Cs (fun c=>rho tail head U (ColorClass S color c)) =
      sumI U (leave tail head S) := by
  unfold rho
  rw [sumI_swap]
  apply sumI_congr
  intro e he
  by_cases ht : S (tail e)
  · by_cases hh : S (head e)
    · have hz : ∀ c∈Cs, enter tail head (ColorClass S color c) e=0 := by
        intro c hc
        simp [enter,ColorClass,ind,hh]
      rw [sumI_congr hz,sumI_zero]
      simp [leave,ind,hh]
    · have hz : ∀ c∈Cs, enter tail head (ColorClass S color c) e=ind (c=color (head e)) := by
        intro c hc
        simp [enter,ColorClass,ind,ht,hh,eq_comm]
      rw [sumI_congr hz,sumI_indicator_eq Cs hCs]
      simp [ind,hcover _ hh,leave,ht,hh]
  · by_cases hh : S (head e)
    · have hz : ∀ c∈Cs, enter tail head (ColorClass S color c) e=0 := by
        intro c hc
        simp [enter,ColorClass,ind,hh]
      rw [sumI_congr hz,sumI_zero]
      simp [leave,ind,ht]
    · have h := hstable e he ht hh
      have hz : ∀ c∈Cs, enter tail head (ColorClass S color c) e=0 := by
        intro c hc
        simp [enter,ColorClass,ind,ht,hh,h]
      rw [sumI_congr hz,sumI_zero]
      simp [leave,ind,ht]
theorem tight_classes_unique_entries {C : Type u} (U : List E) (L : List V) (Cs : List C)
    (hU : U.Nodup) (hL : L.Nodup) (hcoverL : ∀ v : V,v∈L)
    (S : V→ Prop) (hS : ∃ v,S v) (color : V→ C)
    (hCs : Cs.Nodup) (hcover : ∀ v,¬S v→  color v∈Cs)
    (hcolor : ∀ c∈Cs, ∃ v,ColorClass S color c v)
    (hstable : ∀ e∈U,¬S (tail e)→ ¬S (head e)→  color (tail e)=color (head e))
    (hstrong : Strong tail head (fun e=>e∈U))
    (cap : V→ Nat) (hcap : ∀ v,outdegree tail U v≤ cap v)
    (htight : sumI L (maskI S (fun v=>(cap v:Int)))=(Cs.length:Int)) :
    ∀ c∈Cs, ∃ e∈U, Enters tail head (ColorClass S color c) e ∧
      ∀ f∈U, Enters tail head (ColorClass S color c) f →  f=e := by
  have hlow : ∀ c∈Cs, 1≤ rho tail head U (ColorClass S color c) := by
    intro c hc
    obtain ⟨v,hv⟩ := hS
    exact incoming_pos tail head U (ColorClass S color c) (hcolor c hc) ⟨v,fun h=>h.1 hv⟩ hstrong
  have htotal := class_entry_sum tail head U Cs S color hCs hcover hstable
  have hleave : sumI U (leave tail head S) ≤  sumI U (fun e=>ind (S (tail e))) := by
    apply sumI_le
    intro e he
    by_cases ht : S (tail e)  <;> by_cases hh : S (head e)  <;> simp [leave,ind,ht,hh]
  rw [←masked_outdegree_eq tail U L hL hcoverL S] at hleave
  have hup : sumI L (maskI S (outdegree tail U))≤ sumI L (maskI S (fun v=>(cap v:Int))) := by
    apply sumI_le
    intro v hv
    by_cases hh : S v
    · simpa [maskI,hh] using hcap v
    · simp [maskI,hh]
  have hbound : sumI Cs (fun c=>rho tail head U (ColorClass S color c)) ≤  (Cs.length:Int) := by omega
  intro c hc
  have h1 : rho tail head U (ColorClass S color c)=1 := by
    have hl := hlow c hc
    apply Int.le_antisymm _ hl
    apply Int.le_of_not_gt
    intro hh
    have hlt := sumI_strict Cs (fun _=>1) (fun c=>rho tail head U (ColorClass S color c)) hlow c hc hh
    rw [sumI_const] at hlt
    simp at hlt
    omega
  exact unique_entrant tail head U hU _ h1
theorem indicator_unique_count (U : List E) (hU : U.Nodup) (P : E →  Prop)
    (e : E) (he : e∈U) (hp : P e) (hu : ∀ f∈U,P f→  f=e) :
    sumI U (fun f=>ind (P f))=1 := by
  classical
  have hc : ∀ f∈U,ind (P f)=ind (f=e) := by
    intro f hf
    by_cases h : P f
    · have heq := hu f hf h
      simp [ind,heq,hp]
    · have hne : f≠e := fun h' => h (h'.symm ▸ hp)
      simp [ind,h,hne]
  rw [sumI_congr hc,sumI_indicator_eq U hU]
  simp [ind,he]
theorem indicator_two_lower (U : List E) (hU : U.Nodup) (P : E→ Prop)
    (e f : E) (he : e∈U) (hf : f∈U) (hp : P e) (hq : P f)
    (hne : e≠f) : 2≤ sumI U (fun g=>ind (P g)) := by
  classical
  have hle : ∀ g∈U,ind (g=e)≤  ind (P g) := by
    intro g hg
    by_cases hx : g=e
    · subst g
      simp [ind,hp]
    · by_cases h : P g  <;> simp [ind,hx,h]
  have hlt : ind (f=e)<  ind (P f) := by simp [ind,hne.symm,hq]
  have hs := sumI_strict U _ _ hle f hf hlt
  rw [sumI_indicator_eq U hU] at hs
  simp [ind,he] at hs
  simp only [ind]
  omega
theorem indicator_pos_of_witness (U : List E) (P : E→ Prop) (e : E) (he : e∈U) (hp : P e) :
    1≤ sumI U (fun f=>ind (P f)) := by
  classical
  have hle : ∀ f∈U,(0:Int)≤  ind (P f) := by
    intro f hf
    by_cases h : P f  <;> simp [ind,h]
  have hlt : (0:Int)<  ind (P e) := by simp [ind,hp]
  have hs := sumI_strict U _ _ hle e he hlt
  rw [sumI_zero] at hs
  omega
theorem strong_inout_pos (U : List E) (hstrong : Strong tail head (fun e=>e∈U))
    (v w : V) (hne : v≠w) :
    1≤ outdegree tail U v ∧ 1≤ outdegree head U v := by
  classical
  obtain ⟨P,hw,hP⟩ := hstrong v w
  obtain ⟨e,he,het,heh⟩ := exit_edge tail head (fun z=>z=v) hw rfl hne.symm
  obtain ⟨Q,hq,hQ⟩ := hstrong w v
  obtain ⟨f,hf,hft,hfh⟩ := exit_edge tail head (fun z=>z≠v) hq hne.symm (by simp)
  exact ⟨indicator_pos_of_witness U _ e (hP e he) het,
    indicator_pos_of_witness U _ f (hQ f hf) (Classical.byContradiction hfh)⟩
theorem tight_classes_saturate {C : Type u} (U : List E) (L : List V) (Cs : List C)
    (hL : L.Nodup) (hcoverL : ∀ v : V,v∈L)
    (S : V→ Prop) (hS : ∃ v,S v) (color : V→ C)
    (hCs : Cs.Nodup) (hcover : ∀ v,¬S v→  color v∈Cs)
    (hcolor : ∀ c∈Cs, ∃ v,ColorClass S color c v)
    (hstable : ∀ e∈U,¬S (tail e)→ ¬S (head e)→  color (tail e)=color (head e))
    (hstrong : Strong tail head (fun e=>e∈U))
    (cap : V→ Nat) (hcap : ∀ v,outdegree tail U v≤ cap v)
    (htight : sumI L (maskI S (fun v=>(cap v:Int)))=(Cs.length:Int)) :
    ∀ v,S v→ outdegree tail U v=cap v := by
  classical
  have hlow : ∀ c∈Cs, 1≤ rho tail head U (ColorClass S color c) := by
    intro c hc
    obtain ⟨v,hv⟩ := hS
    exact incoming_pos tail head U (ColorClass S color c) (hcolor c hc) ⟨v,fun h=>h.1 hv⟩ hstrong
  have hsum := sumI_le Cs (fun _=>1) (fun c=>rho tail head U (ColorClass S color c)) hlow
  rw [sumI_const] at hsum
  simp at hsum
  rw [class_entry_sum tail head U Cs S color hCs hcover hstable] at hsum
  have hleave : sumI U (leave tail head S) ≤  sumI U (fun e=>ind (S (tail e))) := by
    apply sumI_le
    intro e he
    by_cases ht : S (tail e)  <;> by_cases hh : S (head e)  <;> simp [leave,ind,ht,hh]
  rw [←masked_outdegree_eq tail U L hL hcoverL S] at hleave
  have hle : ∀ v∈L,maskI S (outdegree tail U) v≤ maskI S (fun v=>(cap v:Int)) v := by
    intro v hv
    by_cases hh : S v
    · simpa [maskI,hh] using hcap v
    · simp [maskI,hh]
  intro v hv
  apply Int.le_antisymm (hcap v)
  apply Classical.byContradiction
  intro hh
  have hlt : maskI S (outdegree tail U) v <  maskI S (fun v=>(cap v:Int)) v := by
    have h : outdegree tail U v< (cap v:Int) := by omega
    simpa [maskI,hv] using h
  have hstrict := sumI_strict L _ _ hle v (hcoverL v) hlt
  omega
theorem tight_split_impossible {C : Type u} (U : List E) (L : List V)
    (hU : U.Nodup) (hL : L.Nodup) (hcoverL : ∀ v : V,v∈L)
    (r w : V) (hrw : r≠w) (d : Nat) (hd : 2≤ d)
    (cap : V→ Nat) (hc : ∀ v,v≠r→  cap v=d)
    (hstrong : Strong tail head (fun e=>e∈U))
    (hcap : ∀ v,outdegree tail U v≤ cap v)
    (hwitness : ∀ e∈U,∃ (S : V→ Prop) (Cs : List C) (color : V→ C) (D : V→ Prop),
      (∃ v,S v) ∧ ¬S (tail e) ∧ ¬S (head e) ∧ Cs.Nodup ∧
      (∀ v,¬S v→  color v∈Cs) ∧
      (∀ c∈Cs,∃ v,ColorClass S color c v) ∧
      (∀ f∈U,¬S (tail f)→ ¬S (head f)→  color (tail f)=color (head f)) ∧
      sumI L (maskI S (fun v=>(cap v:Int)))=(Cs.length:Int) ∧
      (∀ v,D v→ ColorClass S color (color (head e)) v) ∧
      ¬D (tail e) ∧ D (head e) ∧
      (∀ f∈U,ColorClass S color (color (head e)) (tail f)→ 
        ColorClass S color (color (head e)) (head f)→ 
        (D (tail f) ∧ ¬D (head f) ∨ ¬D (tail f) ∧ D (head f))→  f=e)) :
    False := by
  classical
  let A : E→ Prop := fun e=>e∈U
  let H : V→ Prop := fun v=>v=r ∨ outdegree tail U v≥ 2 ∨ outdegree head U v≥ 2
  have hrH : H r := Or.inl rfl
  have hpos : ∀ v,1≤ outdegree tail U v ∧ 1≤ outdegree head U v := by
    intro v
    by_cases h : v=r
    · subst v
      exact strong_inout_pos tail head U hstrong r w hrw
    · exact strong_inout_pos tail head U hstrong v r h
  have hlin : ∀ v,¬H v→ ∀ e f,A e→ A f→ head e=v→ head f=v→ e=f := by
    intro v hv e f he hf het hft
    apply Classical.byContradiction
    intro hne
    have hh := indicator_two_lower U hU (fun g=>head g=v) e f he hf het hft hne
    exact hv (Or.inr (Or.inr hh))
  have sat : ∀ (S : V→ Prop) (Cs : List C) (color : V→ C),
      (∃ v,S v) →  Cs.Nodup → 
      (∀ v,¬S v→  color v∈Cs) → 
      (∀ c∈Cs,∃ v,ColorClass S color c v) → 
      (∀ f∈U,¬S (tail f)→ ¬S (head f)→  color (tail f)=color (head f)) → 
      sumI L (maskI S (fun v=>(cap v:Int)))=(Cs.length:Int) → 
      ∀ v,S v→  H v := by
    intro S Cs color hS hCs hcover hcolor hstable htight v hv
    by_cases heq : v=r
    · exact Or.inl heq
    · have hh := tight_classes_saturate tail head U L Cs hL hcoverL S hS color hCs hcover hcolor hstable hstrong cap hcap htight v hv
      rw [hc v heq] at hh
      exact Or.inr (Or.inl (by omega))
  obtain ⟨P,hw,hP⟩ := hstrong r w
  obtain ⟨e,he,het,heh⟩ := exit_edge tail head (fun v=>v=r) hw rfl hrw.symm
  obtain ⟨S,Cs,color,D,hS,hsT,hsH,hCs,hcover,hcolor,hstable,htight,hKD,hnotD,hD,hsplit⟩ := hwitness e (hP e he)
  obtain ⟨z,hz⟩ := hS
  have hzH := sat S Cs color ⟨z,hz⟩ hCs hcover hcolor hstable htight z hz
  have hzr : z≠r := by
    intro hh
    rw [het] at hsT
    exact hsT (hh ▸ hz)
  have hm : ∀ e,A e→  H (head e)→ ∀ B : E→ Prop,(∀ f,B f→ A f)→ Connects tail head B H→ B e := by
    intro e he heH B hsub hB
    obtain ⟨S,Cs,color,D,hS,hsT,hsH,hCs,hcover,hcolor,hstable,htight,hKD,hnotD,hD,hsplit⟩ := hwitness e he
    let K := ColorClass S color (color (head e))
    obtain ⟨a,ha⟩ := hS
    have haH := sat S Cs color ⟨a,ha⟩ hCs hcover hcolor hstable htight a ha
    obtain ⟨j,hj,hjK,huniq⟩ := tight_classes_unique_entries tail head U L Cs hU hL hcoverL S ⟨a,ha⟩ color hCs hcover hcolor hstable hstrong cap hcap htight (color (head e)) (hcover _ hsH)
    have hKt : K (tail e) := ⟨hsT,hstable e he hsT hsH⟩
    apply mandatory_of_split tail head A H S K D e he hstrong ⟨a,haH,ha⟩ hKD (fun v hv=>hv.1) ⟨hKt,hnotD⟩ ⟨hD,heH⟩ _ hsplit B hsub hB
    intro f g hf hg hft hfh hgt hgh
    exact (huniq f hf ⟨hft,hfh⟩).trans (huniq g hg ⟨hgt,hgh⟩).symm
  have hmin := mandatory_head_implies_minimal tail head A H hstrong r hrH hlin hm
  obtain ⟨x,hxH,hxr,ein,eout,hin,hout,heit,heot,hui,huo⟩ :=
    one_linear_retained tail head L hcoverL r z hzr H hrH hzH A hstrong hmin
  have hi : outdegree head U x=1 :=
    indicator_unique_count U hU (fun e=>head e=x) ein hin heit hui
  have ho : outdegree tail U x=1 :=
    indicator_unique_count U hU (fun e=>tail e=x) eout hout heot huo
  rcases hxH with hx|hx|hx
  · exact hxr hx
  · omega
  · omega
end DirectedEar















namespace ToughOrientation
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def cut (A : Finset V) : Finset (V×V) := (A ×ˢ Aᶜ).filter (fun z => G.Adj z.1 z.2)
def internal (A : Finset V) : Finset (V×V) := (A ×ˢ A).filter (fun z => G.Adj z.1 z.2)
def degreePairs (A : Finset V) : Finset (V×V) := (A ×ˢ Finset.univ).filter (fun z => G.Adj z.1 z.2)
def cls {C : Type} [DecidableEq C] (S : Finset V) (f : V→ C) (c : C) : Finset V :=
  Sᶜ.filter (fun v => f v=c)
theorem degree_card (A : Finset V) : (degreePairs G A).card = ∑ v∈A,G.degree v := by
  classical
  let f : V →  Finset (V×V) := fun v => (G.neighborFinset v).image (fun w => (v,w))
  have heq : degreePairs G A = A.biUnion f := by
    ext ⟨x,y⟩
    simp only [degreePairs, mem_filter, mem_product, mem_univ, and_true, mem_biUnion, f, mem_image, G.mem_neighborFinset]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨x,hx,y,hy,rfl⟩
    · rintro ⟨v,hv,w,hw,h⟩
      cases h
      exact ⟨hv,hw⟩
  have hd : (↑A : Set V).PairwiseDisjoint f := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,he⟩ := mem_image.mp hz
    obtain ⟨b,hb,he'⟩ := mem_image.mp hz'
    exact hxy (congrArg Prod.fst (he.trans he'.symm))
  rw [heq, card_biUnion hd]
  apply sum_congr rfl
  intro v hv
  dsimp [f]
  rw [card_image_of_injective _ (show Function.Injective (fun w : V => (v,w)) from fun a b h => congrArg Prod.snd h), G.card_neighborFinset_eq_degree]
theorem partition_degree (A : Finset V) : (internal G A).card + (cut G A).card = ∑ v∈A,G.degree v := by
  have h : internal G A ∪ cut G A = degreePairs G A := by
    ext ⟨x,y⟩
    simp only [internal,cut,degreePairs,mem_union,mem_filter,mem_product,mem_compl,mem_univ,and_true]
    by_cases hy : y∈A  <;> simp [hy]
  have hd : Disjoint (internal G A) (cut G A) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (mem_compl.mp (mem_product.mp (mem_filter.mp hz').1).2) (mem_product.mp (mem_filter.mp hz).1).2
  rw [←card_union_of_disjoint hd,h,degree_card]
theorem color_cut_bound {C : Type} [DecidableEq C] (S : Finset V) (f : V→ C)
    (hne : S.Nonempty)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (cut G A).card)
    (hstable : ∀ x y : V, x∉S →  y∉S →  G.Adj x y →  f x = f y) :
    2*(Sᶜ.image f).card ≤  (cut G S).card := by
  classical
  let L := Sᶜ.image f
  let A := cls S f
  let B := L.biUnion (fun c => cut G (A c))
  have hdisj : (↑L : Set C).PairwiseDisjoint (fun c => cut G (A c)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    have h1 : f z.1=a := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hza).1).1).2
    have h2 : f z.1=b := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzb).1).1).2
    exact hab (h1.symm.trans h2)
  have hlow : 2*L.card≤ B.card := by
    dsimp [B]
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ c∈L, 2≤ (cut G (A c)).card := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      apply hcut
      · exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      · obtain ⟨y,hy⟩ := hne
        intro hh
        have hmem : y ∈ A (f x) := hh.symm ▸ Finset.mem_univ y
        exact (mem_compl.mp (mem_filter.mp hmem).1) hy
    calc 2*L.card = ∑ c∈L, 2 := by simp [Nat.mul_comm]
      _ ≤  ∑ c∈L, (cut G (A c)).card := Finset.sum_le_sum hterm
  have hsub : B.image Prod.swap ⊆ cut G S := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc,hw⟩ := mem_biUnion.mp hw
    have hh := mem_filter.mp hw
    have hp := mem_product.mp hh.1
    have hx := mem_filter.mp hp.1
    have hy : w.2∈S := by
      by_contra h
      have he := hstable _ _ (mem_compl.mp hx.1) h hh.2
      exact (mem_compl.mp hp.2) (mem_filter.mpr ⟨mem_compl.mpr h,he.symm.trans hx.2⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx.1⟩,hh.2.symm⟩
  have hb : (B.image Prod.swap).card=B.card := card_image_of_injective _ Prod.swap_injective
  have h := card_le_card hsub
  dsimp [L] at hlow
  omega

noncomputable def comps (S : Finset V) : Nat :=
  Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent
theorem component_cut_bound (S : Finset V) (hne : S.Nonempty)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (cut G A).card) :
    2*comps G S ≤  (cut G S).card := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  let f : V →  Option H.ConnectedComponent := fun x =>
    if h : x ∈ ((S : Set V)ᶜ) then some (H.connectedComponentMk ⟨x,h⟩) else none
  have hstable : ∀ x y : V, x∉S →  y∉S →  G.Adj x y →  f x=f y := by
    intro x y hx hy he
    have hx' : x∈((S:Set V)ᶜ) := hx
    have hy' : y∈((S:Set V)ᶜ) := hy
    have hadj : H.Adj ⟨x,hx'⟩ ⟨y,hy'⟩ := he
    simp only [f,dif_pos hx',dif_pos hy',Option.some.injEq]
    exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have heq : Sᶜ.image f = Finset.univ.image (Option.some : H.ConnectedComponent →  Option H.ConnectedComponent) := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      have hx' : x∈((S:Set V)ᶜ) := Finset.mem_compl.mp hx
      simp only [f,dif_pos hx']
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · intro hc
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨x,rfl⟩ := Quot.exists_rep c
      refine Finset.mem_image.mpr ⟨x.val,Finset.mem_compl.mpr x.property,?_⟩
      simp only [f,dif_pos x.property]
      rfl
  have hcard : (Sᶜ.image f).card=comps G S := by
    rw [heq,Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_univ]
    unfold comps
    rw [Nat.card_eq_fintype_card]
  have h := color_cut_bound G S f hne hcut hstable
  rwa [hcard] at h
noncomputable def internalEdges (S : Finset V) : Nat := by
  classical
  exact (G.induce (S:Set V)).edgeFinset.card
omit [Fintype V] in
theorem internal_twice (S : Finset V) : 2*internalEdges G S = (internal G S).card := by
  classical
  let H := G.induce (S:Set V)
  let E : Finset ({v // v ∈ (S:Set V)} × {v // v ∈ (S:Set V)}) :=
    Finset.univ.filter (fun z => H.Adj z.1 z.2)
  let f : {v // v ∈ (S:Set V)} × {v // v ∈ (S:Set V)} →  V×V := fun z => (z.1.val,z.2.val)
  have hf : Function.Injective f := fun a b h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have heq : E.image f = internal G S := by
    ext ⟨x,y⟩
    simp only [E,mem_image,mem_filter,mem_univ,true_and,internal,mem_product]
    constructor
    · rintro ⟨⟨u,v⟩,huv,h⟩
      change (u.val,v.val)=(x,y) at h
      cases h
      exact ⟨⟨u.property,v.property⟩,huv⟩
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),ha,rfl⟩
  rw [←heq,card_image_of_injective _ hf]
  exact H.two_mul_card_edgeFinset
theorem frank_degree_bound (S : Finset V) (hne : S.Nonempty)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (cut G A).card)
    (u : V→ Nat) (hdeg : ∑ v∈S, G.degree v ≤  2*(∑ v∈S, u v)+1) :
    internalEdges G S + comps G S ≤  ∑ v∈S, u v := by
  have h1 := component_cut_bound G S hne hcut
  have h2 := internal_twice G S
  have h3 := partition_degree G S
  omega
theorem degree_threshold_arith (d Δ β q s : Nat) (hd : 2≤ d)
    (hβ : β≤ d-1) (hβq : β≤ q) (hΔ : 3*Δ≤ 5*d+2) (hs : 3≤ s) :
    Δ*s+2*β ≤  2*d*s+q+1 := by
  have hD : Δ≤ 2*d := by omega
  have h : d-2≤ 3*(2*d-Δ) := by omega
  have hm := Nat.mul_le_mul_left (2*d-Δ) hs
  have he : (2*d-Δ)*s + Δ*s = 2*d*s := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hD]
  rw [Nat.mul_comm (2*d-Δ) 3] at hm
  omega
theorem frank_endblock_large (S : Finset V) (r : V) (d Δ β q : Nat)
    (hd : 2≤ d) (hβ : β≤ d-1) (hβq : β≤ q) (hΔ : 3*Δ≤ 5*d+2)
    (hs : 3≤ S.card) (hr : r∈S)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (cut G A).card)
    (hdeg : ∀ v∈S, G.degree v≤ Δ) (hroot : G.degree r+q≤ Δ) :
    internalEdges G S + comps G S ≤  ∑ v∈S, (if v=r then d-β else d) := by
  classical
  have hsd : ∑ v∈S, G.degree v + q ≤  Δ*S.card := by
    have h1 : ∑ v∈S.erase r, G.degree v ≤  ∑ _v∈S.erase r, Δ :=
      sum_le_sum (fun v hv => hdeg v (mem_of_mem_erase hv))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hr] at h1
    have h2 := sum_erase_add _ (fun v => G.degree v) hr
    have h3 : (S.card-1)*Δ+Δ = Δ*S.card := by
      rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤ S.card),Nat.mul_comm]
    omega
  have hu : (∑ v∈S, (if v=r then d-β else d)) + β = d*S.card := by
    rw [←sum_erase_add _ (fun v => if v=r then d-β else d) hr]
    have h : ∑ v∈S.erase r, (if v=r then d-β else d) = ∑ _v∈S.erase r, d :=
      sum_congr rfl (fun v hv => if_neg (ne_of_mem_erase hv))
    rw [h,sum_const,smul_eq_mul,card_erase_of_mem hr,if_pos rfl]
    have h1 : (S.card-1)*d+d=d*S.card := by
      rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤ S.card),Nat.mul_comm]
    omega
  have h := degree_threshold_arith d Δ β q S.card hd hβ hβq hΔ hs
  apply frank_degree_bound G S ⟨r,hr⟩ hcut
  rw [Nat.mul_assoc] at h
  omega
theorem cover_pair_colors {C : Type} [DecidableEq C] (r x : V) (hrx : r≠x)
    (f : V→ C) (hstable : ∀ u v : V, u∉({r,x}:Finset V) →  v∉({r,x}:Finset V) → 
      G.Adj u v →  f u=f v)
    (hconn : (G.induce ({x} : Set V)ᶜ).Preconnected)
    (c : C) (hc : c∈({r,x}:Finset V)ᶜ.image f) :
    ∃ y : V, y∉({r,x}:Finset V) ∧ G.Adj r y ∧ f y=c := by
  classical
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have hz' : z≠r ∧ z≠x := by simpa using hz
  by_contra hn
  let H := G.induce ({x} : Set V)ᶜ
  let P : {v // v∈({x}:Set V)ᶜ} →  Prop := fun v => v.val≠r ∧ f v.val=f z
  have hclosed : ∀ u v, H.Adj u v →  P u →  P v := by
    intro u v huv hu
    have hr' : v.val≠r := by
      intro h
      apply hn
      refine ⟨u.val,?_,?_,hu.2⟩
      · simp [hu.1,show u.val≠x from u.property]
      · change G.Adj u.val v.val at huv
        rw [h] at huv
        exact huv.symm
    refine ⟨hr',?_⟩
    have he := hstable u.val v.val (by simp [hu.1,show u.val≠x from u.property])
      (by simp [hr',show v.val≠x from v.property]) huv
    exact he.symm.trans hu.2
  let a : {v // v∈({x}:Set V)ᶜ} := ⟨z,hz'.2⟩
  let b : {v // v∈({x}:Set V)ᶜ} := ⟨r,hrx⟩
  have hwalk := hconn a b
  rw [SimpleGraph.reachable_eq_reflTransGen] at hwalk
  have hp : P a := ⟨hz'.1,rfl⟩
  have hprop : ∀ w, Relation.ReflTransGen H.Adj a w →  P w := by
    intro w hw
    induction hw with
    | refl => exact hp
    | tail h1 h2 ih => exact hclosed _ _ h2 ih
  exact (hprop b hwalk).1 rfl
theorem pair_component_bound (r x : V) (hrx : r≠x)
    (hconn : (G.induce ({x} : Set V)ᶜ).Preconnected) :
    comps G ({r,x}:Finset V) + (if G.Adj r x then 1 else 0) ≤  G.degree r := by
  classical
  let S := ({r,x}:Finset V)
  let H := G.induce ((S : Set V)ᶜ)
  let f : V →  Option H.ConnectedComponent := fun v =>
    if h : v ∈ ((S : Set V)ᶜ) then some (H.connectedComponentMk ⟨v,h⟩) else none
  have hstable : ∀ u v : V, u∉S →  v∉S →  G.Adj u v →  f u=f v := by
    intro u v hu hv he
    have hu' : u∈((S:Set V)ᶜ) := hu
    have hv' : v∈((S:Set V)ᶜ) := hv
    have hadj : H.Adj ⟨u,hu'⟩ ⟨v,hv'⟩ := he
    simp only [f,dif_pos hu',dif_pos hv',Option.some.injEq]
    exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have heq : Sᶜ.image f = Finset.univ.image (Option.some : H.ConnectedComponent →  Option H.ConnectedComponent) := by
    ext c
    constructor
    · intro hc
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
      have hv' : v∈((S:Set V)ᶜ) := Finset.mem_compl.mp hv
      simp only [f,dif_pos hv']
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · intro hc
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨v,rfl⟩ := Quot.exists_rep c
      refine Finset.mem_image.mpr ⟨v.val,Finset.mem_compl.mpr v.property,?_⟩
      simp only [f,dif_pos v.property]
      rfl
  have hcard : (Sᶜ.image f).card=comps G S := by
    rw [heq,Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_univ]
    unfold comps
    rw [Nat.card_eq_fintype_card]
  have hsub : Sᶜ.image f ⊆ ((G.neighborFinset r).erase x).image f := by
    intro c hc
    obtain ⟨y,hy,ha,hf⟩ := cover_pair_colors G r x hrx f hstable hconn c hc
    refine mem_image.mpr ⟨y,mem_erase.mpr ⟨?_,(G.mem_neighborFinset _ _).mpr ha⟩,hf⟩
    intro he
    exact hy (by simp [he])
  have h := (card_le_card hsub).trans card_image_le
  rw [hcard] at h
  dsimp [S] at h
  by_cases ha : G.Adj r x
  · simp only [if_pos ha]
    have hm := card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ha)
    have hpos : 0< (G.neighborFinset r).card := card_pos.mpr ⟨x,(G.mem_neighborFinset _ _).mpr ha⟩
    rw [hm] at h
    rw [←G.card_neighborFinset_eq_degree]
    omega
  · simp only [if_neg ha,Nat.add_zero]
    rw [←G.card_neighborFinset_eq_degree]
    exact h.trans (card_le_card (erase_subset _ _))
omit [Fintype V] in
theorem pair_internal (r x : V) (hrx : r≠x) :
    internalEdges G ({r,x}:Finset V) = (if G.Adj r x then 1 else 0) := by
  have h := internal_twice G ({r,x}:Finset V)
  have he : internal G ({r,x}:Finset V) =
      if G.Adj r x then ({(r,x),(x,r)} : Finset (V×V)) else ∅ := by
    ext ⟨a,b⟩
    simp only [internal,mem_filter,mem_product,mem_insert,mem_singleton]
    by_cases ha : G.Adj r x
    · simp only [if_pos ha,mem_insert,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1|h1,h2|h2⟩,hab⟩  <;> subst a  <;> subst b
        · exact False.elim (G.loopless.irrefl _ hab)
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
        · exact False.elim (G.loopless.irrefl _ hab)
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)  <;> simp [ha,ha.symm]
    · simp only [if_neg ha,notMem_empty,iff_false]
      rintro ⟨⟨h1|h1,h2|h2⟩,hab⟩  <;> subst a  <;> subst b
      · exact G.loopless.irrefl _ hab
      · exact ha hab
      · exact ha hab.symm
      · exact G.loopless.irrefl _ hab
  rw [he] at h
  by_cases ha : G.Adj r x
  · simp [ha,show (r,x)≠(x,r) from fun h => hrx (congrArg Prod.fst h)] at h
    simp [ha,h]
  · simp [ha] at h ⊢
    omega
theorem frank_pair (r x : V) (hrx : r≠x)
    (hconn : (G.induce ({x} : Set V)ᶜ).Preconnected) :
    internalEdges G ({r,x}:Finset V)+comps G ({r,x}:Finset V) ≤  G.degree r := by
  rw [pair_internal G r x hrx,Nat.add_comm]
  exact pair_component_bound G r x hrx hconn
theorem frank_endblock_all (r : V) (d Δ β q : Nat)
    (hd : 2≤ d) (hβ : β≤ d-1) (hβq : β≤ q) (hΔ : 3*Δ≤ 5*d+2)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (cut G A).card)
    (hconn : ∀ x : V, (G.induce ({x} : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v, G.degree v≤ Δ) (hroot : G.degree r+q≤ Δ) :
    ∀ S : Finset V, S.Nonempty → 
      internalEdges G S+comps G S ≤  ∑ v∈S, (if v=r then d-β else d) := by
  classical
  intro S hne
  have hΔ' : Δ≤ 2*d := by omega
  by_cases hr : r∈S
  · by_cases hs : 3≤ S.card
    · exact frank_endblock_large G S r d Δ β q hd hβ hβq hΔ hs hr hcut (fun v _ => hdeg v) hroot
    · have hpos : 1≤ S.card := card_pos.mpr hne
      rcases (show S.card=1 ∨ S.card=2 from by omega) with h1|h2
      · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
        have he : r=x := mem_singleton.mp hr
        subst x
        have hi : internalEdges G ({r}:Finset V)=0 := by
          have h := internal_twice G {r}
          have hh : internal G ({r}:Finset V) = ∅ := by
            ext ⟨a,b⟩
            simp only [internal,mem_filter,mem_product,mem_singleton,notMem_empty,iff_false]
            rintro ⟨⟨rfl,rfl⟩,ha⟩
            exact G.loopless.irrefl _ ha
          rw [hh,card_empty] at h
          omega
        have hc : comps G ({r}:Finset V)≤ 1 := by
          unfold comps
          rw [Finset.coe_singleton]
          apply Finite.card_le_one_iff_subsingleton.mpr
          constructor
          intro a b
          obtain ⟨x,rfl⟩ := Quot.exists_rep a
          obtain ⟨y,rfl⟩ := Quot.exists_rep b
          apply SimpleGraph.ConnectedComponent.sound
          exact hconn r x y
        simp [hi]
        omega
      · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
        have he : r=x ∨ r=y := by simpa using hr
        rcases he with he|he
        · subst r
          have h := frank_pair G x y hxy (hconn y)
          simp [hxy,hxy.symm]
          omega
        · subst r
          rw [Finset.pair_comm x y]
          have h := frank_pair G y x hxy.symm (hconn x)
          simp [hxy,hxy.symm]
          omega
  · apply frank_degree_bound G S hne hcut
    have h : ∑ v∈S, G.degree v ≤  ∑ v∈S, 2*(if v=r then d-β else d) := by
      apply sum_le_sum
      intro v hv
      have hne : v≠r := fun he => hr (he ▸ hv)
      rw [if_neg hne]
      exact (hdeg v).trans hΔ'
    rw [←mul_sum] at h
    omega
end ToughOrientation




namespace FGSimpleGraph
open Finset DirectedEar Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def etail (e : G.edgeSet) : V := e.val.out.1
noncomputable def ehead (e : G.edgeSet) : V := e.val.out.2
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem endpoints (e : G.edgeSet) : s(etail G e,ehead G e)=e.val := e.val.out_eq
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem endpoint_adj (e : G.edgeSet) : G.Adj (etail G e) (ehead G e) := by
  rw [←G.mem_edgeSet,endpoints]
  exact e.property
noncomputable def enum (α : Type*) [Fintype α] : List α := Finset.univ.toList
theorem enum_nodup (α : Type*) [Fintype α] : (enum α).Nodup := Finset.nodup_toList _
theorem enum_mem (α : Type*) [Fintype α] (v : α) : v∈enum α := by simp [enum]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem adj_edge (a b : V) (h : G.Adj a b) :
    ∃ e : G.edgeSet×Bool, doubleTail (etail G) (ehead G) e=a ∧
      doubleHead (etail G) (ehead G) e=b ∧ e.1.val=s(a,b) := by
  let e : G.edgeSet := ⟨s(a,b),G.mem_edgeSet.mpr h⟩
  have he : s(etail G e,ehead G e)=s(a,b) := endpoints G e
  rcases Sym2.eq_iff.mp he with h|h
  · exact ⟨(e,false),by simp [doubleTail,h.1],by simp [doubleHead,h.2],rfl⟩
  · exact ⟨(e,true),by simp [doubleTail,h.2],by simp [doubleHead,h.1],rfl⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_transport_general (H : SimpleGraph V)
    (A : G.edgeSet×Bool →  Prop)
    (hA : ∀ a b, H.Adj a b →  ∃ e, doubleTail (etail G) (ehead G) e=a ∧
      doubleHead (etail G) (ehead G) e=b ∧ A e)
    {a b : V} (hr : H.Reachable a b) :
    Reach (doubleTail (etail G) (ehead G)) (doubleHead (etail G) (ehead G)) A a b := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact reach_refl _ _ _ _
  | tail h1 h2 ih =>
    obtain ⟨e,he1,he2,heA⟩ := hA _ _ h2
    have hed := reach_edge (doubleTail (etail G) (ehead G)) (doubleHead (etail G) (ehead G)) A e heA
    rw [he1,he2] at hed
    exact reach_trans _ _ _ ih hed
omit [DecidableEq V] in
theorem undir_strong (hG : G.Preconnected) :
    UndirStrong (etail G) (ehead G) (enum G.edgeSet) := by
  intro a b
  apply reach_transport_general G G
  · intro a b ha
    obtain ⟨e,h1,h2,_⟩ := adj_edge G a b ha
    exact ⟨e,h1,h2,enum_mem _ _⟩
  · exact hG a b
omit [DecidableEq V] in
theorem no_bridge (hG : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected) :
    NoBridge (etail G) (ehead G) (enum G.edgeSet) := by
  intro e he a b
  apply reach_transport_general G (G.deleteEdges {e.val})
  · intro a b ha
    obtain ⟨h1,h2⟩ := SimpleGraph.deleteEdges_adj.mp ha
    obtain ⟨f,hf1,hf2,hf3⟩ := adj_edge G a b h1
    refine ⟨f,hf1,hf2,enum_mem _ _,?_⟩
    intro hh
    apply h2
    exact (congrArg Subtype.val hh).symm.trans hf3 |> Eq.symm |> (fun h => Set.mem_singleton_iff.mpr h)
  · exact hG e a b
omit [DecidableEq V] in
theorem induced_reach (T : V→ Prop)
    (a b : {v // ¬T v}) (hr : (G.induce {v | ¬T v}).Reachable a b) :
    Reach (doubleTail (etail G) (ehead G)) (doubleHead (etail G) (ehead G))
      (fun e => e.1∈enum G.edgeSet ∧ ¬T (doubleTail (etail G) (ehead G) e) ∧
        ¬T (doubleHead (etail G) (ehead G) e)) a.val b.val := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact reach_refl _ _ _ _
  | @tail b c h1 h2 ih =>
    have hadj : G.Adj b.val c.val := h2
    obtain ⟨e,he1,he2,_⟩ := adj_edge G _ _ hadj
    have hed := reach_edge (doubleTail (etail G) (ehead G)) (doubleHead (etail G) (ehead G))
      (fun e => e.1∈enum G.edgeSet ∧ ¬T (doubleTail (etail G) (ehead G) e) ∧
        ¬T (doubleHead (etail G) (ehead G) e)) e
      ⟨enum_mem _ _,he1.symm ▸ b.property,he2.symm ▸ c.property⟩
    rw [he1,he2] at hed
    exact reach_trans _ _ _ ih hed
noncomputable def compCount (T : V→ Prop) : Nat :=
  Nat.card (G.induce {v | ¬T v}).ConnectedComponent
theorem reps_bound (T : V→ Prop) (K : List V) (hout : ∀ v∈K,¬T v)
    (hsep : K.Pairwise (fun u v=>¬Reach (doubleTail (etail G) (ehead G))
      (doubleHead (etail G) (ehead G)) (fun e=>e.1∈enum G.edgeSet ∧
        ¬T (doubleTail (etail G) (ehead G) e) ∧ ¬T (doubleHead (etail G) (ehead G) e)) u v)) :
    K.length ≤  compCount G T := by
  classical
  let H := G.induce {v | ¬T v}
  let f : V→ Option H.ConnectedComponent := fun v => if h : ¬T v then some (H.connectedComponentMk ⟨v,h⟩) else none
  have hnodup : (K.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply hsep.imp_of_mem
    intro u v hu hv hnr hfe
    have hu' := hout u hu
    have hv' := hout v hv
    simp only [f,dif_pos hu',dif_pos hv',Option.some.injEq] at hfe
    exact hnr (induced_reach G T ⟨u,hu'⟩ ⟨v,hv'⟩ (SimpleGraph.ConnectedComponent.exact hfe))
  have hsub : (K.map f).toFinset ⊆ Finset.univ.image (Option.some : H.ConnectedComponent→ Option H.ConnectedComponent) := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    simp [f,hout v hv]
  have hh := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup,List.length_map,Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_univ] at hh
  unfold compCount
  rw [Nat.card_eq_fintype_card]
  exact hh
noncomputable def innerEdges (T : V→ Prop) : Nat := by
  classical
  exact (G.induce {v | T v}).edgeFinset.card
theorem internal_bound (T : V→ Prop) :
    innerCount (etail G) (ehead G) (enum G.edgeSet) T ≤  (innerEdges G T : Int) := by
  classical
  let A : Finset G.edgeSet := Finset.univ.filter (fun e=>T (etail G e) ∧ T (ehead G e))
  let H := G.induce {v | T v}
  let f : A→ H.edgeSet := fun e =>
    ⟨s(⟨etail G e.val,(mem_filter.mp e.property).2.1⟩,
      ⟨ehead G e.val,(mem_filter.mp e.property).2.2⟩),H.mem_edgeSet.mpr (endpoint_adj G e.val)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg (fun x : H.edgeSet => Sym2.map (fun v=>v.val) x.val) h
    simpa [f,Sym2.map_mk,endpoints] using hh
  have hbound := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,←SimpleGraph.edgeFinset_card] at hbound
  have heq : innerCount (etail G) (ehead G) (enum G.edgeSet) T=(A.card:Int) := by
    unfold innerCount
    rw [←filter_count_int]
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (enum_nodup G.edgeSet))]
    rw [List.toFinset_filter]
    simp [enum,A]
  rw [heq]
  exact_mod_cast hbound
theorem capSum_eq (T : V→ Prop) (cap : V→ Nat) :
    sumI (enum V) (maskI T (fun v=>(cap v:Int))) =
      ∑ v∈Finset.univ.filter T, (cap v:Int) := by
  classical
  unfold sumI
  rw [←List.sum_toFinset _ (enum_nodup V)]
  rw [Finset.sum_filter]
  simp only [enum,Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hh : T v  <;> simp [maskI,hh]
theorem actualCap_sepCap (cap : V→ Nat)
    (hc : ∀ T : V→ Prop, (∃ v,T v) → 
      (innerEdges G T : Int) + compCount G T ≤  ∑ v∈Finset.univ.filter T, (cap v:Int)) :
    SepCap (etail G) (ehead G) (enum G.edgeSet) (enum V) cap := by
  classical
  intro T K hT hout hsep
  have h1 := internal_bound G T
  have h2 : (K.length : Int) ≤  compCount G T := by exact_mod_cast reps_bound G T K hout hsep
  have h3 := hc T hT
  rw [←capSum_eq T cap] at h3
  omega
theorem graph_frank_gyarfas (r : V) (cap : V→ Nat)
    (hG : G.Preconnected) (hb : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected)
    (hc : ∀ T : V→ Prop, (∃ v,T v) → 
      (innerEdges G T : Int) + compCount G T ≤  ∑ v∈Finset.univ.filter T, (cap v:Int)) :
    ∃ t h : G.edgeSet→ V, IsOrientation (etail G) (ehead G) t h ∧
      Strong t h (fun e=>e∈enum G.edgeSet) ∧
      ∀ v,outdegree t (enum G.edgeSet) v≤ cap v :=
  frank_gyarfas (etail G) (ehead G) (enum G.edgeSet) (enum V) (enum_nodup V)
    (enum_mem V) r cap (enum_nodup G.edgeSet) (undir_strong G hG) (no_bridge G hb)
    (actualCap_sepCap G cap hc)
end FGSimpleGraph



namespace FGSimpleGraph
open Finset DirectedEar Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem actual_orientation_nat (r : V) (cap : V→ Nat)
    (hG : G.Preconnected) (hb : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected)
    (hc : ∀ S : Finset V, S.Nonempty → 
      ToughOrientation.internalEdges G S + ToughOrientation.comps G S ≤  ∑ v∈S, cap v) :
    ∃ t h : G.edgeSet→ V, IsOrientation (etail G) (ehead G) t h ∧
      Strong t h (fun e=>e∈enum G.edgeSet) ∧
      ∀ v,outdegree t (enum G.edgeSet) v≤ cap v := by
  apply graph_frank_gyarfas G r cap hG hb
  intro T hT
  let S := Finset.univ.filter T
  have he : (S : Set V) = {v | T v} := by ext; simp [S]
  have hs : S.Nonempty := by obtain ⟨v,hv⟩ := hT; exact ⟨v,by simp [S,hv]⟩
  have hh := hc S hs
  unfold ToughOrientation.internalEdges ToughOrientation.comps at hh
  rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] at hh
  rw [he] at hh
  have hei : Nat.card (G.induce {v | T v}).edgeSet = innerEdges G T := by
    unfold innerEdges
    rw [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  rw [hei] at hh
  change innerEdges G T+compCount G T≤ _ at hh
  have hreal : ((innerEdges G T : Nat):Int)+(compCount G T:Int) ≤  ((∑ v∈S,cap v :Nat):Int) := by exact_mod_cast hh
  push_cast at hreal
  exact hreal
theorem bounded_endblock_orientation (r : V) (d Δ β q : Nat)
    (hd : 2≤ d) (hβ : β≤ d-1) (hβq : β≤ q) (hΔ : 3*Δ≤ 5*d+2)
    (hG : G.Preconnected) (hb : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected)
    (hcut : ∀ A : Finset V, A.Nonempty →  A≠Finset.univ →  2≤ (ToughOrientation.cut G A).card)
    (hconn : ∀ x : V, (G.induce ({x} : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v,G.degree v≤ Δ) (hroot : G.degree r+q≤ Δ) :
    ∃ t h : G.edgeSet→ V, IsOrientation (etail G) (ehead G) t h ∧
      Strong t h (fun e=>e∈enum G.edgeSet) ∧
      ∀ v,outdegree t (enum G.edgeSet) v≤ (if v=r then d-β else d) :=
  actual_orientation_nat G r (fun v=>if v=r then d-β else d) hG hb
    (ToughOrientation.frank_endblock_all G r d Δ β q hd hβ hβq hΔ hcut hconn hdeg hroot)
end FGSimpleGraph

namespace FGSimpleGraph
open Finset DirectedEar Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def componentSet (S : V→ Prop)
    (c : (G.induce {v | ¬ S v}).ConnectedComponent) : Set V :=
  {v | ∃ h : ¬ S v, (G.induce {v | ¬ S v}).connectedComponentMk ⟨v,h⟩ = c}
theorem componentSet_inj (S : V→ Prop) :
    Function.Injective (componentSet G S) := by
  intro c d hcd
  obtain ⟨a, rfl⟩ := Quot.exists_rep c
  have ha : a.val ∈ componentSet G S ((G.induce {v | ¬ S v}).connectedComponentMk a) :=
    ⟨a.property,rfl⟩
  change a.val ∈ componentSet G S (Quot.mk _ a) at ha
  rw [hcd] at ha
  obtain ⟨h,he⟩ := ha
  exact he
noncomputable def colorSet (S : V→ Prop) (v : V) : Set V :=
  if h : ¬ S v then componentSet G S ((G.induce {v | ¬ S v}).connectedComponentMk ⟨v,h⟩)
  else ∅
theorem colorSet_eq_iff (S : V→ Prop) {a b : V} (ha : ¬ S a) (hb : ¬ S b) :
    colorSet G S a = colorSet G S b ↔
      (G.induce {v | ¬ S v}).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  simp only [colorSet,dif_pos ha,dif_pos hb]
  constructor
  · intro hh
    exact SimpleGraph.ConnectedComponent.exact (componentSet_inj G S hh)
  · intro hh
    exact congrArg _ (SimpleGraph.ConnectedComponent.sound hh)
theorem colorSet_stable (S : V→ Prop) {a b : V}
    (ha : ¬ S a) (hb : ¬ S b) (he : G.Adj a b) : colorSet G S a = colorSet G S b :=
  (colorSet_eq_iff G S ha hb).mpr
    (show (G.induce {v | ¬ S v}).Adj ⟨a,ha⟩ ⟨b,hb⟩ from he).reachable
noncomputable def classEnum (S : V→ Prop) : List (Set V) :=
  (enum (G.induce {v | ¬ S v}).ConnectedComponent).map (componentSet G S)
theorem classEnum_nodup (S : V→ Prop) : (classEnum G S).Nodup := by
  unfold classEnum
  exact (enum_nodup _).map (componentSet_inj G S)
theorem classEnum_cover (S : V→ Prop) (v : V) (hv : ¬ S v) :
    colorSet G S v ∈ classEnum G S := by
  simp only [colorSet,dif_pos hv,classEnum]
  exact List.mem_map.mpr ⟨_,enum_mem _ _,rfl⟩
theorem classEnum_repr (S : V→ Prop) (c : Set V) (hc : c∈classEnum G S) :
    ∃ v, ¬S v ∧ colorSet G S v=c := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  obtain ⟨a,rfl⟩ := Quot.exists_rep j
  exact ⟨a.val,a.property,by
    have ha : ¬ S a.val := a.property
    simp only [colorSet,dif_pos ha]
    rfl⟩
theorem classEnum_length (S : V→ Prop) : (classEnum G S).length=compCount G S := by
  unfold classEnum enum compCount
  rw [List.length_map,Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]
theorem stable_color_bound {C : Type u} (S : V→ Prop) (f : V→ C)
    (h : ∀ a b, ¬S a →  ¬S b →  G.Adj a b →  f a=f b) :
    ((Finset.univ.filter (fun v=>¬S v)).image f).card ≤  compCount G S := by
  classical
  let H := G.induce {v | ¬ S v}
  let g : {v // ¬S v} →  C := fun a=>f a.val
  have along : ∀ {a b : {v // ¬S v}}, H.Reachable a b →  g a=g b := by
    intro a b p
    obtain ⟨w⟩ := p
    induction w with
    | nil => rfl
    | @cons u v w e _ ih => exact (h u.val v.val u.property v.property e).trans ih
  let F : H.ConnectedComponent→ C := Quot.lift g (fun _ _ p=>along p)
  have hs : ((Finset.univ.filter (fun v=>¬S v)).image f) ⊆ Finset.univ.image F := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨H.connectedComponentMk ⟨v,(mem_filter.mp hv).2⟩,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by
    rw [card_univ,compCount,Nat.card_eq_fintype_card]))
theorem actualColor_card (S : V→ Prop) :
    ((Finset.univ.filter fun v=>¬S v).image (colorSet G S)).card = compCount G S := by
  classical
  have h : ((Finset.univ.filter fun v=>¬S v).image (colorSet G S)) =
      (classEnum G S).toFinset := by
    ext c
    constructor
    · intro hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      exact List.mem_toFinset.mpr (classEnum_cover G S v (mem_filter.mp hv).2)
    · intro hc
      obtain ⟨v,hv,he⟩ := classEnum_repr G S c (List.mem_toFinset.mp hc)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩
  rw [h,List.toFinset_card_of_nodup (classEnum_nodup G S),classEnum_length G S]
theorem colorSet_refines (J : SimpleGraph V) [DecidableRel J.Adj] (hsub : J≤ G)
    (S : V→ Prop) {a b : V} (ha : ¬S a) (hb : ¬S b)
    (hcol : colorSet J S a=colorSet J S b) : colorSet G S a=colorSet G S b := by
  apply (colorSet_eq_iff G S ha hb).mpr
  have p := (colorSet_eq_iff J S ha hb).mp hcol
  exact SimpleGraph.Reachable.mono (fun a b he => hsub he) p
theorem oriented_endpoint_value (t h : G.edgeSet→ V)
    (hor : IsOrientation (etail G) (ehead G) t h) (e : G.edgeSet) :
    s(t e,h e)=e.val := by
  rcases hor e with hj|hj
  · simpa [hj.1,hj.2] using endpoints G e
  · rw [hj.1,hj.2,Sym2.eq_swap,endpoints G e]
theorem oriented_adj (t h : G.edgeSet→ V)
    (hor : IsOrientation (etail G) (ehead G) t h) (e : G.edgeSet) :
    G.Adj (t e) (h e) := by
  rw [←G.mem_edgeSet,oriented_endpoint_value G t h hor]
  exact e.property
theorem actual_tight_split (t h : G.edgeSet→ V)
    (hor : IsOrientation (etail G) (ehead G) t h)
    (r w : V) (hrw : r≠w) (d : Nat) (hd : 2≤ d)
    (cap : V→ Nat) (hc : ∀ v,v≠r→  cap v=d)
    (hstrong : Strong t h (fun e=>e∈enum G.edgeSet))
    (hcap : ∀ v,outdegree t (enum G.edgeSet) v≤ cap v)
    (hwit : ∀ e : G.edgeSet, ∃ S : V→ Prop,
      (∃ v,S v) ∧ ¬S (t e) ∧ ¬S (h e) ∧
      sumI (enum V) (maskI S (fun v=>(cap v:Int)))=(compCount G S:Int) ∧
      compCount G S <  compCount (G.deleteEdges {e.val}) S) : False := by
  classical
  apply tight_split_impossible t h (enum G.edgeSet) (enum V)
    (enum_nodup _) (enum_nodup _) (enum_mem V) r w hrw d hd cap hc hstrong hcap
  intro e he
  obtain ⟨S,hS,ht,hh,htight,hinc⟩ := hwit e
  let J := G.deleteEdges {e.val}
  let f := colorSet G S
  let g := colorSet J S
  let D := fun v=>¬S v ∧ g v=g (h e)
  have hge : g (t e)≠g (h e) := by
    intro heq
    have hs : ∀ a b,¬S a→ ¬S b→ G.Adj a b→ g a=g b := by
      intro a b ha hb hab
      by_cases heq' : s(a,b)=e.val
      · rw [←oriented_endpoint_value G t h hor e] at heq'
        rcases Sym2.eq_iff.mp heq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact heq
        · exact heq.symm
      · exact colorSet_stable J S ha hb (SimpleGraph.deleteEdges_adj.mpr ⟨hab,heq'⟩)
    have hb := stable_color_bound G S g hs
    have hcard := actualColor_card J S
    have hc' : compCount J S≤ compCount G S := by
      rw [←hcard]
      exact hb
    exact (not_le_of_gt hinc) hc'
  refine ⟨S,classEnum G S,f,D,hS,ht,hh,classEnum_nodup G S,
    classEnum_cover G S,classEnum_repr G S,?_,?_,?_,?_,⟨hh,rfl⟩,?_⟩
  · intro j hj hT hH
    exact colorSet_stable G S hT hH (oriented_adj G t h hor j)
  · rw [classEnum_length G S]
    exact htight
  · intro v hv
    exact ⟨hv.1,colorSet_refines G J (SimpleGraph.deleteEdges_le _) S hv.1 hh hv.2⟩
  · exact fun hD=>hge hD.2
  · intro j hj hjt hjh hcross
    by_contra hne
    have hv : s(t j,h j)≠e.val := by
      rw [oriented_endpoint_value G t h hor]
      exact fun hval=>hne (Subtype.ext hval)
    have hjg : g (t j)=g (h j) :=
      colorSet_stable J S hjt.1 hjh.1
        (SimpleGraph.deleteEdges_adj.mpr ⟨oriented_adj G t h hor j,hv⟩)
    rcases hcross with ⟨hin,hout⟩|⟨hout,hin⟩
    · exact hout ⟨hjh.1,hjg.symm.trans hin.2⟩
    · exact hout ⟨hjt.1,hjg.trans hin.2⟩
end FGSimpleGraph

namespace FGSimpleGraph
open Finset DirectedEar Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem weighted_endblock_impossible (r w : V) (hrw : r≠w)
    (d Δ β q : Nat) (hd : 2≤ d) (hβ : β≤ d-1) (hβq : β≤ q) (hΔ : 3*Δ≤ 5*d+2)
    (hG : G.Preconnected) (hb : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected)
    (hcut : ∀ A : Finset V,A.Nonempty →  A≠Finset.univ →  2≤ (ToughOrientation.cut G A).card)
    (hconn : ∀ x : V,(G.induce ({x} : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v,G.degree v≤ Δ) (hroot : G.degree r+q≤ Δ)
    (hwit : ∀ a b : V,G.Adj a b →  ∃ X : Finset V,
      X.Nonempty ∧ a∉X ∧ b∉X ∧
      ToughOrientation.comps G X = ∑ v∈X,(if v=r then d-β else d) ∧
      ToughOrientation.comps G X <  ToughOrientation.comps (G.deleteEdges {s(a,b)}) X) :
    False := by
  classical
  obtain ⟨t,h,hor,hs,hc⟩ := bounded_endblock_orientation G r d Δ β q hd hβ hβq hΔ hG hb hcut hconn hdeg hroot
  let cap := fun v : V=>if v=r then d-β else d
  apply actual_tight_split G t h hor r w hrw d hd cap (fun v hv=>by simp [cap,hv]) hs hc
  intro e
  obtain ⟨X,hX,ht,hH,he,hinc⟩ := hwit (t e) (h e) (oriented_adj G t h hor e)
  let S : V→ Prop := fun v=>v∈X
  have hXS : Finset.univ.filter S=X := by ext; simp [S]
  refine ⟨S,hX,ht,hH,?_,?_⟩
  · rw [capSum_eq S cap]
    have heq : ∀ (D : DecidablePred S), @Finset.filter V S D Finset.univ = X := by
      intro D
      ext v
      simp [S]
    rw [heq]
    change (∑ v∈X,(cap v:Int))=(ToughOrientation.comps G X:Int)
    exact_mod_cast he.symm
  · change ToughOrientation.comps G X< ToughOrientation.comps (G.deleteEdges {e.val}) X
    rwa [←oriented_endpoint_value G t h hor e]
end FGSimpleGraph

namespace FGSimpleGraph
open Finset DirectedEar Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem connected_color_constant {W C : Type*} {J : SimpleGraph W} (f : W→ C)
    (hs : ∀ a b,J.Adj a b→ f a=f b) {a b} (p : J.Reachable a b) : f a=f b := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | cons e _ ih => exact (hs _ _ e).trans ih
theorem no_bridge_of_vertex_connected
    (hG : G.Preconnected)
    (hconn : ∀ x : V,(G.induce ({x}:Set V)ᶜ).Preconnected)
    (hthird : ∀ a b : V,a≠b→ ∃ x,x≠a∧x≠b)
    (e : G.edgeSet) : (G.deleteEdges {e.val}).Preconnected := by
  classical
  let u := etail G e
  let v := ehead G e
  have huv : u≠v := (endpoint_adj G e).ne
  obtain ⟨x,hxu,hxv⟩ := hthird u v huv
  let J := G.deleteEdges {e.val}
  let g := colorSet J (fun _=>False)
  have step : ∀ a b : V,G.Adj a b→ s(a,b)≠e.val→ g a=g b := by
    intro a b hab hn
    exact colorSet_stable J _ (by simp) (by simp) (SimpleGraph.deleteEdges_adj.mpr ⟨hab,hn⟩)
  have u_eq_v : g u=g v := by
    by_cases h : g x=g u
    · have stepU : ∀ a b : ↥(({u} : Set V)ᶜ),
        (G.induce ({u} : Set V)ᶜ).Adj a b→ g a.val=g b.val := by
        intro a b hab
        apply step _ _ hab
        intro he
        have he' : s(a.val,b.val)=s(u,v) := he.trans (endpoints G e).symm
        rcases Sym2.eq_iff.mp he' with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact a.property (by simpa using ha)
        · exact b.property (by simpa using hb)
      have p := hconn u ⟨x,by simpa using hxu⟩ ⟨v,by simpa using huv.symm⟩
      have eq := connected_color_constant (fun a : ↥(({u}:Set V)ᶜ)=>g a.val) stepU p
      exact h.symm.trans eq
    · have stepV : ∀ a b : ↥(({v} : Set V)ᶜ),
        (G.induce ({v} : Set V)ᶜ).Adj a b→ g a.val=g b.val := by
        intro a b hab
        apply step _ _ hab
        intro he
        have he' : s(a.val,b.val)=s(u,v) := he.trans (endpoints G e).symm
        rcases Sym2.eq_iff.mp he' with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact b.property (by simpa using hb)
        · exact a.property (by simpa using ha)
      have p := hconn v ⟨x,by simpa using hxv⟩ ⟨u,by simpa using huv⟩
      have eq := connected_color_constant (fun a : ↥(({v}:Set V)ᶜ)=>g a.val) stepV p
      exact False.elim (h eq)
  have hs : ∀ a b,G.Adj a b →  g a=g b := by
    intro a b hab
    by_cases he : s(a,b)=e.val
    · have he' : s(a,b)=s(u,v) := he.trans (endpoints G e).symm
      rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact u_eq_v
      · exact u_eq_v.symm
    · exact step _ _ hab he
  intro a b
  have hg := connected_color_constant g hs (hG a b)
  have hp := (colorSet_eq_iff J (fun _=>False) (by simp) (by simp)).mp hg
  exact hp.map (SimpleGraph.Embedding.induce {v | ¬ (False : Prop)}).toHom
theorem cut_two_of_no_bridge (hG : G.Preconnected)
    (hb : ∀ e : G.edgeSet,(G.deleteEdges {e.val}).Preconnected)
    (A : Finset V) (hA : A.Nonempty) (hfull : A≠Finset.univ) :
    2≤ (ToughOrientation.cut G A).card := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hbA⟩ : ∃ b,b∉A := by
    by_contra hh
    push_neg at hh
    exact hfull (eq_univ_of_forall hh)
  let f : V→ Prop := fun v=>v∈A
  have hab : f a≠f b := by
    intro h
    exact hbA (Eq.mp h ha)
  have pair_mem : ∀ u v,u∈A→ v∉A→ G.Adj u v→ (u,v)∈ToughOrientation.cut G A := by
    intro u v hu hv he
    simp [ToughOrientation.cut,hu,hv,he]
  by_contra bad
  have hsmall : (ToughOrientation.cut G A).card≤ 1 := by omega
  rcases (ToughOrientation.cut G A).eq_empty_or_nonempty with hempty|hne
  · have hs : ∀ u v,G.Adj u v→ f u=f v := by
      intro u v he
      by_cases hu : u∈A <;> by_cases hv : v∈A
      · simp [f,hu,hv]
      · have hc := pair_mem u v hu hv he
        rw [hempty] at hc
        exact False.elim (notMem_empty _ hc)
      · have hc := pair_mem v u hv hu he.symm
        rw [hempty] at hc
        exact False.elim (notMem_empty _ hc)
      · simp [f,hu,hv]
    exact hab (connected_color_constant f hs (hG a b))
  · obtain ⟨⟨u,v⟩,huv⟩ := hne
    have ht : G.Adj u v := (mem_filter.mp huv).2
    let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr ht⟩
    have hs : ∀ x y,(G.deleteEdges {e.val}).Adj x y→ f x=f y := by
      intro x y he
      obtain ⟨hxy,hn⟩ := SimpleGraph.deleteEdges_adj.mp he
      by_cases hx : x∈A <;> by_cases hy : y∈A
      · simp [f,hx,hy]
      · have hp := card_le_one.mp hsmall _ (pair_mem x y hx hy hxy) _ huv
        exact False.elim (hn (by simpa [e] using congrArg (fun z : V×V=>s(z.1,z.2)) hp))
      · have hp := card_le_one.mp hsmall _ (pair_mem y x hy hx hxy.symm) _ huv
        exact False.elim (hn (by simpa [e,Sym2.eq_swap] using congrArg (fun z : V×V=>s(z.1,z.2)) hp))
      · simp [f,hx,hy]
    exact hab (connected_color_constant f hs (hb e a b))
end FGSimpleGraph


namespace FGSimpleGraph
open Finset DirectedEar Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem actual_edgeBound (a b : V) (S : V→ Prop) :
    compCount (G.deleteEdges {s(a,b)}) S ≤  compCount G S + 1 := by
  classical
  let J := G.deleteEdges {s(a,b)}
  let f := colorSet J S
  let g := fun x => if f x=f a then f b else f x
  have hs : ∀ x y, ¬S x→ ¬S y→ G.Adj x y→ g x=g y := by
    intro x y hx hy hxy
    by_cases he : s(x,y)=s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩  <;> simp [g]
    · have hh := colorSet_stable J S hx hy (SimpleGraph.deleteEdges_adj.mpr ⟨hxy,he⟩)
      have heq : f x=f y := hh
      simp only [g,heq]
  have hsub : ((Finset.univ.filter fun v=>¬S v).image f) ⊆
      insert (f a) ((Finset.univ.filter fun v=>¬S v).image g) := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    by_cases he : f v=f a
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨v,hv,if_neg he⟩))
  have hi := (card_le_card hsub).trans (card_insert_le _ _)
  have hb := stable_color_bound G S g hs
  have hfin := Nat.le_trans hi (Nat.add_le_add_right hb 1)
  have hf := actualColor_card J S
  exact hf.symm.trans_le hfin
theorem anchor_vertexConnected_impossible (r w : V) (hrw : r≠w)
    (d : Nat) (hd : 2 ≤  d)
    (hG : G.Preconnected)
    (hconn : ∀ x : V,(G.induce ({x}:Set V)ᶜ).Preconnected)
    (hthird : ∀ a b : V,a≠b→ ∃ x,x≠a ∧ x≠b)
    (hdeg : ∀ v,G.degree v≤ 2*d)
    (hwit : ∀ e : G.edgeSet, ∃ S : V→ Prop,
      (∃ v,S v) ∧ ¬S (etail G e) ∧ ¬S (ehead G e) ∧
      sumI (enum V) (maskI S (fun _=>(d:Int)))=(compCount G S:Int) ∧
      compCount G S <  compCount (G.deleteEdges {e.val}) S) :
    False := by
  classical
  have hb := no_bridge_of_vertex_connected G hG hconn hthird
  have hcut := cut_two_of_no_bridge G hG hb
  have hfg : ∀ X : Finset V,X.Nonempty →
      ToughOrientation.internalEdges G X + ToughOrientation.comps G X ≤  ∑ v∈X,d := by
    intro X hX
    apply ToughOrientation.frank_degree_bound G X hX hcut (fun _=>d)
    have hi : ∑ v∈X,G.degree v ≤  ∑ v∈X, 2*d := sum_le_sum (fun v _=>hdeg v)
    simp only [sum_const,nsmul_eq_mul] at hi ⊢
    have he : X.card * (2*d) = 2*(X.card*d) := by ac_rfl
    exact hi.trans (he.le.trans (Nat.le_succ _))
  obtain ⟨t,h,hor,hs,hc⟩ := actual_orientation_nat G r (fun _=>d) hG hb hfg
  apply actual_tight_split G t h hor r w hrw d hd (fun _=>d) (fun _ _=>rfl) hs hc
  intro e
  obtain ⟨S,hS,ht,hh,htight,hinc⟩ := hwit e
  rcases hor e with he|he
  · exact ⟨S,hS,he.1.symm ▸ ht,he.2.symm ▸ hh,htight,hinc⟩
  · exact ⟨S,hS,he.1.symm ▸ hh,he.2.symm ▸ ht,htight,hinc⟩
end FGSimpleGraph



open OMA.S_mo_210811 Finset FGSimpleGraph DirectedEar

theorem OMA.solution : OMA.R_mo_210811_R1_H2_R1_H2_R1.H1 := by
  intro m hm B inst r hG hconn hbound hdegree hA hwit hdeg
  classical
  let r0 : Fin m := ⟨0,by omega⟩
  let w : Fin m := ⟨1,by omega⟩
  let z : Fin m := ⟨2,by omega⟩
  have hrw : r0≠w := by intro he; have := congrArg Fin.val he; simp [r0,w] at this
  have hthird : ∀ a b : Fin m,a≠b→ ∃ x,x≠a∧x≠b := by
    intro a b ha
    have hrz : r0≠z := by intro he; have := congrArg Fin.val he; simp [r0,z] at this
    have hwz : w≠z := by intro he; have := congrArg Fin.val he; simp [w,z] at this
    by_cases h1 : r0=a ∨ r0=b
    · by_cases h2 : w=a ∨ w=b
      · exact ⟨z,by rcases h1 with h|h  <;> rcases h2 with q|q  <;> grind,by rcases h1 with h|h  <;> rcases h2 with q|q  <;> grind⟩
      · exact ⟨w,fun h=>h2 (Or.inl h),fun h=>h2 (Or.inr h)⟩
    · exact ⟨r0,fun h=>h1 (Or.inl h),fun h=>h1 (Or.inr h)⟩
  have hsingle : ∀ x : Fin m,(B.induce ({x}:Set (Fin m))ᶜ).Preconnected := by
    intro x a b
    let H := B.induce ({x}:Set (Fin m))ᶜ
    have hc0 := hconn x
    unfold OMA.S_mo_210811.comps at hc0
    rw [Finset.coe_singleton] at hc0
    have hc : Nat.card H.ConnectedComponent = 1 := hc0
    have hs : Subsingleton H.ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp hc.le
    exact SimpleGraph.ConnectedComponent.exact (hs.elim (H.connectedComponentMk a) (H.connectedComponentMk b))

  let v : Fin m := if r = r0 then w else r0
  have hrv : r ≠ v := by
    by_cases h : r = r0
    · simp [v,h,hrw]
    · simp [v,h]
  have hb := no_bridge_of_vertex_connected B hG.preconnected hsingle hthird
  have hcut := cut_two_of_no_bridge B hG.preconnected hb
  apply weighted_endblock_impossible B r v hrv 2 4 1 1 (by decide) (by decide) (by decide)
    (by decide) hG.preconnected hb hcut hsingle hdeg.1
  · have := hdeg.2
    omega
  · intro a b e
    obtain ⟨X,hX,ha,hb,htight,hsplit⟩ := hwit a b e
    have hnX : X.Nonempty := by
      rcases hX with h|h
      · rw [h]
        simp
      · exact card_pos.mp (by omega)
    let f : Fin m → ℕ := fun x => if x = r then 2-1 else 2
    have hcost : (∑ x∈X, f x) = X.card + (X.erase r).card := by
      by_cases hr : r∈X
      · have h : ∑ x∈X.erase r, f x = ∑ _x∈X.erase r, 2 := by
          apply sum_congr rfl
          intro x hx
          simp [f, ne_of_mem_erase hx]
        calc
          ∑ x∈X, f x = (∑ x∈X.erase r, f x) + f r := (sum_erase_add X f hr).symm
          _ = X.card + (X.erase r).card := by
            rw [h,sum_const,smul_eq_mul]
            simp only [f,if_pos rfl]
            have := card_erase_add_one hr
            omega
      · have h : ∑ x∈X, f x = ∑ _x∈X, 2 := by
          apply sum_congr rfl
          intro x hx
          have hxr : x ≠ r := fun he => hr (he ▸ hx)
          simp [f,hxr]
        rw [h,sum_const,smul_eq_mul,erase_eq_of_notMem hr]
        omega
    refine ⟨X,hnX,ha,hb,?_,?_⟩
    · change comps B X = _
      rw [hcost,htight]
    · change comps B X < comps (B.deleteEdges {s(a,b)}) X
      omega

