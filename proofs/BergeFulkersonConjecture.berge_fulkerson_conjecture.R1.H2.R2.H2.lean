import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2
-- Credit: @evstki
/-! Petersen replacement for the Berge–Fulkerson reduction. -/
open SimpleGraph BergeFulkersonConjecture Finset
open scoped Classical
namespace BergeGadget
variable {V : Type} {G : SimpleGraph V}
abbrev W (G : SimpleGraph V) := V ⊕ G.Dart × Fin 5
abbrev o (G : SimpleGraph V) (v : V) : W G := .inl v
abbrev t (d : G.Dart) (i : Fin 5) : W G := .inr (d,i)
noncomputable def k (d : G.Dart) : Fin 5 :=
  if WellOrderingRel d.fst d.snd then 1 else 2

lemma ks (d : G.Dart) : k d = 1 ∨ k d = 2 := by unfold k; split <;> simp

lemma dn (d : G.Dart) : d ≠ d.symm :=
  fun h => d.adj.ne (congrArg (fun a : G.Dart => a.fst) h)

def R : W G → W G → Prop
  | .inl _, .inl _ => False
  | .inl v, .inr (d,i) | .inr (d,i), .inl v => v = d.fst ∧ i = 0
  | .inr (d,i), .inr (e,j) =>
    (d = e ∧ (j = i + k d ∨ i = j + k d)) ∨ (e = d.symm ∧ j = i ∧ i ≠ 0)

variable {X : Type} (f : W G ≃ X)
def H : SimpleGraph X where
  Adj x y := R (f.symm x) (f.symm y)
  symm := by
    constructor
    intro x y
    generalize f.symm x = a
    generalize f.symm y = b
    rcases a with v|⟨d,i⟩ <;> rcases b with w|⟨e,j⟩ <;> simp only [R] <;> try exact id
    rintro (⟨rfl,h⟩|⟨rfl,rfl,h⟩)
    · exact Or.inl ⟨rfl,h.symm⟩
    · exact Or.inr ⟨rfl,rfl,h⟩
  loopless := by
    constructor
    intro x
    generalize f.symm x = a
    rcases a with v|⟨d,i⟩
    · exact id
    change ¬ R (t d i) (t d i)
    have hn : i ≠ i + k d := by
      rcases ks d with h|h <;> rw [h] <;> revert i <;> decide
    simp [R,hn,dn d]

lemma adj (x y : W G) : (H f).Adj (f x) (f y) ↔ R x y := by
  change R _ _ ↔ _
  simp

noncomputable def third (d : G.Dart) (i : Fin 5) : W G :=
  if i = 0 then o G d.fst else t d.symm i

lemma nbr (d : G.Dart) (i : Fin 5) (y : X) :
    (H f).Adj (f (t d i)) y ↔ y = f (third d i) ∨
      y = f (t d (i+k d)) ∨ y = f (t d (i-k d)) := by
  obtain ⟨v|⟨e,j⟩,rfl⟩ := f.surjective y
  all_goals rw [adj]; by_cases h : i = 0 <;>
    simp [third,h,R,t,o,eq_sub_iff_add_eq] <;> grind

lemma distinct (d : G.Dart) (i : Fin 5) :
    f (third d i) ≠ f (t d (i+k d)) ∧ f (third d i) ≠ f (t d (i-k d)) ∧
    f (t d (i+k d)) ≠ f (t d (i-k d)) := by
  have hn : i + k d ≠ i - k d := by
    rcases ks d with h|h <;> rw [h] <;> revert i <;> decide
  unfold third
  split <;> simp [o,t,(dn d).symm,hn]

lemma orig (v : V) (y : X) : (H f).Adj (f (o G v)) y ↔
    ∃ w, ∃ h : G.Adj v w, y = f (t (G := G) ⟨(v,w),h⟩ 0) := by
  constructor
  · obtain ⟨a|⟨d,i⟩,rfl⟩ := f.surjective y
    · rw [adj]; exact False.elim
    rw [adj]
    rintro ⟨rfl,rfl⟩
    exact ⟨d.snd,d.adj,rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact (adj f _ _).2 ⟨rfl,rfl⟩

lemma cubic [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype X]
    (hc : IsCubic G) : IsCubic (H f) := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  obtain ⟨v|⟨d,i⟩,rfl⟩ := f.surjective x
  · rw [← hc v, ← card_neighborFinset_eq_degree]
    symm
    apply card_bij (fun w hw => f (t (G := G) ⟨(v,w),(G.mem_neighborFinset v w).mp hw⟩ 0))
    · intro w hw
      exact (mem_neighborFinset _ _ _).2 ((orig f v _).2 ⟨w,_,rfl⟩)
    · intro a ha b hb h
      exact congrArg (fun p : G.Dart × Fin 5 => p.1.snd) (Sum.inr.inj (f.injective h))
    · intro y hy
      obtain ⟨w,h,rfl⟩ := (orig f v y).1 ((mem_neighborFinset _ _ _).1 hy)
      exact ⟨w,(G.mem_neighborFinset v w).2 h,rfl⟩
  obtain ⟨a,b,c⟩ := distinct f d i
  apply card_eq_three.mpr
  refine ⟨_,_,_,a,b,c,?_⟩
  ext y
  simp only [mem_neighborFinset,mem_insert,mem_singleton]
  exact nbr f d i y

lemma ring (d : G.Dart) (i : Fin 5) :
    (H f).Adj (f (t d i)) (f (t d (i+k d))) :=
  (nbr f d i _).2 (.inr (.inl rfl))

lemma spoke (d : G.Dart) (i : Fin 5) :
    (H f).Adj (f (t d i)) (f (third d i)) :=
  (nbr f d i _).2 (.inl rfl)

lemma bd (d : G.Dart) : (H f).Adj (f (o G d.fst)) (f (t d 0)) := by
  simpa [third] using (spoke f d 0).symm

lemma cross (d : G.Dart) {i : Fin 5} (h : i ≠ 0) :
    (H f).Adj (f (t d i)) (f (t d.symm i)) := by
  simpa [third,h] using spoke f d i

lemma liftEq {A : SimpleGraph V} (p : V → Prop)
    (h : ∀ x y, A.Adj x y → p x = p y) {x y} (r : A.Reachable x y) : p x = p y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons a _ ih => exact (h _ _ a).trans ih

lemma cycleEq (a : Fin 5) (ha : a = 1 ∨ a = 2) (p : Fin 5 → Prop)
    (i : Fin 5) (h : ∀ j, j ≠ i → p j = p (j+a)) : p i = p (i+a) := by
  have aux : ∀ b : Fin 5, b = 1 ∨ b = 2 → ∀ x : Fin 5,
      x+b ≠ x ∧ x+b+b ≠ x ∧ x+b+b+b ≠ x ∧ x+b+b+b+b ≠ x ∧ x+b+b+b+b+b = x := by
    decide
  obtain ⟨u,v,w,z,q⟩ := aux a ha i
  exact ((h _ u).trans ((h _ v).trans ((h _ w).trans ((h _ z).trans (congrArg p q))))).symm

lemma constantRing (a : Sym2 X) (p : X → Prop)
    (hp : ∀ x y, (H f).Adj x y → s(x,y) ≠ a → p x = p y)
    (d : G.Dart) (i : Fin 5) : p (f (t d i)) = p (f (t d 0)) := by
  let q := fun j => p (f (t d j))
  have step (j : Fin 5) : q j = q (j+k d) := by
    by_cases e : s(f (t d j),f (t d (j+k d))) = a
    · apply cycleEq _ (ks d)
      intro l hl
      apply hp _ _ (ring f d l)
      rw [← e,ne_eq,Sym2.eq_iff]
      rintro (⟨h,_⟩|⟨h,g⟩)
      · exact hl (congrArg Prod.snd (Sum.inr.inj (f.injective h)))
      have u : l = j + k d := congrArg Prod.snd (Sum.inr.inj (f.injective h))
      have v : l + k d = j := congrArg Prod.snd (Sum.inr.inj (f.injective g))
      exact (distinct f d j).2.2 (congrArg (fun z => f (t d z))
        (u.symm.trans (eq_sub_iff_add_eq.mpr v)))
    exact hp _ _ (ring f d j) e
  have aux (b : Fin 5) (hb : b = 1 ∨ b = 2) (s : ∀ j, q j = q (j+b)) : q i = q 0 := by
    rcases hb with rfl|rfl <;>
      have a0 := s 0 <;> have a1 := s 1 <;> have a2 := s 2 <;> have a3 := s 3 <;>
      have a4 := s 4 <;> fin_cases i <;> norm_num at * <;> grind
  exact aux _ (ks d) step

lemma both (a : Sym2 X) (p : X → Prop)
    (hp : ∀ x y, (H f).Adj x y → s(x,y) ≠ a → p x = p y)
    (d : G.Dart) : p (f (t d 0)) = p (f (t d.symm 0)) := by
  have ex : ∃ i : Fin 5, i ≠ 0 ∧ s(f (t d i),f (t d.symm i)) ≠ a := by
    by_cases h : s(f (t d 1),f (t d.symm 1)) = a
    · exact ⟨2,by decide,by rw [← h]; simp [t]⟩
    exact ⟨1,by decide,h⟩
  obtain ⟨i,hi,he⟩ := ex
  rw [← constantRing f a p hp d i,← constantRing f a p hp d.symm i]
  exact hp _ _ (cross f d hi) he

lemma boundary (hb : G.IsBridgeless) (a : Sym2 X) (p : X → Prop)
    (hp : ∀ x y, (H f).Adj x y → s(x,y) ≠ a → p x = p y)
    (d : G.Dart) : p (f (o G d.fst)) = p (f (t d 0)) := by
  by_cases he : s(f (o G d.fst),f (t d 0)) = a
  · have ok (c : G.Dart) (hc : c ≠ d) :
        p (f (o G c.fst)) = p (f (t c 0)) := by
      apply hp _ _ (bd f c)
      rw [← he]
      simp [o,t,hc]
    have r : (G.deleteEdges {s(d.fst,d.snd)}).Reachable d.fst d.snd :=
      not_not.mp (mt isBridge_iff.mpr (hb _ d.adj))
    refine (liftEq (fun x => p (f (o G x))) ?_ r).trans
      ((ok d.symm (dn d).symm).trans (both f a p hp d).symm)
    intro x y h
    obtain ⟨hxy,hne⟩ := deleteEdges_adj.mp h
    let c : G.Dart := ⟨(x,y),hxy⟩
    have ne : c ≠ d := fun h => hne (show c.edge = d.edge from congrArg Dart.edge h)
    have ns : c.symm ≠ d := by
      intro h
      apply hne
      exact (Sym2.eq_swap (a := x) (b := y)).trans (congrArg Dart.edge h)
    exact (ok c ne).trans ((both f a p hp c).trans (ok c.symm ns).symm)
  exact hp _ _ (bd f d) he

lemma bridges (hb : G.IsBridgeless) : (H f).IsBridgeless := by
  intro a
  induction a using Sym2.inductionOn with
  | _ x y =>
    intro h
    let a := s(x,y)
    let A := (H f).deleteEdges {a}
    let p := A.Reachable x
    have hp (u v) (hu : (H f).Adj u v) (he : s(u,v) ≠ a) : p u = p v := by
      have r : A.Reachable u v := (deleteEdges_adj.mpr ⟨hu,he⟩).reachable
      exact propext ⟨fun l => l.trans r,fun l => l.trans r.symm⟩
    have allEq (u v) (hu : (H f).Adj u v) : p u = p v := by
      obtain ⟨w|⟨d,i⟩,rfl⟩ := f.surjective u
      · obtain ⟨z,hz,rfl⟩ := (orig f w v).1 hu
        exact boundary f hb a p hp ⟨(w,z),hz⟩
      have r := constantRing f a p hp
      rcases (nbr f d i v).1 hu with rfl|rfl|rfl
      · unfold third
        split
        · subst i
          exact (boundary f hb a p hp d).symm
        exact (r d i).trans ((both f a p hp d).trans (r d.symm i).symm)
      · exact (r d i).trans (r d _).symm
      · exact (r d i).trans (r d _).symm
    exact fun b => isBridge_iff.mp b ((allEq x y h).mp (Reachable.refl _))

variable {f} (Q : (H f).Subgraph)
noncomputable def val (x y : X) : ℕ := if Q.Adj x y then 1 else 0

lemma vs (x y : X) : val Q x y = val Q y x := by
  unfold val
  rw [show Q.Adj x y ↔ Q.Adj y x from ⟨fun h => h.symm, fun h => h.symm⟩]

noncomputable def S (d : G.Dart) (i : Fin 5) := val Q (f (t d i)) (f (third d i))
noncomputable def C (d : G.Dart) (i : Fin 5) := val Q (f (t d i)) (f (t d (i+k d)))

lemma count (hq : Q.IsPerfectMatching) (d : G.Dart) (i : Fin 5) :
    S Q d i + C Q d i + C Q d (i-k d) = 1 := by
  obtain ⟨y,hy,hu⟩ := Subgraph.isPerfectMatching_iff.mp hq (f (t d i))
  have eq (z) : Q.Adj (f (t d i)) z ↔ z = y := ⟨hu z,fun h => h ▸ hy⟩
  obtain ⟨a,b,c⟩ := distinct f d i
  unfold S C
  rw [sub_add_cancel,vs Q (f (t d (i-k d)))]
  rcases (nbr f d i y).1 (Q.adj_sub hy) with rfl|rfl|rfl <;>
    simp [val,eq,a,b,c,a.symm,b.symm,c.symm]

lemma total (hq : Q.IsPerfectMatching) (d : G.Dart) :
    (∑ i, S Q d i) + (∑ i, C Q d i) + (∑ i, C Q d i) = 5 := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => count Q hq d i)
  simp only [sum_add_distrib] at h
  have e : (∑ i, C Q d (i-k d)) = ∑ i, C Q d i :=
    Equiv.sum_comp (Equiv.subRight (k d)) (C Q d)
  rw [e] at h
  simpa using h

lemma parity (hq : Q.IsPerfectMatching) (d : G.Dart) : S Q d 0 = S Q d.symm 0 := by
  have h : ∑ i ∈ univ.erase 0, S Q d i = ∑ i ∈ univ.erase 0, S Q d.symm i := by
    apply sum_congr rfl
    intro i hi
    have hn := (mem_erase.mp hi).1
    simp only [S,third,if_neg hn]
    exact vs Q _ _
  have a := total Q hq d
  have b := total Q hq d.symm
  rw [← add_sum_erase _ _ (mem_univ 0),h] at a
  rw [← add_sum_erase _ _ (mem_univ 0)] at b
  have small (c : G.Dart) : S Q c 0 ≤ 1 := by unfold S val; split <;> decide
  have u := small d
  have v := small d.symm
  omega

def project : G.Subgraph where
  verts := Set.univ
  Adj x y := ∃ h : G.Adj x y, S Q ⟨(x,y),h⟩ 0 = 1 ∧ S Q ⟨(y,x),h.symm⟩ 0 = 1
  adj_sub := fun h => h.choose
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨h,a,b⟩ => ⟨h.symm,b,a⟩⟩

lemma proj (hq : Q.IsPerfectMatching) (d : G.Dart) :
    (project Q).Adj d.fst d.snd ↔ Q.Adj (f (o G d.fst)) (f (t d 0)) := by
  have e : S Q d 0 = 1 ↔ Q.Adj (f (o G d.fst)) (f (t d 0)) := by
    rw [S,vs]
    simp [third,val]
  exact ⟨fun ⟨_,a,_⟩ => e.mp a,fun h => ⟨d.adj,e.mpr h,(parity Q hq d).symm.trans (e.mpr h)⟩⟩

lemma perfect (hq : Q.IsPerfectMatching) : (project Q).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro v
  obtain ⟨y,hy,hu⟩ := Subgraph.isPerfectMatching_iff.mp hq (f (o G v))
  obtain ⟨w,h,rfl⟩ := (orig f v y).1 (Q.adj_sub hy)
  refine ⟨w,(proj Q hq ⟨(v,w),h⟩).2 hy,?_⟩
  intro z hz
  have eq := hu _ ((proj Q hq ⟨(v,z),(project Q).adj_sub hz⟩).1 hz)
  exact congrArg (fun a : G.Dart × Fin 5 => a.1.snd) (Sum.inr.inj (f.injective eq))

lemma orient (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ d : G.Dart, e = s(d.fst,d.snd) ∧ k d = 1 ∧ k d.symm = 2 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change G.Adj x y at he
    have aux (u v : V) (h : G.Adj u v) (r : WellOrderingRel u v) :
        k (G := G) ⟨(u,v),h⟩ = 1 ∧ k (G := G) ⟨(v,u),h.symm⟩ = 2 :=
      ⟨if_pos r,if_neg (asymm r)⟩
    rcases trichotomous_of WellOrderingRel x y with r|r|r
    · exact ⟨⟨(x,y),he⟩,rfl,aux x y he r⟩
    · exact (he.ne r).elim
    · exact ⟨⟨(y,x),he.symm⟩,Sym2.eq_swap,aux y x he.symm r⟩

variable (f)
noncomputable def sp (d : G.Dart) (i : Fin 5) : (H f).edgeSet :=
  ⟨s(f (t d i),f (third d i)),spoke f d i⟩
noncomputable def rim (d : G.Dart) (i : Fin 5) : (H f).edgeSet :=
  ⟨s(f (t d i),f (t d (i+k d))),ring f d i⟩

lemma same (M : (H f).Subgraph) (hm : M.IsPerfectMatching) (d : G.Dart) (i : Fin 5) :
    S M d i = S M d.symm i := by
  by_cases h : i = 0
  · subst i
    exact parity M hm d
  simp only [S,third,if_neg h]
  exact vs M _ _

end BergeGadget

open BergeGadget

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2.H2 := by
  intro V _ _ G _ hc hb
  let := Fintype.ofFinite (W G)
  let f := Fintype.equivFin (W G)
  refine ⟨_,H f,cubic f hc,bridges f hb,project,perfect,?_⟩
  intro e he
  obtain ⟨d,rfl,ho,hi⟩ := orient e he
  refine ⟨sp f d,rim f d,rim f d.symm,?_⟩
  intro M hm
  constructor
  · change (project M).Adj d.fst d.snd ↔ M.Adj (f (t d 0)) (f (third d 0))
    rw [proj M hm d]
    simp only [third]
    exact ⟨fun h => h.symm,fun h => h.symm⟩
  intro i
  change (S M d i + C M d i + C M d (i-1) = 1) ∧
    (S M d i + C M d.symm i + C M d.symm (i-2) = 1)
  rw [← ho,← hi]
  exact ⟨BergeGadget.count M hm d i,by rw [same f M hm d i]; exact BergeGadget.count M hm _ _⟩
