import OMAStatements.S_oeis_a194697
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

-- Reduction oeis-a194697.R1 of A194697. Credit: @Qwert-ly
namespace OMA.R_oeis_a194697_R1
open OMA.S_oeis_a194697

/-- At the even dyadic snapshot all active tips other than the two extreme
ones are trapped. They may have degree one, but cannot propose a free edge. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let h : ℤ := (2 ^ k : ℕ)
    let S := (step narrowActive)^[2 ^ (k+1) - 1] narrowSeed
    ∀ v u d : Point, narrowActive v = true → neighbors S v = {u} →
      d ∈ branchDirs (v.1-u.1, v.2-u.2) →
      v ≠ (2*h,h) → v ≠ (h,2*h) →
      let e := mkEdge v (v.1+d.1, v.2+d.2)
      isDiag e = true ∧ oppDiag e ∈ S

/-- The top two levels are occupied throughout the wedge. There is no old
edge above the front or along its top level. Both extreme tips point out. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let h : ℤ := (2 ^ k : ℕ)
    let S := (step narrowActive)^[2 ^ (k+1) - 1] narrowSeed
    neighbors S (2*h,h) = {(2*h-1,h)} ∧ neighbors S (h,2*h) = {(h,2*h-1)} ∧
    (∀ p q : Point, q ∈ neighbors S p →
      p.1+p.2 ≤ 3*h ∧ p.1+p.2+q.1+q.2 < 6*h) ∧
    (∀ p : Point, narrowActive p = true → 3*h-1 ≤ p.1+p.2 → p.1+p.2 ≤ 3*h →
      (neighbors S p).Nonempty)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194443.R1.H1.R1.lean (via LTS Wiki)
lemma incident (S : Finset Edge) (v u : Point) :
    u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,h,e⟩ := Finset.mem_image.mp h
    obtain ⟨h,g⟩ := Finset.mem_filter.mp h
    change x=v ∨ y=v at g
    change (if x=v then y else x)=u at e
    split_ifs at e with hv
    · left; rwa [←hv,←e]
    · right; rwa [←g.resolve_left hv,←e]
  · rintro (h|h)
    · exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩,if_pos rfl⟩
    · refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,Or.inr rfl⟩,?_⟩
      change (if u=v then v else u)=u
      split_ifs with e
      · exact e.symm
      · rfl

lemma along {S : Finset Edge} {v u : Point} (h : mkEdge v u ∈ S) : u ∈ neighbors S v := by
  rw [incident]; unfold mkEdge at h; split at h <;> tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194443.R1.H1.R1.lean (via LTS Wiki)
lemma rev (v w : Point) : mkEdge v w = mkEdge w v := by
  unfold mkEdge
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff]; omega)

lemma ends {a b p q : Point} (h : mkEdge a b = mkEdge p q) :
    a = p ∧ b = q ∨ a = q ∧ b = p := by
  unfold mkEdge at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

lemma opp (p q : Point) : oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  unfold mkEdge; split
  · rfl
  · exact rev (q.1,p.2) (p.1,q.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194443.R1.H1.R1.lean (via LTS Wiki)
lemma raw (a : Point → Bool) (S : Finset Edge) (e : Edge) :
    e ∈ rawCandidates a S ↔ ∃ v u w : Point, a v = true ∧ neighbors S v = {u} ∧
      (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2) ∧ e = mkEdge v w := by
  constructor
  · intro he
    obtain ⟨v,_,he⟩ := Finset.mem_biUnion.mp he
    change e ∈ (if (neighbors S v).card = 1 ∧ a v = true then _ else (∅ : Finset Edge)) at he
    split_ifs at he with h
    · obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h.1
      rw [hx,Finset.mem_singleton] at hu
      exact ⟨v,u,(v.1+d.1,v.2+d.2),h.2,by rw [hu,hx],
        by simpa using List.mem_toFinset.mp hd,rfl⟩
    · exact (Finset.notMem_empty _ he).elim
  · rintro ⟨v,u,w,hv,h,hd,rfl⟩
    have hu : u ∈ neighbors S v := by simp [h]
    have touch : v ∈ S.biUnion (fun e => {e.1,e.2}) := by
      rcases (incident _ _ _).mp hu with g|g
      · exact Finset.mem_biUnion.mpr ⟨(v,u),g,by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨(u,v),g,by simp⟩
    refine Finset.mem_biUnion.mpr ⟨v,touch,?_⟩
    dsimp only
    rw [if_pos (And.intro (by simp [h] : (neighbors S v).card = 1) hv)]
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr
      ⟨(w.1-v.1,w.2-v.2),List.mem_toFinset.mpr hd,by simp⟩⟩

set_option maxHeartbeats 1000000 in
lemma stair (n : ℕ) :
    let S := cornerBoundary (n+1)
    neighbors S (0,0) = {(-1,0)} ∧
    (∀ p u : Point, u ∈ neighbors S p → p.1+p.2 ≤ 0 ∧ p.1+p.2+u.1+u.2 < 0) ∧
    (∀ p : Point, cornerActive (n+1) p = true →
      (∀ u, neighbors S p = {u} → p = (0,0)) ∧
      (-(n:ℤ) ≤ p.1 → -1 ≤ p.1+p.2 → p.1+p.2 ≤ 0 → (neighbors S p).Nonempty)) := by
  intro S
  have edge (a b : Point) : (a,b) ∈ S ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧
      a = (-i-1,i) ∧ (b = (-i,i) ∨ b = (-i-1,i+1)) := by
    have single (i : ℤ) : (a,b) ∈ ({mkEdge (-i,i) (-i-1,i),
        mkEdge (-i-1,i) (-i-1,i+1)} : Finset Edge) ↔
        a = (-i-1,i) ∧ (b = (-i,i) ∨ b = (-i-1,i+1)) := by
      have h1 : mkEdge (-i,i) (-i-1,i) = ((-i-1,i), (-i,i)) := by
        unfold mkEdge; rw [if_neg (by omega)]
      have h2 : mkEdge (-i-1,i) (-i-1,i+1) = ((-i-1,i), (-i-1,i+1)) := by
        unfold mkEdge; rw [if_pos (Or.inr ⟨rfl, by omega⟩)]
      rw [h1, h2]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      tauto
    simp only [S,cornerBoundary,Finset.mem_biUnion,Finset.mem_range,single]
    constructor
    · rintro ⟨i,hi,g⟩; exact ⟨i,by omega,by omega,g⟩
    · rintro ⟨i,hi,hj,g⟩
      exact ⟨i.toNat,by omega,by rwa [Int.toNat_of_nonneg hi]⟩
  have bound (p u : Point) (hu : u ∈ neighbors S p) :
      -1 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 0 ∧ p.1+p.2+u.1+u.2 < 0 ∧
      (p = (0,0) → u = (-1,0)) := by
    rw [incident,edge,edge] at hu
    rcases hu with ⟨i,hi,hj,h⟩ | ⟨i,hi,hj,h⟩ <;>
      simp only [Prod.ext_iff] at h ⊢ <;> omega
  refine ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,fun u hu => (bound _ _ hu).2.2.2 rfl⟩,
    fun p u hu => ⟨(bound p u hu).2.1,(bound p u hu).2.2.1⟩,?_⟩
  · rw [incident,edge,edge]; right; exact ⟨0,by omega,by omega,by simp⟩
  rintro ⟨x,y⟩ ha
  simp only [cornerActive,decide_eq_true_eq,ne_eq,Prod.mk.injEq,Nat.cast_add,Nat.cast_one] at ha
  have both (lo : -1 ≤ x+y) (hi : x+y ≤ 0) (cap : -(n:ℤ)-1 ≤ x) :
      (neighbors S (x,y)).Nonempty ∧ (∀ u, neighbors S (x,y) = {u} → (x,y) = (0,0)) := by
    have Y : 0 ≤ y ∧ y ≤ n := by omega
    by_cases e : x+y = 0
    · have a : (-y-1,y) ∈ neighbors S (x,y) := by
        rw [incident,edge,edge]; right; exact ⟨y,Y.1,Y.2,rfl,Or.inl (Prod.ext (by omega) rfl)⟩
      refine ⟨⟨_,a⟩,fun u hu => ?_⟩
      by_cases z : y=0
      · simp only [Prod.mk.injEq]; omega
      have b : (-y,y-1) ∈ neighbors S (x,y) := by
        rw [incident,edge,edge]; right
        exact ⟨y-1,by omega,by omega,Prod.ext (by omega) (by omega),
          Or.inr (Prod.ext (by omega) (by omega))⟩
      rw [hu,Finset.mem_singleton] at a b
      have f := congrArg Prod.snd (a.trans b.symm); dsimp at f; omega
    · have pair (v : Point) (hv : v = (-y,y) ∨ v = (-y-1,y+1)) :
          v ∈ neighbors S (x,y) := by
        rw [incident,edge,edge]; left; exact ⟨y,Y.1,Y.2,Prod.ext (by omega) rfl,hv⟩
      have a := pair _ (Or.inl rfl)
      have b := pair _ (Or.inr rfl)
      refine ⟨⟨_,a⟩,fun u hu => ?_⟩
      rw [hu,Finset.mem_singleton] at a b
      have f := congrArg Prod.snd (a.trans b.symm); dsimp at f; omega
  constructor
  · intro u h
    have g : u ∈ neighbors S (x,y) := by simp [h]
    have z := bound _ _ g
    rw [incident,edge,edge] at g
    have cap : -(n:ℤ)-1 ≤ x := by
      rcases g with ⟨i,hi,hj,t⟩ | ⟨i,hi,hj,t⟩ <;> simp only [Prod.mk.injEq] at t <;> omega
    exact (both z.1 z.2.1 cap).2 u h
  · intro cap lo hi
    exact (both lo hi (by change -(n:ℤ) ≤ x at cap; omega)).1

set_option maxHeartbeats 8000000 in
lemma block (h₁ : H1) (h₂ : H2) (k m : ℕ) (big : 2*(m+1) < 2^k) :
    narrowCount (2^(k+1)+(m+1)) = 2 * cornerCount (m+1) := by
  let n := m+1
  let h : ℤ := (2^k : ℕ)
  have size : 2*(n:ℤ) < h := by unfold h n; omega
  let S := (step narrowActive)^[2^(k+1)-1] narrowSeed
  let B (w : Bool) := if w then S else cornerBoundary (n+1)
  let A (w : Bool) := if w then narrowActive else cornerActive (n+1)
  -- The identity chart lives in the small diagram. The other two live in the large one.
  let F : Option Bool → Point → Point := fun i p =>
    match i with
    | none => p
    | some false => (2*h+p.1,h+p.2)
    | some true => (h+p.2,2*h+p.1)
  let E (i : Option Bool) (p q : Point) := mkEdge (F i p) (F i q)
  let box (r : ℕ) (p : Point) := -(r:ℤ) ≤ p.1 ∧ p.1 ≤ r ∧ -(r:ℤ) ≤ p.2 ∧ p.2 ≤ r
  let good (p : Point) := p = (0,0) ∨ 0 < p.1+p.2
  let unit (p q : Point) := p ≠ q ∧ -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧
    -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1
  let cell (r : ℕ) (p q : Point) := box r p ∧ box r q ∧ unit p q ∧ 0 ≤ p.1+p.2+q.1+q.2
  have inc {t : ℕ} {p : Point} (ht : t ≤ n) (bp : box t p) : box n p := by
    simp only [box] at bp ⊢; omega
  have charts (i : Option Bool) : i=none ∨ i=some false ∨ i=some true := by
    cases i with
    | none => exact .inl rfl
    | some b => cases b <;> simp
  have unique {i j : Option Bool} {p q : Point} (w : i.isSome = j.isSome)
      (bp : box n p) (bq : box n q) (eq : F i p = F j q) : i=j ∧ p=q := by
    rcases charts i with rfl|rfl|rfl <;> rcases charts j with rfl|rfl|rfl <;>
      simp [F,box,Prod.ext_iff] at w bp bq eq ⊢ <;> omega
  have inj (i : Option Bool) : Function.Injective (F i) := by
    intro p q eq
    rcases charts i with rfl|rfl|rfl <;> simp [F,Prod.ext_iff] at eq ⊢ <;> omega
  have act (i : Option Bool) (p : Point) (bp : box n p) :
      A i.isSome (F i p) = true ↔ p.1 ≤ 2*p.2 := by
    rcases charts i with rfl|rfl|rfl <;>
      simp [F,A,narrowActive,cornerActive,ne_eq,Prod.ext_iff,box] at bp ⊢ <;> omega
  have turn (i : Option Bool) (p u q : Point) (ne : p ≠ u) :
      ((F i q).1-(F i p).1,(F i q).2-(F i p).2) ∈
        branchDirs ((F i p).1-(F i u).1,(F i p).2-(F i u).2) ↔
      (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) := by
    rcases charts i with rfl|rfl|rfl
    · rfl
    · simp only [F,add_sub_add_left_eq_sub]
    · simp only [F,add_sub_add_left_eq_sub,branchDirs]
      split_ifs <;> simp [ne_eq,Prod.ext_iff] at ne ⊢ <;> omega
  have move {t : ℕ} {p u q : Point} (b : box t p) (g : good p) (a : unit p u)
      (z : p=(0,0) → u=(-1,0))
      (d : (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2)) : cell (t+1) p q := by
    unfold branchDirs at d
    split_ifs at d <;> simp [cell,box,unit,good,ne_eq,Prod.ext_iff] at b g a z d ⊢ <;> omega
  have dia (i : Option Bool) (p q : Point) : isDiag (E i p q) = true ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    unfold E mkEdge; split <;> rcases charts i with rfl|rfl|rfl <;> simp [isDiag,F,ne_comm,and_comm]
  have cross (i : Option Bool) (p q : Point) :
      oppDiag (E i p q) = E i (p.1,q.2) (q.1,p.2) := by
    unfold E; rw [opp]; rcases charts i with rfl|rfl|rfl
    · rfl
    · rfl
    · exact rev _ _
  obtain ⟨tip₁,tip₂,cap,fill⟩ := h₂ k
  obtain ⟨root,small,base⟩ := stair n
  have old (i : Option Bool) (p u : Point) (g : u ∈ neighbors (B i.isSome) (F i p)) :
      p.1+p.2 ≤ 0 ∧ (F i p).1+(F i p).2+u.1+u.2 < 2*((F i (0,0)).1+(F i (0,0)).2) := by
    rcases charts i with rfl|rfl|rfl
    · simpa [F] using small p u g
    all_goals
      have l := cap _ _ g
      simp only [F,h] at l ⊢
      omega
  have origin (i : Option Bool) :
      neighbors (B i.isSome) (F i (0,0)) = {F i (-1,0)} := by
    rcases charts i with rfl|rfl|rfl
    · exact root
    · simpa [B,F,S,h,sub_eq_add_neg] using tip₁
    · simpa [B,F,S,h,sub_eq_add_neg] using tip₂
  have low (i : Option Bool) (p : Point) (bp : box n p) (a : A i.isSome (F i p) = true)
      (lo : -1 ≤ p.1+p.2) (hi : p.1+p.2 ≤ 0) :
      (neighbors (B i.isSome) (F i p)).Nonempty := by
    rcases charts i with rfl|rfl|rfl
    · exact (base _ a).2 bp.1 lo hi
    all_goals
      apply fill _ a <;> simp only [F,h] <;> omega
  -- Every edge of a layer has a local representative and all three images.
  let layer (t : ℕ) (D : Bool → Finset Edge) := ∀ w e, e ∈ D w →
    ∃ i p q, Option.isSome i = w ∧ e = E i p q ∧ cell t p q ∧
      ∀ j, E j p q ∈ D j.isSome
  have same {t : ℕ} {D : Bool → Finset Edge} (ht : t ≤ n) (L : layer t D)
      (i j : Option Bool) (p q : Point) (bp : box n p) (bq : box n q)
      (e : E i p q ∈ D i.isSome) : E j p q ∈ D j.isSome := by
    obtain ⟨l,x,y,w,r,c,f⟩ := L _ _ e
    rcases ends r with ⟨a,b⟩|⟨a,b⟩
    · rw [(unique w.symm bp (inc ht c.1) a).2,(unique w.symm bq (inc ht c.2.1) b).2]
      exact f j
    · rw [(unique w.symm bp (inc ht c.2.1) a).2,(unique w.symm bq (inc ht c.1) b).2]
      unfold E; rw [rev]; exact f j
  have near {t : ℕ} {D : Bool → Finset Edge} (L : layer t D) (w : Bool) (v u : Point)
      (a : u ∈ neighbors (D w) v) : ∃ i p q, Option.isSome i = w ∧ v = F i p ∧
      u = F i q ∧ cell t p q ∧ ∀ j, F j q ∈ neighbors (D j.isSome) (F j p) := by
    obtain ⟨e,b,r⟩ : ∃ e ∈ D w, (v,u) = e ∨ (u,v) = e := by
      rcases (incident _ _ _).mp a with g|g
      · exact ⟨_,g,Or.inl rfl⟩
      · exact ⟨_,g,Or.inr rfl⟩
    obtain ⟨i,p,q,s,rfl,c,f⟩ := L w e b
    have a' : v=F i p ∧ u=F i q ∨ v=F i q ∧ u=F i p := by
      unfold E mkEdge at r; split at r <;> simp only [Prod.mk.injEq] at r <;> tauto
    rcases a' with ⟨a',b'⟩|⟨a',b'⟩
    · exact ⟨i,p,q,s,a',b',c,fun j => along (f j)⟩
    · refine ⟨i,q,p,s,a',b',?_,fun j => along (by rw [rev]; exact f j)⟩
      simp only [cell,unit,box,ne_eq,Prod.ext_iff] at c ⊢; omega
  let X (t : ℕ) (w : Bool) := (step (A w))^[t] (B w)
  let Y (t : ℕ) (w : Bool) := addedEdges (A w) (X t w)
  have advance (t : ℕ) (ht : t < n) (D : Bool → Finset Edge) (L : layer t D)
      (decomp : ∀ w, X t w = B w ∪ D w) : layer (t+1) (Y t) := by
    let R (w : Bool) := (rawCandidates (A w) (X t w)).filter fun e =>
      e ∉ X t w ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ X t w)
    have star (w : Bool) (v u : Point) : u ∈ neighbors (X t w) v ↔
        u ∈ neighbors (B w) v ∨ u ∈ neighbors (D w) v := by
      simp only [decomp,incident,Finset.mem_union]; tauto
    have lift (i : Option Bool) (p v : Point) (bp : box n p) (g : good p)
        (hv : v ∈ neighbors (X t i.isSome) (F i p)) :
        ∃ u, v=F i u ∧ unit p u ∧ ∀ j, F j u ∈ neighbors (X t j.isSome) (F j p) := by
      rcases (star _ _ _).mp hv with a|a
      · have z := Or.resolve_right g (not_lt.mpr (old _ _ _ a).1)
        subst p; rw [origin,Finset.mem_singleton] at a
        exact ⟨(-1,0),a,by norm_num [unit],fun j => (star _ _ _).mpr (.inl (by simp [origin]))⟩
      · obtain ⟨j,x,y,r,e,b,c,f⟩ := near L _ _ _ a
        obtain ⟨rfl,rfl⟩ := unique r.symm bp (inc ht.le c.1) e
        exact ⟨_,b,c.2.2.1,fun l => (star _ _ _).mpr (.inr (f l))⟩
    have transfer (i j : Option Bool) (p q : Point) (bp : box n p) (bq : box n q)
        (z : 0 ≤ p.1+p.2+q.1+q.2) (a : E i p q ∈ X t i.isSome) :
        E j p q ∈ X t j.isSome := by
      rw [decomp,Finset.mem_union] at a ⊢
      rcases a with a|a
      · have b := (old i p _ (along a)).2
        rcases charts i with rfl|rfl|rfl <;> simp only [F] at b <;> omega
      · exact .inr (same ht.le L i j p q bp bq a)
    have free : layer (t+1) R := by
      intro w e he
      obtain ⟨rawE,absent,noOld⟩ := Finset.mem_filter.mp he
      obtain ⟨v,u,z,a,s,d,rfl⟩ := (raw _ _ _).mp rawE
      obtain ⟨i,p,rfl,rfl,b,g⟩ : ∃ i p, Option.isSome i = w ∧ v=F i p ∧ box t p ∧ good p := by
        by_cases y : (neighbors (B w) v).Nonempty
        · have one : neighbors (B w) v = {u} := by
            have only (x : Point) (hx : x ∈ neighbors (B w) v) : x=u :=
              Finset.mem_singleton.mp (s ▸ (star w v x).mpr (.inl hx) : x ∈ ({u} : Finset Point))
            obtain ⟨x,hx⟩ := y
            exact Finset.eq_singleton_iff_unique_mem.mpr ⟨(only x hx) ▸ hx,only⟩
          cases w
          · exact ⟨none,(0,0),rfl,(base _ a).1 _ one,by simp [box],.inl rfl⟩
          · by_cases l : v=(2*h,h)
            · exact ⟨some false,(0,0),rfl,by simpa [F] using l,by simp [box],.inl rfl⟩
            by_cases r : v=(h,2*h)
            · exact ⟨some true,(0,0),rfl,by simpa [F] using r,by simp [box],.inl rfl⟩
            obtain ⟨hd,hb⟩ := h₁ k v u (z.1-v.1,z.2-v.2) a one d l r
            simp only [add_sub_cancel,Prod.mk.eta] at hd hb
            exact (noOld ⟨hd,by rw [decomp]; exact Finset.mem_union_left _ hb⟩).elim
        · have hnew := ((star w v u).mp (by simp [s])).resolve_left (fun f => y ⟨_,f⟩)
          obtain ⟨i,p,q,rfl,rfl,_,c,_⟩ := near L _ _ _ hnew
          refine ⟨i,p,rfl,rfl,c.1,.inr (lt_of_not_ge fun le => y (low i p (inc ht.le c.1) a ?_ le))⟩
          simp only [cell,unit] at c; omega
      have bp := inc ht.le b
      obtain ⟨x,rfl,cx,allx⟩ := lift i p u bp g (by simp [s])
      obtain ⟨q,rfl⟩ : ∃ q, z=F i q := by
        rcases charts i with rfl|rfl|rfl
        · exact ⟨z,rfl⟩
        · exact ⟨(z.1-2*h,z.2-h),by simp [F]⟩
        · exact ⟨(z.2-2*h,z.1-h),by simp [F]⟩
      have one (j : Option Bool) : neighbors (X t j.isSome) (F j p) = {F j x} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨allx j,fun y hy => ?_⟩
        obtain ⟨u,rfl,_,f⟩ := lift j p y bp g hy
        have hu := f i
        rw [s,Finset.mem_singleton] at hu
        rw [inj i hu]
      have prev (r : p=(0,0)) : x=(-1,0) := by
        subst p
        have a' := (star i.isSome (F i (0,0)) (F i (-1,0))).mpr (.inl (by simp [origin]))
        rw [s,Finset.mem_singleton] at a'
        exact (inj i a').symm
      have dir := (turn i p x q cx.1).mp d
      have c := move b g cx prev dir
      have bq := inc ht c.2.1
      have wt := c.2.2.2
      refine ⟨i,p,q,rfl,rfl,c,fun j => Finset.mem_filter.mpr ⟨?_,?_,?_⟩⟩
      · exact (raw _ _ _).mpr ⟨_,_,_,(act j p bp).mpr ((act i p bp).mp a),
          one j,(turn j p x q cx.1).mpr dir,rfl⟩
      · exact fun h' => absent (transfer j i p q bp bq wt h')
      · rintro ⟨hd,hb⟩
        apply noOld
        refine ⟨(dia i p q).mpr ((dia j p q).mp hd),?_⟩
        change oppDiag (E i p q) ∈ _
        rw [cross] at hb ⊢
        exact transfer j i (p.1,q.2) (q.1,p.2) ⟨bp.1,bp.2.1,bq.2.2⟩ ⟨bq.1,bq.2.1,bp.2.2⟩ (by omega) hb
    intro w e he
    change e ∈ (R w).filter (fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ R w)) at he
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp he
    obtain ⟨i,p,q,rfl,rfl,c,f⟩ := free _ _ hf
    refine ⟨i,p,q,rfl,rfl,c,fun j => ?_⟩
    change E j p q ∈ (R j.isSome).filter (fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ R j.isSome))
    refine Finset.mem_filter.mpr ⟨f j,?_⟩
    rintro ⟨hd,hb⟩
    apply hn
    refine ⟨(dia i p q).mpr ((dia j p q).mp hd),?_⟩
    rw [cross] at hb ⊢
    have a := inc ht c.1
    have b := inc ht c.2.1
    exact same ht free j i (p.1,q.2) (q.1,p.2) ⟨a.1,a.2.1,b.2.2⟩ ⟨b.1,b.2.1,a.2.2⟩ hb
  have hist (t : ℕ) (ht : t ≤ m) :
      ∃ D, layer t D ∧ ∀ w, X t w = B w ∪ D w := by
    induction t with
    | zero => exact ⟨fun _ => ∅,fun _ _ e => (Finset.notMem_empty _ e).elim,by simp [X]⟩
    | succ t ih =>
      obtain ⟨D,L,H⟩ := ih (by omega)
      have add := advance t (by unfold n; omega) D L H
      refine ⟨fun w => D w ∪ Y t w,?_,?_⟩
      · intro w e he
        rcases Finset.mem_union.mp he with a|a
        · obtain ⟨i,p,q,w',e',c,f⟩ := L _ _ a
          exact ⟨i,p,q,w',e',by simp only [cell,box] at c ⊢; exact ⟨by omega,by omega,c.2.2⟩,
            fun j => Finset.mem_union_left _ (f j)⟩
        · obtain ⟨i,p,q,w',e',c,f⟩ := add _ _ a
          exact ⟨i,p,q,w',e',c,fun j => Finset.mem_union_right _ (f j)⟩
      · intro w
        change (step (A w))^[t.succ] (B w) = _
        rw [Function.iterate_succ_apply']
        change X t w ∪ Y t w = _
        rw [H,Finset.union_assoc]
  obtain ⟨D,L,H⟩ := hist m le_rfl
  have last := advance m (by unfold n; omega) D L H
  have localEdge (e : Edge) (he : e ∈ Y m false) :
      ∃ p q, e=mkEdge p q ∧ cell n p q ∧ ∀ j, E j p q ∈ Y m j.isSome := by
    obtain ⟨i,p,q,hf,r,c,u⟩ := last _ _ he
    cases i
    · exact ⟨p,q,r,c,u⟩
    · cases hf
  let liftE (b : Bool) (e : Edge) := E (some b) e.1 e.2
  have mapE (b : Bool) (p q : Point) : liftE b (mkEdge p q) = E (some b) p q := by
    unfold liftE; unfold mkEdge; split
    · rfl
    · exact rev _ _
  have count : 2 * (Y m false).card = (Y m true).card := by
    rw [show 2 = (Finset.univ : Finset Bool).card by decide,← Finset.card_product]
    refine Finset.card_bij (fun z _ => liftE z.1 z.2) ?_ ?_ ?_
    · rintro ⟨b,e⟩ he
      obtain ⟨p,q,rfl,_,f⟩ := localEdge e (Finset.mem_product.mp he).2
      change liftE b (mkEdge p q) ∈ _
      rw [mapE]; exact f (some b)
    · rintro ⟨b,e⟩ he ⟨c,g⟩ hg eq
      obtain ⟨p,q,rfl,r,_⟩ := localEdge e (Finset.mem_product.mp he).2
      obtain ⟨x,y,rfl,s,_⟩ := localEdge g (Finset.mem_product.mp hg).2
      change liftE b (mkEdge p q) = liftE c (mkEdge x y) at eq
      have bc : (some b).isSome = (some c).isSome := rfl
      rw [mapE,mapE] at eq
      rcases ends eq with ⟨a,d⟩|⟨a,d⟩
      · obtain ⟨hbc,rfl⟩ := unique bc r.1 s.1 a
        rw [(unique bc r.2.1 s.2.1 d).2,Option.some.inj hbc]
      · obtain ⟨hbc,rfl⟩ := unique bc r.1 s.2.1 a
        rw [(unique bc r.2.1 s.1 d).2,Option.some.inj hbc,rev]
    · intro e he
      obtain ⟨i,p,q,w,rfl,c,f⟩ := last _ _ he
      cases i with
      | none => cases w
      | some b => exact ⟨(b,mkEdge p q),Finset.mem_product.mpr ⟨Finset.mem_univ _,f none⟩,
          mapE b p q⟩
  have pos : 0 < (2:ℕ)^(k+1) := by positivity
  rw [show 2^(k+1)+(m+1) = (m+(2^(k+1)-1))+2 by omega, narrowCount,Function.iterate_add_apply]
  exact count.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194697.main := by
  intro h₁ h₂ n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  refine Filter.eventually_atTop.mpr ⟨2*(m+1)+1,?_⟩
  rintro (_|k) hk
  · omega
  · have lb : k < 2^k := by
      clear hk
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    exact block h₁ h₂ k m (by omega)

end OMA.R_oeis_a194697_R1
