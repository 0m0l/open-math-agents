import OMAReductions.R_oeis_a194697_R1
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Tauto

-- Credit: @yxchen-leo
-- Source: https://oeis.org/A194697
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/327004
-- Source: https://github.com/yxchen-leo/open-math-agents/blob/f77653c7565af3081d5e2f1bde122deea03a0af9/research/oeis-a194697/proposal-327004/DyadicTopTwo.lean

/-!
# The top two rows of the narrow D-toothpick system

Proof of H2 of Qwert-ly's reduction. This is the independent front
argument in the earlier fork record linked above. It uses the endpoint
process in the catalogue and has no dependency on A194443.

A phase invariant makes adjacent steps alternate between diagonal and
axial motion. The front then evolves by the Pascal recurrence modulo
two. The row numbered 2^k - 1 is full. At the following axial step
every interior landing site has two incoming edges and the extreme
sites have one each. We also bound both endpoint heights of every old
edge. These assertions include k = 0.
-/

open OMA.S_oeis_a194697 Finset
namespace DyadicTopTwo

/-! ## Elementary graph geometry -/

abbrev Net := Finset Edge
abbrev Mask := Point → Bool

def ht (p : Point) : ℤ := p.1 + p.2

def Adj (p q : Point) : Prop :=
  p ≠ q ∧ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1

def Near (E : Net) (p u : Point) : Prop := u ∈ neighbors E p

def Turn (u p q : Point) : Prop :=
  (q.1 - p.1, q.2 - p.2) ∈ branchDirs (p.1 - u.1, p.2 - u.2)

def Allowed (E : Net) (e : Edge) : Prop :=
  e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E)

def Offer (a : Mask) (E : Net) (u p q : Point) : Prop :=
  a p = true ∧ neighbors E p = {u} ∧ Turn u p q ∧ Allowed E (mkEdge p q)

def Free (a : Mask) (E : Net) : Net :=
  (rawCandidates a E).filter (fun e => e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E))

lemma adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  exact ⟨Ne.symm h.1, by omega⟩

lemma turn_step {u p q : Point} (a : Adj p u) (b : Turn u p q) : Adj p q := by
  simp only [Adj, ne_eq, Prod.ext_iff] at a ⊢
  unfold Turn branchDirs at b
  split at b
  · simp at b
    omega
  split at b <;> simp at b <;> omega

lemma edge_cases (p q : Point) :
    mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  unfold mkEdge
  split <;> simp

lemma edge_comm (p q : Point) : mkEdge p q = mkEdge q p := by
  unfold mkEdge
  split <;> split <;> simp only [Prod.ext_iff] <;> omega

lemma edge_eq (p q r s : Point) :
    mkEdge p q = mkEdge r s ↔ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  constructor
  · intro h
    rcases edge_cases p q with a|a <;> rcases edge_cases r s with b|b <;>
      rw [a,b] at h <;> simp only [Prod.mk.injEq] at h <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact edge_comm _ _

lemma edge_norm (p q : Point) :
    mkEdge (mkEdge p q).1 (mkEdge p q).2 = mkEdge p q := by
  rcases edge_cases p q with h|h <;> rw [h] <;> dsimp
  · exact h
  · exact (edge_comm _ _).trans h

lemma edge_diag (p q : Point) :
    isDiag (mkEdge p q) = true ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases edge_cases p q with h|h <;> rw [h] <;> simp [isDiag, ne_comm]

lemma edge_cross (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  rcases edge_cases p q with h|h <;> rw [h]
  · rfl
  · exact edge_comm _ _

lemma near_iff {S : Net} {p u : Point} :
    Near S p u ↔ (p,u) ∈ S ∨ (u,p) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,he,eq⟩ := mem_image.mp (show u ∈ neighbors S p from h)
    simp only [mem_filter] at he
    rcases he with ⟨mem,rfl|rfl⟩
    · simp at eq
      subst u
      exact .inl mem
    · split at eq
      · dsimp at *
        subst_vars
        exact .inr mem
      · dsimp at eq
        subst u
        exact .inr mem
  · rintro (h|h)
    · exact mem_image.mpr ⟨(p,u), mem_filter.mpr ⟨h,.inl rfl⟩, by simp⟩
    · refine mem_image.mpr ⟨(u,p), mem_filter.mpr ⟨h,.inr rfl⟩, ?_⟩
      by_cases a : u = p <;> simp [a]

lemma edge_near {S : Net} {p u : Point} (h : mkEdge p u ∈ S) : Near S p u := by
  apply near_iff.mpr
  rcases edge_cases p u with a|a <;> rw [a] at h <;> tauto

lemma near_union {S T : Net} {p u : Point} :
    Near (S ∪ T) p u ↔ Near S p u ∨ Near T p u := by
  simp only [near_iff,mem_union]
  tauto

lemma near_symm {S : Net} {p u : Point} (a : Near S p u) : Near S u p := by
  rw [near_iff] at *
  tauto

lemma near_mono {S T : Net} {p u : Point} (sub : S ⊆ T) (a : Near S p u) :
    Near T p u := by
  rw [near_iff] at *
  exact Or.imp (@sub _) (@sub _) a

lemma near_single {S : Net} {p u : Point} :
    neighbors S p = {u} ↔ ∀ w, Near S p w ↔ w = u := by
  simp only [Near, Finset.ext_iff,mem_singleton]

lemma Offer.touch {a : Mask} {S : Net} {u p q : Point} (o : Offer a S u p q) :
    Near S p u := (near_single.mp o.2.1 u).mpr rfl

lemma offer_back {a : Mask} {S T : Net} {u p q w : Point}
    (sub : S ⊆ T) (o : Offer a T u p q) (h : Near S p w) : Offer a S u p q := by
  have eq := (near_single.mp o.2.1 w).mp (near_mono sub h)
  subst w
  exact ⟨o.1,near_single.mpr (fun z =>
    ⟨fun hz => (near_single.mp o.2.1 z).mp (near_mono sub hz), fun e => e.symm ▸ h⟩),
    o.2.2.1,fun he => o.2.2.2.1 (sub he),fun ⟨d,hc⟩ => o.2.2.2.2 ⟨d,sub hc⟩⟩

lemma free_iff {a : Mask} {S : Net} {e : Edge} :
    e ∈ Free a S ↔ ∃ u p q, Offer a S u p q ∧ e = mkEdge p q := by
  constructor
  · intro h
    obtain ⟨raw,ok⟩ := mem_filter.mp h
    obtain ⟨p,_,pt⟩ := mem_biUnion.mp raw
    dsimp only at pt
    split at pt
    · rename_i g
      obtain ⟨u,near,hu⟩ := mem_biUnion.mp pt
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
      refine ⟨u,p,(p.1+d.1,p.2+d.2),⟨g.2,?_,?_,ok⟩,rfl⟩
      · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr near) (by simp [g.1])).symm
      · simpa [Turn] using List.mem_toFinset.mp hd
    · simp at pt
  · rintro ⟨u,p,q,⟨act,nbr,turn,ok⟩,rfl⟩
    refine mem_filter.mpr ⟨?_,ok⟩
    apply mem_biUnion.mpr
    have adj : Near S p u := (near_single.mp nbr u).mpr rfl
    refine ⟨p,?_,?_⟩
    · rcases near_iff.mp adj with h|h
      · exact mem_biUnion.mpr ⟨(p,u),h,by simp⟩
      · exact mem_biUnion.mpr ⟨(u,p),h,by simp⟩
    · dsimp only
      rw [if_pos ⟨by simp [nbr],act⟩]
      refine mem_biUnion.mpr ⟨u,adj,mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,?_⟩⟩
      simp

lemma near_free {a : Mask} {E : Net} {p q : Point} (h : Near (Free a E) p q) :
    ∃ u, Offer a E u p q ∨ Offer a E u q p := by
  have mem : mkEdge p q ∈ Free a E := by
    rcases near_iff.mp h with h|h
    · obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
    · rw [edge_comm]
      obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
  obtain ⟨u,x,y,o,g⟩ := free_iff.mp mem
  rcases (edge_eq _ _ _ _).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨u,by tauto⟩

def uncrossed (D : Net) : Net :=
  D.filter (fun e => ¬(isDiag e = true ∧ oppDiag e ∈ D))

lemma next_subset (a : Mask) (E : Net) : addedEdges a E ⊆ Free a E := filter_subset _ _

def Axial (p u : Point) : Prop := p.1 = u.1 ∨ p.2 = u.2

section

variable {p q u : Point}

lemma flip_axis (h : Adj p u) (v : Turn u p q) : Axial q p ↔ ¬Axial p u := by
  simp only [Adj,ne_eq,Prod.ext_iff] at h
  unfold Axial
  unfold Turn branchDirs at v
  split at v
  · simp at v
    omega
  split at v <;> simp at v <;> omega

end

/-! ## Orientation and parity prevent simultaneous crossings -/

section

def Phase (a : Mask) (E : Net) (t : ℕ) : Prop :=
  ∀ u p q, Offer a E u p q → Adj p u ∧ (Axial p u ↔ t%2 = 0) ∧
    ht p % 2 = ((t:ℤ)/2)%2

variable {E : Net} {a : Mask} {u p q : Point} {t m : ℕ}

theorem Phase.clear (h : Phase a E t) : addedEdges a E = Free a E := by
  change uncrossed (Free a E) = _
  apply filter_true_of_mem
  intro e he
  obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp he
  rintro ⟨d,hit⟩
  rw [edge_diag] at d
  rw [edge_cross] at hit
  obtain ⟨v,x,y,o',eq⟩ := free_iff.mp hit
  obtain ⟨adj,_,color⟩ := h _ _ _ o
  have size := turn_step adj o.2.2.1
  have same := (h _ _ _ o').2.2
  rcases (edge_eq _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [ht] at same color <;> unfold Adj at size <;> omega

theorem Phase.fresh (h : Phase a E t) (o : Offer a (step a E) u p q) (w : Point) :
    ¬Near E p w := by
  intro hit
  have old := offer_back (S:=E) (T:=step a E) subset_union_left o hit
  have mem : mkEdge p q ∈ Free a E := free_iff.mpr ⟨u,p,q,old,rfl⟩
  rw [← h.clear] at mem
  exact o.2.2.2.1 (mem_union_right E mem)

lemma Phase.incoming (h : Phase a E t) (o : Offer a (step a E) u p q) :
    ∃ w, Offer a E w u p := by
  have hit : Near (addedEdges a E) p u :=
    (near_union.mp o.touch).resolve_left (h.fresh o u)
  obtain ⟨w,g|g⟩ := near_free (near_mono (next_subset _ _) hit)
  · exact False.elim (h.fresh o w g.touch)
  · exact ⟨w,g⟩

theorem Phase.advance (h : Phase a E t) : Phase a (step a E) (t+1) := by
  intro u p q o
  obtain ⟨w,old⟩ := h.incoming o
  obtain ⟨adj,axis,color⟩ := h _ _ _ old
  have turn := old.2.2.1
  have size := adj_symm (turn_step adj turn)
  have key : Axial p u ↔ (t+1)%2 = 0 := by
    rw [flip_axis adj turn,axis]
    omega
  refine ⟨size,key,?_⟩
  unfold Axial at key
  unfold ht at *
  simp only [Adj,ne_eq,Prod.ext_iff] at size
  omega

end

theorem narrow_phase (t : ℕ) : Phase narrowActive ((step narrowActive)^[t] narrowSeed) (t+1) := by
  induction t with
  | zero =>
    change Phase narrowActive narrowSeed 1
    intro u p q o
    have a := near_iff.mp o.touch
    have b := (of_decide_eq_true o.1 :
      p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1).1
    simp [narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · simp [Adj,Axial,ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply' (step narrowActive) t]
    exact ih.advance

theorem narrow_unobstructed (t : ℕ) :
    let E := (step narrowActive)^[t] narrowSeed
    addedEdges narrowActive E = Free narrowActive E :=
  (narrow_phase t).clear

def narrowGraph (t : ℕ) : Net := (step narrowActive)^[t] narrowSeed

lemma narrow_succ (t : ℕ) : narrowGraph (t+1) = step narrowActive (narrowGraph t) :=
  Function.iterate_succ_apply' _ _ _

lemma narrow_bound (t : ℕ) (p u : Point) (hit : Near (narrowGraph t) p u) :
    ht p ≤ (3*((t:ℤ)+1)+1)/2 := by
  induction t generalizing p u with
  | zero =>
    have a := near_iff.mp hit
    simp [narrowGraph,narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t ih =>
    rw [narrow_succ] at hit
    rcases near_union.mp hit with h|h
    · have b := ih _ _ h
      omega
    obtain ⟨w,a|a⟩ := near_free (near_mono (next_subset _ _) h)
    · have b := ih _ _ a.touch
      omega
    have old := ih _ _ a.touch
    obtain ⟨s,type,_⟩ := narrow_phase t _ _ _ a
    have d := turn_step s a.2.2.1
    have turn := flip_axis s a.2.2.1
    unfold Axial at type turn
    unfold ht at *
    unfold Adj at d
    omega

/-! ## A Pascal recurrence for the two leading rows -/

def lamp : ℕ → ℤ → Prop
  | 0, j => j = 0
  | a+1, j => ¬ (lamp a j ↔ lamp a (j-1))

lemma lamp_range (a : ℕ) (j : ℤ) (h : lamp a j) : 0 ≤ j ∧ j ≤ a := by
  induction a generalizing j with
  | zero => simp only [lamp] at h; omega
  | succ a ih =>
    by_contra e
    apply h
    exact ⟨fun b => by have := ih _ b; omega, fun b => by have := ih _ b; omega⟩

lemma lamp_double (a : ℕ) (j : ℤ) :
    (lamp (2*a) (2*j) ↔ lamp a j) ∧ ¬lamp (2*a) (2*j+1) := by
  induction a generalizing j with
  | zero => simp only [lamp]; omega
  | succ a ih =>
    have h := ih j
    have g := ih (j-1)
    rw [show 2*(a+1)=2*a+1+1 by omega]
    simp only [lamp,show 2*j+1-1 = 2*j by omega,
      show 2*j-1 = 2*(j-1)+1 by omega,show 2*(j-1)+1-1 = 2*(j-1) by omega]
    tauto

lemma lamp_twice (a : ℕ) (j : ℤ) :
    (lamp (2*a+1) (2*j) ↔ lamp a j) ∧ (lamp (2*a+1) (2*j+1) ↔ lamp a j) := by
  have h := lamp_double a j
  have g := lamp_double a (j-1)
  simp only [lamp,show 2*j+1-1 = 2*j by omega,show 2*j-1 = 2*(j-1)+1 by omega]
  tauto

theorem lamp_full (k : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j < ((2^k : ℕ) : ℤ)) :
    lamp (2^k-1) j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hi
    simp only [pow_zero,Nat.sub_self,lamp]
    omega
  | succ k ih =>
    have p : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ] at hi
    rw [pow_succ,show (2:ℕ)^k*2-1=2*(2^k-1)+1 by omega]
    have h := lamp_twice (2^k-1) (j/2)
    have g := ih (j/2) (by omega) (by omega)
    rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
    · exact e.symm ▸ (h.1.mpr g)
    · exact e.symm ▸ (h.2.mpr g)

def tip (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+1-j)
def land (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+2-j)
def southwest (p : Point) : Point := (p.1-1,p.2-1)

lemma tip_active {a : ℕ} {j : ℤ} (h : lamp a j) : narrowActive (tip a j) = true := by
  have b := lamp_range a j h
  simp only [narrowActive,decide_eq_true_eq,tip,ne_eq,Prod.mk.injEq]
  omega

lemma land_active {a : ℕ} {j : ℤ} (h : lamp a j ∨ lamp a (j-1)) :
    narrowActive (land a j) = true := by
  simp only [narrowActive,decide_eq_true_eq,land,ne_eq,Prod.mk.injEq]
  rcases h with h|h <;> have b := lamp_range a _ h <;> omega

lemma new_high {t : ℕ} {p q : Point} (bound : (3*((t:ℤ)+1)+1)/2 < ht q) :
    Near (narrowGraph (t+1)) q p ↔ ∃ u, Offer narrowActive (narrowGraph t) u p q := by
  rw [narrow_succ,step,near_union]
  constructor
  · rintro (a|a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ a) bound)
    obtain ⟨u,h|h⟩ := near_free (near_mono (next_subset _ _) a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ h.touch) bound)
    · exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    right
    rw [show addedEdges narrowActive (narrowGraph t) = Free narrowActive (narrowGraph t)
        from narrow_unobstructed t]
    exact near_symm (edge_near (free_iff.mpr ⟨u,p,q,h,rfl⟩))

lemma above_allowed {t : ℕ} {p q : Point} (h : ht p = (3*((t:ℤ)+1)+1)/2)
    (x : p.1 ≤ q.1) (y : p.2 ≤ q.2) (b : p ≠ q) :
    Allowed (narrowGraph t) (mkEdge p q) := by
  constructor
  · intro m
    have r := narrow_bound _ _ _ (near_symm (edge_near m))
    simp only [ne_eq, Prod.ext_iff, ht] at *
    omega
  · rintro ⟨d,m⟩
    rw [edge_diag] at d
    rw [edge_cross] at m
    have r := narrow_bound _ _ _ (edge_near m)
    simp only [ht] at *
    omega

lemma high_axis {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a)) u p q)
    (z : ht q = 3*(a:ℤ)+3) :
    ht p = 3*(a:ℤ)+2 ∧ (q = p+(0,1) ∨ q = p+(1,0)) := by
  have b := narrow_bound _ _ _ o.touch
  obtain ⟨e,s,_⟩ := narrow_phase (2*a) _ _ _ o
  have g := turn_step e o.2.2.1
  have l := flip_axis e o.2.2.1
  simp only [Axial,Adj,ht,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at *
  omega

lemma high_diag {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a+1)) u p q)
    (z : ht q = 3*(a:ℤ)+5) : p = southwest q := by
  have b := narrow_bound _ _ _ o.touch
  have e := (narrow_phase (2*a+1) _ _ _ o).1
  have g := turn_step e o.2.2.1
  simp only [Adj,ht,southwest,Prod.ext_iff] at *
  omega

section

def OddRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a)) (tip a j) u ↔ lamp a j ∧ u = southwest (tip a j)

def AxRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a+1)) (land a j) u ↔
    (lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))

variable {a : ℕ}

lemma OddRow.offer (row : OddRow a) {j : ℤ} (h : lamp a j) {q : Point}
    (dir : q = tip a j+(1,0) ∨ q = tip a j+(0,1)) :
    Offer narrowActive (narrowGraph (2*a)) (southwest (tip a j)) (tip a j) q := by
  refine ⟨tip_active h, near_single.mpr (fun w => by simp only [row j w, h, true_and]), ?_, ?_⟩
  · rcases dir with rfl|rfl <;> simp [Turn,southwest,branchDirs]
  · apply above_allowed
    · simp only [ht,tip]; omega
    all_goals rcases dir with rfl|rfl <;> simp [ne_eq]

lemma OddRow.axis (row : OddRow a) : AxRow a := by
  intro j u
  have top : ht (land a j) = 3*(a:ℤ)+3 := by simp only [land,ht]; omega
  rw [new_high (by omega)]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨z,dir⟩ := high_axis h top
    have touched := h.touch
    rcases dir with d|d
    · have e : u = tip a j := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inl ⟨((row _ _).mp touched).1,rfl⟩
    · have e : u = tip a (j-1) := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inr ⟨((row _ _).mp touched).1,rfl⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,row.offer h (.inr (by simp [land,tip]; omega))⟩
    · exact ⟨_,row.offer h (.inl (by simp [land,tip]; omega))⟩

lemma AxRow.single (row : AxRow a) (j : ℤ) (u : Point) :
    neighbors (narrowGraph (2*a+1)) (land a j) = {u} ↔
    lamp (a+1) j ∧ ((lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))) := by
  have different : tip a j ≠ tip a (j-1) := by
    simp only [ne_eq,tip,Prod.mk.injEq]; omega
  rw [near_single,lamp]
  constructor
  · intro h
    have part := (row j u).mp ((h u).mpr rfl)
    refine ⟨?_,part⟩
    intro same
    have both : lamp a j ∧ lamp a (j-1) := by tauto
    have e := (h _).mp ((row j _).mpr (.inl ⟨both.1,rfl⟩))
    have f := (h _).mp ((row j _).mpr (.inr ⟨both.2,rfl⟩))
    exact different (e.trans f.symm)
  · rintro ⟨one,⟨v,rfl⟩|⟨v,rfl⟩⟩ w
    · rw [row j w]
      have z : ¬lamp a (j-1) := by tauto
      simp only [v,z,true_and,false_and,or_false]
    · rw [row j w]
      have z : ¬lamp a j := by tauto
      simp only [v,z,true_and,false_and,false_or]

lemma AxRow.next (row : AxRow a) : OddRow (a+1) := by
  intro j u
  rw [show 2*(a+1)=2*a+1+1 by omega]
  have top : ht (tip (a+1) j) = 3*(a:ℤ)+5 := by
    simp only [ht,tip]; omega
  have back : southwest (tip (a+1) j) = land a j := by
    simp only [southwest,tip,land,Prod.mk.injEq]; omega
  rw [new_high (by omega),back]
  constructor
  · rintro ⟨w,h⟩
    have e := (high_diag h top).trans back
    subst u
    exact ⟨((row.single _ _).mp h.2.1).1,rfl⟩
  · rintro ⟨h,rfl⟩
    have one : lamp a j ∨ lamp a (j-1) := by rw [lamp] at h; tauto
    have act := land_active one
    have g : Allowed (narrowGraph (2*a+1)) (mkEdge (land a j) (tip (a+1) j)) := by
      apply above_allowed <;> simp only [ht,land,tip,ne_eq,Prod.mk.injEq] <;> omega
    rcases one with o|o
    · refine ⟨tip a j,act,(row.single _ _).mpr ⟨h,.inl ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a j).1,(land a j).2-(tip a j).2) = ((0,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide
    · refine ⟨tip a (j-1),act,(row.single _ _).mpr ⟨h,.inr ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a (j-1)).1,(land a j).2-(tip a (j-1)).2) = ((1,0) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide

theorem odd_row (a : ℕ) : OddRow a := by
  induction a with
  | zero =>
    intro j u
    change Near narrowSeed (tip 0 j) u ↔ _
    rw [near_iff]
    simp only [tip,narrowSeed,mkEdge,mem_singleton,lamp,southwest]
    split_ifs <;> simp only [Prod.ext_iff] <;> omega
  | succ a ih => exact ih.axis.next

theorem axial_row (a : ℕ) : AxRow a := (odd_row a).axis

end

/-! ## Dyadic specialization -/

lemma at_time (k : ℕ) :
    2^(k+1) - 1 = 2*(2^k-1)+1 := by
  have pos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

lemma outer_tips (k : ℕ) :
    let h := ((2^k : ℕ) : ℤ)
    let S := narrowGraph (2^(k+1) - 1)
    neighbors S (2*h,h) = {(2*h-1,h)} ∧ neighbors S (h,2*h) = {(h,2*h-1)} := by
  dsimp only
  rw [at_time]
  let a : ℕ := 2^k - 1
  let h : ℤ := (2^k:ℕ)
  have pos : (0:ℤ)<h := by
    have hn : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    dsimp only [h]
    omega
  have diag : ((a:ℕ):ℤ) = h - 1 := by dsimp only [a,h] at *; omega
  have right : (2*h,h) = land a h := by simp only [land,Prod.mk.injEq]; omega
  have left : (h,2*h) = land a 0 := by simp only [land,Prod.mk.injEq]; omega
  constructor
  · apply near_single.mpr
    intro u
    rw [right,axial_row a h u]
    have last : lamp a (h-1) := lamp_full k _ (by omega) (by change h-1 < h; omega)
    have empty : ¬ lamp a h := fun g => by have := lamp_range _ _ g; omega
    simp only [empty,false_and,false_or,last,true_and]
    have eq : tip a (h-1) = (2*h-1,h) := by simp only [tip,Prod.mk.injEq]; omega
    rw [eq]
  · apply near_single.mpr
    intro u
    rw [left,axial_row a 0 u]
    have first : lamp a 0 := lamp_full k _ (by omega) pos
    have empty : ¬ lamp a (0-1) := fun g => by have := lamp_range _ _ g; omega
    simp only [empty,false_and,or_false,first,true_and]
    have eq : tip a 0 = (h,2*h-1) := by simp only [tip,Prod.mk.injEq]; omega
    rw [eq]

lemma upper_pair (k : ℕ) (p q : Point)
    (a : Near (narrowGraph (2^(k+1)-1)) p q) :
    let h : ℤ := (2^k:ℕ)
    ht p ≤ 3*h ∧ ht p + ht q < 6*h := by
  let h : ℤ := (2^k : ℕ)
  let b : ℕ := 2^k-1
  have pos : (0:ℤ)<h := by
    have hn : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    dsimp only [h]
    omega
  have diag : (b:ℤ) = h - 1 := by dsimp only [b,h] at *; omega
  rw [at_time] at a
  change Near (narrowGraph (2*b+1)) p q at a
  change ht p ≤ 3*h ∧ ht p + ht q < 6*h
  have cp := narrow_bound _ _ _ a
  have cq := narrow_bound _ _ _ (near_symm a)
  by_cases top : ht p = 3*h
  · have pp : p = land b (p.1 - h) := by
      simp only [ht] at top
      simp only [land,Prod.ext_iff]
      omega
    have inc := (axial_row b (p.1-h) q).mp (pp ▸ a)
    rcases inc with ⟨_,e⟩|⟨_,e⟩ <;> simp only [ht,e,tip] at top ⊢ <;> omega
  omega

lemma upper_covered (k : ℕ) (p : Point) (act : narrowActive p = true)
    (lo : 3*((2^k:ℕ):ℤ)-1 ≤ ht p) (hi : ht p ≤ 3*((2^k:ℕ):ℤ)) :
    (neighbors (narrowGraph (2^(k+1)-1)) p).Nonempty := by
  rw [at_time]
  let h : ℤ := (2^k : ℕ)
  let b : ℕ := 2^k-1
  have pos : (0:ℤ)<h := by
    have hn : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    dsimp only [h]
    omega
  have diag : (b:ℤ)=h-1 := by dsimp only [h,b] at *; omega
  change 3*h-1 ≤ ht p at lo
  change ht p ≤ 3*h at hi
  simp only [narrowActive,decide_eq_true_eq] at act
  unfold ht at lo hi
  by_cases top : p.1+p.2=3*h
  · have pp : p = land b (p.1-h) := by simp only [land,Prod.ext_iff]; omega
    rw [pp]
    by_cases r : p.1=2*h
    · exact ⟨tip b (p.1-h-1),(axial_row b _ _).mpr (.inr
        ⟨lamp_full k _ (by omega) (by change _ < h; omega), rfl⟩)⟩
    · exact ⟨tip b (p.1-h),(axial_row b _ _).mpr (.inl
        ⟨lamp_full k _ (by omega) (by change _ < h; omega), rfl⟩)⟩
  have pp : p = tip b (p.1-h) := by simp only [tip,Prod.ext_iff]; omega
  rw [pp, narrow_succ]
  refine ⟨southwest (tip b (p.1-h)), near_mono (T:=step narrowActive (narrowGraph (2*b))) subset_union_left ?_⟩
  exact (odd_row b _ _).mpr ⟨lamp_full k _ (by omega) (by change _ < h; omega),rfl⟩

end DyadicTopTwo

open DyadicTopTwo

theorem OMA.solution : OMA.R_oeis_a194697_R1.H2 := by
  intro k
  obtain ⟨a,b⟩ := outer_tips k
  refine ⟨a,b,?_,?_⟩
  · intro p q e
    obtain ⟨bound,sum⟩ := upper_pair k p q e
    exact ⟨bound,by simpa only [ht,add_assoc] using sum⟩
  · exact fun p act lo hi => upper_covered k p act lo hi
