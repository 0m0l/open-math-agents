import OMAReductions.R_mo_466455_R1

/-!
# Rigidity from angular defects on a quadrilateral zone surface

This reduction discharges the signed quadrilateral zone-chart case of
MO 466455.R1.H2, separating the general metric problem from two combinatorial obligations. It does
not settle the full question. The chart consists of the common facet
incidences, oriented opposite-edge belts, vertex sign labels, and equal
opposite edge lengths in the first realization. There is no assumption
of parallel edges, equality of face angles, matched vectors, or any
ambient congruence. A generic zonotope's sign-vector and belt
description motivates these data. This file does not use a black-box
classification of which abstract graphs admit them.

On each face, adjacent exposed edges give two supporting functionals
whose signs force the two diagonals to be independent. They span the
facet plane. Equality of opposite edge lengths therefore makes each
face a parallelogram, in both realizations. Opposite-edge belt walks
propagate the oriented vectors globally. The change in the four face
angles is an alternating checkerboard. Weighting each vertex's angular
defect by the product of two chosen sign labels isolates precisely
faces of that generator pair, recovering all pairwise angles. Edge
lengths recover the diagonal Gram entries. The ensuing linear isometry
matches all edge vectors; connectedness makes the translation global.

Problem: Moritz Winter, https://mathoverflow.net/questions/466455 .
Background on zonotope face and arrangement combinatorics: David Eppstein,
“Zonohedra and Zonotopes,” https://www.ics.uci.edu/~eppstein/junkyard/ukraine/ukraine.html .
The condition here is the explicit finite chart below.
-/

namespace OMA.R_mo_466455_R1_H2_R2

open OMA.S_mo_466455 InnerProductGeometry
/-- The remaining metric rigidity problem when some facet is not a parallelogram. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ¬ (∀ f, Facet v f → ∃ a b c d,
      f={a,b,c,d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a+v c=v b+v d) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

/-- Recover the common labelled facets from the common edge graph in the
parallelogram-faced case. No metric or congruence claim is needed here. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ f, Facet v f → ∃ a b c d,
      f={a,b,c,d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a+v c=v b+v d) →
    ∀ f, Facet v f ↔ Facet w f

/-- Construct the ordinary signed vertex labels and connected opposite-edge belts
for a single parallelogram-faced convex polyhedron. This condition involves
only one realization; it asks for no defect recovery or rigidity theorem. -/
def H3 : Prop :=
  ∀ (n : ℕ) (v : Fin n → Space), 5≤n → HasVertices v → (∀ f, Facet v f → ∃ a b c d,
      f={a,b,c,d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a+v c=v b+v d) →
  ∃ (m:ℕ) (fs:Finset (Finset (Fin n))) (c:fs → Bool×Bool → Fin n) (p q:fs → Fin m)
    (b:Fin n → Fin m → Bool) (k:fs → Fin m → Bool) (r:Fin m → Fin n×Fin n),
  let x (f:fs) (s:Bool) := (c f (false,s),c f (true,s))
  let y (f:fs) (t:Bool) := (c f (t,false),c f (t,true))
  let L (e:Fin n×Fin n) := dist (v e.1) (v e.2)
  let O (i j:Fin n×Fin n) := ∃ f s, (i=x f s ∧ j=x f (!s)) ∨ (i=y f s ∧ j=y f (!s))
  (∀ f, f∈fs ↔ Facet v f) ∧ (∀ f, Function.Injective (c f)) ∧
  (∀ (f:fs) i, i∈f.val ↔ ∃ z, i=c f z) ∧
  (∀ (f:fs) z i, (i∈f.val ∧ Edge v (c f z) i) ↔ i=c f (!z.1,z.2) ∨ i=c f (z.1,!z.2)) ∧
  (∀ f, p f<q f) ∧ (∀ i j, i<j → ∃ f, i=p f ∧ j=q f) ∧
  (∀ f t s j, b (c f (t,s)) j=if j=p f then t else if j=q f then s else k f j) ∧
  (∀ i, Edge v (r i).1 (r i).2) ∧
  (∀ f s, Relation.ReflTransGen O (r (p f)) (x f s)) ∧
  (∀ f t, Relation.ReflTransGen O (r (q f)) (y f t)) ∧
  (∀ i j, Relation.ReflTransGen (fun i j => ∃ f z, i=c f z ∧ (j=c f (!z.1,z.2) ∨ j=c f (z.1,!z.2))) i j) ∧
  ∀ f, L (x f false)=L (x f true) ∧ L (y f false)=L (y f true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_mo_466455_R1.H2 := by
  classical
  intro h₁ h₂ h₃ n v w hn hv hw edges distEdge ang
  by_cases faceCase : (∀ f, Facet v f → ∃ a b c d,
      f={a,b,c,d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a+v c=v b+v d)
  swap
  · exact h₁ n v w hn hv hw edges distEdge ang faceCase
  have same := h₂ n v w hn hv hw edges faceCase
  obtain ⟨m,fs,c,p,q,bits,fixedBit,rep,cv,cinj,cmem,near,inc,occ,chart,repEdge,beltP,beltQ,connected,oppLen⟩ :=
    h₃ n v hn hv faceCase
  have cw (f) := (cv f).trans (same f)


  let fan {n : ℕ} (z : Fin n → Space) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
      if i∈S then ∑ j : Fin n, ∑ k : Fin n,
        if j<k ∧ j∈S ∧ k∈S ∧ Edge z i j ∧ Edge z i k then
          angle (z j - z i) (z k - z i) else 0 else 0

  have curve {n : ℕ} (z : Fin n → Space) (i : Fin n) (fs : Finset (Finset (Fin n)))
      (hs : ∀ s, s∈fs ↔ Facet z s) :
      angularDefect z i=2*Real.pi - ∑ f:fs, fan z i f := by
    classical
    rw [angularDefect,Finset.sum_coe_sort]
    congr 1
    calc
      _ = ∑ s : Finset (Fin n), if s∈fs then fan z i s else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s∈fs <;> by_cases k : i∈s <;> simp [fan,h,k,← hs]
      _ = _ := by rw [← Finset.sum_filter]; simp

  have fan_corner {n : ℕ} (z : Fin n → Space) (i : Fin n) (s : Finset (Fin n))
      (hi : i∈s) (a b : Fin n) (hab : a ≠ b)
      (pairs : ∀ j, (j∈s ∧ Edge z i j) ↔ j=a ∨ j=b) :
      fan z i s = angle (z a-z i) (z b-z i) := by
    classical
    have aux (a b : Fin n) (ab : a < b)
        (hp : ∀ j, (j∈s ∧ Edge z i j) ↔ j=a ∨ j=b) :
        fan z i s = angle (z a-z i) (z b-z i) := by
      have H (j k : Fin n) : (j<k ∧ j∈s ∧ k∈s ∧ Edge z i j ∧ Edge z i k) ↔ (j=a ∧ k=b) := by
        constructor
        · rintro ⟨jk,jf,kf,ej,ek⟩
          rcases (hp j).1 ⟨jf,ej⟩ with rfl|rfl <;> rcases (hp k).1 ⟨kf,ek⟩ with rfl|rfl <;> simp_all <;> omega
        · rintro ⟨rfl,rfl⟩
          have h1 := (hp j).2 (Or.inl rfl)
          have h2 := (hp k).2 (Or.inr rfl)
          exact ⟨ab,h1.1,h2.1,h1.2,h2.2⟩
      simp only [fan,if_pos hi]
      simp_rw [H, ite_and]
      simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
    rcases lt_or_gt_of_ne hab with h|h
    · exact aux a b h pairs
    · rw [angle_comm]
      exact aux b a h (fun j => (pairs j).trans or_comm)

  let signed (t : Bool) (x : Space) := if t then -x else x

  have atCorner {n : ℕ} (z : Fin n → Space) (f : Finset (Fin n)) (c : (Bool × Bool) → Fin n)
      (inj : Function.Injective c) (mem : ∀ i, i∈f ↔ ∃ k, i=c k)
      (near : ∀ k j, (j∈f ∧ Edge z (c k) j) ↔ j=c (!k.1,k.2) ∨ j=c (k.1,!k.2))
      (p q : Space) (dp : ∀ s, z (c (true,s))-z (c (false,s))=p)
      (dq : ∀ t, z (c (t,true))-z (c (t,false))=q) (t s : Bool) :
      fan z (c (t,s)) f = angle (signed t p) (signed s q) := by
    have H (t s : Bool) : c (!t,s) ≠ c (t,!s) := by
      intro e
      have := congrArg Prod.fst (inj e)
      cases t <;> simp at this
    rw [fan_corner z (c (t,s)) f ((mem _).2 ⟨_,rfl⟩) _ _ (H t s) (near (t,s))]
    have X : z (c (!t,s))-z (c (t,s)) = signed t p := by
      cases t
      · simpa [signed] using dp s
      · simpa [signed,neg_sub] using congrArg Neg.neg (dp s)
    have Y : z (c (t,!s))-z (c (t,s)) = signed s q := by
      cases s
      · simpa [signed] using dq t
      · simpa [signed,neg_sub] using congrArg Neg.neg (dq t)
    rw [X,Y]

  have diffFace {n : ℕ} (z y : Fin n → Space) (i : Fin n) (f : Finset (Fin n)) (c : (Bool × Bool) → Fin n)
      (inj : Function.Injective c) (mem : ∀ j, j∈f ↔ ∃ k, j=c k)
      (p q p' q' : Space)
      (az : ∀ t s, fan z (c (t,s)) f=angle (signed t p) (signed s q))
      (ay : ∀ t s, fan y (c (t,s)) f=angle (signed t p') (signed s q')) :
      let d:=angle p q - angle p' q'
      fan z i f-fan y i f =
        (if i=c (false,false) then d else 0)-(if i=c (false,true) then d else 0)-
        (if i=c (true,false) then d else 0)+(if i=c (true,true) then d else 0) := by
    classical
    by_cases hi : i∈f
    · obtain ⟨⟨t,s⟩,rfl⟩:=(mem i).1 hi
      cases t <;> cases s <;> simp [az,ay,inj.eq_iff,signed,angle_neg_left,angle_neg_right]
    · have eq (k : (Bool × Bool)) : i ≠ c k := fun he => hi ((mem _).2 ⟨k,he⟩)
      simp [fan,hi,eq]

  have par (a b c d:Space)
      (h₁ : dist a b = dist c d) (h₂ : dist b c = dist d a)
      (cross : ∃ t s : ℝ, a+t • (c-a)= b+s • (d-b)) :
      b-a=c-d ∧ d-a=c-b := by
    obtain ⟨t,s,h⟩:=cross
    let m := b+d-a-c
    have hn1 := congrArg (fun r:ℝ => r^2) h₁
    have hn2 := congrArg (fun r:ℝ => r^2) h₂
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right] at hn1 hn2
    have kx : inner ℝ m (c-a) = 0 := by
      dsimp[m]
      simp only [inner_sub_left,inner_sub_right,inner_add_left]
      simp only [real_inner_comm b a,real_inner_comm c a,real_inner_comm d a,
        real_inner_comm c b,real_inner_comm d b,real_inner_comm d c] at *
      linarith
    have ky : inner ℝ m (d-b) = 0 := by
      dsimp[m]
      simp only [inner_sub_left,inner_sub_right,inner_add_left]
      simp only [real_inner_comm b a,real_inner_comm c a,real_inner_comm d a,
        real_inner_comm c b,real_inner_comm d b,real_inner_comm d c] at *
      linarith
    have rep : m = (2*t-1) • (c-a) + (1-2*s) • (d-b) := by
      dsimp[m]; linear_combination (norm := module) (-2:ℝ) • h
    have hz : inner ℝ m m = 0 := by
      calc
        _ = inner ℝ m ((2*t-1) • (c-a) + (1-2*s) • (d-b)) := congrArg _ rep
        _ = 0 := by simp [inner_add_right,real_inner_smul_right,kx,ky]
    have mz := inner_self_eq_zero.mp hz
    dsimp[m] at mz
    constructor <;> linear_combination (norm := abel) mz

  let xy {F V : Type} (c : F → (Bool × Bool) → V) (f:F) (s:Bool) : V×V := (c f (false,s),c f (true,s))
  let yx {F V : Type} (c : F → (Bool × Bool) → V) (f:F) (t:Bool) : V×V := (c f (t,false),c f (t,true))
  let Opp {F V : Type} (c : F → (Bool × Bool) → V) (i j : V×V) : Prop :=
    ∃ (f:F) (b:Bool), (i=xy c f b ∧ j=xy c f (!b)) ∨ (i=yx c f b ∧ j=yx c f (!b))
  let Adj {F V : Type} (c : F → (Bool × Bool) → V) (i j : V) : Prop :=
    ∃ (f:F) (k:(Bool × Bool)), i=c f k ∧ (j=c f (!k.1,k.2) ∨ j=c f (k.1,!k.2))
  let diff {V : Type} (z : V → Space) (e : V×V) := z e.2-z e.1
  let len {V : Type} (z : V → Space) (e : V×V) := dist (z e.1) (z e.2)
  let diagonal {V : Type} (z : V → Space) (c : (Bool × Bool) → V) :=
    ∃ t s : ℝ, z (c (false,false)) + t • (z (c (true,true)) - z (c (false,false))) =
      z (c (true,false)) + s • (z (c (false,true)) - z (c (true,false)))
  /- Two incident exposed edges give functionals with opposite sign patterns on
  the diagonals. Thus the diagonals are independent and span the facet plane. -/
  have crossing {n : ℕ} (z : Fin n → Space) (f : Finset (Fin n)) (c : (Bool × Bool) → Fin n)
      (fac : Facet z f) (inj : Function.Injective c) (mem : ∀ k, c k∈f)
      (ab : Edge z (c (false,false)) (c (true,false)))
      (bc : Edge z (c (true,false)) (c (true,true))) : diagonal z c := by
    let a:=c (false,false); let b:=c (true,false); let g:=c (true,true); let d:=c (false,true)
    let u:=z g-z a; let v:=z d-z b
    obtain ⟨F,bF,_,hF⟩:=ab.2
    obtain ⟨G,bG,_,hG⟩:=bc.2
    have sgn (U : Space) (t:ℝ) (s : Finset (Fin n))
        (hs : ∀ i, inner ℝ U (z i) ≤ t ∧ (i∈s ↔ inner ℝ U (z i)=t))
        (i j : Fin n) (hi : i∈s) (hj : j∉s) : inner ℝ U (z j-z i) < 0 := by
      have := lt_of_le_of_ne (hs j).1 (fun e => hj ((hs j).2.mpr e))
      rw [inner_sub_right,(hs i).2.mp hi]; linarith
    have fu : inner ℝ F u < 0 := sgn F bF _ hF a g (by simp [a]) (by simp [g,inj.eq_iff])
    have fv : inner ℝ F v < 0 := sgn F bF _ hF b d (by simp [b]) (by simp [d,inj.eq_iff])
    have gv : inner ℝ G v < 0 := sgn G bG _ hG b d (by simp [b]) (by simp [d,inj.eq_iff])
    have gu : 0 < inner ℝ G u := by
      have := sgn G bG _ hG g a (by simp [g]) (by simp [a,inj.eq_iff])
      dsimp[u]; rw [inner_sub_right] at *; linarith
    have lin : LinearIndependent ℝ ![u,v] := by
      rw [linearIndependent_fin2]
      change v≠0 ∧ ∀ t : ℝ, t • v ≠ u
      constructor
      · intro e; rw[e,inner_zero_right] at fv; linarith
      · intro t h
        have tF := congrArg (fun x => inner ℝ F x) h
        have tG := congrArg (fun x => inner ℝ G x) h
        simp only [real_inner_smul_right] at tF tG
        rcases le_or_gt 0 t with hh|hh
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh gv.le]
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos hh.le fv.le]
    let L:=affineSpan ℝ (z '' (f : Set (Fin n)))
    have belong (k:(Bool × Bool)) : z (c k)∈L := subset_affineSpan ℝ _ ⟨c k,mem k,rfl⟩
    have mu : u∈L.direction := AffineSubspace.vsub_mem_direction (belong (true,true)) (belong (false,false))
    have mv : v∈L.direction := AffineSubspace.vsub_mem_direction (belong (false,true)) (belong (true,false))
    have sub : Submodule.span ℝ ({u,v} : Set Space) ≤ L.direction := by
      apply Submodule.span_le.2
      intro x h
      rcases (Set.mem_insert_iff.mp h) with e|e
      · exact e ▸ mu
      · exact (Set.mem_singleton_iff.mp e) ▸ mv
    have whole : Submodule.span ℝ ({u,v} : Set Space) = L.direction := by
      apply Submodule.eq_of_le_of_finrank_eq sub
      rw [show Module.finrank ℝ L.direction=2 from fac.2, ← Matrix.range_cons_cons_empty _ _ ![]]
      simp [finrank_span_eq_card lin]
    have ba : z b-z a∈L.direction := AffineSubspace.vsub_mem_direction (belong (true,false)) (belong (false,false))
    rw [← whole] at ba
    obtain ⟨t,s,H⟩:=Submodule.mem_span_pair.mp ba
    refine ⟨t,-s,?_⟩
    change z a + t • u = z b + -s • v
    linear_combination (norm := module) H

  have propagate {D T : Type} {R : D → D → Prop} (g : D → T)
      (step : ∀ i j, R i j → g i=g j) {i j : D} (walk : Relation.ReflTransGen R i j) :
      g i=g j := by
    induction walk with
    | refl => rfl
    | tail h s ih => exact ih.trans (step _ _ s)

  have opp {F V : Type} (c : F → (Bool × Bool) → V) (z : V → Space)
      (hl : ∀ f, len z (xy c f false)=len z (xy c f true) ∧ len z (yx c f false)=len z (yx c f true))
      (cross : ∀ f, diagonal z (c f)) :
      ∀ x y, Opp c x y → diff z x=diff z y := by
    rintro x y ⟨f,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    all_goals
      let a:=z (c f (false,false)); let b:=z (c f (true,false))
      let d:=z (c f (false,true)); let b':=z (c f (true,true))
      have L₁ : dist a b = dist b' d := (hl f).1.trans (dist_comm _ _)
      have L₂ : dist b b' = dist d a := (hl f).2.symm.trans (dist_comm _ _)
      have P := par a b b' d L₁ L₂ (cross f)
    · cases s; exact P.1; exact P.1.symm
    · cases s; exact P.2; exact P.2.symm

  have dirs : ∀ z ∈ [v,w], ∀ f, (∀ s, diff z (xy c f s)=diff z (rep (p f))) ∧
                          (∀ t, diff z (yx c f t)=diff z (rep (q f))) := by
    have ep (f:fs) (s : Bool) : Edge v (c f (false,s)) (c f (true,s)) :=
      ((near f (false,s) _).2 (Or.inl rfl)).2
    have eq (f:fs) (t : Bool) : Edge v (c f (t,false)) (c f (t,true)) :=
      ((near f (t,false) _).2 (Or.inr rfl)).2
    have hlw (f:fs) : len w (xy c f false)=len w (xy c f true) ∧
                           len w (yx c f false)=len w (yx c f true) := by
      constructor
      · exact (distEdge _ _ (ep f false)).symm.trans ((oppLen f).1.trans (distEdge _ _ (ep f true)))
      · exact (distEdge _ _ (eq f false)).symm.trans ((oppLen f).2.trans (distEdge _ _ (eq f true)))
    have crossV (f:fs) := crossing v f (c f) ((cv _).1 f.property) (cinj f)
      (fun k => (cmem f _).2 ⟨k,rfl⟩) (ep f false) (eq f true)
    have crossW (f:fs) := crossing w f (c f) ((cw _).1 f.property) (cinj f)
      (fun k => (cmem f _).2 ⟨k,rfl⟩) ((edges _ _).1 (ep f false)) ((edges _ _).1 (eq f true))
    intro z hz f
    have H (z : Fin n → Space) (hopp : ∀ x y, Opp c x y → diff z x=diff z y) :
      (∀ s, diff z (xy c f s)=diff z (rep (p f))) ∧
      (∀ t, diff z (yx c f t)=diff z (rep (q f))) :=
      ⟨fun s => (propagate (diff z) hopp (beltP f s)).symm,
       fun t => (propagate (diff z) hopp (beltQ f t)).symm⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact H _ (opp _ _ oppLen crossV)
    · exact H _ (opp _ _ hlw crossW)

  let e (s : Bool) : ℝ := if s then -1 else 1
  have recover {V G F : Type} [LinearOrder G] [Fintype F] [Fintype V] [DecidableEq V]
      (p q : F → G) (orient : ∀ f, p f < q f)
      (corner : F → Bool → Bool → V) (label : V → G → Bool) (other : F → G → Bool)
      (chart : ∀ f t s j, label (corner f t s) j =
        if j=p f then t else if j=q f then s else other f j)
      (delta : G → G → ℝ)
      (curv : ∀ v, ∑ f : F,
         ((if v=corner f false false then delta (p f) (q f) else 0)
          - (if v=corner f false true then delta (p f) (q f) else 0)
          - (if v=corner f true false then delta (p f) (q f) else 0)
          + (if v=corner f true true then delta (p f) (q f) else 0))=0)
      (a b : G) (ab : a < b) (occ : ∃ f, a=p f ∧ b=q f) : delta a b=0 := by
    classical
    let w (v:V) := e (label v a)*e (label v b)
    have char (f:F) : w (corner f false false)-w (corner f false true)-
        w (corner f true false)+w (corner f true true)=
        if a=p f ∧ b=q f then 4 else 0 := by
      have pq := orient f
      dsimp[w];simp only [chart]
      rcases eq_or_ne a (p f) with A|A <;> rcases eq_or_ne a (q f) with B|B <;>
        rcases eq_or_ne b (p f) with X|X <;> rcases eq_or_ne b (q f) with Y|Y
      all_goals first | order | (simp [A,B,X,Y,e, ne_of_lt pq, (ne_of_lt pq).symm] <;> try ring)
    let t (f:F) (v:V) :=
         ((if v=corner f false false then delta (p f) (q f) else 0)
         - (if v=corner f false true then delta (p f) (q f) else 0)
         - (if v=corner f true false then delta (p f) (q f) else 0)
         + (if v=corner f true true then delta (p f) (q f) else 0))
    have hz : (∑ f:F, ∑ v:V, w v*t f v)=0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v hv;rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (curv v)
    have col (f:F) : (∑ v:V, w v*t f v) =
        (if a=p f ∧ b=q f then 4*delta a b else 0) := by
      dsimp only [t]
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      calc
        _ = (w (corner f false false)-w (corner f false true)-
            w (corner f true false)+w (corner f true true))*delta (p f) (q f) := by ring
        _ = _ := by
          rw[char];split_ifs with h
          · rw[h.1,h.2]
          · ring
    simp_rw [col] at hz
    let T:=Finset.univ.filter (fun f => a=p f ∧ b=q f)
    have hT : T.Nonempty := by
      obtain ⟨f,h⟩:=occ; exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have H : (T.card:ℝ)*(4*delta a b)=0 := by
      simpa [T,Finset.sum_ite, nsmul_eq_mul] using hz
    have hpos : (0:ℝ)<T.card := by exact_mod_cast hT.card_pos
    rcases mul_eq_zero.mp H with h|h
    · linarith
    · linarith

  let comb {G : Type} [Fintype G] (u : G → Space) : (G → ℝ) →ₗ[ℝ] Space := {
    toFun c := ∑ i, c i • u i
    map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum,mul_smul] }
  have gram {G : Type} [Fintype G] (u v : G → Space)
      (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
      ∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ c, T (comb u c) = comb v c := by
    classical
    let M := comb u
    let N := comb v
    have hn (c : G → ℝ) : ‖M c‖ = ‖N c‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change inner ℝ (∑ i, c i • u i) (∑ i, c i • u i) =
        inner ℝ (∑ i, c i • v i) (∑ i, c i • v i)
      simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]
    have hw {a b : G → ℝ} (eq : M a = M b) : N a = N b := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← map_sub, ← hn, map_sub, eq, sub_self, norm_zero]
    let rep (x : M.range) : G → ℝ := x.property.choose
    have spec (x : M.range) : M (rep x) = (x:Space) := x.property.choose_spec
    let L : M.range →ₗ[ℝ] Space := {
      toFun := fun x => N (rep x)
      map_add' := by
        intro x y; rw [← map_add]; apply hw
        rw [map_add, spec, spec, spec]; rfl
      map_smul' := by
        intro a x
        change N (rep (a • x)) = a • N (rep x)
        rw [← map_smul]; apply hw
        rw [map_smul, spec, spec]; rfl }
    let I : M.range →ₗᵢ[ℝ] Space := {
      toLinearMap := L,
      norm_map' := by
        intro x
        change ‖N (rep x)‖ = ‖(x:Space)‖
        rw [← hn, spec] }
    refine ⟨I.extend.toLinearIsometryEquiv rfl, fun c => ?_⟩
    let x : M.range := ⟨M c, c, rfl⟩
    change I.extend (x:Space) = N c
    rw [I.extend_apply x]
    exact hw (spec x)
  have anglesToGram {G : Type} [LinearOrder G] (u v : G → Space)
      (hn : ∀ i, ‖u i‖ = ‖v i‖)
      (ha : ∀ i j, i < j → InnerProductGeometry.angle (u i) (u j) =
                             InnerProductGeometry.angle (v i) (v j)) :
      ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j) := by
    intro i j
    have dir (a b : G) (hab : a<b) : inner ℝ (u a) (u b) = inner ℝ (v a) (v b) := by
      rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
          ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ha a b hab, hn a, hn b]
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact dir i j hij
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn]
    · rw [real_inner_comm (u j) (u i), real_inner_comm (v j) (v i)]; exact dir _ _ hji

  let U a := diff v (rep a)
  let W a := diff w (rep a)
  let delta a b := angle (U a) (U b)-angle (W a) (W b)
  have vn := dirs v (by simp)
  have wn := dirs w (by simp)
  have nearW (f:fs) (k:(Bool × Bool)) (j:Fin n) : (j∈f.val ∧ Edge w (c f k) j) ↔
      (j=c f (!k.1,k.2) ∨ j=c f (k.1,!k.2)) := by
    rw [← edges];exact near f k j
  have group (i:Fin n) (f:fs) :=
    diffFace v w i f (c f) (cinj f) (cmem f) (U (p f)) (U (q f)) (W (p f)) (W (q f))
      (atCorner v f (c f) (cinj f) (cmem f) (near f) _ _ (vn f).1 (vn f).2)
      (atCorner w f (c f) (cinj f) (cmem f) (nearW f) _ _ (wn f).1 (wn f).2)
  have angles a b (hab : a<b) : angle (U a) (U b)=angle (W a) (W b) := by
    apply sub_eq_zero.mp
    apply recover p q inc (fun f t s => c f (t,s))
        bits fixedBit chart delta _ a b hab (occ a b hab)
    intro i
    have H := ang i
    rw [curve v i fs cv, curve w i fs cw] at H
    calc
      _ = ∑ f:fs, (fan v i f - fan w i f) := Finset.sum_congr rfl fun f _ => (group i f).symm
      _ = 0 := by rw [Finset.sum_sub_distrib];linarith
  have norms (a: Fin m) : ‖U a‖=‖W a‖ := by
    change ‖v (rep a).2 - v (rep a).1‖ = ‖w (rep a).2 - w (rep a).1‖
    simpa [dist_eq_norm, norm_sub_rev (v (rep a).1), norm_sub_rev (w (rep a).1)]
      using distEdge _ _ (repEdge a)
  obtain ⟨T,ht⟩:=gram U W (anglesToGram U W norms angles)
  have tg (a:Fin m) : T (U a)=W a := by
    simpa [comb] using ht (fun j => if j=a then (1:ℝ) else 0)
  let g (i:Fin n) := w i - T (v i)
  have along (a b : Fin n) (i : Fin m) (ev : v b-v a=U i) (ew : w b-w a=W i) : g a=g b := by
    have M := congrArg (fun x => T x) ev
    simp only [map_sub] at M
    rw [tg, ← ew] at M
    dsimp[g];abel_nf at M ⊢
    linear_combination (norm := abel) M
  have step (i j : Fin n) (h:Adj c i j) : g i=g j := by
    obtain ⟨f,⟨t,s⟩,rfl,h⟩:=h
    rcases h with rfl|rfl
    · have h:=along _ _ _ ((vn f).1 s) ((wn f).1 s)
      cases t; exact h; exact h.symm
    · have h:=along _ _ _ ((vn f).2 t) ((wn f).2 t)
      cases s; exact h; exact h.symm
  let o : Fin n := ⟨0,by omega⟩
  let A : Space ≃ᵃⁱ[ℝ] Space := T.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ Space (g o))
  have mapA (i:Fin n) : A (v i)=w i := by
    have H:=propagate g step (connected o i)
    change g o+T (v i)=w i
    rw [H];dsimp[g];abel
  refine ⟨A.toIsometryEquiv,?_⟩
  change A.toAffineEquiv.toAffineMap '' _ = _
  rw [AffineMap.image_convexHull,← Set.range_comp]
  congr 2
  funext i; exact mapA i

end OMA.R_mo_466455_R1_H2_R2
