import OMAReductions.R_mo_444983_R2

/-!
# Mixed triples of exceptional boundary runs in MO 444983

Credit: @qtyan0721. Following the connected interval argument in the
December 12 parent notes, assign a weight to each gap, each incidence,
each internal edge and each unordered pair of gaps surrounding a P.
Here P occurs twice and Q once. Ordinary edge data miss the pairing.

This reduction proves recovery from first-weight separation. In particular
PP/PQ edge lengths and the unordered flank pairs suffice, and one only needs
a bounded interval of weights once the census and two global moments are
known. The four inputs below are outstanding proof obligations.
-/
namespace OMA.R_mo_444983_R2_H2_R3
open OMA.S_mo_444983 Finset

/-- The starting census, the first eight weights and two global invariants.
The second invariant is the absolute value of twice the content sum. -/
def H1 : Prop :=
  let R (p q : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    let B := List.replicate (w 0) 1 ++ [p] ++ List.replicate (w 1) 1 ++
      [if b then q else p] ++ List.replicate (w 2) 1 ++ [if b then p else q] ++
      List.replicate (w 3) 1
    let l := B.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun z => z.1 == 0)).map fun z => (l.drop z.2).count 1
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let valid (D : YoungDiagram) (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    shape p q g b w ∧ (R p q b w=D.rowLens ∨ R p q b w=D.transpose.rowLens)
  let globalData (l : List ℕ) :=
    (l.sum, |(l.zipIdx.map fun (a,i) => (a:ℤ)*(a-1-2*(i:ℤ))).sum|)
  let tick (x u : ℕ) := if x=u then (1:ℤ) else 0
  let key (x y : ℕ) := (min x y,max x y)
  let hist (b : Bool) (w : ℕ → ℕ) (k x y : ℕ) :=
    let h := tick x
    match k with
    | 0 => h (w 0)+h (w 1)+h (w 2)+h (w 3)
    | 1 => h (w 0)+h (w 1)+h (w 2)+h (if b then w 3 else w 1)
    | 2 => h (w 2)+h (if b then w 1 else w 3)
    | 3 => if b then 0 else h (w 1)
    | 4 => h (w 2)+(if b then h (w 1) else 0)
    | _ => (if (x,y)=key (w 0) (w 1) then 1 else 0)+
        (if (x,y)=key (w 2) (if b then w 3 else w 1) then 1 else 0)
  let cost (p q k x y : ℕ) :=
    match k with
    | 0 => x+2
    | 1 => x+p+1
    | 2 => x+q+1
    | 3 => x+2*p
    | 4 => x+p+q
    | _ => x+y+p+2
  let agree (p q : ℕ) (b e : Bool) (w v : ℕ → ℕ) (s : ℕ) :=
    ∀ k < 6, ∀ x y, (k=5 ∨ y=0) → cost p q k x y=s → hist b w k x y=hist e v k x y
  ∀ (D E : YoungDiagram) (p q g : ℕ) (b : Bool) (w : ℕ → ℕ),
    valid D p q g b w → (∀ k, ext D k=ext E k) →
    ∃ e v, valid E p q g e v ∧ globalData (R p q b w)=globalData (R p q e v) ∧
      ∀ s ≤ 8, agree p q b e w v s

/-- Local separation up to the sole possible cross-type cancellation.
The first difference of connected-window counts has six possible
sources: gaps, two incidence counts, two edges and the P flank pairs.
The exceptional branch is only between PPQ and PQP. -/
def H2 : Prop :=
  let R (p q : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    let B := List.replicate (w 0) 1 ++ [p] ++ List.replicate (w 1) 1 ++
      [if b then q else p] ++ List.replicate (w 2) 1 ++ [if b then p else q] ++
      List.replicate (w 3) 1
    let l := B.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun z => z.1 == 0)).map fun z => (l.drop z.2).count 1
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let valid (D : YoungDiagram) (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    shape p q g b w ∧ (R p q b w=D.rowLens ∨ R p q b w=D.transpose.rowLens)
  let tick (x u : ℕ) := if x=u then (1:ℤ) else 0
  let key (x y : ℕ) := (min x y,max x y)
  let hist (b : Bool) (w : ℕ → ℕ) (k x y : ℕ) :=
    let h := tick x
    match k with
    | 0 => h (w 0)+h (w 1)+h (w 2)+h (w 3)
    | 1 => h (w 0)+h (w 1)+h (w 2)+h (if b then w 3 else w 1)
    | 2 => h (w 2)+h (if b then w 1 else w 3)
    | 3 => if b then 0 else h (w 1)
    | 4 => h (w 2)+(if b then h (w 1) else 0)
    | _ => (if (x,y)=key (w 0) (w 1) then 1 else 0)+
        (if (x,y)=key (w 2) (if b then w 3 else w 1) then 1 else 0)
  let cost (p q k x y : ℕ) :=
    match k with
    | 0 => x+2
    | 1 => x+p+1
    | 2 => x+q+1
    | 3 => x+2*p
    | 4 => x+p+q
    | _ => x+y+p+2
  let agree (p q : ℕ) (b e : Bool) (w v : ℕ → ℕ) (s : ℕ) :=
    ∀ k < 6, ∀ x y, (k=5 ∨ y=0) → cost p q k x y=s → hist b w k x y=hist e v k x y
  let mix (p q : ℕ) (w v : ℕ → ℕ) :=
    let a := w 0
    let h := w 1
    let c := w 2
    p<q ∧ q+2≤2*p ∧ w 3=h ∧ (a+h)%2=1 ∧ (c+h)%2=0 ∧
    min a c+q+1=h+2*p ∧ v 1=h ∧ v 2=a ∧
    ((v 0=h ∧ v 3=c ∧ p≤h+1) ∨ (v 0=c ∧ v 3=h))
  ∀ D E p q g b e w v,
    valid D p q g b w → valid E p q g e v → ∀ s, 9 ≤ s →
    (∀ j < s, agree p q b e w v j) → (∀ k ≤ s+1, ext D k=ext E k) →
    agree p q b e w v s ∨ (b=false ∧ e=true ∧ mix p q w v) ∨
      (e=false ∧ b=true ∧ mix p q v w)

/-- The two mixed normal forms have different areas or different
absolute content sums. A separate polynomial sign problem. -/
def H3 : Prop :=
  let R (p q : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    let B := List.replicate (w 0) 1 ++ [p] ++ List.replicate (w 1) 1 ++
      [if b then q else p] ++ List.replicate (w 2) 1 ++ [if b then p else q] ++
      List.replicate (w 3) 1
    let l := B.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun z => z.1 == 0)).map fun z => (l.drop z.2).count 1
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let globalData (l : List ℕ) :=
    (l.sum, |(l.zipIdx.map fun (a,i) => (a:ℤ)*(a-1-2*(i:ℤ))).sum|)
  let mix (p q : ℕ) (w v : ℕ → ℕ) :=
    let a := w 0
    let h := w 1
    let c := w 2
    p<q ∧ q+2≤2*p ∧ w 3=h ∧ (a+h)%2=1 ∧ (c+h)%2=0 ∧
    min a c+q+1=h+2*p ∧ v 1=h ∧ v 2=a ∧
    ((v 0=h ∧ v 3=c ∧ p≤h+1) ∨ (v 0=c ∧ v 3=h))
  ∀ (p q g : ℕ) (w v : ℕ → ℕ),
    shape p q g false w → shape p q g true v → mix p q w v →
    globalData (R p q false w) ≠ globalData (R p q true v)

/-- The complementary class of shapes. -/
def H4 : Prop :=
  let R (p q : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    let B := List.replicate (w 0) 1 ++ [p] ++ List.replicate (w 1) 1 ++
      [if b then q else p] ++ List.replicate (w 2) 1 ++ [if b then p else q] ++
      List.replicate (w 3) 1
    let l := B.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun z => z.1 == 0)).map fun z => (l.drop z.2).count 1
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let valid (D : YoungDiagram) (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    shape p q g b w ∧ (R p q b w=D.rowLens ∨ R p q b w=D.transpose.rowLens)
  ∀ D E : YoungDiagram,
    ((∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i,j) ∈ D ↔ i<r ∧ j<w) ↔
     (∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i,j) ∈ E ↔ i<r ∧ j<w)) →
    (¬ ∃ p q g b w, valid D p q g b w) → (∀ k, ext D k=ext E k) →
    E=D ∨ E=D.transpose

/-- Recover two objects from their integer multiplicities, also when they coincide. -/
lemma pair_counts {α : Type} [DecidableEq α] {a b c d : α}
    (h : ∀ z, (if z=a then (1:ℤ) else 0)+(if z=b then 1 else 0) =
      (if z=c then 1 else 0)+(if z=d then 1 else 0)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases ac : a=c
  · subst c
    have t := h b
    simp at t
    exact Or.inl ⟨rfl,t⟩
  by_cases ad : a=d
  · subst d
    have t := h b
    rw [add_comm (if b=c then (1:ℤ) else 0) _] at t
    simp at t
    exact Or.inr ⟨rfl,t⟩
  have t := h a
  simp [ac,ad] at t
  split at t <;> omega

lemma forget_order {a b c d : ℕ}
    (h : (min a b,max a b)=(min c d,max c d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp only [Prod.mk.injEq] at h
  omega

/-- A repeated colour P and a singleton Q. The centre flag means PQP;
otherwise we have oriented the path as PPQ. In the middle case use the
shorter inner gap first, breaking ties by the exterior gaps. -/
lemma decode_gaps (b e : Bool) (w v : ℕ → ℕ)
    (len : w 0+w 1+w 2+w 3=v 0+v 1+v 2+v 3)
    (sw : b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
    (sv : e=true → v 1 ≤ v 2 ∧ (v 1=v 2 → v 0 ≤ v 3))
    (pp : ∀ x : ℕ, (if b then (0:ℤ) else if x=w 1 then 1 else 0) =
      (if e then 0 else if x=v 1 then 1 else 0))
    (pq : ∀ x : ℕ, (if x=w 2 then (1:ℤ) else 0)+(if b then if x=w 1 then 1 else 0 else 0) =
      (if x=v 2 then 1 else 0)+(if e then if x=v 1 then 1 else 0 else 0))
    (sides : let key := fun (i j : ℕ) => (min i j,max i j)
      ∀ z, (if z=key (w 0) (w 1) then (1:ℤ) else 0) +
      (if z=key (w 2) (if b then w 3 else w 1) then 1 else 0) =
      (if z=key (v 0) (v 1) then 1 else 0) +
      (if z=key (v 2) (if e then v 3 else v 1) then 1 else 0)) :
    b=e ∧ w 0=v 0 ∧ w 1=v 1 ∧ w 2=v 2 ∧ w 3=v 3 := by
  have he : b=e := by
    have u := pp (w 1)
    have t := pp (v 1)
    cases b <;> cases e <;> simp at u t ⊢
  subst e
  cases b
  · have k := pp (w 1)
    have l := pq (w 2)
    simp at k l
    have x : w 1=v 1 := by simpa [eq_comm] using k
    have y : w 2=v 2 := by simpa [eq_comm] using l
    simp only [Bool.false_eq_true,if_false] at sides
    rcases pair_counts sides with ⟨r,_⟩|⟨r,t⟩
    · have m := forget_order r
      exact ⟨rfl,by omega,x,y,by omega⟩
    · have m := forget_order r
      have n := forget_order t
      exact ⟨rfl,by omega,x,y,by omega⟩
  · specialize sw rfl
    specialize sv rfl
    simp only [if_true] at sides pq
    have j := pair_counts pq
    have x : w 1=v 1 := by omega
    have y : w 2=v 2 := by omega
    rcases pair_counts sides with ⟨r,_⟩|⟨r,t⟩
    · have m := forget_order r
      exact ⟨rfl,by omega,x,y,by omega⟩
    · have m := forget_order r
      have n := forget_order t
      exact ⟨rfl,by omega,x,y,by omega⟩

lemma rows_ext {D E : YoungDiagram} (h : D.rowLens=E.rowLens) : D=E :=
  YoungDiagram.equivListRowLens.injective (Subtype.ext h)

/-- The cut-off for reconstructing the configuration from the six rows
of counts depends only on the lengths and the total number of unit runs. -/
lemma finite_decode (p q g : ℕ) (b e : Bool) (w v : ℕ → ℕ) :
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let tick (x u : ℕ) := if x=u then (1:ℤ) else 0
  let key (x y : ℕ) := (min x y,max x y)
  let hist (b : Bool) (w : ℕ → ℕ) (k x y : ℕ) :=
    let h := tick x
    match k with
    | 0 => h (w 0)+h (w 1)+h (w 2)+h (w 3)
    | 1 => h (w 0)+h (w 1)+h (w 2)+h (if b then w 3 else w 1)
    | 2 => h (w 2)+h (if b then w 1 else w 3)
    | 3 => if b then 0 else h (w 1)
    | 4 => h (w 2)+(if b then h (w 1) else 0)
    | _ => (if (x,y)=key (w 0) (w 1) then 1 else 0)+
        (if (x,y)=key (w 2) (if b then w 3 else w 1) then 1 else 0)
  let cost (p q k x y : ℕ) :=
    match k with
    | 0 => x+2
    | 1 => x+p+1
    | 2 => x+q+1
    | 3 => x+2*p
    | 4 => x+p+q
    | _ => x+y+p+2
  let agree (p q : ℕ) (b e : Bool) (w v : ℕ → ℕ) (s : ℕ) :=
    ∀ k < 6, ∀ x y, (k=5 ∨ y=0) → cost p q k x y=s → hist b w k x y=hist e v k x y
  shape p q g b w → shape p q g e v →
    (∀ s ≤ 2*p+q+2*g+2, agree p q b e w v s) →
    b=e ∧ w 0=v 0 ∧ w 1=v 1 ∧ w 2=v 2 ∧ w 3=v 3 := by
  intro shape tick key hist cost agree sw sv all
  obtain ⟨_,_,_,_,lw,ow⟩ := sw
  obtain ⟨_,_,_,_,lv,ov⟩ := sv
  apply decode_gaps b e w v (lw.trans lv.symm) ow ov
  · intro x
    by_cases hx : x ≤ g
    · exact all (x+2*p) (by omega) 3 (by decide) x 0 (Or.inr rfl) rfl
    · simp [show x ≠ w 1 by omega,show x ≠ v 1 by omega]
  · intro x
    by_cases hx : x ≤ g
    · exact all (x+p+q) (by omega) 4 (by decide) x 0 (Or.inr rfl) rfl
    · simp [show x ≠ w 1 by omega,show x ≠ v 1 by omega,
        show x ≠ w 2 by omega,show x ≠ v 2 by omega]
  · intro k z
    obtain ⟨x,y⟩ := z
    by_cases hx : x+y ≤ 2*g
    · exact all (x+y+p+2) (by omega) 5 (by decide) x y (Or.inl rfl) rfl
    · have no (i j : ℕ) (u : i ≤ g) (t : j ≤ g) : (x,y) ≠ k i j := by
        intro h
        simp only [k,Prod.mk.injEq] at h
        omega
      simp only [if_neg (no (w 0) (w 1) (by omega) (by omega)),
        if_neg (no (v 0) (v 1) (by omega) (by omega)),
        if_neg (no (w 2) (if b then w 3 else w 1) (by omega) (by split <;> omega)),
        if_neg (no (v 2) (if e then v 3 else v 1) (by omega) (by split <;> omega))]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_444983_R2.H2 := by
  intro init law sep rest D E rect same
  let R (p q : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    let B := List.replicate (w 0) 1 ++ [p] ++ List.replicate (w 1) 1 ++
      [if b then q else p] ++ List.replicate (w 2) 1 ++ [if b then p else q] ++
      List.replicate (w 3) 1
    let l := B.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun z => z.1 == 0)).map fun z => (l.drop z.2).count 1
  let shape (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ g%2=1 ∧ w 0+w 1+w 2+w 3=g ∧
    (b=true → w 1 ≤ w 2 ∧ (w 1=w 2 → w 0 ≤ w 3))
  let valid (D : YoungDiagram) (p q g : ℕ) (b : Bool) (w : ℕ → ℕ) :=
    shape p q g b w ∧ (R p q b w=D.rowLens ∨ R p q b w=D.transpose.rowLens)
  by_cases h : ∃ p q g b w, valid D p q g b w
  case neg => exact rest D E rect h same
  obtain ⟨p,q,g,b,w,dw⟩ := h
  let tick (x u : ℕ) := if x=u then (1:ℤ) else 0
  let key (x y : ℕ) := (min x y,max x y)
  let hist (b : Bool) (w : ℕ → ℕ) (k x y : ℕ) :=
    let h := tick x
    match k with
    | 0 => h (w 0)+h (w 1)+h (w 2)+h (w 3)
    | 1 => h (w 0)+h (w 1)+h (w 2)+h (if b then w 3 else w 1)
    | 2 => h (w 2)+h (if b then w 1 else w 3)
    | 3 => if b then 0 else h (w 1)
    | 4 => h (w 2)+(if b then h (w 1) else 0)
    | _ => (if (x,y)=key (w 0) (w 1) then 1 else 0)+
        (if (x,y)=key (w 2) (if b then w 3 else w 1) then 1 else 0)
  let cost (p q k x y : ℕ) :=
    match k with
    | 0 => x+2
    | 1 => x+p+1
    | 2 => x+q+1
    | 3 => x+2*p
    | 4 => x+p+q
    | _ => x+y+p+2
  let agree (p q : ℕ) (b e : Bool) (w v : ℕ → ℕ) (s : ℕ) :=
    ∀ k < 6, ∀ x y, (k=5 ∨ y=0) → cost p q k x y=s → hist b w k x y=hist e v k x y
  obtain ⟨e,v,ev,eqv,early⟩ := init D E p q g b w dw same
  change valid E p q g e v at ev
  change ∀ s ≤ 8, agree p q b e w v s at early
  have all (s : ℕ) (hs : s ≤ 2*p+q+2*g+2) : agree p q b e w v s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases u : s ≤ 8
      · exact early s u
      have lo : 9 ≤ s := by omega
      have lighter : ∀ j < s, agree p q b e w v j := fun j hj => ih j hj (by omega)
      rcases law D E p q g b e w v dw ev s lo lighter (fun k _ => same k) with t|⟨rfl,rfl,m⟩|⟨rfl,rfl,m⟩
      · exact t
      · exact (sep p q g w v dw.1 ev.1 m eqv).elim
      · exact (sep p q g v w ev.1 dw.1 m eqv.symm).elim
  obtain ⟨he,h0,h1,h2,h3⟩ := finite_decode p q g b e w v dw.1 ev.1 all
  have sameR : R p q b w=R p q e v := by simp only [R,he,h0,h1,h2,h3]
  rcases dw.2 with r|r <;> rcases ev.2 with t|t
  · exact Or.inl (rows_ext (t.symm.trans (sameR.symm.trans r)))
  · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp
      (rows_ext (t.symm.trans (sameR.symm.trans r))))
  · exact Or.inr (rows_ext (t.symm.trans (sameR.symm.trans r)))
  · exact Or.inl (YoungDiagram.transpose_eq_iff.mp
      (rows_ext (t.symm.trans (sameR.symm.trans r))))

end OMA.R_mo_444983_R2_H2_R3
