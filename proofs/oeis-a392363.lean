import OMAStatements.S_oeis_a392363
import Mathlib

-- A universal triangular-cell container with leading area coefficient 7/36.
-- Credit: @DoyeonKim3604

section

namespace OMA.CrownNetwork

variable {V : Type*} (G : SimpleGraph V)

/-- A rooted graph tree constructed by traversing an edge or joining two trees at a root.
Vertices may repeat. The edge budget controls every occurrence. -/
inductive Cable : V → Type _
  | point (v : V) : Cable v
  | step {v w : V} (h : G.Adj v w) (t : Cable w) : Cable v
  | join {v : V} (l r : Cable v) : Cable v

namespace Cable

variable {G} [DecidableEq V]

def verts {v : V} : Cable G v → Finset V
  | .point v => {v}
  | .step (v := v) _ t => insert v t.verts
  | .join l r => l.verts ∪ r.verts

def cost {v : V} : Cable G v → ℕ
  | .point _ => 0
  | .step _ t => t.cost + 1
  | .join l r => l.cost + r.cost

theorem root_mem {v : V} (t : Cable G v) : v ∈ t.verts := by
  induction t with
  | point v => simp [verts]
  | step h t ih => simp [verts]
  | join l r il ir => simp [verts, il]

theorem extend {v w x : V} (t : Cable G v) (hw : w ∈ t.verts) (hx : G.Adj w x) :
    ∃ t' : Cable G v, t'.verts = insert x t.verts ∧ t'.cost = t.cost + 1 := by
  induction t with
  | point p =>
    simp only [verts, Finset.mem_singleton] at hw
    subst p
    exact ⟨.step hx (.point x), by simp [verts, Finset.pair_comm], by rfl⟩
  | @step p q hp t ih =>
    by_cases he : w = p
    · subst p
      refine ⟨.join (.step hp t) (.step hx (.point x)), ?_, ?_⟩
      · ext y
        simp [verts]
        tauto
      · simp [cost]
    · have h' : w ∈ t.verts := by simpa [verts, he] using hw
      obtain ⟨t', hv, hc⟩ := ih h'
      exact ⟨.step hp t', by simp [verts, hv, Finset.insert_comm], by simp [cost,hc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
  | join l r il ir =>
    rcases Finset.mem_union.mp hw with h|h
    · obtain ⟨l', hv, hc⟩ := il h
      exact ⟨.join l' r, by simp [verts, hv], by simp [cost,hc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
    · obtain ⟨r', hv, hc⟩ := ir h
      exact ⟨.join l r', by simp [verts, hv], by simp [cost,hc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩

theorem reachable_stays {T : Finset V} (hclosed : ∀ a ∈ T, ∀ b, G.Adj a b → b ∈ T)
    {v w : V} (h : G.Reachable v w) (hv : v ∈ T) : w ∈ T := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons hab p ih => exact ih (hclosed _ hv _ hab)

theorem exists_spanning_aux [Fintype V] (hc : G.Connected) {v : V} (t : Cable G v)
    (hsize : t.cost + 1 = t.verts.card) :
    ∃ t' : Cable G v, t'.verts = Finset.univ ∧ t'.cost + 1 = Fintype.card V := by
  classical
  by_cases hfull : t.verts = Finset.univ
  · exact ⟨t, hfull, by simpa [hfull] using hsize⟩
  · have hcross : ∃ a ∈ t.verts, ∃ b ∉ t.verts, G.Adj a b := by
      by_contra! all
      apply hfull
      apply Finset.eq_univ_of_forall
      intro b
      exact reachable_stays (fun a ha z hz => by
        by_contra hn
        exact all a ha z hn hz) (hc.preconnected v b) t.root_mem
    obtain ⟨a,ha,b,hb,hab⟩ := hcross
    obtain ⟨t', hv, hcost⟩ := t.extend ha hab
    have hcard : t'.verts.card = t.verts.card + 1 := by simp [hv,hb]
    have hsize' : t'.cost + 1 = t'.verts.card := by omega
    exact exists_spanning_aux hc t' hsize'
termination_by Fintype.card V - t.verts.card
decreasing_by
  have hh := Finset.card_le_univ t'.verts
  omega

theorem exists_spanning [Fintype V] (hc : G.Connected) (v : V) :
    ∃ t : Cable G v, t.verts = Finset.univ ∧ t.cost + 1 = Fintype.card V := by
  apply exists_spanning_aux hc (.point v)
  simp [cost,verts]

end Cable
end OMA.CrownNetwork
end

section

namespace OMA.CrownNetwork
open Finset

variable {V J : Type*} [DecidableEq J] {G : SimpleGraph V} {target : J → V}

/-- Each edge of the compressed tree is a walk. A fork carries disjoint sets of labels.
A tip can represent several labels if their support points coincide. -/
inductive Bundle (G : SimpleGraph V) (target : J → V) : V → Finset J → Type _ where
  | tip {v w : V} {s : Finset J} (path : G.Walk v w) (h : s.Nonempty)
      (stop : ∀ j ∈ s, target j = w) : Bundle G target v s
  | fork {v w : V} {s t : Finset J} (path : G.Walk v w)
      (a : Bundle G target w s) (b : Bundle G target w t) (dis : Disjoint s t) :
        Bundle G target v (s ∪ t)

namespace Bundle

def segments {v s} : Bundle G target v s → ℕ
  | .tip .. => 1
  | .fork _ a b _ => 1 + a.segments + b.segments

def steps {v s} : Bundle G target v s → ℕ
  | .tip p _ _ => p.length
  | .fork p a b _ => p.length + a.steps + b.steps

theorem segments_le {v s} (t : Bundle G target v s) : t.segments + 1 ≤ 2*s.card := by
  induction t with
  | tip p h stop =>
    have : 0 < _ := Finset.card_pos.mpr h
    simp only [segments]
    omega
  | fork p a b dis ha hb =>
    simp only [segments, Finset.card_union_of_disjoint dis]
    omega

/-- The first summand accounts for the common stem (possibly a zero-length walk). -/
def cuts {v s} : Bundle G target v s → Finset (Finset J)
  | .tip .. => {s}
  | .fork _ a b _ => insert s (a.cuts ∪ b.cuts)

theorem cut_subset {v s} (t : Bundle G target v s) : ∀ u ∈ t.cuts, u ⊆ s := by
  induction t with
  | tip p h stop => simpa [cuts]
  | fork p a b dis ia ib =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hin
    · exact Finset.Subset.rfl
    rcases Finset.mem_union.mp hin with h|h
    · exact (ia _ h).trans Finset.subset_union_left
    · exact (ib _ h).trans Finset.subset_union_right

theorem cut_laminar {v s} (t : Bundle G target v s) :
    ∀ u ∈ t.cuts, ∀ w ∈ t.cuts, Disjoint u w ∨ u ⊆ w ∨ w ⊆ u := by
  induction t with
  | tip p h stop =>
    intro u hu w hw
    simp only [cuts, Finset.mem_singleton] at hu hw
    subst u; subst w
    exact Or.inr (Or.inl Finset.Subset.rfl)
  | fork p a b dis ia ib =>
    intro u hu w hw
    have us := cut_subset (.fork p a b dis) u hu
    have ws := cut_subset (.fork p a b dis) w hw
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Or.inr (Or.inr ws)
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Or.inr (Or.inl us)
    rcases Finset.mem_union.mp hu with hua|hub <;> rcases Finset.mem_union.mp hw with hwa|hwb
    · exact ia u hua w hwa
    · exact Or.inl (dis.mono (a.cut_subset _ hua) (b.cut_subset _ hwb))
    · exact Or.inl (dis.symm.mono (b.cut_subset _ hub) (a.cut_subset _ hwa))
    · exact ib u hub w hwb

/-- A linear support form evaluated at all marked tips is a sum of its increments along
the compressed tree. Its contribution along a stem uses exactly the labels below the stem. -/
def flow (f : J → V → ℤ) {v s} : Bundle G target v s → ℤ
  | .tip (w := w) _ _ _ => ∑ j ∈ s, (f j w - f j v)
  | .fork (w := w) _ a b _ => (∑ j ∈ s, (f j w - f j v)) + a.flow f + b.flow f

theorem flow_eq (f : J → V → ℤ) {v s} (t : Bundle G target v s) :
    t.flow f = ∑ j ∈ s, (f j (target j) - f j v) := by
  induction t with
  | @tip v w s p h stop =>
    apply Finset.sum_congr rfl
    intro j hj
    rw [stop _ hj]
  | @fork v w s t p a b dis ia ib =>
    simp only [flow, Finset.sum_union dis, ia, ib]
    have add (s : Finset J) :
        (∑ j ∈ s, (f j w - f j v)) + (∑ j ∈ s, (f j (target j) - f j w)) =
        ∑ j ∈ s, (f j (target j) - f j v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith [add s, add t]

/-- A bound on the sum of projected displacements transfers through the entire branching tree. -/
theorem flow_le (f : J → V → ℤ) (A B : ℤ) {v s} (t : Bundle G target v s)
    (edge : ∀ u ∈ t.cuts, ∀ {a b : V} (p : G.Walk a b),
       (∑ j ∈ u, (f j b - f j a)) ≤ A*p.length+B) :
    t.flow f ≤ A*t.steps+B*t.segments := by
  induction t with
  | @tip v w s p h stop =>
    simpa only [flow, steps, segments, Nat.cast_one, mul_one] using edge s (by simp [cuts]) p
  | @fork v w s t p a b dis ia ib =>
    have h := edge (s∪t) (by simp [cuts]) p
    have ha := ia (fun u hu => edge u (by simp [cuts,hu]))
    have hb := ib (fun u hu => edge u (by simp [cuts,hu]))
    simp only [flow,steps,segments,Nat.cast_add,Nat.cast_one]
    linarith

end Bundle
end OMA.CrownNetwork
end

section

namespace OMA.PolyDual
open Finset

def atoms : ℕ → List (ℕ × (ℤ × ℤ))
  | 0 => [(10,-1,1), (5,2,0), (1,-1,-1)]
  | 1 => [(0,-2,-1), (5,2,0), (9,0,1)]
  | 2 => [(4,1,-1), (9,0,2), (1,-1,-1)]
  | 3 => [(2,-1,-2), (9,0,2), (5,1,0)]
  | 4 => [(6,2,1), (1,-2,-2), (9,0,1)]
  | 5 => [(8,1,2), (1,-2,-2), (5,1,0)]
  | 6 => [(4,1,-1), (11,-2,0), (7,1,1)]
  | 7 => [(6,2,1), (11,-2,0), (3,0,-1)]
  | 8 => [(10,-1,1), (3,0,-2), (7,1,1)]
  | 9 => [(8,1,2), (3,0,-2), (11,-1,0)]
  | 10 => [(0,-2,-1), (7,2,2), (3,0,-1)]
  | 11 => [(2,-1,-2), (7,2,2), (11,-1,0)]
  | _ => []

def charge (i t : ℕ) : ℤ × ℤ :=
  ((atoms i).map (fun p => if p.1 = t then p.2 else 0)).sum

def cutCharge (i a : ℕ) : ℤ × ℤ :=
  ∑ t ∈ range 12, if a.testBit t then charge i t else 0

def validTriple (i j k a : ℕ) : Bool :=
  let v := cutCharge i a + cutCharge j a + cutCharge k a
  decide (v.1.natAbs ≤ 4 ∧ v.2.natAbs ≤ 4 ∧ (v.1-v.2).natAbs ≤ 4)

def laminar (a b : ℕ) : Prop := a &&& b = 0 ∨ a &&& b = a ∨ a &&& b = b

end OMA.PolyDual
end

section

namespace OMA.CrownNetwork
open Finset OMA.PolyDual

/-- Encode subsets of the eleven nonroot support labels in an integer bit mask. -/
private def encodeAux (s : Finset (Fin 11)) : ℕ → ℕ
  | 0 => 0
  | m+1 => (if ∃ j ∈ s, j.val = m then 2^m else 0) ||| encodeAux s m

def encode (s : Finset (Fin 11)) := encodeAux s 11

private theorem encodeAux_spec (s : Finset (Fin 11)) (n m : ℕ) :
    (encodeAux s n).testBit m = true ↔ m<n ∧ ∃ j ∈ s, j.val = m := by
  induction n with
  | zero => simp [encodeAux]
  | succ n ih =>
    by_cases hit : ∃ j ∈ s, j.val = n
    · simp only [encodeAux,if_pos hit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq,ih]
      constructor
      · rintro (rfl|⟨hm,h⟩)
        · exact ⟨by omega,hit⟩
        · exact ⟨by omega,h⟩
      · rintro ⟨hm,h⟩
        by_cases e : n=m
        · exact Or.inl e
        · exact Or.inr ⟨by omega,h⟩
    · simp only [encodeAux,if_neg hit,Nat.zero_or,ih]
      constructor
      · rintro ⟨hm,h⟩
        exact ⟨by omega,h⟩
      · rintro ⟨hm,h⟩
        have ne : m≠n := fun e => hit (e ▸ h)
        exact ⟨by omega,h⟩

theorem encode_bit (s : Finset (Fin 11)) (m : ℕ) :
    (encode s).testBit m = true ↔ ∃ j ∈ s, j.val = m := by
  rw [encode,encodeAux_spec]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨j,_,rfl⟩ := h
    exact j.isLt

theorem encode_lt (s : Finset (Fin 11)) : encode s < 2048 := by
  by_contra! ge
  obtain ⟨k,hk,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (x := encode s) (n := 11) ge
  obtain ⟨j,_,eq⟩ := (encode_bit s k).mp bit
  have := j.isLt
  omega

theorem encode_laminar {u v : Finset (Fin 11)} (h : Disjoint u v ∨ u ⊆ v ∨ v ⊆ u) :
    laminar (encode u) (encode v) := by
  rcases h with dis|sub|sub
  · left
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
    by_cases bit : (encode u).testBit n = true
    · right
      apply Bool.eq_false_iff.mpr
      intro b
      obtain ⟨j,hj,ej⟩ := (encode_bit u n).mp bit
      obtain ⟨k,hk,ek⟩ := (encode_bit v n).mp b
      have jk : j=k := Fin.ext (ej.trans ek.symm)
      exact Finset.disjoint_left.mp dis hj (jk ▸ hk)
    · exact Or.inl (Bool.eq_false_iff.mpr bit)
  · right; left
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    by_cases bit : (encode u).testBit n = true
    · obtain ⟨j,hj,e⟩ := (encode_bit u n).mp bit
      simp [bit,(encode_bit v n).mpr ⟨j,sub hj,e⟩]
    · simp [Bool.eq_false_iff.mpr bit]
  · right; right
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    by_cases bit : (encode v).testBit n = true
    · obtain ⟨j,hj,e⟩ := (encode_bit v n).mp bit
      simp [bit,(encode_bit u n).mpr ⟨j,sub hj,e⟩]
    · simp [Bool.eq_false_iff.mpr bit]

theorem cutCharge_encode (s : Finset (Fin 11)) (i : ℕ) :
    cutCharge i (encode s) = ∑ j ∈ s, charge i j.val := by
  classical
  have filt : (range 12).filter (fun n => (encode s).testBit n = true) = s.image Fin.val := by
    ext n
    simp only [mem_filter,mem_range,mem_image,encode_bit]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      obtain ⟨j,_,rfl⟩ := h
      have := j.isLt
      omega
  unfold cutCharge
  rw [← Finset.sum_filter, filt, Finset.sum_image]
  intro a _ b _ h
  exact Fin.ext h

variable {V : Type*} {G : SimpleGraph V} {target : Fin 11 → V}

theorem Bundle.coded_cuts {v s} (t : Bundle G target v s) :
    let F := t.cuts.image encode
    (∀ a ∈ F, a<2048) ∧ (∀ a ∈ F, ∀ b ∈ F, laminar a b) := by
  constructor
  · intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact encode_lt _
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact encode_laminar (t.cut_laminar _ hu _ hw)

end OMA.CrownNetwork
end

section

namespace OMA.CrownGrid
open OMA.S_oeis_a392363
abbrev Cell := ℤ × ℤ
abbrev Triple := Fin 3 → ℤ

def col (p : Cell) : ℤ := (p.1+p.2)/2
def row (p : Cell) : ℤ := -p.1
def down (p : Cell) : ℤ := (p.1+p.2)%2
def cell (i j d : ℤ) : Cell := (-j,2*i+j+d)
def sx (p : Cell) : ℤ := 3*col p+1+down p
def sy (p : Cell) : ℤ := 3*row p+1+down p
def axis (p : Cell) : Triple := ![sx p,sy p,-sx p-sy p]
noncomputable def Xi (p : Cell) (i : Fin 3) : ℝ := (axis p i : ℝ)/3
def valid (v : Triple) : Prop :=
  (∑ j, v j)=0 ∧ v 0%3≠0 ∧ ∀ j, v j%3=v 0%3

theorem cell_coord (i j d : ℤ) (hd : d=0 ∨ d=1) :
    col (cell i j d)=i ∧ row (cell i j d)=j ∧ down (cell i j d)=d := by
  rcases hd with rfl|rfl <;> simp [cell,col,row,down] <;> omega

theorem cell_self (p : Cell) : cell (col p) (row p) (down p)=p := by
  ext <;> simp [cell,col,row,down] <;> omega

theorem axis_valid (p : Cell) : valid (axis p) := by
  unfold valid
  simp [Fin.sum_univ_succ, Fin.forall_fin_succ,axis,sx,sy,down] <;> omega

def decode (v : Triple) : Cell := cell (v 0/3) (v 1/3) (v 0%3-1)

theorem decode_axis (p : Cell) : decode (axis p)=p := by
  rw [← cell_self p]
  generalize col p=i
  generalize row p=j
  have hd : down p=0 ∨ down p=1 := by unfold down; omega
  generalize down p=d at *
  obtain ⟨hc,hr,hs⟩ := cell_coord i j d hd
  simp [decode,axis,sx,sy,hc,hr,hs]
  congr 1 <;> omega

theorem axis_decode {v : Triple} (hv : valid v) : axis (decode v)=v := by
  obtain ⟨hs,h0,hr⟩ := hv
  simp [Fin.sum_univ_succ] at hs
  obtain ⟨hc,hj,hd⟩ := cell_coord (v 0/3) (v 1/3) (v 0%3-1) (by omega)
  have h1 := hr 1
  funext j
  fin_cases j <;> simp [axis,decode,sx,sy,hc,hj,hd] <;> omega

theorem axis_inj : Function.Injective axis := by
  intro a b h
  simpa [decode_axis] using congrArg decode h

theorem adj_iff (p q : Cell) : G.Adj p q ↔ p≠q ∧ ∀ j, |axis p j-axis q j|≤2 := by
  simp [G,SimpleGraph.fromRel_adj,Prod.ext_iff,Fin.forall_fin_succ,axis,
    abs_le,Int.even_iff,sx,sy,col,row,down]
  omega

def signed (negate : Bool) (x : ℤ) : ℤ := if negate then -x else x
def acted (negate : Bool) (σ : Equiv.Perm (Fin 3)) (v : Triple) : Triple :=
  fun j => signed negate (v (σ j))

theorem valid_acted {v : Triple} (hv : valid v) (b : Bool) (σ : Equiv.Perm (Fin 3)) :
    valid (acted b σ v) := by
  obtain ⟨hz, hn, he⟩ := hv
  have ht := Equiv.sum_comp σ v
  have h0 := he (σ 0)
  cases b <;> refine ⟨?_,?_,?_⟩ <;> simp only [acted,signed, Bool.false_eq_true,
    if_false,if_true, Finset.sum_neg_distrib,ht,hz,neg_zero]
  all_goals first | omega | intro j; have hj := he (σ j); omega

def orient (b : Bool) (σ : Equiv.Perm (Fin 3)) (p : Cell) : Cell :=
  decode (acted b σ (axis p))

theorem axis_orient (b : Bool) (σ : Equiv.Perm (Fin 3)) (p : Cell) :
    axis (orient b σ p)=acted b σ (axis p) :=
  axis_decode (valid_acted (axis_valid p) b σ)

theorem orient_cancel (b : Bool) (σ : Equiv.Perm (Fin 3)) (p : Cell) :
    orient b σ.symm (orient b σ p)=p := by
  apply axis_inj
  rw [axis_orient,axis_orient]
  funext j
  cases b <;> simp [acted,signed]

def orientIso (b : Bool) (σ : Equiv.Perm (Fin 3)) : G ≃g G where
  toFun := orient b σ
  invFun := orient b σ.symm
  left_inv := orient_cancel b σ
  right_inv p := by simpa using orient_cancel b σ.symm p
  map_rel_iff' := by
    intro p q
    change G.Adj (orient b σ p) (orient b σ q) ↔ G.Adj p q
    have hi : Function.Injective (orient b σ) := fun p q h => (orient_cancel b σ p).symm.trans
      ((congrArg (orient b σ.symm) h).trans (orient_cancel b σ q))
    rw [adj_iff,adj_iff]
    simp only [ne_eq,hi.eq_iff,axis_orient,acted]
    apply and_congr_right
    intro _
    have hs (x y : ℤ) : |signed b x-signed b y|=|x-y| := by
      cases b
      · rfl
      · change |-x - -y| = |x-y|
        rw [show -x - -y = -(x-y) by omega, abs_neg]
    simp only [hs]
    constructor
    · intro h j
      simpa only [σ.apply_symm_apply] using h (σ.symm j)
    · intro h j
      exact h (σ j)

def shift (u v : ℤ) (p : Cell) : Cell := (p.1-v,p.2+2*u+v)
theorem axis_shift (u v : ℤ) (p : Cell) (i : Fin 3) :
    axis (shift u v p) i = axis p i + 3*(![u,v,-u-v] i) := by
  fin_cases i <;> simp [axis,sx,sy,col,row,down,shift] <;> omega

def shiftIso (u v : ℤ) : G ≃g G where
  toFun := shift u v
  invFun := shift (-u) (-v)
  left_inv p := by ext <;> simp [shift] <;> omega
  right_inv p := by ext <;> simp [shift] <;> omega
  map_rel_iff' := by
    intro p q
    rw [adj_iff,adj_iff]
    have hi : Function.Injective (shift u v) := by
      intro a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Prod.ext <;> simp_all [shift] <;> omega
    simp [axis_shift, hi.eq_iff]

end OMA.CrownGrid
end

section

namespace OMA.CrownNetwork
open Finset OMA.CrownGrid

/-- The parity of the center alternates at each step of the original honeycomb graph. -/
theorem down_step {p q : Cell} (h : OMA.S_oeis_a392363.G.Adj p q) : down p + down q = 1 := by
  rcases (show _ ∧ (_ ∨ _) from h).2 with h|h <;>
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩ <;>
    unfold down <;> omega

theorem axis_residue (p : Cell) (i : Fin 3) : axis p i % 3 = 1+down p := by
  fin_cases i <;> simp [axis,sx,sy,down] <;> omega

theorem two_steps {p q r : Cell}
    (hp : OMA.S_oeis_a392363.G.Adj p q) (hq : OMA.S_oeis_a392363.G.Adj q r) (i : Fin 3) :
    |axis p i - axis r i| ≤ 3 := by
  have h1 := (adj_iff p q).mp hp |>.2 i
  have h2 := (adj_iff q r).mp hq |>.2 i
  have a := down_step hp
  have b := down_step hq
  have c := axis_residue p i
  have d := axis_residue r i
  rw [abs_le] at h1 h2 ⊢
  omega

variable {V J : Type*} {G : SimpleGraph V}

/-- Two consecutive steps are charged together, so a walk only pays one possible
endpoint error, irrespective of its number of vertices. All coordinates are scaled by three. -/
theorem walk_axis (embed : V → Cell)
    (adj : ∀ {u w : V}, G.Adj u w → OMA.S_oeis_a392363.G.Adj (embed u) (embed w)) (i : Fin 3) :
    ∀ {u v : V} (p : G.Walk u v), 2*|axis (embed v) i - axis (embed u) i| ≤ 3*(p.length : ℤ)+1
  | _,_,.nil => by simp
  | u,v,.cons h .nil => by
    have bound := (adj_iff (embed v) (embed u)).mp (adj h.symm) |>.2 i
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,Nat.zero_add,
      Nat.cast_one]
    omega
  | u,v,.cons' _ z _ h (.cons' _ mid _ h' p) => by
    have hloc := two_steps (adj h'.symm) (adj h.symm) i
    have hind := walk_axis embed adj i p
    rw [abs_le] at hloc
    have hu := le_abs_self (axis (embed v) i - axis (embed mid) i)
    have hl := neg_le_abs (axis (embed v) i - axis (embed mid) i)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases sign : 0 ≤ axis (embed v) i - axis (embed u) i
    · rw [abs_of_nonneg sign]; omega
    · rw [abs_of_nonpos (by omega : axis (embed v) i - axis (embed u) i ≤ 0)]; omega

set_option maxHeartbeats 2000000 in
/-- The polar hexagon is given by bounds on three integer coordinates. -/
theorem projected_pair (a b x y R d : ℤ) (hR : 0 ≤ R) (hR4 : R ≤ 4)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hab : |a-b| ≤ R)
    (hx : 2*|x| ≤ d) (hy : 2*|y| ≤ d) (hxy : 2*|x+y| ≤ d) :
    2*(a*x+b*y) ≤ R*d := by
  have xp := le_abs_self x
  have xn := neg_le_abs x
  have yp := le_abs_self y
  have yn := neg_le_abs y
  have sp := le_abs_self (x+y)
  have sn := neg_le_abs (x+y)
  rw [abs_le] at ha hb hab
  have aa : -4 ≤ a := by omega
  have ab : a ≤ 4 := by omega
  have ba : -4 ≤ b := by omega
  have bb : b ≤ 4 := by omega
  interval_cases R <;> interval_cases a <;> interval_cases b <;> omega

namespace Bundle
variable [DecidableEq J] {target : J → V}

private theorem sum_displacements (w : J → ℤ × ℤ) (s : Finset J) (x₀ y₀ x₁ y₁ : ℤ) :
    (∑ j ∈ s, (2*((w j).1*x₁ + (w j).2*y₁) - 2*((w j).1*x₀ + (w j).2*y₀))) =
      2*((∑ j ∈ s, (w j).1)*(x₁-x₀) + (∑ j ∈ s, (w j).2)*(y₁-y₀)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hn ih => rw [Finset.sum_insert hn,Finset.sum_insert hn,Finset.sum_insert hn,ih]; ring

/-- For coefficient radius four this bounds the sum of three weighted support functions.
Radius one supplies the companion bound on the three coordinate minima. -/
theorem supports_le (embed : V → Cell)
    (adj : ∀ {u v : V}, G.Adj u v → OMA.S_oeis_a392363.G.Adj (embed u) (embed v))
    {root s} (t : Bundle G target root s) (w : J → ℤ × ℤ) (R : ℤ) (R0 : 0 ≤ R) (R4 : R ≤ 4)
    (bounds : ∀ u ∈ t.cuts,
        let a := ∑ j ∈ u, (w j).1
        let b := ∑ j ∈ u, (w j).2
        |a| ≤ R ∧ |b| ≤ R ∧ |a-b| ≤ R) :
    (∑ j ∈ s, (2*((w j).1*sx (embed (target j))+(w j).2*sy (embed (target j))) -
               2*((w j).1*sx (embed root)+(w j).2*sy (embed root)))) ≤
               (3*R)*t.steps + R*t.segments := by
  let f (j : J) (v : V) := 2*((w j).1*sx (embed v)+(w j).2*sy (embed v))
  rw [← t.flow_eq f]
  apply t.flow_le f
  intro u hu a b p
  obtain ⟨h₁,h₂,h₃⟩ := bounds u hu
  simp only [f,sum_displacements]
  let x := sx (embed b)-sx (embed a)
  let y := sy (embed b)-sy (embed a)
  let D := 3*(p.length : ℤ)+1
  have xh : 2*|x| ≤ D := walk_axis embed adj 0 p
  have yh : 2*|y| ≤ D := walk_axis embed adj 1 p
  have zh := walk_axis embed adj 2 p
  have zz : axis (embed b) 2-axis (embed a) 2 = -(x+y) := by simp [axis,x,y]; ring
  rw [zz,abs_neg] at zh
  have h := projected_pair _ _ x y R D R0 R4 h₁ h₂ h₃ xh yh zh
  dsimp [D,x,y] at h
  linarith

end Bundle
end OMA.CrownNetwork
end

section

namespace OMA.CrownNetwork
open Finset OMA.PolyDual OMA.CrownGrid

variable {V : Type*} {G : SimpleGraph V}

/-- A support sum relative to the twelfth terminal, chosen as the root. -/
def centered (embed : V → Cell) (site : Fin 11 → V) (root : V) (w : Fin 11 → ℤ × ℤ) : ℤ :=
  ∑ j, ((w j).1*(sx (embed (site j))-sx (embed root)) +
        (w j).2*(sy (embed (site j))-sy (embed root)))

private theorem twice_centered (embed : V → Cell) (site : Fin 11 → V) (root : V) (w : Fin 11 → ℤ × ℤ) :
    2*centered embed site root w =
     ∑ j, (2*((w j).1*sx (embed (site j))+(w j).2*sy (embed (site j))) -
           2*((w j).1*sx (embed root)+(w j).2*sy (embed root))) := by
  rw [centered, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem centered_add (embed : V → Cell) (site : Fin 11 → V) (root : V) (x y : Fin 11 → ℤ × ℤ) :
    centered embed site root (fun j => x j + y j) =
    centered embed site root x + centered embed site root y := by
  simp only [centered, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Prod.fst_add,Prod.snd_add]; ring

def coeff (i : ℕ) (j : Fin 11) : ℤ × ℤ := charge i j.val

/-- A finite dual certificate on a compressed tree implies the projected length bound for
one of the twelve orientations. Its right-hand side already includes the integer rounding
allowance for all honeycomb edge pairs. -/
theorem three_forms (embed : V → Cell)
    (adj : ∀ {u v : V}, G.Adj u v → OMA.S_oeis_a392363.G.Adj (embed u) (embed v))
    (site : Fin 11 → V) (root : V) (t : Bundle G site root univ)
    (chooseThree : ∀ F : Finset ℕ, (∀ a∈F, a<2048) →
      (∀ a∈F, ∀ b∈F, laminar a b) →
      ∃ i<12, ∃ j<12, ∃ k<12, ∀ a∈F, validTriple i j k a = true) :
    ∃ i<12, 6*centered embed site root (coeff i) ≤ 12*t.steps+4*t.segments := by
  obtain ⟨hb,hc⟩ := t.coded_cuts
  obtain ⟨i,hi,j,hj,k,hk,hcheck⟩ := chooseThree _ hb hc
  let w (l : Fin 11) := (coeff i l + coeff j l) + coeff k l
  have hw : ∀ u ∈ t.cuts,
      let a := ∑ l ∈ u, (w l).1
      let b := ∑ l ∈ u, (w l).2
      |a| ≤ 4 ∧ |b| ≤ 4 ∧ |a-b| ≤ 4 := by
    intro u hu
    have check := hcheck (encode u) (Finset.mem_image_of_mem _ hu)
    simp only [validTriple,decide_eq_true_eq,cutCharge_encode] at check
    change |∑ l ∈ u, (w l).1| ≤ 4 ∧ |∑ l ∈ u, (w l).2| ≤ 4 ∧
      |(∑ l ∈ u, (w l).1)-(∑ l ∈ u, (w l).2)| ≤ 4
    simp only [w,coeff,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
      Finset.sum_add_distrib] at check ⊢
    simp only [← Int.natCast_natAbs]
    omega
  have c := t.supports_le embed adj w 4 (by decide) (by decide) hw
  rw [← twice_centered] at c
  change 2 * centered embed site root (fun l => (coeff i l + coeff j l) + coeff k l) ≤ _ at c
  rw [centered_add,centered_add] at c
  by_contra! bad
  have c1 := bad i hi
  have c2 := bad j hj
  have c3 := bad k hk
  omega

/-- In the negative coordinate orientation the label for -x is itself the root (index 11).
Its coefficient therefore vanishes in the centered expression. -/
def triCoeff : Bool → Fin 11 → ℤ × ℤ
  | false,j => (if j=3 then (0,-1) else 0)+(if j=7 then (1,1) else 0)
  | true,j => (if j=5 then (1,0) else 0)+(if j=9 then (0,1) else 0)+
              (if j=1 then (-1,-1) else 0)

theorem triangle_form (embed : V → Cell)
    (adj : ∀ {u v : V}, G.Adj u v → OMA.S_oeis_a392363.G.Adj (embed u) (embed v))
    (site : Fin 11 → V) (root : V) (t : Bundle G site root univ) (b : Bool) :
    2*centered embed site root (triCoeff b) ≤ 3*t.steps+t.segments := by
  rw [twice_centered]
  have h : ∀ u ∈ t.cuts,
      let a := ∑ l ∈ u, (triCoeff b l).1
      let d := ∑ l ∈ u, (triCoeff b l).2
      |a| ≤ 1 ∧ |d| ≤ 1 ∧ |a-d| ≤ 1 := by
    intro u _
    cases b <;>
      simp only [triCoeff,Prod.fst_add,Prod.snd_add,apply_ite Prod.fst,apply_ite Prod.snd,
        Prod.fst_zero,Prod.snd_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const_zero]
      <;> split_ifs <;> decide
  simpa using t.supports_le embed adj (triCoeff b) 1 (by decide) (by decide) h

end OMA.CrownNetwork
end

section

namespace OMA.CrownNetwork
open Finset

variable {V J : Type*} [DecidableEq V] [DecidableEq J] {G : SimpleGraph V} {target : J → V}

private theorem parts {s : Finset J} (q : J → Prop) [DecidablePred q] :
    let a := s.filter q
    let b := s.filter (fun j => ¬q j)
    a ∪ b = s ∧ Disjoint a b := by
  dsimp only
  constructor
  · ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2

/-- Compress connected chains while routing labels. A path may pass through a selected
vertex provided all labels assigned to that vertex stop there before the next fork. -/
theorem Cable.extract {v : V} (t : Cable G v) :
    ∀ {u : V} (p : G.Walk u v) (s : Finset J), s.Nonempty →
      (∀ j ∈ s, target j ∈ t.verts) →
      ∃ a : Bundle G target u s, a.steps ≤ p.length + t.cost := by
  classical
  induction t with
  | point v =>
    intro u p s hs hmem
    have h : ∀ j ∈ s, target j = v := by simpa [Cable.verts] using hmem
    exact ⟨.tip p hs h, by simp [Bundle.steps, Cable.cost]⟩
  | @step v w h t ih =>
    intro u p s hs hmem
    let L := s.filter (fun j => target j = v)
    let R := s.filter (fun j => target j ≠ v)
    have split : L ∪ R = s ∧ Disjoint L R := parts (s := s) (fun j => target j = v)
    have atRoot : ∀ j ∈ L, target j = v := fun _ hj => (Finset.mem_filter.mp hj).2
    have inside : ∀ j ∈ R, target j ∈ t.verts := by
      intro j hj
      obtain ⟨js,dif⟩ := Finset.mem_filter.mp hj
      exact (Finset.mem_insert.mp (hmem j js)).resolve_left dif
    by_cases hl : L.Nonempty
    · by_cases hr : R.Nonempty
      · obtain ⟨r, cost_r⟩ := ih ((SimpleGraph.Walk.nil : G.Walk v v).concat h) R hr inside
        have both : ∃ b : Bundle G target u (L ∪ R), b.steps ≤ p.length + (Cable.step h t).cost := by
          refine ⟨.fork p (.tip .nil hl atRoot) r split.2, ?_⟩
          simp only [Bundle.steps, SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_concat,
            Cable.cost] at *
          omega
        exact Eq.mp (congrArg (fun labels : Finset J =>
          ∃ b : Bundle G target u labels, b.steps ≤ p.length + (Cable.step h t).cost) split.1) both
      · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
        have hL : L = s := by simpa [hR] using split.1
        exact ⟨.tip p hs (hL ▸ atRoot), by simp [Bundle.steps,Cable.cost]⟩
    · have hL : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
      have hR : R = s := by simpa [hL] using split.1
      obtain ⟨r, cost_r⟩ := ih (p.concat h) s hs (hR ▸ inside)
      exact ⟨r, by simp only [SimpleGraph.Walk.length_concat] at cost_r; simp only [Cable.cost]; omega⟩
  | @join v t w it iw =>
    intro u p s hs hmem
    let L := s.filter (fun j => target j ∈ t.verts)
    let R := s.filter (fun j => target j ∉ t.verts)
    have split : L ∪ R = s ∧ Disjoint L R := parts (s := s) (fun j => target j ∈ t.verts)
    have left : ∀ j ∈ L, target j ∈ t.verts := fun _ hj => (Finset.mem_filter.mp hj).2
    have right : ∀ j ∈ R, target j ∈ w.verts := by
      intro j hj
      obtain ⟨js,dif⟩ := Finset.mem_filter.mp hj
      exact (Finset.mem_union.mp (hmem j js)).resolve_left dif
    by_cases hl : L.Nonempty
    · by_cases hr : R.Nonempty
      · obtain ⟨a,ha⟩ := it (.nil : G.Walk v v) L hl left
        obtain ⟨b,hb⟩ := iw (.nil : G.Walk v v) R hr right
        have all : ∃ net : Bundle G target u (L ∪ R), net.steps ≤ p.length + (Cable.join t w).cost := by
          refine ⟨.fork p a b split.2, ?_⟩
          simp only [SimpleGraph.Walk.length_nil, zero_add] at ha hb
          simp only [Bundle.steps,Cable.cost]
          omega
        exact Eq.mp (congrArg (fun labels : Finset J =>
          ∃ b : Bundle G target u labels, b.steps ≤ p.length + (Cable.join t w).cost) split.1) all
      · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
        have hL : L = s := by simpa [hR] using split.1
        obtain ⟨a,ha⟩ := it p s hs (hL ▸ left)
        exact ⟨a, by simp only [Cable.cost]; omega⟩
    · have hL : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
      have hR : R = s := by simpa [hL] using split.1
      obtain ⟨a,ha⟩ := iw p s hs (hR ▸ right)
      exact ⟨a, by simp only [Cable.cost]; omega⟩

/-- Eleven support points need at most 21 compressed segments; the twelfth support point
can be placed at the root and need not consume a label. -/
theorem eleven_supports [Fintype V] (hc : G.Connected) (root : V) (site : Fin 11 → V) :
    ∃ t : Bundle G site root Finset.univ, t.segments ≤ 21 ∧ t.steps + 1 ≤ Fintype.card V := by
  obtain ⟨tree,allVerts,cost⟩ := Cable.exists_spanning hc root
  obtain ⟨a,ha⟩ := tree.extract (target := site) (.nil : G.Walk root root) Finset.univ
    Finset.univ_nonempty (fun j _ => by simp [allVerts])
  have segments := a.segments_le
  simp only [Finset.card_univ, Fintype.card_fin] at segments
  simp only [SimpleGraph.Walk.length_nil,zero_add] at ha
  exact ⟨a,by omega,by omega⟩

end OMA.CrownNetwork
end

section

namespace OMA.CrownGrid
open OMA.S_oeis_a392363 Finset
open scoped BigOperators

/-- Consecutive cells in the row indexed by j. -/
def latticeRow (j k : ℕ) : Cell := (-(j : ℤ), (j : ℤ) + k)

theorem latticeRow_inj {j k u v : ℕ} :
    latticeRow j k = latticeRow u v ↔ j=u ∧ k=v := by
  simp only [latticeRow, Prod.mk.injEq]
  omega

def crownBand (n : ℕ) (y width : ℕ → ℕ) : Finset Cell :=
  ((range n).sigma (fun j => range (width j))).image
    (fun p : Sigma (fun _ : ℕ => ℕ) => latticeRow (y p.1) p.2)

def crown (t : ℕ) : Finset Cell :=
  crownBand (t+1) (fun s => t-s) (fun s => 4*t+2+2*s) ∪
  crownBand t (fun s => 2*t-s) (fun s => 4*s+2)

theorem row_mem_band {j k n : ℕ} {y width : ℕ → ℕ} :
    latticeRow j k ∈ crownBand n y width ↔ ∃ s<n, y s=j ∧ k<width s := by
  constructor
  · intro h
    obtain ⟨⟨s,u⟩,hm,he⟩ := mem_image.mp h
    have hh := mem_sigma.mp hm
    obtain ⟨rfl,rfl⟩ := latticeRow_inj.mp he
    exact ⟨s,mem_range.mp hh.1,rfl,mem_range.mp hh.2⟩
  · rintro ⟨s,hs,hy,hw⟩
    exact mem_image.mpr ⟨⟨s,k⟩,mem_sigma.mpr ⟨mem_range.mpr hs,mem_range.mpr hw⟩,by simp [hy]⟩

theorem row_mem_crown (t j k : ℕ) :
    latticeRow j k ∈ crown t ↔ j ≤ 2*t ∧ k+2*j<6*t+2 ∧ k+4*j<8*t+2 := by
  simp only [crown,mem_union,row_mem_band]
  constructor
  · rintro (⟨s,hs,hj,hk⟩|⟨s,hs,hj,hk⟩) <;> omega
  · rintro ⟨hj,h₁,h₂⟩
    by_cases ht : j ≤ t
    · left; exact ⟨t-j,by omega,by omega,by omega⟩
    · right; exact ⟨2*t-j,by omega,by omega,by omega⟩

theorem crown_rows {p : Cell} {t : ℕ} (hp : p∈crown t) :
    ∃ j k : ℕ, p=latticeRow j k := by
  rcases mem_union.mp hp with h|h
  all_goals
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨_,_,rfl⟩

private theorem band_card_eq (n : ℕ) (y width : ℕ → ℕ)
    (hy : ∀ x<n, ∀ z<n, y x = y z → x=z) :
    (crownBand n y width).card = ∑ s ∈ range n, width s := by
  unfold crownBand
  rw [card_image_of_injOn,card_sigma]
  · simp
  · rintro ⟨u,a⟩ hu ⟨v,b⟩ hv e
    have h₁ := mem_range.mp (mem_sigma.mp hu).1
    have h₂ := mem_range.mp (mem_sigma.mp hv).1
    obtain ⟨he,hk⟩ := latticeRow_inj.mp e
    obtain rfl := hy u h₁ v h₂ he
    obtain rfl := hk
    rfl

theorem crown_card_exact (t : ℕ) : (crown t).card = 7*t^2+7*t+2 := by
  have hd : Disjoint
      (crownBand (t+1) (fun s => t-s) (fun s => 4*t+2+2*s))
      (crownBand t (fun s => 2*t-s) (fun s => 4*s+2)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨⟨x,k⟩,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,hy,he,_⟩ := row_mem_band.mp h₂
    have h := mem_range.mp (mem_sigma.mp hx).1
    change x < t+1 at h
    change 2*t-y = t-x at he
    omega
  rw [crown,card_union_of_disjoint hd,band_card_eq,band_card_eq]
  · have scaled (c m : ℕ) : (∑ s ∈ range m, c*s) = c*(∑ s ∈ range m, s) := by
      rw [Finset.mul_sum]
    simp only [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul]
    rw [scaled 2 (t+1), scaled 4 t]
    have h₁ := Finset.sum_range_id_mul_two (t+1)
    have h₂ := Finset.sum_range_id_mul_two t
    cases t <;> simp only [Nat.add_sub_cancel, Nat.succ_sub_one] at * <;> nlinarith
  all_goals intros; omega

theorem crown_card (t : ℕ) : (crown t).card ≤ 7*t^2+7*t+2 := (crown_card_exact t).le

private theorem G_horizontal (j k : ℕ) : G.Adj (latticeRow j k) (latticeRow j (k+1)) := by
  simp [G,SimpleGraph.fromRel_adj,latticeRow] <;> omega

private theorem G_vertical (j : ℕ) : G.Adj (latticeRow (j+1) 0) (latticeRow j 1) := by
  simp [G,SimpleGraph.fromRel_adj,latticeRow, Int.even_iff]
  <;> omega

private def rootCell (t : ℕ) : (crown t : Set Cell) :=
  ⟨latticeRow 0 0,(row_mem_crown t 0 0).mpr (by omega)⟩

private theorem reach_root (t j k : ℕ) (hp : latticeRow j k ∈ crown t) :
    (G.induce (crown t : Set Cell)).Reachable ⟨latticeRow j k,hp⟩ (rootCell t) := by
  have h := (row_mem_crown t j k).mp hp
  cases k with
  | succ k =>
    have hp' : latticeRow j k ∈ crown t := (row_mem_crown t j k).mpr (by omega)
    have e : (G.induce (crown t : Set Cell)).Adj
        ⟨latticeRow j (k+1),hp⟩ ⟨latticeRow j k,hp'⟩ := (G_horizontal j k).symm
    exact e.reachable.trans (reach_root t j k hp')
  | zero =>
    cases j with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ j =>
      have hp' : latticeRow j 1 ∈ crown t := (row_mem_crown t j 1).mpr (by omega)
      have e : (G.induce (crown t : Set Cell)).Adj
          ⟨latticeRow (j+1) 0,hp⟩ ⟨latticeRow j 1,hp'⟩ := G_vertical j
      exact e.reachable.trans (reach_root t j 1 hp')
termination_by 2*j+k
decreasing_by all_goals omega

theorem crown_connected (t : ℕ) : IsPoly (crown t) := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨rootCell t,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨j,k,rfl⟩ := crown_rows hp
  exact (reach_root t j k hp).symm


/-- Every point satisfying the four half-space bounds lies in the discrete container. -/
theorem mem_crown_of_axes {p : Cell} {t : ℕ} (hx : 0 ≤ Xi p 0) (hy : 0 ≤ Xi p 1)
    (hs : Xi p 0 + Xi p 1 ≤ 3*t) (hl : Xi p 0 + 2*Xi p 1 ≤ 4*t) :
    p ∈ crown t := by
  have bits : down p = 0 ∨ down p = 1 := by unfold down; omega
  have xi : Xi p 0 = (3*(col p : ℝ)+1+down p)/3 := by simp [Xi,axis,sx]
  have yi : Xi p 1 = (3*(row p : ℝ)+1+down p)/3 := by simp [Xi,axis,sy]
  rw [xi] at hx hs hl
  rw [yi] at hy hs hl
  have dc : (down p : ℝ) ≤ 1 := by exact_mod_cast (show down p ≤ 1 by omega)
  have dz : (0:ℝ) ≤ down p := by exact_mod_cast (show 0 ≤ down p by omega)
  have ic : 0 ≤ col p := by
    by_contra! bad
    have nz : (col p : ℝ) ≤ -1 := by exact_mod_cast (show col p ≤ -1 by omega)
    linarith
  have jc : 0 ≤ row p := by
    by_contra! bad
    have nz : (row p : ℝ) ≤ -1 := by exact_mod_cast (show row p ≤ -1 by omega)
    linarith
  have b₁ : col p+row p ≤ 3*(t : ℤ) := by
    exact_mod_cast (show (col p:ℝ)+row p ≤ 3*t by linarith)
  have b₂ : col p+2*row p ≤ 4*(t : ℤ) := by
    exact_mod_cast (show (col p:ℝ)+2*row p ≤ 4*t by linarith)
  let j := (row p).toNat
  let k := (2*col p+down p).toNat
  have hj : (j:ℤ)=row p := Int.toNat_of_nonneg jc
  have hk : (k:ℤ)=2*col p+down p := Int.toNat_of_nonneg (by omega)
  have hp : latticeRow j k=p := by
    refine Eq.trans ?_ (cell_self p)
    change (-(j:ℤ),(j:ℤ)+k) = (-(row p),2*col p+row p+down p)
    rw [hj,hk]; congr 1 <;> ring
  rw [← hp]
  apply (row_mem_crown t j k).mpr
  omega

/-- Continuous input supplied by the finite family of support inequalities. -/
def SupportBound : Prop := ∀ n : ℕ, 1 ≤ n → ∀ P : Finset Cell,
  P.card=n → IsPoly P →
    ∃ b : Bool, ∃ σ : Equiv.Perm (Fin 3), ∃ u v : ℝ, ∀ p∈P,
      let x := Xi (orient b σ p) 0 + u
      let y := Xi (orient b σ p) 1 + v
      0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ (n:ℝ)/2+3 ∧ x+2*y ≤ 4*((n:ℝ)/2+3)/3

def crownScale (n : ℕ) : ℕ := (n+17)/6

theorem universal_crown (H : SupportBound) {n : ℕ} (hn : 1 ≤ n)
    {P : Finset Cell} (hP : P.card=n) (hc : IsPoly P) :
    ∃ f : G ≃g G, ∀ p∈P, f p ∈ crown (crownScale n) := by
  obtain ⟨b,σ,u,v,h⟩ := H n hn P hP hc
  let a := ⌈u⌉
  let c := ⌈v⌉
  have hu : u ≤ (a:ℝ) := Int.le_ceil _
  have hv : v ≤ (c:ℝ) := Int.le_ceil _
  have hu' : (a:ℝ) < u+1 := Int.ceil_lt_add_one _
  have hv' : (c:ℝ) < v+1 := Int.ceil_lt_add_one _
  have ht : (n:ℝ)+12 ≤ 6*(crownScale n : ℝ) := by
    exact_mod_cast (show n+12 ≤ 6*crownScale n by unfold crownScale; omega)
  refine ⟨(orientIso b σ).trans (shiftIso a c),?_⟩
  intro p hp
  change shift a c (orient b σ p) ∈ _
  let q := orient b σ p
  obtain ⟨hx,hy,hs,hl⟩ := h p hp
  have h0 : Xi (shift a c q) 0 = Xi q 0 + a := by
    simp [Xi,axis_shift] <;> ring
  have h1 : Xi (shift a c q) 1 = Xi q 1 + c := by
    simp [Xi,axis_shift] <;> ring
  change shift a c q ∈ crown (crownScale n)
  apply mem_crown_of_axes (p := shift a c q) (t := crownScale n)
  all_goals dsimp only [q] at *
  all_goals linarith

theorem count_bound (H : SupportBound) {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ 7*(crownScale n)^2+7*crownScale n+2 := by
  refine le_trans (Nat.sInf_le ?_) (crown_card (crownScale n))
  exact ⟨crown _,rfl,crown_connected _,fun _ hP hc => universal_crown H hn hP hc⟩

theorem disproof_of_support (H : SupportBound) : ¬ (type_of% @OMA.S_oeis_a392363.main) := by
  intro h
  have ev := h.1.eventually (eventually_gt_nhds (show (197/1000:ℝ) < 1/5 by norm_num))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ev
  let m := N+1000
  have hn : N ≤ 6*m := by dsimp [m]; omega
  have lower := hN (6*m) hn
  change (197/1000:ℝ) < (a (6*m) : ℝ)/((6*m:ℕ):ℝ)^2 at lower
  have hp : 0 < m := by dsimp [m]; omega
  have good : crownScale (6*m) = m+2 := by unfold crownScale; omega
  have up := count_bound H (n := 6*m) (by omega)
  rw [good] at up
  have up' : (a (6*m):ℝ) ≤ 7*((m:ℝ)+2)^2+7*((m:ℝ)+2)+2 := by exact_mod_cast up
  have hm : (1000:ℝ) ≤ m := by exact_mod_cast (show 1000 ≤ m by dsimp [m]; omega)
  push_cast at lower
  have lob := (lt_div_iff₀ (show 0 < (6*(m:ℝ))^2 by positivity)).mp lower
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show (0:ℝ) ≤ m by positivity)]

end OMA.CrownGrid

end

section

namespace OMA.CrownNetwork
open Finset OMA.PolyDual OMA.CrownGrid OMA.S_oeis_a392363

private def normals : Fin 12 → ℤ × ℤ := ![(-2,-1),(-1,-1),(-1,-2),(0,-1),(1,-1),(1,0),(2,1),(1,1),(1,2),(0,1),(-1,1),(-1,0)]
private def value (j : Fin 12) (p : OMA.CrownGrid.Cell) : ℤ :=
  (normals j).1*sx p + (normals j).2*sy p

private def negative : Fin 12 → Bool := ![true,true,true,true,true,true,false,false,false,false,false,false]
private def permMap : Fin 12 → Fin 3 → Fin 3 := ![![2,0,1],![1,0,2],![2,1,0],![0,1,2],![1,2,0],![0,2,1],![2,0,1],![1,0,2],![2,1,0],![0,1,2],![1,2,0],![0,2,1]]
private def invMap : Fin 12 → Fin 3 → Fin 3 := ![![1,2,0],![1,0,2],![2,1,0],![0,1,2],![2,0,1],![0,2,1],![1,2,0],![1,0,2],![2,1,0],![0,1,2],![2,0,1],![0,2,1]]
private def perm (i : Fin 12) : Equiv.Perm (Fin 3) where
  toFun := permMap i
  invFun := invMap i
  left_inv j := (by decide +kernel : ∀ i j, invMap i (permMap i j) = j) i j
  right_inv j := (by decide +kernel : ∀ i j, permMap i (invMap i j) = j) i j

private def xm : Fin 12 → Fin 12 := ![1,9,1,5,9,5,7,3,7,11,3,11]
private def ym : Fin 12 → Fin 12 := ![5,5,9,9,1,1,11,11,3,3,7,7]
private def zm : Fin 12 → Fin 12 := ![9,1,5,1,5,9,3,7,11,7,11,3]
private def diag : Fin 12 → Fin 12 := ![10,0,4,2,6,8,4,6,10,8,0,2]

private theorem frame (i : Fin 12) (p : OMA.CrownGrid.Cell) :
    let q := orient (negative i) (perm i) p;
    -axis q 0 = value (xm i) p ∧ -axis q 1 = value (ym i) p ∧
     axis q 0+axis q 1 = value (zm i) p ∧
     axis q 0+2*axis q 1 = value (diag i) p := by
  dsimp only
  simp only [axis_orient]
  fin_cases i
  · change -(-(-sx p-sy p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -(-(sx p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧
        -(-sx p-sy p)+(-(sx p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -(-sx p-sy p)+2*(-(sx p)) = ((-1 : ℤ)*sx p+(1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -(-(sy p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -(-(sx p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧
        -(sy p)+(-(sx p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -(sy p)+2*(-(sx p)) = ((-2 : ℤ)*sx p+(-1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -(-(-sx p-sy p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -(-(sy p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧
        -(-sx p-sy p)+(-(sy p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -(-sx p-sy p)+2*(-(sy p)) = ((1 : ℤ)*sx p+(-1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -(-(sx p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -(-(sy p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧
        -(sx p)+(-(sy p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -(sx p)+2*(-(sy p)) = ((-1 : ℤ)*sx p+(-2 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -(-(sy p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -(-(-sx p-sy p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧
        -(sy p)+(-(-sx p-sy p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -(sy p)+2*(-(-sx p-sy p)) = ((2 : ℤ)*sx p+(1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -(-(sx p)) = ((1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -(-(-sx p-sy p)) = ((-1 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧
        -(sx p)+(-(-sx p-sy p)) = ((0 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -(sx p)+2*(-(-sx p-sy p)) = ((1 : ℤ)*sx p+(2 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((-sx p-sy p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -((sx p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧
        (-sx p-sy p)+((sx p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ (-sx p-sy p)+2*((sx p)) = ((1 : ℤ)*sx p+(-1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((sy p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -((sx p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧
        (sy p)+((sx p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ (sy p)+2*((sx p)) = ((2 : ℤ)*sx p+(1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((-sx p-sy p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ -((sy p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧
        (-sx p-sy p)+((sy p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ (-sx p-sy p)+2*((sy p)) = ((-1 : ℤ)*sx p+(1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((sx p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -((sy p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧
        (sx p)+((sy p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧ (sx p)+2*((sy p)) = ((1 : ℤ)*sx p+(2 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((sy p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ -((-sx p-sy p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧
        (sy p)+((-sx p-sy p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ (sy p)+2*((-sx p-sy p)) = ((-2 : ℤ)*sx p+(-1 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩
  · change -((sx p)) = ((-1 : ℤ)*sx p+(0 : ℤ)*sy p) ∧ -((-sx p-sy p)) = ((1 : ℤ)*sx p+(1 : ℤ)*sy p) ∧
        (sx p)+((-sx p-sy p)) = ((0 : ℤ)*sx p+(-1 : ℤ)*sy p) ∧ (sx p)+2*((-sx p-sy p)) = ((-1 : ℤ)*sx p+(-2 : ℤ)*sy p)
    exact ⟨by ring,by ring,by ring,by ring⟩

private theorem value_forms (pt : Fin 12 → OMA.CrownGrid.Cell) (i : Fin 12) :
    centered id (fun j : Fin 11 => pt j.castSucc) (pt 11) (coeff i.val) =
    value (xm i) (pt (xm i)) + 2*value (ym i) (pt (ym i)) + value (diag i) (pt (diag i)) := by
  let T (j : Fin 12) (a b : ℤ) := a*(sx (pt j)-sx (pt 11)) + b*(sy (pt j)-sy (pt 11))
  fin_cases i
  all_goals simp only [centered, Fin.sum_univ_succ]
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (2) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (-1) (1) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + 2*((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((-1 : ℤ)*sx (pt 10)+(1 : ℤ)*sy (pt 10))
    dsimp only [T]
    ring
  · change T 0 (-2) (-1) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (2) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + 2*((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((-2 : ℤ)*sx (pt 0)+(-1 : ℤ)*sy (pt 0))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (1) (-1) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (2) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + 2*((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((1 : ℤ)*sx (pt 4)+(-1 : ℤ)*sy (pt 4))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (-1) (-2) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (2) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + 2*((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((-1 : ℤ)*sx (pt 2)+(-2 : ℤ)*sy (pt 2))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-2) (-2) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (2) (1) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + 2*((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((2 : ℤ)*sx (pt 6)+(1 : ℤ)*sy (pt 6))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-2) (-2) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (1) (2) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + 2*((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((1 : ℤ)*sx (pt 8)+(2 : ℤ)*sy (pt 8))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (1) (-1) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + 2*((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((1 : ℤ)*sx (pt 4)+(-1 : ℤ)*sy (pt 4))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (2) (1) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + 2*((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((2 : ℤ)*sx (pt 6)+(1 : ℤ)*sy (pt 6))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-2) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (-1) (1) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + 2*((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((-1 : ℤ)*sx (pt 10)+(1 : ℤ)*sy (pt 10))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-2) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (1) (2) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + 2*((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((1 : ℤ)*sx (pt 8)+(2 : ℤ)*sy (pt 8))
    dsimp only [T]
    ring
  · change T 0 (-2) (-1) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (2) (2) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + 2*((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((-2 : ℤ)*sx (pt 0)+(-1 : ℤ)*sy (pt 0))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (-1) (-2) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (2) (2) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + 2*((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((-1 : ℤ)*sx (pt 2)+(-2 : ℤ)*sy (pt 2))
    dsimp only [T]
    ring

private theorem value_triangle (pt : Fin 12 → OMA.CrownGrid.Cell) (i : Fin 12) :
    centered id (fun j : Fin 11 => pt j.castSucc) (pt 11) (triCoeff (negative i)) =
    value (xm i) (pt (xm i)) + value (ym i) (pt (ym i)) + value (zm i) (pt (zm i)) := by
  let T (j : Fin 12) (a b : ℤ) := a*(sx (pt j)-sx (pt 11)) + b*(sy (pt j)-sy (pt 11))
  fin_cases i
  all_goals simp only [centered, Fin.sum_univ_succ]
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9)) + ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (-1) (-1) + (T 2 (0) (0) + (T 3 (0) (0) + (T 4 (0) (0) + (T 5 (1) (0) + (T 6 (0) (0) + (T 7 (0) (0) + (T 8 (0) (0) + (T 9 (0) (1) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 5)+(0 : ℤ)*sy (pt 5)) + ((-1 : ℤ)*sx (pt 1)+(-1 : ℤ)*sy (pt 1)) + ((0 : ℤ)*sx (pt 9)+(1 : ℤ)*sy (pt 9))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3)) + ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11))
    dsimp only [T]
    ring
  · change T 0 (0) (0) + (T 1 (0) (0) + (T 2 (0) (0) + (T 3 (0) (-1) + (T 4 (0) (0) + (T 5 (0) (0) + (T 6 (0) (0) + (T 7 (1) (1) + (T 8 (0) (0) + (T 9 (0) (0) + (T 10 (0) (0) + (0))))))))))) =
        ((-1 : ℤ)*sx (pt 11)+(0 : ℤ)*sy (pt 11)) + ((1 : ℤ)*sx (pt 7)+(1 : ℤ)*sy (pt 7)) + ((0 : ℤ)*sx (pt 3)+(-1 : ℤ)*sy (pt 3))
    dsimp only [T]
    ring

/-- The twelve extremal values can be attained at coincident cells. A single rooted
subtree with eleven nonroot labels certifies the two required inequalities. -/
theorem supportBound_from_three
    (chooseThree : ∀ F : Finset ℕ, (∀ a∈F, a<2048) →
      (∀ a∈F, ∀ b∈F, laminar a b) →
      ∃ i<12, ∃ j<12, ∃ k<12, ∀ a∈F, validTriple i j k a = true) :
    OMA.CrownGrid.SupportBound := by
  classical
  intro n hn P hP hConnected
  have nP : P.Nonempty := Finset.card_pos.mp (by omega)
  choose pt mem maximum using (fun j : Fin 12 => P.exists_max_image (value j) nP)
  let V := {p : OMA.CrownGrid.Cell // p∈P}
  let points (j : Fin 11) : V := ⟨pt j.castSucc, mem _⟩
  let root : V := ⟨pt 11, mem (11 : Fin 12)⟩
  let g := G.induce (P : Set OMA.CrownGrid.Cell)
  let embed (v : V) := v.val
  have embed_adj : ∀ {u v : V}, g.Adj u v → G.Adj (embed u) (embed v) := fun h => h
  have count : Fintype.card V = n := by simpa [V] using hP
  obtain ⟨t,seg,len⟩ := eleven_supports (G := g) hConnected root points
  have steps_le : t.steps + 1 ≤ n := by simpa [Fintype.card_coe, hP] using len
  obtain ⟨i,hi,hquad⟩ := three_forms embed embed_adj points root t chooseThree
  let d : Fin 12 := ⟨i,hi⟩
  have htri := triangle_form embed embed_adj points root t (negative d)
  change 6*centered id (fun j : Fin 11 => pt j.castSucc) (pt 11) (coeff d.val) ≤ _ at hquad
  change 2*centered id (fun j : Fin 11 => pt j.castSucc) (pt 11) (triCoeff (negative d)) ≤ _ at htri
  rw [value_forms] at hquad
  rw [value_triangle] at htri
  let X := value (xm d) (pt (xm d))
  let Y := value (ym d) (pt (ym d))
  refine ⟨negative d,perm d,(X:ℝ)/3,(Y:ℝ)/3,?_⟩
  intro p hp
  let q := orient (negative d) (perm d) p
  obtain ⟨ex,ey,ez,ed⟩ := frame d p
  have mx := maximum (xm d) p hp
  have my := maximum (ym d) p hp
  have mz := maximum (zm d) p hp
  have md := maximum (diag d) p hp
  have z1 : 0 ≤ axis q 0 + X := by dsimp only [q,X]; omega
  have z2 : 0 ≤ axis q 1 + Y := by dsimp only [q,Y]; omega
  have z3 : 2*(axis q 0 + X + (axis q 1 + Y)) ≤ 3*(n:ℤ)+18 := by
    dsimp only [q,X,Y]
    omega
  have z4 : 3*(axis q 0 + X + 2*(axis q 1+Y)) ≤ 6*(n:ℤ)+36 := by
    dsimp only [q,X,Y]
    omega
  have r1 : 0 ≤ (axis q 0:ℝ) + X := by exact_mod_cast z1
  have r2 : 0 ≤ (axis q 1:ℝ) + Y := by exact_mod_cast z2
  have r3 : 2*((axis q 0:ℝ) + X + ((axis q 1:ℝ)+Y)) ≤ 3*(n:ℝ)+18 := by exact_mod_cast z3
  have r4 : 3*((axis q 0:ℝ) + X + 2*((axis q 1:ℝ)+Y)) ≤ 6*(n:ℝ)+36 := by exact_mod_cast z4
  change 0 ≤ (axis q 0:ℝ)/3+(X:ℝ)/3 ∧ 0 ≤ (axis q 1:ℝ)/3+(Y:ℝ)/3 ∧
    (axis q 0:ℝ)/3+(X:ℝ)/3+((axis q 1:ℝ)/3+(Y:ℝ)/3) ≤ (n:ℝ)/2+3 ∧
    (axis q 0:ℝ)/3+(X:ℝ)/3+2*((axis q 1:ℝ)/3+(Y:ℝ)/3) ≤ 4*((n:ℝ)/2+3)/3
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end OMA.CrownNetwork
end

section

namespace OMA.PolyDual
open Finset

def fastCharge (i a : ℕ) : ℤ × ℤ :=
  ((atoms i).map (fun p => if a.testBit p.1 then p.2 else 0)).sum

theorem fastCharge_eq {i : ℕ} (hi : i < 12) (a : ℕ) : fastCharge i a = cutCharge i a := by
  interval_cases i <;> simp [fastCharge, cutCharge, charge, atoms, Finset.sum_range_succ] <;> abel

def fastValid (i j k a : ℕ) : Bool :=
  let v := fastCharge i a + fastCharge j a + fastCharge k a
  decide (v.1.natAbs ≤ 4 ∧ v.2.natAbs ≤ 4 ∧ (v.1-v.2).natAbs ≤ 4)

theorem fastValid_eq {i j k : ℕ} (hi : i < 12) (hj : j < 12) (hk : k < 12) (a : ℕ) :
    fastValid i j k a = validTriple i j k a := by
  simp only [fastValid, validTriple, fastCharge_eq hi, fastCharge_eq hj, fastCharge_eq hk]

def pack (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => Nat.bit (p s) (pack p n (s+1))

theorem bit_pack (p : ℕ → Bool) {n i : ℕ} (h : i < n) (s : ℕ) :
    (pack p n s).testBit i = p (s+i) := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ i =>
      rw [pack, Nat.testBit_bit_succ, ih (by omega)]
      congr 1
      omega

def Fits (A : ℕ) (F : Finset ℕ) := ∀ b ∈ F, A.testBit b = true

def Goal (F : Finset ℕ) :=
  ∃ i < 12, ∃ j < 12, ∃ k < 12, ∀ b ∈ F, validTriple i j k b = true

def Solves (A : ℕ) : Prop :=
  ∀ F : Finset ℕ, (∀ b ∈ F, b < 2048) →
    (∀ a ∈ F, ∀ b ∈ F, laminar a b) → Fits A F → Goal F

def listBits : List ℕ → ℕ
  | [] => 0
  | a::as => 2^a ||| listBits as

theorem mem_listBits {b : ℕ} (ls : List ℕ) :
    (listBits ls).testBit b = true ↔ b ∈ ls := by
  induction ls with
  | nil => simp [listBits]
  | cons a ls ih =>
    simp only [listBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

structure Choice where
  i : ℕ
  j : ℕ
  k : ℕ
  mask : ℕ
  hi : i < 12
  hj : j < 12
  hk : k < 12
  checked : mask = pack (fun a => !fastValid i j k a) 2048 0

structure Cut where
  val : ℕ
  mask : ℕ
  checked : mask = pack (fun b => decide (val &&& b = 0 ∨ val &&& b = val ∨ val &&& b = b)) 2048 0

def Children (A : ℕ) : List Cut → Prop
  | [] => True
  | c::cs => Solves (A &&& c.mask) ∧ Children A cs

theorem child_of_mem {A : ℕ} {c : Cut} {cs : List Cut} (h : Children A cs) (hin : c ∈ cs) :
    Solves (A &&& c.mask) := by
  induction cs with
  | nil => simp at hin
  | cons d cs ih =>
    rcases List.mem_cons.mp hin with e|e
    · subst d; exact h.1
    · exact ih h.2 e

theorem decideNode {A : ℕ} (q : Choice) (cs : List Cut)
    (mask_eq : A &&& q.mask = listBits (cs.map Cut.val)) (children : Children A cs) : Solves A := by
  intro F hb hc hs
  by_cases h : ∀ a ∈ F, validTriple q.i q.j q.k a = true
  · exact ⟨q.i,q.hi,q.j,q.hj,q.k,q.hk,h⟩
  push_neg at h
  obtain ⟨a,ha,hbad⟩ := h
  have fa : fastValid q.i q.j q.k a = false := by
    rw [fastValid_eq q.hi q.hj q.hk]
    cases b : validTriple q.i q.j q.k a <;> simp_all
  have on : (listBits (cs.map Cut.val)).testBit a = true := by
    rw [← mask_eq, Nat.testBit_and, hs a ha, q.checked, bit_pack _ (hb a ha)]
    simp [fa]
  obtain ⟨c,hc',ea⟩ := List.mem_map.mp ((mem_listBits _).mp on)
  apply child_of_mem children hc' F hb hc
  intro b hbf
  rw [Nat.testBit_and, hs b hbf, c.checked, bit_pack _ (hb b hbf)]
  simpa [laminar,ea] using hc a ha b hbf

end OMA.PolyDual
end

section

namespace OMA.PolyDual

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice4 : Choice := ⟨0,0,4,0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000cccccccc000000000000000000000000cccccccc000000000000000000000000cccccccc000000000000000000000000cccccccc33333333000000000000000000000000333333330000000000000000000000003333333300000000000000000000000033333333000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice10 : Choice := ⟨0,0,10,0xaa00aa0000000000aa00aa0000000088aa88aa0000000088aa88aa0000000000aa00aa0000000000aa00aa0000000088aa88aa0000000088aa88aa0000000000aa00aa0000000000aa00aa0000000088aa88aa0000000088aa88aa0000000000aa00aa0000000000aa00aa0000000088aa88aa0000000088aa88aa5511551100000000551155110000000055005500000000005500550000000000551155110000000055115511000000005500550000000000550055000000000055115511000000005511551100000000550055000000000055005500000000005511551100000000551155110000000055005500000000005500550000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice11 : Choice := ⟨0,0,11,0xc0c0c0c000000000c0c0c0c00000000000000000000000000000000000000000c0c0c0c000000000c0c0c0c00000000000000000000000000000000000000000c0c0c0c000000000c0c0c0c00000000000000000000000000000000000000000c0c0c0c000000000c0c0c0c0f3f3f3f300000000f3f3f3f300000000f0f0f0f000000000f0f0f0f000000000f3f3f3f300000000f3f3f3f300000000f0f0f0f000000000f0f0f0f000000000f3f3f3f300000000f3f3f3f300000000f0f0f0f000000000f0f0f0f000000000f3f3f3f300000000f3f3f3f300000000f0f0f0f000000000f0f0f0f000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice15 : Choice := ⟨0,1,4,0x111111110000000000000000aaaaaaaa111111110000000000000000aaaaaaaa111111110000000000000000aaaaaaaa111111110000000000000000aaaaaaaa111111110000000000000000888888881111111100000000000000008888888811111111000000000000000088888888111111110000000000000000888888881111111100000000000000008888888811111111000000000000000088888888111111110000000000000000888888881111111100000000000000008888888855555555000000000000000088888888555555550000000000000000888888885555555500000000000000008888888855555555000000000000000088888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice20 : Choice := ⟨0,1,9,0xaa00aa0000000000aa00aa0000000000aa00aa0000000000aa00aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111110000000011111111000000001111111100000000111111110000000055005500000000005500550000000000550055000000000055005500000000005511551100000000551155110000000055115511000000005511551100000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff0000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice22 : Choice := ⟨0,1,11,0x1010101000000000101010100000000000000008080808000000000808080800101010100000000010101010000000000000000808080800000000080808080010101010000000001010101000000000000000080808080000000008080808001010101000000000101010100000000000000008080808000000000808080801515151500000000151515150000000000000000000000000000000000000000151515150000000015151515000000000000000000000000000000000000000055555555000000005555555500000000505050500000000050505050000000005555555500000000555555550000000050505050000000005050505000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice26 : Choice := ⟨0,2,5,0x33330000ffff000033330000ffff000033330000ffff000033330000ffff000000000000cccc000000000000cccc000000000000cccc000000000000cccc0000000000000000000000000000000000000000000000000000000000000000000000000000cccc000000000000cccc000000000000cccc000000000000cccc333300000000000033330000000000003333000000000000333300000000000000000000000000000000000000000000000000000000000000000000000000003333000000000000333300000000000033330000000000003333000000000000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice28 : Choice := ⟨0,2,7,0x33330000000000000000000000000000333300000000000000000000000000003333000000000000000000000000000033330000000000000000000000000000ffff000000000000ff00000000000000ffff000000000000ff00000000000000ffff000000000000ff00000000000000ffff000000000000ff00000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice30 : Choice := ⟨0,2,9,0x33000000ff00000033000000ff00000033000000ff00000033000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff000000cc000000ff000000cc000000ff000000cc000000ff000000cc000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice33 : Choice := ⟨0,3,3,0x30303030f0f0f0f030303030f0f0f0f030303030f0f0f0f030303030f0f0f0f030303030f0f0f0f030303030f0f0f0f030303030f0f0f0f030303030f0f0f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice37 : Choice := ⟨0,3,7,0x3030303000000000000000000000000030303030000000000000000000000000303030300000000000000000000000003030303000000000000000000000000fff3fff300000000f000f00000000000fff3fff300000000f000f00000000000fff3fff300000000f000f00000000000fff3fff300000000f000f00000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice44 : Choice := ⟨0,4,6,0x333300000000000000000000000000000000000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000333300000000000000000000000000000000000000000000000000000000000033333333000000000000000000000000333300000000000000000000000000003333333300000000000000000000000033330000000000000000000000000000ffff3333000000000000000000000000ffff0000000000000000000000000000ffff3333000000000000000000000000ffff0000000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice47 : Choice := ⟨0,4,9,0x33003300330033000000000000000000330033003300330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000003333333300000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333333300000000000000000000000033333333000000000000000000000000ff00ff0000000000cc00cc00cc00cc00ff00ff0000000000cc00cc00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice48 : Choice := ⟨0,4,10,0x11111111001100110000000000000000000000000000000000000000888888881111111100110011000000000000000000000000000000000000000088888888111111110000000000000000000000000000000000000000000000008888888811111111000000000000000000000000000000000000000000000000888888881111111100000000000000000000000000000000000000000000000088888888111111110000000000000000000000000000000000000000000000008888888811111111000000000000000000000000000000000000000088008800888888881111111100000000000000000000000000000000000000008800880088888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice49 : Choice := ⟨0,4,11,0x3030303030303030000000000000000000000000000000000000000c0c0c0c003030303030303030000000000000000000000000000000000000000c0c0c0c003030303000000000000000000000000000000000000000000000000c0c0c0c003030303000000000000000000000000000000000000000000000000c0c0c0c033333333000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000c0c0c0c0c0c0c0c0333333330000000000000000000000000000000000000000c0c0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice51 : Choice := ⟨0,5,6,0x33330000000000003333000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000333300000000000033330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333333300000000333333330000000033330000000000003333000000000000ffff000000000000ffff000000000000ffff000000000000ffff0000000000003333333300000000333333330000000033330000000000003333000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice52 : Choice := ⟨0,5,7,0x33333333000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000003333333300000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333333300000000000000000000000033333333000000000000000000000000ff33ff33000000000000000000000000ff33ff330000000000000000000000003333333300000000000000000000000033333333000000000000000000000000ff33ff33000000000000000000000000ff33ff33000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice55 : Choice := ⟨0,5,10,0x11111111001100111111111100110011000000008888888800000000888888880000000000000000000000000000000000000000888888880000000088888888111111110011001111111111001100110000000088888888000000008888888800000000000000000000000000000000000000008888888800000000888888881111111100000000111111110000000000000000000000000000000000000000111111110000000011111111000000008800880088888888880088008888888811111111000000001111111100000000000000000000000000000000000000001111111100000000111111110000000088008800888888888800880088888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice61 : Choice := ⟨0,6,10,0x11110000000000001111000000000000000000000000000000000000000000001111000000000000111100000000000000000000000000000000000000000000111100000000000011110000000000000000000000000000000000000000000011110000000000001111000000000000000000000000000000000000000000005555111100000000555511110000000055000000000000005500000000000000555511110000000055551111000000005500000000000000550000000000000055551111000000005555111100000000550000000000000055000000000000005555111100000000555511110000000055000000000000005500000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice66 : Choice := ⟨0,7,10,0x11111111000000000000000000000000000000000000000000000000000000001111111100000000000000000000000000000000000000000000000000000000111111110000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000005555555500000000000000000000000055005500000000000000000000000000555555550000000000000000000000005500550000000000000000000000000055555555000000000000000000000000550055000000000000000000000000005555555500000000000000000000000055005500000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice67 : Choice := ⟨0,7,11,0x303030300000000000000000000000000000000000000000000000000000000030303030000000000000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000000ff3fff3f000000000000000000000000f000f000000000000000000000000000ff3fff3f000000000000000000000000f000f000000000000000000000000000ff3fff3f000000000000000000000000f000f000000000000000000000000000ff3fff3f000000000000000000000000f000f000000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice72 : Choice := ⟨0,9,9,0x330033003300330033003300330033003300330033003300330033003300330000000000000000000000000000000000000000000000000000000000000000003300330033003300330033003300330033003300330033003300330033003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc000000000000000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice73 : Choice := ⟨0,9,10,0x11001100110011001100110011001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110011001100110011001100110011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111110000000011111111000000000000000000000000000000000000000055005500000000005500550000000000dd00dd0088008800dd00dd0088008800111111110000000011111111000000000000000000000000000000000000000055005500000000005500550000000000dd00dd0088008800dd00dd0088008800,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice74 : Choice := ⟨0,9,11,0x30003000300030003000300030003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300030003000300030003000300030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030300000000030303030000000000000000000000000000000000000000f000f00000000000f000f00000000000f000f000c000c000f000f000c000c0000303030300000000030303030000000000000000000000000000000000000000f000f00000000000f000f00000000000f000f000c000c000f000f000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice77 : Choice := ⟨0,11,11,0x3030303030303030303030303030303000000000000000000000000000000000303030303030303030303030303030300000000000000000000000000000000030303030303030303030303030303030000000000000000000000000000000003030303030303030303030303030303000000000000000000000000000000000f0f0f0f000000000f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice79 : Choice := ⟨1,1,2,0x111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa55550000000088885555000000008888555500000000888855550000000088885555000000008888555500000000888855550000000088885555000000008888111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa111100000000aaaa55550000000088885555000000008888555500000000888855550000000088885555000000008888555500000000888855550000000088885555000000008888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice86 : Choice := ⟨1,1,9,0x5555555500aa00aa5555555500aa00aa5555555500aa00aa5555555500aa00aa0000000000000000000000000000000000000000000000000000000000000000555555550000000055555555000000005555555500000000555555550000000055005500000000005500550000000000550055000000000055005500000000005555555500aa00aa5555555500aa00aa5555555500aa00aa5555555500aa00aa000000000000000000000000000000000000000000000000000000000000000055555555000000005555555500000000555555550000000055555555000000005500550000000000550055000000000055005500000000005500550000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice96 : Choice := ⟨1,2,9,0x11000000bb00000011000000bb00000011000000bb00000011000000bb00000000000000000000000000000000000000000000000000000000000000005500000000000000550000000000000055000000000000005500000000000000ff00000088000000ff00000088000000ff00000088000000ff0000008800000000000011000000bb00000011000000bb00000011000000bb00000011000000bb00000000000000000000000000000000000000000000000000000000000000005500000000000000550000000000000055000000000000005500000000000000ff00000088000000ff00000088000000ff00000088000000ff00000088000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice101 : Choice := ⟨1,3,5,0x10101010b0b0b0b010101010b0b0b0b010101010b0b0b0b010101010b0b0b0b00000000808080800000000080808080000000008080808000000000808080800101010100000000010101010000000001010101000000000101010100000000d0d0d0d080808080d0d0d0d080808080d0d0d0d080808080d0d0d0d080808080010101010b0b0b0b010101010b0b0b0b010101010b0b0b0b010101010b0b0b0b00000000808080800000000080808080000000008080808000000000808080800101010100000000010101010000000001010101000000000101010100000000d0d0d0d080808080d0d0d0d080808080d0d0d0d080808080d0d0d0d080808080,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice105 : Choice := ⟨1,3,9,0x50005000f000f00050005000f000f00050005000f000f00050005000f000f00000000000000000000000000000000000000000000000000000000000000005000500000000000500050000000000050005000000000005000500000000000f500f500a000a000f500f500a000a000f500f500a000a000f500f500a000a00000050005000f000f00050005000f000f00050005000f000f00050005000f000f00000000000000000000000000000000000000000000000000000000000000005000500000000000500050000000000050005000000000005000500000000000f500f500a000a000f500f500a000a000f500f500a000a000f500f500a000a000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice110 : Choice := ⟨1,4,6,0x11111111000000000000000000000000111100000000000000000000000000001111111100000000000000000000000011110000000000000000000000000000555511110000000000000000000000005555000000000000000000000000000055551111000000000000000000000000555500000000000000000000000000001111111100000000000000000000000011110000000000000000000000000000111111110000000000000000000000001111000000000000000000000000000055551111000000000000000000000000555500000000000000000000000000005555111100000000000000000000000055550000000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice115 : Choice := ⟨1,4,11,0x11111111010101010000000000000000000000000000000000000000808080801111111101010101000000000000000000000000000000000000000080808080111111110000000000000000000000000000000000000000808080808080808011111111000000000000000000000000000000000000000080808080808080801111111101010101000000000000000000000000000000000000000080808080111111110101010100000000000000000000000000000000000000008080808011111111000000000000000000000000000000000000000080808080808080801111111100000000000000000000000000000000000000008080808080808080,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice116 : Choice := ⟨1,5,5,0x11111111111111111111111111111111111111111111111111111111111111110000000088888888000000008888888800000000888888880000000088888888111111110000000011111111000000001111111100000000111111110000000088888888888888888888888888888888888888888888888888888888888888881111111111111111111111111111111111111111111111111111111111111111000000008888888800000000888888880000000088888888000000008888888811111111000000001111111100000000111111110000000011111111000000008888888888888888888888888888888888888888888888888888888888888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice117 : Choice := ⟨1,5,6,0x11111111000000001111111100000000111100000000000011110000000000001111000000000000111100000000000000000000000000000000000000000000111111110000000011111111000000001111000000000000111100000000000055550000000000005555000000000000555500000000000055550000000000001111111100000000111111110000000011110000000000001111000000000000111100000000000011110000000000000000000000000000000000000000000011111111000000001111111100000000111100000000000011110000000000005555000000000000555500000000000055550000000000005555000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice122 : Choice := ⟨1,5,11,0x11111111010101011111111101010101000000000000000000000000000000000101010100000000010101010000000000000000808080800000000080808080111111110000000011111111000000000000000000000000000000000000000001010101000000000101010100000000808080808080808080808080808080801111111101010101111111110101010100000000000000000000000000000000010101010000000001010101000000000000000080808080000000008080808011111111000000001111111100000000000000000000000000000000000000000101010100000000010101010000000080808080808080808080808080808080,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice126 : Choice := ⟨1,6,9,0x555500000000000055550000000000000000000000000000000000000000000055000000000000005500000000000000550000000000000055000000000000005555000000000000555500000000000055000000000000005500000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000555500000000000055550000000000000000000000000000000000000000000055000000000000005500000000000000550000000000000055000000000000005555000000000000555500000000000055000000000000005500000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice128 : Choice := ⟨1,6,11,0x55550505000000005555050500000000000000000000000000000000000000005555050500000000555505050000000000000000000000000000000000000000555505050000000055550505000000005050000000000000505000000000000055550505000000005555050500000000505000000000000050500000000000005555050500000000555505050000000000000000000000000000000000000000555505050000000055550505000000000000000000000000000000000000000055550505000000005555050500000000505000000000000050500000000000005555050500000000555505050000000050500000000000005050000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice133 : Choice := ⟨1,7,11,0x55555555000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000555555550000000000000000000000005000500000000000000000000000000055555555000000000000000000000000500050000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055555555000000000000000000000000500050000000000000000000000000005555555500000000000000000000000050005000000000000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice138 : Choice := ⟨1,9,9,0x5500550055005500550055005500550055005500550055005500550055005555005500000000005500550000000000550055000000000055005500000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00005500550055005500550055005500550055005500550055005500550055005555005500000000005500550000000000550055000000000055005500000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice140 : Choice := ⟨1,9,11,0x5050505000500050505050500050005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050505050000000005050505000000000000000000000000000000000000000050005000000000005000500000000000f000f000a000a000f000f000a000a00005050505000500050505050500050005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050505050000000005050505000000000000000000000000000000000000000050005000000000005000500000000000f000f000a000a000f000f000a000a000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice143 : Choice := ⟨1,11,11,0x505050505050505050505050505050500000000000000000000000000000000050505050505050505050505050505050000000000000000000000000000000005050505000000000505050500000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505000000000505050500000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00505050505050505050505050505050500000000000000000000000000000000050505050505050505050505050505050000000000000000000000000000000005050505000000000505050500000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505000000000505050500000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice147 : Choice := ⟨2,2,5,0x33330000ffff000033330000ffff000033330000ffff000033330000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000000033330000ffff000033330000ffff000033330000ffff000033330000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice152 : Choice := ⟨2,2,10,0x11bb000011bb000011bb000011bb000000aa000000aa000000aa000000aa000011bb000011bb000011bb000011bb000000aa000000aa000000aa000000aa55000000550000005500000055000000dd880000dd880000dd880000dd88000055000000550000005500000055000000dd880000dd880000dd880000dd880000000011bb000011bb000011bb000011bb000000aa000000aa000000aa000000aa000011bb000011bb000011bb000011bb000000aa000000aa000000aa000000aa55000000550000005500000055000000dd880000dd880000dd880000dd88000055000000550000005500000055000000dd880000dd880000dd880000dd880000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice153 : Choice := ⟨2,2,11,0x303000003030000030300000303000000000000000000000000000000000000030300000303000003030000030300000000000000000000000000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000000303000003030000030300000303000000000000000000000000000000000000030300000303000003030000030300000000000000000000000000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice156 : Choice := ⟨2,3,5,0x303030303030f0f0303030303030f0f0303030303030f0f0303030303030f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c00303030303030f0f0303030303030f0f0303030303030f0f0303030303030f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice158 : Choice := ⟨2,3,7,0x3000000030000000000000000000000030000000300000000000000000000000300000003000000000000000000000003000000030000000000000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c000000000000003000000030000000000000000000000030000000300000000000000000000000300000003000000000000000000000003000000030000000000000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c0000000fff00000f0000000f0000000c0000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice161 : Choice := ⟨2,3,10,0x101070001010f000101070001010f000000000000000a000000000000000a000101070001010f000101070001010f000000000000000a000000000000000a50000000000000005000000000000000f0808000e0808000f0808000e080800050000000000000005000000000000000f0808000e0808000f0808000e0808000000101070001010f000101070001010f000000000000000a000000000000000a000101070001010f000101070001010f000000000000000a000000000000000a50000000000000005000000000000000f0808000e0808000f0808000e080800050000000000000005000000000000000f0808000e0808000f0808000e0808000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice168 : Choice := ⟨2,4,9,0x3300330033003300000033000000330033003300330033000000330000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000ff000000cc00cc00cc00cc00ff000000ff000000cc00cc00cc00cc00003300330033003300000033000000330033003300330033000000330000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000ff000000cc00cc00cc00cc00ff000000ff000000cc00cc00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice169 : Choice := ⟨2,4,10,0x11111133111111330000001100000011000000000000000000008888000088881111113311111133000000110000001100000000000000000000888800008888111100001111000000000000000000008800000088000000cc888888cc888888111100001111000000000000000000008800000088000000cc888888cc88888811111133111111330000001100000011000000000000000000008888000088881111113311111133000000110000001100000000000000000000888800008888111100001111000000000000000000008800000088000000cc888888cc888888111100001111000000000000000000008800000088000000cc888888cc888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice170 : Choice := ⟨2,4,11,0x303030303030303000003030000030300000000000000000000000000000000030303030303030300000303000003030000000000000000000000000000000003030000030300000000000000000000c0c00000c0c00000c0c0c0c0c0c0c0c003030000030300000000000000000000c0c00000c0c00000c0c0c0c0c0c0c0c00303030303030303000003030000030300000000000000000000000000000000030303030303030300000303000003030000000000000000000000000000000003030000030300000000000000000000c0c00000c0c00000c0c0c0c0c0c0c0c003030000030300000000000000000000c0c00000c0c00000c0c0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice176 : Choice := ⟨2,5,10,0x11111133001111331111113300111133000000000000000000000000000000000000000000000000000000000000000000000000000088880000000000008888111100000000000011110000000000000000000000000000000000000000000000000000000000000000000000000000cc888800cc888888cc888800cc88888811111133001111331111113300111133000000000000000000000000000000000000000000000000000000000000000000000000000088880000000000008888111100000000000011110000000000000000000000000000000000000000000000000000000000000000000000000000cc888800cc888888cc888800cc888888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice177 : Choice := ⟨2,5,11,0x3030303030303030303030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030300000000000003030000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c003030303030303030303030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030300000000000003030000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice185 : Choice := ⟨2,7,8,0x330000003300000000000000000000000000000000000000000000000000000033000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice192 : Choice := ⟨2,8,11,0x3000f0003000f0003000f0003000f000000000000000000000000000000000003000f0003000f0003000f0003000f0000000000000000000000000000000000000000000000000000000000000000c0000000c0000000c0000000c000000000000000000000000000000000000000c0000000c0000000c0000000c000000000000003000000030000000300000003000000000000000000000000000000000000000300000003000000030000000300000000000000000000000000000000f0000000f0000000f0000000f0000000f000c000f000c000f000c000f000c000f0000000f0000000f0000000f0000000f000c000f000c000f000c000f000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice194 : Choice := ⟨2,9,10,0x110077001100770011007700110077000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055000000550000005500000055000000ff008800ff008800ff008800ff00880000110077001100770011007700110077000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055000000550000005500000055000000ff008800ff008800ff008800ff008800,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice195 : Choice := ⟨2,9,11,0x3000f0003000f0003000f0003000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000f0000000f0000000f0000000f000c000f000c000f000c000f000c0000003000f0003000f0003000f0003000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000f0000000f0000000f0000000f000c000f000c000f000c000f000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice196 : Choice := ⟨2,10,10,0x1111005511110055111100551111005500008888000088880000888800008888111100551111005511110055111100550000888800008888000088880000888811110000111100001111000011110000aa008888aa008888aa008888aa00888811110000111100001111000011110000aa008888aa008888aa008888aa0088881111005511110055111100551111005500008888000088880000888800008888111100551111005511110055111100550000888800008888000088880000888811110000111100001111000011110000aa008888aa008888aa008888aa00888811110000111100001111000011110000aa008888aa008888aa008888aa008888,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice203 : Choice := ⟨3,3,7,0xf000f000f000f0000000000000000000f000f000f000f0000000000000000000f000f000f000f0000000000000000000f000f000f000f0000000000000000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000000f000f000f000f0000000000000000000f000f000f000f0000000000000000000f000f000f000f0000000000000000000f000f000f000f0000000000000000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000f0f0f0f000000000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice208 : Choice := ⟨3,4,4,0x30303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c0030303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c0030303030303030300000000c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c00303030300000000c0c0c0c0c0c0c0c0,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice212 : Choice := ⟨3,4,8,0x300030003000300030003000f000f000300030003000300000000000f000f000300030003000300030003000f000f000300030003000300000000000f000f000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000c000c000c000c00000030003000300030000000000000000000000000000000000000000000000000003000300030003000000000000000000000000000000000000000000000000f000f00000000000c000c000c000c000f000f000c000c000c000c000c000c000f000f00000000000c000c000c000c000f000f000c000c000c000c000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice213 : Choice := ⟨3,4,9,0x300030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f000c000c000c000c000c000c000f000f000c000c000c000c000c000c000000300030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f000c000c000c000c000c000c000f000f000c000c000c000c000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice219 : Choice := ⟨3,5,8,0x30003000f000f00030003000f000f00030003000f000f00030003000f000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000000300030003000300030003000300030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f000c000c000f000f000c000c000f000f000c000c000f000f000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice221 : Choice := ⟨3,5,10,0x1030103010301030103010301030103000000000000000000000000000000000000000000000000000000000000000000000000808080800000000080808080010101010000000001010101000000000000000000000000000000000000000000000000000000000000000000000000c080c080c080c080c080c080c080c08001030103010301030103010301030103000000000000000000000000000000000000000000000000000000000000000000000000808080800000000080808080010101010000000001010101000000000000000000000000000000000000000000000000000000000000000000000000c080c080c080c080c080c080c080c080,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice229 : Choice := ⟨3,7,7,0xf0f0f0f0000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f000000000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f00000000000000000000f0f0f0f0000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f000000000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f0000000000000000000ff0fff0ff000f0000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice230 : Choice := ⟨3,7,8,0xf000f000f000f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00f000f000f000f00000000000ff00ff00f000f000f000f000f000f000ff00ff00f000f000f000f00000000000ff00ff00f000f000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice236 : Choice := ⟨3,8,10,0xf000f000f000f000f000f000f000f00000000000a000a00000000000a000a000f000f000f000f000f000f000f000f00000000000a000a00000000000a000a00000000000000000000000000000000a000a000a000a000a000a000a000a00000000000000000000000000000000000a000a000a000a000a000a000a000a0000005000500050005000500050005000500000000000000000000000000000000000500050005000500050005000500050000000000000000000000000000000050005000000000005000500000000000f000f000f000f000f000f000f000f00050005000000000005000500000000000f000f000f000f000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice239 : Choice := ⟨3,9,10,0xf000f000f000f000f000f000f000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050005000000000005000500000000000f000f000f000f000f000f000f000f000000f000f000f000f000f000f000f000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050005000000000005000500000000000f000f000f000f000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice248 : Choice := ⟨4,4,8,0x3300330033003300000000000000000033003300330033cccccccccccccccc003300330033003300000000000000000033003300330033cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccccc333333333333333300000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333333333333cc00cc00cc00cc000000000000000000cc00cc00cc00cc003333333333333333cc00cc00cc00cc000000000000000000cc00cc00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice249 : Choice := ⟨4,4,9,0x3333333333333333000000000000000033333333333333330000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333330000000000000000333333333333333300000000000000000000000000000000cc00cc00cc00cc000000000000000000cc00cc00cc00cc003333333333333333000000000000000033333333333333330000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333330000000000000000333333333333333300000000000000000000000000000000cc00cc00cc00cc000000000000000000cc00cc00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice253 : Choice := ⟨4,5,6,0x333333333333333300000000000000003333000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000003333333333330000000000000000000033330000000000000000000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000333333333333333300000000000000003333000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000003333333333330000000000000000000033330000000000000000000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice263 : Choice := ⟨4,6,10,0x11111111111111110000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000880000008800000011111111111111110000000000000000000000000000000088000000880000001111111111111111000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000088000000880000001111111111111111000000000000000000000000000000008800000088000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice270 : Choice := ⟨4,8,8,0x3300330033003300ff00ff00ff00ff000000000000000000ff00ff00ff00ff003300330033003300ff00ff00ff00ff000000000000000000ff00ff00ff00ff00330033003300330000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice276 : Choice := ⟨4,9,11,0x303030303030303000300030003000300000000000000000000000000000000000000000000000000000000000000000000000000000000c000c000c000c000030303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c0000303030303030303000300030003000300000000000000000000000000000000000000000000000000000000000000000000000000000000c000c000c000c000030303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice281 : Choice := ⟨5,5,6,0x333333330000333333333333000033333333000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc0000333333330000333333333333000033333333000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc0000333333330000333333333333000033333333000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc0000333333330000333333333333000033333333000000000000333300000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc0000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice287 : Choice := ⟨5,6,6,0x3333000033330000333300003333000000000000000000000000000000000000ffff000000000000ffff000000000000ffff000000000000ffff0000000000003333000033330000333300003333000000000000000000000000000000000000ffff000000000000ffff000000000000ffff000000000000ffff0000000000003333000033330000333300003333000000000000000000000000000000000000ffff000000000000ffff000000000000ffff000000000000ffff0000000000003333000033330000333300003333000000000000000000000000000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice301 : Choice := ⟨5,8,11,0x300030003000300030003000300030000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000000300030003000300030003000300030000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000030303030003000303030303000300030000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000030303030003000303030303000300030000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice312 : Choice := ⟨6,6,10,0x55550000555500005555000055550000550000005500000055000000550000005555000055550000555500005555000055000000550000005500000055000000555500005555000055550000555500005500000055000000550000005500000055550000555500005555000055550000550000005500000055000000550000005555000055550000555500005555000055000000550000005500000055000000555500005555000055550000555500005500000055000000550000005500000055550000555500005555000055550000550000005500000055000000550000005555000055550000555500005555000055000000550000005500000055000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice323 : Choice := ⟨6,9,9,0xff000000ff000000ff000000ff00000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff00000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff00000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff00000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice330 : Choice := ⟨7,7,8,0xffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000ffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000ffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000ffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice343 : Choice := ⟨7,11,11,0xf0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f0000f0f0f0f0f0f0f0f00000000000000000000000000000000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice347 : Choice := ⟨8,8,11,0xf000f000f000f000f000f000f000f00000000000000000000000000000000000f000f000f000f000f000f000f000f00000000000000000000000000000000000f000f000f000f000f000f000f000f00000000000000000000000000000000000f000f000f000f000f000f000f000f00000000000000000000000000000000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def choice357 : Choice := ⟨9,10,10,0x555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00,by decide,by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split3 : Cut := ⟨3,0x9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split6 : Cut := ⟨6,0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3d7,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split7 : Cut := ⟨7,0x818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split11 : Cut := ⟨11,0x88118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118811881188118f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split12 : Cut := ⟨12,0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff11f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split14 : Cut := ⟨14,0xc003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003d557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split15 : Cut := ⟨15,0x8001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split23 : Cut := ⟨23,0x80800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180800101808001018080010180ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split26 : Cut := ⟨26,0xcc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc000033cd050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split28 : Cut := ⟨28,0xf000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split29 : Cut := ⟨29,0xa0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005a0000005b3333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split30 : Cut := ⟨30,0xc0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003c0000003d5555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split31 : Cut := ⟨31,0x800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001800000018000000180000001ffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split39 : Cut := ⟨39,0x8080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080800101010180808080010101018080808001010101808080ff010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split47 : Cut := ⟨47,0x80008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000800000010001800080000001000180008000000100018000ffff0001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split48 : Cut := ⟨48,0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split55 : Cut := ⟨55,0x808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180800000000001018080000000000101808000000000010180ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split56 : Cut := ⟨56,0xff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split57 : Cut := ⟨57,0xaa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055aa00000000000055ab03030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split58 : Cut := ⟨58,0xcc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cc00000000000033cd05050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split59 : Cut := ⟨59,0x88000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118800000000000011880000000000001188000000000000118f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split60 : Cut := ⟨60,0xf00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff11111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split61 : Cut := ⟨61,0xa000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005a000000000000005b333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split62 : Cut := ⟨62,0xc000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003c000000000000003d555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split63 : Cut := ⟨63,0x8000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001800000000000000180000000000000018000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split96 : Cut := ⟨96,0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000100000001ffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split104 : Cut := ⟨104,0xff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff00000000000000000000ff00ffff00ff01000001010000010100ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split108 : Cut := ⟨108,0xf000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f0000000000000000000000f000ff000f1110000111100001111000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split110 : Cut := ⟨110,0xc000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000c000000000000000000000030003c000d555000055550000555500035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split112 : Cut := ⟨112,0xffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split113 : Cut := ⟨113,0xaaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaaa0000000000000000000000005555aaab0003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split114 : Cut := ⟨114,0xcccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccc0000000000000000000000003333cccd0005000500050005000500053337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split115 : Cut := ⟨115,0x888800000000000000000000000011118888000000000000000000000000111188880000000000000000000000001111888800000000000000000000000011118888000000000000000000000000111188880000000000000000000000001111888800000000000000000000000011118888000000000000000000000000111188880000000000000000000000001111888800000000000000000000000011118888000000000000000000000000111188880000000000000000000000001111888800000000000000000000000011118888000000000000000000000000111188880000000000000000000000001111888f000f000f000f000f000f000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split116 : Cut := ⟨116,0xf0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f00000000000000000000000000f0ff0f10011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split117 : Cut := ⟨117,0xa0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0a00000000000000000000000000505a0b30033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split118 : Cut := ⟨118,0xc0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0c00000000000000000000000000303c0d50055005500550055005500550357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split119 : Cut := ⟨119,0x80800000000000000000000000000101808000000000000000000000000001018080000000000000000000000000010180800000000000000000000000000101808000000000000000000000000001018080000000000000000000000000010180800000000000000000000000000101808000000000000000000000000001018080000000000000000000000000010180800000000000000000000000000101808000000000000000000000000001018080000000000000000000000000010180800000000000000000000000000101808000000000000000000000000001018080000000000000000000000000010180ff00ff00ff00ff00ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split120 : Cut := ⟨120,0xff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split121 : Cut := ⟨121,0xaa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055aa000000000000000000000000000055ab030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split122 : Cut := ⟨122,0xcc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cc000000000000000000000000000033cd050505050505050505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split123 : Cut := ⟨123,0x8800000000000000000000000000001188000000000000000000000000000011880000000000000000000000000000118800000000000000000000000000001188000000000000000000000000000011880000000000000000000000000000118800000000000000000000000000001188000000000000000000000000000011880000000000000000000000000000118800000000000000000000000000001188000000000000000000000000000011880000000000000000000000000000118800000000000000000000000000001188000000000000000000000000000011880000000000000000000000000000118f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split124 : Cut := ⟨124,0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split125 : Cut := ⟨125,0xa0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005a0000000000000000000000000000005b3333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split126 : Cut := ⟨126,0xc0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000003d5555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split127 : Cut := ⟨127,0x800000000000000000000000000000018000000000000000000000000000000180000000000000000000000000000001800000000000000000000000000000018000000000000000000000000000000180000000000000000000000000000001800000000000000000000000000000018000000000000000000000000000000180000000000000000000000000000001800000000000000000000000000000018000000000000000000000000000000180000000000000000000000000000001800000000000000000000000000000018000000000000000000000000000000180000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split176 : Cut := ⟨176,0xffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000000000000000000000000ffff000000000000ffffffff000000000000ffff000100010001000000000000ffff000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split184 : Cut := ⟨184,0xff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0000000000000000000000000000ff00000000000000ffff00000000000000ff0101010101010100000000000000ff01010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split185 : Cut := ⟨185,0xaa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000aa0000000000000000000000000000550000000000000055aa00000000000000ab0303030303030300000000000000550303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split186 : Cut := ⟨186,0xcc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cc0000000000000000000000000000330000000000000033cc00000000000000cd0505050505050500000000000000330505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split187 : Cut := ⟨187,0x880000000000000088000000000000000000000000000011000000000000001188000000000000008800000000000000000000000000001100000000000000118800000000000000880000000000000000000000000000110000000000000011880000000000000088000000000000000000000000000011000000000000001188000000000000008800000000000000000000000000001100000000000000118800000000000000880000000000000000000000000000110000000000000011880000000000000088000000000000000000000000000011000000000000001188000000000000008f0f0f0f0f0f0f0f00000000000000110f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split188 : Cut := ⟨188,0xf000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f000000000000000000000000000000f000000000000000ff000000000000000f111111111111111000000000000000f111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split189 : Cut := ⟨189,0xa000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000a00000000000000000000000000000050000000000000005a000000000000000b33333333333333300000000000000053333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split190 : Cut := ⟨190,0xc000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000c00000000000000000000000000000030000000000000003c000000000000000d55555555555555500000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split191 : Cut := ⟨191,0x80000000000000008000000000000000000000000000000100000000000000018000000000000000800000000000000000000000000000010000000000000001800000000000000080000000000000000000000000000001000000000000000180000000000000008000000000000000000000000000000100000000000000018000000000000000800000000000000000000000000000010000000000000001800000000000000080000000000000000000000000000001000000000000000180000000000000008000000000000000000000000000000100000000000000018000000000000000ffffffffffffffff0000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split192 : Cut := ⟨192,0xffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split224 : Cut := ⟨224,0xffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000010000000100000001000000010000000100000001ffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split228 : Cut := ⟨228,0xf0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f00000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f10000001100000011000000110000001100000011000000110f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split232 : Cut := ⟨232,0xff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ffff00ff0100000101000001010000010100000101000001010000010100ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split236 : Cut := ⟨236,0xf000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f000000000000000000000000000000000000000000000000000000f000ff000f111000011110000111100001111000011110000111100001111000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split238 : Cut := ⟨238,0xc000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000c00000000000000000000000000000000000000000000000000000030003c000d55500005555000055550000555500005555000055550000555500035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split240 : Cut := ⟨240,0xffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00010001000100010001000100010001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split241 : Cut := ⟨241,0xaaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000005555aaab000300030003000300030003000300030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split242 : Cut := ⟨242,0xcccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccc000000000000000000000000000000000000000000000000000000003333cccd000500050005000500050005000500050005000500050005000500053337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split243 : Cut := ⟨243,0x8888000000000000000000000000000000000000000000000000000000001111888800000000000000000000000000000000000000000000000000000000111188880000000000000000000000000000000000000000000000000000000011118888000000000000000000000000000000000000000000000000000000001111888800000000000000000000000000000000000000000000000000000000111188880000000000000000000000000000000000000000000000000000000011118888000000000000000000000000000000000000000000000000000000001111888f000f000f000f000f000f000f000f000f000f000f000f000f000f000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split244 : Cut := ⟨244,0xf0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000f0ff0f1001100110011001100110011001100110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split245 : Cut := ⟨245,0xa0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000505a0b3003300330033003300330033003300330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split246 : Cut := ⟨246,0xc0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0c0000000000000000000000000000000000000000000000000000000000303c0d5005500550055005500550055005500550055005500550055005500550357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split247 : Cut := ⟨247,0x808000000000000000000000000000000000000000000000000000000000010180800000000000000000000000000000000000000000000000000000000001018080000000000000000000000000000000000000000000000000000000000101808000000000000000000000000000000000000000000000000000000000010180800000000000000000000000000000000000000000000000000000000001018080000000000000000000000000000000000000000000000000000000000101808000000000000000000000000000000000000000000000000000000000010180ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split248 : Cut := ⟨248,0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split249 : Cut := ⟨249,0xaa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000055ab03030303030303030303030303030303030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split250 : Cut := ⟨250,0xcc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cc00000000000000000000000000000000000000000000000000000000000033cd05050505050505050505050505050505050505050505050505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split251 : Cut := ⟨251,0x88000000000000000000000000000000000000000000000000000000000000118800000000000000000000000000000000000000000000000000000000000011880000000000000000000000000000000000000000000000000000000000001188000000000000000000000000000000000000000000000000000000000000118800000000000000000000000000000000000000000000000000000000000011880000000000000000000000000000000000000000000000000000000000001188000000000000000000000000000000000000000000000000000000000000118f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split252 : Cut := ⟨252,0xf00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff11111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split253 : Cut := ⟨253,0xa000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000005b333333333333333333333333333333333333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split254 : Cut := ⟨254,0xc000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003d555555555555555555555555555555555555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split255 : Cut := ⟨255,0x8000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split263 : Cut := ⟨263,0x80808080808080808080808080808080808080808080808080808080808080800101010101010101010101010101010101010101010101010101010101010101808080808080808080808080808080808080808080808080808080808080808001010101010101010101010101010101010101010101010101010101010101018080808080808080808080808080808080808080808080808080808080808080010101010101010101010101010101010101010101010101010101010101010180808080808080808080808080808080808080808080808080808080808080ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split271 : Cut := ⟨271,0x800080008000800080008000800080008000800080008000800080008000800000010001000100010001000100010001000100010001000100010001000100018000800080008000800080008000800080008000800080008000800080008000000100010001000100010001000100010001000100010001000100010001000180008000800080008000800080008000800080008000800080008000800080000001000100010001000100010001000100010001000100010001000100010001800080008000800080008000800080008000800080008000800080008000ffff000100010001000100010001000100010001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split279 : Cut := ⟨279,0x8080000080800000808000008080000080800000808000008080000080800000000001010000010100000101000001010000010100000101000001010000010180800000808000008080000080800000808000008080000080800000808000000000010100000101000001010000010100000101000001010000010100000101808000008080000080800000808000008080000080800000808000008080000000000101000001010000010100000101000001010000010100000101000001018080000080800000808000008080000080800000808000008080000080ff00ff0000010100000101000001010000010100000101000001010000010100ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split287 : Cut := ⟨287,0x80000000800000008000000080000000800000008000000080000000800000000000000100000001000000010000000100000001000000010000000100000001800000008000000080000000800000008000000080000000800000008000000000000001000000010000000100000001000000010000000100000001000000018000000080000000800000008000000080000000800000008000000080000000000000010000000100000001000000010000000100000001000000010000000180000000800000008000000080000000800000008000000080000000ffffffff00000001000000010000000100000001000000010000000100000001ffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split295 : Cut := ⟨295,0x808080800000000080808080000000008080808000000000808080800000000000000000010101010000000001010101000000000101010100000000010101018080808000000000808080800000000080808080000000008080808000000000000000000101010100000000010101010000000001010101000000000101010180808080000000008080808000000000808080800000000080808080000000000000000001010101000000000101010100000000010101010000000001010101808080800000000080808080000000008080808000000000808080ff000000ff000000000101010100000000010101010000000001010101000000ff010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split303 : Cut := ⟨303,0x8000800000000000800080000000000080008000000000008000800000000000000000000001000100000000000100010000000000010001000000000001000180008000000000008000800000000000800080000000000080008000000000000000000000010001000000000001000100000000000100010000000000010001800080000000000080008000000000008000800000000000800080000000000000000000000100010000000000010001000000000001000100000000000100018000800000000000800080000000000080008000000000008000ffff0000ffff0000000000010001000000000001000100000000000100010000ffff0001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split311 : Cut := ⟨311,0x80800000000000008080000000000000808000000000000080800000000000000000000000000101000000000000010100000000000001010000000000000101808000000000000080800000000000008080000000000000808000000000000000000000000001010000000000000101000000000000010100000000000001018080000000000000808000000000000080800000000000008080000000000000000000000000010100000000000001010000000000000101000000000000010180800000000000008080000000000000808000000000000080ff00ff00ff00ff00000000000001010000000000000101000000000000010100ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split312 : Cut := ⟨312,0xff00000000000000ff00000000000000ff00000000000000ff0000000000000000000000000000ff00000000000000ff00000000000000ff00000000000000ffff00000000000000ff00000000000000ff00000000000000ff0000000000000000000000000000ff00000000000000ff00000000000000ff00000000000000ffff00000000000000ff00000000000000ff00000000000000ff0000000000000000000000000000ff00000000000000ff00000000000000ff00000000000000ffff00000000000000ff00000000000000ff00000000000000ff0101010101010100000000000000ff00000000000000ff00000000000000ff01010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split313 : Cut := ⟨313,0xaa00000000000000aa00000000000000aa00000000000000aa000000000000000000000000000055000000000000005500000000000000550000000000000055aa00000000000000aa00000000000000aa00000000000000aa000000000000000000000000000055000000000000005500000000000000550000000000000055aa00000000000000aa00000000000000aa00000000000000aa000000000000000000000000000055000000000000005500000000000000550000000000000055aa00000000000000aa00000000000000aa00000000000000ab030303030303030000000000000055000000000000005500000000000000550303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split314 : Cut := ⟨314,0xcc00000000000000cc00000000000000cc00000000000000cc000000000000000000000000000033000000000000003300000000000000330000000000000033cc00000000000000cc00000000000000cc00000000000000cc000000000000000000000000000033000000000000003300000000000000330000000000000033cc00000000000000cc00000000000000cc00000000000000cc000000000000000000000000000033000000000000003300000000000000330000000000000033cc00000000000000cc00000000000000cc00000000000000cd050505050505050000000000000033000000000000003300000000000000330505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split315 : Cut := ⟨315,0x8800000000000000880000000000000088000000000000008800000000000000000000000000001100000000000000110000000000000011000000000000001188000000000000008800000000000000880000000000000088000000000000000000000000000011000000000000001100000000000000110000000000000011880000000000000088000000000000008800000000000000880000000000000000000000000000110000000000000011000000000000001100000000000000118800000000000000880000000000000088000000000000008f0f0f0f0f0f0f0f0000000000000011000000000000001100000000000000110f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split316 : Cut := ⟨316,0xf000000000000000f000000000000000f000000000000000f000000000000000000000000000000f000000000000000f000000000000000f000000000000000ff000000000000000f000000000000000f000000000000000f000000000000000000000000000000f000000000000000f000000000000000f000000000000000ff000000000000000f000000000000000f000000000000000f000000000000000000000000000000f000000000000000f000000000000000f000000000000000ff000000000000000f000000000000000f000000000000000f111111111111111000000000000000f000000000000000f000000000000000f111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split317 : Cut := ⟨317,0xa000000000000000a000000000000000a000000000000000a0000000000000000000000000000005000000000000000500000000000000050000000000000005a000000000000000a000000000000000a000000000000000a0000000000000000000000000000005000000000000000500000000000000050000000000000005a000000000000000a000000000000000a000000000000000a0000000000000000000000000000005000000000000000500000000000000050000000000000005a000000000000000a000000000000000a000000000000000b3333333333333330000000000000005000000000000000500000000000000053333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split318 : Cut := ⟨318,0xc000000000000000c000000000000000c000000000000000c0000000000000000000000000000003000000000000000300000000000000030000000000000003c000000000000000c000000000000000c000000000000000c0000000000000000000000000000003000000000000000300000000000000030000000000000003c000000000000000c000000000000000c000000000000000c0000000000000000000000000000003000000000000000300000000000000030000000000000003c000000000000000c000000000000000c000000000000000d5555555555555550000000000000003000000000000000300000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split319 : Cut := ⟨319,0x800000000000000080000000000000008000000000000000800000000000000000000000000000010000000000000001000000000000000100000000000000018000000000000000800000000000000080000000000000008000000000000000000000000000000100000000000000010000000000000001000000000000000180000000000000008000000000000000800000000000000080000000000000000000000000000001000000000000000100000000000000010000000000000001800000000000000080000000000000008000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split364 : Cut := ⟨364,0xf000f000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000f000ff000f000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000f000ff000f000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000f000ff000f000000000000000000000000000f000f111000011110000111100001111000000000000000000000000000f000f000011110000111100001111000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split366 : Cut := ⟨366,0xc000c000000000000000000000000000c000c0000000000000000000000000000000000000000000000000000003000300000000000000000000000000030003c000c000000000000000000000000000c000c0000000000000000000000000000000000000000000000000000003000300000000000000000000000000030003c000c000000000000000000000000000c000c0000000000000000000000000000000000000000000000000000003000300000000000000000000000000030003c000c000000000000000000000000000c000d5550000555500005555000055550000000000000000000000000003000300005555000055550000555500035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split368 : Cut := ⟨368,0xffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff00010001000100010001000100010000000000000000000000000000ffff0001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split369 : Cut := ⟨369,0xaaaa0000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000555500000000000000000000000000005555aaaa0000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000555500000000000000000000000000005555aaaa0000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000555500000000000000000000000000005555aaaa0000000000000000000000000000aaab00030003000300030003000300030000000000000000000000000000555500030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split370 : Cut := ⟨370,0xcccc0000000000000000000000000000cccc00000000000000000000000000000000000000000000000000000000333300000000000000000000000000003333cccc0000000000000000000000000000cccc00000000000000000000000000000000000000000000000000000000333300000000000000000000000000003333cccc0000000000000000000000000000cccc00000000000000000000000000000000000000000000000000000000333300000000000000000000000000003333cccc0000000000000000000000000000cccd00050005000500050005000500050000000000000000000000000000333300050005000500050005000500053337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split371 : Cut := ⟨371,0x88880000000000000000000000000000888800000000000000000000000000000000000000000000000000000000111100000000000000000000000000001111888800000000000000000000000000008888000000000000000000000000000000000000000000000000000000001111000000000000000000000000000011118888000000000000000000000000000088880000000000000000000000000000000000000000000000000000000011110000000000000000000000000000111188880000000000000000000000000000888f000f000f000f000f000f000f000f00000000000000000000000000001111000f000f000f000f000f000f000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split372 : Cut := ⟨372,0xf0f00000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000f0ff0f00000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000f0ff0f00000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000f0ff0f00000000000000000000000000000f0f1001100110011001100110011001100000000000000000000000000000f0f00110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split373 : Cut := ⟨373,0xa0a00000000000000000000000000000a0a000000000000000000000000000000000000000000000000000000000050500000000000000000000000000000505a0a00000000000000000000000000000a0a000000000000000000000000000000000000000000000000000000000050500000000000000000000000000000505a0a00000000000000000000000000000a0a000000000000000000000000000000000000000000000000000000000050500000000000000000000000000000505a0a00000000000000000000000000000a0b300330033003300330033003300330000000000000000000000000000050500330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split374 : Cut := ⟨374,0xc0c00000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000030300000000000000000000000000000303c0c00000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000030300000000000000000000000000000303c0c00000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000030300000000000000000000000000000303c0c00000000000000000000000000000c0d500550055005500550055005500550000000000000000000000000000030300550055005500550055005500550357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split375 : Cut := ⟨375,0x8080000000000000000000000000000080800000000000000000000000000000000000000000000000000000000001010000000000000000000000000000010180800000000000000000000000000000808000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000101808000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000101000000000000000000000000000001018080000000000000000000000000000080ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000010100ff00ff00ff00ff00ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split376 : Cut := ⟨376,0xff000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000ffff000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000ffff000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000ffff000000000000000000000000000000ff010101010101010101010101010101000000000000000000000000000000ff010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split377 : Cut := ⟨377,0xaa000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000005500000000000000000000000000000055aa000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000005500000000000000000000000000000055aa000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000005500000000000000000000000000000055aa000000000000000000000000000000ab0303030303030303030303030303030000000000000000000000000000005503030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split378 : Cut := ⟨378,0xcc000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000033cc000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000033cc000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000033cc000000000000000000000000000000cd0505050505050505050505050505050000000000000000000000000000003305050505050505050505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split379 : Cut := ⟨379,0x880000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000118800000000000000000000000000000088000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000001188000000000000000000000000000000880000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000011880000000000000000000000000000008f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000110f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split380 : Cut := ⟨380,0xf0000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ff0000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ff0000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ff0000000000000000000000000000000f11111111111111111111111111111110000000000000000000000000000000f1111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split381 : Cut := ⟨381,0xa0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000005a0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000005a0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000005a0000000000000000000000000000000b33333333333333333333333333333330000000000000000000000000000000533333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split382 : Cut := ⟨382,0xc0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000003c0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000003c0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000003c0000000000000000000000000000000d55555555555555555555555555555550000000000000000000000000000000355555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split383 : Cut := ⟨383,0x80000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000018000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000180000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split384 : Cut := ⟨384,0xffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000100000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split432 : Cut := ⟨432,0xffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffffffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffffffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffffffff000000000000ffff0001000100010000000000000000000100010001000100000000000000000001000100010001000000000000ffff000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split436 : Cut := ⟨436,0xf0f0000000000000f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0000000000000f0ff0f0000000000000f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0000000000000f0ff0f0000000000000f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0000000000000f0ff0f0000000000000f0f100110011001100000000000000000011001100110011000000000000000000110011001100110000000000000f0f0011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split440 : Cut := ⟨440,0xff00000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ffff00000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ffff00000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ffff00000000000000ff01010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000ff01010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split441 : Cut := ⟨441,0xaa00000000000000aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000055aa00000000000000aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000055aa00000000000000aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000055aa00000000000000ab03030303030303000000000000000003030303030303030000000000000000030303030303030300000000000000550303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split442 : Cut := ⟨442,0xcc00000000000000cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330000000000000033cc00000000000000cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330000000000000033cc00000000000000cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330000000000000033cc00000000000000cd05050505050505000000000000000005050505050505050000000000000000050505050505050500000000000000330505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split443 : Cut := ⟨443,0x88000000000000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000011880000000000000088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000118800000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000001188000000000000008f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000110f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split444 : Cut := ⟨444,0xf000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000ff000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000ff000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000ff000000000000000f1111111111111110000000000000000111111111111111100000000000000001111111111111111000000000000000f111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split445 : Cut := ⟨445,0xa000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000005a000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000005a000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000005a000000000000000b333333333333333000000000000000033333333333333330000000000000000333333333333333300000000000000053333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split446 : Cut := ⟨446,0xc000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000003c000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000003c000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000003c000000000000000d555555555555555000000000000000055555555555555550000000000000000555555555555555500000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split447 : Cut := ⟨447,0x8000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000180000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000018000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split448 : Cut := ⟨448,0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split480 : Cut := ⟨480,0xffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001ffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split484 : Cut := ⟨484,0xf0f0f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0ff0f0f0f100000011000000110000001100000011000000110000001100000011000000110000001100000011000000110000001100000011000000110f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split488 : Cut := ⟨488,0xff00ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ffff00ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ffff00ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ffff00ff01000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split492 : Cut := ⟨492,0xf000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff000f1110000111100001111000011110000111100001111000011110000111100001111000011110000111100001111000011110000111100001111000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split496 : Cut := ⟨496,0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split497 : Cut := ⟨497,0xaaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555aaab0003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split498 : Cut := ⟨498,0xcccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333cccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333cccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003333cccd0005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500053337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split499 : Cut := ⟨499,0x888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011118888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111188880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111888f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split500 : Cut := ⟨500,0xf0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ff0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ff0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ff0f10011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split501 : Cut := ⟨501,0xa0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505a0b30033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split502 : Cut := ⟨502,0xc0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c0d50055005500550055005500550055005500550055005500550055005500550055005500550055005500550055005500550055005500550055005500550357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split503 : Cut := ⟨503,0x80800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001018080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010180ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff01ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split504 : Cut := ⟨504,0xff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split505 : Cut := ⟨505,0xaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055ab030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split506 : Cut := ⟨506,0xcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cd050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split507 : Cut := ⟨507,0x8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split508 : Cut := ⟨508,0xf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split509 : Cut := ⟨509,0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split510 : Cut := ⟨510,0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split511 : Cut := ⟨511,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split519 : Cut := ⟨519,0x8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080ff010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split624 : Cut := ⟨624,0xffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff00010001000100010001000100010000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split625 : Cut := ⟨625,0xaaaa0000000000000000000000000000aaaa0000000000000000000000000000aaaa0000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000005555000000000000000000000000000055550000000000000000000000000000555500000000000000000000000000005555aaaa0000000000000000000000000000aaaa0000000000000000000000000000aaaa0000000000000000000000000000aaab000300030003000300030003000300000000000000000000000000005555000000000000000000000000000055550000000000000000000000000000555500030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split628 : Cut := ⟨628,0xf0f00000000000000000000000000000f0f00000000000000000000000000000f0f00000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000f0f00000000000000000000000000000f0f00000000000000000000000000000f0ff0f00000000000000000000000000000f0f00000000000000000000000000000f0f00000000000000000000000000000f0f1001100110011001100110011001100000000000000000000000000000f0f00000000000000000000000000000f0f00000000000000000000000000000f0f00110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split629 : Cut := ⟨629,0xa0a00000000000000000000000000000a0a00000000000000000000000000000a0a00000000000000000000000000000a0a0000000000000000000000000000000000000000000000000000000000505000000000000000000000000000005050000000000000000000000000000050500000000000000000000000000000505a0a00000000000000000000000000000a0a00000000000000000000000000000a0a00000000000000000000000000000a0b3003300330033003300330033003300000000000000000000000000000505000000000000000000000000000005050000000000000000000000000000050500330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split632 : Cut := ⟨632,0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ffff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff010101010101010101010101010101000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split633 : Cut := ⟨633,0xaa000000000000000000000000000000aa000000000000000000000000000000aa000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000055000000000000000000000000000000550000000000000000000000000000005500000000000000000000000000000055aa000000000000000000000000000000aa000000000000000000000000000000aa000000000000000000000000000000ab03030303030303030303030303030300000000000000000000000000000055000000000000000000000000000000550000000000000000000000000000005503030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split636 : Cut := ⟨636,0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000ff0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f11111111111111111111111111111110000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f1111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split637 : Cut := ⟨637,0xa0000000000000000000000000000000a0000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000050000000000000000000000000000000500000000000000000000000000000005a0000000000000000000000000000000a0000000000000000000000000000000a0000000000000000000000000000000b333333333333333333333333333333300000000000000000000000000000005000000000000000000000000000000050000000000000000000000000000000533333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split704 : Cut := ⟨704,0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split752 : Cut := ⟨752,0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000ffff000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000ffff000100010001000100010001000100010001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split753 : Cut := ⟨753,0xaaaa000000000000000000000000000000000000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000000000000000000000000000000000000000aaab00030003000300030003000300030003000300030003000300030003000300000000000000000000000000000000000000000000000000000000000055550003000300030003000300030003000300030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split756 : Cut := ⟨756,0xf0f0000000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0ff0f0000000000000000000000000000000000000000000000000000000000000f0f10011001100110011001100110011001100110011001100110011001100110000000000000000000000000000000000000000000000000000000000000f0f0011001100110011001100110011001100110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split757 : Cut := ⟨757,0xa0a0000000000000000000000000000000000000000000000000000000000000a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005050000000000000000000000000000000000000000000000000000000000000505a0a0000000000000000000000000000000000000000000000000000000000000a0b300330033003300330033003300330033003300330033003300330033003300000000000000000000000000000000000000000000000000000000000005050033003300330033003300330033003300330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split760 : Cut := ⟨760,0xff00000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000ff0101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split761 : Cut := ⟨761,0xaa00000000000000000000000000000000000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000000000000000000000000000000000000000000000000000055aa00000000000000000000000000000000000000000000000000000000000000ab0303030303030303030303030303030303030303030303030303030303030300000000000000000000000000000000000000000000000000000000000000550303030303030303030303030303030303030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split764 : Cut := ⟨764,0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000f111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000f111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split765 : Cut := ⟨765,0xa000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000000b33333333333333333333333333333333333333333333333333333333333333300000000000000000000000000000000000000000000000000000000000000053333333333333333333333333333333333333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split768 : Cut := ⟨768,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split775 : Cut := ⟨775,0x808080808080808080808080808080808080808080808080808080808080808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010180808080808080808080808080808080808080808080808080808080808080ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split880 : Cut := ⟨880,0xffff0000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff0001000100010001000100010001000000000000000000000000000000000001000100010001000100010001000100000000000000000000000000000000000100010001000100010001000100010000000000000000000000000000ffff0001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split881 : Cut := ⟨881,0xaaaa0000000000000000000000000000aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000005555aaaa0000000000000000000000000000aaab0003000300030003000300030003000000000000000000000000000000000003000300030003000300030003000300000000000000000000000000000000000300030003000300030003000300030000000000000000000000000000555500030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split884 : Cut := ⟨884,0xf0f00000000000000000000000000000f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000f0ff0f00000000000000000000000000000f0f100110011001100110011001100110000000000000000000000000000000000110011001100110011001100110011000000000000000000000000000000000011001100110011001100110011001100000000000000000000000000000f0f00110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split885 : Cut := ⟨885,0xa0a00000000000000000000000000000a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050500000000000000000000000000000505a0a00000000000000000000000000000a0b30033003300330033003300330033000000000000000000000000000000000033003300330033003300330033003300000000000000000000000000000000003300330033003300330033003300330000000000000000000000000000050500330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split888 : Cut := ⟨888,0xff000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000ffff000000000000000000000000000000ff01010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000ff010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split889 : Cut := ⟨889,0xaa000000000000000000000000000000aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500000000000000000000000000000055aa000000000000000000000000000000ab030303030303030303030303030303000000000000000000000000000000000303030303030303030303030303030300000000000000000000000000000000030303030303030303030303030303030000000000000000000000000000005503030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split892 : Cut := ⟨892,0xf0000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ff0000000000000000000000000000000f1111111111111111111111111111111000000000000000000000000000000001111111111111111111111111111111100000000000000000000000000000000111111111111111111111111111111110000000000000000000000000000000f1111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split893 : Cut := ⟨893,0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000005a0000000000000000000000000000000b3333333333333333333333333333333000000000000000000000000000000003333333333333333333333333333333300000000000000000000000000000000333333333333333333333333333333330000000000000000000000000000000533333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split896 : Cut := ⟨896,0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split897 : Cut := ⟨897,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000355555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split952 : Cut := ⟨952,0xff00000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ffff00000000000000ff0101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000ff01010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split960 : Cut := ⟨960,0xffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1008 : Cut := ⟨1008,0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001ffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1009 : Cut := ⟨1009,0xaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555aaab000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300035557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1012 : Cut := ⟨1012,0xf0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ff0f1001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1013 : Cut := ⟨1013,0xa0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505a0b3003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330033003300330537,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1016 : Cut := ⟨1016,0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1017 : Cut := ⟨1017,0xaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055ab03030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1020 : Cut := ⟨1020,0xf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1021 : Cut := ⟨1021,0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1022 : Cut := ⟨1022,0xc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1023 : Cut := ⟨1023,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1031 : Cut := ⟨1031,0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080ff01010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1087 : Cut := ⟨1087,0x800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1148 : Cut := ⟨1148,0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f11111111111111111111111111111110000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f1111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1150 : Cut := ⟨1150,0xc0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000d55555555555555555555555555555550000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000355555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1151 : Cut := ⟨1151,0x80000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1212 : Cut := ⟨1212,0xf000000000000000f00000000000000000000000000000000000000000000000f000000000000000f00000000000000000000000000000000000000000000000f000000000000000f00000000000000000000000000000000000000000000000f000000000000000f1111111111111110000000000000000111111111111111100000000000000000000000000000000000000000000000f000000000000000f00000000000000000000000000000000000000000000000f000000000000000f00000000000000000000000000000000000000000000000f000000000000000f00000000000000001111111111111111000000000000000f111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1214 : Cut := ⟨1214,0xc000000000000000c00000000000000000000000000000000000000000000000c000000000000000c00000000000000000000000000000000000000000000000c000000000000000c00000000000000000000000000000000000000000000000c000000000000000d555555555555555000000000000000055555555555555550000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000300000000000000030000000000000000555555555555555500000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1272 : Cut := ⟨1272,0xff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff0101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1276 : Cut := ⟨1276,0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1278 : Cut := ⟨1278,0xc000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000d5555555555555555555555555555555555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000035555555555555555555555555555555555555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1279 : Cut := ⟨1279,0x800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1287 : Cut := ⟨1287,0x8080808080808080808080808080808080808080808080808080808080808080000000000000000000000000000000000000000000000000000000000000000080808080808080808080808080808080808080808080808080808080808080ff00000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1343 : Cut := ⟨1343,0x80000000000000008000000000000000800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000080000000000000008000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1528 : Cut := ⟨1528,0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1532 : Cut := ⟨1532,0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1536 : Cut := ⟨1536,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1543 : Cut := ⟨1543,0x808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1664 : Cut := ⟨1664,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1728 : Cut := ⟨1728,0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1729 : Cut := ⟨1729,0xaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaab000000000000000300000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000003000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000030000000000000003000000000000000300000000000000000000000000000000000000000000000055555555555555550000000000000003000000000000000300000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1732 : Cut := ⟨1732,0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f100000000000000110000000000000011000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000001100000000000000110000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000011000000000000001100000000000000110000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000011000000000000001100000000000000110f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1784 : Cut := ⟨1784,0xff00000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1788 : Cut := ⟨1788,0xf000000000000000000000000000000000000000000000000000000000000000f1111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000001111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000f111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1792 : Cut := ⟨1792,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1799 : Cut := ⟨1799,0x80808080808080808080808080808080808080808080808080808080808080ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff01010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1856 : Cut := ⟨1856,0xffffffffffffffff0000000000000000ffffffffffffffff00000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000ffffffffffffffff0000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1920 : Cut := ⟨1920,0xffffffffffffffffffffffffffffffff0000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001ffffffffffffffffffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1921 : Cut := ⟨1921,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000355555555555555555555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1984 : Cut := ⟨1984,0xffffffffffffffff000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001ffffffffffffffff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1985 : Cut := ⟨1985,0xaaaaaaaaaaaaaaab0000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000035555555555555557,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split1988 : Cut := ⟨1988,0xf0f0f0f0f0f0f0f10000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110000000000000011000000000000001100000000000000110f0f0f0f0f0f0f1f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split2040 : Cut := ⟨2040,0xff0101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101ff,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split2041 : Cut := ⟨2041,0xab030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030357,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split2044 : Cut := ⟨2044,0xf111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111f,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split2045 : Cut := ⟨2045,0xb3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333337,by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def split2046 : Cut := ⟨2046,0xd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557,by decide +kernel⟩

private def state937 : ℕ := 2^2048-1

private def state936 : ℕ := state937 &&& split1021.mask

private def state935 : ℕ := state936 &&& split509.mask

private def state934 : ℕ := state935 &&& split508.mask

private def state933 : ℕ := state934 &&& split504.mask

private def state932 : ℕ := state934 &&& split496.mask

private def state931 : ℕ := state934 &&& split440.mask

private def state930 : ℕ := state934 &&& split432.mask

private def state929 : ℕ := state935 &&& split504.mask

private def state928 : ℕ := state935 &&& split500.mask

private def state927 : ℕ := state935 &&& split496.mask

private def state926 : ℕ := state935 &&& split444.mask

private def state925 : ℕ := state935 &&& split440.mask

private def state924 : ℕ := state935 &&& split436.mask

private def state923 : ℕ := state935 &&& split432.mask

private def state922 : ℕ := state936 &&& split508.mask

private def state921 : ℕ := state922 &&& split504.mask

private def state920 : ℕ := state922 &&& split496.mask

private def state919 : ℕ := state922 &&& split440.mask

private def state918 : ℕ := state922 &&& split432.mask

private def state917 : ℕ := state936 &&& split505.mask

private def state916 : ℕ := state936 &&& split504.mask

private def state915 : ℕ := state936 &&& split445.mask

private def state914 : ℕ := state936 &&& split444.mask

private def state913 : ℕ := state936 &&& split441.mask

private def state912 : ℕ := state936 &&& split440.mask

private def state911 : ℕ := state936 &&& split381.mask

private def state910 : ℕ := state936 &&& split380.mask

private def state909 : ℕ := state936 &&& split377.mask

private def state908 : ℕ := state936 &&& split376.mask

private def state907 : ℕ := state936 &&& split317.mask

private def state906 : ℕ := state936 &&& split316.mask

private def state905 : ℕ := state936 &&& split313.mask

private def state904 : ℕ := state936 &&& split312.mask

private def state903 : ℕ := state936 &&& split253.mask

private def state902 : ℕ := state936 &&& split252.mask

private def state901 : ℕ := state936 &&& split249.mask

private def state900 : ℕ := state936 &&& split248.mask

private def state899 : ℕ := state900 &&& split252.mask

private def state898 : ℕ := state936 &&& split189.mask

private def state897 : ℕ := state936 &&& split188.mask

private def state896 : ℕ := state936 &&& split185.mask

private def state895 : ℕ := state936 &&& split184.mask

private def state894 : ℕ := state895 &&& split252.mask

private def state893 : ℕ := state895 &&& split188.mask

private def state892 : ℕ := state936 &&& split125.mask

private def state891 : ℕ := state936 &&& split124.mask

private def state890 : ℕ := state936 &&& split121.mask

private def state889 : ℕ := state936 &&& split120.mask

private def state888 : ℕ := state889 &&& split1016.mask

private def state887 : ℕ := state889 &&& split897.mask

private def state886 : ℕ := state889 &&& split896.mask

private def state885 : ℕ := state886 &&& split125.mask

private def state884 : ℕ := state886 &&& split124.mask

private def state883 : ℕ := state889 &&& split504.mask

private def state882 : ℕ := state936 &&& split61.mask

private def state881 : ℕ := state936 &&& split57.mask

private def state880 : ℕ := state936 &&& split56.mask

private def state879 : ℕ := state880 &&& split1020.mask

private def state878 : ℕ := state879 &&& split1016.mask

private def state877 : ℕ := state879 &&& split960.mask

private def state876 : ℕ := state879 &&& split896.mask

private def state875 : ℕ := state876 &&& split124.mask

private def state874 : ℕ := state876 &&& split60.mask

private def state873 : ℕ := state879 &&& split504.mask

private def state872 : ℕ := state879 &&& split448.mask

private def state871 : ℕ := state872 &&& split960.mask

private def state870 : ℕ := state880 &&& split1016.mask

private def state869 : ℕ := state880 &&& split764.mask

private def state868 : ℕ := state880 &&& split760.mask

private def state867 : ℕ := state880 &&& split508.mask

private def state866 : ℕ := state867 &&& split504.mask

private def state865 : ℕ := state867 &&& split248.mask

private def state864 : ℕ := state865 &&& split252.mask

private def state863 : ℕ := state880 &&& split504.mask

private def state862 : ℕ := state880 &&& split252.mask

private def state861 : ℕ := state880 &&& split248.mask

private def state860 : ℕ := state861 &&& split252.mask

private def state859 : ℕ := state937 &&& split1020.mask

private def state858 : ℕ := state859 &&& split508.mask

private def state857 : ℕ := state858 &&& split504.mask

private def state856 : ℕ := state858 &&& split496.mask

private def state855 : ℕ := state858 &&& split440.mask

private def state854 : ℕ := state858 &&& split432.mask

private def state853 : ℕ := state859 &&& split504.mask

private def state852 : ℕ := state859 &&& split444.mask

private def state851 : ℕ := state859 &&& split440.mask

private def state850 : ℕ := state859 &&& split380.mask

private def state849 : ℕ := state859 &&& split376.mask

private def state848 : ℕ := state859 &&& split316.mask

private def state847 : ℕ := state859 &&& split312.mask

private def state846 : ℕ := state859 &&& split252.mask

private def state845 : ℕ := state859 &&& split248.mask

private def state844 : ℕ := state845 &&& split252.mask

private def state843 : ℕ := state859 &&& split188.mask

private def state842 : ℕ := state859 &&& split184.mask

private def state841 : ℕ := state842 &&& split252.mask

private def state840 : ℕ := state842 &&& split188.mask

private def state839 : ℕ := state859 &&& split124.mask

private def state838 : ℕ := state859 &&& split120.mask

private def state837 : ℕ := state838 &&& split1016.mask

private def state836 : ℕ := state838 &&& split504.mask

private def state835 : ℕ := state937 &&& split1017.mask

private def state834 : ℕ := state835 &&& split2041.mask

private def state833 : ℕ := state835 &&& split6.mask

private def state832 : ℕ := state833 &&& split1023.mask

private def state831 : ℕ := state832 &&& split505.mask

private def state830 : ℕ := state832 &&& split504.mask

private def state829 : ℕ := state832 &&& split441.mask

private def state828 : ℕ := state832 &&& split440.mask

private def state827 : ℕ := state832 &&& split377.mask

private def state826 : ℕ := state832 &&& split376.mask

private def state825 : ℕ := state832 &&& split313.mask

private def state824 : ℕ := state832 &&& split312.mask

private def state823 : ℕ := state832 &&& split249.mask

private def state822 : ℕ := state832 &&& split248.mask

private def state821 : ℕ := state832 &&& split185.mask

private def state820 : ℕ := state832 &&& split184.mask

private def state819 : ℕ := state832 &&& split121.mask

private def state818 : ℕ := state832 &&& split120.mask

private def state817 : ℕ := state832 &&& split57.mask

private def state816 : ℕ := state832 &&& split56.mask

private def state815 : ℕ := state816 &&& split1016.mask

private def state814 : ℕ := state815 &&& split960.mask

private def state813 : ℕ := state815 &&& split896.mask

private def state812 : ℕ := state813 &&& split960.mask

private def state811 : ℕ := state816 &&& split760.mask

private def state810 : ℕ := state816 &&& split504.mask

private def state809 : ℕ := state816 &&& split248.mask

private def state808 : ℕ := state937 &&& split1016.mask

private def state807 : ℕ := state808 &&& split2041.mask

private def state806 : ℕ := state808 &&& split2040.mask

private def state805 : ℕ := state808 &&& split7.mask

private def state804 : ℕ := state805 &&& split1023.mask

private def state803 : ℕ := state804 &&& split504.mask

private def state802 : ℕ := state804 &&& split440.mask

private def state801 : ℕ := state804 &&& split376.mask

private def state800 : ℕ := state804 &&& split312.mask

private def state799 : ℕ := state804 &&& split248.mask

private def state798 : ℕ := state804 &&& split184.mask

private def state797 : ℕ := state804 &&& split120.mask

private def state796 : ℕ := state808 &&& split6.mask

private def state795 : ℕ := state796 &&& split1023.mask

private def state794 : ℕ := state795 &&& split504.mask

private def state793 : ℕ := state795 &&& split440.mask

private def state792 : ℕ := state795 &&& split376.mask

private def state791 : ℕ := state795 &&& split312.mask

private def state790 : ℕ := state795 &&& split248.mask

private def state789 : ℕ := state795 &&& split184.mask

private def state788 : ℕ := state795 &&& split120.mask

private def state787 : ℕ := state795 &&& split56.mask

private def state786 : ℕ := state787 &&& split960.mask

private def state785 : ℕ := state787 &&& split896.mask

private def state784 : ℕ := state785 &&& split960.mask

private def state783 : ℕ := state796 &&& split1022.mask

private def state782 : ℕ := state783 &&& split504.mask

private def state781 : ℕ := state783 &&& split440.mask

private def state780 : ℕ := state783 &&& split376.mask

private def state779 : ℕ := state783 &&& split312.mask

private def state778 : ℕ := state783 &&& split248.mask

private def state777 : ℕ := state783 &&& split184.mask

private def state776 : ℕ := state783 &&& split120.mask

private def state775 : ℕ := state783 &&& split56.mask

private def state774 : ℕ := state775 &&& split960.mask

private def state773 : ℕ := state775 &&& split896.mask

private def state772 : ℕ := state773 &&& split960.mask

private def state771 : ℕ := state937 &&& split1013.mask

private def state770 : ℕ := state937 &&& split1012.mask

private def state769 : ℕ := state937 &&& split1009.mask

private def state768 : ℕ := state937 &&& split1008.mask

private def state767 : ℕ := state937 &&& split893.mask

private def state766 : ℕ := state937 &&& split892.mask

private def state765 : ℕ := state937 &&& split889.mask

private def state764 : ℕ := state937 &&& split888.mask

private def state763 : ℕ := state937 &&& split885.mask

private def state762 : ℕ := state937 &&& split884.mask

private def state761 : ℕ := state937 &&& split881.mask

private def state760 : ℕ := state937 &&& split880.mask

private def state759 : ℕ := state937 &&& split765.mask

private def state758 : ℕ := state937 &&& split764.mask

private def state757 : ℕ := state937 &&& split761.mask

private def state756 : ℕ := state937 &&& split760.mask

private def state755 : ℕ := state937 &&& split757.mask

private def state754 : ℕ := state937 &&& split756.mask

private def state753 : ℕ := state937 &&& split753.mask

private def state752 : ℕ := state937 &&& split752.mask

private def state751 : ℕ := state937 &&& split637.mask

private def state750 : ℕ := state937 &&& split636.mask

private def state749 : ℕ := state937 &&& split633.mask

private def state748 : ℕ := state937 &&& split632.mask

private def state747 : ℕ := state937 &&& split629.mask

private def state746 : ℕ := state937 &&& split628.mask

private def state745 : ℕ := state937 &&& split625.mask

private def state744 : ℕ := state937 &&& split624.mask

private def state743 : ℕ := state937 &&& split511.mask

private def state742 : ℕ := state743 &&& split508.mask

private def state741 : ℕ := state742 &&& split504.mask

private def state740 : ℕ := state742 &&& split496.mask

private def state739 : ℕ := state742 &&& split440.mask

private def state738 : ℕ := state742 &&& split432.mask

private def state737 : ℕ := state743 &&& split504.mask

private def state736 : ℕ := state743 &&& split500.mask

private def state735 : ℕ := state743 &&& split496.mask

private def state734 : ℕ := state735 &&& split11.mask

private def state733 : ℕ := state743 &&& split492.mask

private def state732 : ℕ := state743 &&& split488.mask

private def state731 : ℕ := state743 &&& split484.mask

private def state730 : ℕ := state743 &&& split480.mask

private def state729 : ℕ := state730 &&& split30.mask

private def state728 : ℕ := state730 &&& split14.mask

private def state727 : ℕ := state728 &&& split510.mask

private def state726 : ℕ := state728 &&& split31.mask

private def state725 : ℕ := state743 &&& split319.mask

private def state724 : ℕ := state743 &&& split311.mask

private def state723 : ℕ := state743 &&& split303.mask

private def state722 : ℕ := state743 &&& split295.mask

private def state721 : ℕ := state743 &&& split287.mask

private def state720 : ℕ := state743 &&& split279.mask

private def state719 : ℕ := state743 &&& split271.mask

private def state718 : ℕ := state743 &&& split263.mask

private def state717 : ℕ := state743 &&& split252.mask

private def state716 : ℕ := state743 &&& split248.mask

private def state715 : ℕ := state716 &&& split504.mask

private def state714 : ℕ := state743 &&& split244.mask

private def state713 : ℕ := state743 &&& split236.mask

private def state712 : ℕ := state743 &&& split232.mask

private def state711 : ℕ := state712 &&& split254.mask

private def state710 : ℕ := state712 &&& split252.mask

private def state709 : ℕ := state712 &&& split250.mask

private def state708 : ℕ := state712 &&& split248.mask

private def state707 : ℕ := state708 &&& split504.mask

private def state706 : ℕ := state708 &&& split7.mask

private def state705 : ℕ := state743 &&& split228.mask

private def state704 : ℕ := state743 &&& split224.mask

private def state703 : ℕ := state704 &&& split255.mask

private def state702 : ℕ := state703 &&& split31.mask

private def state701 : ℕ := state703 &&& split30.mask

private def state700 : ℕ := state701 &&& split254.mask

private def state699 : ℕ := state703 &&& split15.mask

private def state698 : ℕ := state704 &&& split254.mask

private def state697 : ℕ := state698 &&& split255.mask

private def state696 : ℕ := state704 &&& split253.mask

private def state695 : ℕ := state704 &&& split252.mask

private def state694 : ℕ := state704 &&& split30.mask

private def state693 : ℕ := state694 &&& split510.mask

private def state692 : ℕ := state694 &&& split254.mask

private def state691 : ℕ := state704 &&& split29.mask

private def state690 : ℕ := state704 &&& split28.mask

private def state689 : ℕ := state690 &&& split31.mask

private def state688 : ℕ := state689 &&& split3.mask

private def state687 : ℕ := state688 &&& split480.mask

private def state686 : ℕ := state690 &&& split30.mask

private def state685 : ℕ := state686 &&& split510.mask

private def state684 : ℕ := state686 &&& split254.mask

private def state683 : ℕ := state704 &&& split14.mask

private def state682 : ℕ := state683 &&& split510.mask

private def state681 : ℕ := state682 &&& split496.mask

private def state680 : ℕ := state682 &&& split480.mask

private def state679 : ℕ := state683 &&& split255.mask

private def state678 : ℕ := state679 &&& split238.mask

private def state677 : ℕ := state683 &&& split254.mask

private def state676 : ℕ := state677 &&& split255.mask

private def state675 : ℕ := state683 &&& split31.mask

private def state674 : ℕ := state675 &&& split15.mask

private def state673 : ℕ := state743 &&& split63.mask

private def state672 : ℕ := state743 &&& split55.mask

private def state671 : ℕ := state743 &&& split47.mask

private def state670 : ℕ := state743 &&& split39.mask

private def state669 : ℕ := state743 &&& split31.mask

private def state668 : ℕ := state669 &&& split480.mask

private def state667 : ℕ := state669 &&& split224.mask

private def state666 : ℕ := state667 &&& split480.mask

private def state665 : ℕ := state743 &&& split23.mask

private def state664 : ℕ := state743 &&& split15.mask

private def state663 : ℕ := state664 &&& split496.mask

private def state662 : ℕ := state664 &&& split480.mask

private def state661 : ℕ := state662 &&& split31.mask

private def state660 : ℕ := state664 &&& split224.mask

private def state659 : ℕ := state660 &&& split496.mask

private def state658 : ℕ := state660 &&& split480.mask

private def state657 : ℕ := state658 &&& split31.mask

private def state656 : ℕ := state743 &&& split7.mask

private def state655 : ℕ := state656 &&& split504.mask

private def state654 : ℕ := state656 &&& split496.mask

private def state653 : ℕ := state654 &&& split15.mask

private def state652 : ℕ := state656 &&& split488.mask

private def state651 : ℕ := state656 &&& split480.mask

private def state650 : ℕ := state651 &&& split31.mask

private def state649 : ℕ := state651 &&& split15.mask

private def state648 : ℕ := state649 &&& split31.mask

private def state647 : ℕ := state656 &&& split248.mask

private def state646 : ℕ := state656 &&& split232.mask

private def state645 : ℕ := state656 &&& split224.mask

private def state644 : ℕ := state645 &&& split31.mask

private def state643 : ℕ := state644 &&& split480.mask

private def state642 : ℕ := state645 &&& split15.mask

private def state641 : ℕ := state642 &&& split496.mask

private def state640 : ℕ := state642 &&& split480.mask

private def state639 : ℕ := state640 &&& split31.mask

private def state638 : ℕ := state937 &&& split510.mask

private def state637 : ℕ := state638 &&& split508.mask

private def state636 : ℕ := state637 &&& split504.mask

private def state635 : ℕ := state637 &&& split496.mask

private def state634 : ℕ := state637 &&& split440.mask

private def state633 : ℕ := state637 &&& split432.mask

private def state632 : ℕ := state638 &&& split504.mask

private def state631 : ℕ := state638 &&& split500.mask

private def state630 : ℕ := state638 &&& split496.mask

private def state629 : ℕ := state638 &&& split492.mask

private def state628 : ℕ := state638 &&& split488.mask

private def state627 : ℕ := state638 &&& split484.mask

private def state626 : ℕ := state638 &&& split480.mask

private def state625 : ℕ := state638 &&& split252.mask

private def state624 : ℕ := state638 &&& split248.mask

private def state623 : ℕ := state624 &&& split504.mask

private def state622 : ℕ := state638 &&& split244.mask

private def state621 : ℕ := state638 &&& split236.mask

private def state620 : ℕ := state638 &&& split232.mask

private def state619 : ℕ := state620 &&& split508.mask

private def state618 : ℕ := state619 &&& split252.mask

private def state617 : ℕ := state620 &&& split504.mask

private def state616 : ℕ := state638 &&& split228.mask

private def state615 : ℕ := state638 &&& split224.mask

private def state614 : ℕ := state615 &&& split254.mask

private def state613 : ℕ := state615 &&& split252.mask

private def state612 : ℕ := state615 &&& split30.mask

private def state611 : ℕ := state615 &&& split28.mask

private def state610 : ℕ := state611 &&& split30.mask

private def state609 : ℕ := state615 &&& split14.mask

private def state608 : ℕ := state609 &&& split496.mask

private def state607 : ℕ := state609 &&& split480.mask

private def state606 : ℕ := state937 &&& split509.mask

private def state605 : ℕ := state606 &&& split508.mask

private def state604 : ℕ := state605 &&& split504.mask

private def state603 : ℕ := state605 &&& split496.mask

private def state602 : ℕ := state605 &&& split440.mask

private def state601 : ℕ := state605 &&& split432.mask

private def state600 : ℕ := state606 &&& split504.mask

private def state599 : ℕ := state606 &&& split500.mask

private def state598 : ℕ := state606 &&& split496.mask

private def state597 : ℕ := state606 &&& split444.mask

private def state596 : ℕ := state606 &&& split440.mask

private def state595 : ℕ := state606 &&& split436.mask

private def state594 : ℕ := state606 &&& split432.mask

private def state593 : ℕ := state937 &&& split508.mask

private def state592 : ℕ := state593 &&& split504.mask

private def state591 : ℕ := state593 &&& split496.mask

private def state590 : ℕ := state593 &&& split440.mask

private def state589 : ℕ := state593 &&& split432.mask

private def state588 : ℕ := state937 &&& split507.mask

private def state587 : ℕ := state937 &&& split506.mask

private def state586 : ℕ := state937 &&& split505.mask

private def state585 : ℕ := state937 &&& split504.mask

private def state584 : ℕ := state937 &&& split503.mask

private def state583 : ℕ := state937 &&& split502.mask

private def state582 : ℕ := state937 &&& split501.mask

private def state581 : ℕ := state937 &&& split500.mask

private def state580 : ℕ := state937 &&& split499.mask

private def state579 : ℕ := state937 &&& split498.mask

private def state578 : ℕ := state937 &&& split497.mask

private def state577 : ℕ := state937 &&& split496.mask

private def state576 : ℕ := state577 &&& split240.mask

private def state575 : ℕ := state577 &&& split176.mask

private def state574 : ℕ := state577 &&& split112.mask

private def state573 : ℕ := state574 &&& split384.mask

private def state572 : ℕ := state573 &&& split510.mask

private def state571 : ℕ := state573 &&& split509.mask

private def state570 : ℕ := state573 &&& split508.mask

private def state569 : ℕ := state573 &&& split507.mask

private def state568 : ℕ := state573 &&& split506.mask

private def state567 : ℕ := state573 &&& split505.mask

private def state566 : ℕ := state573 &&& split504.mask

private def state565 : ℕ := state577 &&& split48.mask

private def state564 : ℕ := state565 &&& split448.mask

private def state563 : ℕ := state564 &&& split511.mask

private def state562 : ℕ := state563 &&& split15.mask

private def state561 : ℕ := state563 &&& split11.mask

private def state560 : ℕ := state564 &&& split510.mask

private def state559 : ℕ := state564 &&& split509.mask

private def state558 : ℕ := state564 &&& split508.mask

private def state557 : ℕ := state564 &&& split507.mask

private def state556 : ℕ := state564 &&& split506.mask

private def state555 : ℕ := state564 &&& split505.mask

private def state554 : ℕ := state564 &&& split504.mask

private def state553 : ℕ := state565 &&& split384.mask

private def state552 : ℕ := state553 &&& split511.mask

private def state551 : ℕ := state552 &&& split15.mask

private def state550 : ℕ := state552 &&& split11.mask

private def state549 : ℕ := state553 &&& split510.mask

private def state548 : ℕ := state553 &&& split509.mask

private def state547 : ℕ := state553 &&& split508.mask

private def state546 : ℕ := state553 &&& split507.mask

private def state545 : ℕ := state553 &&& split506.mask

private def state544 : ℕ := state553 &&& split505.mask

private def state543 : ℕ := state553 &&& split504.mask

private def state542 : ℕ := state937 &&& split447.mask

private def state541 : ℕ := state937 &&& split446.mask

private def state540 : ℕ := state937 &&& split445.mask

private def state539 : ℕ := state937 &&& split444.mask

private def state538 : ℕ := state937 &&& split443.mask

private def state537 : ℕ := state937 &&& split442.mask

private def state536 : ℕ := state937 &&& split441.mask

private def state535 : ℕ := state937 &&& split440.mask

private def state534 : ℕ := state937 &&& split383.mask

private def state533 : ℕ := state534 &&& split382.mask

private def state532 : ℕ := state534 &&& split380.mask

private def state531 : ℕ := state534 &&& split366.mask

private def state530 : ℕ := state534 &&& split364.mask

private def state529 : ℕ := state534 &&& split126.mask

private def state528 : ℕ := state534 &&& split124.mask

private def state527 : ℕ := state534 &&& split110.mask

private def state526 : ℕ := state534 &&& split108.mask

private def state525 : ℕ := state937 &&& split382.mask

private def state524 : ℕ := state937 &&& split381.mask

private def state523 : ℕ := state937 &&& split380.mask

private def state522 : ℕ := state937 &&& split379.mask

private def state521 : ℕ := state937 &&& split378.mask

private def state520 : ℕ := state937 &&& split377.mask

private def state519 : ℕ := state937 &&& split376.mask

private def state518 : ℕ := state937 &&& split375.mask

private def state517 : ℕ := state937 &&& split374.mask

private def state516 : ℕ := state937 &&& split373.mask

private def state515 : ℕ := state937 &&& split372.mask

private def state514 : ℕ := state937 &&& split371.mask

private def state513 : ℕ := state937 &&& split370.mask

private def state512 : ℕ := state937 &&& split369.mask

private def state511 : ℕ := state937 &&& split368.mask

private def state510 : ℕ := state937 &&& split319.mask

private def state509 : ℕ := state937 &&& split318.mask

private def state508 : ℕ := state937 &&& split317.mask

private def state507 : ℕ := state937 &&& split316.mask

private def state506 : ℕ := state937 &&& split315.mask

private def state505 : ℕ := state937 &&& split314.mask

private def state504 : ℕ := state937 &&& split313.mask

private def state503 : ℕ := state937 &&& split312.mask

private def state502 : ℕ := state937 &&& split255.mask

private def state501 : ℕ := state502 &&& split252.mask

private def state500 : ℕ := state502 &&& split248.mask

private def state499 : ℕ := state502 &&& split244.mask

private def state498 : ℕ := state502 &&& split236.mask

private def state497 : ℕ := state502 &&& split232.mask

private def state496 : ℕ := state502 &&& split228.mask

private def state495 : ℕ := state502 &&& split224.mask

private def state494 : ℕ := state495 &&& split31.mask

private def state493 : ℕ := state495 &&& split30.mask

private def state492 : ℕ := state493 &&& split254.mask

private def state491 : ℕ := state495 &&& split15.mask

private def state490 : ℕ := state495 &&& split14.mask

private def state489 : ℕ := state490 &&& split254.mask

private def state488 : ℕ := state490 &&& split238.mask

private def state487 : ℕ := state502 &&& split63.mask

private def state486 : ℕ := state502 &&& split55.mask

private def state485 : ℕ := state502 &&& split47.mask

private def state484 : ℕ := state502 &&& split39.mask

private def state483 : ℕ := state502 &&& split31.mask

private def state482 : ℕ := state502 &&& split23.mask

private def state481 : ℕ := state502 &&& split15.mask

private def state480 : ℕ := state502 &&& split7.mask

private def state479 : ℕ := state480 &&& split248.mask

private def state478 : ℕ := state480 &&& split240.mask

private def state477 : ℕ := state480 &&& split232.mask

private def state476 : ℕ := state480 &&& split224.mask

private def state475 : ℕ := state476 &&& split248.mask

private def state474 : ℕ := state476 &&& split232.mask

private def state473 : ℕ := state937 &&& split254.mask

private def state472 : ℕ := state473 &&& split1792.mask

private def state471 : ℕ := state472 &&& split2046.mask

private def state470 : ℕ := state471 &&& split252.mask

private def state469 : ℕ := state471 &&& split248.mask

private def state468 : ℕ := state471 &&& split244.mask

private def state467 : ℕ := state471 &&& split240.mask

private def state466 : ℕ := state471 &&& split236.mask

private def state465 : ℕ := state471 &&& split232.mask

private def state464 : ℕ := state471 &&& split228.mask

private def state463 : ℕ := state471 &&& split224.mask

private def state462 : ℕ := state463 &&& split30.mask

private def state461 : ℕ := state463 &&& split26.mask

private def state460 : ℕ := state473 &&& split1279.mask

private def state459 : ℕ := state473 &&& split768.mask

private def state458 : ℕ := state459 &&& split2046.mask

private def state457 : ℕ := state458 &&& split252.mask

private def state456 : ℕ := state458 &&& split248.mask

private def state455 : ℕ := state458 &&& split244.mask

private def state454 : ℕ := state458 &&& split240.mask

private def state453 : ℕ := state458 &&& split236.mask

private def state452 : ℕ := state458 &&& split232.mask

private def state451 : ℕ := state458 &&& split228.mask

private def state450 : ℕ := state458 &&& split224.mask

private def state449 : ℕ := state450 &&& split30.mask

private def state448 : ℕ := state450 &&& split26.mask

private def state447 : ℕ := state459 &&& split1022.mask

private def state446 : ℕ := state447 &&& split252.mask

private def state445 : ℕ := state447 &&& split248.mask

private def state444 : ℕ := state447 &&& split244.mask

private def state443 : ℕ := state447 &&& split240.mask

private def state442 : ℕ := state447 &&& split236.mask

private def state441 : ℕ := state447 &&& split232.mask

private def state440 : ℕ := state447 &&& split228.mask

private def state439 : ℕ := state447 &&& split224.mask

private def state438 : ℕ := state439 &&& split30.mask

private def state437 : ℕ := state439 &&& split26.mask

private def state436 : ℕ := state473 &&& split255.mask

private def state435 : ℕ := state937 &&& split253.mask

private def state434 : ℕ := state937 &&& split252.mask

private def state433 : ℕ := state937 &&& split251.mask

private def state432 : ℕ := state937 &&& split250.mask

private def state431 : ℕ := state937 &&& split249.mask

private def state430 : ℕ := state937 &&& split248.mask

private def state429 : ℕ := state430 &&& split1278.mask

private def state428 : ℕ := state430 &&& split1276.mask

private def state427 : ℕ := state430 &&& split254.mask

private def state426 : ℕ := state430 &&& split252.mask

private def state425 : ℕ := state937 &&& split247.mask

private def state424 : ℕ := state937 &&& split246.mask

private def state423 : ℕ := state937 &&& split245.mask

private def state422 : ℕ := state937 &&& split244.mask

private def state421 : ℕ := state937 &&& split243.mask

private def state420 : ℕ := state937 &&& split242.mask

private def state419 : ℕ := state937 &&& split241.mask

private def state418 : ℕ := state937 &&& split240.mask

private def state417 : ℕ := state418 &&& split511.mask

private def state416 : ℕ := state417 &&& split504.mask

private def state415 : ℕ := state417 &&& split496.mask

private def state414 : ℕ := state417 &&& split15.mask

private def state413 : ℕ := state417 &&& split14.mask

private def state412 : ℕ := state413 &&& split510.mask

private def state411 : ℕ := state412 &&& split496.mask

private def state410 : ℕ := state413 &&& split254.mask

private def state409 : ℕ := state417 &&& split7.mask

private def state408 : ℕ := state409 &&& split15.mask

private def state407 : ℕ := state418 &&& split510.mask

private def state406 : ℕ := state407 &&& split254.mask

private def state405 : ℕ := state407 &&& split252.mask

private def state404 : ℕ := state407 &&& split14.mask

private def state403 : ℕ := state404 &&& split496.mask

private def state402 : ℕ := state418 &&& split509.mask

private def state401 : ℕ := state402 &&& split508.mask

private def state400 : ℕ := state401 &&& split252.mask

private def state399 : ℕ := state402 &&& split252.mask

private def state398 : ℕ := state418 &&& split508.mask

private def state397 : ℕ := state398 &&& split252.mask

private def state396 : ℕ := state418 &&& split507.mask

private def state395 : ℕ := state418 &&& split506.mask

private def state394 : ℕ := state418 &&& split505.mask

private def state393 : ℕ := state418 &&& split504.mask

private def state392 : ℕ := state418 &&& split255.mask

private def state391 : ℕ := state418 &&& split254.mask

private def state390 : ℕ := state418 &&& split253.mask

private def state389 : ℕ := state418 &&& split252.mask

private def state388 : ℕ := state418 &&& split251.mask

private def state387 : ℕ := state418 &&& split250.mask

private def state386 : ℕ := state418 &&& split249.mask

private def state385 : ℕ := state418 &&& split248.mask

private def state384 : ℕ := state385 &&& split1278.mask

private def state383 : ℕ := state385 &&& split1276.mask

private def state382 : ℕ := state385 &&& split254.mask

private def state381 : ℕ := state385 &&& split252.mask

private def state380 : ℕ := state937 &&& split191.mask

private def state379 : ℕ := state937 &&& split190.mask

private def state378 : ℕ := state937 &&& split189.mask

private def state377 : ℕ := state937 &&& split188.mask

private def state376 : ℕ := state937 &&& split187.mask

private def state375 : ℕ := state937 &&& split186.mask

private def state374 : ℕ := state937 &&& split185.mask

private def state373 : ℕ := state937 &&& split184.mask

private def state372 : ℕ := state373 &&& split1278.mask

private def state371 : ℕ := state373 &&& split1276.mask

private def state370 : ℕ := state373 &&& split1214.mask

private def state369 : ℕ := state373 &&& split1212.mask

private def state368 : ℕ := state373 &&& split254.mask

private def state367 : ℕ := state373 &&& split252.mask

private def state366 : ℕ := state373 &&& split190.mask

private def state365 : ℕ := state373 &&& split188.mask

private def state364 : ℕ := state937 &&& split127.mask

private def state363 : ℕ := state364 &&& split126.mask

private def state362 : ℕ := state364 &&& split124.mask

private def state361 : ℕ := state364 &&& split110.mask

private def state360 : ℕ := state364 &&& split108.mask

private def state359 : ℕ := state937 &&& split126.mask

private def state358 : ℕ := state937 &&& split125.mask

private def state357 : ℕ := state937 &&& split124.mask

private def state356 : ℕ := state357 &&& split120.mask

private def state355 : ℕ := state357 &&& split104.mask

private def state354 : ℕ := state357 &&& split96.mask

private def state353 : ℕ := state354 &&& split28.mask

private def state352 : ℕ := state353 &&& split1021.mask

private def state351 : ℕ := state353 &&& split1020.mask

private def state350 : ℕ := state353 &&& split765.mask

private def state349 : ℕ := state353 &&& split764.mask

private def state348 : ℕ := state353 &&& split509.mask

private def state347 : ℕ := state353 &&& split508.mask

private def state346 : ℕ := state353 &&& split253.mask

private def state345 : ℕ := state353 &&& split252.mask

private def state344 : ℕ := state354 &&& split12.mask

private def state343 : ℕ := state344 &&& split1021.mask

private def state342 : ℕ := state344 &&& split1020.mask

private def state341 : ℕ := state344 &&& split765.mask

private def state340 : ℕ := state344 &&& split764.mask

private def state339 : ℕ := state344 &&& split509.mask

private def state338 : ℕ := state344 &&& split508.mask

private def state337 : ℕ := state344 &&& split253.mask

private def state336 : ℕ := state344 &&& split252.mask

private def state335 : ℕ := state937 &&& split123.mask

private def state334 : ℕ := state937 &&& split122.mask

private def state333 : ℕ := state937 &&& split121.mask

private def state332 : ℕ := state937 &&& split120.mask

private def state331 : ℕ := state332 &&& split2040.mask

private def state330 : ℕ := state332 &&& split1921.mask

private def state329 : ℕ := state332 &&& split1920.mask

private def state328 : ℕ := state332 &&& split1543.mask

private def state327 : ℕ := state332 &&& split1528.mask

private def state326 : ℕ := state332 &&& split1151.mask

private def state325 : ℕ := state332 &&& split1150.mask

private def state324 : ℕ := state332 &&& split1031.mask

private def state323 : ℕ := state332 &&& split1016.mask

private def state322 : ℕ := state332 &&& split897.mask

private def state321 : ℕ := state332 &&& split896.mask

private def state320 : ℕ := state321 &&& split2044.mask

private def state319 : ℕ := state320 &&& split1148.mask

private def state318 : ℕ := state320 &&& split124.mask

private def state317 : ℕ := state321 &&& split2040.mask

private def state316 : ℕ := state321 &&& split1020.mask

private def state315 : ℕ := state316 &&& split124.mask

private def state314 : ℕ := state321 &&& split1016.mask

private def state313 : ℕ := state332 &&& split519.mask

private def state312 : ℕ := state332 &&& split504.mask

private def state311 : ℕ := state332 &&& split127.mask

private def state310 : ℕ := state332 &&& split126.mask

private def state309 : ℕ := state332 &&& split7.mask

private def state308 : ℕ := state309 &&& split1920.mask

private def state307 : ℕ := state309 &&& split1151.mask

private def state306 : ℕ := state309 &&& split896.mask

private def state305 : ℕ := state306 &&& split2040.mask

private def state304 : ℕ := state306 &&& split1016.mask

private def state303 : ℕ := state309 &&& split127.mask

private def state302 : ℕ := state937 &&& split119.mask

private def state301 : ℕ := state937 &&& split118.mask

private def state300 : ℕ := state937 &&& split117.mask

private def state299 : ℕ := state937 &&& split116.mask

private def state298 : ℕ := state937 &&& split115.mask

private def state297 : ℕ := state937 &&& split114.mask

private def state296 : ℕ := state937 &&& split113.mask

private def state295 : ℕ := state937 &&& split112.mask

private def state294 : ℕ := state295 &&& split511.mask

private def state293 : ℕ := state294 &&& split504.mask

private def state292 : ℕ := state294 &&& split496.mask

private def state291 : ℕ := state292 &&& split384.mask

private def state290 : ℕ := state291 &&& split15.mask

private def state289 : ℕ := state291 &&& split11.mask

private def state288 : ℕ := state294 &&& split127.mask

private def state287 : ℕ := state294 &&& split126.mask

private def state286 : ℕ := state294 &&& split119.mask

private def state285 : ℕ := state294 &&& split15.mask

private def state284 : ℕ := state285 &&& split496.mask

private def state283 : ℕ := state285 &&& split240.mask

private def state282 : ℕ := state294 &&& split14.mask

private def state281 : ℕ := state282 &&& split496.mask

private def state280 : ℕ := state281 &&& split510.mask

private def state279 : ℕ := state282 &&& split240.mask

private def state278 : ℕ := state279 &&& split510.mask

private def state277 : ℕ := state278 &&& split496.mask

private def state276 : ℕ := state279 &&& split254.mask

private def state275 : ℕ := state294 &&& split7.mask

private def state274 : ℕ := state275 &&& split127.mask

private def state273 : ℕ := state275 &&& split15.mask

private def state272 : ℕ := state273 &&& split496.mask

private def state271 : ℕ := state273 &&& split240.mask

private def state270 : ℕ := state295 &&& split510.mask

private def state269 : ℕ := state270 &&& split504.mask

private def state268 : ℕ := state270 &&& split496.mask

private def state267 : ℕ := state270 &&& split126.mask

private def state266 : ℕ := state270 &&& split14.mask

private def state265 : ℕ := state266 &&& split496.mask

private def state264 : ℕ := state266 &&& split240.mask

private def state263 : ℕ := state264 &&& split496.mask

private def state262 : ℕ := state295 &&& split509.mask

private def state261 : ℕ := state262 &&& split504.mask

private def state260 : ℕ := state262 &&& split496.mask

private def state259 : ℕ := state295 &&& split508.mask

private def state258 : ℕ := state259 &&& split504.mask

private def state257 : ℕ := state259 &&& split496.mask

private def state256 : ℕ := state295 &&& split507.mask

private def state255 : ℕ := state295 &&& split506.mask

private def state254 : ℕ := state295 &&& split505.mask

private def state253 : ℕ := state295 &&& split504.mask

private def state252 : ℕ := state295 &&& split383.mask

private def state251 : ℕ := state295 &&& split382.mask

private def state250 : ℕ := state295 &&& split381.mask

private def state249 : ℕ := state295 &&& split380.mask

private def state248 : ℕ := state295 &&& split379.mask

private def state247 : ℕ := state295 &&& split378.mask

private def state246 : ℕ := state295 &&& split377.mask

private def state245 : ℕ := state295 &&& split376.mask

private def state244 : ℕ := state295 &&& split255.mask

private def state243 : ℕ := state244 &&& split252.mask

private def state242 : ℕ := state244 &&& split248.mask

private def state241 : ℕ := state244 &&& split244.mask

private def state240 : ℕ := state244 &&& split240.mask

private def state239 : ℕ := state295 &&& split254.mask

private def state238 : ℕ := state239 &&& split240.mask

private def state237 : ℕ := state295 &&& split253.mask

private def state236 : ℕ := state295 &&& split252.mask

private def state235 : ℕ := state295 &&& split251.mask

private def state234 : ℕ := state295 &&& split250.mask

private def state233 : ℕ := state295 &&& split249.mask

private def state232 : ℕ := state295 &&& split248.mask

private def state231 : ℕ := state232 &&& split1278.mask

private def state230 : ℕ := state232 &&& split1276.mask

private def state229 : ℕ := state232 &&& split254.mask

private def state228 : ℕ := state232 &&& split252.mask

private def state227 : ℕ := state295 &&& split127.mask

private def state226 : ℕ := state295 &&& split126.mask

private def state225 : ℕ := state295 &&& split125.mask

private def state224 : ℕ := state295 &&& split124.mask

private def state223 : ℕ := state224 &&& split12.mask

private def state222 : ℕ := state223 &&& split1021.mask

private def state221 : ℕ := state223 &&& split1020.mask

private def state220 : ℕ := state223 &&& split765.mask

private def state219 : ℕ := state223 &&& split764.mask

private def state218 : ℕ := state223 &&& split509.mask

private def state217 : ℕ := state223 &&& split508.mask

private def state216 : ℕ := state223 &&& split253.mask

private def state215 : ℕ := state223 &&& split252.mask

private def state214 : ℕ := state295 &&& split123.mask

private def state213 : ℕ := state295 &&& split122.mask

private def state212 : ℕ := state295 &&& split121.mask

private def state211 : ℕ := state295 &&& split120.mask

private def state210 : ℕ := state211 &&& split2040.mask

private def state209 : ℕ := state211 &&& split1921.mask

private def state208 : ℕ := state211 &&& split1920.mask

private def state207 : ℕ := state211 &&& split1543.mask

private def state206 : ℕ := state211 &&& split1528.mask

private def state205 : ℕ := state211 &&& split1151.mask

private def state204 : ℕ := state211 &&& split1150.mask

private def state203 : ℕ := state211 &&& split1031.mask

private def state202 : ℕ := state211 &&& split1016.mask

private def state201 : ℕ := state211 &&& split897.mask

private def state200 : ℕ := state211 &&& split896.mask

private def state199 : ℕ := state200 &&& split2044.mask

private def state198 : ℕ := state199 &&& split1148.mask

private def state197 : ℕ := state199 &&& split124.mask

private def state196 : ℕ := state200 &&& split2040.mask

private def state195 : ℕ := state200 &&& split1020.mask

private def state194 : ℕ := state195 &&& split124.mask

private def state193 : ℕ := state200 &&& split1016.mask

private def state192 : ℕ := state211 &&& split519.mask

private def state191 : ℕ := state211 &&& split504.mask

private def state190 : ℕ := state211 &&& split127.mask

private def state189 : ℕ := state211 &&& split126.mask

private def state188 : ℕ := state211 &&& split7.mask

private def state187 : ℕ := state188 &&& split1920.mask

private def state186 : ℕ := state188 &&& split1151.mask

private def state185 : ℕ := state188 &&& split896.mask

private def state184 : ℕ := state185 &&& split2040.mask

private def state183 : ℕ := state185 &&& split1016.mask

private def state182 : ℕ := state188 &&& split127.mask

private def state181 : ℕ := state937 &&& split63.mask

private def state180 : ℕ := state937 &&& split62.mask

private def state179 : ℕ := state180 &&& split1984.mask

private def state178 : ℕ := state180 &&& split1728.mask

private def state177 : ℕ := state180 &&& split319.mask

private def state176 : ℕ := state180 &&& split63.mask

private def state175 : ℕ := state937 &&& split61.mask

private def state174 : ℕ := state937 &&& split60.mask

private def state173 : ℕ := state174 &&& split1985.mask

private def state172 : ℕ := state174 &&& split1984.mask

private def state171 : ℕ := state174 &&& split1729.mask

private def state170 : ℕ := state174 &&& split1728.mask

private def state169 : ℕ := state174 &&& split1021.mask

private def state168 : ℕ := state174 &&& split1020.mask

private def state167 : ℕ := state174 &&& split765.mask

private def state166 : ℕ := state174 &&& split764.mask

private def state165 : ℕ := state174 &&& split509.mask

private def state164 : ℕ := state174 &&& split508.mask

private def state163 : ℕ := state174 &&& split319.mask

private def state162 : ℕ := state174 &&& split318.mask

private def state161 : ℕ := state174 &&& split253.mask

private def state160 : ℕ := state174 &&& split252.mask

private def state159 : ℕ := state174 &&& split63.mask

private def state158 : ℕ := state174 &&& split62.mask

private def state157 : ℕ := state158 &&& split1984.mask

private def state156 : ℕ := state158 &&& split1728.mask

private def state155 : ℕ := state158 &&& split319.mask

private def state154 : ℕ := state158 &&& split63.mask

private def state153 : ℕ := state937 &&& split59.mask

private def state152 : ℕ := state937 &&& split58.mask

private def state151 : ℕ := state152 &&& split1988.mask

private def state150 : ℕ := state152 &&& split1984.mask

private def state149 : ℕ := state152 &&& split1732.mask

private def state148 : ℕ := state152 &&& split1728.mask

private def state147 : ℕ := state152 &&& split319.mask

private def state146 : ℕ := state152 &&& split315.mask

private def state145 : ℕ := state152 &&& split63.mask

private def state144 : ℕ := state152 &&& split59.mask

private def state143 : ℕ := state937 &&& split57.mask

private def state142 : ℕ := state937 &&& split56.mask

private def state141 : ℕ := state142 &&& split2044.mask

private def state140 : ℕ := state141 &&& split1920.mask

private def state139 : ℕ := state140 &&& split124.mask

private def state138 : ℕ := state141 &&& split1856.mask

private def state137 : ℕ := state141 &&& split1792.mask

private def state136 : ℕ := state137 &&& split1984.mask

private def state135 : ℕ := state136 &&& split60.mask

private def state134 : ℕ := state137 &&& split1920.mask

private def state133 : ℕ := state134 &&& split124.mask

private def state132 : ℕ := state134 &&& split60.mask

private def state131 : ℕ := state132 &&& split1984.mask

private def state130 : ℕ := state141 &&& split896.mask

private def state129 : ℕ := state130 &&& split1016.mask

private def state128 : ℕ := state129 &&& split2040.mask

private def state127 : ℕ := state130 &&& split124.mask

private def state126 : ℕ := state127 &&& split1020.mask

private def state125 : ℕ := state130 &&& split120.mask

private def state124 : ℕ := state125 &&& split1148.mask

private def state123 : ℕ := state125 &&& split124.mask

private def state122 : ℕ := state141 &&& split252.mask

private def state121 : ℕ := state141 &&& split188.mask

private def state120 : ℕ := state141 &&& split124.mask

private def state119 : ℕ := state120 &&& split120.mask

private def state118 : ℕ := state141 &&& split60.mask

private def state117 : ℕ := state118 &&& split1920.mask

private def state116 : ℕ := state117 &&& split1984.mask

private def state115 : ℕ := state118 &&& split960.mask

private def state114 : ℕ := state118 &&& split896.mask

private def state113 : ℕ := state114 &&& split1984.mask

private def state112 : ℕ := state114 &&& split1020.mask

private def state111 : ℕ := state142 &&& split2040.mask

private def state110 : ℕ := state111 &&& split1920.mask

private def state109 : ℕ := state111 &&& split896.mask

private def state108 : ℕ := state109 &&& split1016.mask

private def state107 : ℕ := state109 &&& split952.mask

private def state106 : ℕ := state142 &&& split1984.mask

private def state105 : ℕ := state106 &&& split2044.mask

private def state104 : ℕ := state105 &&& split60.mask

private def state103 : ℕ := state106 &&& split2040.mask

private def state102 : ℕ := state142 &&& split1799.mask

private def state101 : ℕ := state142 &&& split1788.mask

private def state100 : ℕ := state142 &&& split1784.mask

private def state99 : ℕ := state142 &&& split1728.mask

private def state98 : ℕ := state99 &&& split1664.mask

private def state97 : ℕ := state99 &&& split1536.mask

private def state96 : ℕ := state97 &&& split192.mask

private def state95 : ℕ := state96 &&& split2045.mask

private def state94 : ℕ := state95 &&& split1985.mask

private def state93 : ℕ := state95 &&& split1984.mask

private def state92 : ℕ := state93 &&& split61.mask

private def state91 : ℕ := state93 &&& split60.mask

private def state90 : ℕ := state96 &&& split2044.mask

private def state89 : ℕ := state90 &&& split1984.mask

private def state88 : ℕ := state89 &&& split60.mask

private def state87 : ℕ := state96 &&& split2041.mask

private def state86 : ℕ := state96 &&& split2040.mask

private def state85 : ℕ := state142 &&& split1543.mask

private def state84 : ℕ := state142 &&& split1532.mask

private def state83 : ℕ := state84 &&& split1528.mask

private def state82 : ℕ := state84 &&& split1272.mask

private def state81 : ℕ := state84 &&& split504.mask

private def state80 : ℕ := state84 &&& split248.mask

private def state79 : ℕ := state80 &&& split252.mask

private def state78 : ℕ := state142 &&& split1528.mask

private def state77 : ℕ := state142 &&& split1343.mask

private def state76 : ℕ := state142 &&& split1287.mask

private def state75 : ℕ := state142 &&& split1276.mask

private def state74 : ℕ := state142 &&& split1272.mask

private def state73 : ℕ := state142 &&& split1087.mask

private def state72 : ℕ := state142 &&& split1031.mask

private def state71 : ℕ := state142 &&& split1020.mask

private def state70 : ℕ := state71 &&& split1016.mask

private def state69 : ℕ := state71 &&& split896.mask

private def state68 : ℕ := state69 &&& split124.mask

private def state67 : ℕ := state69 &&& split60.mask

private def state66 : ℕ := state71 &&& split504.mask

private def state65 : ℕ := state71 &&& split448.mask

private def state64 : ℕ := state65 &&& split960.mask

private def state63 : ℕ := state142 &&& split1016.mask

private def state62 : ℕ := state63 &&& split896.mask

private def state61 : ℕ := state62 &&& split960.mask

private def state60 : ℕ := state142 &&& split960.mask

private def state59 : ℕ := state60 &&& split2044.mask

private def state58 : ℕ := state59 &&& split1020.mask

private def state57 : ℕ := state59 &&& split1016.mask

private def state56 : ℕ := state60 &&& split2040.mask

private def state55 : ℕ := state56 &&& split1016.mask

private def state54 : ℕ := state60 &&& split1020.mask

private def state53 : ℕ := state60 &&& split1016.mask

private def state52 : ℕ := state142 &&& split775.mask

private def state51 : ℕ := state142 &&& split764.mask

private def state50 : ℕ := state142 &&& split760.mask

private def state49 : ℕ := state142 &&& split704.mask

private def state48 : ℕ := state49 &&& split2044.mask

private def state47 : ℕ := state48 &&& split1984.mask

private def state46 : ℕ := state48 &&& split960.mask

private def state45 : ℕ := state46 &&& split1020.mask

private def state44 : ℕ := state46 &&& split1016.mask

private def state43 : ℕ := state49 &&& split2040.mask

private def state42 : ℕ := state43 &&& split1016.mask

private def state41 : ℕ := state43 &&& split760.mask

private def state40 : ℕ := state49 &&& split1788.mask

private def state39 : ℕ := state49 &&& split1784.mask

private def state38 : ℕ := state49 &&& split1020.mask

private def state37 : ℕ := state49 &&& split1016.mask

private def state36 : ℕ := state49 &&& split764.mask

private def state35 : ℕ := state49 &&& split760.mask

private def state34 : ℕ := state142 &&& split519.mask

private def state33 : ℕ := state142 &&& split508.mask

private def state32 : ℕ := state33 &&& split504.mask

private def state31 : ℕ := state33 &&& split248.mask

private def state30 : ℕ := state31 &&& split252.mask

private def state29 : ℕ := state142 &&& split504.mask

private def state28 : ℕ := state142 &&& split319.mask

private def state27 : ℕ := state142 &&& split263.mask

private def state26 : ℕ := state142 &&& split252.mask

private def state25 : ℕ := state142 &&& split248.mask

private def state24 : ℕ := state25 &&& split1278.mask

private def state23 : ℕ := state25 &&& split1276.mask

private def state22 : ℕ := state25 &&& split254.mask

private def state21 : ℕ := state25 &&& split252.mask

private def state20 : ℕ := state142 &&& split63.mask

private def state19 : ℕ := state142 &&& split7.mask

private def state18 : ℕ := state19 &&& split2040.mask

private def state17 : ℕ := state18 &&& split1984.mask

private def state16 : ℕ := state18 &&& split1920.mask

private def state15 : ℕ := state18 &&& split960.mask

private def state14 : ℕ := state15 &&& split1016.mask

private def state13 : ℕ := state18 &&& split896.mask

private def state12 : ℕ := state13 &&& split1016.mask

private def state11 : ℕ := state13 &&& split952.mask

private def state10 : ℕ := state19 &&& split1784.mask

private def state9 : ℕ := state19 &&& split1528.mask

private def state8 : ℕ := state19 &&& split1272.mask

private def state7 : ℕ := state19 &&& split1016.mask

private def state6 : ℕ := state7 &&& split1023.mask

private def state5 : ℕ := state6 &&& split960.mask

private def state4 : ℕ := state6 &&& split896.mask

private def state3 : ℕ := state4 &&& split960.mask

private def state2 : ℕ := state19 &&& split760.mask

private def state1 : ℕ := state19 &&& split504.mask

private def state0 : ℕ := state19 &&& split248.mask

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 : Solves state0 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 : Solves state1 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 : Solves state2 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node3 : Solves state3 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node4 : Solves state4 :=
  decideNode choice203 [split960] (by decide +kernel) ⟨node3,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node5 : Solves state5 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node6 : Solves state6 :=
  decideNode choice195 [split896,split960] (by decide +kernel) ⟨node4,node5,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node7 : Solves state7 :=
  decideNode choice347 [split1023] (by decide +kernel) ⟨node6,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node8 : Solves state8 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node9 : Solves state9 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node10 : Solves state10 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node11 : Solves state11 :=
  decideNode choice158 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node12 : Solves state12 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node13 : Solves state13 :=
  decideNode choice11 [split952,split1016] (by decide +kernel) ⟨node11,node12,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node14 : Solves state14 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node15 : Solves state15 :=
  decideNode choice4 [split1016] (by decide +kernel) ⟨node14,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node16 : Solves state16 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node17 : Solves state17 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node18 : Solves state18 :=
  decideNode choice195 [split896,split960,split1920,split1984] (by decide +kernel) ⟨node13,node15,node16,node17,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node19 : Solves state19 :=
  decideNode choice133 [split248,split504,split760,split1016,split1272,split1528,split1784,split2040] (by decide +kernel) ⟨node0,node1,node2,node7,node8,node9,node10,node18,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node20 : Solves state20 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node21 : Solves state21 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node22 : Solves state22 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node23 : Solves state23 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node24 : Solves state24 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node25 : Solves state25 :=
  decideNode choice239 [split252,split254,split1276,split1278] (by decide +kernel) ⟨node21,node22,node23,node24,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node26 : Solves state26 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node27 : Solves state27 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node28 : Solves state28 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node29 : Solves state29 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node30 : Solves state30 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node31 : Solves state31 :=
  decideNode choice156 [split252] (by decide +kernel) ⟨node30,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node32 : Solves state32 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node33 : Solves state33 :=
  decideNode choice170 [split248,split504] (by decide +kernel) ⟨node31,node32,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node34 : Solves state34 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node35 : Solves state35 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node36 : Solves state36 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node37 : Solves state37 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node38 : Solves state38 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node39 : Solves state39 :=
  decideNode choice47 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node40 : Solves state40 :=
  decideNode choice47 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node41 : Solves state41 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node42 : Solves state42 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node43 : Solves state43 :=
  decideNode choice4 [split760,split1016] (by decide +kernel) ⟨node41,node42,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node44 : Solves state44 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node45 : Solves state45 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node46 : Solves state46 :=
  decideNode choice4 [split1016,split1020] (by decide +kernel) ⟨node44,node45,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node47 : Solves state47 :=
  decideNode choice4 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node48 : Solves state48 :=
  decideNode choice213 [split960,split1984] (by decide +kernel) ⟨node46,node47,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node49 : Solves state49 :=
  decideNode choice110 [split760,split764,split1016,split1020,split1784,split1788,split2040,split2044] (by decide +kernel) ⟨node35,node36,node37,node38,node39,node40,node43,node48,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node50 : Solves state50 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node51 : Solves state51 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node52 : Solves state52 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node53 : Solves state53 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node54 : Solves state54 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node55 : Solves state55 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node56 : Solves state56 :=
  decideNode choice4 [split1016] (by decide +kernel) ⟨node55,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node57 : Solves state57 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node58 : Solves state58 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node59 : Solves state59 :=
  decideNode choice4 [split1016,split1020] (by decide +kernel) ⟨node57,node58,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node60 : Solves state60 :=
  decideNode choice110 [split1016,split1020,split2040,split2044] (by decide +kernel) ⟨node53,node54,node56,node59,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node61 : Solves state61 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node62 : Solves state62 :=
  decideNode choice203 [split960] (by decide +kernel) ⟨node61,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node63 : Solves state63 :=
  decideNode choice195 [split896,split960] (by decide +kernel) ⟨node62,node53,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node64 : Solves state64 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node65 : Solves state65 :=
  decideNode choice213 [split960] (by decide +kernel) ⟨node64,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node66 : Solves state66 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node67 : Solves state67 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node68 : Solves state68 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node69 : Solves state69 :=
  decideNode choice33 [split60,split124] (by decide +kernel) ⟨node67,node68,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node70 : Solves state70 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node71 : Solves state71 :=
  decideNode choice276 [split448,split504,split896,split960,split1016] (by decide +kernel) ⟨node65,node66,node69,node54,node70,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node72 : Solves state72 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node73 : Solves state73 :=
  decideNode choice44 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node74 : Solves state74 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node75 : Solves state75 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node76 : Solves state76 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node77 : Solves state77 :=
  decideNode choice44 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node78 : Solves state78 :=
  decideNode choice192 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node79 : Solves state79 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node80 : Solves state80 :=
  decideNode choice219 [split252] (by decide +kernel) ⟨node79,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node81 : Solves state81 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node82 : Solves state82 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node83 : Solves state83 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node84 : Solves state84 :=
  decideNode choice170 [split248,split504,split1272,split1528] (by decide +kernel) ⟨node80,node81,node82,node83,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node85 : Solves state85 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node86 : Solves state86 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node87 : Solves state87 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node88 : Solves state88 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node89 : Solves state89 :=
  decideNode choice11 [split60] (by decide +kernel) ⟨node88,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node90 : Solves state90 :=
  decideNode choice213 [split1984] (by decide +kernel) ⟨node89,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node91 : Solves state91 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node92 : Solves state92 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node93 : Solves state93 :=
  decideNode choice11 [split60,split61] (by decide +kernel) ⟨node91,node92,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node94 : Solves state94 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node95 : Solves state95 :=
  decideNode choice213 [split1984,split1985] (by decide +kernel) ⟨node93,node94,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node96 : Solves state96 :=
  decideNode choice52 [split2040,split2041,split2044,split2045] (by decide +kernel) ⟨node86,node87,node90,node95,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node97 : Solves state97 :=
  decideNode choice330 [split192] (by decide +kernel) ⟨node96,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node98 : Solves state98 :=
  decideNode choice330 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node99 : Solves state99 :=
  decideNode choice4 [split1536,split1664] (by decide +kernel) ⟨node97,node98,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node100 : Solves state100 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node101 : Solves state101 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node102 : Solves state102 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node103 : Solves state103 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node104 : Solves state104 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node105 : Solves state105 :=
  decideNode choice11 [split60] (by decide +kernel) ⟨node104,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node106 : Solves state106 :=
  decideNode choice66 [split2040,split2044] (by decide +kernel) ⟨node103,node105,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node107 : Solves state107 :=
  decideNode choice158 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node108 : Solves state108 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node109 : Solves state109 :=
  decideNode choice11 [split952,split1016] (by decide +kernel) ⟨node107,node108,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node110 : Solves state110 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node111 : Solves state111 :=
  decideNode choice195 [split896,split960,split1920,split1984] (by decide +kernel) ⟨node109,node56,node110,node103,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node112 : Solves state112 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node113 : Solves state113 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node114 : Solves state114 :=
  decideNode choice49 [split1020,split1984] (by decide +kernel) ⟨node112,node113,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node115 : Solves state115 :=
  decideNode choice229 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node116 : Solves state116 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node117 : Solves state117 :=
  decideNode choice49 [split1984] (by decide +kernel) ⟨node116,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node118 : Solves state118 :=
  decideNode choice177 [split896,split960,split1920,split1984] (by decide +kernel) ⟨node114,node115,node117,node104,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node119 : Solves state119 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node120 : Solves state120 :=
  decideNode choice208 [split120] (by decide +kernel) ⟨node119,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node121 : Solves state121 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node122 : Solves state122 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node123 : Solves state123 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node124 : Solves state124 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node125 : Solves state125 :=
  decideNode choice203 [split124,split1148] (by decide +kernel) ⟨node123,node124,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node126 : Solves state126 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node127 : Solves state127 :=
  decideNode choice49 [split1020] (by decide +kernel) ⟨node126,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node128 : Solves state128 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node129 : Solves state129 :=
  decideNode choice33 [split2040] (by decide +kernel) ⟨node128,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node130 : Solves state130 :=
  decideNode choice37 [split60,split120,split124,split1016] (by decide +kernel) ⟨node114,node125,node127,node129,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node131 : Solves state131 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node132 : Solves state132 :=
  decideNode choice49 [split1984] (by decide +kernel) ⟨node131,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node133 : Solves state133 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node134 : Solves state134 :=
  decideNode choice11 [split60,split124] (by decide +kernel) ⟨node132,node133,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node135 : Solves state135 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node136 : Solves state136 :=
  decideNode choice11 [split60] (by decide +kernel) ⟨node135,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node137 : Solves state137 :=
  decideNode choice301 [split1920,split1984] (by decide +kernel) ⟨node134,node136,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node138 : Solves state138 :=
  decideNode choice330 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node139 : Solves state139 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node140 : Solves state140 :=
  decideNode choice11 [split60,split124] (by decide +kernel) ⟨node117,node139,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node141 : Solves state141 :=
  decideNode choice219 [split60,split124,split188,split252,split896,split960,split1792,split1856,split1920,split1984] (by decide +kernel) ⟨node118,node120,node121,node122,node130,node59,node137,node138,node140,node105,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node142 : Solves state142 :=
  decideNode choice115 [split7,split63,split248,split252,split263,split319,split504,split508,split519,split704,split760,split764,split775,split960,split1016,split1020,split1031,split1087,split1272,split1276,split1287,split1343,split1528,split1532,split1543,split1728,split1784,split1788,split1799,split1984,split2040,split2044] (by decide +kernel) ⟨node19,node20,node25,node26,node27,node28,node29,node33,node34,node49,node50,node51,node52,node60,node63,node71,node72,node73,node74,node75,node76,node77,node78,node84,node85,node99,node100,node101,node102,node106,node111,node141,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node143 : Solves state143 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node144 : Solves state144 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node145 : Solves state145 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node146 : Solves state146 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node147 : Solves state147 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node148 : Solves state148 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node149 : Solves state149 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node150 : Solves state150 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node151 : Solves state151 :=
  decideNode choice11 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node152 : Solves state152 :=
  decideNode choice48 [split59,split63,split315,split319,split1728,split1732,split1984,split1988] (by decide +kernel) ⟨node144,node145,node146,node147,node148,node149,node150,node151,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node153 : Solves state153 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node154 : Solves state154 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node155 : Solves state155 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node156 : Solves state156 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node157 : Solves state157 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node158 : Solves state158 :=
  decideNode choice48 [split63,split319,split1728,split1984] (by decide +kernel) ⟨node154,node155,node156,node157,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node159 : Solves state159 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node160 : Solves state160 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node161 : Solves state161 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node162 : Solves state162 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node163 : Solves state163 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node164 : Solves state164 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node165 : Solves state165 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node166 : Solves state166 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node167 : Solves state167 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node168 : Solves state168 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node169 : Solves state169 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node170 : Solves state170 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node171 : Solves state171 :=
  decideNode choice55 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node172 : Solves state172 :=
  decideNode choice67 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node173 : Solves state173 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node174 : Solves state174 :=
  decideNode choice49 [split62,split63,split252,split253,split318,split319,split508,split509,split764,split765,split1020,split1021,split1728,split1729,split1984,split1985] (by decide +kernel) ⟨node158,node159,node160,node161,node162,node163,node164,node165,node166,node167,node168,node169,node170,node171,node172,node173,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node175 : Solves state175 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node176 : Solves state176 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node177 : Solves state177 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node178 : Solves state178 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node179 : Solves state179 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node180 : Solves state180 :=
  decideNode choice48 [split63,split319,split1728,split1984] (by decide +kernel) ⟨node176,node177,node178,node179,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node181 : Solves state181 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node182 : Solves state182 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node183 : Solves state183 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node184 : Solves state184 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node185 : Solves state185 :=
  decideNode choice128 [split1016,split2040] (by decide +kernel) ⟨node183,node184,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node186 : Solves state186 :=
  decideNode choice128 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node187 : Solves state187 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node188 : Solves state188 :=
  decideNode choice239 [split127,split896,split1151,split1920] (by decide +kernel) ⟨node182,node185,node186,node187,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node189 : Solves state189 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node190 : Solves state190 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node191 : Solves state191 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node192 : Solves state192 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node193 : Solves state193 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node194 : Solves state194 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node195 : Solves state195 :=
  decideNode choice33 [split124] (by decide +kernel) ⟨node194,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node196 : Solves state196 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node197 : Solves state197 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node198 : Solves state198 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node199 : Solves state199 :=
  decideNode choice203 [split124,split1148] (by decide +kernel) ⟨node197,node198,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node200 : Solves state200 :=
  decideNode choice263 [split1016,split1020,split2040,split2044] (by decide +kernel) ⟨node193,node195,node196,node199,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node201 : Solves state201 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node202 : Solves state202 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node203 : Solves state203 :=
  decideNode choice212 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node204 : Solves state204 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node205 : Solves state205 :=
  decideNode choice249 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node206 : Solves state206 :=
  decideNode choice192 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node207 : Solves state207 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node208 : Solves state208 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node209 : Solves state209 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node210 : Solves state210 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node211 : Solves state211 :=
  decideNode choice221 [split7,split126,split127,split504,split519,split896,split897,split1016,split1031,split1150,split1151,split1528,split1543,split1920,split1921,split2040] (by decide +kernel) ⟨node188,node189,node190,node191,node192,node200,node201,node202,node203,node204,node205,node206,node207,node208,node209,node210,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node212 : Solves state212 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node213 : Solves state213 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node214 : Solves state214 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node215 : Solves state215 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node216 : Solves state216 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node217 : Solves state217 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node218 : Solves state218 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node219 : Solves state219 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node220 : Solves state220 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node221 : Solves state221 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node222 : Solves state222 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node223 : Solves state223 :=
  decideNode choice49 [split252,split253,split508,split509,split764,split765,split1020,split1021] (by decide +kernel) ⟨node215,node216,node217,node218,node219,node220,node221,node222,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node224 : Solves state224 :=
  decideNode choice343 [split12] (by decide +kernel) ⟨node223,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node225 : Solves state225 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node226 : Solves state226 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node227 : Solves state227 :=
  decideNode choice253 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node228 : Solves state228 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node229 : Solves state229 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node230 : Solves state230 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node231 : Solves state231 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node232 : Solves state232 :=
  decideNode choice239 [split252,split254,split1276,split1278] (by decide +kernel) ⟨node228,node229,node230,node231,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node233 : Solves state233 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node234 : Solves state234 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node235 : Solves state235 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node236 : Solves state236 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node237 : Solves state237 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node238 : Solves state238 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node239 : Solves state239 :=
  decideNode choice122 [split240,split248] (by decide +kernel) ⟨node238,node229,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node240 : Solves state240 :=
  decideNode choice281 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node241 : Solves state241 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node242 : Solves state242 :=
  decideNode choice249 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node243 : Solves state243 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node244 : Solves state244 :=
  decideNode choice263 [split240,split244,split248,split252] (by decide +kernel) ⟨node240,node241,node242,node243,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node245 : Solves state245 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node246 : Solves state246 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node247 : Solves state247 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node248 : Solves state248 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node249 : Solves state249 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node250 : Solves state250 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node251 : Solves state251 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node252 : Solves state252 :=
  decideNode choice263 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node253 : Solves state253 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node254 : Solves state254 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node255 : Solves state255 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node256 : Solves state256 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node257 : Solves state257 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node258 : Solves state258 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node259 : Solves state259 :=
  decideNode choice177 [split496,split504] (by decide +kernel) ⟨node257,node258,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node260 : Solves state260 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node261 : Solves state261 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node262 : Solves state262 :=
  decideNode choice221 [split496,split504] (by decide +kernel) ⟨node260,node261,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node263 : Solves state263 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node264 : Solves state264 :=
  decideNode choice116 [split496] (by decide +kernel) ⟨node263,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node265 : Solves state265 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node266 : Solves state266 :=
  decideNode choice48 [split240,split496] (by decide +kernel) ⟨node264,node265,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node267 : Solves state267 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node268 : Solves state268 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node269 : Solves state269 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node270 : Solves state270 :=
  decideNode choice221 [split14,split126,split496,split504] (by decide +kernel) ⟨node266,node267,node268,node269,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node271 : Solves state271 :=
  decideNode choice152 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node272 : Solves state272 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node273 : Solves state273 :=
  decideNode choice10 [split240,split496] (by decide +kernel) ⟨node271,node272,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node274 : Solves state274 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node275 : Solves state275 :=
  decideNode choice239 [split15,split127] (by decide +kernel) ⟨node273,node274,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node276 : Solves state276 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node277 : Solves state277 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node278 : Solves state278 :=
  decideNode choice116 [split496] (by decide +kernel) ⟨node277,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node279 : Solves state279 :=
  decideNode choice152 [split254,split510] (by decide +kernel) ⟨node276,node278,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node280 : Solves state280 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node281 : Solves state281 :=
  decideNode choice96 [split510] (by decide +kernel) ⟨node280,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node282 : Solves state282 :=
  decideNode choice263 [split240,split496] (by decide +kernel) ⟨node279,node281,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node283 : Solves state283 :=
  decideNode choice152 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node284 : Solves state284 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node285 : Solves state285 :=
  decideNode choice10 [split240,split496] (by decide +kernel) ⟨node283,node284,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node286 : Solves state286 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node287 : Solves state287 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node288 : Solves state288 :=
  decideNode choice253 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node289 : Solves state289 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node290 : Solves state290 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node291 : Solves state291 :=
  decideNode choice194 [split11,split15] (by decide +kernel) ⟨node289,node290,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node292 : Solves state292 :=
  decideNode choice323 [split384] (by decide +kernel) ⟨node291,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node293 : Solves state293 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node294 : Solves state294 :=
  decideNode choice221 [split7,split14,split15,split119,split126,split127,split496,split504] (by decide +kernel) ⟨node275,node282,node285,node286,node287,node288,node292,node293,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node295 : Solves state295 :=
  decideNode choice185 [split120,split121,split122,split123,split124,split125,split126,split127,split248,split249,split250,split251,split252,split253,split254,split255,split376,split377,split378,split379,split380,split381,split382,split383,split504,split505,split506,split507,split508,split509,split510,split511] (by decide +kernel) ⟨node211,node212,node213,node214,node224,node225,node226,node227,node232,node233,node234,node235,node236,node237,node239,node244,node245,node246,node247,node248,node249,node250,node251,node252,node253,node254,node255,node256,node259,node262,node270,node294,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node296 : Solves state296 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node297 : Solves state297 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node298 : Solves state298 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node299 : Solves state299 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node300 : Solves state300 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node301 : Solves state301 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node302 : Solves state302 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node303 : Solves state303 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node304 : Solves state304 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node305 : Solves state305 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node306 : Solves state306 :=
  decideNode choice128 [split1016,split2040] (by decide +kernel) ⟨node304,node305,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node307 : Solves state307 :=
  decideNode choice128 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node308 : Solves state308 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node309 : Solves state309 :=
  decideNode choice239 [split127,split896,split1151,split1920] (by decide +kernel) ⟨node303,node306,node307,node308,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node310 : Solves state310 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node311 : Solves state311 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node312 : Solves state312 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node313 : Solves state313 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node314 : Solves state314 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node315 : Solves state315 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node316 : Solves state316 :=
  decideNode choice33 [split124] (by decide +kernel) ⟨node315,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node317 : Solves state317 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node318 : Solves state318 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node319 : Solves state319 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node320 : Solves state320 :=
  decideNode choice203 [split124,split1148] (by decide +kernel) ⟨node318,node319,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node321 : Solves state321 :=
  decideNode choice263 [split1016,split1020,split2040,split2044] (by decide +kernel) ⟨node314,node316,node317,node320,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node322 : Solves state322 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node323 : Solves state323 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node324 : Solves state324 :=
  decideNode choice212 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node325 : Solves state325 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node326 : Solves state326 :=
  decideNode choice249 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node327 : Solves state327 :=
  decideNode choice192 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node328 : Solves state328 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node329 : Solves state329 :=
  decideNode choice248 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node330 : Solves state330 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node331 : Solves state331 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node332 : Solves state332 :=
  decideNode choice221 [split7,split126,split127,split504,split519,split896,split897,split1016,split1031,split1150,split1151,split1528,split1543,split1920,split1921,split2040] (by decide +kernel) ⟨node309,node310,node311,node312,node313,node321,node322,node323,node324,node325,node326,node327,node328,node329,node330,node331,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node333 : Solves state333 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node334 : Solves state334 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node335 : Solves state335 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node336 : Solves state336 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node337 : Solves state337 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node338 : Solves state338 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node339 : Solves state339 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node340 : Solves state340 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node341 : Solves state341 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node342 : Solves state342 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node343 : Solves state343 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node344 : Solves state344 :=
  decideNode choice49 [split252,split253,split508,split509,split764,split765,split1020,split1021] (by decide +kernel) ⟨node336,node337,node338,node339,node340,node341,node342,node343,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node345 : Solves state345 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node346 : Solves state346 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node347 : Solves state347 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node348 : Solves state348 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node349 : Solves state349 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node350 : Solves state350 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node351 : Solves state351 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node352 : Solves state352 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node353 : Solves state353 :=
  decideNode choice49 [split252,split253,split508,split509,split764,split765,split1020,split1021] (by decide +kernel) ⟨node345,node346,node347,node348,node349,node350,node351,node352,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node354 : Solves state354 :=
  decideNode choice343 [split12,split28] (by decide +kernel) ⟨node344,node353,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node355 : Solves state355 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node356 : Solves state356 :=
  decideNode choice343 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node357 : Solves state357 :=
  decideNode choice208 [split96,split104,split112,split120] (by decide +kernel) ⟨node354,node355,node224,node356,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node358 : Solves state358 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node359 : Solves state359 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node360 : Solves state360 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node361 : Solves state361 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node362 : Solves state362 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node363 : Solves state363 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node364 : Solves state364 :=
  decideNode choice133 [split108,split110,split124,split126] (by decide +kernel) ⟨node360,node361,node362,node363,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node365 : Solves state365 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node366 : Solves state366 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node367 : Solves state367 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node368 : Solves state368 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node369 : Solves state369 :=
  decideNode choice4 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node370 : Solves state370 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node371 : Solves state371 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node372 : Solves state372 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node373 : Solves state373 :=
  decideNode choice239 [split188,split190,split252,split254,split1212,split1214,split1276,split1278] (by decide +kernel) ⟨node365,node366,node367,node368,node369,node370,node371,node372,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node374 : Solves state374 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node375 : Solves state375 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node376 : Solves state376 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node377 : Solves state377 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node378 : Solves state378 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node379 : Solves state379 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node380 : Solves state380 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node381 : Solves state381 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node382 : Solves state382 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node383 : Solves state383 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node384 : Solves state384 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node385 : Solves state385 :=
  decideNode choice239 [split252,split254,split1276,split1278] (by decide +kernel) ⟨node381,node382,node383,node384,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node386 : Solves state386 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node387 : Solves state387 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node388 : Solves state388 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node389 : Solves state389 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node390 : Solves state390 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node391 : Solves state391 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node392 : Solves state392 :=
  decideNode choice281 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node393 : Solves state393 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node394 : Solves state394 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node395 : Solves state395 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node396 : Solves state396 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node397 : Solves state397 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node398 : Solves state398 :=
  decideNode choice195 [split252] (by decide +kernel) ⟨node397,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node399 : Solves state399 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node400 : Solves state400 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node401 : Solves state401 :=
  decideNode choice195 [split252] (by decide +kernel) ⟨node400,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node402 : Solves state402 :=
  decideNode choice161 [split252,split508] (by decide +kernel) ⟨node399,node401,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node403 : Solves state403 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node404 : Solves state404 :=
  decideNode choice116 [split496] (by decide +kernel) ⟨node403,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node405 : Solves state405 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node406 : Solves state406 :=
  decideNode choice116 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node407 : Solves state407 :=
  decideNode choice195 [split14,split252,split254] (by decide +kernel) ⟨node404,node405,node406,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node408 : Solves state408 :=
  decideNode choice152 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node409 : Solves state409 :=
  decideNode choice239 [split15] (by decide +kernel) ⟨node408,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node410 : Solves state410 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node411 : Solves state411 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node412 : Solves state412 :=
  decideNode choice116 [split496] (by decide +kernel) ⟨node411,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node413 : Solves state413 :=
  decideNode choice152 [split254,split510] (by decide +kernel) ⟨node410,node412,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node414 : Solves state414 :=
  decideNode choice152 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node415 : Solves state415 :=
  decideNode choice323 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node416 : Solves state416 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node417 : Solves state417 :=
  decideNode choice221 [split7,split14,split15,split496,split504] (by decide +kernel) ⟨node409,node413,node414,node415,node416,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node418 : Solves state418 :=
  decideNode choice185 [split248,split249,split250,split251,split252,split253,split254,split255,split504,split505,split506,split507,split508,split509,split510,split511] (by decide +kernel) ⟨node385,node386,node387,node388,node389,node390,node391,node392,node393,node394,node395,node396,node398,node402,node407,node417,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node419 : Solves state419 :=
  decideNode choice73 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node420 : Solves state420 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node421 : Solves state421 :=
  decideNode choice73 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node422 : Solves state422 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node423 : Solves state423 :=
  decideNode choice73 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node424 : Solves state424 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node425 : Solves state425 :=
  decideNode choice73 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node426 : Solves state426 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node427 : Solves state427 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node428 : Solves state428 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node429 : Solves state429 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node430 : Solves state430 :=
  decideNode choice239 [split252,split254,split1276,split1278] (by decide +kernel) ⟨node426,node427,node428,node429,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node431 : Solves state431 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node432 : Solves state432 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node433 : Solves state433 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node434 : Solves state434 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node435 : Solves state435 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node436 : Solves state436 :=
  decideNode choice357 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node437 : Solves state437 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node438 : Solves state438 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node439 : Solves state439 :=
  decideNode choice176 [split26,split30] (by decide +kernel) ⟨node437,node438,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node440 : Solves state440 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node441 : Solves state441 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node442 : Solves state442 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node443 : Solves state443 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node444 : Solves state444 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node445 : Solves state445 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node446 : Solves state446 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node447 : Solves state447 :=
  decideNode choice48 [split224,split228,split232,split236,split240,split244,split248,split252] (by decide +kernel) ⟨node439,node440,node441,node442,node443,node444,node445,node446,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node448 : Solves state448 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node449 : Solves state449 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node450 : Solves state450 :=
  decideNode choice176 [split26,split30] (by decide +kernel) ⟨node448,node449,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node451 : Solves state451 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node452 : Solves state452 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node453 : Solves state453 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node454 : Solves state454 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node455 : Solves state455 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node456 : Solves state456 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node457 : Solves state457 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node458 : Solves state458 :=
  decideNode choice48 [split224,split228,split232,split236,split240,split244,split248,split252] (by decide +kernel) ⟨node450,node451,node452,node453,node454,node455,node456,node457,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node459 : Solves state459 :=
  decideNode choice357 [split1022,split2046] (by decide +kernel) ⟨node447,node458,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node460 : Solves state460 :=
  decideNode choice357 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node461 : Solves state461 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node462 : Solves state462 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node463 : Solves state463 :=
  decideNode choice176 [split26,split30] (by decide +kernel) ⟨node461,node462,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node464 : Solves state464 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node465 : Solves state465 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node466 : Solves state466 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node467 : Solves state467 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node468 : Solves state468 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node469 : Solves state469 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node470 : Solves state470 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node471 : Solves state471 :=
  decideNode choice48 [split224,split228,split232,split236,split240,split244,split248,split252] (by decide +kernel) ⟨node463,node464,node465,node466,node467,node468,node469,node470,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node472 : Solves state472 :=
  decideNode choice357 [split2046] (by decide +kernel) ⟨node471,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node473 : Solves state473 :=
  decideNode choice116 [split255,split768,split1279,split1792] (by decide +kernel) ⟨node436,node459,node460,node472,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node474 : Solves state474 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node475 : Solves state475 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node476 : Solves state476 :=
  decideNode choice86 [split232,split248] (by decide +kernel) ⟨node474,node475,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node477 : Solves state477 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node478 : Solves state478 :=
  decideNode choice281 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node479 : Solves state479 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node480 : Solves state480 :=
  decideNode choice133 [split224,split232,split240,split248] (by decide +kernel) ⟨node476,node477,node478,node479,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node481 : Solves state481 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node482 : Solves state482 :=
  decideNode choice117 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node483 : Solves state483 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node484 : Solves state484 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node485 : Solves state485 :=
  decideNode choice61 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node486 : Solves state486 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node487 : Solves state487 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node488 : Solves state488 :=
  decideNode choice169 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node489 : Solves state489 :=
  decideNode choice357 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node490 : Solves state490 :=
  decideNode choice86 [split238,split254] (by decide +kernel) ⟨node488,node489,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node491 : Solves state491 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node492 : Solves state492 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node493 : Solves state493 :=
  decideNode choice79 [split254] (by decide +kernel) ⟨node492,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node494 : Solves state494 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node495 : Solves state495 :=
  decideNode choice276 [split14,split15,split30,split31] (by decide +kernel) ⟨node490,node491,node493,node494,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node496 : Solves state496 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node497 : Solves state497 :=
  decideNode choice249 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node498 : Solves state498 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node499 : Solves state499 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node500 : Solves state500 :=
  decideNode choice249 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node501 : Solves state501 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node502 : Solves state502 :=
  decideNode choice115 [split7,split15,split23,split31,split39,split47,split55,split63,split224,split228,split232,split236,split240,split244,split248,split252] (by decide +kernel) ⟨node480,node481,node482,node483,node484,node485,node486,node487,node495,node496,node497,node498,node392,node499,node500,node501,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node503 : Solves state503 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node504 : Solves state504 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node505 : Solves state505 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node506 : Solves state506 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node507 : Solves state507 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node508 : Solves state508 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node509 : Solves state509 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node510 : Solves state510 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node511 : Solves state511 :=
  decideNode choice323 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node512 : Solves state512 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node513 : Solves state513 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node514 : Solves state514 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node515 : Solves state515 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node516 : Solves state516 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node517 : Solves state517 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node518 : Solves state518 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node519 : Solves state519 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node520 : Solves state520 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node521 : Solves state521 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node522 : Solves state522 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node523 : Solves state523 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node524 : Solves state524 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node525 : Solves state525 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node526 : Solves state526 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node527 : Solves state527 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node528 : Solves state528 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node529 : Solves state529 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node530 : Solves state530 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node531 : Solves state531 :=
  decideNode choice26 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node532 : Solves state532 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node533 : Solves state533 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node534 : Solves state534 :=
  decideNode choice133 [split108,split110,split124,split126,split364,split366,split380,split382] (by decide +kernel) ⟨node526,node527,node528,node529,node530,node531,node532,node533,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node535 : Solves state535 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node536 : Solves state536 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node537 : Solves state537 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node538 : Solves state538 :=
  decideNode choice49 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node539 : Solves state539 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node540 : Solves state540 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node541 : Solves state541 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node542 : Solves state542 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node543 : Solves state543 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node544 : Solves state544 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node545 : Solves state545 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node546 : Solves state546 :=
  decideNode choice105 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node547 : Solves state547 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node548 : Solves state548 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node549 : Solves state549 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node550 : Solves state550 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node551 : Solves state551 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node552 : Solves state552 :=
  decideNode choice194 [split11,split15] (by decide +kernel) ⟨node550,node551,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node553 : Solves state553 :=
  decideNode choice30 [split504,split505,split506,split507,split508,split509,split510,split511] (by decide +kernel) ⟨node543,node544,node545,node546,node547,node548,node549,node552,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node554 : Solves state554 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node555 : Solves state555 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node556 : Solves state556 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node557 : Solves state557 :=
  decideNode choice105 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node558 : Solves state558 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node559 : Solves state559 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node560 : Solves state560 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node561 : Solves state561 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node562 : Solves state562 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node563 : Solves state563 :=
  decideNode choice194 [split11,split15] (by decide +kernel) ⟨node561,node562,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node564 : Solves state564 :=
  decideNode choice30 [split504,split505,split506,split507,split508,split509,split510,split511] (by decide +kernel) ⟨node554,node555,node556,node557,node558,node559,node560,node563,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node565 : Solves state565 :=
  decideNode choice323 [split384,split448] (by decide +kernel) ⟨node553,node564,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node566 : Solves state566 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node567 : Solves state567 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node568 : Solves state568 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node569 : Solves state569 :=
  decideNode choice105 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node570 : Solves state570 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node571 : Solves state571 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node572 : Solves state572 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node573 : Solves state573 :=
  decideNode choice30 [split504,split505,split506,split507,split508,split509,split510,split511] (by decide +kernel) ⟨node566,node567,node568,node569,node570,node571,node572,node291,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node574 : Solves state574 :=
  decideNode choice323 [split384] (by decide +kernel) ⟨node573,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node575 : Solves state575 :=
  decideNode choice323 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node576 : Solves state576 :=
  decideNode choice323 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node577 : Solves state577 :=
  decideNode choice147 [split48,split112,split176,split240] (by decide +kernel) ⟨node565,node574,node575,node576,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node578 : Solves state578 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node579 : Solves state579 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node580 : Solves state580 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node581 : Solves state581 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node582 : Solves state582 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node583 : Solves state583 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node584 : Solves state584 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node585 : Solves state585 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node586 : Solves state586 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node587 : Solves state587 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node588 : Solves state588 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node589 : Solves state589 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node590 : Solves state590 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node591 : Solves state591 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node592 : Solves state592 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node593 : Solves state593 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node589,node590,node591,node592,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node594 : Solves state594 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node595 : Solves state595 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node596 : Solves state596 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node597 : Solves state597 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node598 : Solves state598 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node599 : Solves state599 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node600 : Solves state600 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node601 : Solves state601 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node602 : Solves state602 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node603 : Solves state603 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node604 : Solves state604 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node605 : Solves state605 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node601,node602,node603,node604,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node606 : Solves state606 :=
  decideNode choice176 [split432,split436,split440,split444,split496,split500,split504,split508] (by decide +kernel) ⟨node594,node595,node596,node597,node598,node599,node600,node605,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node607 : Solves state607 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node608 : Solves state608 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node609 : Solves state609 :=
  decideNode choice116 [split480,split496] (by decide +kernel) ⟨node607,node608,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node610 : Solves state610 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node611 : Solves state611 :=
  decideNode choice177 [split30] (by decide +kernel) ⟨node610,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node612 : Solves state612 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node613 : Solves state613 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node614 : Solves state614 :=
  decideNode choice116 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node615 : Solves state615 :=
  decideNode choice195 [split14,split28,split30,split252,split254] (by decide +kernel) ⟨node609,node611,node612,node613,node614,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node616 : Solves state616 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node617 : Solves state617 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node618 : Solves state618 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node619 : Solves state619 :=
  decideNode choice156 [split252] (by decide +kernel) ⟨node618,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node620 : Solves state620 :=
  decideNode choice176 [split504,split508] (by decide +kernel) ⟨node617,node619,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node621 : Solves state621 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node622 : Solves state622 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node623 : Solves state623 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node624 : Solves state624 :=
  decideNode choice221 [split504] (by decide +kernel) ⟨node623,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node625 : Solves state625 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node626 : Solves state626 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node627 : Solves state627 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node628 : Solves state628 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node629 : Solves state629 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node630 : Solves state630 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node631 : Solves state631 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node632 : Solves state632 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node633 : Solves state633 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node634 : Solves state634 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node635 : Solves state635 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node636 : Solves state636 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node637 : Solves state637 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node633,node634,node635,node636,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node638 : Solves state638 :=
  decideNode choice48 [split224,split228,split232,split236,split240,split244,split248,split252,split480,split484,split488,split492,split496,split500,split504,split508] (by decide +kernel) ⟨node615,node616,node620,node621,node407,node622,node624,node625,node626,node627,node628,node629,node630,node631,node632,node637,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node639 : Solves state639 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node640 : Solves state640 :=
  decideNode choice96 [split31] (by decide +kernel) ⟨node639,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node641 : Solves state641 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node642 : Solves state642 :=
  decideNode choice86 [split480,split496] (by decide +kernel) ⟨node640,node641,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node643 : Solves state643 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node644 : Solves state644 :=
  decideNode choice86 [split480] (by decide +kernel) ⟨node643,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node645 : Solves state645 :=
  decideNode choice239 [split15,split31] (by decide +kernel) ⟨node642,node644,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node646 : Solves state646 :=
  decideNode choice236 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node647 : Solves state647 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node648 : Solves state648 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node649 : Solves state649 :=
  decideNode choice96 [split31] (by decide +kernel) ⟨node648,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node650 : Solves state650 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node651 : Solves state651 :=
  decideNode choice72 [split15,split31] (by decide +kernel) ⟨node649,node650,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node652 : Solves state652 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node653 : Solves state653 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node654 : Solves state654 :=
  decideNode choice72 [split15] (by decide +kernel) ⟨node653,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node655 : Solves state655 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node656 : Solves state656 :=
  decideNode choice133 [split224,split232,split240,split248,split480,split488,split496,split504] (by decide +kernel) ⟨node645,node646,node409,node647,node651,node652,node654,node655,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node657 : Solves state657 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node658 : Solves state658 :=
  decideNode choice96 [split31] (by decide +kernel) ⟨node657,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node659 : Solves state659 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node660 : Solves state660 :=
  decideNode choice86 [split480,split496] (by decide +kernel) ⟨node658,node659,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node661 : Solves state661 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node662 : Solves state662 :=
  decideNode choice96 [split31] (by decide +kernel) ⟨node661,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node663 : Solves state663 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node664 : Solves state664 :=
  decideNode choice66 [split224,split240,split480,split496] (by decide +kernel) ⟨node660,node414,node662,node663,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node665 : Solves state665 :=
  decideNode choice312 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node666 : Solves state666 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node667 : Solves state667 :=
  decideNode choice86 [split480] (by decide +kernel) ⟨node666,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node668 : Solves state668 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node669 : Solves state669 :=
  decideNode choice66 [split224,split480] (by decide +kernel) ⟨node667,node668,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node670 : Solves state670 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node671 : Solves state671 :=
  decideNode choice61 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node672 : Solves state672 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node673 : Solves state673 :=
  decideNode choice66 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node674 : Solves state674 :=
  decideNode choice312 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node675 : Solves state675 :=
  decideNode choice79 [split15] (by decide +kernel) ⟨node674,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node676 : Solves state676 :=
  decideNode choice357 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node677 : Solves state677 :=
  decideNode choice116 [split255] (by decide +kernel) ⟨node676,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node678 : Solves state678 :=
  decideNode choice169 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node679 : Solves state679 :=
  decideNode choice86 [split238,split254] (by decide +kernel) ⟨node678,node676,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node680 : Solves state680 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node681 : Solves state681 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node682 : Solves state682 :=
  decideNode choice116 [split480,split496] (by decide +kernel) ⟨node680,node681,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node683 : Solves state683 :=
  decideNode choice96 [split31,split254,split255,split510] (by decide +kernel) ⟨node675,node677,node679,node682,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node684 : Solves state684 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node685 : Solves state685 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node686 : Solves state686 :=
  decideNode choice79 [split254,split510] (by decide +kernel) ⟨node684,node685,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node687 : Solves state687 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node688 : Solves state688 :=
  decideNode choice86 [split480] (by decide +kernel) ⟨node687,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node689 : Solves state689 :=
  decideNode choice79 [split3] (by decide +kernel) ⟨node688,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node690 : Solves state690 :=
  decideNode choice177 [split30,split31] (by decide +kernel) ⟨node686,node689,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node691 : Solves state691 :=
  decideNode choice79 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node692 : Solves state692 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node693 : Solves state693 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node694 : Solves state694 :=
  decideNode choice79 [split254,split510] (by decide +kernel) ⟨node692,node693,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node695 : Solves state695 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node696 : Solves state696 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node697 : Solves state697 :=
  decideNode choice357 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node698 : Solves state698 :=
  decideNode choice116 [split255] (by decide +kernel) ⟨node697,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node699 : Solves state699 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node700 : Solves state700 :=
  decideNode choice196 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node701 : Solves state701 :=
  decideNode choice79 [split254] (by decide +kernel) ⟨node700,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node702 : Solves state702 :=
  decideNode choice86 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node703 : Solves state703 :=
  decideNode choice276 [split14,split15,split30,split31] (by decide +kernel) ⟨node679,node699,node701,node702,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node704 : Solves state704 :=
  decideNode choice195 [split14,split15,split28,split29,split30,split31,split252,split253,split254,split255] (by decide +kernel) ⟨node683,node660,node690,node691,node694,node667,node695,node696,node698,node703,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node705 : Solves state705 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node706 : Solves state706 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node707 : Solves state707 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node708 : Solves state708 :=
  decideNode choice221 [split7,split504] (by decide +kernel) ⟨node706,node707,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node709 : Solves state709 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node710 : Solves state710 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node711 : Solves state711 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node712 : Solves state712 :=
  decideNode choice194 [split248,split250,split252,split254] (by decide +kernel) ⟨node708,node709,node710,node711,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node713 : Solves state713 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node714 : Solves state714 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node715 : Solves state715 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node716 : Solves state716 :=
  decideNode choice221 [split7,split504] (by decide +kernel) ⟨node647,node715,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node717 : Solves state717 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node718 : Solves state718 :=
  decideNode choice74 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node719 : Solves state719 :=
  decideNode choice20 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node720 : Solves state720 :=
  decideNode choice51 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node721 : Solves state721 :=
  decideNode choice20 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node722 : Solves state722 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node723 : Solves state723 :=
  decideNode choice26 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node724 : Solves state724 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node725 : Solves state725 :=
  decideNode choice52 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node726 : Solves state726 :=
  decideNode choice126 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node727 : Solves state727 :=
  decideNode choice138 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node728 : Solves state728 :=
  decideNode choice96 [split31,split510] (by decide +kernel) ⟨node726,node727,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node729 : Solves state729 :=
  decideNode choice287 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node730 : Solves state730 :=
  decideNode choice213 [split14,split15,split30,split31] (by decide +kernel) ⟨node728,node662,node729,node668,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node731 : Solves state731 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node732 : Solves state732 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node733 : Solves state733 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node734 : Solves state734 :=
  decideNode choice96 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node735 : Solves state735 :=
  decideNode choice194 [split11,split15] (by decide +kernel) ⟨node734,node663,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node736 : Solves state736 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node737 : Solves state737 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node738 : Solves state738 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node739 : Solves state739 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node740 : Solves state740 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node741 : Solves state741 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node742 : Solves state742 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node738,node739,node740,node741,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node743 : Solves state743 :=
  decideNode choice115 [split7,split15,split23,split31,split39,split47,split55,split63,split224,split228,split232,split236,split240,split244,split248,split252,split263,split271,split279,split287,split295,split303,split311,split319,split480,split484,split488,split492,split496,split500,split504,split508] (by decide +kernel) ⟨node656,node664,node665,node669,node670,node671,node672,node673,node704,node705,node712,node713,node417,node714,node716,node717,node718,node719,node720,node721,node722,node723,node724,node725,node730,node731,node732,node733,node735,node736,node737,node742,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node744 : Solves state744 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node745 : Solves state745 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node746 : Solves state746 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node747 : Solves state747 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node748 : Solves state748 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node749 : Solves state749 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node750 : Solves state750 :=
  decideNode choice143 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node751 : Solves state751 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node752 : Solves state752 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node753 : Solves state753 :=
  decideNode choice20 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node754 : Solves state754 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node755 : Solves state755 :=
  decideNode choice20 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node756 : Solves state756 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node757 : Solves state757 :=
  decideNode choice101 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node758 : Solves state758 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node759 : Solves state759 :=
  decideNode choice116 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node760 : Solves state760 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node761 : Solves state761 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node762 : Solves state762 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node763 : Solves state763 :=
  decideNode choice10 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node764 : Solves state764 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node765 : Solves state765 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node766 : Solves state766 :=
  decideNode choice143 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node767 : Solves state767 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node768 : Solves state768 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node769 : Solves state769 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node770 : Solves state770 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node771 : Solves state771 :=
  decideNode choice30 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node772 : Solves state772 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node773 : Solves state773 :=
  decideNode choice203 [split960] (by decide +kernel) ⟨node772,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node774 : Solves state774 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node775 : Solves state775 :=
  decideNode choice195 [split896,split960] (by decide +kernel) ⟨node773,node774,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node776 : Solves state776 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node777 : Solves state777 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node778 : Solves state778 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node779 : Solves state779 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node780 : Solves state780 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node781 : Solves state781 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node782 : Solves state782 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node783 : Solves state783 :=
  decideNode choice30 [split56,split120,split184,split248,split312,split376,split440,split504] (by decide +kernel) ⟨node775,node776,node777,node778,node779,node780,node781,node782,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node784 : Solves state784 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node785 : Solves state785 :=
  decideNode choice203 [split960] (by decide +kernel) ⟨node784,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node786 : Solves state786 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node787 : Solves state787 :=
  decideNode choice195 [split896,split960] (by decide +kernel) ⟨node785,node786,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node788 : Solves state788 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node789 : Solves state789 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node790 : Solves state790 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node791 : Solves state791 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node792 : Solves state792 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node793 : Solves state793 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node794 : Solves state794 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node795 : Solves state795 :=
  decideNode choice30 [split56,split120,split184,split248,split312,split376,split440,split504] (by decide +kernel) ⟨node787,node788,node789,node790,node791,node792,node793,node794,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node796 : Solves state796 :=
  decideNode choice347 [split1022,split1023] (by decide +kernel) ⟨node783,node795,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node797 : Solves state797 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node798 : Solves state798 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node799 : Solves state799 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node800 : Solves state800 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node801 : Solves state801 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node802 : Solves state802 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node803 : Solves state803 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node804 : Solves state804 :=
  decideNode choice30 [split56,split120,split184,split248,split312,split376,split440,split504] (by decide +kernel) ⟨node6,node797,node798,node799,node800,node801,node802,node803,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node805 : Solves state805 :=
  decideNode choice347 [split1023] (by decide +kernel) ⟨node804,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node806 : Solves state806 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node807 : Solves state807 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node808 : Solves state808 :=
  decideNode choice33 [split6,split7,split2040,split2041] (by decide +kernel) ⟨node796,node805,node806,node807,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node809 : Solves state809 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node810 : Solves state810 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node811 : Solves state811 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node812 : Solves state812 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node813 : Solves state813 :=
  decideNode choice203 [split960] (by decide +kernel) ⟨node812,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node814 : Solves state814 :=
  decideNode choice230 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node815 : Solves state815 :=
  decideNode choice195 [split896,split960] (by decide +kernel) ⟨node813,node814,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node816 : Solves state816 :=
  decideNode choice48 [split248,split504,split760,split1016] (by decide +kernel) ⟨node809,node810,node811,node815,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node817 : Solves state817 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node818 : Solves state818 :=
  decideNode choice203 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node819 : Solves state819 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node820 : Solves state820 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node821 : Solves state821 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node822 : Solves state822 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node823 : Solves state823 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node824 : Solves state824 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node825 : Solves state825 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node826 : Solves state826 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node827 : Solves state827 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node828 : Solves state828 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node829 : Solves state829 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node830 : Solves state830 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node831 : Solves state831 :=
  decideNode choice153 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node832 : Solves state832 :=
  decideNode choice30 [split56,split57,split120,split121,split184,split185,split248,split249,split312,split313,split376,split377,split440,split441,split504,split505] (by decide +kernel) ⟨node816,node817,node818,node819,node820,node821,node822,node823,node824,node825,node826,node827,node828,node829,node830,node831,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node833 : Solves state833 :=
  decideNode choice347 [split1023] (by decide +kernel) ⟨node832,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node834 : Solves state834 :=
  decideNode choice347 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node835 : Solves state835 :=
  decideNode choice33 [split6,split2041] (by decide +kernel) ⟨node833,node834,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node836 : Solves state836 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node837 : Solves state837 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node838 : Solves state838 :=
  decideNode choice177 [split504,split896,split1016] (by decide +kernel) ⟨node836,node316,node837,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node839 : Solves state839 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node840 : Solves state840 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node841 : Solves state841 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node842 : Solves state842 :=
  decideNode choice195 [split188,split252] (by decide +kernel) ⟨node840,node841,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node843 : Solves state843 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node844 : Solves state844 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node845 : Solves state845 :=
  decideNode choice195 [split252] (by decide +kernel) ⟨node844,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node846 : Solves state846 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node847 : Solves state847 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node848 : Solves state848 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node849 : Solves state849 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node850 : Solves state850 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node851 : Solves state851 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node852 : Solves state852 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node853 : Solves state853 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node854 : Solves state854 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node855 : Solves state855 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node856 : Solves state856 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node857 : Solves state857 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node858 : Solves state858 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node854,node855,node856,node857,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node859 : Solves state859 :=
  decideNode choice30 [split56,split60,split120,split124,split184,split188,split248,split252,split312,split316,split376,split380,split440,split444,split504,split508] (by decide +kernel) ⟨node71,node168,node838,node839,node842,node843,node845,node846,node847,node848,node849,node850,node851,node852,node853,node858,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node860 : Solves state860 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node861 : Solves state861 :=
  decideNode choice239 [split252] (by decide +kernel) ⟨node860,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node862 : Solves state862 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node863 : Solves state863 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node864 : Solves state864 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node865 : Solves state865 :=
  decideNode choice156 [split252] (by decide +kernel) ⟨node864,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node866 : Solves state866 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node867 : Solves state867 :=
  decideNode choice170 [split248,split504] (by decide +kernel) ⟨node865,node866,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node868 : Solves state868 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node869 : Solves state869 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node870 : Solves state870 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node871 : Solves state871 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node872 : Solves state872 :=
  decideNode choice213 [split960] (by decide +kernel) ⟨node871,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node873 : Solves state873 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node874 : Solves state874 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node875 : Solves state875 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node876 : Solves state876 :=
  decideNode choice33 [split60,split124] (by decide +kernel) ⟨node874,node875,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node877 : Solves state877 :=
  decideNode choice270 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node878 : Solves state878 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node879 : Solves state879 :=
  decideNode choice276 [split448,split504,split896,split960,split1016] (by decide +kernel) ⟨node872,node873,node876,node877,node878,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node880 : Solves state880 :=
  decideNode choice48 [split248,split252,split504,split508,split760,split764,split1016,split1020] (by decide +kernel) ⟨node861,node862,node863,node867,node868,node869,node870,node879,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node881 : Solves state881 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node882 : Solves state882 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node883 : Solves state883 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node884 : Solves state884 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node885 : Solves state885 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node886 : Solves state886 :=
  decideNode choice33 [split124,split125] (by decide +kernel) ⟨node884,node885,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node887 : Solves state887 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node888 : Solves state888 :=
  decideNode choice33 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node889 : Solves state889 :=
  decideNode choice221 [split504,split896,split897,split1016] (by decide +kernel) ⟨node883,node886,node887,node888,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node890 : Solves state890 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node891 : Solves state891 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node892 : Solves state892 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node893 : Solves state893 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node894 : Solves state894 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node895 : Solves state895 :=
  decideNode choice239 [split188,split252] (by decide +kernel) ⟨node893,node894,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node896 : Solves state896 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node897 : Solves state897 :=
  decideNode choice170 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node898 : Solves state898 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node899 : Solves state899 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node900 : Solves state900 :=
  decideNode choice239 [split252] (by decide +kernel) ⟨node899,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node901 : Solves state901 :=
  decideNode choice140 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node902 : Solves state902 :=
  decideNode choice177 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node903 : Solves state903 :=
  decideNode choice176 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node904 : Solves state904 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node905 : Solves state905 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node906 : Solves state906 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node907 : Solves state907 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node908 : Solves state908 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node909 : Solves state909 :=
  decideNode choice22 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node910 : Solves state910 :=
  decideNode choice77 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node911 : Solves state911 :=
  decideNode choice48 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node912 : Solves state912 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node913 : Solves state913 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node914 : Solves state914 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node915 : Solves state915 :=
  decideNode choice15 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node916 : Solves state916 :=
  decideNode choice195 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node917 : Solves state917 :=
  decideNode choice161 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node918 : Solves state918 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node919 : Solves state919 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node920 : Solves state920 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node921 : Solves state921 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node922 : Solves state922 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node918,node919,node920,node921,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node923 : Solves state923 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node924 : Solves state924 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node925 : Solves state925 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node926 : Solves state926 :=
  decideNode choice168 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node927 : Solves state927 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node928 : Solves state928 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node929 : Solves state929 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node930 : Solves state930 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node931 : Solves state931 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node932 : Solves state932 :=
  decideNode choice72 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node933 : Solves state933 :=
  decideNode choice156 [] (by decide +kernel) True.intro

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node934 : Solves state934 :=
  decideNode choice177 [split432,split440,split496,split504] (by decide +kernel) ⟨node930,node931,node932,node933,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node935 : Solves state935 :=
  decideNode choice176 [split432,split436,split440,split444,split496,split500,split504,split508] (by decide +kernel) ⟨node923,node924,node925,node926,node927,node928,node929,node934,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node936 : Solves state936 :=
  decideNode choice30 [split56,split57,split60,split61,split120,split121,split124,split125,split184,split185,split188,split189,split248,split249,split252,split253,split312,split313,split316,split317,split376,split377,split380,split381,split440,split441,split444,split445,split504,split505,split508,split509] (by decide +kernel) ⟨node880,node881,node169,node882,node889,node890,node891,node892,node895,node896,node897,node898,node900,node901,node902,node903,node904,node905,node906,node907,node908,node909,node910,node911,node912,node913,node914,node915,node916,node917,node922,node935,True.intro⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node937 : Solves state937 :=
  decideNode choice28 [split56,split57,split58,split59,split60,split61,split62,split63,split112,split113,split114,split115,split116,split117,split118,split119,split120,split121,split122,split123,split124,split125,split126,split127,split184,split185,split186,split187,split188,split189,split190,split191,split240,split241,split242,split243,split244,split245,split246,split247,split248,split249,split250,split251,split252,split253,split254,split255,split312,split313,split314,split315,split316,split317,split318,split319,split368,split369,split370,split371,split372,split373,split374,split375,split376,split377,split378,split379,split380,split381,split382,split383,split440,split441,split442,split443,split444,split445,split446,split447,split496,split497,split498,split499,split500,split501,split502,split503,split504,split505,split506,split507,split508,split509,split510,split511,split624,split625,split628,split629,split632,split633,split636,split637,split752,split753,split756,split757,split760,split761,split764,split765,split880,split881,split884,split885,split888,split889,split892,split893,split1008,split1009,split1012,split1013,split1016,split1017,split1020,split1021] (by decide +kernel) ⟨node142,node143,node152,node153,node174,node175,node180,node181,node295,node296,node297,node298,node299,node300,node301,node302,node332,node333,node334,node335,node357,node358,node359,node364,node373,node374,node375,node376,node377,node378,node379,node380,node418,node419,node420,node421,node422,node423,node424,node425,node430,node431,node432,node433,node434,node435,node473,node502,node503,node504,node505,node506,node507,node508,node509,node510,node511,node512,node513,node514,node515,node516,node517,node518,node519,node520,node521,node522,node523,node524,node525,node534,node535,node536,node537,node538,node539,node540,node541,node542,node577,node578,node579,node580,node581,node582,node583,node584,node585,node586,node587,node588,node593,node606,node638,node743,node744,node745,node746,node747,node748,node749,node750,node751,node752,node753,node754,node755,node756,node757,node758,node759,node760,node761,node762,node763,node764,node765,node766,node767,node768,node769,node770,node771,node808,node835,node859,node936,True.intro⟩

theorem exists_three (F : Finset ℕ) (hb : ∀ a ∈ F, a < 2048)
    (hc : ∀ a ∈ F, ∀ b ∈ F, laminar a b) :
    ∃ i < 12, ∃ j < 12, ∃ k < 12, ∀ a ∈ F, validTriple i j k a = true := by
  apply node937 F hb hc
  intro a ha
  change (2^2048-1 : ℕ).testBit a = true
  simpa [Nat.testBit_two_pow_sub_one] using hb a ha
end OMA.PolyDual
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392363.main) :=
  OMA.CrownGrid.disproof_of_support (OMA.CrownNetwork.supportBound_from_three OMA.PolyDual.exists_three)
