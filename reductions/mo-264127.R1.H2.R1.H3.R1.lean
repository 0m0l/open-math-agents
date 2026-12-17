import OMAReductions.R_mo_264127_R1_H2_R1
import Mathlib
noncomputable section
namespace OMA.R_mo_264127_R1_H2_R1_H3_R1
open scoped BigOperators

/-!
Source: https://mathoverflow.net/questions/264127
Credit: @dzako

Weighted one-slot choices form a finite table indexed by the remaining
number of positions, the remaining incoming degree, and the remaining
transport total. Each entry retains its greatest attainable value or stays
empty if infeasible. The two remaining tests are scalar inequalities in
the original natural parameters and the boundary count c.
-/
theorem largest_le (S : Finset ℝ) (M : ℝ) :
    (∀ x∈(if h : S.Nonempty then ({S.max' h} : Finset ℝ) else ∅), x ≤ M) ↔ ∀ x∈S, x ≤ M := by
  classical
  by_cases h : S.Nonempty
  · simp only [dif_pos h,Finset.mem_singleton,forall_eq]
    exact ⟨fun hM x hx => (Finset.le_max' _ _ hx).trans hM,fun hM => hM _ (S.max'_mem h)⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]


theorem optimal_iff {P : Type} (C : Finset P) (a w : P → ℕ) (score : P → ℝ)
    (best : Finset ℝ → Finset ℝ) (tab : ℕ → ℕ → ℕ → Finset ℝ)
    (hb : ∀ S M, (∀ z∈best S,z≤M) ↔ ∀ z∈S,z≤M)
    (base : ∀ r e, tab 0 r e = if r=0 ∧ e=0 then {0} else ∅)
    (next : ∀ n r e, tab (n+1) r e = best ((C.filter (fun p => a p≤r ∧ w p≤e)).biUnion fun p =>
      (tab n (r-a p) (e-w p)).image (fun v => score p+v)))
    (n r e : ℕ) (M : ℝ) :
    (∀ x∈tab n r e, x ≤ M) ↔
      ∀ p : Fin n → P, (∀ i, p i∈C) → ∑ i,a (p i)=r → ∑ i,w (p i)=e → ∑ i,score (p i) ≤ M := by
  classical
  induction n generalizing r e M with
  | zero =>
    simp only [base,Finset.univ_eq_empty,Finset.sum_empty,Fin.forall_fin_zero_pi]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h; simp
    · simp [h]; omega
  | succ n ih =>
    rw [next,hb]
    constructor
    · intro bound p hp hA hW
      let tail (i : Fin n) := p i.succ
      have ha := Fin.sum_univ_succ (fun i => a (p i))
      have hw := Fin.sum_univ_succ (fun i => w (p i))
      have hR : a (p 0) ≤ r := by omega
      have hE : w (p 0) ≤ e := by omega
      have step := (ih (r-a (p 0)) (e-w (p 0)) (M-score (p 0))).mp (by
        intro z hz
        have hmem : score (p 0)+z ∈ (C.filter (fun q => a q≤r ∧ w q≤e)).biUnion (fun q =>
            (tab n (r-a q) (e-w q)).image (fun v => score q+v)) :=
          Finset.mem_biUnion.mpr ⟨p 0,Finset.mem_filter.mpr ⟨hp 0,hR,hE⟩,Finset.mem_image_of_mem _ hz⟩
        linarith [bound _ hmem]) tail (fun i => hp i.succ)
        (by dsimp [tail]; omega) (by dsimp [tail]; omega)
      rw [Fin.sum_univ_succ]
      dsimp [tail] at step
      linarith
    · intro bound v hv
      obtain ⟨p,hp,hz'⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨hp,hA,hW⟩ := Finset.mem_filter.mp hp
      have step := (ih (r-a p) (e-w p) (M-score p)).mpr (by
        intro q hq hR hE
        let full : Fin (n+1) → P := Fin.cons p q
        have hfull (i : Fin (n+1)) : full i∈C := by
          refine Fin.cases hp (fun j => hq j) i
        have h := bound full hfull (by rw [Fin.sum_univ_succ]; simpa [full,Fin.cons] using (show a p+∑ i,a (q i)=r by omega))
          (by rw [Fin.sum_univ_succ]; simpa [full,Fin.cons] using (show w p+∑ i,w (q i)=e by omega))
        rw [Fin.sum_univ_succ] at h
        simp [full] at h
        linarith) z hz
      linarith


def H1 : Prop := by
  classical
  exact ∀ d m r s e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d-m < r → 1 ≤ s → 1 ≤ e → r+e ≤ (d-1)*(d-m) →
    let b := d-m
    let H := fun (k i j l : ℕ) =>
      let v := ((i:ℝ)-(d-k:ℕ))/((d-2:ℕ)*(d-k:ℕ))
      let A := 5*j/(5+v)
      let f := 16*v/(16*v+1)
      if i ≤ d-k then min (j:ℝ) l else
        (1-f)*min A l+f*(if A+l=0 then 0 else A*l*(A^2+3*A*l+(l:ℝ)^2)/(A+l)^3)
    let th := fun (k i j l : ℕ) => if k ≤ d-2 then (((i:ℝ)+H k i j l)/(d-k:ℕ)-k)/(d-1-k:ℕ) else 0
    let x := fun (k : ℕ) (u : ℝ) => k+u*((d:ℝ)-1-k)
    let v := th m r s e
    (5+((r:ℝ)-b)/((d-2:ℕ)*b))*e ≤ 5*s →
    let D := ((Finset.range d ×ˢ Finset.range b) ×ˢ Finset.range d).filter fun ((i,j),l) =>
      i+j+l ≤ d-1 ∧ r-i+j+(e-l) ≤ (d-1)*(b-1)
    let best : Finset ℝ → Finset ℝ := fun (S : Finset ℝ) => if h : S.Nonempty then {S.max' h} else ∅
    let table := Nat.rec (motive:=fun _ => ℕ → ℕ → Finset ℝ)
      (fun R E => if R=0 ∧ E=0 then {0} else ∅)
      (fun _ prev R E => best ((D.filter fun ((i,_),l) => i ≤ R ∧ l ≤ E).biUnion fun ((i,j),l) =>
        (prev (R-i) (E-l)).image fun u => i*(th (m+1) (r-i+j) (s+l) (e-l)-v)+u)) b r e
    ∀ c : ℕ, c ≤ b → c ≤ d-1 → c ≤ e →
    let W := th m (r+c) (s+d-2-c) (e-c)
    let h := H m r s e
    let p := b*x m v
    let q := b*x m W
    let z := x (m+1) v
    let C := ((d-(m+1):ℕ):ℝ)*(d-1-(m+1):ℕ)
    let J := Finset.Ico (m+1) (d-1)
    let B := ∑ j∈J, (d-1-j:ℕ)/(x j v*(x j v-1))
    let P := ∏ j∈J, x j (max v W)*(x j v-1)/(x j v*(x j (max v W)-1))
    let Q := h*b-(s-h)*max 0 (q-p)/(x m v-1)-s*max p q*(1-P)
    let M := max 0 (max p q-(d-(m+1):ℕ)*z-1)*B+C/z
    let K := ((d-m-3:ℕ):ℝ)*(d-1:ℕ)*x (m+2) v/((d-2:ℕ)*(z+(d-1:ℕ)))*(C/z)
    let S := insert 0 table
    S.max' (Finset.insert_nonempty _ _) * (M+(1-1/z)*K) ≤ Q

def H2 : Prop := by
  classical
  exact ∀ d m r s e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d-m < r → 1 ≤ s → 1 ≤ e → r+e ≤ (d-1)*(d-m) →
    let b := d-m
    let H := fun (k i j l : ℕ) =>
      let v := ((i:ℝ)-(d-k:ℕ))/((d-2:ℕ)*(d-k:ℕ))
      let A := 5*j/(5+v)
      let f := 16*v/(16*v+1)
      if i ≤ d-k then min (j:ℝ) l else
        (1-f)*min A l+f*(if A+l=0 then 0 else A*l*(A^2+3*A*l+(l:ℝ)^2)/(A+l)^3)
    let th := fun (k i j l : ℕ) => if k ≤ d-2 then (((i:ℝ)+H k i j l)/(d-k:ℕ)-k)/(d-1-k:ℕ) else 0
    let x := fun (k : ℕ) (u : ℝ) => k+u*((d:ℝ)-1-k)
    let v := th m r s e
    (5+((r:ℝ)-b)/((d-2:ℕ)*b))*e ≤ 5*s →
    let D := ((Finset.range d ×ˢ Finset.range b) ×ˢ Finset.range d).filter fun ((i,j),l) =>
      i+j+l ≤ d-1 ∧ r-i+j+(e-l) ≤ (d-1)*(b-1)
    let best : Finset ℝ → Finset ℝ := fun (S : Finset ℝ) => if h : S.Nonempty then {S.max' h} else ∅
    let table := Nat.rec (motive:=fun _ => ℕ → ℕ → Finset ℝ)
      (fun R E => if R=0 ∧ E=0 then {0} else ∅)
      (fun _ prev R E => best ((D.filter fun ((i,_),l) => i ≤ R ∧ l ≤ E).biUnion fun ((i,j),l) =>
        (prev (R-i) (E-l)).image fun u => i*(th (m+1) (r-i+j) (s+l) (e-l)-v)+u)) b r e
    ∀ c : ℕ, c ≤ b → c ≤ d-1 → c ≤ e →
    let W := th m (r+c) (s+d-2-c) (e-c)
    let h := H m r s e
    let p := b*x m v
    let q := b*x m W
    let z := x (m+1) v
    let C := ((d-(m+1):ℕ):ℝ)*(d-1-(m+1):ℕ)
    let J := Finset.Ico (m+1) (d-1)
    let B := ∑ j∈J, (d-1-j:ℕ)/(x j v*(x j v-1))
    let P := ∏ j∈J, x j (max v W)*(x j v-1)/(x j v*(x j (max v W)-1))
    let Q := h*b-(s-h)*max 0 (q-p)/(x m v-1)-s*max p q*(1-P)
    let M := max 0 (max p q-(d-(m+1):ℕ)*z-1)*B+C/z
    let K := ((d-m-3:ℕ):ℝ)*(d-1:ℕ)*x (m+2) v/((d-2:ℕ)*(z+(d-1:ℕ)))*(C/z)
    let S := insert 0 table
    S.max' (Finset.insert_nonempty _ _) * (M+K) ≤ h+Q


theorem main : H1 → H2 → OMA.R_mo_264127_R1_H2_R1.H3 := by
  classical
  intro one two d m r s e hd hm hdim hr hs he hcap
  let b := d-m
  let H := fun (k i j l : ℕ) =>
    let v := ((i:ℝ)-(d-k:ℕ))/((d-2:ℕ)*(d-k:ℕ))
    let A := 5*j/(5+v)
    let f := 16*v/(16*v+1)
    if i ≤ d-k then min (j:ℝ) l else
      (1-f)*min A l+f*(if A+l=0 then 0 else A*l*(A^2+3*A*l+(l:ℝ)^2)/(A+l)^3)
  let th := fun (k i j l : ℕ) => if k ≤ d-2 then (((i:ℝ)+H k i j l)/(d-k:ℕ)-k)/(d-1-k:ℕ) else 0
  let x := fun (k : ℕ) (u : ℝ) => k+u*((d:ℝ)-1-k)
  let v := th m r s e
  dsimp only
  intro budget
  let D := ((Finset.range d ×ˢ Finset.range b) ×ˢ Finset.range d).filter fun ((i,j),l) =>
    i+j+l ≤ d-1 ∧ r-i+j+(e-l) ≤ (d-1)*(b-1)
  let best : Finset ℝ → Finset ℝ := fun (S : Finset ℝ) => if h : S.Nonempty then {S.max' h} else ∅
  let tab : ℕ → ℕ → ℕ → Finset ℝ := Nat.rec (motive:=fun _ => ℕ → ℕ → Finset ℝ)
    (fun R E => if R=0 ∧ E=0 then {0} else ∅)
    (fun _ prev R E => best ((D.filter fun ((i,_),l) => i ≤ R ∧ l ≤ E).biUnion fun ((i,j),l) =>
      (prev (R-i) (E-l)).image fun u => i*(th (m+1) (r-i+j) (s+l) (e-l)-v)+u))

  let S := insert 0 (tab b r e)
  let α := S.max' (Finset.insert_nonempty _ _)
  have nonneg : 0 ≤ α := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  refine ⟨α,nonneg,?_,?_⟩
  · intro a j w ha hw hp
    let row (i : Fin b) := ((a i,j i),w i)
    let score (p : (ℕ × ℕ) × ℕ) := (p.1.1:ℝ)*(th (m+1) (r-p.1.1+p.1.2) (s+p.2) (e-p.2)-v)
    have upper (z : ℝ) (hz : z ∈ tab b r e) : z≤α :=
      Finset.le_max' S z (Finset.mem_insert_of_mem hz)
    have F := (optimal_iff D (fun p => p.1.1) (fun p => p.2) score best tab
      largest_le (fun _ _ => rfl) (fun _ _ _ => rfl) b r e α).mp upper
    have allowed (i : Fin b) : row i ∈ D := by
      obtain ⟨p1,p2,p3⟩ := hp i
      simp only [D,row,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      dsimp [b] at *
      omega
    have val := F row allowed ha hw
    change -α ≤ ∑ i,(a i:ℝ)*(v-th (m+1) (r-a i+j i) (s+w i) (e-w i))
    have flip : (∑ i,(a i:ℝ)*(v-th (m+1) (r-a i+j i) (s+w i) (e-w i))) =
        -∑ i,score (row i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [score,row]
      ring
    rw [flip]
    linarith
  · intro c hc
    exact ⟨one d m r s e hd hm hdim hr hs he hcap budget c hc.1 hc.2.1 hc.2.2,
      two d m r s e hd hm hdim hr hs he hcap budget c hc.1 hc.2.1 hc.2.2⟩

end OMA.R_mo_264127_R1_H2_R1_H3_R1
end
