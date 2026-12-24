import OMAStatements.S_oeis_a322069

-- Credit: @tchayen (first Lean proof)
-- Credit: @StarrySky123123 (inductive construction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/38056
-- Source: https://oeis.org/A322069

/-!
Keep a running list. The next entry N splits the edge
(N-d,d) in either orientation. The offset d is 6 for
N congruent to 1 mod 3 and is 3 otherwise. This permits
a one-step induction without counting arithmetic progressions.
The initial lists and the conversion of the adjacent sum to
an indexed sum are adapted from the first proof.
-/

namespace Paths322069

open Finset

private def arcs : List ℕ → List (ℕ × ℕ)
  | a::b::t => (a,b)::arcs (b::t)
  | _ => []

private def cost (e : ℕ × ℕ) := (1:ℚ) / ((e.1:ℚ)*e.2)
private def adjSum (l : List ℕ) := ((arcs l).map cost).sum

private def offset (j : ℕ) := if j%3=1 then 6 else 3

private abbrev Valid (l : List ℕ) (n : ℕ) :=
  l.length=n ∧ (∀ i < n, i+1 ∈ l) ∧ l.headD 0 < l.getLastD 0 ∧ adjSum l=1

private abbrev Ready (l : List ℕ) (n : ℕ) :=
  ∀ j : ℕ, j ≤ n → n < j+offset j →
    (j,offset j) ∈ arcs l ∨ (offset j,j) ∈ arcs l

private theorem cut (l : List ℕ) {a b : ℕ} (h : (a,b) ∈ arcs l) :
    ∃ p q, l=p++a::b::q := by
  induction l with
  | nil => simp [arcs] at h
  | cons x l ih =>
    cases l with
    | nil => simp [arcs] at h
    | cons y q =>
      rw [arcs,List.mem_cons] at h
      rcases h with e|e
      · rw [Prod.mk.injEq] at e
        exact ⟨[],q,by simp [e.1,e.2]⟩
      obtain ⟨p,t,f⟩ := ih e
      exact ⟨x::p,t,by simp [←f]⟩

private theorem glue (p : List ℕ) (a : ℕ) (q : List ℕ) :
    arcs (p++a::q)=arcs (p++[a]) ++ arcs (a::q) := by
  induction p with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t => simp only [List.cons_append,arcs] at ih ⊢;rw [ih]

set_option maxHeartbeats 1200000 in
private theorem ready (n : ℕ) (hn : 12≤n) :
    ∃ l, Valid l n ∧ Ready l n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[9,2,1,4,5,12,3,11,8,7,6,10],by decide +kernel,by
      intro j hj
      interval_cases j <;> decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨l,⟨len,mem,ends,val⟩,grow⟩ := ih
    let r := n+1-offset (n+1)
    have bound (u : ℕ) : offset u=3 ∨ offset u=6 := by unfold offset;split <;> simp
    have rel : offset r=offset (n+1) := by
      change (if r%3=1 then 6 else 3) = _
      have b := bound (n+1)
      rw [show r%3=(n+1)%3 by unfold r;omega]
      rfl
    have bnd := bound (n+1)
    have next := grow r (by unfold r;omega) (by rw [rel];unfold r;omega)
    rw [rel] at next
    obtain ⟨a,b,e,pa,pb,sum,tag⟩ :
        ∃ a b, (a,b) ∈ arcs l ∧ 0<a ∧ 0<b ∧ a+b=n+1 ∧
          (a=offset (n+1) ∨ b=offset (n+1)) := by
      rcases next with h|h
      · exact ⟨r,_,h,by unfold r;omega,by omega,by unfold r;omega,.inr rfl⟩
      · exact ⟨_,r,h,by omega,by unfold r;omega,by unfold r;omega,.inl rfl⟩
    obtain ⟨p,q,rfl⟩ := cut _ e
    refine ⟨p++a::(n+1)::b::q,⟨?_,?_,?_,?_⟩,?_⟩
    · simp at len ⊢;omega
    · intro i hi
      by_cases h : i=n
      · simp [h]
      have w := mem i (by omega)
      simp only [List.mem_append,List.mem_cons] at w ⊢
      tauto
    · simpa only [List.headD_eq_head?_getD,List.head?_append,List.head?_cons,
        List.getLastD_eq_getLast?,List.getLast?_append,List.getLast?_cons_cons] using ends
    · have split : cost (a,n+1)+cost (n+1,b)=cost (a,b) := by
        rw [←sum]
        unfold cost
        push_cast
        field_simp
        ring
      unfold adjSum at val ⊢
      rw [glue p a,arcs,arcs,List.map_append,List.sum_append] 
      rw [glue p a,arcs,List.map_append,List.sum_append] at val
      simp only [List.map_cons,List.sum_cons] at val ⊢
      rw [←add_assoc (cost (a,n+1)),split]
      exact val
    · intro j hj h
      rw [glue p a,arcs,arcs]
      by_cases now : j=n+1
      · subst j
        simp only [List.mem_append,List.mem_cons,Prod.mk.injEq]
        rcases tag with x|x <;> simp [x]
      have old := grow j (by omega) (by omega)
      rw [glue p a,arcs] at old
      simp only [List.mem_append,List.mem_cons,Prod.mk.injEq] at old ⊢
      have ab : ¬(j=a ∧ offset j=b) := by omega
      have ba : ¬(offset j=a ∧ j=b) := by omega
      simp only [ab,ba,false_or] at old
      exact old.imp (Or.imp_right fun e => .inr (.inr e))
        (Or.imp_right fun e => .inr (.inr e))

private theorem empty : adjSum []=0 := rfl
private theorem single (a : ℕ) : adjSum [a]=0 := rfl
private theorem more (a b : ℕ) (l : List ℕ) :
    adjSum (a::b::l)=(1:ℚ) / ((a:ℚ)*b)+adjSum (b::l) := rfl

private lemma adjSum_eq_finset_sum (l : List ℕ) :
    adjSum l =
      ∑ k ∈ Icc 1 (l.length - 1),
        (1 : ℚ) / ((l.getD (k - 1) 0 : ℚ) * (l.getD k 0 : ℚ)) := by
  induction l with
  | nil => simp [empty]
  | cons a t ih =>
    cases t with
    | nil => simp [single]
    | cons b t' =>
      simp only [more, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      have hsplit : Icc 1 (t'.length + 1) = insert 1 (Icc 2 (t'.length + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, List.getD_cons_zero, List.getD_cons_succ]
      congr 1
      rw [ih]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k hk
        simp only [mem_Icc] at hk
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
        simp


private theorem base (n : ℕ) (lo : 5<n) : ∃ l, Valid l n := by
  by_cases h : 12≤n
  · obtain ⟨l,g,_⟩ := ready n h
    exact ⟨l,g⟩
  interval_cases n
  · exact ⟨[2,1,3,4,5,6],by decide +kernel⟩
  · exact ⟨[2,1,3,7,4,5,6],by decide +kernel⟩
  · exact ⟨[2,1,3,8,7,6,5,4],by decide +kernel⟩
  · exact ⟨[3,2,1,5,4,9,8,7,6],by decide +kernel⟩
  · exact ⟨[2,1,4,3,5,6,7,8,9,10],by decide +kernel⟩
  · exact ⟨[2,1,4,3,5,11,6,7,8,9,10],by decide +kernel⟩

end Paths322069

open Paths322069 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a322069.main := by
  intro n hn
  obtain ⟨l,len,mem,ends,val⟩ := base n hn
  let f : ℕ → ℕ := fun k => l.getD (k-1) 0
  have eq : (Icc 1 n).image f = Icc 1 n := by
    symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro x hx
    rw [mem_Icc] at hx
    have h : x ∈ l := by simpa [Nat.sub_add_cancel hx.1] using mem (x-1) (by omega)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    exact mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,by
      simp [f,List.getD_eq_getElem?_getD,hi]⟩
  have bij : Set.BijOn f (Set.Icc 1 n) (Set.Icc 1 n) := by
    have i : Set.InjOn f (Icc 1 n : Finset ℕ) :=
      card_image_iff.mp (congrArg Finset.card eq)
    have b := i.bijOn_image
    rw [←coe_image,eq,coe_Icc] at b
    exact b
  refine ⟨f,bij,?_,?_⟩
  · rw [List.headD_eq_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,len] at ends
    simpa only [f,Nat.sub_self,List.getD_eq_getElem?_getD] using ends
  · rw [adjSum_eq_finset_sum,len] at val
    simpa [f] using val
