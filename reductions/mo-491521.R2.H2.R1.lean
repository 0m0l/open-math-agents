import OMAReductions.R_mo_491521_R2

/-!
# Centered exchange and the remaining interior radii

The original exchange reduction is due to @Rainbows4Blood for Hailin
Wang's problem, formalized by @sarrazola. H1 asks for a volume-improving
move in two families. The balanced middle case at cutoff two follows by
cyclic interval enumeration and folding a closed unit-step walk. At cutoff
one below maximum, the two excluded words are alternating; a prefix or
interval flip controls their distances. H2 is the remaining comparison.
The reduction itself handles all radius-zero and radius-one balls using
disjoint changing edges, and every odd middle radius by complementation.
-/

namespace OMA.R_mo_491521_R2_H2_R1
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

def H1 : Prop := ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2),
    ((k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1) ∨
      (k = m - 1 ∧ 0 < m ∧ 2 * d < m + 1 ∧ 0 < jumps y)) →
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ ∃ t : Fin (m+1) → Fin 2,
        (∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) ∧
          volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i)

def H2 : Prop := ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2),
    k ≤ m → 2 ≤ d → 2*d+1 < m+1 → 3 < jumps y → (k%2=0 → 4 < jumps y) →
    k≠m-1 → ¬(k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1) →
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ ∃ t : Fin (m+1) → Fin 2,
        (∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) ∧
          volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i)

theorem main : H1 → H2 → OMA.R_mo_491521_R2.H2 := by
  intro balanced interior
  classical
  let Word (n : ℕ) := Fin n → Fin 2
  let flipped {n : ℕ} (x : Word n) : Word n := fun i => x i + 1

  have antipodal_length {n : ℕ} (x y : Word n) :
      hammingDist x y + hammingDist (flipped x) y = n := by
    have bits (a b : Fin 2) : (a + 1 ≠ b) ↔ ¬ (a ≠ b) := by
      fin_cases a <;> fin_cases b <;> decide
    simp only [hammingDist, flipped, bits]
    simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => x i ≠ y i))

  have antipodal_jumps {n : ℕ} (x : Word n) : jumps (flipped x) = jumps x := by
    unfold jumps flipped
    simp only [ne_eq, add_left_inj]

  have midpoint_count (n k d : ℕ) (hn : n = 2*d+1) (y : Word n) :
      2 * volume n k d y = (univ.filter (fun x : Word n => jumps x ≤ k)).card := by
    classical
    let A := univ.filter (fun x : Word n => jumps x ≤ k)
    let E : Word n ≃ Word n := ⟨flipped, flipped,
      fun x => by funext i; change x i + 1 + 1 = x i; omega,
      fun x => by funext i; change x i + 1 + 1 = x i; omega⟩
    have eq : (A.filter (fun x => hammingDist x y ≤ d)).card =
        (A.filter (fun x => ¬hammingDist x y ≤ d)).card := by
      apply Finset.card_equiv E
      intro x
      change (x ∈ A.filter _) ↔ (flipped x ∈ A.filter _)
      simp only [A,mem_filter,mem_univ,true_and,antipodal_jumps]
      have := antipodal_length x y
      omega
    have total := Finset.card_filter_add_card_filter_not (s := A) (fun x => hammingDist x y ≤ d)
    have left : volume n k d y = (A.filter (fun x => hammingDist x y ≤ d)).card := by
      simp [A,volume,filter_filter]
    change 2 * volume n k d y = A.card
    calc
      2 * volume n k d y = (A.filter (fun x => hammingDist x y ≤ d)).card +
          (A.filter (fun x => hammingDist x y ≤ d)).card := by rw [left,two_mul]
      _ = (A.filter (fun x => hammingDist x y ≤ d)).card +
          (A.filter (fun x => ¬ hammingDist x y ≤ d)).card := congrArg _ eq
      _ = A.card := total

  let changeEdges {m : ℕ} (y : Word (m+1)) := univ.filter (fun i : Fin m => y i.castSucc ≠ y i.succ)

  have change_count {m : ℕ} (y : Word (m+1)) : (changeEdges y).card = jumps y := by
    rw [adjacent_sum]; simp [changeEdges, Finset.card_filter]

  have far_edges {m : ℕ} {y : Word (m+1)} (h : 3 < jumps y) :
      ∃ a ∈ changeEdges y, ∃ b ∈ changeEdges y, a.val+1 < b.val := by
    let S := changeEdges y
    have hn : 3 < S.card := by simpa [S, change_count] using h
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hne
    let b := S.max' hne
    have ha : a ∈ S := S.min'_mem hne
    have hb : b ∈ S := S.max'_mem hne
    refine ⟨a,ha,b,hb,?_⟩
    by_contra! small
    have inc : S ⊆ {a,b} := by
      intro i hi
      have h1 : a ≤ i := S.min'_le i hi
      have h2 : i ≤ b := S.le_max' i hi
      simp only [mem_insert,mem_singleton]
      by_cases e : i=a
      · exact Or.inl e
      · right; apply Fin.ext; omega
    have card := Finset.card_le_card inc
    have two : ({a,b} : Finset (Fin m)).card ≤ 2 := by
      calc
        _ ≤ ({b} : Finset (Fin m)).card+1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega

  have unique_error {n : ℕ} {x y : Word n} (h : hammingDist x y ≤ 1)
      {i j : Fin n} (hi : x i ≠ y i) (hj : x j ≠ y j) : i = j := by
    by_contra ne
    let S := univ.filter (fun a => x a ≠ y a)
    have inc : {i,j} ⊆ S := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simpa [S] using hi
      · have := mem_singleton.mp ht; subst t; simpa [S] using hj
    have hc := Finset.card_le_card inc
    have he : ({i,j} : Finset (Fin n)).card = 2 := by simp [ne]
    change S.card ≤ 1 at h
    omega

  have edge_survives {m : ℕ} (x y : Word (m+1)) {a b : Fin m}
      (ha : a ∈ changeEdges y) (hb : b ∈ changeEdges y)
      (hab : a.val+1 < b.val) (near : hammingDist x y ≤ 1) :
      x a.castSucc ≠ x a.succ ∨ x b.castSucc ≠ x b.succ := by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    by_contra! no
    have err (e : Fin m) (hy : y e.castSucc ≠ y e.succ) (hx : x e.castSucc = x e.succ) :
        x e.castSucc ≠ y e.castSucc ∨ x e.succ ≠ y e.succ := by
      by_cases p : x e.castSucc = y e.castSucc
      · right; intro q; exact hy (p.symm.trans (hx.trans q))
      · exact Or.inl p
    rcases err a ha' no.1 with h1 | h1 <;> rcases err b hb' no.2 with h2 | h2 <;>
      have hh := congrArg Fin.val (unique_error near h1 h2) <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at hh <;> omega
  let hits {m : ℕ} (S : Finset (Fin m)) (x : Word (m+1)) : ℕ :=
    ∑ i : Fin m, if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0

  let improves {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m)) : Prop :=
    let ball := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)
    (ball.filter (fun x => jumps x ≤ k ∧ k+2*hits S x < jumps x+S.card)).card ≤
      (ball.filter (fun x => k<jumps x ∧ jumps x+S.card≤k+2*hits S x)).card

  have improves_iff {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m))
      (t : Word (m+1)) (ht : ∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) :
      improves k d y S ↔ volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i) := by
    classical
    let F : Word (m+1) ≃ Word (m+1) := ⟨fun x i=>x i+t i,fun x i=>x i-t i,
      fun x=>by funext i; simp,fun x=>by funext i; simp⟩
    let B := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)
    let P (x : Word (m+1)) := jumps x ≤ k
    let Q (x : Word (m+1)) := jumps x+S.card ≤ k+2*hits S x
    have dist (x : Word (m+1)) : hammingDist (F x) (F y)=hammingDist x y :=
      hammingDist_comp (x:=x) (y:=y) (fun i a=>a+t i) (fun _ _ _ eq=>add_right_cancel eq)
    have before : volume (m+1) k d y=(B.filter P).card := by
      unfold volume; congr 1; ext x; simp [B,P,and_comm]
    have after : (B.filter Q).card=volume (m+1) k d (F y) := by
      apply card_equiv F; intro x
      have cost := edge_cost S t x ht
      change jumps (F x)+2*hits S x=jumps x+S.card at cost
      change (x∈B.filter Q) ↔ F x∈univ.filter (fun w : Word (m+1)=>jumps w≤k ∧ hammingDist w (F y)≤d)
      simp only [B,Q,mem_filter,mem_univ,true_and,dist]
      omega
    have L := card_filter_add_card_filter_not (s:=B.filter P) Q
    have R := card_filter_add_card_filter_not (s:=B.filter Q) P
    simp only [filter_filter] at L R
    have common : B.filter (fun x=>Q x ∧ P x)=B.filter (fun x=>P x ∧ Q x) := by ext; simp [and_comm]
    have gained : B.filter (fun x=>Q x ∧ ¬P x)=B.filter (fun x=>¬P x ∧ Q x) := by ext; simp [and_comm]
    rw [common,gained] at R
    change improves k d y S ↔ volume (m+1) k d y ≤ volume (m+1) k d (F y)
    rw [before,←after]
    have form : improves k d y S ↔ (B.filter (fun x=>P x ∧ ¬Q x)).card ≤
        (B.filter (fun x=>¬P x ∧ Q x)).card := by
      simp only [improves,B,P,Q,not_le]
      congr! 3
    rw [form]
    omega

  have midpoint_improves {m k d : ℕ} (hn : m+1=2*d+1) (y : Word (m+1))
      (S : Finset (Fin m)) : improves k d y S := by
    obtain ⟨t,ht⟩ := realize_edges S
    apply (improves_iff k d y S t ht).mpr
    have a := midpoint_count _ k d hn y
    have b := midpoint_count _ k d hn (fun i => y i+t i)
    omega

  have radius_one_exchange {m k d : ℕ} (hd : d ≤ 1) (y : Word (m+1)) (hy : 3 < jumps y) :
      ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
        (∀ i∈S, y i.castSucc ≠ y i.succ) ∧ improves k d y S := by
    obtain ⟨a,ha,b,hb,span⟩ := far_edges hy
    have ab : a ≠ b := by intro eq; subst b; omega
    let S : Finset (Fin m) := {a,b}
    have card : S.card = 2 := by simp [S,ab]
    refine ⟨S,by omega,by omega,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact (Finset.mem_filter.mp ha).2
      · rw [Finset.mem_singleton.mp h]; exact (Finset.mem_filter.mp hb).2
    · have counted (x : Word (m+1)) (i : Fin m) (hi : i ∈ S) (edge : x i.castSucc ≠ x i.succ) :
          1 ≤ hits S x := by
        unfold hits
        have term := Finset.single_le_sum (f := fun j : Fin m =>
          if j ∈ S ∧ x j.castSucc ≠ x j.succ then (1:ℕ) else 0)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have both : i∈S ∧ x i.castSucc ≠ x i.succ := ⟨hi,edge⟩
        simpa only [if_pos both] using term
      have loss : (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)).filter
          (fun x => jumps x ≤ k ∧ k+2*hits S x < jumps x+S.card) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨mem,cut,up⟩ := Finset.mem_filter.mp hx
        have near := (Finset.mem_filter.mp mem).2
        rcases edge_survives x y ha hb span (near.trans hd) with h | h
        · have := counted x a (by simp [S]) h; omega
        · have := counted x b (by simp [S]) h; omega
      simp [improves,loss]


  intro m k d y hk hd changes parity
  change ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
    (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ improves k d y S
  by_cases small : d≤1
  · exact radius_one_exchange small y changes
  by_cases middle : m+1=2*d+1
  · obtain ⟨S,lo,hi,edges,_⟩ := radius_one_exchange (k:=k) (d:=0) (by decide) y changes
    exact ⟨S,lo,hi,edges,midpoint_improves middle y S⟩
  by_cases focus : k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1
  · obtain ⟨S,lo,hi,edges,t,ht,V⟩ := balanced m k d y (Or.inl focus)
    exact ⟨S,lo,hi,edges,(improves_iff k d y S t ht).mpr V⟩
  by_cases top : k=m-1
  · obtain ⟨S,lo,hi,edges,t,ht,V⟩ := balanced m k d y
      (Or.inr ⟨top,by omega,hd,by omega⟩)
    exact ⟨S,lo,hi,edges,(improves_iff k d y S t ht).mpr V⟩
  · obtain ⟨S,lo,hi,edges,t,ht,V⟩ := interior m k d y hk (by omega) (by omega) changes parity top focus
    exact ⟨S,lo,hi,edges,(improves_iff k d y S t ht).mpr V⟩

end OMA.R_mo_491521_R2_H2_R1
