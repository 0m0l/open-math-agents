import OMAReductions.R_mo_491521_R2_H2_R1

/-!
# Two families of improving exchanges

For Hailin Wang's binary-word problem, formalized by @sarrazola. The exchange
criterion and original reduction are due to @Rainbows4Blood, who also gave
bounds for the maximum at low cutoffs. Here the selected move removes one
or two changing edges of the specified center. At cutoff two we count
cyclic intervals by endpoint heights and fold a balanced walk at extrema.
At cutoff one below maximum we control distance to the alternating words.
-/

namespace HammingExchange
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

abbrev Word (n : ℕ) := Fin n → Fin 2
def flipped {n : ℕ} (x : Word n) : Word n := fun i => x i + 1

lemma antipodal_length {n : ℕ} (x y : Word n) :
    hammingDist x y + hammingDist (flipped x) y = n := by
  have bits (a b : Fin 2) : (a + 1 ≠ b) ↔ ¬ (a ≠ b) := by
    fin_cases a <;> fin_cases b <;> decide
  simp only [hammingDist, flipped, bits]
  simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i ≠ y i))

lemma antipodal_jumps {n : ℕ} (x : Word n) : jumps (flipped x) = jumps x := by
  unfold jumps flipped
  simp only [ne_eq, add_left_inj]

lemma midpoint_count (n k d : ℕ) (hn : n = 2*d+1) (y : Word n) :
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

def changeEdges {m : ℕ} (y : Word (m+1)) := univ.filter (fun i : Fin m => y i.castSucc ≠ y i.succ)

lemma change_count {m : ℕ} (y : Word (m+1)) : (changeEdges y).card = jumps y := by
  rw [adjacent_sum]; simp [changeEdges, Finset.card_filter]

lemma far_edges {m : ℕ} {y : Word (m+1)} (h : 3 < jumps y) :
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

lemma unique_error {n : ℕ} {x y : Word n} (h : hammingDist x y ≤ 1)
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

lemma edge_survives {m : ℕ} (x y : Word (m+1)) {a b : Fin m}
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
def hits {m : ℕ} (S : Finset (Fin m)) (x : Word (m+1)) : ℕ :=
  ∑ i : Fin m, if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0

def improves {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m)) : Prop :=
  let ball := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)
  (ball.filter (fun x => jumps x ≤ k ∧ k+2*hits S x < jumps x+S.card)).card ≤
    (ball.filter (fun x => k<jumps x ∧ jumps x+S.card≤k+2*hits S x)).card

lemma improves_iff {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m))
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
      (B.filter (fun x=>¬P x ∧ Q x)).card := by simp only [improves,B,P,Q,not_le]
  rw [form]
  omega

lemma midpoint_improves {m k d : ℕ} (hn : m+1=2*d+1) (y : Word (m+1))
    (S : Finset (Fin m)) : improves k d y S := by
  obtain ⟨t,ht⟩ := realize_edges S
  apply (improves_iff k d y S t ht).mpr
  have a := midpoint_count _ k d hn y
  have b := midpoint_count _ k d hn (fun i => y i+t i)
  omega

lemma radius_one_exchange {m k d : ℕ} (hd : d ≤ 1) (y : Word (m+1)) (hy : 3 < jumps y) :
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

end HammingExchange

namespace HammingIntervals
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

def block {n : ℕ} (a b : Fin n) (s : Fin 2) : Fin n → Fin 2 :=
  fun i => if a ≤ i ∧ i < b then 1-s else s

lemma changes_between {n : ℕ} (x : Fin n → Fin 2) {u v : Fin n}
    (uv : u < v) (different : x u ≠ x v) :
    ∃ i ∈ (univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ x i ≠ x j)),
      u ≤ i ∧ i < v := by
  let S := (Icc u v).filter (fun i => x i = x u)
  have hu : u ∈ S := by simp [S,uv.le]
  let q := S.max' ⟨_,hu⟩
  have hq : q ∈ S := S.max'_mem _
  obtain ⟨qI,qx⟩ := mem_filter.mp hq
  obtain ⟨uq,qv⟩ := mem_Icc.mp qI
  have tv : q < v := lt_of_le_of_ne qv (by intro eq; exact different (qx.symm.trans (congrArg x eq)))
  let j : Fin n := ⟨q.val+1,by omega⟩
  have jval : j.val = q.val+1 := rfl
  have qj : x q ≠ x j := by
    intro eq
    have hj : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm.trans qx⟩
    have bound : j ≤ q := S.le_max' j hj
    change j.val ≤ q.val at bound
    omega
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,j,rfl,qj⟩,uq,tv⟩

lemma incompatible {n : ℕ} (x : Fin n → Fin 2) {a i j z : Fin n}
    (ai : a < i) (ij : i < j) (jz : j < z)
    (h1 : x a ≠ x i) (h2 : x i ≠ x j) (h3 : x j ≠ x z) :
    3 ≤ jumps x := by
  obtain ⟨u,hu,_,ui⟩ := changes_between x ai h1
  obtain ⟨v,hv,iv,vj⟩ := changes_between x ij h2
  obtain ⟨w,hw,jw,_⟩ := changes_between x jz h3
  have uv : u ≠ v := ne_of_lt (ui.trans_le iv)
  have vw : v ≠ w := ne_of_lt (vj.trans_le jw)
  have uw : u ≠ w := ne_of_lt ((ui.trans ij).trans_le jw)
  have inc : ({u,v,w} : Finset (Fin n)) ⊆
      univ.filter (fun i => ∃ z : Fin n, z.val=i.val+1 ∧ x i ≠ x z) := by
    intro q h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have hc := card_le_card inc
  simpa [jumps,uv,vw,uw] using hc

lemma other (a b : Fin 2) (h : a ≠ b) : a = 1-b := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | decide

lemma classify {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2) (hx : jumps x ≤ 2) :
    (∃ s : Fin 2, x = fun _ => s) ∨
      ∃ a b : Fin n, a < b ∧ x = block a b (x ⟨n-1,by omega⟩) := by
  classical
  let z : Fin n := ⟨n-1,by omega⟩
  let s := x z
  let T := univ.filter (fun i => x i ≠ s)
  by_cases ht : T.Nonempty
  · right
    let a := T.min' ht
    let j := T.max' ht
    have ha : a∈T := T.min'_mem ht
    have hj : j∈T := T.max'_mem ht
    have xj : x j ≠ s := (mem_filter.mp hj).2
    have jz : j < z := by
      have : j ≠ z := by intro e; exact xj (congrArg x e)
      have zv : z.val = n-1 := rfl
      omega
    let b : Fin n := ⟨j.val+1,by omega⟩
    have bv : b.val = j.val+1 := rfl
    have aj : a ≤ j := T.le_max' a ha
    refine ⟨a,b,by omega,?_⟩
    change x = block a b s
    funext i
    by_cases h : a ≤ i ∧ i < b
    · rw [block,if_pos h]
      apply other
      intro his
      have ai : a < i := lt_of_le_of_ne h.1 (by rintro rfl; exact (mem_filter.mp ha).2 his)
      have ij' : i ≤ j := by have := h.2; omega
      have ij : i < j := lt_of_le_of_ne ij' (by rintro rfl; exact xj his)
      have bad := incompatible x ai ij jz (by rw [his]; exact (mem_filter.mp ha).2)
        (by rw [his]; exact Ne.symm xj) xj
      omega
    · rw [block,if_neg h]; by_contra hi
      have mem : i∈T := mem_filter.mpr ⟨mem_univ _,hi⟩
      have lb := T.min'_le i mem
      have ub := T.le_max' i mem
      apply h
      exact ⟨lb,by change i.val < j.val+1; omega⟩
  · left
    refine ⟨s,?_⟩
    funext i
    by_contra hi
    exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma jumps_constant (n : ℕ) (s : Fin 2) : jumps (fun _ : Fin n => s) = 0 := by simp [jumps]

lemma block_jumps {n : ℕ} (a b : Fin n) (s : Fin 2) : jumps (block a b s) ≤ 2 := by
  classical
  let cut : Finset ℕ := {a.val,b.val}
  let E := univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ block a b s i ≠ block a b s j)
  have bound : E.card ≤ cut.card := by
    apply Finset.card_le_card_of_injOn (fun i => i.val+1)
    · intro i hi
      obtain ⟨j,step,ne⟩ := (Finset.mem_filter.mp hi).2
      change i.val+1 ∈ cut
      simp only [cut,mem_insert,mem_singleton]
      unfold block at ne
      by_cases h : a ≤ i ∧ i < b <;> by_cases g : a ≤ j ∧ j < b <;> simp [h,g] at ne <;> omega
    · intro i _ j _ eq; apply Fin.ext; exact Nat.add_right_cancel eq
  have two : cut.card ≤ 2 := by
    calc
      _ ≤ ({b.val} : Finset ℕ).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact bound.trans two

lemma flip_ne (s : Fin 2) : 1-s ≠ s := by fin_cases s <;> decide

lemma block_last {n : ℕ} (hn : 0 < n) (a b : Fin n) (s : Fin 2) :
    block a b s ⟨n-1,by omega⟩ = s := by
  have p : ¬ (⟨n-1,by omega⟩ : Fin n) < b := by change ¬ n-1 < b.val; omega
  simp [block,p]

lemma block_nonconstant {n : ℕ} {a b : Fin n} (hab : a < b) (s c : Fin 2) :
    block a b s ≠ (fun _ => c) := by
  intro eq
  have h := congrFun eq a
  have h' := congrFun eq b
  simp [block,hab] at h h'
  exact flip_ne s (h.trans h'.symm)

lemma block_unique {n : ℕ} {a b u v : Fin n} (ab : a < b) (uv : u < v) (s c : Fin 2)
    (eq : block a b s = block u v c) : a=u ∧ b=v ∧ s=c := by
  have hn : 0 < n := by omega
  have sc := congrFun eq ⟨n-1,by omega⟩
  simp only [block_last hn] at sc
  subst c
  have mem (i : Fin n) : (a ≤ i ∧ i < b) ↔ (u ≤ i ∧ i < v) := by
    have e := congrFun eq i
    unfold block at e
    constructor
    · intro h; by_contra missing
      rw [if_pos h,if_neg missing] at e
      exact flip_ne s e
    · intro h; by_contra missing
      rw [if_neg missing,if_pos h] at e
      exact flip_ne s e.symm
  have ma := (mem a).mp ⟨le_rfl,ab⟩
  have mu := (mem u).mpr ⟨le_rfl,uv⟩
  have same : a=u := le_antisymm mu.1 ma.1
  subst u
  have last : b=v := by
    apply le_antisymm
    · by_contra! vb; exact (lt_irrefl v) ((mem v).mp ⟨uv.le,vb⟩).2
    · by_contra! bv; exact (lt_irrefl b) ((mem b).mpr ⟨ab.le,bv⟩).2
  exact ⟨rfl,last,rfl⟩

end HammingIntervals

namespace HammingIntervals
open Finset OMA.S_mo_491521

def bitWeight (b : Fin 2) : ℤ := if b=0 then 0 else 1
def increment (b : Fin 2) : ℤ := if b=0 then 1 else -1
def weight {n : ℕ} (y : Fin n → Fin 2) : ℤ := ∑ i, bitWeight (y i)

def walk {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) : ℤ :=
  ∑ h ∈ range k, increment (y ⟨h%n,Nat.mod_lt _ hn⟩)

lemma dist_sum {n : ℕ} (x y : Fin n → Fin 2) :
    (hammingDist x y : ℤ) = ∑ i, (if x i ≠ y i then (1:ℤ) else 0) := by
  classical
  unfold hammingDist
  rw [Finset.card_filter]
  push_cast
  rfl

lemma zero_weight {n : ℕ} (y : Fin n → Fin 2) :
    (hammingDist (fun _=>0) y : ℤ) = weight y := by
  rw [dist_sum]; unfold weight; apply sum_congr rfl
  intro i _
  generalize y i=b
  fin_cases b <;> decide

lemma walk_step {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) :
    walk hn y (k+1) = walk hn y k+1 ∨ walk hn y k = walk hn y (k+1)+1 := by
  rw [walk, sum_range_succ]
  change walk hn y k + _ = _ ∨ _ = walk hn y k + _ + 1
  unfold increment
  split_ifs <;> omega

lemma prefix_formula {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) (hk : k≤n) :
    walk hn y k = ∑ i : Fin n, if i.val<k then increment (y i) else 0 := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have kn : k<n := by omega
    let j : Fin n := ⟨k,kn⟩
    have one : (∑ i : Fin n, if i=j then increment (y j) else 0) = increment (y j) := by simp
    have eq (i : Fin n) :
        (if i.val<k+1 then increment (y i) else 0) =
         (if i.val<k then increment (y i) else 0) + (if i=j then increment (y j) else 0) := by
      by_cases same : i=j
      · subst i; simp [j]
      · have val : i.val≠k := by intro e; apply same; exact Fin.ext e
        by_cases hi : i.val<k
        · simp [hi,show i.val<k+1 by omega,same]
        · simp [hi,show ¬ i.val<k+1 by omega,same]
    simp_rw [eq]
    rw [sum_add_distrib,one,←ih kn.le]
    unfold walk
    rw [sum_range_succ]
    simp [Nat.mod_eq_of_lt kn,j]

lemma net_weight {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) :
    walk hn y n = (n:ℤ)-2*weight y := by
  rw [prefix_formula hn y n le_rfl]
  simp only [Fin.is_lt,if_true]
  have val (i : Fin n) : increment (y i) = 1-2*bitWeight (y i) := by
    generalize y i=b; fin_cases b <;> decide
  simp_rw [val]
  simp [weight,sum_sub_distrib,←mul_sum]

lemma walk_period {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) :
    walk hn y (k+n) = walk hn y k + ((n:ℤ)-2*weight y) := by
  rw [←net_weight hn y, Nat.add_comm k n]
  unfold walk
  rw [sum_range_add,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 2
  apply Fin.ext
  simp

lemma block_distance {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) {a b : Fin n} (hab : a≤b) :
    (hammingDist (block a b 0) y : ℤ) = weight y + (walk hn y b.val-walk hn y a.val) := by
  rw [dist_sum, prefix_formula hn y _ b.isLt.le,prefix_formula hn y _ a.isLt.le]
  unfold weight
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi

  by_cases ia : i < a
  · have ib : i<b := ia.trans_le hab
    simp only [block,not_le_of_gt ia,false_and,if_false,show i.val<a.val from ia,show i.val<b.val from ib,if_true,sub_self,add_zero]
    generalize y i=z; fin_cases z <;> decide
  · have ai := le_of_not_gt ia
    by_cases ib : i<b
    · simp only [block,ai,ib,true_and,if_true,sub_zero,show i.val<b.val from ib,show ¬ i.val<a.val from ia,if_false]
      generalize y i=z; fin_cases z <;> decide
    · simp only [block,ib,and_false,if_false,show ¬ i.val<a.val from ia,show ¬ i.val<b.val from ib,sub_self,add_zero]
      generalize y i=z; fin_cases z <;> decide

def orderedArc {n : ℕ} (a b : Fin n) : Fin n → Fin 2 :=
  if a≤b then block a b 0 else block b a 1

lemma complementary_blocks {n : ℕ} (a b : Fin n) (y : Fin n → Fin 2) :
    (hammingDist (block a b 0) y : ℤ) + hammingDist (block a b 1) y = n := by
  rw [dist_sum,dist_sum,←sum_add_distrib]
  have one (i : Fin n) :
      (if block a b 0 i ≠ y i then (1:ℤ) else 0) + (if block a b 1 i ≠ y i then 1 else 0) = 1 := by
    unfold block; by_cases p : a ≤ i ∧ i < b <;> simp [p] <;>
      generalize y i=z <;> fin_cases z <;> decide
  simp_rw [one]; simp

lemma arc_distance {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (a : Fin n) (j : ℕ) (hj : j<n) :
    let b : Fin n := ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩
    (hammingDist (orderedArc a b) y : ℤ) = weight y + (walk hn y (a.val+j)-walk hn y a.val) := by
  dsimp only
  let b : Fin n := ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩
  change (hammingDist (orderedArc a b) y : ℤ) = _
  by_cases short : a.val+j<n
  · have eq : b.val=a.val+j := Nat.mod_eq_of_lt short
    have le : a≤b := by change a.val≤b.val; omega
    rw [orderedArc,if_pos le,block_distance hn y le,eq]
  · have eq : b.val+n=a.val+j := by
      change ((a.val+j)%n)+n = _
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have lt : b<a := by change b.val<a.val; omega
    have A := complementary_blocks b a y
    rw [block_distance hn y lt.le] at A
    rw [orderedArc,if_neg (not_le_of_gt lt),←eq,walk_period]
    omega

end HammingIntervals

/-! Counting cyclic binary intervals and the two constant words in the variation-two Hamming ball. -/

namespace HammingCardinality

open Finset OMA.S_mo_491521

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev Pair (n : ℕ) := Fin n × Fin n

def slice {n : ℕ} (a b : Fin n) (s : Fin 2) : Word n :=
  fun i => if a ≤ i ∧ i < b then 1-s else s

/-- Indicator of the forward cyclic interval [a,b); coincident endpoints denote the empty interval. -/
def arc {n : ℕ} (p : Pair n) : Word n :=
  if p.1 ≤ p.2 then slice p.1 p.2 0 else slice p.2 p.1 1

def tagWord {n : ℕ} : Fin 2 ⊕ Pair n → Word n
  | .inl s => fun _ => s
  | .inr p => arc p

def valid {n : ℕ} : Fin 2 ⊕ Pair n → Prop
  | .inl _ => True
  | .inr p => p.1 ≠ p.2

/-- The only input from the classification of words with at most two jumps. -/
def Classification (n : ℕ) : Prop :=
  Set.BijOn (@tagWord n) {t | valid t} {x | jumps x ≤ 2}

lemma arc_ordered {n : ℕ} (a b : Fin n) : arc (a,b) = HammingIntervals.orderedArc a b := rfl

private lemma arc_forward {n : ℕ} {a b : Fin n} (h : a < b) :
    arc (a,b) = HammingIntervals.block a b 0 := if_pos h.le

private lemma arc_backward {n : ℕ} {a b : Fin n} (h : b < a) :
    arc (a,b) = HammingIntervals.block b a 1 := if_neg (not_le_of_gt h)

private lemma arc_nonconstant {n : ℕ} {a b : Fin n} (hab : a≠b) (s : Fin 2) :
    arc (a,b) ≠ fun _ => s := by
  rcases lt_or_gt_of_ne hab with h|h
  · rw [arc_forward h]; exact HammingIntervals.block_nonconstant h _ _
  · rw [arc_backward h]; exact HammingIntervals.block_nonconstant h _ _

private lemma arc_unique {n : ℕ} {a b u v : Fin n} (ab : a≠b) (uv : u≠v)
    (e : arc (a,b) = arc (u,v)) : (a,b) = (u,v) := by
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne uv with g|g
  · rw [arc_forward h,arc_forward g] at e
    obtain ⟨rfl,rfl,_⟩ := HammingIntervals.block_unique h g _ _ e
    rfl
  · rw [arc_forward h,arc_backward g] at e
    exact absurd (HammingIntervals.block_unique h g _ _ e).2.2 (by decide)
  · rw [arc_backward h,arc_forward g] at e
    exact absurd (HammingIntervals.block_unique h g _ _ e).2.2 (by decide)
  · rw [arc_backward h,arc_backward g] at e
    obtain ⟨rfl,rfl,_⟩ := HammingIntervals.block_unique h g _ _ e
    rfl

theorem classification {n : ℕ} (hn : 0<n) : Classification n := by
  refine ⟨?_,?_,?_⟩
  · rintro (s|⟨a,b⟩) ht
    · exact (HammingIntervals.jumps_constant n s).le.trans (by decide)
    · rcases lt_or_gt_of_ne (show a≠b from ht) with h|h
      · change jumps (arc (a,b)) ≤ 2; rw [arc_forward h]; apply HammingIntervals.block_jumps
      · change jumps (arc (a,b)) ≤ 2; rw [arc_backward h]; apply HammingIntervals.block_jumps
  · rintro (s|⟨a,b⟩) ht (t|⟨u,v⟩) hu eq
    · exact congrArg Sum.inl (congrFun eq ⟨0,hn⟩)
    · exact absurd eq.symm (arc_nonconstant hu s)
    · exact absurd eq (arc_nonconstant ht t)
    · exact congrArg Sum.inr (arc_unique ht hu eq)
  · intro x hx
    rcases HammingIntervals.classify hn x hx with ⟨s,rfl⟩ | ⟨a,b,ab,eq⟩
    · exact ⟨.inl s,trivial,rfl⟩
    · let q : Fin 2 := x ⟨n-1,by omega⟩
      change x = HammingIntervals.block a b q at eq
      have bits (s : Fin 2) : s=0 ∨ s=1 := by fin_cases s <;> decide
      rcases bits q with h|h <;> rw [h] at eq
      · exact ⟨.inr (a,b),ab.ne,(arc_forward ab).trans eq.symm⟩
      · exact ⟨.inr (b,a),ab.ne', (arc_backward ab).trans eq.symm⟩

def ones {n : ℕ} (y : Word n) : ℕ := hammingDist (fun _ => 0) y

private lemma zero_dist {n : ℕ} (y : Word n) : hammingDist (fun _ => 0) y = ones y := rfl

def central {n : ℕ} (d : ℕ) (y : Word n) (p : Pair n) : Prop :=
  d < hammingDist (arc p) y ∧ hammingDist (arc p) y < n-d

def centralCount {n : ℕ} (d : ℕ) (y : Word n) : ℕ :=
  (univ.filter (fun p : Pair n => d < hammingDist (arc p) y ∧ hammingDist (arc p) y < n-d)).card

private lemma complement_dist {n : ℕ} (x y : Word n) :
    hammingDist x y + hammingDist (fun i => 1 - x i) y = n := by
  have bits (a b : Fin 2) : 1-a ≠ b ↔ ¬ (a ≠ b) := by
    fin_cases a <;> fin_cases b <;> decide
  simp only [hammingDist, bits]
  simpa using card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ y i)

lemma arc_diag {n : ℕ} (a : Fin n) : arc (a,a) = fun _ => 0 := by
  ext i
  simp [arc, slice]

lemma arc_swap {n : ℕ} (p : Pair n) (hp : p.1 ≠ p.2) :
    arc p.swap = fun i => 1 - arc p i := by
  rcases p with ⟨a,b⟩
  funext i
  rcases lt_or_gt_of_ne hp with h | h
  · by_cases hi : a ≤ i ∧ i < b <;> simp [arc, slice, h.le, not_le.mpr h, hi]
  · by_cases hi : b ≤ i ∧ i < a <;> simp [arc, slice, h.le, not_le.mpr h, hi]

private lemma volume_split {n d : ℕ} (y : Word n) (hc : Classification n) :
    volume n 2 d y =
      (univ.filter (fun s : Fin 2 => hammingDist (fun _ => s) y ≤ d)).card +
      (univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ hammingDist (arc p) y ≤ d)).card := by
  classical
  let V := univ.filter (fun t : Fin 2 ⊕ Pair n => valid t ∧ hammingDist (tagWord t) y ≤ d)
  have eq : V.card = volume n 2 d y := by
    unfold volume
    apply card_nbij tagWord
    · intro t ht
      obtain ⟨hv, hd⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _, hc.1 hv, hd⟩
    · intro t ht u hu he
      exact hc.2.1 (mem_filter.mp ht).2.1 (mem_filter.mp hu).2.1 he
    · intro x hx
      obtain ⟨hj, hd⟩ := (mem_filter.mp hx).2
      obtain ⟨t,ht,rfl⟩ := hc.2.2 hj
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht, hd⟩, rfl⟩
  rw [← eq]
  calc V.card = ∑ t : Fin 2 ⊕ Pair n, if valid t ∧ hammingDist (tagWord t) y ≤ d then 1 else 0 :=
          card_filter _ _
       _ = _ := by
         rw [Fintype.sum_sum_type]
         simp only [valid,tagWord,true_and,card_filter]
         congr 1
         apply sum_congr rfl
         intro i hi
         split
         · exact if_pos (by assumption)
         · exact if_neg (by assumption)

private def closePairs {n : ℕ} (d : ℕ) (y : Word n) :=
  univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ hammingDist (arc p) y ≤ d)

private def farPairs {n : ℕ} (d : ℕ) (y : Word n) :=
  univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ n-d ≤ hammingDist (arc p) y)

private lemma far_eq_close {n d : ℕ} (y : Word n) :
    (farPairs d y).card = (closePairs d y).card := by
  apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
  rintro ⟨a,b⟩
  change _ ↔ (b,a) ∈ closePairs d y
  simp only [farPairs, closePairs, mem_filter, mem_univ, true_and]
  by_cases h : a = b
  · simp [h]
  · have hs := arc_swap (a,b) h
    have hd := complement_dist (arc (a,b)) y
    rw [← hs] at hd
    change hammingDist (arc (a,b)) y + hammingDist (arc (b,a)) y = n at hd
    simpa only [h, Ne.symm h, ne_eq, not_false_eq_true, true_and] using
      (show n-d ≤ hammingDist (arc (a,b)) y ↔ hammingDist (arc (b,a)) y ≤ d by omega)

private lemma diag_card (n : ℕ) : (univ.filter (fun p : Pair n => p.1=p.2)).card = n := by
  apply Eq.trans (b := (univ : Finset (Fin n)).card)
  · apply card_nbij Prod.fst
    · simp
    · rintro ⟨a,b⟩ h ⟨c,e⟩ g eq
      have ab : a=b := (mem_filter.mp h).2
      have ce : c=e := (mem_filter.mp g).2
      change a=c at eq
      subst b e c
      rfl
    · intro a _
      exact ⟨(a,a),by simp,rfl⟩
  · simp

private lemma dist_constants {n : ℕ} (y : Word n) :
    ones y + hammingDist (fun _ => 1) y = n := by
  simpa [ones] using complement_dist (fun _ => 0) y

private lemma constants_in_ball {n d : ℕ} (hd : 2*d<n) (y : Word n) (hw : 2*ones y ≤ n) :
    (univ.filter (fun s : Fin 2 => hammingDist (fun _ => s) y ≤ d)).card =
      if ones y ≤ d then 1 else 0 := by
  have h := dist_constants y
  have h1 : ¬ hammingDist (fun _ => 1) y ≤ d := by omega
  rw [card_filter, Fin.sum_univ_two]
  by_cases hw' : ones y ≤ d <;> simp [zero_dist,h1,hw']

private lemma partition {n d : ℕ} (hd : 2*d<n) (y : Word n) :
    (closePairs d y).card + (farPairs d y).card + centralCount d y +
      (if d < ones y ∧ ones y < n-d then 0 else n) = n*n := by
  classical
  let M := univ.filter (fun p : Pair n => p.1=p.2 ∧ ¬ (d < ones y ∧ ones y < n-d))
  have eqM : M.card = if d < ones y ∧ ones y < n-d then 0 else n := by
    by_cases hw : d < ones y ∧ ones y < n-d
    · simp [M,hw]
    · simpa [M, hw] using diag_card n
  rw [← eqM]
  have all :
      (closePairs d y).card + (farPairs d y).card + centralCount d y + M.card =
          ∑ _ : Pair n, 1 := by
    simp only [closePairs, farPairs, centralCount, M, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases h : a = b
    · subst b
      simp only [ne_eq, not_true_eq_false, false_and, true_and, arc_diag, zero_dist, if_false, zero_add]
      by_cases hw : d < ones y ∧ ones y < n-d <;> simp [hw]
    · simp only [h, false_and, if_false, add_zero]
      split_ifs <;> omega
  simpa [Pair] using all

/-- Transfer of the two rooted-walk lower bounds, including all n zero-length arcs. -/
theorem upper_of_central {n d : ℕ} (hd : 2*d<n) (y : Word n) (hw : 2*ones y ≤ n)
    (hc : Classification n)
    (hcross : ones y ≤ d → n*(n-2*d-1) ≤ centralCount d y)
    (hmid : d < ones y → n*(n-2*d)-2 ≤ centralCount d y) :
    volume n 2 d y ≤ 1+n*d := by
  have hp := partition hd y
  rw [far_eq_close] at hp
  have hv := volume_split y (d := d) hc
  rw [constants_in_ball hd y hw] at hv
  change volume n 2 d y = (if ones y ≤ d then 1 else 0) + (closePairs d y).card at hv
  by_cases h : ones y ≤ d
  · have hx : ¬(d < ones y ∧ ones y < n-d) := by omega
    rw [if_neg hx] at hp
    rw [if_pos h] at hv
    have hs : n-2*d-1+1+2*d = n := by omega
    have he : n*(n-2*d-1) + n + 2*(n*d) = n*n := by
      calc _ = n*(n-2*d-1+1+2*d) := by ring
           _ = _ := by rw [hs]
    have hr := hcross h
    omega
  · have hx : d < ones y ∧ ones y < n-d := by omega
    rw [if_pos hx] at hp
    rw [if_neg h] at hv
    have hs : n-2*d+2*d = n := by omega
    have he : n*(n-2*d) + 2*(n*d) = n*n := by
      calc _ = n*(n-2*d+2*d) := by ring
           _ = _ := by rw [hs]
    have hr := hmid hx.1
    omega

private theorem card_by_root {n : ℕ} (hn : 0<n) (P : Pair n → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a : Fin n, (univ.filter (fun j : Fin n => P (a,a+j))).card := by
  let : NeZero n := ⟨by omega⟩
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [card_filter]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro j
  rfl

theorem centralCount_rooted {n d : ℕ} (hn : 0<n) (y : Word n) :
    centralCount d y = ∑ a : Fin n, (univ.filter (fun j : Fin n =>
      d < hammingDist (arc (a,a+j)) y ∧ hammingDist (arc (a,a+j)) y < n-d)).card :=
  card_by_root hn _

/-- The ordered endpoint count is precisely the rooted walk count over lengths 0,…,n−1. -/
theorem centralCount_walk {n d : ℕ} (hn : 0<n) (hd : d≤n) (y : Word n) :
    centralCount d y = ∑ a : Fin n, (univ.filter (fun j : Fin n =>
      let distance := HammingIntervals.weight y +
        (HammingIntervals.walk hn y (a.val+j.val) - HammingIntervals.walk hn y a.val)
      (d:ℤ) < distance ∧ distance < (n:ℤ)-d)).card := by
  rw [centralCount_rooted hn]
  apply sum_congr rfl
  intro a _
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  have h := HammingIntervals.arc_distance hn y a j.val j.isLt
  change (hammingDist (arc (a,a+j)) y : ℤ) = _ at h
  rw [← h]
  omega

private lemma one_root_dist {n : ℕ} (hn : 0<n) (a j : Fin n) :
    hammingDist (arc (a,a+j)) (fun _ => 1) = n-j.val := by
  have h := HammingIntervals.arc_distance hn (fun _ => 1) a j.val j.isLt
  change (hammingDist (arc (a,a+j)) (fun _=>1) : ℤ) = _ at h
  simp [HammingIntervals.weight,HammingIntervals.bitWeight,HammingIntervals.walk,
    HammingIntervals.increment] at h
  omega

private lemma lengths_in_ball {n d : ℕ} (hd : d≤n) :
    (univ.filter (fun j : Fin n => n-j.val ≤ d)).card = d := by
  calc _ = (Ico (n-d) n).card := by
           apply card_nbij Fin.val
           · intro j hj
             have near := (mem_filter.mp hj).2
             exact mem_Ico.mpr ⟨by omega,j.isLt⟩
           · intro a _ b _ eq; exact Fin.ext eq
           · intro b hb
             obtain ⟨lb,ub⟩ := mem_Ico.mp hb
             exact ⟨⟨b,ub⟩,mem_filter.mpr ⟨mem_univ _,by change n-b ≤ d; omega⟩,rfl⟩
       _ = d := by rw [Nat.card_Ico]; omega

/-- Exact constant-center volume for every radius strictly below half the word length. -/
theorem volume_one {n d : ℕ} (hd : 2*d<n) : volume n 2 d (fun _=>1) = 1+n*d := by
  have hn : 0<n := by omega
  let : NeZero n := ⟨by omega⟩
  have z : hammingDist (fun _ : Fin n=> (0:Fin 2)) (fun _=>1) = n := by simp [hammingDist]
  have constants : (univ.filter (fun s : Fin 2 => hammingDist (fun _ : Fin n=>s) (fun _=>1) ≤ d)).card=1 := by
    rw [card_filter, Fin.sum_univ_two]
    simp [z,show ¬n≤d by omega]
  rw [volume_split _ (classification hn), constants, card_by_root hn]
  have each (a : Fin n) : (univ.filter (fun j : Fin n =>
      a ≠ a+j ∧ hammingDist (arc (a,a+j)) (fun _=>1) ≤ d)).card=d := by
    apply Eq.trans (b:=(univ.filter (fun j:Fin n => n-j.val≤d)).card) _ (lengths_in_ball (by omega))
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,one_root_dist hn]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      intro same
      have zero : j=0 := by
        apply add_left_cancel (a:=a)
        simpa using same.symm
      subst j
      simp at h
      omega
  change 1 + (∑ a : Fin n, (univ.filter (fun j : Fin n =>
      a ≠ a+j ∧ hammingDist (arc (a,a+j)) (fun _=>1) ≤ d)).card) = _
  simp_rw [each]
  simp

/-- Bitwise complementation of the center preserves the volume. -/
theorem volume_flip {n k d : ℕ} (y : Word n) :
    volume n k d y = volume n k d (fun i=>1-y i) := by
  let F : Word n ≃ Word n := ⟨fun x i=>1-x i,fun x i=>1-x i,
    fun x=>by funext i; change 1-(1-x i)=x i; abel,
    fun x=>by funext i; change 1-(1-x i)=x i; abel⟩
  unfold volume
  apply card_equiv F
  intro x
  have ds : hammingDist (F x) (F y)=hammingDist x y :=
    hammingDist_comp (fun _ b => 1-b) (fun _ a b h => sub_right_injective h)
  have jp : jumps (F x)=jumps x := by
    unfold jumps
    change (univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ 1-x i ≠ 1-x j)).card = _
    simp only [ne_eq,sub_right_inj]
  change x ∈ univ.filter _ ↔ F x ∈ univ.filter (fun q : Word n=>jumps q≤k ∧ hammingDist q (F y)≤d)
  simp only [mem_filter,mem_univ,true_and,jp,ds]

theorem weight_flip {n : ℕ} (y : Word n) : ones y + ones (fun i=>1-y i) = n := by
  unfold ones
  rw [hammingDist_comm (fun _=>0) y,hammingDist_comm (fun _=>0) (fun i=>1-y i)]
  exact complement_dist y (fun _=>0)

/-- Reduction of the project inequality at variation two to the rooted central walk estimate. -/
theorem max_at_one_of_central {n d : ℕ} (hd : 2*d<n)
    (bound : ∀ y : Word n, 2*ones y ≤ n →
      (ones y ≤ d → n*(n-2*d-1) ≤ centralCount d y) ∧
      (d < ones y → n*(n-2*d)-2 ≤ centralCount d y)) (y : Word n) :
    volume n 2 d y ≤ volume n 2 d (fun _=>1) := by
  rw [volume_one hd]
  have small (x : Word n) (hx : 2*ones x≤n) : volume n 2 d x ≤ 1+n*d :=
    upper_of_central hd x hx (classification (by omega)) (bound x hx).1 (bound x hx).2
  by_cases hy : 2*ones y≤n
  · exact small y hy
  · rw [volume_flip y]
    have := weight_flip y
    exact small _ (by omega)

/-- A balanced center has two central constants, and all diagonal arcs are central. -/
theorem twice_volume_add_central {n h d : ℕ} (hn : n=2*h) (hd : d<h) (y : Word n)
    (hy : ones y=h) : 2*volume n 2 d y + centralCount d y = n*n := by
  have hs : 2*d<n := by omega
  have hw : 2*ones y≤n := by omega
  have mid : d < ones y ∧ ones y < n-d := by omega
  have hp := partition hs y
  rw [far_eq_close,if_pos mid] at hp
  have hv := volume_split y (d:=d) (classification (by omega))
  rw [constants_in_ball hs y hw,if_neg (by omega)] at hv
  change volume n 2 d y = 0+(closePairs d y).card at hv
  omega

theorem sparse_volume_central {n d : ℕ} (hd : 2*d<n) (y : Word n) (hy : ones y≤d) :
    2*volume n 2 d y + centralCount d y + n = 2+n*n := by
  have outside : ¬(d < ones y ∧ ones y < n-d) := by omega
  have p := partition hd y
  rw [far_eq_close,if_neg outside] at p
  have v := volume_split y (d:=d) (classification (by omega))
  rw [constants_in_ball hd y (by omega),if_pos hy] at v
  change volume n 2 d y = 1+(closePairs d y).card at v
  omega

theorem swap_dist_sum {n : ℕ} (a b : Fin n) (hab : a≠b) (y : Word n) :
    hammingDist (arc (a,b)) y + hammingDist (arc (b,a)) y=n := by
  change hammingDist (arc (a,b)) y + hammingDist (arc (a,b).swap) y=n
  rw [arc_swap (a,b) hab]
  exact complement_dist _ _

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521
open HammingIntervals (walk)

def heightAt {n : ℕ} (hn : 0<n) (y : Word n) (a : Fin n) : ℤ := walk hn y a.val

def visitedHeights {n : ℕ} (H : Fin n → ℤ) : Finset ℤ := univ.image H

def visits {n : ℕ} (H : Fin n → ℤ) (u : ℤ) : ℕ :=
  (univ.filter (fun a : Fin n => H a=u)).card

lemma visits_total {n : ℕ} (H : Fin n → ℤ) : (∑ u ∈ visitedHeights H, visits H u)=n := by
  simpa [visits,visitedHeights] using (card_eq_sum_card_image H univ).symm

lemma visits_pos {n : ℕ} (H : Fin n → ℤ) {u : ℤ} (hu : u∈visitedHeights H) : 0<visits H u := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma equal_pairs_count {n : ℕ} (H : Fin n → ℤ) :
    (univ.filter (fun p : Pair n => H p.1=H p.2)).card =
      ∑ u ∈ visitedHeights H, (visits H u)^2 := by
  let S := univ.filter (fun p : Pair n => H p.1=H p.2)
  let T (u : ℤ) := univ.filter (fun a : Fin n => H a=u)
  have into : (S : Set (Pair n)).MapsTo (fun p=>H p.1) (visitedHeights H) :=
    fun p _=>mem_image_of_mem _ (mem_univ p.1)
  change S.card = _
  rw [card_eq_sum_card_fiberwise into]
  apply sum_congr rfl
  intro u _
  have fiber : S.filter (fun p=>H p.1=u) = T u ×ˢ T u := by
    ext ⟨a,b⟩
    simp only [S,T,mem_filter,mem_univ,true_and,mem_product]
    exact ⟨fun ⟨ab,au⟩=>⟨au,ab.symm.trans au⟩, fun ⟨au,bu⟩=>⟨au.trans bu.symm,au⟩⟩
  rw [fiber,card_product,pow_two]
  rfl

lemma balanced_arc_distance {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (a b : Fin n) :
    (hammingDist (arc (a,b)) y : ℤ) = h + (heightAt hp y b - heightAt hp y a) := by
  have w : HammingIntervals.weight y = h := by
    rw [← HammingIntervals.zero_weight]
    exact_mod_cast hy
  change (hammingDist (HammingIntervals.orderedArc a b) y : ℤ) = _
  by_cases ab : a≤b
  · rw [HammingIntervals.orderedArc, if_pos ab,HammingIntervals.block_distance hp y ab,w]
    rfl
  · have ba := le_of_lt (lt_of_not_ge ab)
    have c := HammingIntervals.complementary_blocks b a y
    rw [HammingIntervals.block_distance hp y ba,w] at c
    rw [HammingIntervals.orderedArc,if_neg ab]
    unfold heightAt
    omega

theorem balanced_centralCount {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    centralCount (h-1) y = ∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u)^2 := by
  rw [←equal_pairs_count]
  unfold centralCount
  congr 1
  ext ⟨a,b⟩
  simp only [mem_filter,mem_univ,true_and]
  have := balanced_arc_distance hn hp y hy a b
  omega

private lemma square_choose (m : ℕ) : m^2 = m+2*m.choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith

lemma visits_squares {n : ℕ} (H : Fin n → ℤ) :
    (∑ u ∈ visitedHeights H, (visits H u)^2) = n + 2*∑ u ∈ visitedHeights H, (visits H u).choose 2 := by
  simp_rw [square_choose]
  rw [sum_add_distrib,←mul_sum,visits_total]

lemma remove_first_visit {n : ℕ} (H : Fin n→ℤ) :
    (∑ u ∈ visitedHeights H, (visits H u).choose 2) + (visitedHeights H).card =
     n + ∑ u ∈ visitedHeights H, (visits H u-1).choose 2 := by
  calc _ = (∑ u ∈ visitedHeights H, visits H u) +
          ∑ u ∈ visitedHeights H, (visits H u-1).choose 2 := by
         rw [card_eq_sum_ones,←sum_add_distrib,←sum_add_distrib]
         apply sum_congr rfl
         intro u hu
         have hp := visits_pos H hu
         generalize visits H u = m at *
         cases m with
         | zero => omega
         | succ m => simp [Nat.choose_succ_succ,add_comm,add_left_comm,add_assoc]
       _ = _ := by rw [visits_total]

theorem balanced_deficit_pairs {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
      1-(h:ℤ)+(∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u).choose 2 : ℕ) := by
  have count := twice_volume_add_central hn (show h-1<h by omega) y hy
  rw [balanced_centralCount hn hp y hy,visits_squares] at count
  zify at count hn
  push_cast
  nlinarith [congrArg (fun t : ℤ=>t*(n:ℤ)) hn]

theorem balanced_deficit_profile {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
      1+(h:ℤ)-(visitedHeights (heightAt hp y)).card+
       (∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u-1).choose 2 : ℕ) := by
  rw [balanced_deficit_pairs hn hp y hy]
  have t := remove_first_visit (heightAt hp y)
  omega

theorem balanced_deficit_span {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (R : ℤ) (range_card : ((visitedHeights (heightAt hp y)).card : ℤ)=R+1) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
       (h:ℤ)-R+(∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u-1).choose 2 : ℕ) := by
  rw [balanced_deficit_profile hn hp y hy,range_card]
  ring

end HammingCardinality

namespace HammingFold
open Finset

private lemma twice_choose (m : ℕ) : m^2=m+2*m.choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

private lemma twice_product (a b : ℕ) : 2*(a*b)≤a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma level_budget (a b : ℕ) (a0 : 0<a) (b0 : 0<b) :
    a^2+b^2+(a+b-2) ≤ 2*(a+b).choose 2 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have h := twice_choose (a+1+(b+1))
      have e : a+1+(b+1)-2=a+b := by omega
      rw [e]
      nlinarith [Nat.zero_le (a*b)]

private lemma reflected_sum (R : ℕ) (f : ℕ→ℕ) :
    (∑ u ∈ Ioo 0 R, f (R-u)) = ∑ u ∈ Ioo 0 R, f u := by
  have self (u : ℕ) (hu : u ∈ Ioo 0 R) : R-u∈Ioo 0 R := by
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hu
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have inv (u : ℕ) (hu : u ∈ Ioo 0 R) : R-(R-u)=u := by
    have := (mem_Ioo.mp hu).2
    omega
  exact sum_nbij' (fun u=>R-u) (fun u=>R-u) self self inv inv (fun _ _=>rfl)

/-- Folding one crossing path cannot increase the central pair count. -/
theorem folded_count_le (R : ℕ) (A B c : ℕ → ℕ) (hR : 2≤R)
    (pos : ∀ u ∈ Ioo 0 R, 0<A u ∧ 0<B u)
    (splitCount : ∀ u ∈ Ioo 0 R, c u=A u+B u)
    (endpoint2 : R=2 → c 1=c 0+c R)
    (endpoints : 3≤R → c 0+1≤c 1 ∧ c R+1≤c (R-1)) :
    c 0*c R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(c 0).choose 2+(c R).choose 2+∑ u ∈ Ioo 0 R, (c u).choose 2 := by
  have reflect : 2*(∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      (∑ u ∈ Ioo 0 R, (A u)^2) + (∑ u ∈ Ioo 0 R, (B u)^2) := by
    rw [←reflected_sum R (fun u=>(B u)^2),mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun u _=>twice_product (A u) (B (R-u)))
  have budget : (∑ u ∈ Ioo 0 R, (A u)^2)+(∑ u ∈ Ioo 0 R, (B u)^2)+
      (∑ u ∈ Ioo 0 R, (c u-2)) ≤ 2*(∑ u ∈ Ioo 0 R, (c u).choose 2) := by
    calc _ = ∑ u ∈ Ioo 0 R, ((A u)^2+(B u)^2+(c u-2)) := by simp only [sum_add_distrib]
         _ ≤ _ := by
           rw [mul_sum]
           apply sum_le_sum
           intro u hu
           rw [splitCount u hu]
           exact level_budget (A u) (B u) (pos u hu).1 (pos u hu).2
  have reserve : c 0+c R ≤ 2 + ∑ u ∈ Ioo 0 R, (c u-2) := by
    by_cases e : R=2
    · subst R
      rw [show Ioo 0 2 = ({1}:Finset ℕ) by decide,sum_singleton]
      have := endpoint2 rfl
      omega
    · have h3 : 3≤R := by omega
      obtain ⟨lo,hi⟩ := endpoints h3
      have subset : ({1,R-1} : Finset ℕ) ⊆ Ioo 0 R := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact mem_Ioo.mpr ⟨by omega,by omega⟩
        · rw [mem_singleton.mp hu]
          exact mem_Ioo.mpr ⟨by omega,by omega⟩
      have portion := sum_le_sum_of_subset_of_nonneg (f:=fun u=>c u-2) subset (by intros; omega)
      simp [show (1:ℕ)≠R-1 by omega] at portion
      omega
  have endSq := twice_product (c 0) (c R)
  have l := twice_choose (c 0)
  have r := twice_choose (c R)
  omega

end HammingFold

namespace HammingFold
open Finset Fin.NatCast

/-- Number of cyclic sample times at an integral height. -/
def samples {n : ℕ} (H : Fin n→ℕ) (u : ℕ) : ℕ := (univ.filter (fun i=>H i=u)).card

/-- A nonnegative closed nearest-neighbor walk reaching levels 0 and 2 has a 2-to-1 edge. -/
private lemma down_to_one {n : ℕ} [NeZero n] (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bottom : ∃ i, H i=0) (high : ∃ i, 2 ≤ H i) :
    ∃ i, H i=2 ∧ H (i+1)=1 := by
  obtain ⟨a,ha⟩ := high
  obtain ⟨b,hb⟩ := bottom
  let q (k : ℕ) := a + (k : Fin n)
  have attain : ∃ k, H (q k) ≤ 1 := by
    refine ⟨(b-a).val,?_⟩
    simp [q,hb]
  let m := Nat.find attain
  have low : H (q m) ≤ 1 := Nat.find_spec attain
  have pos : 0 < m := by
    by_contra! he
    have eq : m=0 := by omega
    simp [eq,q] at low
    omega
  have prev : ¬ H (q (m-1)) ≤ 1 := Nat.find_min attain (show m-1 < m by omega)
  have shift : q (m-1)+1=q m := by
    change (a+((m-1:ℕ):Fin n))+1 = a+(m:Fin n)
    rw [add_assoc,←Nat.cast_one (R:=Fin n),←Nat.cast_add,show m-1+1=m by omega]
  have e := step (q (m-1))
  rw [shift] at e
  exact ⟨q (m-1),by omega,by rw [shift]; omega⟩

private lemma shift_sum {n : ℕ} [NeZero n] (f : Fin n→ℕ) :
    ∑ i : Fin n, f (i+1) = ∑ i : Fin n, f i :=
  Equiv.sum_comp (Equiv.addRight (1:Fin n)) f

private lemma more_at_one {n : ℕ} [NeZero n] (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bottom : ∃ i, H i=0) (high : ∃ i, 2 ≤ H i) :
    samples H 0+1 ≤ samples H 1 := by
  obtain ⟨q,hq,hs⟩ := down_to_one H step bottom high
  unfold samples
  rw [card_filter,card_filter,←shift_sum (fun i=>if H i=1 then 1 else 0)]
  have bump : (∑ i : Fin n, if i=q then 1 else 0)=1 := by simp
  conv_lhs => rhs; rw [←bump]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases same : i=q
  · subst i; simp [hq,hs]
  · have s := step i
    split_ifs <;> omega

/-- Endpoint incidence constraints for every cyclic nearest-neighbor walk spanning [0,R]. -/
theorem endpoint_incidence {n : ℕ} [NeZero n] (R : ℕ) (hR : 2 ≤ R) (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bound : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R) :
    (R=2 → samples H 1=samples H 0+samples H R) ∧
      (3 ≤ R → samples H 0+1 ≤ samples H 1 ∧ samples H R+1 ≤ samples H (R-1)) := by
  constructor
  · rintro rfl
    unfold samples
    rw [card_filter,card_filter,card_filter,←shift_sum (fun i=>if H i=1 then 1 else 0),←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have s := step i
    have a := bound i
    have b := bound (i+1)
    split_ifs <;> omega
  · intro _
    have high : ∃ i, 2 ≤ H i := by obtain ⟨i,hi⟩ := top; exact ⟨i,by omega⟩
    refine ⟨more_at_one H step bottom high,?_⟩
    let G (i : Fin n) := R-H i
    have rev (i : Fin n) : G (i+1)=G i+1 ∨ G i=G (i+1)+1 := by
      have s := step i
      have a := bound i
      have b := bound (i+1)
      unfold G; omega
    have g0 : ∃ i, G i=0 := by
      obtain ⟨i,hi⟩ := top; exact ⟨i,by simp [G,hi]⟩
    have g2 : ∃ i, 2 ≤ G i := by
      obtain ⟨i,hi⟩ := bottom; exact ⟨i,by simpa [G,hi] using hR⟩
    have gr := more_at_one G rev g0 g2
    have reflect (u : ℕ) (hu : u ≤ R) : samples G u=samples H (R-u) := by
      unfold samples
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and,G]
      have := bound i
      omega
    simpa only [reflect 0 (by omega),reflect 1 (by omega),Nat.sub_zero] using gr

theorem folded_walk_count_le {n : ℕ} [NeZero n] (R : ℕ) (hR : 2 ≤ R) (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bound : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R)
    (A B : ℕ→ℕ) (pos : ∀ u ∈ Ioo 0 R, 0 < A u ∧ 0 < B u)
    (splitCount : ∀ u ∈ Ioo 0 R, samples H u=A u+B u) :
    samples H 0*samples H R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(samples H 0).choose 2+(samples H R).choose 2+
      ∑ u ∈ Ioo 0 R, (samples H u).choose 2 := by
  obtain ⟨e2,e3⟩ := endpoint_incidence R hR H step bound bottom top
  exact folded_count_le R A B (samples H) hR pos splitCount e2 e3

end HammingFold

namespace HammingCardinality
open Finset HammingIntervals

lemma balanced_height_step {n h : ℕ} [NeZero n] (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (i : Fin n) :
    heightAt hp y (i+1)=heightAt hp y i+1 ∨ heightAt hp y i=heightAt hp y (i+1)+1 := by
  have w : weight y=h := by rw [←zero_weight]; exact_mod_cast hy
  have period := walk_period hp y 0
  simp only [zero_add] at period
  have closed : walk hp y n=walk hp y 0 := by omega
  have one : (1:Fin n).val=1 := by
    change 1 % n=1
    exact Nat.mod_eq_of_lt (by omega)
  have idx : (i+1).val=(i.val+1)%n := by rw [Fin.val_add,one]
  have eq : walk hp y (i+1).val=walk hp y (i.val+1) := by
    rw [idx]
    by_cases short : i.val+1 < n
    · rw [Nat.mod_eq_of_lt short]
    · rw [show i.val+1=n by omega,Nat.mod_self]
      exact closed.symm
  simpa only [heightAt,eq] using walk_step hp y i.val

/-- Endpoint incidence holds for the actual centered prefix heights of each balanced binary word. -/
theorem balanced_height_incidence {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (hR : 2 ≤ R) (L : ℤ)
    (bounds : ∀ i, L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R)
    (lo : ∃ i, heightAt hp y i=L) (hi : ∃ i, heightAt hp y i=L+R) :
    let c := fun u : ℕ => visits (heightAt hp y) (L+u)
    (R=2 → c 1=c 0+c R) ∧ (3 ≤ R → c 0+1 ≤ c 1 ∧ c R+1 ≤ c (R-1)) := by
  let : NeZero n := ⟨by omega⟩
  let H (i : Fin n) := (heightAt hp y i-L).toNat
  have val (i : Fin n) : (H i : ℤ)=heightAt hp y i-L := by
    exact Int.toNat_of_nonneg (by have := (bounds i).1; omega)
  have s (i : Fin n) : H (i+1)=H i+1 ∨ H i=H (i+1)+1 := by
    have st := balanced_height_step hn hp y hy i
    have v1 := val i
    have v2 := val (i+1)
    omega
  have cap (i : Fin n) : H i ≤ R := by have := val i; have := (bounds i).2; omega
  have bot : ∃ i, H i=0 := by obtain ⟨i,q⟩ := lo; exact ⟨i,by have := val i; omega⟩
  have top : ∃ i, H i=R := by obtain ⟨i,q⟩ := hi; exact ⟨i,by have := val i; omega⟩
  have counted (u : ℕ) : HammingFold.samples H u=visits (heightAt hp y) (L+u) := by
    unfold HammingFold.samples visits
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    have := val i
    omega
  simpa only [counted] using HammingFold.endpoint_incidence R hR H s cap bot top

theorem balanced_folded_count {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (hR : 2 ≤ R) (L : ℤ)
    (bounds : ∀ i, L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R)
    (lo : ∃ i, heightAt hp y i=L) (hi : ∃ i, heightAt hp y i=L+R)
    (A B : ℕ→ℕ) (pos : ∀ u ∈ Ioo 0 R, 0 < A u ∧ 0 < B u)
    (splitCount : ∀ u ∈ Ioo 0 R, visits (heightAt hp y) (L+u)=A u+B u) :
    let c := fun u : ℕ => visits (heightAt hp y) (L+u)
    c 0*c R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(c 0).choose 2+(c R).choose 2+∑ u ∈ Ioo 0 R, (c u).choose 2 := by
  obtain ⟨e2,e3⟩ := balanced_height_incidence hn hp y hy hR L bounds lo hi
  exact HammingFold.folded_count_le R A B _ hR pos splitCount e2 e3

end HammingCardinality

namespace HammingFold
open Finset

def partAt {n : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (u : ℕ) :=
  C.filter (fun i => H i=u)

def allAt {n : ℕ} (H : Fin n → ℕ) (u : ℕ) :=
  univ.filter (fun i => H i=u)

/-- Cut the word at its minimum and maximum and reverse the signs on the returning segment. -/
def foldedHeight {n : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (R : ℕ) (i : Fin n) : ℕ :=
  if i∈C then H i else 2*R-H i

def middleIncreasing {n : ℕ} (W : Fin n → ℕ) (R : ℕ) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ W p.1+R=W p.2)

lemma middle_interior_filter {n R : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (u : ℕ)
    (hu : u ∈ Ioo 0 R) (bound : ∀ i, H i ≤ R) :
    (middleIncreasing (foldedHeight H C R) R).filter (fun p => H p.1=u) ⊆
      partAt H C u ×ˢ partAt H (univ\C) (R-u) := by
  intro p hp
  obtain ⟨hm,hpU⟩ := mem_filter.mp hp
  have diff := (mem_filter.mp hm).2.2
  have p1 := bound p.1
  have p2 := bound p.2
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hu
  unfold foldedHeight at diff
  unfold partAt
  simp only [mem_product,mem_filter,mem_sdiff,mem_univ,true_and]
  by_cases a : p.1∈C <;> by_cases b : p.2∈C <;> simp [a,b] at diff ⊢ <;> omega

lemma endpoint_pair {n R : ℕ} (hr : 0<R) (H : Fin n → ℕ) (C : Finset (Fin n))
    (bounded : ∀ i, H i ≤ R) {p : Fin n × Fin n}
    (hm : p∈middleIncreasing (foldedHeight H C R) R)
    (endpt : H p.1=0 ∨ H p.1=R) :
    (H p.1=0 ∧ H p.2=R) ∨ (H p.1=R ∧ H p.2=0) := by
  have b := bounded p.2
  have diff := (mem_filter.mp hm).2.2
  unfold foldedHeight at diff
  split_ifs at diff <;> omega

lemma folded_pair_upper {n R : ℕ} (hr : 0<R) (H : Fin n → ℕ) (C : Finset (Fin n))
    (bounded : ∀ i, H i ≤ R) :
    (middleIncreasing (foldedHeight H C R) R).card ≤
      (allAt H 0).card*(allAt H R).card+
        ∑ u ∈ Ioo 0 R, (partAt H C u).card*(partAt H (univ\C) (R-u)).card := by
  classical
  let M := middleIncreasing (foldedHeight H C R) R
  let E := M.filter (fun p => H p.1=0 ∨ H p.1=R)
  let I := M.filter (fun p => ¬ (H p.1=0 ∨ H p.1=R))
  have halves : E.card+I.card=M.card :=
    card_filter_add_card_filter_not (s:=M) (fun p => H p.1=0 ∨ H p.1=R)
  let orient (p : Fin n × Fin n) := if H p.1=0 then p else p.swap
  have ebd : E.card ≤ (allAt H 0 ×ˢ allAt H R).card := by
    apply card_le_card_of_injOn orient
    · intro p hp
      obtain ⟨hm,alt⟩ := mem_filter.mp hp
      have ends := endpoint_pair hr H C bounded hm alt
      change orient p ∈ allAt H 0 ×ˢ allAt H R
      simp only [orient,allAt,mem_product,mem_filter,mem_univ,true_and]
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · simp [a,b]
      · simp [a,hr.ne',b]
    · intro p hp q hq eq
      have pl := (mem_filter.mp (mem_filter.mp hp).1).2.1
      have ql := (mem_filter.mp (mem_filter.mp hq).1).2.1
      change p.1 < p.2 at pl
      change q.1 < q.2 at ql
      dsimp only [orient] at eq
      split_ifs at eq with a b b
      · exact eq
      · have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change p.1=q.2 at e1; change p.2=q.1 at e2; omega
      · have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change p.2=q.1 at e1; change p.1=q.2 at e2; omega
      · exact congrArg Prod.swap eq
  rw [card_product] at ebd
  have rangeH (p : Fin n × Fin n) (hp : p∈I) : H p.1∈Ioo 0 R := by
    have h := (mem_filter.mp hp).2
    change ¬(H p.1=0 ∨ H p.1=R) at h
    have := bounded p.1
    exact mem_Ioo.mpr (by omega)
  have ibd : I.card ≤ ∑ u ∈ Ioo 0 R, (partAt H C u).card*(partAt H (univ\C) (R-u)).card := by
    rw [card_eq_sum_card_fiberwise (f:=fun p : Fin n × Fin n => H p.1) rangeH]
    apply sum_le_sum; intro u hu
    rw [←card_product]
    apply card_le_card
    intro p hp
    obtain ⟨hI,hU⟩ := mem_filter.mp hp
    exact middle_interior_filter H C u hu bounded (mem_filter.mpr ⟨(mem_filter.mp hI).1,hU⟩)
  change M.card ≤ _
  omega
end HammingFold

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingFold

theorem sparse_central_count {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hr : 0<R)
    (z : Word n) (hz : ones z+R=h) (W : Fin n→ℕ) (K : ℤ)
    (translate : ∀ i, heightAt hp z i=K+W i) :
    centralCount (h-1) z=2*(middleIncreasing W R).card := by
  let S := univ.filter (fun p : Pair n =>
    h-1 < hammingDist (arc p) z ∧ hammingDist (arc p) z < n-(h-1))
  have ch (a b : Fin n) : (a,b)∈S ↔ hammingDist (arc (a,b)) z=h := by
    simp only [S,mem_filter,mem_univ,true_and]
    omega
  have no_diag (a : Fin n) : (a,a)∉S := by
    intro e
    have e' := (ch a a).mp e
    rw [arc_diag] at e'
    change ones z=h at e'
    omega
  have swap {a b : Fin n} (e : a≠b) : (a,b)∈S ↔ (b,a)∈S := by
    rw [ch,ch]
    have := swap_dist_sum a b e z
    omega
  have forward (a b : Fin n) (ab : a<b) : (a,b)∈S ↔ W a+R=W b := by
    rw [ch]
    have dw := HammingIntervals.block_distance hp z ab.le
    change (hammingDist (HammingIntervals.block a b 0) z : ℤ) =
      HammingIntervals.weight z + (heightAt hp z b - heightAt hp z a) at dw
    change hammingDist (HammingIntervals.orderedArc a b) z=h ↔ _
    rw [HammingIntervals.orderedArc,if_pos ab.le]
    rw [translate,translate] at dw
    have w : (ones z:ℤ)=HammingIntervals.weight z := HammingIntervals.zero_weight z
    omega
  have left : S.filter (fun p=>p.1<p.2) = middleIncreasing W R := by
    ext ⟨a,b⟩
    simp only [middleIncreasing,mem_filter,mem_univ,true_and]
    by_cases ab : a<b
    · exact ⟨fun h=>⟨ab,(forward a b ab).mp h.1⟩,fun h=>⟨(forward a b ab).mpr h.2,ab⟩⟩
    · simp [ab]
  have halves : (S.filter (fun p=>¬p.1<p.2)).card=(S.filter (fun p=>p.1<p.2)).card := by
    apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
    rintro ⟨a,b⟩
    change ((a,b)∈S.filter _) ↔ ((b,a)∈S.filter _)
    simp only [mem_filter]
    by_cases same : a=b
    · subst b; simp [no_diag]
    · change ((a,b)∈S ∧ ¬a<b) ↔ ((b,a)∈S ∧ b<a)
      rw [swap same]
      exact and_congr_right (fun _ => by rcases lt_or_gt_of_ne same with q|q <;> simp [q,not_lt_of_ge q.le])
  have total := card_filter_add_card_filter_not (s:=S) (fun p=>p.1<p.2)
  rw [halves,left] at total
  change S.card=_
  omega

/-- The volume correction for a translated unbalanced walk counts increasing pairs a<b. -/
theorem sparse_volume_crossing {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hr : 0<R)
    (z : Word n) (hz : ones z+R=h) (W : Fin n→ℕ) (K : ℤ)
    (translate : ∀ i, heightAt hp z i=K+W i) :
    volume n 2 (h-1) z+(middleIncreasing W R).card=1+n*(n-1)/2 := by
  have v := sparse_volume_central (n:=n) (d:=h-1) (by omega) z (by omega)
  rw [sparse_central_count hn hp hr z hz W K translate] at v
  have e : n*(n-1)+n=n*n := by
    calc _ = n*(n-1+1) := by ring
         _ = _ := by rw [show n-1+1=n by omega]
  omega

theorem balanced_volume_collision {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    volume n 2 (h-1) y + (1+∑ u ∈ visitedHeights (heightAt hp y),
      (visits (heightAt hp y) u).choose 2) = 1+n*(n-1)/2 := by
  have v := twice_volume_add_central hn (show h-1<h by omega) y hy
  rw [balanced_centralCount hn hp y hy,visits_squares] at v
  have e : n*(n-1)+n=n*n := by
    calc _ = n*(n-1+1) := by ring
         _ = _ := by rw [show n-1+1=n by omega]
  omega

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingFold

private lemma part_count {n : ℕ} (H : Fin n→ℕ) (C : Finset (Fin n)) (u : ℕ) :
    (allAt H u).card=(partAt H C u).card+(partAt H (univ\C) u).card := by
  have lhs : (allAt H u).filter (fun i=>i∈C)=partAt H C u := by
    ext i; simp [allAt,partAt,and_comm]
  have rhs : (allAt H u).filter (fun i=>¬i∈C)=partAt H (univ\C) u := by
    ext i; simp [allAt,partAt,and_comm]
  have eq := card_filter_add_card_filter_not (s:=allAt H u) (fun i=>i∈C)
  rwa [lhs,rhs,eq_comm] at eq

private lemma profile_segments {R : ℕ} (hr : 0<R) (f : ℕ→ℕ) :
    ∑ u ∈ Icc 0 R, f u = f 0+f R+∑ u ∈ Ioo 0 R, f u := by
  have sets : Icc 0 R=insert 0 (insert R (Ioo 0 R)) := by
    ext u
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [sets,sum_insert (by simp [hr.ne]),sum_insert (by simp)]
  omega

/-- Folding a crossing phase of a balanced center weakly increases the actual project volume. -/
theorem volume_after_fold {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hR : 2 ≤ R)
    (y z : Word n) (hy : ones y=h) (hz : ones z+R=h)
    (H : Fin n→ℕ) (C : Finset (Fin n)) (e : Fin n ≃ Fin n) (L K : ℤ)
    (orig : ∀ i, heightAt hp y (e i)=L+H i)
    (post : ∀ i, heightAt hp z i=K+foldedHeight H C R i)
    (cap : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R)
    (phases : ∀ u ∈ Ioo 0 R, (partAt H C u).Nonempty ∧ (partAt H (univ\C) u).Nonempty) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) z := by
  let J := heightAt hp y
  let F (u : ℕ) : ℤ := L+u
  have translate (i : Fin n) : J (e i)=F (H i) := orig i
  have pos (u : ℕ) (hu : u∈Ioo 0 R) :=
    And.intro (card_pos.mpr (phases u hu).1) (card_pos.mpr (phases u hu).2)
  have level (u : ℕ) (hu : u∈Icc 0 R) : ∃ i, H i=u := by
    by_cases z0 : u=0
    · simpa [z0] using bottom
    by_cases zR : u=R
    · simpa [zR] using top
    have inR := (mem_Icc.mp hu).2
    obtain ⟨i,hi⟩ := (phases u (mem_Ioo.mpr (by omega))).1
    exact ⟨i,(mem_filter.mp hi).2⟩
  have visited : visitedHeights J = (Icc 0 R).image F := by
    ext s
    constructor
    · intro sM
      obtain ⟨q,_,rfl⟩ := mem_image.mp sM
      obtain ⟨i,rfl⟩ := e.surjective q
      exact mem_image.mpr ⟨H i,mem_Icc.mpr ⟨Nat.zero_le _,cap i⟩,(translate i).symm⟩
    · intro sM
      obtain ⟨u,hu,rfl⟩ := mem_image.mp sM
      obtain ⟨i,eq⟩ := level u hu
      exact mem_image.mpr ⟨e i,mem_univ _,(translate i).trans (congrArg F eq)⟩
  have corr (u : ℕ) : visits J (F u)=(allAt H u).card := by
    symm
    apply card_equiv e
    intro i
    simp only [allAt,mem_filter,mem_univ,true_and,translate,F]
    omega
  have profile : (∑ u ∈ visitedHeights J, (visits J u).choose 2) =
      ((allAt H 0).card).choose 2+((allAt H R).card).choose 2+
        ∑ u ∈ Ioo 0 R, ((allAt H u).card).choose 2 := by
    rw [visited,sum_image]
    · simp_rw [corr]
      exact profile_segments (by omega) _
    · intro a _ b _ eq
      change L+(a:ℤ)=L+(b:ℤ) at eq
      omega
  have boundY (i : Fin n) : L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [orig]; have := cap j; omega
  have minY : ∃ i, heightAt hp y i=L := by
    obtain ⟨i,hi⟩ := bottom; exact ⟨e i,by simp [orig,hi]⟩
  have maxY : ∃ i, heightAt hp y i=L+R := by
    obtain ⟨i,hi⟩ := top; exact ⟨e i,by simp [orig,hi]⟩
  have count (u : ℕ) : visits (heightAt hp y) (L+u)=(allAt H u).card := corr u
  have q := balanced_folded_count hn hp y hy hR L boundY minY maxY
    (fun u=>(partAt H C u).card) (fun u=>(partAt H (univ\C) u).card) pos
    (fun u _=>(count u).trans (part_count H C u))
  dsimp only at q
  simp only [count] at q
  have f := folded_pair_upper (by omega : 0<R) H C cap
  have yv := balanced_volume_collision hn hp y hy
  have zv := sparse_volume_crossing hn hp (by omega : 0<R) z hz _ K post
  change volume n 2 (h-1) y + (1+∑ u ∈ visitedHeights J, (visits J u).choose 2)=_ at yv
  rw [profile] at yv
  omega

end HammingCardinality

namespace HammingFold
open Finset HammingIntervals

def foldWord {n : ℕ} (s : Fin n) (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i<s then y i else 1-y i

def ascending {n : ℕ} (s : Fin n) := univ.filter (fun i : Fin n => i<s)

lemma change_increment (z : Fin 2) : increment (1-z) = -increment z := by fin_cases z <;> decide

lemma exact_step {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) {k : ℕ} (hk : k<n) :
    walk hn y (k+1) = walk hn y k + increment (y ⟨k,hk⟩) := by
  unfold walk; rw [sum_range_succ]; simp [Nat.mod_eq_of_lt hk]

lemma folded_walk {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (s : Fin n) (k : ℕ) (hk : k≤n) :
    walk hn (foldWord s y) k =
      if k<s.val then walk hn y k else 2*walk hn y s.val - walk hn y k := by
  induction k with
  | zero =>
    by_cases pos : 0<s.val
    · simp [pos,walk]
    · have eq : s.val=0 := by omega
      simp [eq,walk]
  | succ k ih =>
    have kn : k<n := by omega
    rw [exact_step hn (foldWord s y) kn,ih kn.le,exact_step hn y kn]
    change (if k < s.val then _ else _) + increment
      (if (⟨k,kn⟩ : Fin n) < s then y ⟨k,kn⟩ else 1-y ⟨k,kn⟩) = _
    by_cases ks : k < s.val
    · have less : (⟨k,kn⟩ : Fin n) < s := ks
      rw [if_pos ks,if_pos less]
      by_cases k1 : k+1 < s.val
      · rw [if_pos k1]
      · have eq : k+1=s.val := by omega
        have edge := exact_step hn y kn
        rw [eq] at edge
        rw [if_neg k1]; omega
    · have ge : ¬ (⟨k,kn⟩ : Fin n) < s := ks
      rw [if_neg ks,if_neg ge,change_increment,if_neg (show ¬ k+1<s.val by omega)]
      ring

lemma folded_weight {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Fin n→Fin 2)
    (hy : weight y=h) (s : Fin n) (height : walk hp y s.val=R) :
    weight (foldWord s y) + R = h := by
  have both := folded_walk hp y s n le_rfl
  rw [if_neg (by omega),height,net_weight hp y,net_weight hp (foldWord s y),hy] at both
  omega

lemma folded_at {n R : ℕ} (hp : 0<n) (y : Fin n→Fin 2) (s : Fin n)
    (height : walk hp y s.val=R) (bounded : ∀ i : Fin n, 0≤walk hp y i.val ∧ walk hp y i.val≤R)
    (i : Fin n) :
    walk hp (foldWord s y) i.val =
      (foldedHeight (fun j : Fin n => (walk hp y j.val).toNat) (ascending s) R i : ℕ) := by
  rw [folded_walk hp y s _ i.isLt.le]
  simp only [foldedHeight,ascending,mem_filter,mem_univ,true_and,height]
  have b := bounded i
  by_cases cut : i<s
  · rw [if_pos cut, if_pos (show i.val<s.val from cut)]
    omega
  · rw [if_neg cut, if_neg (show ¬ i.val<s.val from cut)]
    omega

lemma attain_interval (W : ℕ → ℤ) (step : ∀ j, W (j+1)≤W j+1) (u : ℤ) (a len : ℕ)
    (start : W a≤u) (finish : u≤W (a+len)) :
    ∃ k, a≤k ∧ k≤a+len ∧ W k=u := by
  induction len with
  | zero => exact ⟨a,le_rfl,by omega,by simpa using le_antisymm start (by simpa using finish)⟩
  | succ len ih =>
    by_cases arrived : u≤W (a+len)
    · obtain ⟨k,lo,hi,eq⟩ := ih arrived; exact ⟨k,lo,by omega,eq⟩
    · have b := step (a+len)
      have eq : W (a+(len+1))=u := by
        rw [←Nat.add_assoc] at finish ⊢
        omega
      exact ⟨a+(len+1),by omega,le_rfl,eq⟩

lemma visits_both {n R : ℕ} (hn : 0<n) (y : Fin n→Fin 2) (s : Fin n)
    (top : walk hn y s.val = R) (closed : walk hn y n = 0) (u : ℕ) (hu : u ∈ Ioo 0 R) :
    let H (i : Fin n) := (walk hn y i.val).toNat
    0<(partAt H (ascending s) u).card ∧ 0<(partAt H (univ\ascending s) u).card := by
  have steps := walk_step hn y
  obtain ⟨pos,lt⟩ := mem_Ioo.mp hu
  have zero : walk hn y 0 = 0 := by simp [walk]
  have first := attain_interval (walk hn y) (fun j=>by have := steps j; omega) u 0 s.val
    (by rw [zero]; positivity) (by simpa [top] using (show (u:ℤ)≤R by omega))
  have last := attain_interval (fun j=> -walk hn y j) (fun j=>by have := steps j; omega)
    (-(u:ℤ)) s.val (n-s.val) (by omega)
    (by rw [Nat.add_sub_of_le s.isLt.le,closed]; omega)
  obtain ⟨a,_,au,eqA⟩ := first
  obtain ⟨b,sb,bu,eqB⟩ := last
  have as' : a<s.val := by
    by_contra! bad
    have ae : a=s.val := by omega
    rw [ae,top] at eqA
    omega
  have bn : b<n := by
    by_contra! bad
    have be : b=n := by omega
    rw [be,closed] at eqB
    omega
  let i : Fin n := ⟨a,by omega⟩
  let j : Fin n := ⟨b,bn⟩
  have si : i<s := as'
  have sj : ¬ j<s := by change ¬ b<s.val; omega
  refine ⟨card_pos.mpr ⟨i,?_⟩,card_pos.mpr ⟨j,?_⟩⟩
  · simp only [partAt,ascending,mem_filter,mem_univ,true_and,si]
    change (walk hn y a).toNat=u; omega
  · simp only [partAt,ascending,mem_filter,mem_univ,true_and,mem_sdiff,sj,not_false_eq_true]
    change (walk hn y b).toNat=u; omega

end HammingFold

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingIntervals HammingFold

/-- At radius just below half the length, folding a balanced path at a maximum of height
at least two weakly increases the number of admissible words in the Hamming ball. -/
theorem volume_anchored_fold {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hR : 2 ≤ R)
    (y : Word n) (hy : ones y=h) (s : Fin n) (top : walk hp y s.val=R)
    (bounded : ∀ i : Fin n, 0 ≤ walk hp y i.val ∧ walk hp y i.val ≤ R) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) (foldWord s y) := by
  let H (i : Fin n) := (walk hp y i.val).toNat
  have w : weight y=h := by rw [←zero_weight]; exact_mod_cast hy
  have hz := folded_weight hn hp y w s top
  have w' : (ones (foldWord s y):ℤ)=weight (foldWord s y) := zero_weight _
  have lift (i : Fin n) : (H i : ℤ)=walk hp y i.val :=
    Int.toNat_of_nonneg (bounded i).1
  have closed : walk hp y n=0 := by rw [net_weight hp y,w]; omega
  apply volume_after_fold hn hp hR y (foldWord s y) hy (by omega) H (ascending s)
    (Equiv.refl _) 0 0
  · intro i; change walk hp y i.val=0+(H i:ℤ); rw [zero_add,lift]
  · intro i; simpa only [zero_add,heightAt] using folded_at hp y s top bounded i
  · intro i; have := lift i; have := (bounded i).2; omega
  · exact ⟨⟨0,hp⟩,by simp [H,walk]⟩
  · exact ⟨s,by have := lift s; omega⟩
  · intro u hu
    obtain ⟨a,b⟩ := visits_both hp y s top closed u hu
    exact ⟨card_pos.mp a,card_pos.mp b⟩

end HammingCardinality

namespace HammingFold
open Finset HammingCardinality

def sameUp {n : ℕ} (H : Fin n → ℤ) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ H p.1=H p.2)

lemma same_count {n : ℕ} (H : Fin n → ℤ) :
    (sameUp H).card = ∑ u ∈ visitedHeights H, (visits H u).choose 2 := by
  let S := (univ : Finset (Fin n × Fin n)).filter (fun p => H p.1=H p.2)
  let L := S.filter (fun p => p.1 < p.2)
  let D := S.filter (fun p => p.1=p.2)
  let G := S.filter (fun p => p.2 < p.1)
  have d : D = (univ : Finset (Fin n)).diag := by ext p; simp [D,S,Finset.mem_diag]; aesop
  have ec : D.card=n := by rw [d]; simp
  have e : G.card=L.card := by
    apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
    rintro ⟨a,b⟩
    change ((a,b)∈G) ↔ ((b,a)∈L)
    simp [G,L,S,eq_comm]
  have ltpart : L=sameUp H := by ext p; simp [L,S,sameUp,and_comm]
  have rg : S.filter (fun p=>¬p.1<p.2) = D∪G := by
    ext p
    simp only [D,G,mem_union,mem_filter]
    by_cases h : p∈S <;> simp [h]
    omega
  have disj : Disjoint D G := by
    rw [Finset.disjoint_left]; intro p hp hq
    obtain ⟨_,eq⟩ := mem_filter.mp hp
    have lt := (mem_filter.mp hq).2
    change p.1=p.2 at eq
    change p.2<p.1 at lt
    omega
  have total := card_filter_add_card_filter_not (s:=S) (fun p=>p.1<p.2)
  rw [rg,card_union_of_disjoint disj,ec,e] at total
  have hs : S.card=n+2*∑ u ∈ visitedHeights H, (visits H u).choose 2 :=
    (equal_pairs_count H).trans (visits_squares H)
  change L.card+(n+L.card)=S.card at total
  rw [ltpart] at total
  omega

def altPre {n : ℕ} (i : Fin n) : ℤ := (i.val%2 : ℕ)
def altPost {n : ℕ} (i : Fin n) : ℕ := if i.val=0 then 0 else 2-i.val%2

lemma alternating_budget {n h : ℕ} (hn : n=2*h) (hp : 0<n) :
    (middleIncreasing (@altPost n) 1).card ≤ 1+(sameUp (@altPre n)).card := by
  let D := middleIncreasing (@altPost n) 1
  let L := sameUp (@altPre n)
  let T := ({()} : Finset Unit).disjSum L
  let prev (j : Fin n) : Fin n := ⟨j.val-1, by omega⟩
  let next (j : Fin n) : Fin n := ⟨(j.val+1)%n, Nat.mod_lt _ hp⟩
  let f (p : Fin n × Fin n) : Unit ⊕ (Fin n × Fin n) :=
    if p.1.val=0 then (if p.2.val=1 then .inl () else .inr (p.1,prev p.2))
    else .inr (p.1,next p.2)
  have shape {i j : Fin n} (hit : (i,j)∈D) :
      i<j ∧ ((i.val=0 ∧ j.val%2=1) ∨ (i.val%2=1 ∧ j.val%2=0 ∧ j.val+1<n)) := by
    obtain ⟨lt,step⟩ := (mem_filter.mp hit).2
    change i<j at lt
    change altPost i+1=altPost j at step
    unfold altPost at step
    split_ifs at step <;> omega
  have encoded {i j : Fin n} (hit : (i,j)∈D) : f (i,j)∈T := by
    obtain ⟨lt,types⟩ := shape hit
    by_cases zero : i.val=0
    · by_cases one : j.val=1
      · simp [f,zero,one,T]
      · simp only [f,zero,one,if_true,if_false,T,inr_mem_disjSum,L,sameUp,mem_filter,mem_univ,true_and]
        change i.val<j.val-1 ∧ ((i.val%2 : ℕ):ℤ)=(((j.val-1)%2 : ℕ):ℤ)
        omega
    · obtain ⟨odd,even,bound⟩ : i.val%2=1 ∧ j.val%2=0 ∧ j.val+1<n := by omega
      simp only [f,zero,if_false,T,inr_mem_disjSum,L,sameUp,mem_filter,mem_univ,true_and]
      have val : (next j).val=j.val+1 := Nat.mod_eq_of_lt bound
      change i.val<(next j).val ∧ ((i.val%2 : ℕ):ℤ)=(((next j).val%2 : ℕ):ℤ)
      rw [val]; omega
  have unique {i j a b : Fin n} (p : (i,j)∈D) (q : (a,b)∈D) (eq : f (i,j)=f (a,b)) :
      (i,j)=(a,b) := by
    obtain ⟨ij,hh⟩ := shape p
    obtain ⟨ab,gg⟩ := shape q
    by_cases iz : i.val=0 <;> by_cases az : a.val=0
    · by_cases j1 : j.val=1 <;> by_cases b1 : b.val=1 <;> simp [f,iz,az,j1,b1] at eq
      · exact congrArg₂ Prod.mk (Fin.ext (by omega : i.val=a.val)) (Fin.ext (by omega : j.val=b.val))
      · obtain ⟨eqI,eqJ⟩ := eq
        have := congrArg Fin.val eqJ
        change j.val-1=b.val-1 at this
        exact congrArg₂ Prod.mk eqI (Fin.ext (by omega : j.val=b.val))
    · by_cases j1 : j.val=1 <;> simp [f,iz,az,j1] at eq
      have := congrArg Fin.val eq.1
      omega
    · by_cases b1 : b.val=1 <;> simp [f,iz,az,b1] at eq
      have := congrArg Fin.val eq.1
      omega
    · simp [f,iz,az] at eq
      obtain ⟨ei,ej⟩ := eq
      have v := congrArg Fin.val ej
      change (j.val+1)%n=(b.val+1)%n at v
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
      exact congrArg₂ Prod.mk ei (Fin.ext (by omega : j.val=b.val))
  have H : D.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,j⟩ ok; exact encoded ok
    · rintro ⟨i,j⟩ p ⟨a,b⟩ q eq; exact unique p q eq
  simpa [T,L,D] using H
end HammingFold

namespace HammingFold
open Finset HammingIntervals HammingCardinality OMA.S_mo_491521

lemma walk_alternates {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2)
    (bound : ∀ i : Fin n, 0 ≤ walk hn y i.val ∧ walk hn y i.val ≤ 1)
    (i : Fin n) : walk hn y i.val = (i.val%2 : ℕ) := by
  have aux (k : ℕ) (hk : k<n) : walk hn y k = (k%2 : ℕ) := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      have old := ih (by omega)
      have val := walk_step hn y k
      have b := bound ⟨k+1,hk⟩
      change 0≤walk hn y (k+1) ∧ walk hn y (k+1)≤1 at b
      omega
  exact aux i.val i.isLt

lemma alternating_volume {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n) (hy : ones y=h)
    (bound : ∀ i : Fin n, 0≤walk hp y i.val ∧ walk hp y i.val≤1)
    (s : Fin n) (hs : s.val=1) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) (foldWord s y) := by
  have pre (i : Fin n) : heightAt hp y i=altPre i := walk_alternates hp y bound i
  have height : walk hp y s.val=1 := by rw [walk_alternates hp y bound s,hs]; decide
  have weightEq : weight y=h := (zero_weight y).symm.trans (by exact_mod_cast hy)
  have fw := folded_weight (R:=1) hn hp y weightEq s height
  have hz : ones (foldWord s y)+1=h := by
    have w : (ones (foldWord s y):ℤ)=weight (foldWord s y) := zero_weight _
    omega
  have post (i : Fin n) : heightAt hp (foldWord s y) i=0+(altPost i:ℤ) := by
    have eq := folded_at (R:=1) hp y s height bound i
    change walk hp (foldWord s y) i.val=_
    rw [eq,zero_add]
    congr 1
    unfold foldedHeight ascending altPost
    simp only [mem_filter,mem_univ,true_and]
    rw [walk_alternates hp y bound i]
    by_cases z : i.val=0
    · have lt : i<s := by change i.val<s.val; omega
      simp [lt,z]
    · have ge : ¬ i<s := by change ¬ i.val<s.val; omega
      simp only [ge,z,if_false,Nat.mul_one,Int.toNat_natCast]
  have B := alternating_budget hn hp
  rw [same_count] at B
  have replaced : heightAt hp y = @altPre n := funext pre
  have old := balanced_volume_collision hn hp y hy
  rw [replaced] at old
  have after := sparse_volume_crossing (R:=1) hn hp (by decide) (foldWord s y) hz altPost 0 post
  omega
end HammingFold

/-! Cyclic rotation, extrema selection, and transfer to the original one- or two-edge Hamming-ball move.
Hailin Wang, MathOverflow 491521. The final count uses the official R2 gain/loss formulation
and the audited exchange equivalence in Geometry. -/


namespace HammingCardinality
open Finset OMA.S_mo_491521

def rotateWord {n : ℕ} (r : Fin n) (x : Word n) : Word n :=
  fun i=>x (r+i)

private theorem arc_sub {n : ℕ} (a b i : Fin n) :
    arc (a,b) i = if (i-a)<(b-a) then 1 else 0 := by
  have form (x : Fin n) : (x-a).val = if a≤x then x.val-a.val else n+x.val-a.val := by
    split
    · exact Fin.sub_val_of_le (by assumption)
    · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge (by assumption))
  simp only [arc,ite_apply,slice]
  change (if a≤b then (if a ≤ i ∧ i<b then 1-0 else 0) else (if b ≤ i ∧ i<a then 1-1 else 1)) =
    if (i-a).val < (b-a).val then 1 else 0
  rw [form,form]
  split_ifs <;> first | rfl | omega

lemma rotate_arc {n : ℕ} [NeZero n] (r a b : Fin n) :
    rotateWord r (arc (a,b)) = arc (a-r,b-r) := by
  funext i
  rw [rotateWord,arc_sub,arc_sub]
  have u : r+i-a=i-(a-r) := by abel
  have v : b-a=(b-r)-(a-r) := by abel
  rw [u,v]

lemma rotate_twice {n : ℕ} [NeZero n] (r : Fin n) (x : Word n) :
    rotateWord (-r) (rotateWord r x)=x := by
  funext i
  change x (r+(-r+i))=x i
  rw [←add_assoc,add_neg_cancel,zero_add]

lemma rotate_two {n : ℕ} [NeZero n] (r : Fin n) (x : Word n) (hx : jumps x≤2) :
    jumps (rotateWord r x)≤2 := by
  have hn : 0<n := NeZero.pos n
  have C := classification hn
  obtain ⟨p,hp,e⟩ := C.2.2 hx
  rw [←e]
  rcases p with s|⟨a,b⟩
  · change jumps (fun _ : Fin n=>s)≤2
    simp [jumps]
  · change jumps (rotateWord r (arc (a,b))) ≤ 2
    rw [rotate_arc]
    have good : valid (Sum.inr (a-r,b-r) : Fin 2 ⊕ Pair n) := by
      change a-r ≠ b-r
      intro e
      exact hp (sub_left_inj.mp e)
    exact C.1 (show Sum.inr (a-r,b-r) ∈ {t | valid t} from good)

lemma rotate_hamming {n : ℕ} [NeZero n] (r : Fin n) (x y : Word n) :
    hammingDist (rotateWord r x) (rotateWord r y)=hammingDist x y := by
  unfold hammingDist
  apply card_equiv (Equiv.addLeft r)
  intro i
  change (i ∈ univ.filter (fun j=>x (r+j) ≠ y (r+j))) ↔ (r+i) ∈ univ.filter (fun j=>x j ≠ y j)
  simp

theorem rotate_volume_two {n : ℕ} [NeZero n] (r : Fin n) (d : ℕ) (y : Word n) :
    volume n 2 d (rotateWord r y)=volume n 2 d y := by
  let E : Word n ≃ Word n := ⟨rotateWord r,rotateWord (-r),rotate_twice r,
    fun x=>by simpa using rotate_twice (-r) x⟩
  symm
  unfold volume
  apply card_equiv E
  intro x
  change (x∈univ.filter _) ↔ rotateWord r x∈univ.filter _
  simp only [mem_filter,mem_univ,true_and,rotate_hamming]
  constructor
  · exact fun ⟨a,b⟩=>⟨rotate_two r x a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨by simpa [rotate_twice] using rotate_two (-r) (rotateWord r x) a,b⟩

lemma rotate_walk {n : ℕ} (hn : 0<n) (r : Fin n) (y : Word n) (k : ℕ) :
    HammingIntervals.walk hn (rotateWord r y) k =
      HammingIntervals.walk hn y (r.val+k)-HammingIntervals.walk hn y r.val := by
  unfold HammingIntervals.walk
  rw [sum_range_add,add_sub_cancel_left]
  apply sum_congr rfl
  intro i _
  have eq : r+(⟨i%n,Nat.mod_lt _ hn⟩ : Fin n)=⟨(r.val+i)%n,Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    exact Nat.add_mod_mod ..
  simp only [rotateWord,eq]

end HammingCardinality
namespace HammingCardinality
open Finset
open HammingIntervals (walk weight increment)

private theorem lifted_add {n : ℕ} {W : ℕ → ℤ} (period : ∀ j, W (j+n)=W j) (a b : Fin n) :
    W (a.val+b.val)=W (a+b).val := by
  change W (a.val+b.val)=W ((a.val+b.val)%n)
  by_cases small : a.val+b.val < n
  · rw [Nat.mod_eq_of_lt small]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have p := period (a.val+b.val-n)
    rw [show a.val+b.val-n+n=a.val+b.val by omega] at p
    exact p

private theorem edge_value {n : ℕ} (hp : 0 < n) (y : Word n) (i : Fin n) :
    walk hp y (i.val+1)=walk hp y i.val+increment (y i) := by
  unfold walk; rw [sum_range_succ]; simp [Nat.mod_eq_of_lt i.isLt]

/-- Normalize by a chosen global minimum and a global maximum, and retain which original
linear change edges are eligible. In the normalized word the cut is the index b−a. -/
theorem choose_fold_extrema {m h : ℕ} (hn : m+1=2*h) (y : Word (m+1)) (hy : weight y=h) :
    ∃ (a b : Fin (m+1)) (R : ℕ), a ≠ b ∧ 0 < R ∧ (R=1 → (b-a).val=1) ∧ weight (rotateWord a y)=h ∧
      walk (by omega : 0 < m+1) (rotateWord a y) (b-a).val=R ∧
      (∀ i : Fin (m+1), 0 ≤ walk (by omega : 0 < m+1) (rotateWord a y) i.val ∧
          walk (by omega : 0 < m+1) (rotateWord a y) i.val ≤ R) ∧
      (∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ) := by
  have hp : 0 < m+1 := by omega
  let W := walk hp y
  let T := (univ : Finset (Fin (m+1))).image (fun i=>W i.val)
  have ne : T.Nonempty := ⟨W 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  obtain ⟨a,_,ha⟩ := mem_image.mp (T.min'_mem ne)
  obtain ⟨b,_,hb⟩ := mem_image.mp (T.max'_mem ne)
  change W a.val=T.min' ne at ha
  change W b.val=T.max' ne at hb
  have bounds (i : Fin (m+1)) : W a.val ≤ W i.val ∧ W i.val ≤ W b.val := by
    have mem : W i.val∈T := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [ha,hb]
    exact ⟨T.min'_le _ mem,T.le_max' _ mem⟩
  have period (k : ℕ) : W (k+(m+1))=W k := by
    dsimp only [W]; rw [HammingIntervals.walk_period,hy]; omega
  have boundsN (i : ℕ) (hi : i ≤ m+1) : W a.val ≤ W i ∧ W i ≤ W b.val := by
    by_cases inside : i < m+1
    · exact bounds ⟨i,inside⟩
    · have eq : i=0+(m+1) := by omega
      rw [eq,period]
      exact bounds (⟨0,hp⟩ : Fin (m+1))
  have lt : W a.val < W b.val := by
    have x := boundsN 0 (by omega)
    have z := boundsN 1 (by omega)
    have j := HammingIntervals.walk_step hp y 0
    change W 1=W 0+1 ∨ W 0=W 1+1 at j
    omega
  let R := (W b.val-W a.val).toNat
  have rangeHeight : (R:ℤ)=W b.val-W a.val := by dsimp [R]; omega
  have weightR : weight (rotateWord a y)=h := by
    have c := HammingIntervals.net_weight hp (rotateWord a y)
    rw [rotate_walk] at c
    change W (a.val+(m+1))-W a.val=(m+1:ℕ)-2*weight (rotateWord a y) at c
    rw [period] at c
    omega
  let q : Fin (m+1) := ⟨1,by omega⟩
  let B := if R=1 then a+q else b
  have peak : W B.val=W b.val := by
    by_cases one : R=1
    · rw [show B=a+q by simp [B,one],←lifted_add period a q]
      have follow := HammingIntervals.walk_step hp y a.val
      change W (a.val+1)=W a.val+1 ∨ W a.val=W (a.val+1)+1 at follow
      have next := boundsN (a.val+1) (by omega)
      change W (a.val+1)=W b.val
      omega
    · simp [B,one]
  have ab : a≠B := by intro e; rw [←e] at peak; omega
  have cut_one (one : R=1) : (B-a).val=1 := by
    rw [show B=a+q by simp [B,one],show a+q-a=q by abel]
  refine ⟨a,B,R,ab,by omega,cut_one,weightR,?_,?_,?_⟩
  · rw [rotate_walk]
    change W (a.val+(B-a).val)-W a.val=_
    rw [lifted_add period a (B-a),show a+(B-a)=B by abel,peak,rangeHeight]
  · intro j
    rw [rotate_walk]
    have values := bounds (a+j)
    change 0 ≤ W (a.val+j.val)-W a.val ∧ W (a.val+j.val)-W a.val ≤ _
    rw [lifted_add period]
    omega
  · intro e he equal
    have prev := edge_value hp y e.castSucc
    have next := edge_value hp y e.succ
    rw [equal] at prev
    change W (e.val+1)=W e.val+increment (y e.succ) at prev
    change W (e.val+1+1)=W (e.val+1)+increment (y e.succ) at next
    have low := boundsN e.val (by omega)
    have high := boundsN (e.val+1+1) (by omega)
    rcases he with he|he
    · have middle : W (e.val+1)=W a.val := congrArg (fun i : Fin (m+1)=>W i.val) he
      unfold HammingIntervals.increment at prev next
      split_ifs at prev next <;> omega
    · have middle : W (e.val+1)=W b.val := (congrArg (fun i : Fin (m+1)=>W i.val) he).trans peak
      unfold HammingIntervals.increment at prev next
      split_ifs at prev next <;> omega

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521

/-- Linear changes induced by toggling either side of two distinct cyclic cut vertices. -/
def foldCuts {m : ℕ} (a b : Fin (m+1)) : Finset (Fin m) :=
  univ.filter (fun i=>i.succ=a ∨ i.succ=b)

lemma arc_edges {m : ℕ} (a b : Fin (m+1)) (ab : a≠b) (i : Fin m) :
    arc (a,b) i.castSucc ≠ arc (a,b) i.succ ↔ i∈foldCuts a b := by
  have h : a.val ≠ b.val := fun g => ab (Fin.ext g)
  simp only [foldCuts,mem_filter,mem_univ,true_and,arc]
  rcases lt_or_gt_of_ne ab with less|less
  · simp only [less.le,if_true,Fin.ext_iff,Fin.val_succ]
    change (if a.val ≤ i.val ∧ i.val < b.val then (1:Fin 2)-0 else 0) ≠
      (if a.val ≤ i.val+1 ∧ i.val+1 < b.val then 1-0 else 0) ↔ _
    split_ifs <;> simp only [sub_zero,ne_eq,one_ne_zero,zero_ne_one,not_false_eq_true,not_true_eq_false,
      true_iff,false_iff] <;> omega
  · simp only [not_le.mpr less,if_false,Fin.ext_iff,Fin.val_succ]
    change (if b.val ≤ i.val ∧ i.val < a.val then (1:Fin 2)-1 else 1) ≠
      (if b.val ≤ i.val+1 ∧ i.val+1 < a.val then 1-1 else 1) ↔ _
    split_ifs <;> simp only [sub_self,ne_eq,one_ne_zero,zero_ne_one,not_false_eq_true,not_true_eq_false,
      true_iff,false_iff] <;> omega

lemma foldCuts_size {m : ℕ} (a b : Fin (m+1)) (ab : a≠b) :
    0 < (foldCuts a b).card ∧ (foldCuts a b).card ≤ 2 := by
  have g (z : Fin (m+1)) (hz : 0 < z.val) : ∃ e : Fin m, e.succ=z := by
    let e : Fin m := ⟨z.val-1,by omega⟩
    exact ⟨e,Fin.ext (by change z.val-1+1=z.val; omega)⟩
  constructor
  · apply card_pos.mpr
    by_cases a0 : 0 < a.val
    · obtain ⟨e,he⟩ := g a a0
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl he⟩⟩
    · have av : a.val ≠ b.val := fun p=>ab (Fin.ext p)
      obtain ⟨e,he⟩ := g b (by omega)
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr he⟩⟩
  · have size : (foldCuts a b).card ≤ ({a,b} : Finset (Fin (m+1))).card := by
      apply card_le_card_of_injOn Fin.succ
      · intro e he
        simpa using (mem_filter.mp he).2
      · exact Fin.succ_injective _ |>.injOn
    simpa [ab] using size

/-- A volume-improving arc toggle at two cyclic direction changes supplies the exact
one- or two-edge witness in reduction R2.H2. A cut at index zero contributes no linear edge. -/
theorem transfer_fold {m k d : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) (ab : a≠b)
    (changes : ∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ)
    (better : volume (m+1) k d y ≤ volume (m+1) k d (fun i=>y i+arc (a,b) i)) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves k d y S := by
  obtain ⟨pos,small⟩ := foldCuts_size a b ab
  refine ⟨foldCuts a b,pos,small,fun e he=>changes e (mem_filter.mp he).2,?_⟩
  exact (HammingExchange.improves_iff k d y (foldCuts a b) (arc (a,b)) (arc_edges a b ab)).mpr better

/-- Transport a comparison for the suffix fold of the normalized center to the original
center and apply the exact gain/loss equivalence of the official reduction. -/
theorem transfer_rotated_fold {m d : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) (ab : a≠b)
    (changes : ∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ)
    (better : volume (m+1) 2 d (rotateWord a y) ≤ volume (m+1) 2 d (fun i=>if i < b-a then rotateWord a y i else 1-rotateWord a y i)) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves 2 d y S := by
  have neq : b-a≠0 := sub_ne_zero.mpr ab.symm
  have pos : (0 : Fin (m+1)) < b-a := lt_of_le_of_ne (Fin.zero_le _) neq.symm
  have shift := rotate_arc a b a
  rw [sub_self] at shift
  have mask (i : Fin (m+1)) : arc (b,a) (a+i) = if i < b-a then 0 else 1 := by
    have q := congrFun shift i
    change arc (b,a) (a+i) = arc (b-a,0) i at q
    rw [q,arc,if_neg (not_le.mpr pos)]
    have nonnegative : (0 : Fin (m+1)) ≤ i := Fin.zero_le _
    simp [slice,nonnegative]
  have conjugate : rotateWord a (fun i=>y i+arc (b,a) i) =
      (fun i=>if i < b-a then rotateWord a y i else 1-rotateWord a y i) := by
    funext i
    change y (a+i)+arc (b,a) (a+i) = _
    rw [mask]
    by_cases cut : i < b-a
    · simp [cut,rotateWord]
    · simp only [cut,if_false,rotateWord]
      generalize y (a+i)=v
      fin_cases v <;> decide
  apply transfer_fold y b a ab.symm (fun e he=>changes e he.symm)
  rw [← rotate_volume_two a d y,← rotate_volume_two a d (fun i=>y i+arc (b,a) i),conjugate]
  exact better

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521
open HammingIntervals (walk weight)

/-- A proof for the normalized suffix fold produces the exact R2.H2 edge-selection
inequality for every balanced original center of this length and radius. -/
theorem balanced_exchange_of_anchored {m h d : ℕ} (hn : m+1=2*h)
    (anchored : ∀ (z : Word (m+1)) (s : Fin (m+1)) (R : ℕ), 0 < R → (R=1 → s.val=1) →
      weight z=h → walk (by omega : 0 < m+1) z s.val=R →
      (∀ i : Fin (m+1), 0 ≤ walk (by omega : 0 < m+1) z i.val ∧
          walk (by omega : 0 < m+1) z i.val ≤ R) →
      volume (m+1) 2 d z ≤ volume (m+1) 2 d (fun i=>if i < s then z i else 1-z i))
    (y : Word (m+1)) (hy : weight y=h) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves 2 d y S := by
  obtain ⟨a,b,R,ab,pos,one,balanced,high,bounds,change⟩ := choose_fold_extrema hn y hy
  apply transfer_rotated_fold y a b ab change
  exact anchored (rotateWord a y) (b-a) R pos one balanced high bounds

end HammingCardinality

namespace HammingCardinality
open OMA.S_mo_491521 HammingIntervals HammingFold HammingExchange

theorem balanced_middle_exchange {m h : ℕ} (hn : m+1=2*h) (y : Word (m+1))
    (hy : ones y=h) :
    ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves 2 (h-1) y S := by
  have wy : weight y=h := (zero_weight y).symm.trans (by exact_mod_cast hy)
  apply balanced_exchange_of_anchored hn _ y wy
  intro z s R pos one w high bounds
  have hz : ones z=h := by have eq := (zero_weight z).trans w; exact_mod_cast eq
  by_cases small : R=1
  · subst R
    exact alternating_volume hn (by omega) z hz bounds s (one rfl)
  · exact volume_anchored_fold hn (by omega) (by omega) z hz s high bounds

end HammingCardinality

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange Fin.NatCast

def alternate {n : ℕ} (s : Fin 2) : Word n := fun i => s+(i.val:Fin 2)

lemma alternate_step {m : ℕ} (s : Fin 2) (i : Fin m) :
    alternate s i.succ=alternate s i.castSucc+1 := by
  simp [alternate,Fin.val_succ,add_assoc]

private lemma opposite (a b : Fin 2) (ab : a≠b) : b=a+1 := by omega

lemma maximal_iff {m : ℕ} (hm : 0 < m) (x : Word (m+1)) :
    ¬ jumps x ≤ m-1 ↔ ∃ s, x=alternate s := by
  have bound : (changeEdges x).card ≤ m := by simpa using card_le_univ (changeEdges x)
  constructor
  · intro hh
    have all : changeEdges x=univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin,change_count]; omega)
    refine ⟨x 0,?_⟩
    funext i
    induction i using Fin.induction with
    | zero => simp [alternate]
    | succ i ih =>
      have hit : i∈changeEdges x := by rw [all]; exact mem_univ _
      have ne := (mem_filter.mp hit).2
      rw [alternate_step,←ih]
      exact opposite _ _ ne
  · rintro ⟨s,rfl⟩
    have all : changeEdges (alternate (n:=m+1) s)=univ := by
      ext i
      simp [changeEdges,alternate_step]
    rw [←change_count,all,card_univ,Fintype.card_fin]
    omega

def altSign (a b : Fin 2) : ℤ := if a=b then 1 else -1

def corr {n : ℕ} (x : Word n) : ℤ := ∑ i, altSign (alternate 0 i) (x i)

lemma corr_distance {n : ℕ} (x : Word n) :
    corr x=n-2*(hammingDist (alternate 0) x:ℤ) := by
  unfold corr hammingDist
  rw [card_filter]
  push_cast
  have term (i : Fin n) : altSign (alternate 0 i) (x i)=
      1-2*(if alternate 0 i ≠ x i then (1:ℤ) else 0) := by
    by_cases e : alternate 0 i=x i <;> simp [altSign,e]
  simp_rw [term]
  rw [sum_sub_distrib,←mul_sum]
  simp

private lemma alternating_complement {n : ℕ} (x : Word n) :
    hammingDist (alternate 0) x + hammingDist (alternate 1) x = n := by
  have eq : flipped (alternate 0) = alternate (n:=n) 1 := by
    funext i; simp [flipped,alternate,add_comm]
  simpa only [eq] using antipodal_length (alternate 0) x

private def ball {n : ℕ} (d : ℕ) (x : Word n) := univ.filter (fun z=>hammingDist z x≤d)

private lemma same_ball {n d : ℕ} (x y : Word n) : (ball d x).card=(ball d y).card := by
  let t (i : Fin n) := y i-x i
  let F : Word n ≃ Word n := ⟨fun z i=>z i+t i,fun z i=>z i-t i,
    fun z=>by funext i; simp,fun z=>by funext i; simp⟩
  apply card_equiv F
  intro z
  have eq : F x = y := by funext i; change x i+(y i-x i)=y i; abel
  have dd : hammingDist (F z) (F x)=hammingDist z x :=
    hammingDist_comp (fun i v=>v+t i) (fun _ _ _ h=>add_right_cancel h)
  rw [eq] at dd
  simp only [ball,mem_filter,mem_univ,true_and,dd]

private def bad {n : ℕ} (d : ℕ) (x : Word n) :=
  (if hammingDist (alternate 0) x≤d then 1 else 0)+(if hammingDist (alternate 1) x≤d then 1 else 0)

private lemma high_partition {m d : ℕ} (hm : 0 < m) (x : Word (m+1)) :
    volume (m+1) (m-1) d x+bad d x=(ball d x).card := by
  let B := ball d x
  have total := card_filter_add_card_filter_not (s:=B) (fun z=>jumps z ≤ m-1)
  have left : B.filter (fun z=>jumps z ≤ m-1)=univ.filter (fun z=>jumps z ≤ m-1 ∧ hammingDist z x≤d) := by
    ext z; simp [B,ball,and_comm]
  have right : (B.filter (fun z=>¬ jumps z ≤ m-1)).card=
        (univ.filter (fun s : Fin 2=>hammingDist (alternate s) x≤d)).card := by
    symm
    apply card_nbij alternate
    · intro s hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,
         (maximal_iff hm _).mpr ⟨s,rfl⟩⟩
    · intro s _ t _ eq
      have := congrFun eq 0
      simpa [alternate] using this
    · intro z hz
      obtain ⟨hb,mx⟩ := mem_filter.mp hz
      obtain ⟨s,rfl⟩ := (maximal_iff hm z).mp mx
      exact ⟨s,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩
  have pair : (univ.filter (fun s : Fin 2=>hammingDist (alternate s) x≤d)).card=bad d x := by
    rw [card_filter, Fin.sum_univ_two]; rfl
  rw [left,right,pair] at total
  exact total

theorem high_volume_mono {m d : ℕ} (hm : 0 < m) (hd : 2*d < m+1) (y z : Word (m+1))
    (score : |corr z| ≤ |corr y|) : volume (m+1) (m-1) d y ≤ volume (m+1) (m-1) d z := by
  have yp := high_partition (d:=d) hm y
  have zp := high_partition (d:=d) hm z
  rw [same_ball y z] at yp
  suffices b : bad d z≤bad d y by omega
  unfold bad
  have a := alternating_complement y
  have b := alternating_complement z
  rw [corr_distance,corr_distance] at score
  rw [abs_le] at score
  rw [abs_eq_max_neg] at score
  rcases le_total (0:ℤ) ((m+1:ℕ)-2*(hammingDist (alternate 0) y:ℤ)) with s|s <;>
    split_ifs <;> omega

end HammingHighCutoff

namespace HammingHighCutoff
open Finset

private lemma on_segment (f : ℕ→ℤ) {a b : ℕ} (ab : a ≤ b)
    (step : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) : f a ≤ f b := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    exact (ih (fun j h h' => step j h (by omega))).trans (step b hb (by omega))

private def repeatAt (s : ℕ→ℤ) (j : ℕ) : Prop := s j=s (j+1)

private lemma neighboring_repeats {m : ℕ} (s : ℕ→ℤ) {a b : ℕ}
    (ab : a<b) (bm : b < m) (ra : repeatAt s a) (rb : repeatAt s b) (opp : s a≠s b) :
    ∃ p q, p<q ∧ q < m ∧ repeatAt s p ∧ repeatAt s q ∧ s p≠s q ∧
      ∀ j, p<j → j<q → ¬repeatAt s j := by
  classical
  let D := (Ioc a b).filter (fun j=>repeatAt s j ∧ s j≠s a)
  have db : b∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨ab,le_rfl⟩,rb,opp.symm⟩
  let q := D.min' ⟨b,db⟩
  have dq : q∈D := D.min'_mem _
  obtain ⟨qI,rq,sd⟩ := mem_filter.mp dq
  obtain ⟨aq,qb⟩ := mem_Ioc.mp qI
  let E := (Ico a q).filter (repeatAt s)
  have ea : a∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,aq⟩,ra⟩
  let p := E.max' ⟨a,ea⟩
  have ep : p∈E := E.max'_mem _
  obtain ⟨pI,rp⟩ := mem_filter.mp ep
  obtain ⟨ap,pq⟩ := mem_Ico.mp pI
  have sp : s p=s a := by
    by_contra n
    have aa : a<p := by
      by_contra! z
      exact n (congrArg s (le_antisymm z ap))
    have mem : p∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨aa,by omega⟩,rp,n⟩
    have := D.min'_le p mem
    change q≤p at this
    omega
  refine ⟨p,q,pq,by omega,rp,rq,by rw [sp]; exact sd.symm,?_⟩
  intro j pj jq hit
  have ej : j∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jq⟩,hit⟩
  have := E.le_max' j ej
  change j≤p at this
  omega

/-- A persistent edge of the sign sequence permits a prefix flip, or two persistent edges
enclose a segment of zero total sign. Both possibilities preserve or reduce the linear score. -/
theorem signed_cuts {m : ℕ} (s P : ℕ→ℤ)
    (bits : ∀ j, j ≤ m → s j=1 ∨ s j= -1)
    (start : P 0=0) (next : ∀ j, j ≤ m → P (j+1)=P j+s j)
    (active : ∃ j, j < m ∧ s j=s (j+1)) :
    (∃ j, j < m ∧ s j=s (j+1) ∧ |P (m+1)-2*P (j+1)| ≤ |P (m+1)|) ∨
    ∃ p q, p<q ∧ q < m ∧ s p=s (p+1) ∧ s q=s (q+1) ∧ P (p+1)=P (q+1) := by
  let M (j : ℕ) := 2*P j+s j
  have diff (j : ℕ) (jm : j < m) : M (j+1)=M j+s j+s (j+1) := by
    dsimp only [M]; rw [next j jm.le]; ring
  obtain ⟨a,am,ra⟩ := active
  by_cases other : ∃ b, b < m ∧ repeatAt s b ∧ s a≠s b
  · right
    obtain ⟨b,bm,rb,op⟩ := other
    have pair : ∃ p q, p<q ∧ q < m ∧ repeatAt s p ∧ repeatAt s q ∧ s p≠s q ∧
        ∀ j, p<j → j<q → ¬repeatAt s j := by
      rcases lt_trichotomy a b with ab|rfl|ba
      · exact neighboring_repeats s ab bm ra rb op
      · exact (op rfl).elim
      · exact neighboring_repeats s ba am rb ra op.symm
    obtain ⟨p,q,pq,qm,rp,rq,opq,gap⟩ := pair
    have flat (j : ℕ) (pj : p+1 ≤ j) (jq : j<q) : M (j+1)=M j := by
      have dif := diff j (by omega)
      have b1 := bits j (by omega)
      have b2 := bits (j+1) (by omega)
      have ne : s j≠s (j+1) := gap j (by omega) jq
      omega
    have up := on_segment M (a:=p+1) (b:=q) (by omega) (fun j h k=>(flat j h k).ge)
    have dn := on_segment (fun j=> -M j) (a:=p+1) (b:=q) (by omega)
      (fun j h k=>by rw [flat j h k])
    have pdir : s p=s (p+1) := rp
    have qdir : s q=s (q+1) := rq
    have bp := bits p (by omega)
    have bq := bits q (by omega)
    have rq' := next q (by omega)
    dsimp [M] at up dn
    exact ⟨p,q,pq,qm,rp,rq,by omega⟩
  · left
    refine ⟨a,am,ra,?_⟩
    have same (j : ℕ) (jm : j < m) (rj : s j=s (j+1)) : s a=s j := by
      by_contra bad
      exact other ⟨j,jm,rj,bad⟩
    have monot (j : ℕ) (jm : j < m) :
        (s a=1 → M j ≤ M (j+1)) ∧ (s a= -1 → M (j+1) ≤ M j) := by
      have delta := diff j jm
      have bj := bits j jm.le
      have bk := bits (j+1) (by omega)
      by_cases eq : s j=s (j+1)
      · have := same j jm eq; omega
      · omega
    have atZero : M 0=s 0 := by simp [M,start]
    have atEnd : M m=2*P (m+1)-s m := by simp [M,next m le_rfl]; ring
    have b0 := bits 0 (by omega)
    have bN := bits m le_rfl
    have pre := next a am.le
    have first : M a=2*P (a+1)-s a := by simp [M,pre]; ring
    have latter : M (a+1)=2*P (a+1)+s a := by simp [M,ra]
    rcases bits a am.le with up|dn
    · have lo := on_segment M (a:=0) (b:=a) (by omega) (fun j _ h=>(monot j (by omega)).1 up)
      have hi := on_segment M (a:=a+1) (b:=m) (by omega) (fun j _ h=>(monot j h).1 up)
      rw [atZero,first] at lo; rw [latter,atEnd] at hi
      rw [abs_le,abs_of_nonneg (by omega : 0 ≤ P (m+1))]
      omega
    · have lo := on_segment (fun j=> -M j) (a:=0) (b:=a) (by omega)
        (fun j _ h=>neg_le_neg ((monot j (by omega)).2 dn))
      have hi := on_segment (fun j=> -M j) (a:=a+1) (b:=m) (by omega)
        (fun j _ h=>neg_le_neg ((monot j h).2 dn))
      rw [atZero,first] at lo; rw [latter,atEnd] at hi
      rw [abs_le,abs_of_nonpos (by omega : P (m+1) ≤ 0)]
      omega

end HammingHighCutoff

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange HammingIntervals

private def err {n : ℕ} (y : Word n) : Word n := fun i=>y i-alternate 0 i

private lemma sign_increment {n : ℕ} (y : Word n) (i : Fin n) :
    altSign (alternate 0 i) (y i)=increment (err y i) := by
  unfold err
  generalize alternate 0 i=u; generalize y i=v
  fin_cases u <;> fin_cases v <;> decide

private lemma score_end {n : ℕ} (hp : 0 < n) (y : Word n) :
    corr y=walk hp (err y) n := by
  rw [prefix_formula hp _ n le_rfl]
  simp [corr,sign_increment]

private def mask {n : ℕ} (a b : ℕ) (i : Fin n) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 1 else 0

private lemma score_mask {n : ℕ} (hp : 0 < n) (y : Word n) {a b : ℕ}
    (ab : a ≤ b) (bn : b ≤ n) :
    corr (fun i=>y i+mask a b i)=corr y-2*(walk hp (err y) b-walk hp (err y) a) := by
  rw [prefix_formula hp _ b bn,prefix_formula hp _ a (by omega),←sum_sub_distrib,mul_sum]
  unfold corr
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sign_increment]
  by_cases ia : i.val < a
  · simp [mask,ia,show i.val < b by omega,show ¬a ≤ i.val by omega]
  · have ai : a ≤ i.val := by omega
    by_cases ib : i.val < b
    · simp only [mask,ai,ib,true_and,if_true,ia,if_false,sub_zero]
      generalize alternate 0 i=u; generalize y i=v
      fin_cases u <;> fin_cases v <;> decide
    · simp [mask,ia,ib]

private lemma mask_edge {m a b : ℕ} (ab : a < b) (i : Fin m) :
    mask a b i.castSucc ≠ mask a b i.succ ↔ i.val+1=a ∨ i.val+1=b := by
  simp only [mask,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

private lemma edge_sign {m : ℕ} (y : Word (m+1)) (i : Fin m) :
    increment (err y i.castSucc)=increment (err y i.succ) ↔ y i.castSucc≠y i.succ := by
  rw [←sign_increment,←sign_increment,alternate_step]
  generalize alternate 0 i.castSucc=u; generalize y i.castSucc=v; generalize y i.succ=w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- At the cutoff just below the maximum number of jumps, every nonconstant center admits an
exchange at one or two of its own changing edges, at all radii below half the length. -/
theorem high_cutoff_exchange {m d : ℕ} (hm : 0 < m) (hd : 2*d < m+1) (y : Word (m+1))
    (hy : 0 < jumps y) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves (m-1) d y S := by
  have hp : 0 < m+1 := by omega
  let P := walk hp (err y)
  let s (k : ℕ) := increment (err y ⟨k%(m+1),Nat.mod_lt _ hp⟩)
  have sval (i : Fin (m+1)) : s i.val=increment (err y i) := by
    simp [s,Nat.mod_eq_of_lt i.isLt]
  have step (j : ℕ) (_ : j ≤ m) : P (j+1)=P j+s j := Finset.sum_range_succ _ _
  have bits (j : ℕ) (_ : j ≤ m) : s j=1 ∨ s j= -1 := by
    simp only [s,increment]; split <;> decide
  have active (i : Fin m) : s i.val=s (i.val+1) ↔ y i.castSucc≠y i.succ := by
    change s i.castSucc.val=s i.succ.val ↔ _
    rw [sval,sval,edge_sign]
  have nonempty : (changeEdges y).Nonempty := card_pos.mp ((change_count y).symm ▸ hy)
  obtain ⟨i,hi⟩ := nonempty
  have exists_edge : ∃ j, j < m ∧ s j=s (j+1) :=
    ⟨i.val,i.isLt,(active i).mpr (mem_filter.mp hi).2⟩
  have res := signed_cuts s P bits (by simp [P,walk]) step exists_edge
  rcases res with ⟨j,jm,sj,better⟩ | ⟨p,q,pq,qm,sp,sq,equal⟩
  · let a : Fin m := ⟨j,jm⟩
    have cut : y a.castSucc≠y a.succ := (active a).mp sj
    refine ⟨{a},by simp,by simp,?_,?_⟩
    · intro i h; rw [mem_singleton.mp h]; exact cut
    · apply (improves_iff _ _ _ _ (mask 0 (j+1)) ?_).mpr
      · apply high_volume_mono hm hd
        rw [score_mask hp y (by omega) (by omega),score_end hp y]
        simpa [P,walk] using better
      · intro i
        rw [mask_edge (by omega),mem_singleton,Fin.ext_iff]
        change (i.val+1=0 ∨ i.val+1=j+1) ↔ i.val=j
        omega
  · let a : Fin m := ⟨p,by omega⟩
    let b : Fin m := ⟨q,qm⟩
    have ne : a≠b := by intro eq; have h : p=q := congrArg Fin.val eq; omega
    refine ⟨{a,b},by simp,by simp [ne],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact (active a).mp sp
      · rw [mem_singleton.mp h]; exact (active b).mp sq
    · apply (improves_iff _ _ _ _ (mask (p+1) (q+1)) ?_).mpr
      · apply high_volume_mono hm hd
        rw [score_mask hp y (by omega) (by omega)]
        change walk hp (err y) (p+1)=walk hp (err y) (q+1) at equal
        rw [equal,sub_self,mul_zero,sub_zero]
      · intro i
        rw [mask_edge (by omega),mem_insert,mem_singleton]
        simp only [Fin.ext_iff]
        change (i.val+1=p+1 ∨ i.val+1=q+1) ↔ i.val=p ∨ i.val=q
        omega

end HammingHighCutoff

theorem OMA.solution : OMA.R_mo_491521_R2_H2_R1.H1 := by
  intro m k d y cases'
  have exchange : ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ HammingExchange.improves k d y S := by
    rcases cases' with ⟨rfl,hn,hw⟩ | ⟨rfl,hm,hd,hy⟩
    · simpa using HammingCardinality.balanced_middle_exchange (h:=d+1) hn y hw
    · exact HammingHighCutoff.high_cutoff_exchange hm hd y hy
  obtain ⟨S,lo,hi,edges,good⟩ := exchange
  obtain ⟨t,ht⟩ := OMA.R_mo_491521_R2.realize_edges S
  exact ⟨S,lo,hi,edges,t,ht,(HammingExchange.improves_iff k d y S t ht).mp good⟩
