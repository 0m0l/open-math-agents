import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3
import Mathlib

/-! Two-vertex deletions and five-cycle colorings for Erdős 23 on 25 vertices.

Two nonadjacent deleted vertices are reinserted independently. For each
pentagon interface subtract the larger of the two guaranteed sets of missing
edges, then choose the cheaper side for each deleted vertex. The adjacent
case uses the unconditional adjacent-pair lemma by YOHSUKE-TAKAHASHI
in n5.R2.H1.R1.H1.R2, with the summation lemmas by Steve Digital
from n5.R2 and n5.R2.H1.R1. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R3 (erase_total edge_sum)

/-- Rotating the exceptional interface of a pentagon coloring with 23 remaining
vertices can pay for the two independent insertions. -/
def H1 : Prop := ∀ a t u : Fin 5 → ℕ, (∑ j, a j) = 23 → t ≤ a → u ≤ a → ∃ i,
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
    min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
    ≤ 25 + max (t i*t (i+1)) (u i*u (i+1))

/-- The remaining graphs need at least three vertex deletions before they
admit a homomorphism to the pentagon. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x y : Fin 25, x ≠ y → ¬ ∃ g : Fin 25 → Fin 5,
    ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u+1=g v ∨ g v+1=g u) →
  ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ)

theorem cut_of_independent_pair (cert : ∀ a t u : Fin 5 → ℕ, (∑ j, a j)=23 → t≤a → u≤a → ∃ i,
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
        ≤ 25 + max (t i*t (i+1)) (u i*u (i+1)))
    (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x y : Fin 25) (different : x ≠ y) (noEdge : ¬G.Adj x y) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let U := univ.erase x
  let W := U.erase y
  have yU : y ∈ U := mem_erase.mpr ⟨different.symm, mem_univ y⟩
  have outside {u} (hu : u ∈ W) : u ≠ x ∧ u ≠ y :=
    ⟨(mem_erase.mp (mem_erase.mp hu).2).1, (mem_erase.mp hu).1⟩
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (z : Fin 25) (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj z u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (z : Fin 25) (i : Fin 5) := ∑ u ∈ W, nbr z i u
  have total : ∑ i, a i = 23 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W,U,Finset.card_erase_of_mem,yU]
  have sub (z i u) : nbr z i u ≤ tag i u := by by_cases h : G.Adj z u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a (t x) (t y) total (fun i => sum_le_sum fun u _ => sub x i u) (fun i => sum_le_sum fun u _ => sub y i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (z u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr z i u*nbr z (i+1) v + nbr z (i+1) u*nbr z i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj z u ∧ G.Adj z v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr z j u*nbr z k v = 0 := by
        by_cases e : G.Adj z u
        · simp [nbr,e, show ¬G.Adj z v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (outside hu).1 (outside hu).2 (outside hv).1 (outside hv).2 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core (z : Fin 25) : (∑ u ∈ W,∑ v ∈ W,cost u v)+2*(t z i*t z (i+1)) ≤ 2*(a i*a (i+1)) := by
    have h := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound z u hu v hv))
    simp only [sum_add_distrib,box] at h
    change _ + (t z i*t z (i+1)+t z (i+1)*t z i) ≤ a i*a (i+1)+a (i+1)*a i at h
    rw [Nat.mul_comm (t z (i+1)),Nat.mul_comm (a (i+1))] at h
    omega
  let count (z : Fin 25) (b : Bool) := ∑ u ∈ W, if G.Adj z u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct (z : Fin 25) : count z true = t z i + t z (i+1) + t z (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj z u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf (z : Fin 25) : count z false = t z (i+2)+t z (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj z u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  have chooseSide (z : Fin 25) : ∃ b, count z b = min (t z i + t z (i+1)+t z (i+3)) (t z (i+2)+t z (i+4)) := by
    rw [←ct z,←cf z]
    rcases le_total (count z true) (count z false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  obtain ⟨bx,hbx⟩ := chooseSide x
  obtain ⟨byc,hby⟩ := chooseSide y
  let f (u : Fin 25) := if u=x then bx else if u=y then byc else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have partsX := erase_total univ (mem_univ x) w sy (by simp [w])
  have partsY := erase_total U yU w sy (by simp [w])
  have rowX : (∑ u ∈ W,w x u) = count x bx := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(outside hu).1,(outside hu).2]
  have rowY : (∑ u ∈ W,w y u) = count y byc := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,different.symm,(outside hu).1,(outside hu).2]
  have extendRow := sum_erase_add U (w x) yU
  change (∑ j ∈ W,w x j)+w x y=(∑ j ∈ U,w x j) at extendRow
  have zeroPair : w x y=0 := by simp [w,noEdge]
  rw [zeroPair,add_zero,rowX] at extendRow
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(outside hu).1,(outside hu).2,(outside hv).1,(outside hv).2]
  change (∑ u,∑ v,w u v) = (∑ u ∈ U,∑ v ∈ U,w u v)+2*(∑ u ∈ U,w x u) at partsX
  change (∑ u ∈ U,∑ v ∈ U,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w y u) at partsY
  rw [←extendRow,partsY,keep,rowY,hbx,hby] at partsX
  have cx := core x
  have cy := core y
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩

lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

lemma extendHalf {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i=0)
    (W : Finset V) (b : V → Bool) :
    ∃ f : V → Bool,
      2*(∑ i,∑ j,if f i=f j then w i j else 0) + (∑ i ∈ W,∑ j ∈ W,w i j) ≤
      (∑ i,∑ j,w i j) + 2*(∑ i ∈ W,∑ j ∈ W,if b i=b j then w i j else 0) := by
  let edges (T : Finset V) := ∑ i ∈ T,∑ j ∈ T,w i j
  let cost (T : Finset V) (f : V → Bool) := ∑ i ∈ T,∑ j ∈ T,if f i=f j then w i j else 0
  have more (U : Finset V) : ∃ f, 2*cost (W∪U) f + edges W ≤ edges (W∪U)+2*cost W b := by
    induction U using Finset.induction_on with
    | empty => exact ⟨b,by simp [add_comm]⟩
    | @insert x U _ ih =>
      obtain ⟨f,bound⟩ := ih
      by_cases old : x ∈ W∪U
      · have eq : W∪insert x U = W∪U := by rw [union_insert,insert_eq_of_mem old]
        exact ⟨f,by rwa [eq]⟩
      · let T := W∪insert x U
        have tx : x ∈ T := mem_union_right _ (mem_insert_self ..)
        have er : T.erase x = W∪U := by change (W∪insert x U).erase x = _; rw [union_insert,erase_insert old]
        obtain ⟨g,extra⟩ := extend_color T tx w sym diag f
        have inc := erase_total T tx w sym (diag x)
        rw [er] at extra inc
        change cost T g ≤ cost (W∪U) f + 2*((∑ j ∈ W∪U,w x j)/2) at extra
        change edges T = edges (W∪U) + 2*(∑ j ∈ W∪U,w x j) at inc
        refine ⟨g,?_⟩
        change 2*cost T g + edges W ≤ edges T+2*cost W b
        omega
  obtain ⟨f,hf⟩ := more univ
  have allVerts : W ∪ univ = univ := eq_univ_of_forall (fun x => mem_union_right _ (mem_univ x))
  rw [allVerts] at hf
  exact ⟨f,hf⟩

lemma rootedSums (w : Fin 25 → Fin 25 → ℕ) (sym : ∀ i j, w i j = w j i) (v : Fin 25) :
    (∑ i, ∑ j, w v i*w i j) + (∑ i, ∑ j, w v j*w i j) = 2*(∑ i, w v i * ∑ j,w i j) := by
  have left : (∑ i, ∑ j, w v i*w i j) = ∑ i, w v i * ∑ j,w i j :=
    sum_congr rfl (fun i _ => (mul_sum ..).symm)
  have right : (∑ i, ∑ j, w v j*w i j) = ∑ i, ∑ j, w v i*w i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun j _ => by rw [sym j i])
  omega

lemma restrictedSum (W : Finset (Fin 25)) (w : Fin 25 → Fin 25 → ℕ) :
    (∑ i, ∑ j, if i∈W ∧ j∈W then w i j else 0) = ∑ i ∈ W,∑ j ∈ W,w i j := by
  calc
    _ = ∑ i, if i∈W then (∑ j,if j∈W then w i j else 0) else 0 := by
      apply sum_congr rfl; intro i _
      by_cases hi : i∈W <;> simp [hi]
    _ = _ := by simp_rw [← sum_filter,filter_mem_eq_inter]; simp

lemma even_cost (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    2 ∣ ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0 := by
  classical
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  exact ⟨M.edgeFinset.card, edge_sum M⟩

lemma root_identity (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (v : Fin 25) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let f (i : Fin 25) := decide (G.Adj v i)
    (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
      2*(∑ i,w v i * ∑ j,w i j) = ∑ i,∑ j,w i j := by
  classical
  intro w f
  have sym (i j : Fin 25) : w i j = w j i := by simp only [w,G.adj_comm i j]
  have eq (i j : Fin 25) :
      (if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
        w v i*w i j + w v j*w i j = w i j := by
    by_cases h : G.Adj i j <;> by_cases a : G.Adj v i <;> by_cases b : G.Adj v j <;>
      simp [w,f,h,a,b]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨a,b,h⟩)).elim
  have allEq := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl (fun j _ => eq i j))
  simp only [sum_add_distrib] at allEq
  have both := rootedSums w sym v
  rw [← both]
  simpa only [add_assoc] using allEq

/-- Degree moments in the rooted-neighborhood inequalities. -/
lemma moments (D : Fin 25 → ℤ) (W : Fin 25 → Fin 25 → ℤ) (M : ℤ)
    (sym : ∀ i j, W i j=W j i) (row : ∀ i, ∑ j,W i j=D i)
    (total : (∑ i,D i)=2*M) (bits : ∀ i j, W i j=1 ∨ W i j=0)
    (cap : ∀ v, (∑ i,W v i*D i)+26 ≤ M) :
    M ≤ 121 ∧ (120 ≤ M → ∀ v,D v ≤ 17) := by
  let P (v : Fin 25) := ∑ i,W v i*D i
  change ∀ v,P v+26 ≤ M at cap
  have squares : (∑ i,D i^2) ≤ 25*M-650 := by
    have eq : (∑ v,P v) = ∑ i,D i^2 := by
      dsimp only [P]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul]
      have col : (∑ v,W v i)=D i := (sum_congr rfl (fun v _ => sym v i)).trans (row i)
      rw [col,pow_two]
    have h := sum_le_sum (s := univ) (fun v _ => (show P v ≤ M-26 by linarith [cap v]))
    rw [eq] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    linarith
  let z (i : Fin 25) := 10-D i
  have zsum : (∑ i,z i) = 250-2*M := by simp [z,sum_sub_distrib,total]
  have zsq : (∑ i,z i^2) ≤ 1850-15*M := by
    have eq (i : Fin 25) : z i^2 = 100-20*D i+D i^2 := by dsimp only [z]; ring
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,total,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  have sum_nonneg : 0 ≤ ∑ i,z i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have one (i : Fin 25) : z i^2 ≤ ∑ j,z j^2 :=
    single_le_sum (fun j _ => sq_nonneg (z j)) (mem_univ i)
  have high (lo : 122 ≤ M) : False := by
    have maxD (v : Fin 25) : D v ≤ 10 := by
      have point (i : Fin 25) : 2*(W v i*z i) ≤ z i^2 + z i := by
        have gap (t : ℤ) : 0 ≤ t*(t-1) := by
          by_cases ht : 1 ≤ t
          · exact mul_nonneg (by omega) (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        rcases bits v i with h|h
        · simp only [h,one_mul]
          nlinarith [gap (z i)]
        · simp only [h,zero_mul,mul_zero]
          nlinarith [gap (-(z i))]
      have h := sum_le_sum (s:=univ) (fun i _ => point i)
      simp only [← mul_sum,sum_add_distrib,zsum] at h
      have calcP : (∑ i,W v i*z i) = 10*D v - P v := by
        dsimp only [z,P]
        simp only [mul_sub,sum_sub_distrib,← sum_mul,row]
        ring
      rw [calcP] at h
      have c := cap v
      omega
    have zn (v : Fin 25) : 0 ≤ z v := by dsimp only [z]; linarith [maxD v]
    let L (v : Fin 25) := ∑ i,W v i*z i
    have Ln (v : Fin 25) : 0 ≤ L v :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by rcases bits v i with h|h <;> omega) (zn i))
    have Ltotal : (∑ v,L v) ≤ 10*(250-2*M) := by
      dsimp only [L]
      rw [sum_comm,← zsum,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_mul]
      have col : (∑ v,W v i)=D i := (sum_congr rfl (fun j _ => sym j i)).trans (row i)
      rw [col]
      exact mul_le_mul_of_nonneg_right (maxD i) (zn i)
    have upper : M ≤ 123 := by omega
    have each (v : Fin 25) : 126-M ≤ L v + (126-M)*z v := by
      by_cases hz : z v=0
      · have dv : D v=10 := by dsimp only [z] at hz; omega
        have eq : L v = 10*D v - P v := by
          dsimp only [L,z,P]
          simp only [mul_sub,sum_sub_distrib,← sum_mul,row]
          ring
        rw [hz,mul_zero,add_zero,eq,dv]
        linarith [cap v]
      · have hz' : 1 ≤ z v := by have := zn v; omega
        nlinarith [mul_nonneg (show 0 ≤ 126-M by omega) (show 0 ≤ z v-1 by omega),Ln v]
    have allV := sum_le_sum (s:=univ) (fun v _ => each v)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sum_add_distrib,← mul_sum,zsum] at allV
    have choices : M=122 ∨ M=123 := by omega
    rcases choices with h|h <;> rw [h] at allV Ltotal <;> omega
  refine ⟨by by_contra! lo; exact high (by omega),?_⟩
  intro lo v
  have sq := one v
  by_contra! h
  have hv : 8 ≤ -z v := by dsimp only [z]; omega
  nlinarith [mul_nonneg (show 0 ≤ -z v-8 by omega) (show 0 ≤ -z v+8 by omega)]

set_option maxHeartbeats 1600000 in
/-- If every neighborhood cut loses at least 26 edges, there are at most
121 edges. In the 120- and 121-edge range every degree is at most 17. -/
lemma degree_bounds (G : SimpleGraph (Fin 25)) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    (∀ v, (∑ i,w v i*d i) + 26 ≤ m) →
    m ≤ 121 ∧ (120 ≤ m → ∀ v, d v ≤ 17) := by
  classical
  intro w d m rooted
  let D (i : Fin 25) : ℤ := d i
  let W (i j : Fin 25) : ℤ := w i j
  let P (v : Fin 25) := ∑ i,W v i*D i
  let M : ℤ := m
  have sym (i j : Fin 25) : W i j = W j i := by simp only [W,w,G.adj_comm i j]
  have row (i : Fin 25) : ∑ j,W i j = D i := (Nat.cast_sum univ (w i)).symm
  have total : (∑ i,D i) = 2*M := by
    have h : (∑ i,d i) = 2*m := edge_sum G
    dsimp only [D,M]
    exact_mod_cast h
  have cap (v : Fin 25) : P v + 26 ≤ M := by
    dsimp only [P,W,D,M]
    exact_mod_cast rooted v
  have bits (i j) : W i j=1 ∨ W i j=0 := by
    by_cases h : G.Adj i j <;> simp [W,w,h]
  obtain ⟨upper,deg⟩ := moments D W M sym row total bits cap
  change (m:ℤ) ≤ 121 at upper
  refine ⟨by exact_mod_cast upper,?_⟩
  intro lo v
  have lm : (120:ℤ) ≤ (m:ℤ) := by exact_mod_cast lo
  have b := deg lm v
  change (d v:ℤ) ≤ 17 at b
  exact_mod_cast b

/-- The two endpoints are constant opposite words. A neighbor of the first
endpoint uses the shadow word of its core color. -/
lemma pair_masks :
    let bit (s : Fin 4) (a k : Fin 5) : Bool :=
      if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
      else decide (k=a ∨ k=a+2)
    ∀ (s t : Fin 4) (a b : Fin 5),
      ((s<2 ∧ t<2 ∧ (s=0 ∨ t=0) ∧ (b=a+1 ∨ a=b+1)) ∨
       (s=2 ∧ t=1) ∨ (s=1 ∧ t=2) ∨ (s=3 ∧ t=0) ∨ (s=0 ∧ t=3) ∨
       (s=2 ∧ t=3) ∨ (s=3 ∧ t=2)) →
      (∑ k, if bit s a k=bit t b k then (1:ℕ) else 0) +
        (if s=2 ∧ t=3 then 2 else 0) + (if s=3 ∧ t=2 then 2 else 0) =
      1+(if s=3 then 1 else 0)+(if t=3 then 1 else 0) := by decide +kernel

set_option maxHeartbeats 800000 in
/-- Five cuts around the oriented edge pq. For unordered edges their total
loss is exactly m + deg(q) - 2. -/
lemma opposed_pair (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (pq : G.Adj p q) (g : Fin 25 → Fin 5)
    (maps : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j →
      g j=g i+1 ∨ g i=g j+1) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    ∃ f : Fin 25 → Bool,
      5*(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)+4 ≤
      (∑ i,∑ j,w i j)+2*(∑ i,w q i) := by
  classical
  intro w
  let kind (i : Fin 25) : Fin 4 :=
    if i=p then 2 else if i=q then 3 else if G.Adj p i then 1 else 0
  let bit (s : Fin 4) (a k : Fin 5) : Bool :=
    if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
    else decide (k=a ∨ k=a+2)
  let color (k : Fin 5) (i : Fin 25) := bit (kind i) (g i) k
  have ne := pq.ne
  have kp : kind p=2 := by simp [kind]
  have kq : kind q=3 := by simp [kind,ne.symm]
  have two (i) : kind i=2 ↔ i=p := by
    by_cases hp : i=p <;> by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have three (i) : kind i=3 ↔ i=q := by
    by_cases hp : i=p
    · subst i; simp [kp,ne]
    · by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h,ne.symm]
  have shadow {i} (h : G.Adj p i) (hq : i≠q) : kind i=1 := by simp [kind,h.ne.symm,hq,h]
  have ordinary {i} (h : G.Adj q i) (hp : i≠p) : kind i=0 := by
    have no : ¬G.Adj p i := fun pi => tri _ (is3Clique_triple_iff.mpr ⟨pq,pi,h⟩)
    simp [kind,h.ne.symm,hp,no]
  have core {i} (hp : i≠p) (hq : i≠q) : kind i<2 := by
    by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have edge (i j : Fin 25) :
      (∑ k, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0) +
      (if i=p then if j=q then 2 else 0 else 0) +
      (if i=q then if j=p then 2 else 0 else 0) =
      w i j + (if i=q then w i j else 0) + (if j=q then w i j else 0) := by
    by_cases h : G.Adj i j
    · have typed :
          ((kind i<2 ∧ kind j<2 ∧ (kind i=0 ∨ kind j=0) ∧ (g j=g i+1 ∨ g i=g j+1)) ∨
          (kind i=2 ∧ kind j=1) ∨ (kind i=1 ∧ kind j=2) ∨ (kind i=3 ∧ kind j=0) ∨
          (kind i=0 ∧ kind j=3) ∨ (kind i=2 ∧ kind j=3) ∨ (kind i=3 ∧ kind j=2)) := by
        by_cases ip : i=p
        · subst i
          by_cases jq : j=q
          · subst j; simp [kp,kq]
          · simp [kp,shadow h jq]
        by_cases iq : i=q
        · subst i
          by_cases jp : j=p
          · subst j; simp [kp,kq]
          · simp [kq,ordinary h jp]
        by_cases jp : j=p
        · subst j; simp [kp,shadow h.symm iq]
        by_cases jq : j=q
        · subst j; simp [kq,ordinary h.symm ip]
        apply Or.inl
        refine ⟨core ip iq,core jp jq,?_,maps i ip iq j jp jq h⟩
        by_cases pi : G.Adj p i
        · have pj : ¬G.Adj p j := fun z => tri _ (is3Clique_triple_iff.mpr ⟨pi,z,h⟩)
          exact Or.inr (by simp [kind,jp,jq,pj])
        · exact Or.inl (by simp [kind,ip,iq,pi])
      have eq := pair_masks (kind i) (kind j) (g i) (g j) typed
      change (∑ k, if color k i=color k j then (1:ℕ) else 0) +
        (if kind i=2 ∧ kind j=3 then 2 else 0) +
        (if kind i=3 ∧ kind j=2 then 2 else 0) =
        1+(if kind i=3 then 1 else 0)+(if kind j=3 then 1 else 0) at eq
      simpa only [h,true_and,w,if_true,two,three,ite_and] using eq
    · have npq : ¬(i=p ∧ j=q) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq)
      have nqp : ¬(i=q ∧ j=p) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq.symm)
      simp [h,w,← ite_and,npq,nqp]
  let cost (k : Fin 5) := ∑ i,∑ j, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl (fun j _ => edge i j))
  simp only [sum_add_distrib] at eq
  have point (a b : Fin 25) :
      (∑ i : Fin 25, ∑ j : Fin 25, if i=a then if j=b then (2:ℕ) else 0 else 0) = 2 := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have row : (∑ i : Fin 25,∑ j : Fin 25, if i=q then w i j else 0)=∑ j,w q j := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have col : (∑ i : Fin 25,∑ j : Fin 25, if j=q then w i j else 0)=∑ j,w q j := by
    simp only [sum_ite_eq',mem_univ,if_true]
    exact sum_congr rfl (fun i _ => by simp only [w,G.adj_comm i q])
  have swap : (∑ k,cost k) = ∑ i,∑ j,∑ k,if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0 := by
    dsimp only [cost]
    rw [sum_comm]
    simp_rw [sum_comm (s:= (univ : Finset (Fin 5))) (t:= (univ : Finset (Fin 25)))]
  rw [← swap,point,point,col,row] at eq
  obtain ⟨k,_,hk⟩ := univ.exists_min_image cost univ_nonempty
  have small := sum_le_sum (s:=univ) (f:=fun _ => cost k) hk
  have bound : 5 * cost k ≤ ∑ k,cost k := by simpa using small
  exact ⟨color k,by change 5*cost k+4 ≤ _; omega⟩

/-- Color two independent neighborhoods oppositely. Extending over their
complement spends at most half its degree sum, rounded down. -/
lemma small_exterior (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (_pq : G.Adj p q) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
    (∑ i ∈ R,d i) ≤ 51 →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  intro w d R bound
  let T := Rᶜ
  let b (i : Fin 25) := decide (G.Adj p i)
  have notR (i) : i ∈ T ↔ i ∉ R := mem_compl
  have inside (i) (hi : i ∈ T) : G.Adj p i ∨ G.Adj q i := by
    by_contra! h
    exact (notR i).mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have mono : (∑ i ∈ T,∑ j ∈ T,if b i=b j then w i j else 0)=0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    by_cases ij : G.Adj i j
    · by_cases pi : G.Adj p i <;> by_cases pj : G.Adj p j
      · exact (tri _ (is3Clique_triple_iff.mpr ⟨pi,pj,ij⟩)).elim
      · simp [b,pi,pj]
      · simp [b,pi,pj]
      · exact (tri _ (is3Clique_triple_iff.mpr
          ⟨(inside i hi).resolve_left pi,(inside j hj).resolve_left pj,ij⟩)).elim
    · simp [w,ij]
  have sym (i j) : w i j = w j i := by simp only [w,G.adj_comm i j]
  have diag (i) : w i i=0 := by simp [w]
  obtain ⟨f,hf⟩ := extendHalf w sym diag T b
  rw [mono] at hf
  have localLe (i j : Fin 25) : w i j ≤
      (if i∈T ∧ j∈T then w i j else 0)+(if i∈R then w i j else 0)+
      (if j∈R then w i j else 0) := by
    by_cases hi : i∈R <;> by_cases hj : j∈R <;> simp [notR,hi,hj]
  have sums := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => localLe i j))
  have rows : (∑ i,∑ j,if i∈R then w i j else 0)=∑ i ∈ R,d i := by
    have e (i : Fin 25) : (∑ j,if i∈R then w i j else 0) = if i∈R then d i else 0 := by
      by_cases hi : i∈R <;> simp [hi,d]
    simp_rw [e,← sum_filter]
    simp
  have cols : (∑ i,∑ j,if j∈R then w i j else 0)=∑ i ∈ R,d i := by
    rw [sum_comm,← rows]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym j i]
  simp only [sum_add_distrib,restrictedSum,rows,cols] at sums
  have eq (i j : Fin 25) : (if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) =
      (if f i=f j then w i j else 0) := by
    by_cases h : f i=f j <;> simp [w,h]
  have he := even_cost G f
  refine ⟨f,?_⟩
  simp only [eq] at he ⊢
  omega

lemma exterior_card (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (p q : Fin 25) (pq : G.Adj p q) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
    R.card + d p + d q = 25 := by
  classical
  intro w d R
  have localEq (i : Fin 25) : (if i ∈ R then 1 else 0) + w p i + w q i = 1 := by
    by_cases hp : G.Adj p i <;> by_cases hq : G.Adj q i <;> simp [R,w,hp,hq]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨pq,hp,hq⟩)).elim
  have sums := sum_congr (s₁:=univ) rfl (fun i _ => localEq i)
  simpa [sum_add_distrib,d] using sums

lemma obstruction_bounds (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (bad : ∀ f : Fin 25 → Bool, 50 < ∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    m ≤ 121 ∧ (120 ≤ m → ∀ v, d v ≤ 17) := by
  classical
  apply degree_bounds
  intro v
  let f (i : Fin 25) := decide (G.Adj v i)
  have id := root_identity G tri v
  have even := even_cost G f
  have fail := bad f
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  change (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
    2*(∑ i,w v i * ∑ j,w i j) = ∑ i,∑ j,w i j at id
  have count : (∑ i,∑ j,w i j) = 2*G.edgeFinset.card := edge_sum G
  change (∑ i,w v i * ∑ j,w i j) + 26 ≤ G.edgeFinset.card
  omega

lemma cut_of_pair_deletion (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (pq : G.Adj p q) (g : Fin 25 → Fin 5)
    (maps : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) :
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  by_contra! bad
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let d (i : Fin 25) := ∑ j,w i j
  let m := G.edgeFinset.card
  let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
  have size : R.card+d p+d q=25 := exterior_card G tri p q pq
  have count : (∑ i,∑ j,w i j) = 2*m := edge_sum G
  obtain ⟨upper,cap⟩ := obstruction_bounds G tri bad
  change m ≤ 121 at upper
  change 120 ≤ m → ∀ v,d v ≤ 17 at cap
  have lower {p q : Fin 25} (pq : G.Adj p q)
      (hg : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) :
      132 ≤ m+d q := by
    obtain ⟨f,hf⟩ := opposed_pair G tri p q pq g hg
    change 5*_+4 ≤ (∑ i,∑ j,w i j)+2*d q at hf
    have he := even_cost G f
    have hb := bad f
    omega
  have lq := lower pq maps
  have lp := lower pq.symm (fun i a b j c d => maps i b a j d c)
  have den : 120 ≤ m := by omega
  have few : R.card ≤ 3 := by omega
  have bound : (∑ i ∈ R,d i) ≤ 51 := calc
    _ ≤ R.card * 17 := by simpa using R.sum_le_card_nsmul d 17 (fun i _ => cap den i)
    _ ≤ 3 * 17 := Nat.mul_le_mul_right 17 few
    _ = 51 := rfl
  obtain ⟨f,hf⟩ := small_exterior G tri p q pq bound
  exact (not_lt_of_ge hf) (bad f)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3.H2 := by
  classical
  intro arithmetic resistant G tri _
  by_cases rigid : ∀ x y : Fin 25, x ≠ y → ¬ ∃ g : Fin 25 → Fin 5,
    ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u+1=g v ∨ g v+1=g u
  · exact resistant G tri rigid
  · push Not at rigid
    obtain ⟨x,y,different,g,hom⟩ := rigid
    by_cases edge : G.Adj x y
    · apply cut_of_pair_deletion G tri x y edge g
      intro u ux uy v vx vy huv
      exact (hom u v ux uy vx vy huv).imp Eq.symm Eq.symm
    · exact cut_of_independent_pair arithmetic G tri x y different edge g hom

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3
