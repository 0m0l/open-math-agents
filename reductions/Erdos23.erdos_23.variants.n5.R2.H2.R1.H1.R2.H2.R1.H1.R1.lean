import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @Digital-ZEL
/-!
# The 22-vertex cut problem after testing every pivot

A weighted star flip removes the low degree profiles. For a pivot of
degree eight to ten, a dense remainder admits a bipartition with
few missing edges. Try both orientations and average the attachment
costs. Any global cut restricts to a solution at the original pivot.
Also color the disjoint independent neighborhoods of each edge oppositely,
then insert the rest greedily. At endpoint sum at least eighteen, failure
requires exactly four uncovered vertices, at least two of degree ten.
The two hypotheses retain only graphs surviving these tests everywhere.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 6 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 7) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 8 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 10) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y →
      18 ≤ (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card →
      let U := W \ (W.filter (K.Adj x) ∪ W.filter (K.Adj y))
      (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card = 18 ∧
        U.card = 4 ∧ 2 ≤ (U.filter (fun z => (W.filter (K.Adj z)).card = 10)).card ∧
        18 ≤ ∑ z ∈ U, (W.filter (K.Adj z)).card / 2) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

theorem cover_or_regular (K : SimpleGraph (Fin 25)) (T : Finset (Fin 25)) (size : T.card = 9)
    (dense : 36 ≤ ∑ x ∈ T, (T.filter (K.Adj x)).card) :
    (∃ x ∈ T, ∃ y ∈ T, K.Adj x y ∧
       9 ≤ (T.filter (K.Adj x)).card + (T.filter (K.Adj y)).card) ∨
    (∀ x ∈ T, 4 ≤ (T.filter (K.Adj x)).card) := by
  let d (x : (Fin 25)) := (T.filter (K.Adj x)).card
  let a (i j : (Fin 25)) : ℕ := if K.Adj i j then 1 else 0
  have row (i : (Fin 25)) : (∑ j ∈ T, a i j) = d i := by simp only [d, a, card_filter]
  by_cases big : ∃ x ∈ T, ∃ y ∈ T, K.Adj x y ∧ 9 ≤ d x + d y
  · exact Or.inl big
  right
  have moment : (∑ i ∈ T, d i * d i) + (∑ i ∈ T, d i * d i) ≤
      8 * ∑ i ∈ T, d i := by
    have L : (∑ i ∈ T, ∑ j ∈ T, d i * a i j) = ∑ i ∈ T, d i * d i := by
      simp_rw [← mul_sum, row]
    have R : (∑ i ∈ T, ∑ j ∈ T, d j * a i j) = ∑ i ∈ T, d i * d i := by
      rw [sum_comm, ← L]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [a, adj_comm]
    rw [← congrArg₂ (· + ·) L R, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← row i, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [row i]
    by_cases h : K.Adj i j
    · have small : ¬ 9 ≤ d i + d j := fun h' => big ⟨i,hi,j,hj,h,h'⟩
      simp only [a, if_pos h, mul_one]
      omega
    · simp [a,h]
  change 36 ≤ ∑ i ∈ T, d i at dense
  intro x hx
  change 4 ≤ d x
  by_contra! bad
  have strict : (∑ i ∈ T, 8 * d i) < ∑ i ∈ T, (d i * d i + 16) := by
    apply sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg ((d i : ℤ) - 4)]
    · exact ⟨x,hx,by interval_cases h : d x <;> decide⟩
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, size] at strict
  omega

lemma bipartition (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3)
    (T : Finset (Fin 25)) (size : T.card = 9)
    (dense : 36 ≤ ∑ x ∈ T, (T.filter (K.Adj x)).card) :
    ∃ A B : Finset (Fin 25), A ∪ B = T ∧ Disjoint A B ∧
      (∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j) ∧ (∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) := by
  rcases cover_or_regular K T size dense with ⟨x,_,y,_,xy,big⟩ | reg
  · let A := T.filter (K.Adj x)
    let B := T.filter (K.Adj y)
    have dis : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun i hi hj => ?_
      exact tri _ (is3Clique_triple_iff.mpr
        ⟨xy, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩)
    have cover : A ∪ B = T := by
      apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      rw [card_union_of_disjoint dis, size]
      exact big
    have ind (z : (Fin 25)) (i : (Fin 25)) (hi : i ∈ T.filter (K.Adj z)) (j : (Fin 25))
        (hj : j ∈ T.filter (K.Adj z)) (ij : K.Adj i j) : False :=
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, ij⟩)
    exact ⟨A,B,cover,dis,ind x,ind y⟩
  · let H := K.induce (T : Set (Fin 25))
    have free : H.CliqueFree 3 :=
      tri.comap (Embedding.induce (T : Set (Fin 25))).isContained
    have cardH : Fintype.card ↥(T : Set (Fin 25)) = 9 := by simpa using size
    have : Nonempty ↥(T : Set (Fin 25)) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
    have deg : (T.filter (K.Adj x.val)).card = H.degree x := by
      rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
      change (∑ j, if H.Adj x j then (1 : ℕ) else 0) = H.degree x
      rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
      simp
    obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := H) (r := 2) free
      (by rw [cardH, hx, ← deg]; exact reg x.val x.property)
    let f (i : (Fin 25)) := if h : i ∈ T then paint ⟨i,h⟩ else 0
    have ne (i : (Fin 25)) (hi : i ∈ T) (j : (Fin 25)) (hj : j ∈ T) (ij : K.Adj i j) : f i ≠ f j := by
      simp only [f, dif_pos hi, dif_pos hj]
      exact paint.valid (show H.Adj ⟨i,hi⟩ ⟨j,hj⟩ from ij)
    refine ⟨T.filter (fun i => f i = 0), T.filter (fun i => f i ≠ 0), ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [mem_union, mem_filter]
      by_cases h : f i = 0 <;> simp [h]
    · exact Finset.disjoint_left.mpr fun i h g => (mem_filter.mp g).2 (mem_filter.mp h).2
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (by omega)

theorem bipartite_count (K : SimpleGraph (Fin 25)) (T A B : Finset (Fin 25))
    (cover : A ∪ B = T) (dis : Disjoint A B)
    (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
    (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
    (∑ x ∈ T, (T.filter (K.Adj x)).card) = 2 * ∑ x ∈ A, (B.filter (K.Adj x)).card := by
  have left (i : (Fin 25)) (hi : i ∈ A) : T.filter (K.Adj i) = B.filter (K.Adj i) := by
    ext j
    simp only [mem_filter, ← cover, mem_union]
    exact ⟨fun ⟨m,e⟩ => ⟨m.resolve_left (fun h => ia i hi j h e), e⟩,
      fun ⟨m,e⟩ => ⟨Or.inr m,e⟩⟩
  have right (i : (Fin 25)) (hi : i ∈ B) : T.filter (K.Adj i) = A.filter (K.Adj i) := by
    ext j
    simp only [mem_filter, ← cover, mem_union]
    exact ⟨fun ⟨m,e⟩ => ⟨m.resolve_right (fun h => ib i hi j h e), e⟩,
      fun ⟨m,e⟩ => ⟨Or.inl m,e⟩⟩
  have split (f : (Fin 25) → ℕ) : (∑ i ∈ T, f i) = (∑ i ∈ A, f i) + ∑ i ∈ B, f i :=
    by rw [← cover, sum_union dis]
  rw [split, two_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [left i hi]
  · calc
      _ = ∑ i ∈ B, (A.filter (K.Adj i)).card := sum_congr rfl fun i hi => by rw [right i hi]
      _ = _ := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [adj_comm]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1.H1 := by
  -- Slack at a center pays the charges of its crossing neighbors.
  let mono (G : SimpleGraph (Fin 25)) (c : (Fin 25) → Bool) (i j : (Fin 25)) : ℕ :=
    if G.Adj i j ∧ c i = c j then 1 else 0
  let loss (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) : ℕ :=
    ∑ i ∈ W, ∑ j ∈ W, mono G c i j
  let degree (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (i : (Fin 25)) : ℕ :=
    (W.filter (G.Adj i)).card
  let bad (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) (i : (Fin 25)) : ℕ :=
    ∑ j ∈ W, mono G c i j
  let diff (G : SimpleGraph (Fin 25)) (c : (Fin 25) → Bool) (i j : (Fin 25)) : ℤ :=
    (if G.Adj i j then 1 else 0) - 2 * (mono G c i j : ℤ)
  let slack (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) (i : (Fin 25)) : ℤ :=
    ∑ j ∈ W, diff G c i j

  have slackEq (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) (i : (Fin 25)) :
      slack G W c i = (degree G W i : ℤ) - 2 * (bad G W c i : ℤ) := by
    unfold slack degree bad diff
    rw [sum_sub_distrib, ← mul_sum, card_filter]
    simp

  have stable (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool)
      (best : ∀ b, loss G W c ≤ loss G W b) (S : Finset (Fin 25)) (sub : S ⊆ W) :
      ∑ i ∈ S, ∑ j ∈ S, diff G c i j ≤ ∑ i ∈ S, slack G W c i := by
    let b (i : (Fin 25)) := if i ∈ S then !(c i) else c i
    let f (i j : (Fin 25)) := (if i ∈ S then diff G c i j else 0) -
      (if i ∈ S ∧ j ∈ S then diff G c i j else 0)
    have changeCost (i j : (Fin 25)) :
        (mono G b i j : ℤ) - (mono G c i j : ℤ) = f i j + f j i := by
      by_cases x : i ∈ S <;> by_cases y : j ∈ S <;> by_cases e : G.Adj i j <;>
        cases u : c i <;> cases w : c j <;> simp [f,diff,mono,b,x,y,G.adj_comm j i,e,u,w]
    have nonneg : 0 ≤ ∑ i ∈ W, ∑ j ∈ W, ((mono G b i j : ℤ) - (mono G c i j : ℤ)) := by
      simp_rw [sum_sub_distrib]
      exact sub_nonneg.mpr (by simpa [loss] using (show (loss G W c : ℤ) ≤ loss G W b by exact_mod_cast best b))
    simp_rw [changeCost,sum_add_distrib] at nonneg
    have swap : (∑ i ∈ W, ∑ j ∈ W, f j i) = ∑ i ∈ W, ∑ j ∈ W, f i j := sum_comm
    rw [swap] at nonneg
    have restrictEq (h : (Fin 25) → ℤ) : (∑ i ∈ W, if i ∈ S then h i else 0) = ∑ i ∈ S, h i := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    have row (i : (Fin 25)) : (∑ j ∈ W, f i j) =
        if i ∈ S then slack G W c i - ∑ j ∈ S, diff G c i j else 0 := by
      by_cases a : i ∈ S
      · simp only [f,a,if_true,true_and,sum_sub_distrib,restrictEq,slack]
      · simp [f,a]
    simp_rw [row] at nonneg
    rw [restrictEq,sum_sub_distrib] at nonneg
    omega

  let charge (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) (j : (Fin 25)) : ℤ :=
    max 0 (2 - slack G W c j)
  let leaves (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) (i : (Fin 25)) :=
    W.filter (fun j => G.Adj i j ∧ c i ≠ c j ∧ slack G W c j < 2)

  have star (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (W : Finset (Fin 25)) (c : (Fin 25) → Bool)
      (best : ∀ b, loss G W c ≤ loss G W b)
      (v : (Fin 25)) (hv : v ∈ W) : (∑ j ∈ leaves G W c v, charge G W c j) ≤ slack G W c v := by
    let L := leaves G W c v
    have nv : v ∉ L := by simp [L,leaves]
    have sub : insert v L ⊆ W := insert_subset hv (filter_subset _ _)
    have h := stable G W c best (insert v L) sub
    have center (j : (Fin 25)) (hj : j ∈ L) : diff G c v j = 1 := by
      obtain ⟨_,a,b,_⟩ := mem_filter.mp hj
      simp [diff,mono,a,b]
    have leaf (i : (Fin 25)) (hi : i ∈ L) : (∑ j ∈ insert v L, diff G c i j) = 1 := by
      have a := (mem_filter.mp hi).2.1
      have none : (∑ j ∈ L, diff G c i j) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have b := (mem_filter.mp hj).2.1
        have ne : ¬ G.Adj i j := fun e => tri _ (is3Clique_triple_iff.mpr ⟨a,b,e⟩)
        simp [diff,mono,ne]
      rw [sum_insert nv,none,add_zero]
      simpa only [diff,mono,G.adj_comm v i,show (c v = c i) ↔ (c i = c v) from eq_comm] using center i hi

    have eq : (∑ i ∈ L, charge G W c i) = ∑ _i ∈ L, (2:ℤ) - ∑ i ∈ L, slack G W c i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : slack G W c i < 2 := (mem_filter.mp hi).2.2.2
      exact max_eq_right (by omega)
    have lv : (∑ j ∈ L, diff G c v j) = ∑ _j ∈ L, (1:ℤ) := sum_congr rfl center
    have ll : (∑ i ∈ L, ∑ j ∈ insert v L, diff G c i j) = ∑ _i ∈ L, (1:ℤ) :=
      sum_congr rfl leaf
    rw [sum_insert nv, sum_insert nv, ll, lv, sum_insert nv,
      show diff G c v v = 0 by simp [diff,mono]] at h

    rw [show leaves G W c v = L from rfl,eq]
    simp only [sum_const,nsmul_eq_mul,mul_one] at h ⊢
    omega

  have doubleCount (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) :
      (∑ i ∈ W, ∑ j ∈ leaves G W c i, charge G W c j) =
      ∑ j ∈ W, ((degree G W j : ℤ) - bad G W c j) * charge G W c j := by
    simp only [leaves,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases b : slack G W c j < 2
    · unfold degree bad
      rw [card_filter,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases e : G.Adj j i <;> by_cases h : c j = c i <;>
        simp [mono,G.adj_comm i j,e,h,Ne.symm,b]
    · have z : charge G W c j = 0 := max_eq_left (by omega)
      simp [z]
  have evenLoss (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (c : (Fin 25) → Bool) :
      ∃ k : ℕ, loss G W c = 2*k := by
    let M : SimpleGraph ↥(W : Set (Fin 25)) := {
      Adj := fun i j => G.Adj i.val j.val ∧ c i.val = c j.val
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have row (x : ↥(W : Set (Fin 25))) : (∑ j ∈ W, mono G c x.val j) = M.degree x := by
      rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
      change (∑ j, if M.Adj x j then (1 : ℕ) else 0) = M.degree x
      rw [← sum_filter,← neighborFinset_eq_filter, sum_const,nsmul_eq_mul,mul_one,
        card_neighborFinset_eq_degree]
      simp
    refine ⟨M.edgeFinset.card, ?_⟩
    unfold loss
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    simp_rw [row]
    exact M.sum_degrees_eq_twice_card_edges

  let budget (d : ℕ) : ℕ := 5 * (d / 2) + d % 2 - 3

  have localBudget (d b : ℕ) (lo : 4 ≤ d) (ok : 2*b ≤ d) :
      let s := (d : ℤ) - 2*b
      s - ((d : ℤ) - b) * max 0 (2-s) + 5*b ≤ (budget d : ℤ) := by
    intro s
    unfold budget
    by_cases h : 2 ≤ s
    · rw [max_eq_left (by omega : 2-s ≤ 0)]
      simp only [mul_zero]
      omega
    by_cases z : s = 0
    · rw [z,show max 0 (2-(0:ℤ)) = 2 by decide]
      omega
    rw [show s = 1 by omega,show max 0 (2-(1:ℤ)) = 1 by decide]
    omega

  have weighted (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (W : Finset (Fin 25))
      (lo : ∀ i ∈ W, 4 ≤ degree G W i) :
      ∃ c : (Fin 25) → Bool, 5 * loss G W c ≤ ∑ i ∈ W, budget (degree G W i) := by
    obtain ⟨c,_,opt⟩ := exists_min_image univ (loss G W) univ_nonempty
    have best := fun b => opt b (mem_univ _)
    have stars := sum_le_sum (star G tri W c best)
    rw [doubleCount] at stars
    have point (i : (Fin 25)) (hiW : i ∈ W) :
        slack G W c i - ((degree G W i : ℤ) - bad G W c i) * charge G W c i
          + 5 * (bad G W c i : ℤ) ≤ (budget (degree G W i) : ℤ) := by
      have stable_i := star G tri W c best i hiW
      have pos : (0:ℤ) ≤ slack G W c i :=
        (sum_nonneg fun _ _ => le_max_left _ _).trans stable_i
      rw [slackEq] at pos
      unfold charge
      rw [slackEq]
      exact localBudget _ _ (lo i hiW) (by omega)
    have total := sum_le_sum point
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at total
    refine ⟨c,?_⟩
    change 5 * (∑ i ∈ W, bad G W c i) ≤ _
    omega

  -- Missing edges in a bipartite remainder pay for mixed attachments.
  let gaps (K : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) : Finset ((Fin 25) × (Fin 25)) :=
    (A ×ˢ B).filter (fun e => ¬ K.Adj e.1 e.2)

  have crossCount (K : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
      (gaps K A B).card + (∑ i ∈ A, (B.filter (K.Adj i)).card) = A.card * B.card := by
    have h := card_filter_add_card_filter_not (s := A ×ˢ B) (fun e => K.Adj e.1 e.2)
    rw [card_product] at h
    rw [add_comm]
    unfold gaps
    convert h using 2
    simp only [card_filter, sum_product]

  have rect_sub (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3) (A B : Finset (Fin 25)) (i : (Fin 25)) :
      (A.filter (K.Adj i)) ×ˢ (B.filter (K.Adj i)) ⊆ gaps K A B := by
    rintro ⟨x,y⟩ h
    simp only [mem_product, mem_filter] at h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1, h.2.1⟩, fun xy =>
      tri _ (is3Clique_triple_iff.mpr ⟨h.1.2,h.2.2,xy⟩)⟩

  have pairFees (a b : ℕ) (missing : a * b ≤ 3) :
      min a (b+1) + min b (a+1) ≤ 3 := by
    have small : a ≤ 1 ∨ b ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul h.1 h.2
      omega
    omega

  let score (K : SimpleGraph (Fin 25)) (N R S : Finset (Fin 25)) : ℕ :=
    (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
    2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
      (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card

  have partitionScore (K : SimpleGraph (Fin 25)) (N R A B : Finset (Fin 25)) (v : (Fin 25))
      (_vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
      (cover : A ∪ B = R.erase v) (_dis : Disjoint A B)
      (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
      (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
      score K N R A ≤ 2 * ∑ i ∈ N, min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1) := by
    have part {i : (Fin 25)} (hi : i ∈ R) (ne : i ≠ v) : i ∈ A ∨ i ∈ B :=
      mem_union.mp (cover.symm ▸ mem_erase.mpr ⟨ne,hi⟩ : i ∈ A ∪ B)
    have zero : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ A ↔ j ∈ A) then (1 : ℕ) else 0) = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg ?_
      rintro ⟨ij,h⟩
      have iv : i ≠ v := fun eq => iso j hj (eq ▸ ij)
      have jv : j ≠ v := fun eq => iso i hi (eq ▸ ij.symm)
      by_cases a : i ∈ A
      · exact ia i a j (h.mp a) ij
      · exact ib i ((part hi iv).resolve_left a) j ((part hj jv).resolve_left (mt h.mpr a)) ij
    unfold score
    rw [zero, zero_add]
    refine Nat.mul_le_mul_left _ (sum_le_sum fun i _ => min_le_min ?_ ?_)
    · refine card_le_card fun j hj => ?_
      obtain ⟨_,ij,jA⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨jA,ij⟩
    · apply le_trans _ (card_insert_le v (B.filter (K.Adj i)))
      refine card_le_card fun j hj => ?_
      obtain ⟨jr,ij,nA⟩ := mem_filter.mp hj
      by_cases jv : j = v
      · exact mem_insert.mpr (Or.inl jv)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(part jr jv).resolve_left nA,ij⟩))

  have emptyScore (K : SimpleGraph (Fin 25)) (N R : Finset (Fin 25)) (v : (Fin 25))
      (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i) :
      score K N R ∅ = ∑ i ∈ R.erase v, ((R.erase v).filter (K.Adj i)).card := by
    simp only [score, notMem_empty, and_false, filter_false, card_empty, Nat.zero_min,
      sum_const_zero, mul_zero, add_zero, iff_self, and_true]
    simp only [card_filter]
    rw [← add_sum_erase R _ vr]
    rw [show (∑ j ∈ R, if K.Adj v j then (1 : ℕ) else 0) = 0 from
      sum_eq_zero fun j hj => if_neg (iso j hj), zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase R _ vr, if_neg (fun e => iso i (mem_of_mem_erase hi) e.symm), zero_add]

  have eraseCount (K : SimpleGraph (Fin 25)) (T : Finset (Fin 25)) (x : (Fin 25)) (hx : x ∈ T) :
      (∑ i ∈ T, (T.filter (K.Adj i)).card) =
      (∑ i ∈ T.erase x, ((T.erase x).filter (K.Adj i)).card) + 2 * (T.filter (K.Adj x)).card := by
    have split (i : (Fin 25)) : (T.filter (K.Adj i)).card =
        ((T.erase x).filter (K.Adj i)).card + if K.Adj x i then 1 else 0 := by
      simp only [card_filter]
      rw [← add_sum_erase T _ hx, add_comm, K.adj_comm i x]
    have pivot : (∑ i ∈ T.erase x, if K.Adj x i then 1 else 0) = (T.filter (K.Adj x)).card := by
      rw [card_filter, ← add_sum_erase T _ hx]
      simp
    rw [← add_sum_erase T _ hx]
    conv_lhs =>
      rhs
      arg 2
      ext i
      rw [split i]
    rw [sum_add_distrib, pivot]
    omega

  have addVertex (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3)
      (T A B : Finset (Fin 25)) (x : (Fin 25)) (hx : x ∈ T) (n m : ℕ) (size : T.card = n)
      (gap : (n-1)*(n-1) + 4 < 2*m)
      (dense : m ≤ ∑ z ∈ T, (T.filter (K.Adj z)).card)
      (cover : A ∪ B = T.erase x) (dis : Disjoint A B)
      (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
      (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
      ∃ U Z : Finset (Fin 25), U ∪ Z = T ∧ Disjoint U Z ∧
        (∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j) ∧ (∀ i ∈ Z, ∀ j ∈ Z, ¬ K.Adj i j) := by
    have mass := card_union_of_disjoint dis
    rw [cover,card_erase_of_mem hx,size] at mass
    have bound : 4 * (A.card * B.card) ≤ (n-1)*(n-1) := by
      rw [mass]
      nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
    have total : (T.filter (K.Adj x)).card =
        (A.filter (K.Adj x)).card + (B.filter (K.Adj x)).card := by
      have erase : (T.erase x).filter (K.Adj x) = T.filter (K.Adj x) := by
        ext i
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
      rw [← erase,← cover,filter_union,card_union_of_disjoint
        (dis.mono (filter_subset _ _) (filter_subset _ _))]
    have empty : (A.filter (K.Adj x)).card = 0 ∨ (B.filter (K.Adj x)).card = 0 := by
      by_contra! h
      rw [eraseCount K T x hx,bipartite_count K _ A B cover dis ia ib,total] at dense
      have rect := card_le_card (rect_sub K tri A B x)
      rw [card_product] at rect
      have charge : (A.filter (K.Adj x)).card + (B.filter (K.Adj x)).card ≤
          (A.filter (K.Adj x)).card * (B.filter (K.Adj x)).card + 1 := by
        have a : 1 ≤ (A.filter (K.Adj x)).card := by omega
        have b : 1 ≤ (B.filter (K.Adj x)).card := by omega
        nlinarith
      have := crossCount K A B
      omega
    have insertInd (U : Finset (Fin 25)) (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j)
        (none : (U.filter (K.Adj x)).card = 0) :
        ∀ i ∈ insert x U, ∀ j ∈ insert x U, ¬ K.Adj i j := by
      have no (i) (hi : i ∈ U) (e : K.Adj x i) : False :=
        (notMem_empty i) (card_eq_zero.mp none ▸ (mem_filter.mpr ⟨hi,e⟩ : i ∈ U.filter (K.Adj x)))
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl | hiU <;> rcases mem_insert.mp hj with rfl | hjU
      · exact ij.ne rfl
      · exact no _ hjU ij
      · exact no _ hiU ij.symm
      · exact ind _ hiU _ hjU ij
    have neg : x ∉ A ∪ B := by rw [cover]; simp
    simp only [mem_union,not_or] at neg
    rcases empty with ha|hb
    · exact ⟨insert x A,B,by rw [insert_union,cover,insert_erase hx],
        disjoint_insert_left.mpr ⟨neg.2,dis⟩,insertInd A ia ha,ib⟩
    · exact ⟨insert x B,A,by rw [insert_union,union_comm B A,cover,insert_erase hx],
        disjoint_insert_left.mpr ⟨neg.1,dis.symm⟩,insertInd B ib hb,ia⟩

  have nextSplit (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3)
      (n m p : ℕ) (pos : 0 < n)
      (gap : (n-1)*(n-1) + 4 < 2*m) (step : p + 2*(2*n/5) ≤ m)
      (prev : ∀ X : Finset (Fin 25), X.card = n-1 →
        p ≤ (∑ z ∈ X, (X.filter (K.Adj z)).card) →
        ∃ A B : Finset (Fin 25), A ∪ B = X ∧ Disjoint A B ∧
          (∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j) ∧ (∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j))
      (T : Finset (Fin 25)) (size : T.card = n)
      (dense : m ≤ ∑ z ∈ T, (T.filter (K.Adj z)).card) :
      ∃ U Z : Finset (Fin 25), U ∪ Z = T ∧ Disjoint U Z ∧
        (∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j) ∧ (∀ i ∈ Z, ∀ j ∈ Z, ¬ K.Adj i j) := by
    by_cases low : ∃ x ∈ T, (T.filter (K.Adj x)).card ≤ 2*n/5
    · obtain ⟨x,hx,degree⟩ := low
      have dense' := dense
      rw [eraseCount K T x hx] at dense'
      obtain ⟨A,B,cover,dis,ia,ib⟩ := prev (T.erase x)
        (by rw [card_erase_of_mem hx,size]) (by omega)
      exact addVertex K tri T A B x hx n m size gap dense cover dis ia ib
    push Not at low
    let H := K.induce (T : Set (Fin 25))
    have free : H.CliqueFree 3 :=
      tri.comap (Embedding.induce (T : Set (Fin 25))).isContained
    have cardH : Fintype.card ↥(T : Set (Fin 25)) = n := by simpa using size
    have : Nonempty ↥(T : Set (Fin 25)) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
    have deg : (T.filter (K.Adj x.val)).card = H.degree x := by
      rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
      change (∑ j, if H.Adj x j then (1 : ℕ) else 0) = H.degree x
      rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
      simp
    obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := H) (r := 2) free
      (by rw [cardH, hx, ← deg]; exact low x.val x.property)
    let f (i : (Fin 25)) := if h : i ∈ T then paint ⟨i,h⟩ else 0
    have ne (i : (Fin 25)) (hi : i ∈ T) (j : (Fin 25)) (hj : j ∈ T) (ij : K.Adj i j) : f i ≠ f j := by
      simp only [f, dif_pos hi, dif_pos hj]
      exact paint.valid (show H.Adj ⟨i,hi⟩ ⟨j,hj⟩ from ij)
    refine ⟨T.filter (fun i => f i = 0), T.filter (fun i => f i ≠ 0), ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [mem_union, mem_filter]
      by_cases h : f i = 0 <;> simp [h]
    · exact Finset.disjoint_left.mpr fun i h g => (mem_filter.mp g).2 (mem_filter.mp h).2
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (by omega)

  have fiveGaps (a b : ℕ) (h : a*b ≤ 5) : min a (b+1) + min b (a+1) ≤ 4 := by
    by_cases x : 2 ≤ a
    · by_cases y : 2 ≤ b
      · have := Nat.mul_le_mul_left a y
        have := Nat.mul_le_mul_right b x
        omega
      omega
    omega

  have denseCore (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3) (N R : Finset (Fin 25))
      (v : (Fin 25)) (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
      (n : 8 ≤ N.card ∧ N.card ≤ 10) (size : (R.erase v).card + N.card = 21)
      (dense : (if N.card = 10 then 54 else if N.card = 9 then 66 else 76) ≤
        ∑ z ∈ R.erase v, ((R.erase v).filter (K.Adj z)).card) :
      ∃ S ⊆ R, score K N R S ≤ 34 := by
    let T := R.erase v
    have step10 := nextSplit K tri 10 44 36 (by decide) (by decide) (by decide) (bipartition K tri)
    have step11 := nextSplit K tri 11 54 44 (by decide) (by decide) (by decide) step10
    have step12 := nextSplit K tri 12 66 54 (by decide) (by decide) (by decide) step11
    have step13 := nextSplit K tri 13 76 66 (by decide) (by decide) (by decide) step12
    have splitT : ∃ A B : Finset (Fin 25), A ∪ B = T ∧ Disjoint A B ∧
        (∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j) ∧ (∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) := by
      split at dense
      · exact step11 T (by unfold T; omega) dense
      split at dense
      · exact step12 T (by unfold T; omega) dense
      exact step13 T (by unfold T; omega) dense
    obtain ⟨A,B,cover,dis,ia,ib⟩ := splitT
    have mass := card_union_of_disjoint dis
    rw [cover] at mass
    change T.card + N.card = 21 at size
    rw [bipartite_count K T A B cover dis ia ib] at dense
    have cross := crossCount K A B
    have bound (m : ℕ) (h : A.card + B.card = m) : 4 * (A.card * B.card) ≤ m*m := by
      subst m
      nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
    let c := if N.card = 8 then 4 else 3
    have cap : c * N.card ≤ 35 := by unfold c; split <;> omega
    have fees (i : (Fin 25)) (_ : i ∈ N) :
        min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1) +
        min (B.filter (K.Adj i)).card ((A.filter (K.Adj i)).card+1) ≤ c := by
      have rect := card_le_card (rect_sub K tri A B i)
      rw [card_product] at rect
      split at dense
      · have := bound 11 (by omega)
        exact (pairFees _ _ (by omega)).trans (by unfold c; split <;> omega)
      split at dense
      · have := bound 12 (by omega)
        exact (pairFees _ _ (by omega)).trans (by unfold c; split <;> omega)
      have := bound 13 (by omega)
      rw [show c = 4 by unfold c; split <;> omega]
      exact fiveGaps _ _ (by omega)
    have total := sum_le_sum fees
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at total
    have sub : A ∪ B ⊆ R := cover.symm ▸ (erase_subset v R)
    have l := partitionScore K N R A B v vr iso cover dis ia ib
    have r := partitionScore K N R B A v vr iso ((union_comm _ _).trans cover) dis.symm ib ia
    by_cases h : score K N R A ≤ 34
    · exact ⟨A,subset_union_left.trans sub,h⟩
    exact ⟨B,subset_union_right.trans sub,by omega⟩

  -- Restrict a coloring and transfer a successful test at any pivot.
  have restrictCut (W N : Finset (Fin 25)) (K : SimpleGraph (Fin 25)) (sub : N ⊆ W)
      (c : (Fin 25) → Bool) (small : loss K W c ≤ 34) :
      ∃ S ⊆ W \ N, score K N (W \ N) S ≤ 34 := by
    let R := W \ N
    let S := R.filter (fun i => c i = true)
    let f := mono K c
    have outside {i : (Fin 25)} (hi : i ∈ R) : i ∈ S ↔ c i = true := by simp [S,hi]
    have split (g : (Fin 25) → ℕ) :
        (∑ i ∈ W, g i) = (∑ i ∈ R, g i) + ∑ i ∈ N, g i :=
      (sum_sdiff sub).symm
    have rr : (∑ i ∈ R, ∑ j ∈ R, f i j) =
        ∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp only [f,mono,outside hi,outside hj]
      cases c i <;> cases c j <;> simp
    have rn : (∑ i ∈ R, ∑ j ∈ N, f i j) = ∑ i ∈ N, ∑ j ∈ R, f i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [f,mono,K.adj_comm j i,show (c j = c i) ↔ (c i = c j) from eq_comm]
    have nr : (∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
          (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) ≤ ∑ i ∈ N, ∑ j ∈ R, f i j := by
      refine sum_le_sum fun i _ => ?_
      rw [card_filter,card_filter]
      cases h : c i
      · refine (min_le_right _ _).trans (le_of_eq (sum_congr rfl fun j hj => ?_))
        simp [f,mono,h,outside hj]
      · refine (min_le_left _ _).trans (le_of_eq (sum_congr rfl fun j hj => ?_))
        simp [f,mono,h,outside hj]
    change (∑ i ∈ W, ∑ j ∈ W, f i j) ≤ 34 at small
    rw [split] at small
    simp_rw [show ∀ i, (∑ j ∈ W, f i j) = (∑ j ∈ R, f i j) + ∑ j ∈ N, f i j from
      fun i => split (f i)] at small
    rw [sum_add_distrib,sum_add_distrib,rr,rn] at small
    refine ⟨S,filter_subset _ _,?_⟩
    change score K N R S ≤ 34
    unfold score
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 nr) _) ?_
    rw [two_mul,← add_assoc]
    rw [← add_assoc] at small
    exact (Nat.le_add_right _ _).trans small

  have window (K : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
      (tri : K.CliqueFree 3) (hi : ∀ i ∈ W, degree K W i ≤ 10)
      (hard : ¬ ∃ c : (Fin 25) → Bool, loss K W c ≤ 34) (v : (Fin 25)) (hv : v ∈ W) :
      let N := W.filter (K.Adj v)
      let R := W \ N
      let T := R.erase v
      let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
      36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
      ∀ w ∈ W, 34 < score K N R (R.filter (K.Adj w)) := by
    intro N R T vol
    have sub : N ⊆ W := filter_subset _ _
    have vr : v ∈ R := mem_sdiff.mpr ⟨hv,by simp [N]⟩
    have iso : ∀ i ∈ R, ¬ K.Adj v i := fun i hi e =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    have ind : ∀ i ∈ N, ∀ j ∈ N, ¬ K.Adj i j := fun i hi j hj ij =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
    have fail (S : Finset (Fin 25)) : 36 ≤ score K N R S := by
      obtain ⟨c,h⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1.extendCut W N K sub ind S
      change loss K W c = score K N R S at h
      obtain ⟨k,e⟩ := evenLoss K W c
      have no : ¬ loss K W c ≤ 34 := fun l => hard ⟨c,l⟩
      omega
    refine ⟨?_,?_,fun w _ => lt_of_lt_of_le (by decide : 34 < 36) (fail _)⟩
    · exact (fail ∅).trans_eq (emptyScore K N R v vr iso)
    · intro high
      by_contra! big
      have mass : (R.erase v).card + N.card = 21 := by
        rw [card_erase_of_mem vr,show R.card = W.card - N.card from card_sdiff_of_subset sub]
        have bound : N.card ≤ 10 := hi v hv
        omega
      obtain ⟨S,_,cheap⟩ := denseCore K tri N R v vr iso ⟨high,hi v hv⟩ mass big
      have := fail S
      omega

  have addOne (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) (x : (Fin 25)) (hx : x ∉ S) (c : (Fin 25) → Bool) :
      ∃ b : (Fin 25) → Bool, loss G (insert x S) b ≤ loss G S c + 2 * (degree G S x / 2) := by
    let f (i : Bool) := ∑ j ∈ S, if G.Adj x j ∧ i = c j then (1 : ℕ) else 0
    have total : f true + f false = degree G S x := by
      unfold f degree
      rw [← sum_add_distrib,card_filter]
      refine sum_congr rfl fun j _ => ?_
      cases h : c j <;> simp
    obtain ⟨a,ha⟩ : ∃ i, 2 * f i ≤ degree G S x := by
      by_cases h : f true ≤ f false
      · exact ⟨true,by omega⟩
      · exact ⟨false,by omega⟩
    let b := fun i => if i = x then a else c i
    have bx : b x = a := by simp [b]
    have eq (i : (Fin 25)) (hi : i ∈ S) : b i = c i := if_neg (fun (e : i = x) => hx (e ▸ hi))
    let F := fun i j => if G.Adj i j ∧ b i = b j then (1:ℕ) else 0
    have l : (∑ j ∈ S, F x j) = f a :=
      sum_congr rfl fun j hj => by simp only [F,bx,eq j hj]
    have r : (∑ i ∈ S, F i x) = f a :=
      sum_congr rfl fun i hi => by simp only [F,bx,eq i hi,G.adj_comm i x,eq_comm (a := c i)]
    have sub : (∑ i ∈ S, ∑ j ∈ S, F i j) = loss G S c :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [F,eq i hi,eq j hj,mono]
    refine ⟨b,?_⟩
    change (∑ i ∈ insert x S, ∑ j ∈ insert x S, F i j) ≤ _
    simp only [sum_insert hx, sum_add_distrib, l, r, sub, show F x x = 0 by simp [F]]
    omega

  have grow (G : SimpleGraph (Fin 25)) (W S : Finset (Fin 25)) (sub : S ⊆ W) (c : (Fin 25) → Bool) (U : Finset (Fin 25))
      (inside : U ⊆ W) (sep : Disjoint U S) :
      ∃ b : (Fin 25) → Bool, loss G (U ∪ S) b ≤ loss G S c + 2 * ∑ z ∈ U, degree G W z / 2 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨c,by simp⟩
    | @insert x U hx ih =>
      rw [insert_subset_iff] at inside
      rw [disjoint_insert_left] at sep
      obtain ⟨b,hb⟩ := ih inside.2 sep.2
      have out : x ∉ U ∪ S := by simp [hx,sep.1]
      obtain ⟨d,hd⟩ := addOne G _ x out b
      have less : degree G (U ∪ S) x ≤ degree G W x :=
        card_le_card (filter_subset_filter _ (union_subset inside.2 sub))
      refine ⟨d,?_⟩
      rw [insert_union,sum_insert hx]
      omega

  have edgeBound (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (W : Finset (Fin 25)) {x y : (Fin 25)} (xy : G.Adj x y) :
      let U := W \ (W.filter (G.Adj x) ∪ W.filter (G.Adj y))
      U.card + degree G W x + degree G W y = W.card ∧
      ∃ c : (Fin 25) → Bool, loss G W c ≤ 2 * ∑ z ∈ U, degree G W z / 2 := by
    intro U
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    have sub : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
    let f := fun i => decide (i ∈ A)
    have free : loss G (A ∪ B) f = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg ?_
      rintro ⟨ij,e⟩
      have same : i ∈ A ↔ j ∈ A := by simpa [f] using e
      by_cases h : i ∈ A
      · exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp h).2,
          (mem_filter.mp (same.mp h)).2,ij⟩)
      · exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp ((mem_union.mp hi).resolve_left h)).2,
          (mem_filter.mp ((mem_union.mp hj).resolve_left (mt same.mpr h))).2,ij⟩)
    obtain ⟨c,hc⟩ := grow G W _ sub f U sdiff_subset sdiff_disjoint
    have cov : U ∪ (A ∪ B) = W := sdiff_union_of_subset sub
    rw [free,zero_add,cov] at hc
    refine ⟨?_,c,hc⟩
    change U.card + A.card + B.card = W.card
    rw [add_assoc,← card_union_of_disjoint dis,← card_union_of_disjoint
      (show Disjoint U (A ∪ B) from sdiff_disjoint),cov]



  have order22 (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (W : Finset (Fin 25)) (size : W.card = 22)
      (cap : ∀ i ∈ W, degree G W i ≤ 10) {x y : (Fin 25)} (xy : G.Adj x y)
      (heavy : 18 ≤ degree G W x + degree G W y) :
      let U := W \ (W.filter (G.Adj x) ∪ W.filter (G.Adj y))
      (∃ c : (Fin 25) → Bool, loss G W c ≤ 34) ∨
      (degree G W x + degree G W y = 18 ∧ U.card = 4 ∧
       2 ≤ (U.filter (fun z => degree G W z = 10)).card ∧
       18 ≤ ∑ z ∈ U, degree G W z / 2) := by
    intro U
    obtain ⟨sz,c,hc⟩ := edgeBound G tri W xy
    change U.card + degree G W x + degree G W y = W.card at sz
    change loss G W c ≤ 2 * ∑ z ∈ U, degree G W z / 2 at hc
    by_cases small : loss G W c ≤ 34
    · exact Or.inl ⟨c,small⟩
    right
    have lim (z : (Fin 25)) (hz : z ∈ U) :
        degree G W z / 2 ≤ 4 + (if degree G W z = 10 then 1 else 0) := by
      have := cap z (sdiff_subset hz)
      split <;> omega
    have sumlim := sum_le_sum lim
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at sumlim
    have le := card_le_card (filter_subset (fun z => degree G W z = 10) U)
    omega
  intro lower upper W size K tri supp sat minimum excluded v hv top _ maxTen _N _R _cost _failed
  have high (i : (Fin 25)) (hi : i ∈ W) : degree K W i ≤ 10 := (top i hi).trans maxTen
  suffices easy : ∃ c : (Fin 25) → Bool, loss K W c ≤ 34 by
    obtain ⟨c,bound⟩ := easy
    exact restrictCut W (W.filter (K.Adj v)) K (filter_subset _ _) c bound
  by_contra hard
  have all := window K W size tri high hard
  obtain ⟨c,cut⟩ := weighted K tri W minimum
  obtain ⟨k,hk⟩ := evenLoss K W c
  have bad : ¬ loss K W c ≤ 34 := fun h => hard ⟨c,h⟩
  have total : 180 ≤ ∑ i ∈ W, budget (degree K W i) := by omega
  by_cases big : 8 ≤ degree K W v
  · apply hard
    apply upper W size K tri supp sat minimum excluded ⟨v,hv,big⟩ high total all
    intro x _ y _ xy heavy
    exact (order22 K tri W size high xy heavy).resolve_left hard
  have six : 6 ≤ degree K W v := by
    by_contra! small
    have pt (i : (Fin 25)) (hi : i ∈ W) : budget (degree K W i) ≤ 8 := by
      have bound : degree K W i ≤ degree K W v := top i hi
      unfold budget
      omega
    have h := sum_le_sum pt
    rw [sum_const,smul_eq_mul,size] at h
    exact (show ¬ (180:ℕ) ≤ 22 * 8 by decide) (total.trans h)
  exact hard (lower W size K tri supp sat minimum excluded ⟨v,hv,six⟩
    (fun i hi => (top i hi).trans (show degree K W v ≤ 7 by omega)) total all)
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
