import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Order.Preorder.Finite

/-!
# Two nonadjacent roots in the R(3,8) extension problem

Credit: @ipt01titus

The first root leaves a 20-vertex graph with at most 49 edges. A second
root of minimum degree, breaking ties by maximum neighbour-degree sum,
leaves a triangle-free graph with no independent six. The new bounds are
31 edges at order 15 and 37 edges at order 16. The proofs use the way
degree-six neighbourhoods dominate the graph, and column saturation
in the 49-edge case. The order-17 bound follows from the degree cap.

The first-root argument is included from our PR #272636. Its degree
identities and row arguments adapt PRs #13293 and #9042. The elementary
edge bounds adapt commit fb96faa6c1c on R(3,9). No pending file is imported.
-/

open SimpleGraph RamseyNumbers Finset

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem sum_neighbor_degrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, ∑ w ∈ G.neighborFinset v, G.degree w) = ∑ v, G.degree v ^ 2 := by
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    (∑ v, if G.Adj v w then G.degree w else 0) =
        ∑ v ∈ univ.filter (G.Adj w), G.degree w := by
          rw [Finset.sum_filter]
          simp only [G.adj_comm]
    _ = G.degree w^2 := by
      rw [← G.neighborFinset_eq_filter,Finset.sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul,pow_two]
      norm_cast

/-- Restrict the anti-neighbourhood of v to any m of its vertices. An
independent k-set in the restriction would extend by v. -/
theorem extract_anti {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree (k+1)) (v : Fin n)
    (enough : m≤Gᶜ.degree v) :
    let D := G.induce ((Gᶜ.neighborFinset v : Finset (Fin n)) : Set (Fin n))
    ∃ (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
      K.CliqueFree 3 ∧ Kᶜ.CliqueFree k ∧ K.edgeFinset.card≤D.edgeFinset.card := by
  classical
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin n))
  have card : m ≤ Fintype.card B := by rw [Fintype.card_coe]; exact enough
  obtain ⟨f,_⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin m) (s:=(univ : Finset B)) (by simpa using card)
  let K := D.comap f
  let e : K ↪g D := SimpleGraph.Embedding.comap f D
  let into : D ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ B)) G
  let all : K ↪g G := e.trans into
  have transport := Fintype.card_le_of_embedding e.toCopy.mapEdgeSet
  rw [K.card_edgeSet,D.card_edgeSet] at transport
  refine ⟨K,inferInstance,CliqueFree.comap all.isContained tri,?_,transport⟩
  intro S cl
  have mapped : Gᶜ.IsNClique k (S.map all.toEmbedding) := by
    refine ⟨?_,(card_map _).trans cl.card_eq⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (SimpleGraph.Embedding.complEquiv all).map_adj_iff.mpr
      (cl.isClique ha hb (fun h => ne (congrArg all h)))
  apply ind _ (mapped.insert (a:=v) ?_)
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_map.mp hw
  exact (Gᶜ.mem_neighborFinset _ _).mp (f i).property

/-- The neighbors of a neighbor of the root all lie in the antineighborhood,
apart from the root itself. -/
theorem row_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let A (i : N) := (univ : Finset B).filter (fun x => G.Adj i.val x.val)
    ∀ i : N, (A i).card+1=G.degree i.val := by
  intro N B A i
  let f : B ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have root := (G.mem_neighborFinset ..).mp i.property
  have eq : (A i).map f=(G.neighborFinset i.val).erase v := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset ..).mp x.property).ne.symm,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hx).2⟩
    · intro h
      obtain ⟨ne,ha⟩ := mem_erase.mp h
      have adj := (G.mem_neighborFinset ..).mp ha
      have notAdj : ¬G.Adj v y := fun hit =>
        G.isIndepSet_neighborSet_of_triangleFree ht v root hit adj.ne adj
      exact mem_map.mpr ⟨⟨y,(Gᶜ.mem_neighborFinset ..).mpr ⟨ne.symm,notAdj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩
  rw [←card_map (f:=f) (s:=A i),eq,card_erase_add_one ((G.mem_neighborFinset ..).mpr root.symm)]
  rfl

theorem removed_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set V)
    D.edgeFinset.card+(∑ i ∈ N, G.degree i) = G.edgeFinset.card := by
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set V)
  let U : Finset V := univ
  let W (X Y : Finset V) := ∑ i ∈ X, ∑ j ∈ Y, (if G.Adj i j then 1 else 0 : ℕ)
  have flip (X Y) : W X Y = W Y X := by
    unfold W
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have partition (X Y) : W X Y + W Xᶜ Y = W U Y := Finset.sum_add_sum_compl X _
  have total (X) : W X U=∑ i ∈ X, G.degree i := by
    simp [W,U,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vanish : W N N=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    have un : ¬G.Adj a b := fun adj => G.isIndepSet_neighborSet_of_triangleFree ht v
      ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb) adj.ne adj
    simp [un]
  have complement : Nᶜ=insert v B := by
    ext x
    by_cases h : x=v
    · subst x
      simp [N]
    · simp only [N,B,mem_compl,mem_insert,G.mem_neighborFinset,Gᶜ.mem_neighborFinset,SimpleGraph.compl_adj]; tauto
  have absent : v∉B := by simp [B]
  have drop {Z : Finset V} (isolated : ∀ j∈Z,¬G.Adj v j) : W Nᶜ Z=W B Z := by
    rw [complement]
    simp [W,sum_insert absent]
    exact fun x hx => isolated x hx
  have outside : ∀ j∈Nᶜ,¬G.Adj v j := fun j hj adj => (mem_compl.mp hj) ((G.mem_neighborFinset ..).mpr adj)
  have outB : ∀ j∈B,¬G.Adj v j := fun j hj => ((Gᶜ.mem_neighborFinset ..).mp hj).2
  have exactCut : W Nᶜ Nᶜ=W B B := (drop outside).trans ((flip B Nᶜ).trans (drop outB))
  have db : W B B = 2*D.edgeFinset.card := by
    calc
      W B B = ∑ i : B, ∑ j ∈ B, (if G.Adj i.val j then 1 else 0 : ℕ) :=
        (Finset.sum_coe_sort B _).symm
      _ = ∑ i : B, ∑ j : B, (if D.Adj i j then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_coe_sort B (fun j => if G.Adj i.val j then 1 else 0)).symm
      _ = ∑ i : B, D.degree i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
        exact Finset.sum_boole (R:=ℕ) (D.Adj i) univ
      _ = _ := D.sum_degrees_eq_twice_card_edges
  have p1 := partition N U
  have p2 := partition N N
  have p3 := partition N Nᶜ
  have f1 := flip Nᶜ U
  have f2 := flip N U
  have f3 := flip Nᶜ N
  have a := total N
  have b := total U
  have all : (∑ i ∈ U,G.degree i) = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  change D.edgeFinset.card+(∑ i ∈ N,G.degree i)=G.edgeFinset.card
  omega

lemma removed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin n))
    D.edgeFinset.card + (∑ i ∈ N, G.degree i) ≤ G.edgeFinset.card :=
  (removed_eq G ht v).le

lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {V : Type} [Fintype V] [DecidableEq V] {k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : V) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

lemma three_works : IsGraphRamsey 3 3 2 := by
  classical
  rintro G ⟨hG, hc⟩
  apply hG Finset.univ
  refine ⟨?_, by simp⟩
  intro u _ v _ hne
  by_contra h
  apply hc {u, v}
  refine ⟨?_, Finset.card_pair hne⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  refine ⟨hab, ?_⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact h
  · exact fun h' => h h'.symm
  · exact (hab rfl).elim

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma card_edgeFinset_ge_sub {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : Gᶜ.CliqueFree k) : n + 1 - k ≤ G.edgeFinset.card := by
  classical
  let S : Finset (Fin n) := G.edgeFinset.image (fun e => e.out.1)
  have hS : S.card ≤ G.edgeFinset.card := Finset.card_image_le
  have hindep : Gᶜ.IsClique ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne
    refine ⟨hne, fun hadj => ?_⟩
    let e : Sym2 (Fin n) := s(u, v)
    have hmem : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have hpt : e.out.1 ∈ e := by
      have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
      exact Eq.mp (congrArg (fun x => e.out.1 ∈ x) hq) (by simp)
    have hinS : e.out.1 ∈ S := Finset.mem_image.mpr ⟨e, hmem, rfl⟩
    rcases Sym2.mem_iff.mp hpt with heq | heq
    · rw [heq] at hinS
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hu)) hinS
    · rw [heq] at hinS
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hv)) hinS
  have hlt : Sᶜ.card < k := by
    by_contra! hge
    exact hc.mono hge Sᶜ ⟨hindep, rfl⟩
  have hcompl := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hcompl
  omega

lemma gy_step {n k m : ℕ} (hr : IsGraphRamsey m 3 k) (lb : ℕ → ℕ)
    (hlb : ∀ d, n - 1 - d < m → ∀ (H : SimpleGraph (Fin (n - 1 - d))) [DecidableRel H.Adj],
      H.CliqueFree 3 → Hᶜ.CliqueFree k → lb (n - 1 - d) ≤ H.edgeFinset.card)
    (a b : ℕ)
    (hstep : ∀ d, d ≤ k → n - 1 - d < m → a + b * d ≤ d ^ 2 + lb (n - 1 - d))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) :
    n * a + 2 * b * G.edgeFinset.card ≤ n * G.edgeFinset.card := by
  have hlocal (v : Fin n) :
      lb (n - 1 - G.degree v) + ∑ w ∈ G.neighborFinset v, G.degree w ≤ G.edgeFinset.card := by
    have hdc := nonneighbors_lt hr G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    obtain ⟨H,dec,htH,hiH,heH⟩ := extract_anti
      (m := n - 1 - G.degree v) G ht hc v (by rw [G.degree_compl,Fintype.card_fin])
    have he := @hlb (G.degree v) hdc H dec htH hiH
    exact (Nat.add_le_add_right (he.trans heH) _).trans (removed G ht v)
  have hsum_local := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hlocal v)
  rw [Finset.sum_add_distrib, sum_neighbor_degrees, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_local
  have hpoint (v : Fin n) : a + b * G.degree v ≤ G.degree v ^ 2 + lb (n - 1 - G.degree v) := by
    have hd := degree_lt G ht hc v
    have hdc := nonneighbors_lt hr G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    exact hstep (G.degree v) (by omega) hdc
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hsum_pt
  have hcomm : b * (2 * G.edgeFinset.card) = 2 * b * G.edgeFinset.card := by ring
  omega

/- Extremal edge bounds ladder. -/

lemma e33_3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 1 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e33_4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 2 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e33_5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 5 ≤ G.edgeFinset.card := by
  have hdeg (v : Fin 5) : 2 ≤ G.degree v := by
    have hdc := nonneighbors_lt three_works G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun v _ => hdeg v)
  have htot := G.sum_degrees_eq_twice_card_edges
  simp at hsum
  omega

private lemma lb33_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 3 → (fun m : ℕ => match m with
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | _ => 0) m ≤ H.edgeFinset.card
  | 3, H, _, ht, hc => e33_3 H ht hc
  | 4, H, _, ht, hc => e33_4 H ht hc
  | 5, H, _, ht, hc => e33_5 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | _ + 6, _, _, _, _ => Nat.zero_le _

lemma e34_4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 1 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 2 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 3 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 6 ≤ G.edgeFinset.card := by
  have h := gy_step six_works (fun m : ℕ => match m with
    | 3 => 1
    | 4 => 2
    | 5 => 5
    | _ => 0) (fun _ _ => lb33_ok _) 6 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e34_8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step six_works (fun m : ℕ => match m with
    | 3 => 1
    | 4 => 2
    | 5 => 5
    | _ => 0) (fun _ _ => lb33_ok _) 7 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

private lemma lb34_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 4 → (fun m : ℕ => match m with
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 6
  | 8 => 10
  | _ => 0) m ≤ H.edgeFinset.card
  | 4, H, _, ht, hc => e34_4 H ht hc
  | 5, H, _, ht, hc => e34_5 H ht hc
  | 6, H, _, ht, hc => e34_6 H ht hc
  | 7, H, _, ht, hc => e34_7 H ht hc
  | 8, H, _, ht, hc => e34_8 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | _ + 9, _, _, _, _ => Nat.zero_le _

lemma e35_9 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 7 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 7 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e35_10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 10 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_11 (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 12 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 20 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 16 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 26 ≤ G.edgeFinset.card := by
  have hdeg (v : Fin 13) : 4 ≤ G.degree v := by
    have hdc := nonneighbors_lt nine_works G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 13))) (fun v _ => hdeg v)
  have htot := G.sum_degrees_eq_twice_card_edges
  simp at hsum
  omega

lemma lb35_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 5 → (fun m : ℕ => match m with
  | 8 => 4
  | 9 => 7
  | 10 => 10
  | 11 => 15
  | 12 => 20
  | 13 => 26
  | _ => 0) m ≤ H.edgeFinset.card
  | 8, H, _, _, hc => card_edgeFinset_ge_sub H hc
  | 9, H, _, ht, hc => e35_9 H ht hc
  | 10, H, _, ht, hc => e35_10 H ht hc
  | 11, H, _, ht, hc => e35_11 H ht hc
  | 12, H, _, ht, hc => e35_12 H ht hc
  | 13, H, _, ht, hc => e35_13 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | 4, _, _, _, _
  | 5, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _ | _ + 14, _, _, _, _ => Nat.zero_le _

lemma e36_15 (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 25 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 21 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_17 (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 38 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 24 3
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 10 2
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e36_16_31 (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 31 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 23 2
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_14 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 19 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 19 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma lift_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hi : Gᶜ.CliqueFree 8) (S : Finset (Gᶜ.neighborFinset v))
    (cl : ((G.induce ((Gᶜ.neighborFinset v : Finset V) : Set V))ᶜ).IsClique S) :
    S.card ≤ 6 := by
  classical
  let B := Gᶜ.neighborFinset v
  let f : B ↪ V := Function.Embedding.subtype _
  have free : Gᶜ.IsClique (S.map f) := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact ⟨hxy,(cl ha hb (fun h => hxy (congrArg f h))).2⟩
  have hv : v ∉ S.map f := by
    intro hm
    obtain ⟨b,_,eq⟩ := mem_map.mp hm
    exact ((Gᶜ.mem_neighborFinset _ _).mp b.2).ne eq.symm
  have ext : Gᶜ.IsClique (insert v (S.map f)) := free.insert (by
    intro b hb _
    obtain ⟨i,_,rfl⟩ := mem_map.mp hb
    exact (Gᶜ.mem_neighborFinset _ _).mp i.2)
  have lim : (insert v (S.map f)).card < 8 := lt_of_not_ge (fun h =>
    hi.mono h _ ⟨by simpa only [Finset.coe_insert] using ext,rfl⟩)
  rw [card_insert_of_notMem hv,card_map] at lim
  omega

theorem neighborhood_data {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set V)
    let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
    D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧
      (∀ i, Dᶜ.IsClique (A i)) ∧
      (∀ (J : Finset N) (S : Finset B), Dᶜ.IsClique S → (∀ a ∈ J, Disjoint (A a) S) → J.card+S.card≤7) := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set V)
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let f : B ↪ V := Function.Embedding.subtype _
  let g : N ↪ V := Function.Embedding.subtype _
  let em : D ↪g G := SimpleGraph.Embedding.comap f G
  have nd (a : N) := (G.mem_neighborFinset v a.val).mp a.2
  have bd (a : B) := (Gᶜ.mem_neighborFinset v a.val).mp a.2
  have split (a : N) (b : B) : a.val≠b.val := fun eq => (bd b).2 (eq ▸ nd a)
  have nr (a b : N) : ¬G.Adj a.val b.val := by
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht v (nd a) (nd b) h.ne h
  change D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧ (∀ i, Dᶜ.IsClique (A i)) ∧ _
  refine ⟨CliqueFree.comap em.isContained ht,?_,?_,?_⟩
  · intro S hS
    have h := lift_card G v hi S hS.isClique
    have eq := hS.card_eq
    omega
  · intro i a ha b hb hne
    refine ⟨hne,?_⟩
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht i.val (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (Subtype.val_injective.ne hne) h
  · intro J S cl dis
    let X := J.map g
    let Y := S.map f
    have apart : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      obtain ⟨b,_,eq⟩ := mem_map.mp hy
      exact split a b eq.symm
    have sx : Gᶜ.IsClique X := by
      intro u hu w hw hne
      obtain ⟨a,_,rfl⟩ := mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := mem_map.mp hw
      exact ⟨hne,nr a b⟩
    have sy : Gᶜ.IsClique Y := by
      intro u hu w hw hne
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨hne,(cl ha hb (fun h => hne (congrArg f h))).2⟩
    have cross (u : V) (hu : u∈X) (w : V) (hw : w∈Y) : Gᶜ.Adj u w := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨split a b,fun h => Finset.disjoint_left.mp (dis a ha) (mem_filter.mpr ⟨mem_univ _,h⟩) hb⟩
    have full : Gᶜ.IsClique (X ∪ Y) := by
      intro u hu w hw hne
      rcases hu with hu|hu <;> rcases hw with hw|hw
      · exact sx hu hw hne
      · exact cross _ hu _ hw
      · exact (cross _ hw _ hu).symm
      · exact sy hu hw hne
    have lim : (X ∪ Y).card < 8 := lt_of_not_ge (fun h =>
      hi.mono h _ ⟨by simpa only [Finset.coe_union] using full,rfl⟩)
    rw [card_union_of_disjoint apart,card_map,card_map] at lim
    omega

/-- Small edge bounds on 20 and 21 vertices. For d ≤ 2 we only use
17 non-neighbours, avoiding any input at orders above 17. -/
lemma density {n : ℕ} (size : n = 20 ∨ n = 21)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7) :
    (if n = 20 then 42 else 49) ≤ G.edgeFinset.card := by
  let b := if n = 20 then 3 else 4
  let a := if n = 20 then 29 else 30
  have point (v : Fin n) : a + b * G.degree v + (∑ w ∈ G.neighborFinset v, G.degree w)
      ≤ G.degree v ^ 2 + G.edgeFinset.card := by
    have cap : G.degree v ≤ 6 := Nat.le_of_lt_succ (degree_lt G ht hi v)
    let m := min 17 (n - 1 - G.degree v)
    have hm : 13 ≤ m ∧ m ≤ 17 := by unfold m; omega
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=m) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; exact min_le_right _ _)
    have lower (u : ℕ) (hu : 13 ≤ u ∧ u ≤ 17)
        (L : SimpleGraph (Fin u)) [DecidableRel L.Adj] (h1 : L.CliqueFree 3)
        (h2 : Lᶜ.CliqueFree 6) :
        (if u=13 then 15 else if u=14 then 19 else if u=15 then 25 else
          if u=16 then 31 else 38) ≤ L.edgeFinset.card := by
      obtain ⟨hu₁,hu₂⟩ := hu
      interval_cases u
      · exact e36_13 L h1 h2
      · exact e36_14 L h1 h2
      · exact e36_15 L h1 h2
      · exact e36_16_31 L h1 h2
      · exact e36_17 L h1 h2
    have sum := (Nat.add_le_add_right ((@lower m hm K dec tri free).trans sub) _).trans
      (removed G ht v)
    have localBound (u d : ℕ) (hu : u=20 ∨ u=21) (hd : d≤6) :
        let t := min 17 (u-1-d)
        (if u=20 then 29 else 30) + (if u=20 then 3 else 4) * d ≤ d^2 +
          (if t=13 then 15 else if t=14 then 19 else if t=15 then 25 else
          if t=16 then 31 else 38) := by
      rcases hu with rfl | rfl <;> interval_cases d <;> decide
    have lb := localBound n (G.degree v) size cap
    dsimp only [a,b,m] at *
    omega
  have total := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    sum_neighbor_degrees] at total
  dsimp only [a,b] at total
  rcases size with rfl | rfl <;> norm_num at total ⊢ <;> omega

/-- If every degree-seven vertex leaves at least 49 edges then the graph
is regular and all these cores have exactly 49 edges. -/
theorem select_core (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    ∃ v, G.degree v = 7 ∧
      let D := G.induce ((Gᶜ.neighborFinset v : Finset (Fin 28)) : Set (Fin 28))
      42 ≤ D.edgeFinset.card ∧ D.edgeFinset.card ≤ 49 ∧
      (D.edgeFinset.card = 49 → ∀ w, G.degree w = 7) := by
  let core (v : Fin 28) :=
    (G.induce ((Gᶜ.neighborFinset v : Finset (Fin 28)) : Set (Fin 28))).edgeFinset.card
  have anti (v : Fin 28) (m : ℕ) (size : m=20 ∨ m=21) (enough : G.degree v + m ≤ 27) :
      (if m=20 then 42 else 49) ≤ core v := by
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=m) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; omega)
    exact (@density m size K dec tri free).trans sub
  by_cases small : ∃ v, G.degree v = 7 ∧ core v ≤ 48
  · obtain ⟨v,d,e⟩ := small
    exact ⟨v,d,anti v 20 (Or.inl rfl) (by omega),Nat.le_succ_of_le e,
      fun h => by change core v = 49 at h; omega⟩
  have cost (v : Fin 28) : 14 * G.degree v ≤ core v + G.degree v ^ 2 ∧
      (14 * G.degree v = core v + G.degree v ^ 2 → G.degree v = 7 ∧ core v = 49) := by
    have cap := degree_lt G ht hi v
    by_cases d : G.degree v = 7
    · have h : 49 ≤ core v := by
        by_contra! h
        exact small ⟨v,d,by omega⟩
      rw [d]
      omega
    · have h : 49 ≤ core v := anti v 21 (Or.inr rfl) (by omega)
      have hd : G.degree v ≤ 6 := by omega
      have strict (r : ℕ) (hr : r ≤ 6) : 14*r < 49+r^2 := by interval_cases r <;> decide
      have := strict _ hd
      omega
  have balance (v : Fin 28) :
      core v + (∑ w ∈ G.neighborFinset v, G.degree w) = G.edgeFinset.card :=
    removed_eq G ht v
  have total := sum_congr (s₁ := (univ : Finset (Fin 28))) (s₂ := univ) rfl
    (fun v _ => balance v)
  rw [sum_add_distrib,sum_neighbor_degrees] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at total
  have each (v : Fin 28) : G.degree v = 7 ∧ core v = 49 := by
    apply (cost v).2
    by_contra h
    have strict := Finset.sum_lt_sum (s := univ) (fun w _ => (cost w).1)
      ⟨v,mem_univ _,lt_of_le_of_ne (cost v).1 h⟩
    rw [← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,sum_add_distrib] at strict
    omega
  have atZero := each 0
  exact ⟨0,atZero.1,by change 42 ≤ core 0; omega,atZero.2.le,fun _ w => (each w).1⟩

/-- Extending each row to a maximal independent set preserves all upper
bounds on the number of rows disjoint from any independent set S.
At S={x} this forces coverage. At S=N(x) it bounds the column at x. -/
theorem maximal_contacts {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (A : I → Finset V)
    (n : Fintype.card I = 7) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (row : ∀ i, Dᶜ.IsClique (A i))
    (cap : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (A a) S) → J.card + S.card ≤ 7) :
    ∃ M : I → Finset V,
      (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) ∧
      (∀ i, (A i).card ≤ (M i).card ∧ (M i).card ≤ 6) ∧
      (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
        (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) ∧
      (∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
        (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7) := by
  choose M sub maximal using fun i =>
    Finite.exists_le_maximal (p := fun U : Finset V => Dᶜ.IsClique U) (row i)
  have lim (J : Finset I) (S : Finset V) (hs : Dᶜ.IsClique S)
      (dis : ∀ a ∈ J, Disjoint (M a) S) : J.card + S.card ≤ 7 :=
    cap J S hs fun a ha => (dis a ha).mono_left (sub a)
  refine ⟨M,maximal,?_,?_,lim⟩
  · intro i
    refine ⟨card_le_card (sub i),?_⟩
    by_contra! big
    exact free.mono big (M i) ⟨(maximal i).1,rfl⟩
  · intro x
    constructor
    · apply Finset.card_pos.mpr
      by_contra h
      have no (a : I) : x ∉ M a :=
        fun hx => h ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      have bad := lim univ {x} (by simp) (fun a _ => by simp [no a])
      simp [n] at bad
    · have cl : Dᶜ.IsClique (D.neighborFinset x) := by
        rw [coe_neighborFinset,isClique_compl]
        exact D.isIndepSet_neighborSet_of_triangleFree tri x
      apply lim _ (D.neighborFinset x) cl
      intro i hi
      apply Finset.disjoint_left.mpr
      intro y hy adj
      have xy := (D.mem_neighborFinset ..).mp adj
      exact ((maximal i).1 (mem_filter.mp hi).2 hy xy.ne).2 xy

/-- In a triangle-free graph on twenty vertices with no independent seven,
at most 49 edges and minimum degree four, one minimum-degree vertex has
neighbour-degree sum at least m-31, where m is the edge count. -/
theorem pivot_four {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj]
    (order : Fintype.card V = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (bound : D.edgeFinset.card ≤ 49)
    (lo : ∀ x, 4 ≤ D.degree x) (exists4 : ∃ x, D.degree x = 4) :
    ∃ x, D.degree x = 4 ∧
      D.edgeFinset.card ≤ 31 + ∑ z ∈ D.neighborFinset x, D.degree z := by
  classical
  by_contra! fail
  let L := univ.filter (fun x => D.degree x = 4)
  let U := univ.filter (fun x => D.degree x = 6)
  have low (x : V) : x ∈ L ↔ D.degree x = 4 := by simp [L]
  have high (x : V) : x ∈ U ↔ D.degree x = 6 := by simp [U]
  have cap (x : V) : D.degree x ≤ 6 := by
    by_contra! bad
    exact free.mono bad (D.neighborFinset x) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri x, rfl⟩
  have bal : 2 * D.edgeFinset.card + L.card = 100 + U.card := by
    have eq (x : V) : D.degree x + (if D.degree x = 4 then 1 else 0 : ℕ) =
        5 + (if D.degree x = 6 then 1 else 0 : ℕ) := by
      have := lo x
      have := cap x
      split_ifs <;> omega
    have h := Finset.sum_congr (s₁ := (univ : Finset V)) (s₂ := univ) rfl (fun x _ => eq x)
    simp only [sum_add_distrib, D.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      order,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at h
    exact h
  have many (x : V) (hx : x ∈ L) :
      3 ≤ (D.neighborFinset x ∩ L).card ∧
      48 ≤ D.edgeFinset.card ∧
      (D.edgeFinset.card = 48 → D.neighborFinset x ⊆ L) := by
    have dx := (low x).mp hx
    have count : (D.neighborFinset x).card = 4 := dx
    have point (z : V) : 5 ≤ D.degree z + (if D.degree z = 4 then 1 else 0 : ℕ) := by
      have := lo z
      split <;> omega
    have sum := sum_le_sum (s := D.neighborFinset x) (fun z _ => point z)
    have filter : (D.neighborFinset x).filter (fun z => D.degree z = 4) = D.neighborFinset x ∩ L := by
      ext z; simp [L]
    rw [sum_const,count,sum_add_distrib,Finset.sum_boole,filter] at sum
    norm_num at sum
    have le := card_le_card (inter_subset_left (s₁ := D.neighborFinset x) (s₂ := L))
    have no := fail x dx
    refine ⟨by omega,by omega,?_⟩
    intro tight
    have same := eq_of_subset_of_card_le (show D.neighborFinset x ∩ L ⊆ D.neighborFinset x from inter_subset_left) (by omega)
    exact same ▸ (show D.neighborFinset x ∩ L ⊆ L from inter_subset_right)
  have apart (x : V) (hx : x ∈ L) (u : V) (hu : u ∈ U) : ¬ D.Adj x u := by
    intro a
    have dx := (low x).mp hx
    have du := (high u).mp hu
    have mem := (D.mem_neighborFinset ..).mpr a
    have count : (D.neighborFinset x).card = 4 := dx
    have lower := sum_le_sum (s := (D.neighborFinset x).erase u) (fun z _ => lo z)
    rw [sum_const,card_erase_of_mem mem,count] at lower
    norm_num at lower
    have full := fail x dx
    rw [← add_sum_erase _ _ mem] at full
    omega
  obtain ⟨x,dx⟩ := exists4
  have hx := (low x).mpr dx
  let A := D.neighborFinset x ∩ L
  have big : 3 ≤ A.card := (many x hx).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have yx := (D.mem_neighborFinset ..).mp (mem_inter.mp hy).1
  have hyL := (mem_inter.mp hy).2
  have six : 6 ≤ L.card := by
    let B := D.neighborFinset y ∩ L
    have bigB : 3 ≤ B.card := (many y hyL).1
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      have a := (D.mem_neighborFinset ..).mp (mem_inter.mp hz).1
      have b := (D.mem_neighborFinset ..).mp (mem_inter.mp h).1
      exact D.isIndepSet_neighborSet_of_triangleFree tri x yx a b.ne b
    have inside : A ∪ B ⊆ L := union_subset inter_subset_right inter_subset_right
    have := card_le_card inside
    rw [card_union_of_disjoint dis] at this
    omega
  have hit (u : V) (hu : u ∈ U) : ∃ z ∈ D.neighborFinset x \ L, D.Adj u z := by
    have du := (high u).mp hu
    have cl : Dᶜ.IsClique (D.neighborFinset u) := by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri u
    by_contra! miss
    have nx : x ∉ D.neighborFinset u := fun h =>
      apart x hx u hu ((D.mem_neighborFinset ..).mp h).symm
    apply free (insert x (D.neighborFinset u))
    refine ⟨?_,by rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree,du]⟩
    rw [coe_insert]
    apply cl.insert
    intro z hz ne
    have uz := (D.mem_neighborFinset ..).mp hz
    refine ⟨ne,fun xz => ?_⟩
    exact miss z (mem_sdiff.mpr ⟨(D.mem_neighborFinset ..).mpr xz,
      fun l => apart z l u hu uz.symm⟩) uz
  have atLeast := (many x hx).2.1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨z,hz,_⟩ := hit u hu
  have edge49 : D.edgeFinset.card = 49 := by
    by_contra h
    exact (mem_sdiff.mp hz).2 ((many x hx).2.2 (by omega) (mem_sdiff.mp hz).1)
  have small : (D.neighborFinset x \ L).card ≤ 1 := by
    have c := card_sdiff_add_card_inter (D.neighborFinset x) L
    have h : (D.neighborFinset x).card = 4 := dx
    change 3 ≤ (D.neighborFinset x ∩ L).card at big
    omega
  have allU (w : V) (hw : w ∈ U) : D.Adj z w := by
    obtain ⟨t,ht,adj⟩ := hit w hw
    have e := card_le_one.mp small z hz t ht
    exact e.symm ▸ adj.symm
  have noMeet : Disjoint A U := by
    apply Finset.disjoint_left.mpr
    intro a ha hu
    have := (low a).mp (mem_inter.mp ha).2
    have := (high a).mp hu
    omega
  have unionCl : Dᶜ.IsClique (↑(A ∪ U : Finset V) : Set V) := by
    intro a ha b hb ne
    refine ⟨ne,?_⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact D.isIndepSet_neighborSet_of_triangleFree tri x
        ((D.mem_neighborFinset ..).mp (mem_inter.mp ha).1)
        ((D.mem_neighborFinset ..).mp (mem_inter.mp hb).1) ne
    · exact apart a (mem_inter.mp ha).2 b hb
    · exact fun h => apart b (mem_inter.mp hb).2 a ha h.symm
    · exact D.isIndepSet_neighborSet_of_triangleFree tri z (allU a ha) (allU b hb) ne
  exact free.mono (show 7 ≤ (A ∪ U).card by rw [card_union_of_disjoint noMeet]; omega)
    _ ⟨unionCl,rfl⟩

/-- In the regular case all column bounds are tight since the row total
is 42 and the degrees add up to 98. Adjacent columns are disjoint. -/
theorem tight_columns {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (order : Fintype.card V = 20) (num : Fintype.card I = 7)
    (edges : D.edgeFinset.card = 49) (rows : ∀ i, (M i).card = 6)
    (stable : ∀ i, Dᶜ.IsClique (M i))
    (cap : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    ∀ x y, D.Adj x y → 7 ≤ D.degree x + D.degree y := by
  let C (x : V) := univ.filter (fun i => x ∈ M i)
  have total : ∑ x, (C x).card = 42 := by
    calc
      _ = ∑ x : V, ∑ i : I, (if x ∈ M i then 1 else 0 : ℕ) := by simp [C]
      _ = ∑ i, (M i).card := by rw [sum_comm]; simp
      _ = 42 := by simp [rows,num]
  have exactCol (x : V) : (C x).card + D.degree x = 7 := by
    by_contra h
    have low : (∑ w, ((C w).card + D.degree w)) < ∑ _w : V, (7 : ℕ) :=
      sum_lt_sum (fun w _ => cap w) ⟨x,mem_univ _,lt_of_le_of_ne (cap x) h⟩
    rw [sum_add_distrib,total,D.sum_degrees_eq_twice_card_edges,edges,sum_const,card_univ,order] at low
    norm_num at low
  intro x y adj
  have dis : Disjoint (C x) (C y) := Finset.disjoint_left.mpr fun {i} hx hy =>
    (stable i (mem_filter.mp hx).2 (mem_filter.mp hy).2 adj.ne).2 adj
  have le := card_le_univ (C x ∪ C y)
  rw [card_union_of_disjoint dis,num] at le
  have := exactCol x
  have := exactCol y
  omega

/-- At minimum degree three the residual order is sixteen. A large
residual edge count would group the degree-three vertices together.
This leaves too few neighbours to meet every degree-six neighbourhood. -/
theorem pivot_three {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj]
    (order : Fintype.card V = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (bound : D.edgeFinset.card ≤ 49)
    (reg : D.edgeFinset.card = 49 → ∀ x y, D.Adj x y → 7 ≤ D.degree x + D.degree y)
    (lo : ∀ x, 3 ≤ D.degree x) (exists3 : ∃ x, D.degree x = 3) :
    ∃ x, D.degree x = 3 ∧
      D.edgeFinset.card ≤ 37 + ∑ z ∈ D.neighborFinset x, D.degree z := by
  classical
  by_contra! fail
  let L := univ.filter (fun x => D.degree x = 3)
  let U := univ.filter (fun x => D.degree x = 6)
  have low (x : V) : x ∈ L ↔ D.degree x = 3 := by simp [L]
  have high (x : V) : x ∈ U ↔ D.degree x = 6 := by simp [U]
  have cap (x : V) : D.degree x ≤ 6 := by
    by_contra! bad
    exact free.mono bad (D.neighborFinset x) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri x, rfl⟩
  have bal : 2 * D.edgeFinset.card + 2 * L.card ≤ 100 + U.card := by
    have eq (x : V) : D.degree x + 2 * (if D.degree x = 3 then 1 else 0 : ℕ) ≤
        5 + (if D.degree x = 6 then 1 else 0 : ℕ) := by
      have := lo x
      have := cap x
      split_ifs <;> omega
    have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => eq x)
    simp only [sum_add_distrib, D.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      order,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum,Finset.sum_boole] at h
    exact h
  obtain ⟨x,dx⟩ := exists3
  have hx := (low x).mpr dx
  have sub49 : D.edgeFinset.card ≤ 48 := by
    by_contra! h
    have point (z) (hz : z ∈ D.neighborFinset x) : 4 ≤ D.degree z := by
      have := reg (by omega) x z ((D.mem_neighborFinset ..).mp hz)
      omega
    have sm := sum_le_sum point
    rw [sum_const,card_neighborFinset_eq_degree,dx] at sm
    norm_num at sm
    have := fail x dx
    omega
  have many (y : V) (hy : y ∈ L) :
      2 ≤ (D.neighborFinset y ∩ L).card ∧ 47 ≤ D.edgeFinset.card ∧
      (D.edgeFinset.card = 47 → D.neighborFinset y ⊆ L) := by
    have dy := (low y).mp hy
    have count : (D.neighborFinset y).card = 3 := dy
    have point (z : V) : 4 ≤ D.degree z + (if D.degree z = 3 then 1 else 0 : ℕ) := by
      have := lo z
      split <;> omega
    have sum := sum_le_sum (s := D.neighborFinset y) (fun z _ => point z)
    have filter : (D.neighborFinset y).filter (fun z => D.degree z = 3) = D.neighborFinset y ∩ L := by
      ext z; simp [L]
    rw [sum_const,count,sum_add_distrib,Finset.sum_boole,filter] at sum
    norm_num at sum
    have le := card_le_card (inter_subset_left (s₁ := D.neighborFinset y) (s₂ := L))
    have no := fail y dy
    refine ⟨by omega,by omega,?_⟩
    intro tight
    have same := eq_of_subset_of_card_le (show D.neighborFinset y ∩ L ⊆ D.neighborFinset y from inter_subset_left) (by omega)
    exact same ▸ (show D.neighborFinset y ∩ L ⊆ L from inter_subset_right)
  have near (y : V) (hy : y ∈ L) (u : V) (a : D.Adj y u) : D.degree u ≤ 4 := by
    have dy := (low y).mp hy
    have mem := (D.mem_neighborFinset ..).mpr a
    have lower := sum_le_sum (s := (D.neighborFinset y).erase u) (fun z _ => lo z)
    rw [sum_const,card_erase_of_mem mem,card_neighborFinset_eq_degree,dy] at lower
    norm_num at lower
    have full := fail y dy
    rw [← add_sum_erase _ _ mem] at full
    omega
  let A := D.neighborFinset x ∩ L
  have big : 2 ≤ A.card := (many x hx).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have yx := (D.mem_neighborFinset ..).mp (mem_inter.mp hy).1
  have hyL := (mem_inter.mp hy).2
  have four : 4 ≤ L.card := by
    let B := D.neighborFinset y ∩ L
    have bigB : 2 ≤ B.card := (many y hyL).1
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      have a := (D.mem_neighborFinset ..).mp (mem_inter.mp hz).1
      have b := (D.mem_neighborFinset ..).mp (mem_inter.mp h).1
      exact D.isIndepSet_neighborSet_of_triangleFree tri x yx a b.ne b
    have inside : A ∪ B ⊆ L := union_subset inter_subset_right inter_subset_right
    have := card_le_card inside
    rw [card_union_of_disjoint dis] at this
    omega
  have hit (u : V) (hu : u ∈ U) : ∃ z ∈ D.neighborFinset x \ L, D.Adj u z := by
    have du := (high u).mp hu
    have cl : Dᶜ.IsClique (D.neighborFinset u) := by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri u
    by_contra! miss
    have nx : x ∉ D.neighborFinset u := by
      intro h
      have := near x hx u ((D.mem_neighborFinset ..).mp h).symm
      omega
    apply free (insert x (D.neighborFinset u))
    refine ⟨?_,by rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree,du]⟩
    rw [coe_insert]
    apply cl.insert
    intro z hz ne
    have uz := (D.mem_neighborFinset ..).mp hz
    refine ⟨ne,fun xz => ?_⟩
    exact miss z (mem_sdiff.mpr ⟨(D.mem_neighborFinset ..).mpr xz,
      fun l => by have := near z l u uz.symm; omega⟩) uz
  have atLeast := (many x hx).2.1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨z,hz,_⟩ := hit u hu
  have edge48 : D.edgeFinset.card = 48 := by
    by_contra h
    exact (mem_sdiff.mp hz).2 ((many x hx).2.2 (by omega) (mem_sdiff.mp hz).1)
  have small : (D.neighborFinset x \ L).card ≤ 1 := by
    have c := card_sdiff_add_card_inter (D.neighborFinset x) L
    have h : (D.neighborFinset x).card = 3 := dx
    change 2 ≤ (D.neighborFinset x ∩ L).card at big
    omega
  have allU (w : V) (hw : w ∈ U) : D.Adj z w := by
    obtain ⟨t,ht,adj⟩ := hit w hw
    have e := card_le_one.mp small z hz t ht
    exact e.symm ▸ adj.symm
  have sub : insert x U ⊆ D.neighborFinset z := by
    intro w hw
    apply (D.mem_neighborFinset ..).mpr
    rcases mem_insert.mp hw with rfl | h
    · exact ((D.mem_neighborFinset ..).mp (mem_sdiff.mp hz).1).symm
    · exact allU w h
  have nx : x ∉ U := by simp [U,dx]
  have deg := near x hx z ((D.mem_neighborFinset ..).mp (mem_sdiff.mp hz).1)
  have sz := card_le_card sub
  rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree] at sz
  omega

/-- Add one vertex with independent neighbourhood T and then project
an independent eight back to the original vertex set. -/
theorem add_vertex {V : Type} [Fintype V] [DecidableEq V]
    (bound : IsGraphRamsey 28 3 8) (H : SimpleGraph V)
    (order : Fintype.card V = 27) (ht : H.CliqueFree 3)
    (T : Finset V) (stable : Hᶜ.IsClique T) :
    ∃ B : Finset V, Hᶜ.IsClique B ∧ (B.card = 8 ∨ B.card = 7 ∧ Disjoint B T) := by
  classical
  let F : SimpleGraph (Option V) := {
    Adj := fun a b => match a,b with
      | none, none => False
      | some x, none => x ∈ T
      | none, some x => x ∈ T
      | some x, some y => H.Adj x y
    symm := by
      constructor
      intro a b
      cases a <;> cases b <;> first | exact fun h => h | exact fun h => SimpleGraph.Adj.symm h
    loopless := by
      constructor
      intro a
      cases a with
      | none => exact id
      | some a => exact H.loopless.irrefl a
  }
  have tr : F.CliqueFree 3 := by
    intro W h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have no (u w : V) (hu : u ∈ T) (hw : w ∈ T) (e : H.Adj u w) :=
      (stable hu hw e.ne).2 e
    cases a <;> cases b <;> cases c
    · exact ab
    · exact ab
    · exact ac
    · exact no _ _ ab ac bc
    · exact bc
    · exact no _ _ ab bc ac
    · exact no _ _ ac bc ab
    · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Option V) = 28 by simp [order])).symm
  let G := F.comap e.toEmbedding
  let emb : G ↪g F := SimpleGraph.Embedding.comap e.toEmbedding F
  have large : ¬ Gᶜ.CliqueFree 8 := fun h => bound G ⟨tr.comap emb.isContained,h⟩
  unfold SimpleGraph.CliqueFree at large
  push Not at large
  obtain ⟨A,hA⟩ := large
  let S := A.map e.toEmbedding
  have cS : Fᶜ.IsClique S := by
    intro x hx y hy ne
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_map.mp hy
    exact (SimpleGraph.Embedding.complEquiv emb).map_adj_iff.mpr
      (hA.1 hi' hj' (fun h => ne (congrArg e h)))
  let B := univ.filter (fun i : V => some i ∈ S)
  let inc : V ↪ Option V := ⟨some,fun _ _ h => Option.some.inj h⟩
  have eq : B.map inc = S.erase none := by
    ext x
    cases x with
    | none => simp [inc]
    | some x =>
      change inc x ∈ B.map inc ↔ some x ∈ S.erase none
      rw [mem_map']
      simp [B]
  have cB : Hᶜ.IsClique B := by
    intro i hi' j hj' ne
    exact ⟨ne,(cS (mem_filter.mp hi').2 (mem_filter.mp hj').2 (inc.injective.ne ne)).2⟩
  have size : S.card = 8 := (card_map _).trans hA.2
  refine ⟨B,cB,?_⟩
  by_cases present : none ∈ S
  · refine Or.inr ⟨?_,?_⟩
    · rw [← card_map (f:=inc),eq,card_erase_of_mem present,size]
    · exact Finset.disjoint_left.mpr fun {i} h => (cS (mem_filter.mp h).2 present (by simp)).2
  · exact Or.inl (by rw [← card_map (f:=inc),eq,erase_eq_of_notMem present,size])

/-- A triangle-free support graph on 20 points and seven independent colours
admits a deficient independent set once the new point is attached to B and D.
This implication does not require the global sum bound on supports. -/
theorem obtain_violation (upper : IsGraphRamsey 28 3 8)
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7))
    (tri : F.CliqueFree 3) (ind : Fᶜ.IsClique B)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (avoid : ∀ i ∈ B, Disjoint (A i) D) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card+1)) := by
  classical
  let G : SimpleGraph (Fin 20 ⊕ Fin 7) := {
    Adj := fun a b => match a,b with
      | .inl i, .inl j => F.Adj i j
      | .inl i, .inr u => u ∈ A i
      | .inr u, .inl i => u ∈ A i
      | .inr _, .inr _ => False
    symm := by
      constructor
      intro a b
      cases a <;> cases b <;> first | exact fun h => h | exact fun h => SimpleGraph.Adj.symm h
    loopless := by
      constructor
      intro a
      cases a with
      | inl i => exact F.loopless.irrefl i
      | inr _ => exact id
  }
  have tr : G.CliqueFree 3 := by
    intro W h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have cross (i j : Fin 20) (u : Fin 7) (e : F.Adj i j) (p : u ∈ A i) (q : u ∈ A j) :=
      Finset.disjoint_left.mp (apart i j e) p q
    cases a <;> cases b <;> cases c
    · exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    · exact cross _ _ _ ab ac bc
    · exact cross _ _ _ ac ab bc
    · exact bc
    · exact cross _ _ _ bc ab ac
    · exact ac
    · exact ab
    · exact ab
  have stable : Gᶜ.IsClique (B.disjSum D) := by
    intro x hx y hy ne
    refine ⟨ne,?_⟩
    change x ∈ B.disjSum D at hx
    change y ∈ B.disjSum D at hy
    cases x <;> cases y <;> simp only [inl_mem_disjSum,inr_mem_disjSum] at hx hy
    · exact (ind hx hy (fun eq => ne (congrArg Sum.inl eq))).2
    · exact fun h => Finset.disjoint_left.mp (avoid _ hx) h hy
    · exact fun h => Finset.disjoint_left.mp (avoid _ hy) h hx
    · exact id
  obtain ⟨S,cl,large⟩ := add_vertex upper G (by simp) tr (B.disjSum D) stable
  let J := S.toLeft
  let K := S.toRight
  have sum : J.card + K.card = S.card := card_toLeft_add_card_toRight
  have row : Fᶜ.IsClique J := by
    intro i hi j hj ne
    exact ⟨ne,(cl (mem_toLeft.mp hi) (mem_toLeft.mp hj) (fun h => ne (Sum.inl.inj h))).2⟩
  have dis : Disjoint (J.biUnion A) K := by
    apply Finset.disjoint_left.mpr
    intro u hu hk
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hu
    exact (cl (mem_toLeft.mp hi) (mem_toRight.mp hk) (by simp)).2 hit
  have capacity (E : Finset (Fin 7)) (p : Disjoint E K) : E.card + K.card ≤ 7 := by
    rw [← card_union_of_disjoint p]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 7)
  refine ⟨J,row,?_⟩
  rcases large with e | ⟨e,sep⟩
  · have := capacity _ dis
    exact Or.inl (by omega)
  · have out : Disjoint J B := Finset.disjoint_left.mpr fun {i} hi hb =>
      Finset.disjoint_left.mp sep (mem_toLeft.mp hi) (inl_mem_disjSum.mpr hb)
    have dk : Disjoint D K := Finset.disjoint_left.mpr fun {u} hu hk =>
      Finset.disjoint_left.mp sep (mem_toRight.mp hk) (inr_mem_disjSum.mpr hu)
    have := capacity _ (Finset.disjoint_union_left.mpr ⟨dis,dk⟩)
    exact Or.inr ⟨out,by omega⟩

/- The upper bound for R(3,6) below is adapted from @ysanatomic's
kernel proof in proofs/RamseyNumbers.ramsey_number_three_six.lean, following
David Cariolaro (2007). The two local configurations are unpacked here
as existential witnesses, and the lower-bound graph is omitted. -/
private theorem ramsey36_not_triangle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc ↦ ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private theorem ramsey36_no_three_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {a b c d e : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e) : False := by
  have hsub : ({c, d, e} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have ht := (Finset.card_le_card hsub).trans (hupper a b hab hn)
  simp [card_insert_of_notMem, hcd, hce, hde] at ht

/-- A triangle-free graph on four vertices of degree two has two common
neighbors in that set for each nonadjacent pair. -/
private theorem ramsey36_no_external_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (P : Finset V) (hP : P.card = 4)
    (hd : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2)
    {p q x : V} (hp : p ∈ P) (hq : q ∈ P) (hx : x ∉ P)
    (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q := by
  by_contra hpq
  have hn := ramsey36_not_triangle ht hpx.symm hqx.symm
  let R := (P.erase p).erase q
  have hqp : q ≠ p := fun he ↦ hpq he.symm
  have hpq' : q ∈ P.erase p := by simp [hqp, hq]
  have hR : R.card = 2 := by
    rw [Finset.card_erase_of_mem hpq', Finset.card_erase_of_mem hp, hP]
  have hnp : G.neighborFinset p ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨fun h ↦ hn (h ▸ ha'), ha'.ne.symm, hmem⟩
    · rw [hR, hd p hp]
  have hnq : G.neighborFinset q ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨ha'.ne.symm, fun h ↦ hn (h ▸ ha'.symm), hmem⟩
    · rw [hR, hd q hq]
  have hsub : insert x R ⊆ G.neighborFinset p ∩ G.neighborFinset q := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp [hpx, hqx]
    · exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (hnp ▸ hy)).1, (Finset.mem_inter.mp (hnq ▸ hy)).1⟩
  have hnX : x ∉ R := fun hm ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hbound := (Finset.card_le_card hsub).trans (hupper p q hpq hn)
  rw [Finset.card_insert_of_notMem hnX, hR] at hbound
  omega

private theorem ramsey36_matching {V : Type} {G : SimpleGraph V}
    {P Q : Finset V} (hcard : P.card = Q.card)
    (hex : ∀ p ∈ P, ∃ q ∈ Q, G.Adj p q)
    (huniq : ∀ {p p' q}, p ∈ P → p' ∈ P → q ∈ Q → G.Adj p q → G.Adj p' q → p = p') :
    ∃ e : ↥P ≃ ↥Q, ∀ p : ↥P, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q := by
  choose f hf hfAdj using fun p : ↥P ↦ hex p.1 p.2
  let g (p : ↥P) : ↥Q := ⟨f p, hf p⟩
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hval : f x = f y := congrArg Subtype.val hxy
    refine huniq x.2 y.2 (hf x) (hfAdj x) ?_
    rw [hval]
    exact hfAdj y
  let e₀ : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using hcard)
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (e₀.symm.injective.comp hi)) (e₀.symm q)
    exact ⟨a, e₀.symm.injective ha⟩
  let e := Equiv.ofBijective g ⟨hi, hsurj⟩
  refine ⟨e, fun p q ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := hsurj q
    have hp : p = r := Subtype.ext <| huniq p.2 r.2 q.2 h
      (congrArg Subtype.val hr ▸ hfAdj r)
    change g p = q
    rwa [hp]
  · rintro rfl
    exact hfAdj p

private theorem ramsey36_last_contradiction {V ι : Type}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (p s t w : ι → V) (hc : Fintype.card ι = 4)
    (hps : ∀ i j, G.Adj (p i) (s j) ↔ i = j)
    (hpt : ∀ i j, G.Adj (p i) (t j) ↔ i = j)
    (hpw : ∀ i j, G.Adj (p i) (w j) ↔ i = j)
    (hps' : ∀ i j, p i ≠ s j) (hpt' : ∀ i j, p i ≠ t j)
    (hpw' : ∀ i j, p i ≠ w j) (hst' : ∀ i j, s i ≠ t j) (htw' : ∀ i j, t i ≠ w j)
    (hpd : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (p i) (p j)).card = 2)
    (hws : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (s j)).card = 2)
    (hwt : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (t j)).card = 2)
    (hst : ∀ i, ∃ j, G.Adj (s i) (t j)) : False := by
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let i : ι := Classical.choice inferInstance
  let S := Finset.univ.filter fun j ↦ G.Adj (w i) (s j)
  let T := Finset.univ.filter fun j ↦ G.Adj (w i) (t j)
  have hcS : S.card = 2 := hws i
  have hcT : T.card = 2 := hwt i
  have hiS : i ∉ S := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hps i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hiT : i ∉ T := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hST : (S ∩ T).Nonempty := by
    by_contra h
    have hempty : S ∩ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hcard := Finset.card_union_add_card_inter S T
    rw [hempty, card_empty, add_zero, hcS, hcT] at hcard
    have hfin : S ∪ T ⊆ (Finset.univ : Finset ι).erase i := by
      intro x hx
      have hne : x ≠ i := fun hx' ↦ by
        subst x
        exact (Finset.mem_union.mp hx).elim hiS hiT
      simp [hne]
    have hle := Finset.card_le_card hfin
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc] at hle
    omega
  obtain ⟨j, hj⟩ := hST
  have hjS := (Finset.mem_inter.mp hj).1
  have hjT := (Finset.mem_inter.mp hj).2
  have hji : j ≠ i := fun h ↦ hiS (h ▸ hjS)
  have hnot (k : ι) (hne : k ≠ i) (hS : k ∈ S) (hT : k ∈ T) :
      ¬ G.Adj (p i) (p k) := by
    intro h
    exact ramsey36_no_three_common hupper (hpw' k i).symm (fun h' ↦ hne ((hpw k i).mp h'.symm))
      (hps' i k) (hpt' i k) (hst' k k) ((hpw i i).mpr rfl).symm
      (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 h.symm
      ((hps k k).mpr rfl) ((hpt k k).mpr rfl)
  obtain ⟨k, hk⟩ : (S.erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hjS, hcS]
    decide
  obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
  have hki : k ≠ i := fun e ↦ hiS (e ▸ hkS)
  let I := ((Finset.univ : Finset ι).erase i).erase j
  have hI : I.card = 2 := by
    have hj' : j ∈ (Finset.univ : Finset ι).erase i := by simp [hji]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hP : (Finset.univ.filter fun a ↦ G.Adj (p i) (p a)) = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      simp only [I, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e ↦ hnot j hji hjS hjT (e ▸ h), fun e ↦ G.loopless.irrefl (p i) (e ▸ h)⟩
    · rw [hI, hpd]
  have hik : G.Adj (p i) (p k) := by
    have hmem : k ∈ I := by simp [I, hki, hkj]
    rw [← hP] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hkT : k ∉ T := fun h ↦ hnot k hki hkS h hik
  let J := ((Finset.univ : Finset ι).erase i).erase k
  have hJ : J.card = 2 := by
    have hk' : k ∈ (Finset.univ : Finset ι).erase i := by simp [hki]
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hT : T = J := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h₁ : a ≠ i := fun e ↦ hiT (e ▸ ha)
      have h₂ : a ≠ k := fun e ↦ hkT (e ▸ ha)
      simp [J, h₁, h₂]
    · rw [hJ, hcT]
  obtain ⟨a, ha⟩ := hst k
  have hak : a ≠ k := fun e ↦ ramsey36_not_triangle ht ((hps k k).mpr rfl)
    ((hpt k k).mpr rfl) (e ▸ ha)
  have haT : a ∉ T := fun h ↦
    ramsey36_not_triangle ht (Finset.mem_filter.mp hkS).2 (Finset.mem_filter.mp h).2 ha
  have hai : a = i := by
    by_contra hn
    exact haT (hT.symm ▸ (show a ∈ J by simp [J, hn, hak]))
  exact ramsey36_no_three_common hupper (hps' i k) (fun h ↦ hki.symm ((hps i k).mp h))
    (hpw' k i) (hpt' k i) (htw' i i).symm hik ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
    ((hps k k).mpr rfl).symm (Finset.mem_filter.mp hkS).2.symm (hai ▸ ha)

open Finset SimpleGraph

private lemma ramsey36_nclique_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) : G.IsNClique 2 {a,b} := by
  refine ⟨?_, Finset.card_pair hab.ne⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    G.isClique_pair.mpr (fun _ ↦ hab)

private lemma ramsey36_map_clique {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (e : H ↪g G) {S : Finset U} {k : ℕ} (hS : H.IsNClique k S) :
    G.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hS.card_eq]⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact e.toHom.map_adj (hS.isClique hi hj (fun h ↦ hab (congrArg e h)))

private lemma ramsey36_on_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) {n k : ℕ}
    (hR : RamseyNumbers.IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    {S : Finset V} (hcard : n ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique k I := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ↪ V :=
    (Finset.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let H : SimpleGraph (Fin n) := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  let fc : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv f
  have htc : H.CliqueFree 3 := ht.comap f.isContained
  have hrc : ¬ Hᶜ.CliqueFree k := fun h ↦ hR H ⟨htc, h⟩
  unfold SimpleGraph.CliqueFree at hrc
  push Not at hrc
  obtain ⟨I, hI⟩ := hrc
  refine ⟨I.map fc.toEmbedding, ?_, ramsey36_map_clique fc hI⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact hTS ((Finset.equivFinOfCardEq hT).symm i).property

private lemma ramsey36_neighbors_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  intro a ha b hb hab
  rw [SimpleGraph.compl_adj]
  refine ⟨hab, fun hadj ↦ ?_⟩
  apply ht (insert v {a,b})
  exact (ramsey36_nclique_pair hadj).insert (by
    intro w hw
    rcases (by simpa using hw : w = a ∨ w = b) with hwa | hwb
    · rw [hwa]
      exact (G.mem_neighborFinset v a).mp ha
    · rw [hwb]
      exact (G.mem_neighborFinset v b).mp hb)

private lemma ramsey36_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree k) (v : V) :
    G.degree v < k := by
  by_contra! h
  exact (hi.mono h) _ ⟨ramsey36_neighbors_clique G ht v, rfl⟩

private lemma ramsey36_compl_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hR : RamseyNumbers.IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree (k + 1)) (v : V) :
    Gᶜ.degree v < n := by
  by_contra! h
  obtain ⟨I, hI, hIc⟩ := ramsey36_on_subset G hR ht (S := Gᶜ.neighborFinset v) h
  exact hi _ (hIc.insert fun a ha ↦ (Gᶜ.mem_neighborFinset v a).mp (hI ha))

private lemma ramsey36_R32 : RamseyNumbers.IsGraphRamsey 3 3 2 := by
  classical
  intro G ⟨ht, hi⟩
  apply ht Finset.univ
  refine ⟨?_, by simp⟩
  intro a _ b _ hab
  by_contra hn
  exact hi _ (ramsey36_nclique_pair ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hn⟩))

private lemma ramsey36_R33 : RamseyNumbers.IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R32 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_R34 : RamseyNumbers.IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨ht, hi⟩
  have hd (v : Fin 9) := ramsey36_degree_lt G ht hi v
  have hc (v : Fin 9) := ramsey36_compl_degree_lt G ramsey36_R33 ht hi v
  have heq (v : Fin 9) : G.degree v = 3 := by
    have h := hc v
    rw [G.degree_compl] at h
    simp at h
    have := hd v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

private lemma ramsey36_R35 : RamseyNumbers.IsGraphRamsey 14 3 5 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 13)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 5) (v : V) :
    G.degree v = 4 := by
  have hd := ramsey36_degree_lt G ht hi v
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi v
  rw [G.degree_compl, hV] at hc
  omega

private lemma ramsey36_degree_at_least_four
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) : 4 ≤ G.degree v := by
  have hc := ramsey36_compl_degree_lt G ramsey36_R35 ht hi v
  rw [G.degree_compl] at hc
  simp at hc
  omega

/-- An eighteen-vertex triangle-free graph without an independent set of size six is 5-regular. -/
lemma ramsey36_degree_eq_five (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) :
    G.degree v = 5 := by
  classical
  have hd (w : Fin 18) := ramsey36_degree_lt G ht hi w
  have hl (w : Fin 18) := ramsey36_degree_at_least_four G ht hi w
  by_contra hneq
  have h4 : G.degree v = 4 := by have := hd v; have := hl v; omega
  let S := Gᶜ.neighborFinset v
  let H := G.induce (S : Set (Fin 18))
  let e : H ↪g G := SimpleGraph.Embedding.induce (G := G) (S : Set (Fin 18))
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have h13 : S.card = 13 := by
    rw [show S = Gᶜ.neighborFinset v from rfl, card_neighborFinset_eq_degree,
      G.degree_compl, h4]
    decide
  have hHV : Fintype.card ↥(S : Set (Fin 18)) = 13 := (Fintype.card_coe S).trans h13
  have hHt : H.CliqueFree 3 := ht.comap e.isContained
  have hHi : Hᶜ.CliqueFree 5 := by
    intro I hI
    apply hi _
    apply (ramsey36_map_clique ec hI).insert
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset v z.val).mp z.property
  have h4S (u : Fin 18) (hu : u ∈ S) : (G.neighborFinset u ∩ S).card = 4 := by
    let w : (S : Set (Fin 18)) := ⟨u, hu⟩
    have hw := ramsey36_degree_four H hHV hHt hHi w
    have hmap := G.map_neighborFinset_induce (s := (S : Set (Fin 18))) w
    rw [Finset.toFinset_coe] at hmap
    rw [← hmap, Finset.card_map, card_neighborFinset_eq_degree]
    exact (congrArg (fun J : Fintype (H.neighborSet w) ↦ @SimpleGraph.degree _ H w J)
      (Subsingleton.elim _ _)).trans hw
  have hpos : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by
    simpa only [card_neighborFinset_eq_degree, h4] using (by decide : 0 < 4))
  obtain ⟨t, htA⟩ := hpos
  have hvt := (G.mem_neighborFinset v t).mp htA
  let A := (G.neighborFinset v).erase t
  let B := (G.neighborFinset t).erase v
  have hAcard : A.card = 3 := by
    simp [A, Finset.card_erase_of_mem htA, h4]
  have hBcard : 3 ≤ B.card := by
    have hvt' := (G.mem_neighborFinset t v).mpr hvt.symm
    have hlt := hl t
    simp only [B, Finset.card_erase_of_mem hvt', card_neighborFinset_eq_degree]
    omega
  obtain ⟨J, hJB, hJcard⟩ := Finset.exists_subset_card_eq hBcard
  have hJS : J ⊆ S := by
    intro u hu
    obtain ⟨huv, huA⟩ := Finset.mem_erase.mp (hJB hu)
    apply (Gᶜ.mem_neighborFinset v u).mpr
    rw [SimpleGraph.compl_adj]
    exact ⟨huv.symm, fun hadj ↦
      (ramsey36_neighbors_clique G ht v htA ((G.mem_neighborFinset v u).mpr hadj)
        ((G.mem_neighborFinset t u).mp huA).ne).2 ((G.mem_neighborFinset t u).mp huA)⟩
  have hSnot {u : Fin 18} (hu : u ∈ G.neighborFinset v) : u ∉ S := by
    intro h
    exact ((Gᶜ.mem_neighborFinset v u).mp h).2 ((G.mem_neighborFinset v u).mp hu)
  have hdis : Disjoint A J := Finset.disjoint_left.mpr fun _ ha hj ↦
    hSnot (Finset.mem_of_mem_erase ha) (hJS hj)
  have hcross (a : Fin 18) (ha : a ∈ A) (b : Fin 18) (hb : b ∈ J) :
      ¬ G.Adj a b := by
    intro hab
    let W := G.neighborFinset b ∩ S
    have hWcard : W.card = 4 := h4S b (hJS hb)
    have haW : a ∉ W := fun h ↦ hSnot (Finset.mem_of_mem_erase ha) (Finset.mem_inter.mp h).2
    have htW : t ∉ W := fun h ↦ hSnot htA (Finset.mem_inter.mp h).2
    have hat := (Finset.mem_erase.mp ha).1
    have hmem : insert t (insert a W) ⊆ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with hzt | hza | hz
      · rw [hzt]
        exact (G.mem_neighborFinset b t).mpr
          ((G.mem_neighborFinset t b).mp (Finset.mem_of_mem_erase (hJB hb))).symm
      · rw [hza]
        exact (G.mem_neighborFinset b a).mpr hab.symm
      · exact (Finset.mem_inter.mp hz).1
    have hcard := Finset.card_le_card hmem
    rw [Finset.card_insert_of_notMem (by simp [hat.symm, htW]),
      Finset.card_insert_of_notMem haW, hWcard, card_neighborFinset_eq_degree] at hcard
    have := hd b
    omega
  apply hi (A ∪ J)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint hdis, hAcard, hJcard]⟩
  rw [Finset.coe_union]
  change ((↑A : Set (Fin 18)) ∪ ↑J).Pairwise Gᶜ.Adj
  rw [Set.pairwise_union]
  refine ⟨(ramsey36_neighbors_clique G ht v).subset ?_,
    (ramsey36_neighbors_clique G ht t).subset ?_, ?_⟩
  · exact fun _ ha ↦ Finset.mem_of_mem_erase ha
  · exact fun _ hb ↦ Finset.mem_of_mem_erase (hJB hb)
  · intro a ha b hb hab
    have h := (SimpleGraph.compl_adj G a b).mpr ⟨hab, hcross a ha b hb⟩
    exact ⟨h, h.symm⟩

/-- Distinct nonadjacent vertices have either one or two common neighbors. -/
lemma ramsey36_common_bounds (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    {x y : Fin 18} (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 := by
  classical
  have hx := ramsey36_degree_eq_five G ht hi x
  have hy := ramsey36_degree_eq_five G ht hi y
  have hcx : Gᶜ.IsNClique 5 (G.neighborFinset x) :=
    ⟨ramsey36_neighbors_clique G ht x, hx⟩
  constructor
  · by_contra! hz
    have hz' : G.neighborFinset x ∩ G.neighborFinset y = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply hi _
    apply hcx.insert (a := y)
    intro z hz
    rw [SimpleGraph.compl_adj]
    constructor
    · intro h
      apply hnadj
      rw [h]
      exact (G.mem_neighborFinset x z).mp hz
    · intro haz
      have him : z ∈ G.neighborFinset x ∩ G.neighborFinset y :=
        Finset.mem_inter.mpr ⟨hz, (G.mem_neighborFinset y z).mpr haz⟩
      simp [hz'] at him
  · by_contra! hlarge
    let U := G.neighborFinset x ∪ G.neighborFinset y
    let W := Finset.univ \ insert x (insert y U)
    have hUc : U.card + (G.neighborFinset x ∩ G.neighborFinset y).card = 10 := by
      simpa only [U, card_neighborFinset_eq_degree, hx, hy] using
        Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    have hUc' := Finset.card_insert_le x (insert y U)
    have hUc'' := Finset.card_insert_le y U
    have hWc : W.card + (insert x (insert y U)).card = 18 := by
      simpa [W] using Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (insert x (insert y U)))
    have hW9 : 9 ≤ W.card := by omega
    obtain ⟨I, hIW, hIc⟩ := ramsey36_on_subset G ramsey36_R34 ht hW9
    have hIx (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj x z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G x z).mpr ⟨fun hxz ↦ h.1 hxz.symm, h.2.2.1⟩
    have hIy (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj y z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G y z).mpr ⟨fun hyz ↦ h.2.1 hyz.symm, h.2.2.2⟩
    apply hi _
    apply (hIc.insert hIx).insert
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx | hz
    · rw [hzx]
      exact (SimpleGraph.compl_adj G y x).mpr ⟨hne.symm, fun h ↦ hnadj h.symm⟩
    · exact hIy z hz

open Finset SimpleGraph

lemma has_neighbor_in_fourth_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p v t : V} {S P T W : Finset V}
    (cover : ∀ x, x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W)
    (hpv : ¬ G.Adj p v) (hpt : ¬ G.Adj p t) (hdegree : G.degree p = 5)
    (hs : (G.neighborFinset p ∩ S).card = 1) (hp : (G.neighborFinset p ∩ P).card = 2)
    (ht : (G.neighborFinset p ∩ T).card = 1) : ∃ w ∈ W, G.Adj p w := by
  by_contra hnone
  let N := G.neighborFinset p
  have hcover : N ⊆ (N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T) := by
    intro x hx
    have hAdj : G.Adj p x := by simpa [N] using hx
    rcases cover x with rfl | rfl | hS | hP | hT | hW
    · exact (hpv hAdj).elim
    · exact (hpt hAdj).elim
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hP⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hT⟩)
    · exact (hnone ⟨x, hW, hAdj⟩).elim
  have hcount : N.card ≤ 4 := calc
    N.card ≤ ((N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T)).card := card_le_card hcover
    _ ≤ ((N ∩ S) ∪ (N ∩ P)).card + (N ∩ T).card := card_union_le _ _
    _ ≤ (N ∩ S).card + (N ∩ P).card + (N ∩ T).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ = 4 := by simp [N, hs, hp, ht]
  have hcard : N.card = 5 := hdegree
  omega

lemma card_neighborFinset_inter_equiv {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {S : Finset V} (f : ι ≃ ↥S) :
    (G.neighborFinset v ∩ S).card =
      ((Finset.univ : Finset ι).filter (fun i => G.Adj v (f i).val)).card := by
  symm
  refine Finset.card_bij (fun i _ => (f i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr ⟨by simpa using (Finset.mem_filter.mp hi).2, (f i).property⟩
  · intro i _ j _ hij
    exact f.injective (Subtype.ext hij)
  · intro x hx
    let y : ↥S := ⟨x, (Finset.mem_inter.mp hx).2⟩
    have hadj : G.Adj v x := by simpa using (Finset.mem_inter.mp hx).1
    refine ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [y] using hadj
    · simp [y]

section
variable (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]

private theorem neighborhood_independent (htriangle : G.CliqueFree 3) (v : (Fin 18))
    {x y : (Fin 18)} (hx : x ∈ G.neighborFinset v) (hy : y ∈ G.neighborFinset v) : ¬ G.Adj x y := by
  intro hxy
  exact htriangle {v, x, y}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp hx, (G.mem_neighborFinset _ _).mp hy, hxy⟩)

omit [DecidableRel G.Adj] in
private theorem independent_card_le (hindep : Gᶜ.CliqueFree 6) {A : Finset (Fin 18)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) : A.card ≤ 5 := by
  by_contra! hn
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (s := A) (n := 6) (by omega)
  refine hindep B ⟨?_, hBcard⟩
  intro x hx y hy hxy
  exact ⟨hxy, hA x (hBA hx) y (hBA hy)⟩

omit [DecidableRel G.Adj] in
private theorem independent_insert {A : Finset (Fin 18)} {a : (Fin 18)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (ha : ∀ x ∈ A, ¬ G.Adj a x) :
    ∀ x ∈ insert a A, ∀ y ∈ insert a A, ¬ G.Adj x y := by
  intro x hx y hy
  rcases mem_insert.mp hx with hxa | hxA
  · subst x
    rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ (G.ne_of_adj hadj) rfl
    · exact ha y hyA
  · rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ ha x hxA hadj.symm
    · exact hA x hxA y hyA

private theorem incidence_count (A B : Finset (Fin 18)) :
    (∑ a ∈ A, (G.neighborFinset a ∩ B).card) = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hd (a : (Fin 18)) (S : Finset (Fin 18)) :
      (G.neighborFinset a ∩ S).card = ∑ x ∈ S, if G.Adj a x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    simp only [G.adj_comm a b]

private theorem reverse_matching {A B : Finset (Fin 18)}
    (hcard : A.card = B.card)
    (hA : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 1)
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ A).card ≤ 1) :
    ∀ b ∈ B, (G.neighborFinset b ∩ A).card = 1 := by
  have hsum : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = B.card := by
    rw [incidence_count G B A]
    calc
      _ = ∑ _a ∈ A, 1 := Finset.sum_congr rfl hA
      _ = _ := by simpa using hcard
  intro b hb
  have hrest : ∑ z ∈ B.erase b, (G.neighborFinset z ∩ A).card ≤ (B.erase b).card := by
    calc
      _ ≤ ∑ _z ∈ B.erase b, 1 := Finset.sum_le_sum fun z hz ↦ hB z (Finset.mem_of_mem_erase hz)
      _ = _ := by simp
  rw [Finset.card_erase_of_mem hb] at hrest
  rw [← Finset.sum_erase_add B (fun z ↦ (G.neighborFinset z ∩ A).card) hb] at hsum
  have hb' := hB b hb
  have hBpos := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private theorem inter_card_union {B C : Finset (Fin 18)} (A : Finset (Fin 18)) (h : Disjoint B C) :
    (A ∩ (B ∪ C)).card = (A ∩ B).card + (A ∩ C).card := by
  rw [inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact h.mono Finset.inter_subset_right Finset.inter_subset_right

private theorem common_neighbor_unique_pair
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y → ((G.neighborFinset x) ∩ (G.neighborFinset y)).card ≤ 2)
    {v s t a b : (Fin 18)} (hst : s ≠ t) (hsnt : ¬ G.Adj s t)
    (hvs : G.Adj s v) (hvt : G.Adj t v)
    (hav : a ≠ v) (hbv : b ≠ v)
    (hsa : G.Adj s a) (hta : G.Adj t a)
    (hsb : G.Adj s b) (htb : G.Adj t b) : a = b := by
  by_contra hab
  have hsub : ({a, b, v} : Finset (Fin 18)) ⊆ G.neighborFinset s ∩ G.neighborFinset t := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hvs, hvt, hsa, hta, hsb, htb]
  have hcard := Finset.card_le_card hsub
  simp [hab, hav, hbv] at hcard
  have hbound := hcommon s t hst hsnt
  omega

theorem local_configuration (htriangle : G.CliqueFree 3) (hindep : Gᶜ.CliqueFree 6)
    (hdeg : ∀ x, (G.neighborFinset x).card = 5)
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y →
      1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧ (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (v : Fin 18) : ∃ (t : Fin 18) (P S T W : Finset (Fin 18)),
      (G.Adj v t) ∧
      (P = (univ.erase v \ G.neighborFinset v).filter
    (fun p ↦ ((G.neighborFinset v) ∩ (G.neighborFinset p)).card = 1)) ∧
      (S = (G.neighborFinset v).erase t) ∧
      (T = (G.neighborFinset t).erase v) ∧
      (P.card = 4) ∧
      (S.card = 4) ∧
      (T.card = 4) ∧
      (W.card = 4) ∧
      (P ⊆ univ.erase v \ G.neighborFinset v) ∧
      (T ⊆ univ.erase v \ G.neighborFinset v) ∧
      (W ⊆ univ.erase v \ G.neighborFinset v) ∧
      (Disjoint P T) ∧
      (Disjoint P W) ∧
      (Disjoint T W) ∧
      (∀ x : (Fin 18), x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W) ∧
      (∀ p ∈ P, (G.neighborFinset p ∩ S).card = 1) ∧
      (∀ s ∈ S, (G.neighborFinset s ∩ P).card = 1) ∧
      (∀ u ∈ T, (G.neighborFinset u ∩ S).card = 1) ∧
      (∀ s ∈ S, (G.neighborFinset s ∩ T).card = 1) ∧
      (∀ w ∈ W, (G.neighborFinset w ∩ S).card = 2) ∧
      (∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2) ∧
      (∀ p ∈ P, (G.neighborFinset p ∩ T).Nonempty) := by
  let U := G.neighborFinset v
  let H := (univ.erase v) \ U
  have hU : U.card = 5 := hdeg v
  have hHmem {x : (Fin 18)} : x ∈ H ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [H, U]
  have hUind {x y : (Fin 18)} (hx : x ∈ U) (hy : y ∈ U) : ¬ G.Adj x y :=
    neighborhood_independent G htriangle v hx hy
  have hHcard : H.card = 12 := by
    have hsub : U ⊆ (univ : Finset (Fin 18)).erase v := by
      intro x hx
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, mem_univ _⟩
    dsimp only [H]
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), hU]
    decide
  have hNoutside {x : (Fin 18)} (hx : x ∈ U) : G.neighborFinset x ∩ H = (G.neighborFinset x).erase v := by
    ext z
    simp only [mem_inter, hHmem, mem_erase, mem_neighborFinset]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨hadj, hne, fun hz ↦ hUind hx ((G.mem_neighborFinset _ _).mpr hz) hadj⟩
  have hNoutside_card {x : (Fin 18)} (hx : x ∈ U) : (G.neighborFinset x ∩ H).card = 4 := by
    rw [hNoutside hx, card_erase_of_mem, hdeg]
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
  let P := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 1
  let Q := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 2
  have hPsub : P ⊆ H := filter_subset _ _
  have hQsub : Q ⊆ H := filter_subset _ _
  have hPdeg {x : (Fin 18)} (hx : x ∈ P) : (G.neighborFinset x ∩ U).card = 1 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hQdeg {x : (Fin 18)} (hx : x ∈ Q) : (G.neighborFinset x ∩ U).card = 2 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hPQ : P ∪ Q = H := by
    ext x
    constructor
    · exact fun hx ↦ (mem_union.mp hx).elim (fun hp ↦ hPsub hp) (fun hq ↦ hQsub hq)
    · intro hx
      obtain ⟨hne, hnadj⟩ := hHmem.mp hx
      have h := hcommon v x hne.symm hnadj
      have hc : (U ∩ G.neighborFinset x).card = 1 ∨ (U ∩ G.neighborFinset x).card = 2 := by
        change 1 ≤ (U ∩ G.neighborFinset x).card ∧ (U ∩ G.neighborFinset x).card ≤ 2 at h
        omega
      exact mem_union.mpr (hc.imp (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩)
        (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩))
  have hPQ_disj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun x hp hq ↦ ?_
    exact (by decide : 1 ≠ 2) ((hPdeg hp).symm.trans (hQdeg hq))
  have hPcard : P.card = 4 := by
    have htot : (∑ x ∈ U, (G.neighborFinset x ∩ H).card) = 20 := by
      calc
        _ = ∑ _x ∈ U, 4 := sum_congr rfl fun _ hx ↦ hNoutside_card hx
        _ = _ := by simp [hU]
    rw [incidence_count G U H, ← hPQ, sum_union hPQ_disj,
      sum_congr rfl (fun _ hx ↦ hPdeg hx),
      sum_congr rfl (fun _ hx ↦ hQdeg hx)] at htot
    simp at htot
    have hcards := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard] at hcards
    omega
  have hQcard : Q.card = 8 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard, hPcard] at h
    omega
  have hPunique {p x y : (Fin 18)} (hp : p ∈ P) (hx : x ∈ U) (hy : y ∈ U)
      (hpx : G.Adj p x) (hpy : G.Adj p y) : x = y :=
    Finset.card_le_one_iff.mp (hPdeg hp).le
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx, hx⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpy, hy⟩)
  have hUPle {x : (Fin 18)} (hx : x ∈ U) : (G.neighborFinset x ∩ P).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hxp', hpP⟩ := mem_inter.mp hp
    obtain ⟨hxq', hqP⟩ := mem_inter.mp hq
    have hxp := (G.mem_neighborFinset _ _).mp hxp'
    have hxq := (G.mem_neighborFinset _ _).mp hxq'
    by_contra hpq
    have hp_out : p ∉ U := (mem_sdiff.mp (hPsub hpP)).2
    have hq_out : q ∉ U := (mem_sdiff.mp (hPsub hqP)).2
    have hn : ¬ G.Adj p q := neighborhood_independent G htriangle x hxp' hxq'
    have hpU (z : (Fin 18)) (hz : z ∈ U.erase x) : ¬ G.Adj p z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hpP (mem_of_mem_erase hz) hx h hxp.symm)
    have hqU (z : (Fin 18)) (hz : z ∈ U.erase x) : ¬ G.Adj q z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hqP (mem_of_mem_erase hz) hx h hxq.symm)
    have hi : ∀ a ∈ insert p (insert q (U.erase x)), ∀ b ∈ insert p (insert q (U.erase x)),
        ¬ G.Adj a b := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hn
      · exact hpU _ hb
      · exact fun h ↦ hn h.symm
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hqU _ hb
      · exact fun h ↦ hpU _ ha h.symm
      · exact fun h ↦ hqU _ ha h.symm
      · exact hUind (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    have hpc : p ∉ insert q (U.erase x) := by
      simp only [mem_insert]
      exact fun h ↦ h.elim hpq (fun hp ↦ hp_out (mem_of_mem_erase hp))
    have hqc : q ∉ U.erase x := fun hq ↦ hq_out (mem_of_mem_erase hq)
    have hbound := independent_card_le G hindep hi
    rw [card_insert_of_notMem hpc, card_insert_of_notMem hqc, card_erase_of_mem hx, hU] at hbound
    omega
  let S := U.filter fun x ↦ (G.neighborFinset x ∩ P).Nonempty
  have hSsub : S ⊆ U := filter_subset _ _
  have hSPdeg {s : (Fin 18)} (hs : s ∈ S) : (G.neighborFinset s ∩ P).card = 1 := by
    have hp := Finset.card_pos.mpr (mem_filter.mp hs).2
    have hle := hUPle (hSsub hs)
    omega
  have hPSdeg {p : (Fin 18)} (hp : p ∈ P) : (G.neighborFinset p ∩ S).card = 1 := by
    have heq : G.neighborFinset p ∩ S = G.neighborFinset p ∩ U := by
      ext s
      constructor
      · exact fun h ↦ mem_inter.mpr ⟨(mem_inter.mp h).1, hSsub (mem_inter.mp h).2⟩
      · rintro h
        obtain ⟨hps, hs⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨hps, mem_filter.mpr ⟨hs, ⟨p, mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hps).symm, hp⟩⟩⟩⟩
    rw [heq, hPdeg hp]
  have hScard : S.card = 4 := by
    have hs : (∑ s ∈ S, (G.neighborFinset s ∩ P).card) = S.card := by
      calc
        _ = ∑ _s ∈ S, 1 := Finset.sum_congr rfl fun _ hs ↦ hSPdeg hs
        _ = _ := by simp
    rw [incidence_count G S P, sum_congr rfl (fun _ hp ↦ hPSdeg hp)] at hs
    simpa [hPcard] using hs.symm
  obtain ⟨t, ht⟩ := card_eq_one.mp
    (show (U \ S).card = 1 by rw [card_sdiff_of_subset hSsub, hU, hScard])
  have htu : t ∈ U := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).1
  have htS : t ∉ S := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).2
  have htAdj : G.Adj v t := (G.mem_neighborFinset _ _).mp htu
  have hS_eq : S = U.erase t := by
    ext x
    have heq : (x ∈ U ∧ x ∉ S) ↔ x = t := by
      simpa only [mem_sdiff, mem_singleton] using Finset.ext_iff.mp ht x
    simp only [mem_erase]
    constructor
    · exact fun hx ↦ ⟨fun h ↦ htS (h ▸ hx), hSsub hx⟩
    · exact fun h ↦ by_contra fun hn ↦ h.1 (heq.mp ⟨h.2, hn⟩)
  let T := (G.neighborFinset t).erase v
  have hTH : T ⊆ H := by
    rw [show T = G.neighborFinset t ∩ H from (hNoutside htu).symm]
    exact inter_subset_right
  have hTcard : T.card = 4 := by
    simpa only [T, ← hNoutside htu] using hNoutside_card htu
  have hTP_disj : Disjoint T P := by
    refine Finset.disjoint_left.mpr fun x hxt hxp ↦ htS ?_
    have htx := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxt)
    exact mem_filter.mpr ⟨htu, ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htx, hxp⟩⟩⟩
  have hTQ : T ⊆ Q := by
    intro x hx
    have hh : x ∈ P ∪ Q := hPQ ▸ hTH hx
    exact (mem_union.mp hh).resolve_left fun hp ↦ Finset.disjoint_left.mp hTP_disj hx hp
  let W := Q \ T
  have hWQ : W ⊆ Q := sdiff_subset
  have hWcard : W.card = 4 := by
    dsimp only [W]
    rw [card_sdiff_of_subset hTQ, hQcard, hTcard]
  have hWnotT {x : (Fin 18)} (hx : x ∈ W) : x ∉ T := (mem_sdiff.mp hx).2
  have hSTdeg {u : (Fin 18)} (hu : u ∈ T) : (G.neighborFinset u ∩ S).card = 1 := by
    have htu' := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hu)
    have hmem : t ∈ G.neighborFinset u ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htu'.symm, htu⟩
    rw [hS_eq, inter_erase, card_erase_of_mem hmem, hQdeg (hTQ hu)]
  have hTSle {s : (Fin 18)} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun hx hy ↦ ?_
    obtain ⟨hxs, hxT⟩ := mem_inter.mp hx
    obtain ⟨hys, hyT⟩ := mem_inter.mp hy
    have hsv := (G.mem_neighborFinset _ _).mp (hSsub hs)
    have hst : s ≠ t := (mem_erase.mp (hS_eq ▸ hs)).1
    exact common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
      hst (hUind (hSsub hs) htu) hsv.symm htAdj.symm
      (mem_erase.mp hxT).1 (mem_erase.mp hyT).1
      ((G.mem_neighborFinset _ _).mp hxs) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxT))
      ((G.mem_neighborFinset _ _).mp hys) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hyT))
  have hTSdeg {s : (Fin 18)} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card = 1 :=
    reverse_matching G (hTcard.trans hScard.symm) (fun _ ↦ hSTdeg) (fun _ ↦ hTSle) s hs
  have hWSdeg {w : (Fin 18)} (hw : w ∈ W) : (G.neighborFinset w ∩ S).card = 2 := by
    have hne := (hHmem.mp (hQsub (hWQ hw))).1
    have hnot : t ∉ G.neighborFinset w ∩ U := by
      intro ht
      have hadj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1
      exact hWnotT hw (mem_erase.mpr ⟨hne, (G.mem_neighborFinset _ _).mpr hadj.symm⟩)
    rw [hS_eq, inter_erase, erase_eq_of_notMem hnot, hQdeg (hWQ hw)]
  have hPW_disj : Disjoint P W := hPQ_disj.mono_right hWQ
  have hTW_disj : Disjoint T W := Finset.disjoint_left.mpr fun _ hx hy ↦ hWnotT hy hx
  have hQTW : T ∪ W = Q := by
    rw [union_comm]
    exact Finset.sdiff_union_of_subset hTQ
  have hcover (x : (Fin 18)) : x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W := by
    by_cases hxv : x = v
    · exact Or.inl hxv
    by_cases hxu : x ∈ U
    · by_cases hxt : x = t
      · exact Or.inr (Or.inl hxt)
      · exact Or.inr (Or.inr (Or.inl (hS_eq.symm ▸ mem_erase.mpr ⟨hxt, hxu⟩)))
    · have hxH : x ∈ H := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, hxu⟩
      rcases mem_union.mp (hPQ.symm ▸ hxH) with hp | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · rcases mem_union.mp (hQTW.symm ▸ hq) with ht | hw
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
  have hPTnonempty {p : (Fin 18)} (hp : p ∈ P) : (G.neighborFinset p ∩ T).Nonempty := by
    obtain ⟨hpv, hvp⟩ := hHmem.mp (hPsub hp)
    have hpt : ¬ G.Adj p t := by
      intro hadj
      exact htS (mem_filter.mpr ⟨htu, ⟨p,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hp⟩⟩⟩)
    have hpne : p ≠ t := fun h ↦ (mem_sdiff.mp (hPsub hp)).2 (h.symm ▸ htu)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hcommon p t hpne hpt).1
    obtain ⟨hpu, htu⟩ := mem_inter.mp hu
    have hne : u ≠ v := fun h ↦ hvp (h ▸ ((G.mem_neighborFinset _ _).mp hpu).symm)
    exact ⟨u, mem_inter.mpr ⟨hpu, mem_erase.mpr ⟨hne, htu⟩⟩⟩
  have hSWdeg {s : (Fin 18)} (hs : s ∈ S) : (G.neighborFinset s ∩ W).card = 2 := by
    have h := hNoutside_card (hSsub hs)
    rw [← hPQ, inter_card_union _ hPQ_disj, hSPdeg hs, ← hQTW,
      inter_card_union _ hTW_disj, hTSdeg hs] at h
    omega
  have hforce {p q w s r : (Fin 18)} (hp : p ∈ P) (hq : q ∈ P) (hw : w ∈ W)
      (hpq : p ≠ q) (hs : s ∈ S) (hr : r ∈ S) (hsr : s ≠ r)
      (hps : G.Adj p s) (hqr : G.Adj q r) (hws : G.Adj w s) (hwr : G.Adj w r) :
      G.Adj p q := by
    by_contra hnadj
    let R := (U.erase s).erase r
    have hRU {x : (Fin 18)} (hx : x ∈ R) : x ∈ U :=
      mem_of_mem_erase (mem_of_mem_erase hx)
    have hmR {x : (Fin 18)} (hx : x ∈ R) : x ≠ s ∧ x ≠ r :=
      ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (mem_erase.mp hx).1⟩
    have hRcard : R.card = 3 := by
      dsimp only [R]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsr.symm, hSsub hr⟩),
        card_erase_of_mem (hSsub hs), hU]
    have hi_R : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
      fun _ hx _ hy ↦ hUind (hRU hx) (hRU hy)
    have hpR {x : (Fin 18)} (hx : x ∈ R) : ¬ G.Adj p x := fun hadj ↦
      (hmR hx).1 (hPunique hp (hRU hx) (hSsub hs) hadj hps)
    have hqR {x : (Fin 18)} (hx : x ∈ R) : ¬ G.Adj q x := fun hadj ↦
      (hmR hx).2 (hPunique hq (hRU hx) (hSsub hr) hadj hqr)
    have hwsr : ({s, r} : Finset (Fin 18)) = G.neighborFinset w ∩ U := by
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hSsub hs⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwr, hSsub hr⟩))
      · rw [card_pair hsr, hQdeg (hWQ hw)]
    have hwR {x : (Fin 18)} (hx : x ∈ R) : ¬ G.Adj w x := by
      intro hadj
      have hmem : x ∈ G.neighborFinset w ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hRU hx⟩
      rw [← hwsr] at hmem
      exact (mem_insert.mp hmem).elim (hmR hx).1 (fun h ↦ (hmR hx).2 (mem_singleton.mp h))
    have hpw : ¬ G.Adj p w := neighborhood_independent G htriangle s
      ((G.mem_neighborFinset _ _).mpr hps.symm) ((G.mem_neighborFinset _ _).mpr hws.symm)
    have hqw : ¬ G.Adj q w := neighborhood_independent G htriangle r
      ((G.mem_neighborFinset _ _).mpr hqr.symm) ((G.mem_neighborFinset _ _).mpr hwr.symm)
    have hiw := independent_insert G hi_R (fun _ ↦ hwR)
    have hiq := independent_insert G hiw (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hqw
      · exact hqR hx)
    have hip := independent_insert G hiq (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hnadj
      · rcases mem_insert.mp hx with rfl | hx
        · exact hpw
        · exact hpR hx)
    have hpU : p ∉ U := (mem_sdiff.mp (hPsub hp)).2
    have hqU : q ∉ U := (mem_sdiff.mp (hPsub hq)).2
    have hwU : w ∉ U := (mem_sdiff.mp (hQsub (hWQ hw))).2
    have hpw_ne : p ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hp (h.symm ▸ hw)
    have hqw_ne : q ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hq (h.symm ▸ hw)
    have hw_not : w ∉ R := fun h ↦ hwU (hRU h)
    have hq_not : q ∉ insert w R := by
      rw [mem_insert, not_or]
      exact ⟨hqw_ne, fun h ↦ hqU (hRU h)⟩
    have hp_not : p ∉ insert q (insert w R) := by
      simp only [mem_insert, not_or]
      exact ⟨hpq, hpw_ne, fun h ↦ hpU (hRU h)⟩
    have hsmall := independent_card_le G hindep hip
    rw [card_insert_of_notMem hp_not, card_insert_of_notMem hq_not,
      card_insert_of_notMem hw_not, hRcard] at hsmall
    omega
  have hWother {w s : (Fin 18)} (hw : w ∈ W) (hs : s ∈ S) (hws : G.Adj w s) :
      ∃ r ∈ S, r ≠ s ∧ G.Adj w r := by
    have hmem : s ∈ G.neighborFinset w ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hs⟩
    have hcard : ((G.neighborFinset w ∩ S).erase s).card = 1 := by
      rw [card_erase_of_mem hmem, hWSdeg hw]
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hcard]; decide)
    obtain ⟨hrs, hm⟩ := mem_erase.mp hr
    exact ⟨r, (mem_inter.mp hm).2, hrs, (G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1⟩
  have hSchoose {s : (Fin 18)} (hs : s ∈ S) : ∃ p ∈ P, G.Adj p s := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset s ∩ P).card by rw [hSPdeg hs]; decide)
    exact ⟨p, (mem_inter.mp hp).2, ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1).symm⟩
  have hPdeg_lower {p : (Fin 18)} (hp : p ∈ P) : 2 ≤ (G.neighborFinset p ∩ P).card := by
    obtain ⟨s, hps⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset p ∩ S).card by rw [hPSdeg hp]; decide)
    obtain ⟨hps, hs⟩ := mem_inter.mp hps
    have hpsA := (G.mem_neighborFinset _ _).mp hps
    obtain ⟨w₁, w₂, hne, heq⟩ := Finset.card_eq_two.mp (hSWdeg hs)
    obtain ⟨hsw₁, hw₁⟩ := mem_inter.mp (show w₁ ∈ G.neighborFinset s ∩ W by simp [heq])
    obtain ⟨hsw₂, hw₂⟩ := mem_inter.mp (show w₂ ∈ G.neighborFinset s ∩ W by simp [heq])
    have hw₁s := ((G.mem_neighborFinset _ _).mp hsw₁).symm
    have hw₂s := ((G.mem_neighborFinset _ _).mp hsw₂).symm
    obtain ⟨r₁, hr₁, hr₁s, hw₁r⟩ := hWother hw₁ hs hw₁s
    obtain ⟨r₂, hr₂, hr₂s, hw₂r⟩ := hWother hw₂ hs hw₂s
    have hrne : r₁ ≠ r₂ := by
      intro heq
      subst r₂
      exact hne (common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
        hr₁s.symm (hUind (hSsub hs) (hSsub hr₁)) (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hs)))
        (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hr₁)))
        (hHmem.mp (hQsub (hWQ hw₁))).1 (hHmem.mp (hQsub (hWQ hw₂))).1
        hw₁s.symm hw₁r.symm hw₂s.symm hw₂r.symm)
    obtain ⟨p₁, hp₁, hp₁r⟩ := hSchoose hr₁
    obtain ⟨p₂, hp₂, hp₂r⟩ := hSchoose hr₂
    have hp₁_ne : p ≠ p₁ := by
      intro heq
      subst p₁
      exact hr₁s (hPunique hp (hSsub hr₁) (hSsub hs) hp₁r hpsA)
    have hp₂_ne : p ≠ p₂ := by
      intro heq
      subst p₂
      exact hr₂s (hPunique hp (hSsub hr₂) (hSsub hs) hp₂r hpsA)
    have hpp_ne : p₁ ≠ p₂ := by
      intro heq
      subst p₂
      exact hrne (hPunique hp₁ (hSsub hr₁) (hSsub hr₂) hp₁r hp₂r)
    have h₁ := hforce hp hp₁ hw₁ hp₁_ne hs hr₁ hr₁s.symm hpsA hp₁r hw₁s hw₁r
    have h₂ := hforce hp hp₂ hw₂ hp₂_ne hs hr₂ hr₂s.symm hpsA hp₂r hw₂s hw₂r
    have hsub : ({p₁, p₂} : Finset (Fin 18)) ⊆ G.neighborFinset p ∩ P :=
      insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₁, hp₁⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₂, hp₂⟩))
    simpa only [card_pair hpp_ne] using Finset.card_le_card hsub
  have hPreg {p : (Fin 18)} (hp : p ∈ P) : (G.neighborFinset p ∩ P).card = 2 := by
    have hlo := hPdeg_lower hp
    by_contra! hne
    have hbig : 3 ≤ (G.neighborFinset p ∩ P).card := by omega
    have hsub : G.neighborFinset p ∩ P ⊆ P.erase p := by
      intro q hq
      obtain ⟨hpq, hqP⟩ := mem_inter.mp hq
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hpq)).symm, hqP⟩
    have hfull : G.neighborFinset p ∩ P = P.erase p :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [card_erase_of_mem hp, hPcard] using hbig)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ P).card)
    have hqP := (mem_inter.mp hq).2
    have hlow := hPdeg_lower hqP
    have hqsub : G.neighborFinset q ∩ P ⊆ {p} := by
      intro r hr
      apply mem_singleton.mpr
      by_contra hrp
      have hrp' : r ∈ G.neighborFinset p ∩ P := by
        rw [hfull]
        exact mem_erase.mpr ⟨hrp, (mem_inter.mp hr).2⟩
      exact neighborhood_independent G htriangle p (mem_inter.mp hq).1 (mem_inter.mp hrp').1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hr).1)
    have hsmall := Finset.card_le_card hqsub
    rw [card_singleton] at hsmall
    omega
  exact ⟨t,P,S,T,W,htAdj,rfl,hS_eq,rfl,hPcard,hScard,hTcard,hWcard,
    hPsub,hTH,hWQ.trans hQsub,hTP_disj.symm,hPW_disj,hTW_disj,hcover,
    (fun _ ↦ hPSdeg),(fun _ ↦ hSPdeg),(fun _ ↦ hSTdeg),(fun _ ↦ hTSdeg),
    (fun _ ↦ hWSdeg),(fun _ ↦ hPreg),(fun _ ↦ hPTnonempty)⟩
end

lemma eighteen_works : RamseyNumbers.IsGraphRamsey 18 3 6 := by
  intro G hbad
  classical
  obtain ⟨ht, hi⟩ := hbad
  have hdeg := ramsey36_degree_eq_five G ht hi
  have hcommon (x y : Fin 18) (hne : x ≠ y) (hn : ¬ G.Adj x y) :=
    ramsey36_common_bounds G ht hi hne hn
  let v : Fin 18 := 0
  obtain ⟨conft,confP,confS,confT,confW,conft_adj,_,confS_eq,confT_eq,confP_card,confS_card,confT_card,confW_card,confP_outside,confT_outside,confW_outside,confP_disj_T,confP_disj_W,confT_disj_W,confcover,confP_one_S,confS_one_P,_,confS_one_T,confW_two_S,confP_reg,confP_has_T⟩ := local_configuration G ht hi hdeg hcommon v
  obtain ⟨_,nextConfP,_,_,_,_,nextConfP_eq,_,_,nextConfP_card,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := local_configuration G ht hi hdeg hcommon conft
  have hupper (x y) (hne : x ≠ y) (hn : ¬ G.Adj x y) := (hcommon x y hne hn).2
  have hexternal {p q x} (hp : p ∈ confP) (hq : q ∈ confP) (hx : x ∉ confP)
      (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q :=
    ramsey36_no_external_common ht hupper confP confP_card confP_reg hp hq hx hpx hqx
  have outside {x} (hx : x ∈ Finset.univ.erase v \ G.neighborFinset v) :
      x ≠ v ∧ ¬ G.Adj v x := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    exact ⟨(mem_erase.mp hm).1, fun h ↦ hn ((G.mem_neighborFinset _ _).mpr h)⟩
  have not_t {x} (hv : ¬ G.Adj v x) : x ≠ conft := fun h ↦ hv (h ▸ conft_adj)
  have nt_adj {x} (hv : x ≠ v) (hx : x ∉ confT) : ¬ G.Adj conft x := by
    intro h
    apply hx
    rw [confT_eq]
    exact mem_erase.mpr ⟨hv, (G.mem_neighborFinset _ _).mpr h⟩
  have s_not_outside {x} (hs : x ∈ confS) :
      x ∉ Finset.univ.erase v \ G.neighborFinset v := by
    rw [confS_eq] at hs
    exact fun h ↦ (mem_sdiff.mp h).2 (mem_of_mem_erase hs)
  have s_disj_p : Disjoint confS confP :=
    disjoint_left.mpr fun _ hS hP ↦ s_not_outside hS (confP_outside hP)
  have s_disj_t : Disjoint confS confT :=
    disjoint_left.mpr fun _ hS hT ↦ s_not_outside hS (confT_outside hT)
  obtain ⟨eS, heS⟩ := ramsey36_matching (G := G) (confP_card.trans confS_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := (Finset.card_pos.mp (by rw [confP_one_S p hp]; decide))
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ (Finset.card_le_one_iff.mp (by rw [confS_one_P _ hx]))
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx.symm, hp⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hqx.symm, hq⟩))
  obtain ⟨eT, heT⟩ := ramsey36_matching (G := G) (confP_card.trans confT_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := confP_has_T p hp
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp confP_disj_T h hx) hpx hqx)
  have hPT (p : ↥confP) : (G.neighborFinset p.val ∩ confT).card = 1 := by
    have heq : G.neighborFinset p.val ∩ confT = {(eT p).val} := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha, hm⟩ := mem_inter.mp hx
        exact mem_singleton.mpr (congrArg Subtype.val ((heT p ⟨x, hm⟩).mp
          ((G.mem_neighborFinset _ _).mp ha))).symm
      · intro hx
        obtain rfl := mem_singleton.mp hx
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((heT p (eT p)).mpr rfl), (eT p).property⟩
    rw [heq, card_singleton]
  have hpW (p : Fin 18) (hp : p ∈ confP) : ∃ w ∈ confW, G.Adj p w := by
    exact has_neighbor_in_fourth_part G confcover
      (fun h ↦ (outside (confP_outside hp)).2 h.symm)
      (fun h ↦ nt_adj (outside (confP_outside hp)).1
        (Finset.disjoint_left.mp confP_disj_T hp) h.symm)
      (hdeg p) (confP_one_S _ hp) (confP_reg _ hp) (hPT ⟨p, hp⟩)
  obtain ⟨eW, heW⟩ := ramsey36_matching (G := G) (confP_card.trans confW_card.symm) hpW
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp confP_disj_W h hx) hpx hqx)
  have hT_eq {x} (hx : ¬ G.Adj v x) :
      G.neighborFinset conft ∩ G.neighborFinset x = G.neighborFinset x ∩ confT := by
    ext y
    rw [confT_eq]
    simp only [mem_inter, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨ht, hx'⟩
      exact ⟨hx', fun he ↦ hx (he ▸ hx'.symm), ht⟩
    · rintro ⟨hx', _, ht⟩
      exact ⟨ht, hx'⟩
  have hP'_eq : confP = nextConfP := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have ⟨hnv, hnvAdj⟩ := outside (confP_outside hx)
      have hntAdj : ¬ G.Adj conft x := nt_adj hnv (Finset.disjoint_left.mp confP_disj_T hx)
      rw [nextConfP_eq]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨not_t hnvAdj, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩,
        by rw [hT_eq hnvAdj]; exact hPT ⟨x, hx⟩⟩
    · rw [confP_card, nextConfP_card]
  have hWT (w : Fin 18) (hw : w ∈ confW) : (G.neighborFinset w ∩ confT).card = 2 := by
    have ⟨hnv, hnvAdj⟩ := outside (confW_outside hw)
    have hntAdj : ¬ G.Adj conft w := nt_adj hnv
      (fun h ↦ Finset.disjoint_left.mp confT_disj_W h hw)
    have hne : w ≠ conft := not_t hnvAdj
    have hb := hcommon conft w hne.symm hntAdj
    rw [hT_eq hnvAdj] at hb
    have hone : (G.neighborFinset w ∩ confT).card ≠ 1 := by
      intro h1
      have hP' : w ∈ nextConfP := by
        rw [nextConfP_eq]
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩, by rw [hT_eq hnvAdj, h1]⟩
      exact Finset.disjoint_left.mp confP_disj_W (hP'_eq.symm ▸ hP') hw
    omega
  have hmatched {Q : Finset (Fin 18)} (e : ↥confP ≃ ↥Q)
      (he : ∀ p : ↥confP, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q) (i j : ↥confP) :
      G.Adj i.1 (e j).1 ↔ i = j := (he i (e j)).trans e.injective.eq_iff
  refine ramsey36_last_contradiction ht hupper Subtype.val
    (fun i ↦ (eS i).val) (fun i ↦ (eT i).val) (fun i ↦ (eW i).val)
    (by simpa using confP_card) (hmatched eS heS) (hmatched eT heT) (hmatched eW heW)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_p (he ▸ (eS j).property) i.property
  · intro i j he
    exact Finset.disjoint_left.mp confP_disj_T i.property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp confP_disj_W i.property (he ▸ (eW j).property)
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_t (eS i).property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp confT_disj_W (eT i).property (he ▸ (eW j).property)
  · intro i
    exact (card_neighborFinset_inter_equiv G i.val
      (Equiv.refl ↥confP)).symm.trans (confP_reg _ i.property)
  · intro i
    rw [← card_neighborFinset_inter_equiv G (eW i).val eS]
    exact confW_two_S _ (eW i).property
  · intro i
    rw [← card_neighborFinset_inter_equiv G (eW i).val eT]
    exact hWT _ (eW i).property
  · intro i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [confS_one_T _ (eS i).property]; decide)
    obtain ⟨ha, hm⟩ := mem_inter.mp hx
    refine ⟨eT.symm ⟨x, hm⟩, ?_⟩
    rw [eT.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp ha


/-- The second root has degree 2. Start from 17 vertices and at most 42 edges. -/
def H1 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 2 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 17 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 42) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

/-- The second root has degree 3. Start from 16 vertices and at most 37 edges. -/
def H2 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 37) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

/-- The second root has degree 4. Start from 15 vertices and at most 31 edges. -/
def H3 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 4 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 15 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 31) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

lemma seventeen_upper {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (n : Fintype.card W = 17)
    (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6) : K.edgeFinset.card ≤ 42 := by
  have maxDeg (u : W) : K.degree u ≤ 5 := by
    by_contra! h
    exact kf.mono h (K.neighborFinset u) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact K.isIndepSet_neighborSet_of_triangleFree kt u,rfl⟩
  have sm := sum_le_sum (s := univ) (fun u _ => maxDeg u)
  rw [K.sum_degrees_eq_twice_card_edges,sum_const,card_univ,n] at sm
  norm_num at sm
  omega

theorem seed_cases (small : IsGraphRamsey 18 3 6) (two : H1) (three : H2) (four : H3)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (lb : 42 ≤ D.edgeFinset.card) (ub : D.edgeFinset.card ≤ 49)
    (maximal : ∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i))
    (sizes : D.edgeFinset.card = 49 → ∀ i, (M i).card = 6)
    (column : ∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card := by
  classical
  have pos : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,n]; decide)
  obtain ⟨x,_,least⟩ := Finset.exists_min_image univ (fun v => D.degree v) pos
  let L := univ.filter (fun v => D.degree v = D.degree x)
  let weight (v : V) := ∑ z ∈ D.neighborFinset v, D.degree z
  have hx : x ∈ L := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨y,hy,best⟩ := Finset.exists_max_image L weight ⟨x,hx⟩
  have equal := (mem_filter.mp hy).2
  have low (v : V) : D.degree y ≤ D.degree v := equal.le.trans (least v (mem_univ _))
  have top (v : V) (hv : D.degree v = D.degree y) : weight v ≤ weight y :=
    best v (mem_filter.mpr ⟨mem_univ _,hv.trans equal⟩)
  have lower : 2 ≤ D.degree y := by
    have := nonneighbors_lt small D tri free y
    rw [degree_compl,n] at this
    omega
  have upper : D.degree y ≤ 4 := by
    by_contra! h
    have total := sum_le_sum (s := univ) (fun v _ => (show 5 ≤ D.degree v from Nat.le_trans h (low v)))
    rw [sum_const,card_univ,n,D.sum_degrees_eq_twice_card_edges] at total
    norm_num at total
    omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have card : B.card = 20 - 1 - D.degree y := by
    change Dᶜ.degree y = _
    rw [degree_compl,n]
  let f : B ↪ V := Function.Embedding.subtype _
  let incl : K ↪g D := SimpleGraph.Embedding.comap f D
  have kt : K.CliqueFree 3 := tri.comap incl.isContained
  have kf : Kᶜ.CliqueFree 6 := by
    intro S h
    have lifted : Dᶜ.IsNClique 6 (S.map f) := by
      refine ⟨?_,(card_map _).trans h.2⟩
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩
    apply free _ (lifted.insert (a:=y) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (Dᶜ.mem_neighborFinset ..).mp i.property
  have cost : K.edgeFinset.card + weight y = D.edgeFinset.card := removed_eq D tri y
  rcases (show D.degree y = 2 ∨ D.degree y = 3 ∨ D.degree y = 4 by omega) with d | d | d
  · have sz : B.card = 17 := by omega
    have bound := seventeen_upper K ((Fintype.card_coe B).trans sz) kt kf
    exact two V I D y M n num tri free lb ub d low top ⟨sz,kt,kf,bound⟩ maximal sizes column
  · have reg (h : D.edgeFinset.card = 49) :=
      tight_columns D M n num h (sizes h) (fun i => (maximal i).1) (fun a => (column a).2)
    obtain ⟨w,dw,good⟩ := pivot_three D n tri free ub reg (fun a => d ▸ low a) ⟨y,d⟩
    have move := top w (dw.trans d.symm)
    change D.edgeFinset.card ≤ 37 + weight w at good
    have bound : K.edgeFinset.card ≤ 37 := by omega
    have sz : B.card = 16 := by omega
    exact three V I D y M n num tri free lb ub d low top ⟨sz,kt,kf,bound⟩ maximal sizes column
  · obtain ⟨w,dw,good⟩ := pivot_four D n tri free ub (fun a => d ▸ low a) ⟨y,d⟩
    have move := top w (dw.trans d.symm)
    change D.edgeFinset.card ≤ 31 + weight w at good
    have bound : K.edgeFinset.card ≤ 31 := by omega
    have sz : B.card = 15 := by omega
    exact four V I D y M n num tri free lb ub d low top ⟨sz,kt,kf,bound⟩ maximal sizes column

theorem upper_bound : H1 → H2 → H3 → IsGraphRamsey 28 3 8 := by
  classical
  intro two three four
  rintro G ⟨ht,hi⟩
  obtain ⟨v,dv,lb,ub,regular⟩ := select_core G ht hi
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 28))
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans dv
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin,dv]
  obtain ⟨tri,free,rows,cap⟩ := neighborhood_data G v ht hi
  obtain ⟨M,maximal,sizes,column,lim⟩ := maximal_contacts D A nN tri free rows cap
  have six (e : D.edgeFinset.card = 49) (i : N) : (M i).card = 6 := by
    have a : (A i).card + 1 = G.degree i.val := row_card G ht v i
    have b := regular e i.val
    have c := sizes i
    omega
  obtain ⟨J,S,ind,dis,big⟩ := seed_cases eighteen_works two three four D M nB nN
    tri free lb ub maximal six column
  have := lim J S ind dis
  omega

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1 := by
  intro small middle large F A B D _ tri ind apart avoid _ _
  exact obtain_violation (upper_bound small middle large) F A B D tri ind apart avoid

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
