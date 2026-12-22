import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Root at a degree-seven vertex with a sparse antineighborhood. The structure
  of the remaining twenty vertices permits separate searches with and without a
  singleton support. The deficient-set lift, degree bound and 27-vertex witness
  are reused from the project's R3 reduction. R3 credits TheWaler's PR #1730
  for the degree bound and the witness from Brinkmann and Goedgebeur's catalogue. -/

open SimpleGraph RamseyNumbers Finset
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4

theorem lift_deficient {n m s : ℕ} (G : SimpleGraph (Fin n)) (u : Fin m ↪ Fin n)
    (v : Fin s ↪ Fin n) (disj : ∀ i j, u i ≠ v j)
    (indepS : ∀ i j, i ≠ j → ¬G.Adj (v i) (v j))
    (A : Fin m → Finset (Fin s)) (memA : ∀ i j, j ∈ A i ↔ G.Adj (u i) (v j))
    (I : Finset (Fin m)) (free : (G.comap u)ᶜ.IsClique I)
    (deficient : (I.biUnion A).card < I.card) : ¬ Gᶜ.CliqueFree (s+1) := by
  classical
  let J := (I.biUnion A)ᶜ
  let T := I.map u ∪ J.map v
  have apart : Disjoint (I.map u) (J.map v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact disj i j eq.symm
  have card : s+1 ≤ T.card := by
    rw [show T=I.map u ∪ J.map v from rfl,Finset.card_union_of_disjoint apart,
      Finset.card_map,Finset.card_map]
    have total := Finset.card_le_univ (I.biUnion A)
    simp only [Fintype.card_fin] at total
    simp only [J,Finset.card_compl,Fintype.card_fin]
    omega
  have cross (i : Fin m) (hi : i∈I) (j : Fin s) (hj : j∈J) : ¬G.Adj (u i) (v j) := by
    intro edge
    exact Finset.mem_compl.mp hj (Finset.mem_biUnion.mpr ⟨i,hi,(memA i j).mpr edge⟩)
  have independent : Gᶜ.IsClique T := by
    intro a ha b hb ne
    refine ⟨ne,?_⟩
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact (free hi hj (fun eq => ne (congrArg u eq))).2
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact cross i hi j hj
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hb
      exact fun e => cross i hi j hj e.symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
      exact indepS i j (fun eq => ne (congrArg v eq))
  exact fun cf => cf.mono card T ⟨independent,rfl⟩


lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      have hlen : s.card ≤ vs.length :=
        (Finset.card_le_card (show s ⊆ vs.toFinset from fun x hx => List.mem_toFinset.mpr (hsub x hx))).trans
          (List.toFinset_card_le vs)
      have enough : ¬ vs.length < j+1 := by rw [hs.card_eq] at hlen; omega
      change (if vs.length < j+1 then false else vs.any _) = true
      rw [if_neg enough]
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- Data from McKay's combinatorial data collection (CC BY 4.0), r38_27.g6.gz,
-- first graph of the Brinkmann--Goedgebeur enumeration, recoded as binary masks.
-- The size pruning and mask representation follow VinnyMo's proof in PR 1435.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma twentyseven_fails : ¬ IsGraphRamsey 27 3 8 := by
  let rows : Array ℕ := #[0x4486410, 0x31494, 0x48e042, 0x9094a0, 0x208923, 0x464058, 0x4101524, 0x604090a, 0xc100d0, 0x442d800, 0x204084b, 0x1082690, 0x208224a, 0x231805, 0x2210225, 0x205021c, 0x110e102, 0x2902222, 0x12884a0, 0x941805, 0x6b0048, 0x4946010, 0x1100325, 0x12a0108, 0x6c50800, 0x102d480, 0x12002c1]
  let G : SimpleGraph (Fin 27) :=
    { Adj := fun u v => u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))
  intro h
  exact h G ⟨exclude_search G 3 (by dsimp +zetaDelta only; decide +kernel), exclude_search Gᶜ 8 (by dsimp +zetaDelta only; decide +kernel)⟩



def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 28)), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
    ∃ v, G.degree v = 7 ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 28))).edgeFinset.card ≤ 49

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 2 ≤ (A i).card) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

theorem upper (degreeSeven : H1) (pairs : H2) (singleton : H3) :
    IsGraphRamsey 28 3 8 := by
  classical
  rintro G ⟨tri, noEight⟩
  obtain ⟨v, hv, sparse⟩ := degreeSeven G tri noEight
  let S := G.neighborFinset v
  let T := Gᶜ.neighborFinset v
  have s7 : S.card = 7 := (G.card_neighborFinset_eq_degree v).trans hv
  have t20 : T.card = 20 := by
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin, hv]
  let s : Fin 7 ↪ Fin 28 := (S.orderEmbOfFin s7).toEmbedding
  let t : Fin 20 ↪ Fin 28 := (T.orderEmbOfFin t20).toEmbedding
  let F := G.comap t
  have adjS (y : Fin 7) : G.Adj v (s y) :=
    (G.mem_neighborFinset v _).mp (S.orderEmbOfFin_mem s7 y)
  have adjT (i : Fin 20) : Gᶜ.Adj v (t i) :=
    (Gᶜ.mem_neighborFinset v _).mp (T.orderEmbOfFin_mem t20 i)
  have sep (i : Fin 20) (y : Fin 7) : t i ≠ s y := fun eq => (adjT i).2 (eq ▸ adjS y)
  have indepS (x y : Fin 7) (ne : x ≠ y) : ¬G.Adj (s x) (s y) :=
    G.isIndepSet_neighborSet_of_triangleFree tri v (adjS x) (adjS y) (s.injective.ne ne)
  have triF : F.CliqueFree 3 :=
    CliqueFree.comap (SimpleGraph.Embedding.comap t G).isContained tri
  have noSeven : Fᶜ.CliqueFree 7 := by
    intro I hI
    have mapped : Gᶜ.IsNClique 7 (I.map t) := by
      refine ⟨?_, (card_map _).trans hI.card_eq⟩
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (hI.isClique hi hj (fun e => ne (congrArg t e))).2⟩
    exact noEight _ (mapped.insert (a := v) (fun w hw => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hw
      exact adjT i))
  let A (i : Fin 20) := univ.filter (fun y : Fin 7 => G.Adj (t i) (s y))
  have memA (i : Fin 20) (y : Fin 7) : y ∈ A i ↔ G.Adj (t i) (s y) := by simp [A]
  have hall (I : Finset (Fin 20)) (free : Fᶜ.IsClique I) : I.card ≤ (I.biUnion A).card := by
    by_contra! small
    exact lift_deficient G t s sep indepS A memA I free small noEight
  have nonzero (i : Fin 20) : 1 ≤ (A i).card := by simpa using hall {i} (by simp)
  have apart (i j : Fin 20) (edge : F.Adj i j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro y yi yj
    have n := G.isIndepSet_neighborSet_of_triangleFree tri (s y)
    exact n ((memA i y).mp yi).symm ((memA j y).mp yj).symm
      (show t i ≠ t j from (show G.Adj (t i) (t j) from edge).ne) edge
  have capacity (y : Fin 7) : (univ.filter (fun i : Fin 20 => y ∈ A i)).card ≤ 6 := by
    let ys := univ.filter (fun i : Fin 20 => y ∈ A i)
    have notRoot : v ∉ ys.map t := by
      rintro hx
      obtain ⟨i, _, eq⟩ := mem_map.mp hx
      exact (adjT i).1 eq.symm
    have sub : insert v (ys.map t) ⊆ G.neighborFinset (s y) := by
      intro w hw
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hw with rfl | hw
      · exact (adjS y).symm
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
        exact ((memA i y).mp (mem_filter.mp hi).2).symm
    have h := card_le_card sub
    rw [card_insert_of_notMem notRoot, card_map, G.card_neighborFinset_eq_degree] at h
    have d := degree_lt G tri noEight (s y)
    change ys.card ≤ 6
    omega
  have degreeCap (i : Fin 20) : F.degree i + (A i).card ≤ 7 := by
    have d : Disjoint ((F.neighborFinset i).map t) ((A i).map s) := by
      apply Finset.disjoint_left.mpr
      intro w hw hws
      obtain ⟨j, _, rfl⟩ := mem_map.mp hw
      obtain ⟨y, _, h⟩ := mem_map.mp hws
      exact sep j y h.symm
    have sub : (F.neighborFinset i).map t ∪ (A i).map s ⊆ G.neighborFinset (t i) := by
      intro w hw
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
        exact (F.mem_neighborFinset _ _).mp hj
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
        exact (memA i y).mp hy
    have h := card_le_card sub
    rw [card_union_of_disjoint d, card_map, card_map, F.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at h
    have bound := degree_lt G tri noEight (t i)
    omega
  have ecap : F.edgeFinset.card ≤ 49 := by
    let D := G.induce (T : Set (Fin 28))
    let u : Fin 20 ↪ T :=
      ⟨fun i => ⟨t i, T.orderEmbOfFin_mem t20 i⟩, fun _ _ eq => t.injective (congrArg Subtype.val eq)⟩
    let e : F ↪g D := SimpleGraph.Embedding.comap u D
    have h := Fintype.card_le_of_embedding e.toCopy.mapEdgeSet
    rw [F.card_edgeSet, D.card_edgeSet] at h
    exact h.trans sparse
  have deficient : ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card := by
    by_cases allPairs : ∀ i, 2 ≤ (A i).card
    · exact pairs F A triF noSeven allPairs apart capacity degreeCap
    · push Not at allPairs
      obtain ⟨i, h⟩ := allPairs
      have low := nonzero i
      exact singleton F A triF noSeven nonzero ⟨i, by omega⟩ apart capacity degreeCap ecap
  obtain ⟨I, free, lt⟩ := deficient
  exact (not_lt_of_ge (hall I free)) lt

theorem main : H1 → H2 → H3 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  intro degreeSeven pairs singleton
  have works := upper degreeSeven pairs singleton
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨works, ?_⟩
  intro n hn
  by_contra! smaller
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact twentyseven_fails
    (mono (show n ≤ 27 by omega) hn)


end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4
