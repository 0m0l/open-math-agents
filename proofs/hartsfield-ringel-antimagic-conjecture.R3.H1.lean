import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R3
/-!
# Antimagic labelling of connected graphs with maximum degree at least `n - 3`

We prove `OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H1`: every connected finite simple
graph on `Fin n` (other than `K₂`) having a vertex `v` with `n ≤ G.degree v + 3` is antimagic.

The proof combines:
1. A direct star-sorting construction for `Δ = n - 1` (`r = 0`).
2. A universal 1-edge shift theorem (Engine 1) via monotonicity and pigeonhole, which resolves
   all `Δ = n - 2` (`r = 1`) graphs with `Δ ≥ 4` and all `Δ = n - 3` (`r = 2`) graphs with
   `d₀ (d₀ + 1) / 2 < k + d_N (d_N + 1) / 2` and `Δ ≥ 4`.
3. A disjoint-range 2-edge shift theorem (Engine 2) with consecutive pool `P` and toggle edges
   eliminating self-collisions, resolving the remaining `r = 2` cases for all `Δ ≥ 7`, together
   with clean constructions for the bounded small cases.
-/
namespace OMA.HartsfieldR3H1
open SimpleGraph Finset
open OMA.S_hartsfield_ringel_antimagic_conjecture
open OMA.R_hartsfield_ringel_antimagic_conjecture_R3
section BasicHelpers
def vSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (l : Sym2 (Fin n) → ℕ) (u : Fin n) : ℕ :=
 ∑ e ∈ G.incidenceFinset u, l e
lemma antimagic_of_dec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (l : Sym2 (Fin n) → ℕ)
   (hBij : Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card))
   (hSum : ∀ u w : Fin n, u ≠ w → vSum G l u ≠ vSum G l w) :
   Antimagic G := by
 refine ⟨l, ?_, ?_⟩
 · convert hBij using 3
   ext e; simp
 · intro u w huw
   have h := hSum u w huw
   unfold vSum at h
   convert h using 2 <;> (ext e; simp)
end BasicHelpers
section FiniteCases
def pairsToSym2 {n : ℕ} (L : List (Fin n × Fin n)) : List (Sym2 (Fin n)) :=
 L.map (fun p => s(p.1, p.2))
def sumEdgeList {n : ℕ} : List (Fin n × Fin n) → ℕ → Fin n → ℕ
 | [], _, _ => 0
 | (a, b) :: rest, c, u =>
   (if Nat.beq u.1 a.1 || Nat.beq u.1 b.1 then c else 0) + sumEdgeList rest (c + 1) u
def allDistinctNat : List ℕ → Bool
 | [] => true
 | x :: xs => !(xs.any (fun y => Nat.beq x y)) && allDistinctNat xs
def pairMatches {n : ℕ} (u z : Fin n) (p : Fin n × Fin n) : Bool :=
 (Nat.beq p.1.1 u.1 && Nat.beq p.2.1 z.1) || (Nat.beq p.1.1 z.1 && Nat.beq p.2.1 u.1)
def allDistinctPairs {n : ℕ} : List (Fin n × Fin n) → Bool
 | [] => true
 | p :: ps => !(ps.any (pairMatches p.1 p.2)) && allDistinctPairs ps
lemma nat_beq_false {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b := by
 rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
lemma nodup_of_allDistinctNat : ∀ xs : List ℕ, allDistinctNat xs = true → xs.Nodup
 | [], _ => List.nodup_nil
 | x :: xs, h => by
   simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
     Nat.beq_eq] at h
   exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_allDistinctNat xs h.2⟩
lemma nodup_pairsToSym2_of_allDistinctPairs {n : ℕ} :
   ∀ L : List (Fin n × Fin n), allDistinctPairs L = true → (pairsToSym2 L).Nodup
 | [], _ => List.nodup_nil
 | p :: ps, h => by
   simp only [allDistinctPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
     pairMatches, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
   refine List.nodup_cons.mpr ⟨?_, nodup_pairsToSym2_of_allDistinctPairs ps h.2⟩
   intro hmem
   simp only [List.mem_map] at hmem
   obtain ⟨q, hq, hsym⟩ := hmem
   rw [Sym2.eq_iff] at hsym
   have hq_not := h.1 q hq
   rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact hq_not (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
   · exact hq_not (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
lemma allDistinctPairs_of_nodup {n : ℕ} :
   ∀ L : List (Fin n × Fin n), (pairsToSym2 L).Nodup → allDistinctPairs L = true
 | [], _ => rfl
 | p :: ps, h => by
   simp only [pairsToSym2, List.map_cons, List.nodup_cons, List.mem_map] at h
   simp only [allDistinctPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
     pairMatches, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
   refine ⟨fun q hq hm => h.1 ⟨q, hq, ?_⟩, allDistinctPairs_of_nodup ps h.2⟩
   rw [Sym2.eq_iff]
   rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
   · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
lemma sum_toFinset_idxOf_eq_sumEdgeList {n : ℕ} :
   ∀ (L : List (Fin n × Fin n)) (c : ℕ) (u : Fin n),
     (pairsToSym2 L).Nodup →
     ∑ e ∈ (pairsToSym2 L).toFinset.filter (fun e => u ∈ e), ((pairsToSym2 L).idxOf e + c) =
       sumEdgeList L c u
 | [], _, _, _ => by simp [pairsToSym2, sumEdgeList]
 | (a, b) :: rest, c, u, hnd => by
   simp only [pairsToSym2, List.map_cons, List.nodup_cons] at hnd
   have hnot : s(a, b) ∉ (pairsToSym2 rest).toFinset := by
     rw [List.mem_toFinset]; exact hnd.1
   have hto : (pairsToSym2 ((a, b) :: rest)).toFinset = insert s(a, b) (pairsToSym2 rest).toFinset := by
     simp [pairsToSym2]
   rw [hto, filter_insert]
   have hcongr : ∀ e ∈ (pairsToSym2 rest).toFinset.filter (fun e => u ∈ e),
       (pairsToSym2 ((a, b) :: rest)).idxOf e + c = (pairsToSym2 rest).idxOf e + (c + 1) := by
     intro e he
     have hne : s(a, b) ≠ e := fun h => hnot (h ▸ (mem_filter.mp he).1)
     have hbeq : (s(a, b) == e) = false := beq_false_of_ne hne
     simp only [pairsToSym2, List.map_cons, List.idxOf_cons, hbeq, cond_false]
     omega
   have hih := sum_toFinset_idxOf_eq_sumEdgeList rest (c + 1) u hnd.2
   simp only [sumEdgeList]
   by_cases hu : u ∈ (s(a, b) : Sym2 (Fin n))
   · have hu' : (Nat.beq u.1 a.1 || Nat.beq u.1 b.1) = true := by
       simp only [Bool.or_eq_true, Nat.beq_eq]
       rcases Sym2.mem_iff.mp hu with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hnot (mem_filter.mp h).1)]
     have h0 : (pairsToSym2 ((a, b) :: rest)).idxOf s(a, b) = 0 := by simp [pairsToSym2]
     rw [h0, zero_add, sum_congr rfl hcongr, hih]
   · have hu' : (Nat.beq u.1 a.1 || Nat.beq u.1 b.1) ≠ true := by
       intro h
       simp only [Bool.or_eq_true, Nat.beq_eq] at h
       rcases h with h1 | h2
       · exact hu (Sym2.mem_iff.mpr (Or.inl (Fin.ext h1)))
       · exact hu (Sym2.mem_iff.mpr (Or.inr (Fin.ext h2)))
     rw [if_neg hu, if_neg hu', zero_add, sum_congr rfl hcongr, hih]
lemma antimagic_of_edgeOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (L : List (Fin n × Fin n))
   (hLen : L.length = G.edgeFinset.card)
   (hAdj : ∀ p ∈ L, G.Adj p.1 p.2)
   (hNodup : (pairsToSym2 L).Nodup)
   (hDist : allDistinctNat ((List.finRange n).map (sumEdgeList L 1)) = true) :
   Antimagic G := by
 let E := pairsToSym2 L
 have hElen : E.length = G.edgeFinset.card := by simp [E, pairsToSym2, hLen]
 have hSub : E.toFinset ⊆ G.edgeFinset := by
   intro e he
   rw [List.mem_toFinset] at he
   obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
   exact mem_edgeFinset.mpr (hAdj p hp)
 have hEqFin : E.toFinset = G.edgeFinset :=
   eq_of_subset_of_card_le hSub (by rw [List.toFinset_card_of_nodup hNodup, hElen])
 let l : Sym2 (Fin n) → ℕ := fun e => E.idxOf e + 1
 have hBij : Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
   refine ⟨?_, ?_, ?_⟩
   · intro e he
     have hm : e ∈ E := by rw [← List.mem_toFinset, hEqFin]; exact mem_edgeFinset.mpr he
     have hlt : E.idxOf e < E.length := List.idxOf_lt_length_of_mem hm
     simp only [Set.mem_Icc, l]; omega
   · intro e₁ he₁ e₂ he₂ heq
     have hm₁ : e₁ ∈ E := by rw [← List.mem_toFinset, hEqFin]; exact mem_edgeFinset.mpr he₁
     have hm₂ : e₂ ∈ E := by rw [← List.mem_toFinset, hEqFin]; exact mem_edgeFinset.mpr he₂
     have hi : E.idxOf e₁ = E.idxOf e₂ := by dsimp only [l] at heq; omega
     have h1 : E[E.idxOf e₁]'(List.idxOf_lt_length_of_mem hm₁) = e₁ := List.getElem_idxOf _
     have h2 : E[E.idxOf e₂]'(List.idxOf_lt_length_of_mem hm₂) = e₂ := List.getElem_idxOf _
     rw [← h1, ← h2]; simp [hi]
   · intro c hc
     simp only [Set.mem_Icc] at hc
     have hlt : c - 1 < E.length := by omega
     let e := E[c - 1]'hlt
     have hm : e ∈ E := List.getElem_mem hlt
     refine ⟨e, ?_, ?_⟩
     · exact mem_edgeFinset.mp (hEqFin ▸ List.mem_toFinset.mpr hm)
     · dsimp only [l, e]
       rw [List.Nodup.idxOf_getElem hNodup]; omega
 refine antimagic_of_dec G l hBij ?_
 have hMapNd : ((List.finRange n).map (sumEdgeList L 1)).Nodup :=
   nodup_of_allDistinctNat _ hDist
 have hInj : ∀ u z : Fin n, sumEdgeList L 1 u = sumEdgeList L 1 z → u = z := by
   intro u z heq
   exact (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mp hMapNd
     u (List.mem_finRange u) z (List.mem_finRange z) heq
 intro u z huz
 have hsum : ∀ x : Fin n, vSum G l x = sumEdgeList L 1 x := by
   intro x
   unfold vSum
   have hinc : G.incidenceFinset x = E.toFinset.filter (fun e => x ∈ e) := by
     rw [hEqFin]; ext e; simp only [mem_incidenceFinset, mem_filter, mem_edgeFinset]
     exact Iff.rfl
   rw [hinc]
   exact sum_toFinset_idxOf_eq_sumEdgeList L 1 x hNodup
 rw [hsum u, hsum z]
 exact fun h => huz (hInj u z h)
def listAdjBool {n : ℕ} (L : List (Fin n × Fin n)) (u z : Fin n) : Bool :=
 !(Nat.beq u.1 z.1) && L.any (pairMatches u z)
def listGraph {n : ℕ} (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
 Adj u z := listAdjBool L u z = true
 symm := ⟨fun u z h => by
   simp only [listAdjBool, pairMatches, Bool.and_eq_true, Bool.not_eq_true',
     List.any_eq_true, Bool.or_eq_true, Nat.beq_eq, nat_beq_false] at h ⊢
   refine ⟨Ne.symm h.1, ?_⟩
   obtain ⟨p, hp, hmatch⟩ := h.2
   exact ⟨p, hp, hmatch.symm⟩⟩
 loopless := ⟨fun u h => by
   simp only [listAdjBool, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false] at h
   exact h.1 rfl⟩
instance instDecListGraph {n : ℕ} (L : List (Fin n × Fin n)) : DecidableRel (listGraph L).Adj :=
 fun u z => inferInstanceAs (Decidable (listAdjBool L u z = true))
lemma card_edgeFinset_listGraph {n : ℕ} (L : List (Fin n × Fin n))
   (hirr : L.all (fun p => !(Nat.beq p.1.1 p.2.1)) = true)
   (hnd : allDistinctPairs L = true) :
   (listGraph L).edgeFinset.card = L.length := by
 have hNd := nodup_pairsToSym2_of_allDistinctPairs L hnd
 have heq : (listGraph L).edgeFinset = (pairsToSym2 L).toFinset := by
   ext e; induction e using Sym2.ind with
   | _ u z =>
     rw [mem_edgeFinset, mem_edgeSet]
     simp only [listGraph, listAdjBool, pairMatches,
       Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true,
       Nat.beq_eq, nat_beq_false, List.mem_toFinset, pairsToSym2, List.mem_map, Sym2.eq_iff]
     constructor
     · rintro ⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
       · exact ⟨p, hp, Or.inl ⟨Fin.ext h1, Fin.ext h2⟩⟩
       · exact ⟨p, hp, Or.inr ⟨Fin.ext h1, Fin.ext h2⟩⟩
     · rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
       · have hne : p.1.1 ≠ p.2.1 := by
           simp only [List.all_eq_true, Bool.not_eq_true', nat_beq_false] at hirr; exact hirr p hp
         exact ⟨hne, p, hp, Or.inl ⟨rfl, rfl⟩⟩
       · have hne : p.1.1 ≠ p.2.1 := by
           simp only [List.all_eq_true, Bool.not_eq_true', nat_beq_false] at hirr; exact hirr p hp
         exact ⟨hne.symm, p, hp, Or.inr ⟨rfl, rfl⟩⟩
 rw [heq, List.toFinset_card_of_nodup hNd, pairsToSym2, List.length_map]
def checkOrderBool {n : ℕ} (allEdges ord : List (Fin n × Fin n)) : Bool :=
 allEdges.all (fun p => !(Nat.beq p.1.1 p.2.1)) &&
 allDistinctPairs allEdges &&
 Nat.beq ord.length allEdges.length &&
 ord.all (fun p => listAdjBool allEdges p.1 p.2) &&
 allDistinctPairs ord &&
 allDistinctNat ((List.finRange n).map (sumEdgeList ord 1))
lemma antimagic_of_checkOrderBool {n : ℕ} (allEdges ord : List (Fin n × Fin n))
   (h : checkOrderBool allEdges ord = true) :
   Antimagic (listGraph allEdges) := by
 simp only [checkOrderBool, Bool.and_eq_true, Nat.beq_eq] at h
 rcases h with ⟨⟨⟨⟨⟨hirr, hndA⟩, hlen⟩, hadj⟩, hndO⟩, hdist⟩
 have hcard := card_edgeFinset_listGraph allEdges hirr hndA
 refine antimagic_of_edgeOrder (listGraph allEdges) ord (by omega) ?_
   (nodup_pairsToSym2_of_allDistinctPairs ord hndO) hdist
 intro p hp
 simp only [List.all_eq_true] at hadj
 exact hadj p hp
def starEdges (n D : ℕ) (hD : D < n) : List (Fin n × Fin n) :=
 (List.range D).attach.map (fun ⟨i, hi⟩ =>
   (⟨0, by omega⟩, ⟨i + 1, by have := List.mem_range.mp hi; omega⟩))
def starVerts (n D : ℕ) (hD : D < n) : List (Fin n) :=
 (List.range D).attach.map (fun ⟨i, hi⟩ =>
   ⟨i + 1, by have := List.mem_range.mp hi; omega⟩)
def insertBy {n : ℕ} (key : Fin n → ℕ) (x : Fin n) : List (Fin n) → List (Fin n)
 | [] => [x]
 | y :: ys =>
   if Nat.blt (key x) (key y) || (Nat.beq (key x) (key y) && Nat.ble x.1 y.1) then x :: y :: ys
   else y :: insertBy key x ys
def sortBy {n : ℕ} (key : Fin n → ℕ) : List (Fin n) → List (Fin n)
 | [] => []
 | x :: xs => insertBy key x (sortBy key xs)
def reorderOut {n : ℕ} (D mode : ℕ) (oe : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
 match mode with
 | 0 => oe
 | 1 => oe.reverse
 | 2 => match oe with | [] => [] | x :: xs => xs ++ [x]
 | 3 => match oe.reverse with | [] => [] | x :: xs => xs ++ [x]
 | _ =>
   let r0 := D + 1
   let r1 := D + 2
   let is0 (e : Fin n × Fin n) : Bool := e.1.1 == r0 || e.2.1 == r0
   let is1 (e : Fin n × Fin n) : Bool := e.1.1 == r1 || e.2.1 == r1
   let b01 := oe.filter (fun e => is0 e && is1 e)
   let b0  := oe.filter (fun e => is0 e && !is1 e)
   let b1  := oe.filter (fun e => !is0 e && is1 e)
   let bN  := oe.filter (fun e => !is0 e && !is1 e)
   match mode with
   | 4 => b01 ++ b0 ++ bN ++ b1
   | 5 => b0 ++ bN ++ b01 ++ b1
   | 6 => bN ++ b0 ++ b01 ++ b1
   | 7 => bN ++ b01 ++ b0 ++ b1
   | 8 => b0 ++ b1 ++ b01 ++ bN
   | 9 => bN ++ b0 ++ b1 ++ b01
   | 10 => b0 ++ b01 ++ b1 ++ bN
   | 11 => b01 ++ b0 ++ b1 ++ bN
   | _ => oe
def buildStarOrder (n D : ℕ) (hD : D < n) (p : ℕ) (oe : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
 let ab (x : Fin n) : ℕ := sumEdgeList oe (p + 1) x
 let ordN := sortBy ab (starVerts n D hD)
 let v0 : Fin n := ⟨0, by omega⟩
 ((ordN.take p).map (fun x => (v0, x))) ++ oe ++ ((ordN.drop p).map (fun x => (v0, x)))
def checkCands (n D : ℕ) (hD : D < n) (cands : List (ℕ × ℕ)) (oe : List (Fin n × Fin n)) : Bool :=
 let allEdges := starEdges n D hD ++ oe
 cands.any (fun mp => checkOrderBool allEdges (buildStarOrder n D hD mp.2 (reorderOut D mp.1 oe)))
lemma antimagic_of_checkCands (n D : ℕ) (hD : D < n) (cands : List (ℕ × ℕ)) (oe : List (Fin n × Fin n))
   (h : checkCands n D hD cands oe = true) :
   Antimagic (listGraph (starEdges n D hD ++ oe)) := by
 simp only [checkCands, List.any_eq_true] at h
 obtain ⟨mp, _, hok⟩ := h
 exact antimagic_of_checkOrderBool _ _ hok
def maskEdges {n : ℕ} : List (Fin n × Fin n) → ℕ → List (Fin n × Fin n)
 | [], _ => []
 | p :: ps, mask =>
   if mask % 2 == 1 then p :: maskEdges ps (mask / 2) else maskEdges ps (mask / 2)
def degInList {n : ℕ} (allEdges : List (Fin n × Fin n)) (u : Fin n) : ℕ :=
 (allEdges.filter (fun e => Nat.beq e.1.1 u.1 || Nat.beq e.2.1 u.1)).length
def reachStep {n : ℕ} (allEdges : List (Fin n × Fin n)) (vis : List (Fin n)) : List (Fin n) :=
 (List.finRange n).filter (fun z =>
   vis.any (fun u => Nat.beq u.1 z.1 || listAdjBool allEdges u z))
def reachN {n : ℕ} (allEdges : List (Fin n × Fin n)) : ℕ → List (Fin n) → List (Fin n)
 | 0, vis => vis
 | k + 1, vis => reachN allEdges k (reachStep allEdges vis)
def isConnBool (n : ℕ) (hn : 0 < n) (allEdges : List (Fin n × Fin n)) : Bool :=
 let vis := reachN allEdges n [⟨0, hn⟩]
 (List.finRange n).all (fun z => vis.any (fun u => Nat.beq u.1 z.1))
def validTiny (n D : ℕ) (hD : D < n) (isR2 : Bool) (pairs : List (Fin n × Fin n)) (mask : ℕ) : Bool :=
 let oe := maskEdges pairs mask
 let allEdges := starEdges n D hD ++ oe
 let degOk := (List.finRange n).all (fun u => Nat.ble (degInList allEdges u) D)
 let symOk := if h : isR2 ∧ D + 2 < n then
     Nat.ble (degInList allEdges ⟨D + 1, by omega⟩) (degInList allEdges ⟨D + 2, h.2⟩)
   else true
 degOk && symOk && isConnBool n (by omega) allEdges
def validD4 (fixed pairs : List (Fin 7 × Fin 7)) (mask : ℕ) : Bool :=
 let oe := fixed ++ maskEdges pairs mask
 let allEdges := starEdges 7 4 (by omega) ++ oe
 let d5 := degInList allEdges ⟨5, by omega⟩
 let d6 := degInList allEdges ⟨6, by omega⟩
 let degOk := (List.finRange 7).all (fun u => Nat.ble (degInList allEdges u) 4)
 let k := oe.length
 let not21 := (starVerts 7 4 (by omega)).any (fun x =>
   let dx := degInList allEdges x
   Nat.ble (2 * k + (dx - 1) * dx) (d5 * (d5 + 1)))
 degOk && Nat.ble 3 d5 && Nat.ble d5 d6 && not21
def pairs42 : List (Fin 4 × Fin 4) := [(1, 2), (1, 3), (2, 3)]
def pairs53 : List (Fin 5 × Fin 5) := [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def pairs52 : List (Fin 5 × Fin 5) := [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def pairs63 : List (Fin 6 × Fin 6) :=
 [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
def pairsD4 : List (Fin 7 × Fin 7) :=
 [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (1, 6), (2, 6), (3, 6), (4, 6)]
def fixedD4s2 : List (Fin 7 × Fin 7) := [(1, 5), (2, 5), (5, 6)]
def fixedD4s30 : List (Fin 7 × Fin 7) := [(1, 5), (2, 5), (3, 5)]
def fixedD4s31 : List (Fin 7 × Fin 7) := [(1, 5), (2, 5), (3, 5), (5, 6)]
theorem tiny_4_2_ok : ∀ m : Fin 8,
   validTiny 4 2 (by omega) false pairs42 m.1 = true →
   checkCands 4 2 (by omega) [(0, 0)] (maskEdges pairs42 m.1) = true := by decide
theorem tiny_5_3_ok : ∀ m : Fin 64,
   validTiny 5 3 (by omega) false pairs53 m.1 = true →
   checkCands 5 3 (by omega) [(1, 0), (0, 1)] (maskEdges pairs53 m.1) = true := by decide
theorem tiny_5_2_ok : ∀ m : Fin 64,
   validTiny 5 2 (by omega) true pairs52 m.1 = true →
   checkCands 5 2 (by omega) [(0, 2), (0, 0)] (maskEdges pairs52 m.1) = true := by decide
theorem tiny_6_3_ok : ∀ (a b : Fin 32),
   validTiny 6 3 (by omega) true pairs63 (a.1 * 32 + b.1) = true →
   checkCands 6 3 (by omega) [(10, 0), (5, 3), (3, 2), (2, 0)] (maskEdges pairs63 (a.1 * 32 + b.1)) = true := by decide
theorem r2_d4_s2_ok : ∀ (a b : Fin 32),
   validD4 fixedD4s2 pairsD4 (a.1 * 32 + b.1) = true →
   checkCands 7 4 (by omega) [(6, 4), (0, 2)] (fixedD4s2 ++ maskEdges pairsD4 (a.1 * 32 + b.1)) = true := by decide
theorem r2_d4_s30_ok : ∀ (a b : Fin 32),
   validD4 fixedD4s30 pairsD4 (a.1 * 32 + b.1) = true →
   checkCands 7 4 (by omega) [(0, 0)] (fixedD4s30 ++ maskEdges pairsD4 (a.1 * 32 + b.1)) = true := by decide
theorem r2_d4_s31_ok : ∀ (a b : Fin 32),
   validD4 fixedD4s31 pairsD4 (a.1 * 32 + b.1) = true →
   checkCands 7 4 (by omega) [(10, 1)] (fixedD4s31 ++ maskEdges pairsD4 (a.1 * 32 + b.1)) = true := by decide
def case26Out (D : ℕ) (hD : 5 ≤ D) (n1Code : Fin 3) (qe : Option (Fin 6 × Fin 6)) :
   List (Fin (D + 3) × Fin (D + 3)) :=
 let w0 : Fin (D + 3) := ⟨D + 1, by omega⟩
 let w1 : Fin (D + 3) := ⟨D + 2, by omega⟩
 let v1 : Fin (D + 3) := ⟨1, by omega⟩
 let v2 : Fin (D + 3) := ⟨2, by omega⟩
 let v3 : Fin (D + 3) := ⟨3, by omega⟩
 let v4 : Fin (D + 3) := ⟨4, by omega⟩
 let n1e : List (Fin (D + 3) × Fin (D + 3)) := match n1Code.1 with
   | 0 => [(v1, w1), (v2, w1)]
   | 1 => [(v1, w1), (v3, w1)]
   | _ => [(v3, w1), (v4, w1)]
 let qel : List (Fin (D + 3) × Fin (D + 3)) := match qe with
   | none => []
   | some (a, b) =>
     if h : a.1 < b.1 ∧ b.1 < D then
       [(⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩)]
     else []
 [(w0, w1), (v1, w0), (v2, w0)] ++ n1e ++ qel
def validCase26 (D : ℕ) : Option (Fin 6 × Fin 6) → Bool
 | none => true
 | some (a, b) => Nat.blt a.1 b.1 && Nat.blt b.1 D
theorem case26_d5_ok : ∀ (c : Fin 3) (qe : Option (Fin 6 × Fin 6)),
   validCase26 5 qe = true →
   checkCands 8 5 (by omega) [(9, 5), (4, 0)] (case26Out 5 (by omega) c qe) = true := by decide
theorem case26_d6_ok : ∀ (c : Fin 3) (qe : Option (Fin 6 × Fin 6)),
   validCase26 6 qe = true →
   checkCands 9 6 (by omega) [(4, 4), (4, 6)] (case26Out 6 (by omega) c qe) = true := by decide
theorem case26_d7_ok : ∀ (c : Fin 3) (qe : Option (Fin 6 × Fin 6)),
   validCase26 7 qe = true →
   checkCands 10 7 (by omega) [(4, 5), (4, 2)] (case26Out 7 (by omega) c qe) = true := by decide
theorem case26_d8_ok : ∀ (c : Fin 3) (qe : Option (Fin 6 × Fin 6)),
   validCase26 8 qe = true →
   checkCands 11 8 (by omega) [(11, 6), (5, 7)] (case26Out 8 (by omega) c qe) = true := by decide
theorem case26_d9_ok : ∀ (c : Fin 3) (qe : Option (Fin 6 × Fin 6)),
   validCase26 9 qe = true →
   checkCands 12 9 (by omega) [(8, 7), (4, 0)] (case26Out 9 (by omega) c qe) = true := by decide
noncomputable def equivOfList {n : ℕ} (verts : List (Fin n)) (hlen : verts.length = n)
   (hnd : verts.Nodup) : Fin n ≃ Fin n :=
 Equiv.ofBijective (fun i : Fin n => verts[i.1]'(by omega))
   ((Finite.injective_iff_bijective).mp (fun i j h =>
     Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)))
lemma equivOfList_apply {n : ℕ} (verts : List (Fin n)) (hlen : verts.length = n)
   (hnd : verts.Nodup) (i : Fin n) :
   equivOfList verts hlen hnd i = verts[i.1]'(by omega) := rfl
def maskOfGraph {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : List (Fin n × Fin n) → ℕ
 | [] => 0
 | p :: ps => (if H.Adj p.1 p.2 then 1 else 0) + 2 * maskOfGraph H ps
lemma maskOfGraph_lt {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
   ∀ ps : List (Fin n × Fin n), maskOfGraph H ps < 2 ^ ps.length
 | [] => by simp [maskOfGraph]
 | p :: ps => by
   have ih := maskOfGraph_lt H ps
   simp only [maskOfGraph, List.length_cons, pow_succ]
   split_ifs <;> omega
lemma maskEdges_maskOfGraph {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
   ∀ ps : List (Fin n × Fin n),
     maskEdges ps (maskOfGraph H ps) = ps.filter (fun p => decide (H.Adj p.1 p.2))
 | [] => rfl
 | p :: ps => by
   have ih := maskEdges_maskOfGraph H ps
   simp only [maskOfGraph, maskEdges, List.filter_cons]
   by_cases h : H.Adj p.1 p.2
   · have hmod : (1 + 2 * maskOfGraph H ps) % 2 = 1 := by omega
     have hdiv : (1 + 2 * maskOfGraph H ps) / 2 = maskOfGraph H ps := by omega
     simp [h, hmod, hdiv, ih]
   · simp [h, ih]
lemma graph_eq_listGraph {n D : ℕ} (hD : D < n) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
   (fixed pairs : List (Fin n × Fin n))
   (hStar : ∀ x : Fin n, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ D)
   (hFixAdj : ∀ p ∈ fixed, H.Adj p.1 p.2)
   (hOrd : ∀ p ∈ fixed ++ pairs, 1 ≤ p.1.1 ∧ p.1.1 < p.2.1)
   (hCover : ∀ u z : Fin n, 1 ≤ u.1 → u.1 < z.1 → H.Adj u z → (u, z) ∈ fixed ∨ (u, z) ∈ pairs) :
   H = listGraph (starEdges n D hD ++ (fixed ++ maskEdges pairs (maskOfGraph H pairs))) := by
 have hn0 : 0 < n := by omega
 let L := starEdges n D hD ++ (fixed ++ maskEdges pairs (maskOfGraph H pairs))
 have hmask : maskEdges pairs (maskOfGraph H pairs) = pairs.filter (fun p => decide (H.Adj p.1 p.2)) :=
   maskEdges_maskOfGraph H pairs
 have hL_lt : ∀ u z : Fin n, u.1 < z.1 → (H.Adj u z ↔ (listGraph L).Adj u z) := by
   intro u z huz
   have hne : u ≠ z := fun h => by omega
   simp only [listGraph, listAdjBool, Bool.and_eq_true, Bool.not_eq_true',
     List.any_eq_true, pairMatches, Bool.or_eq_true, Nat.beq_eq, nat_beq_false]
   by_cases hu0 : u.1 = 0
   · have hu_eq : u = ⟨0, hn0⟩ := Fin.ext hu0
     clear hu0
     subst hu_eq
     rw [hStar z]
     constructor
     · intro ⟨hz1, hzD⟩
       refine ⟨by dsimp; omega, (⟨0, hn0⟩, z), List.mem_append_left _ ?_, Or.inl ⟨rfl, rfl⟩⟩
       simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists]
       exact ⟨z.1 - 1, List.mem_range.mpr (by omega), Prod.ext rfl (by apply Fin.ext; dsimp; omega)⟩
     · rintro ⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
       · rcases List.mem_append.mp hp with hs | ho
         · simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
           rcases hs with ⟨i, hi, rfl⟩
           have hi' := List.mem_range.mp hi
           dsimp at h2; omega
         · have hpo : p ∈ fixed ++ pairs := by
             rcases List.mem_append.mp ho with hf | hm
             · exact List.mem_append_left _ hf
             · rw [hmask, List.mem_filter] at hm; exact List.mem_append_right _ hm.1
           have := (hOrd p hpo).1
           dsimp at h1; omega
       · rcases List.mem_append.mp hp with hs | ho
         · simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
           rcases hs with ⟨i, _, rfl⟩
           dsimp at h2; omega
         · have hpo : p ∈ fixed ++ pairs := by
             rcases List.mem_append.mp ho with hf | hm
             · exact List.mem_append_left _ hf
             · rw [hmask, List.mem_filter] at hm; exact List.mem_append_right _ hm.1
           have := hOrd p hpo
           dsimp at h2; omega
   · have hu1 : 1 ≤ u.1 := by omega
     constructor
     · intro hadj
       refine ⟨by omega, (u, z), List.mem_append_right _ ?_, Or.inl ⟨rfl, rfl⟩⟩
       rcases hCover u z hu1 huz hadj with hf | hp
       · exact List.mem_append_left _ hf
       · apply List.mem_append_right
         rw [hmask, List.mem_filter]; exact ⟨hp, decide_eq_true hadj⟩
     · rintro ⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
       · rcases List.mem_append.mp hp with hs | ho
         · simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
           rcases hs with ⟨_, _, rfl⟩
           dsimp at h1; omega
         · rcases List.mem_append.mp ho with hf | hm
           · rw [← Fin.ext h1, ← Fin.ext h2]; exact hFixAdj p hf
           · rw [hmask, List.mem_filter, decide_eq_true_eq] at hm
             rw [← Fin.ext h1, ← Fin.ext h2]; exact hm.2
       · rcases List.mem_append.mp hp with hs | ho
         · simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
           rcases hs with ⟨_, _, rfl⟩
           dsimp at h1; omega
         · have hpo : p ∈ fixed ++ pairs := by
             rcases List.mem_append.mp ho with hf | hm
             · exact List.mem_append_left _ hf
             · rw [hmask, List.mem_filter] at hm; exact List.mem_append_right _ hm.1
           have hlt := (hOrd p hpo).2
           omega
 ext u z
 rcases lt_trichotomy u.1 z.1 with hlt | heq | hgt
 · exact hL_lt u z hlt
 · have h : u = z := Fin.ext heq; subst h
   exact ⟨fun ha => (H.ne_of_adj ha rfl).elim, fun ha => ((listGraph L).ne_of_adj ha rfl).elim⟩
 · constructor
   · intro ha; exact ((hL_lt z u hgt).mp ha.symm).symm
   · intro ha; exact ((hL_lt z u hgt).mpr ha.symm).symm
lemma degInList_eq_degree {n : ℕ} (L : List (Fin n × Fin n))
   (hirr : ∀ p ∈ L, p.1 ≠ p.2) (hnd : (pairsToSym2 L).Nodup) (u : Fin n) :
   degInList L u = (listGraph L).degree u := by
 rw [← SimpleGraph.card_incidenceFinset_eq_degree]
 let Lu := L.filter (fun e => Nat.beq e.1.1 u.1 || Nat.beq e.2.1 u.1)
 have hnd_u : (pairsToSym2 Lu).Nodup := by
   apply List.Nodup.sublist _ hnd
   exact (List.filter_sublist).map _
 have heq : (listGraph L).incidenceFinset u = (pairsToSym2 Lu).toFinset := by
   ext e; induction e using Sym2.ind with
   | _ a b =>
     rw [mem_incidenceFinset]
     change (s(a, b) ∈ (listGraph L).edgeSet ∧ u ∈ s(a, b)) ↔ s(a, b) ∈ (pairsToSym2 Lu).toFinset
     rw [mem_edgeSet]
     simp only [listGraph, listAdjBool,
       pairMatches, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true,
       Nat.beq_eq, nat_beq_false, Sym2.mem_iff, List.mem_toFinset, pairsToSym2,
       List.mem_map, Lu, List.mem_filter, Sym2.eq_iff]
     constructor
     · rintro ⟨⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hu⟩
       · have ha : p.1 = a := Fin.ext h1; have hb : p.2 = b := Fin.ext h2
         exact ⟨p, ⟨hp, hu.imp (fun h => by rw [ha, h]) (fun h => by rw [hb, h])⟩, Or.inl ⟨ha, hb⟩⟩
       · have ha : p.1 = b := Fin.ext h1; have hb : p.2 = a := Fin.ext h2
         exact ⟨p, ⟨hp, hu.symm.imp (fun h => by rw [ha, h]) (fun h => by rw [hb, h])⟩, Or.inr ⟨ha, hb⟩⟩
     · rintro ⟨p, ⟨hp, hu⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
       · exact ⟨⟨fun h => hirr p hp (Fin.ext h), p, hp, Or.inl ⟨rfl, rfl⟩⟩,
           hu.imp (fun h => (Fin.ext h).symm) (fun h => (Fin.ext h).symm)⟩
       · exact ⟨⟨fun h => hirr p hp (Fin.ext h.symm), p, hp, Or.inr ⟨rfl, rfl⟩⟩,
           hu.symm.imp (fun h => (Fin.ext h).symm) (fun h => (Fin.ext h).symm)⟩
 rw [heq, List.toFinset_card_of_nodup hnd_u, pairsToSym2, List.length_map]
 rfl
lemma reachN_of_walk {n : ℕ} (L : List (Fin n × Fin n)) (v0 : Fin n) :
   ∀ (k : ℕ) (u : Fin n) (p : (listGraph L).Walk v0 u), p.length ≤ k →
     u ∈ reachN L k [v0]
 | 0, u, p, hlen => by
   cases p with
   | nil => simp [reachN]
   | cons _ _ => simp at hlen
 | k + 1, u, p, hlen => by
   have hstep : ∀ (vis : List (Fin n)) (x : Fin n), x ∈ vis → x ∈ reachStep L vis := by
     intro vis x hx
     simp only [reachStep, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
       Bool.or_eq_true, Nat.beq_eq]
     exact ⟨x, hx, Or.inl rfl⟩
   have hmono : ∀ (m : ℕ) (vis₁ vis₂ : List (Fin n)), (∀ x ∈ vis₁, x ∈ vis₂) →
       ∀ x ∈ reachN L m vis₁, x ∈ reachN L m vis₂ := by
     intro m
     induction m with
     | zero => intro _ _ hsub x hx; exact hsub x hx
     | succ m ih =>
       intro vis₁ vis₂ hsub x hx
       apply ih (reachStep L vis₁) (reachStep L vis₂) _ x hx
       intro z hz
       simp only [reachStep, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true] at hz ⊢
       obtain ⟨y, hy, hcond⟩ := hz
       exact ⟨y, hsub y hy, hcond⟩
   cases p with
   | nil =>
     change v0 ∈ reachN L k (reachStep L [v0])
     have h0 : v0 ∈ reachN L k [v0] := reachN_of_walk L v0 k v0 .nil (Nat.zero_le _)
     exact hmono k [v0] (reachStep L [v0]) (fun x hx => hstep [v0] x hx) v0 h0
   | @cons _ w _ hadj q =>
     have hlen' : q.length ≤ k := by simp at hlen; omega
     have hq := reachN_of_walk L w k u q hlen'
     have hw : w ∈ reachStep L [v0] := by
       simp only [reachStep, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
         Bool.or_eq_true, Nat.beq_eq]
       exact ⟨v0, List.mem_singleton_self _, Or.inr hadj⟩
     exact hmono k [w] (reachStep L [v0]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw) u hq
lemma isConnBool_of_connected {n : ℕ} (hn : 0 < n) (L : List (Fin n × Fin n))
   (hConn : (listGraph L).Connected) :
   isConnBool n hn L = true := by
 simp only [isConnBool, List.all_eq_true, List.any_eq_true, Nat.beq_eq]
 intro z _
 obtain ⟨p⟩ := hConn ⟨0, hn⟩ z
 have hlen : p.bypass.length ≤ n := by
   have hlt := p.bypass_isPath.length_lt
   simp only [Fintype.card_fin] at hlt; omega
 exact ⟨z, reachN_of_walk L ⟨0, hn⟩ n z p.bypass hlen, rfl⟩
instance instDecComap {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (e : Fin m ≃ Fin n) : DecidableRel (G.comap e).Adj :=
 fun u z => inferInstanceAs (Decidable (G.Adj (e u) (e z)))
lemma getElem_cons_pos {α : Type*} (a : α) (l : List α) (i : ℕ) (hi1 : 1 ≤ i)
   (hi : i < (a :: l).length) : (a :: l)[i] = l[i - 1]'(by simp at hi; omega) := by
 rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨k, rfl⟩
 simp
lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length) :
   l₁[i] = l₂[i]'(h ▸ hi) := by
 subst h; rfl
lemma comap_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (e : Fin n ≃ Fin n) [DecidableRel (G.comap e).Adj] (u : Fin n) :
   (G.comap e).degree u = G.degree (e u) := by
 rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
 have hmap : G.neighborFinset (e u) = ((G.comap e).neighborFinset u).map e.toEmbedding := by
   ext z
   simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
   constructor
   · intro hadj
     exact ⟨e.symm z, by change G.Adj (e u) (e (e.symm z)); simpa using hadj, e.apply_symm_apply z⟩
   · rintro ⟨w, hw, rfl⟩; exact hw
 rw [hmap, Finset.card_map]
lemma maskEdges_sublist {n : ℕ} : ∀ (ps : List (Fin n × Fin n)) (m : ℕ),
   (maskEdges ps m).Sublist ps
 | [], _ => List.Sublist.slnil
 | p :: ps, m => by
   simp only [maskEdges]
   split_ifs
   · exact List.Sublist.cons_cons p (maskEdges_sublist ps (m / 2))
   · exact List.Sublist.cons p (maskEdges_sublist ps (m / 2))
lemma irrefl_and_nodup_of_star_fixed_pairs {n D : ℕ} (hD : D < n)
   (fixed pairs : List (Fin n × Fin n)) (m : ℕ)
   (hOrd : ∀ p ∈ fixed ++ pairs, 1 ≤ p.1.1 ∧ p.1.1 < p.2.1)
   (hNdFP : (fixed ++ pairs).Nodup) :
   let L := starEdges n D hD ++ (fixed ++ maskEdges pairs m)
   (∀ p ∈ L, p.1 ≠ p.2) ∧ (pairsToSym2 L).Nodup := by
 intro L
 have hsub : (fixed ++ maskEdges pairs m).Sublist (fixed ++ pairs) :=
   List.Sublist.append (List.Sublist.refl fixed) (maskEdges_sublist pairs m)
 have hLt : ∀ p ∈ L, p.1.1 < p.2.1 := by
   intro p hp
   rcases List.mem_append.mp hp with hs | ho
   · simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
     rcases hs with ⟨i, _, rfl⟩; simp
   · exact (hOrd p (hsub.subset ho)).2
 have hirr : ∀ p ∈ L, p.1 ≠ p.2 := fun p hp h => by have := hLt p hp; omega
 have hNdStar : (starEdges n D hD).Nodup := by
   unfold starEdges
   rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr List.nodup_range)]
   intro a _ b _ h
   apply Subtype.ext
   have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) h
   dsimp at h2; omega
 have hNdOut : (fixed ++ maskEdges pairs m).Nodup := hNdFP.sublist hsub
 have hDisj : ∀ a ∈ starEdges n D hD, ∀ b ∈ fixed ++ maskEdges pairs m, a ≠ b := by
   intro a hs b ho hab; subst hab
   simp only [starEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
   rcases hs with ⟨_, _, rfl⟩
   have := (hOrd _ (hsub.subset ho)).1
   dsimp at this; omega
 have hNdL : L.Nodup := List.nodup_append.mpr ⟨hNdStar, hNdOut, hDisj⟩
 have hNdS : (pairsToSym2 L).Nodup := by
   unfold pairsToSym2
   rw [List.nodup_map_iff_inj_on hNdL]
   intro p hp q hq heq
   have hp_lt := hLt p hp
   have hq_lt := hLt q hq
   rw [Sym2.eq_iff] at heq
   rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact Prod.ext h1 h2
   · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
 exact ⟨hirr, hNdS⟩
lemma antimagic_of_tiny_mask {n D : ℕ} (hD : D < n) (isR2 : Bool)
   (pairs : List (Fin n × Fin n)) (cands : List (ℕ × ℕ))
   (hOrd : ∀ p ∈ pairs, 1 ≤ p.1.1 ∧ p.1.1 < p.2.1)
   (hNdP : pairs.Nodup)
   (hCover : ∀ u z : Fin n, 1 ≤ u.1 → u.1 < z.1 → (u, z) ∈ pairs)
   (hDec : ∀ m < 2 ^ pairs.length,
     validTiny n D hD isR2 pairs m = true → checkCands n D hD cands (maskEdges pairs m) = true)
   (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
   (hConn : H.Connected)
   (hStar : ∀ x : Fin n, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ D)
   (hMax : ∀ u : Fin n, H.degree u ≤ D)
   (hSym : ∀ h : isR2 = true ∧ D + 2 < n,
     H.degree ⟨D + 1, by omega⟩ ≤ H.degree ⟨D + 2, h.2⟩) :
   Antimagic H := by
 let m := maskOfGraph H pairs
 let L := starEdges n D hD ++ ([] ++ maskEdges pairs m)
 have hH_eq : H = listGraph L :=
   graph_eq_listGraph hD H [] pairs hStar (fun _ h => by simp at h)
     (by simpa using hOrd) (fun u z hu huz _ => Or.inr (hCover u z hu huz))
 have hL_eq : L = starEdges n D hD ++ maskEdges pairs m := by simp [L]
 have ⟨hirr, hndS⟩ := irrefl_and_nodup_of_star_fixed_pairs hD [] pairs m
   (by simpa using hOrd) (by simpa using hNdP)
 have hdeg : ∀ u : Fin n, degInList (starEdges n D hD ++ maskEdges pairs m) u = H.degree u := by
   intro u
   rw [← hL_eq, degInList_eq_degree L hirr hndS u, ← card_neighborFinset_eq_degree,
     ← card_neighborFinset_eq_degree]
   congr 1; ext z; simp only [mem_neighborFinset, hH_eq]
 have hConnL : (listGraph (starEdges n D hD ++ maskEdges pairs m)).Connected := by
   rw [← hL_eq, ← hH_eq]; exact hConn
 have hValid : validTiny n D hD isR2 pairs m = true := by
   simp only [validTiny, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq]
   refine ⟨⟨fun u _ => ?_, ?_⟩, isConnBool_of_connected (by omega) _ hConnL⟩
   · rw [hdeg u]; exact hMax u
   · split_ifs with h
     · simp only [Nat.ble_eq, hdeg]; exact hSym h
     · rfl
 have hChk := hDec m (maskOfGraph_lt H pairs) hValid
 have hAntiL := antimagic_of_checkCands n D hD cands (maskEdges pairs m) hChk
 rw [hH_eq, hL_eq]; exact hAntiL
lemma antimagic_of_tiny_r1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hv : G.degree v + 2 = n) (hD_lo : 2 ≤ G.degree v) (hD_hi : G.degree v ≤ 3) :
   Antimagic G := by
 let N := G.neighborFinset v
 have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
 have hvN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
 let rem := (Finset.univ : Finset (Fin n)) \ insert v N
 have hrem_card : rem.card = 1 := by
   have hsub : insert v N ⊆ Finset.univ := subset_univ _
   rw [card_sdiff, inter_eq_left.mpr hsub, card_univ, Fintype.card_fin, card_insert_of_notMem hvN, hNcard]
   omega
 obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp hrem_card
 have hw0_mem : w0 ∈ rem := by rw [hw0_eq]; simp
 have hw0v : w0 ≠ v := by
   simp only [rem, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hw0_mem; exact hw0_mem.1
 have hw0N : w0 ∉ N := by
   simp only [rem, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hw0_mem; exact hw0_mem.2
 let verts : List (Fin n) := v :: N.toList ++ [w0]
 have hlen : verts.length = n := by
   simp only [verts, List.length_append, List.length_cons, List.length_nil,
     Finset.length_toList, hNcard]; omega
 have hnd : verts.Nodup := by
   have h1 : (v :: N.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using hvN, N.nodup_toList⟩
   refine List.nodup_append.mpr ⟨h1, List.nodup_singleton w0, ?_⟩
   intro x hx y hw hxy; subst hxy
   rw [List.mem_singleton] at hw; subst hw
   rcases List.mem_cons.mp hx with rfl | hxN
   · exact hw0v rfl
   · exact hw0N (Finset.mem_toList.mp hxN)
 let e := equivOfList verts hlen hnd
 let H := G.comap e
 let φ : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
 have hHconn : H.Connected := (SimpleGraph.Iso.connected_iff φ).mpr hConn
 have hHmax : ∀ u : Fin n, H.degree u ≤ G.degree v := fun u => by
   rw [comap_degree_eq G e u]; exact hMax (e u)
 have he0 : e ⟨0, by omega⟩ = v := rfl
 have hStar : ∀ x : Fin n, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v := by
   intro x
   change G.Adj (e ⟨0, by omega⟩) (e x) ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v
   rw [he0, ← mem_neighborFinset]
   change verts[x.1]'(by omega) ∈ N ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v
   have hNlen : N.toList.length = G.degree v := by rw [Finset.length_toList, hNcard]
   have hveq : verts = v :: (N.toList ++ [w0]) := by simp [verts]
   constructor
   · intro hxN
     by_cases hx0 : x.1 = 0
     · have : verts[x.1]'(by omega) = v := by simp [verts, hx0]
       rw [this] at hxN; exact absurd hxN hvN
     · by_cases hxhi : x.1 ≤ G.degree v
       · exact ⟨by omega, hxhi⟩
       · have hxlast : x.1 = G.degree v + 1 := by omega
         have : verts[x.1]'(by omega) = w0 := by
           rw [getElem_congr_list hveq x.1 (by omega), getElem_cons_pos _ _ x.1 (by omega),
             List.getElem_append_right (by omega)]
           have hidx : x.1 - 1 - N.toList.length = 0 := by omega
           simp only [hidx]; rfl
         rw [this] at hxN; exact absurd hxN hw0N
   · rintro ⟨hx1, hx2⟩
     have hmem : verts[x.1]'(by omega) ∈ N.toList := by
       rw [getElem_congr_list hveq x.1 (by omega), getElem_cons_pos _ _ x.1 hx1,
         List.getElem_append_left (by omega)]
       exact List.getElem_mem _
     exact Finset.mem_toList.mp hmem
 apply antimagic_of_iso φ
 rcases (show G.degree v = 2 ∨ G.degree v = 3 by omega) with hD2 | hD3
 · obtain rfl : n = 4 := by omega
   rw [hD2] at hStar hHmax
   exact antimagic_of_tiny_mask (n := 4) (D := 2) (by omega) false pairs42 [(0, 0)]
     (by decide) (by decide) (by decide)
     (fun m hm => tiny_4_2_ok ⟨m, hm⟩) H hHconn hStar hHmax (fun h => by simp at h)
 · obtain rfl : n = 5 := by omega
   rw [hD3] at hStar hHmax
   exact antimagic_of_tiny_mask (n := 5) (D := 3) (by omega) false pairs53 [(1, 0), (0, 1)]
     (by decide) (by decide) (by decide)
     (fun m hm => tiny_5_3_ok ⟨m, hm⟩) H hHconn hStar hHmax (fun h => by simp at h)
lemma antimagic_of_tiny_r2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd01 : G.degree w0 ≤ G.degree w1)
   (hD_lo : 2 ≤ G.degree v) (hD_hi : G.degree v ≤ 3) :
   Antimagic G := by
 let N := G.neighborFinset v
 have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
 have hvN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
 let verts : List (Fin n) := v :: N.toList ++ [w0, w1]
 have hnd : verts.Nodup := by
   have h1 : (v :: N.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using hvN, N.nodup_toList⟩
   have h2 : ([w0, w1] : List (Fin n)).Nodup := by simp [hw01]
   refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
   intro x hx y hw hxy; subst hxy
   simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
   rcases List.mem_cons.mp hx with rfl | hxN
   · rcases hw with rfl | rfl
     · exact hw0v rfl
     · exact hw1v rfl
   · have hxN' := Finset.mem_toList.mp hxN
     rcases hw with rfl | rfl
     · exact hw0N hxN'
     · exact hw1N hxN'
 have htoFin : verts.toFinset = Finset.univ := by
   ext u; simp only [List.mem_toFinset, mem_univ, iff_true, verts, List.mem_append,
     List.mem_cons, Finset.mem_toList, List.not_mem_nil, or_false]
   rcases hAll u with rfl | rfl | rfl | huN
   · exact Or.inl (Or.inl rfl)
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr rfl)
   · exact Or.inl (Or.inr huN)
 have hlen : verts.length = n := by
   have h1 := List.toFinset_card_of_nodup hnd
   rw [htoFin, card_univ, Fintype.card_fin] at h1
   exact h1.symm
 have hn_eq : G.degree v + 3 = n := by
   have hlen' : verts.length = G.degree v + 3 := by
     simp only [verts, List.length_append, List.length_cons, List.length_nil,
       Finset.length_toList, hNcard]
   omega
 let e := equivOfList verts hlen hnd
 let H := G.comap e
 let φ : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
 have hHconn : H.Connected := (SimpleGraph.Iso.connected_iff φ).mpr hConn
 have hHmax : ∀ u : Fin n, H.degree u ≤ G.degree v := fun u => by
   rw [comap_degree_eq G e u]; exact hMax (e u)
 have he0 : e ⟨0, by omega⟩ = v := rfl
 have hNlen : N.toList.length = G.degree v := by rw [Finset.length_toList, hNcard]
 have hveq : verts = v :: (N.toList ++ [w0, w1]) := by simp [verts]
 have he_w0 : e ⟨G.degree v + 1, by omega⟩ = w0 := by
   change verts[G.degree v + 1]'(by omega) = w0
   rw [getElem_congr_list hveq _ (by omega), getElem_cons_pos _ _ _ (by omega),
     List.getElem_append_right (by omega)]
   have hidx : G.degree v + 1 - 1 - N.toList.length = 0 := by omega
   simp only [hidx]; rfl
 have he_w1 : e ⟨G.degree v + 2, by omega⟩ = w1 := by
   change verts[G.degree v + 2]'(by omega) = w1
   rw [getElem_congr_list hveq _ (by omega), getElem_cons_pos _ _ _ (by omega),
     List.getElem_append_right (by omega)]
   have hidx : G.degree v + 2 - 1 - N.toList.length = 1 := by omega
   simp only [hidx]; rfl
 have hStar : ∀ x : Fin n, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v := by
   intro x
   change G.Adj (e ⟨0, by omega⟩) (e x) ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v
   rw [he0, ← mem_neighborFinset]
   change verts[x.1]'(by omega) ∈ N ↔ 1 ≤ x.1 ∧ x.1 ≤ G.degree v
   constructor
   · intro hxN
     by_cases hx0 : x.1 = 0
     · have : verts[x.1]'(by omega) = v := by simp [verts, hx0]
       rw [this] at hxN; exact absurd hxN hvN
     · by_cases hxhi : x.1 ≤ G.degree v
       · exact ⟨by omega, hxhi⟩
       · by_cases hxw0 : x.1 = G.degree v + 1
         · have : e x = w0 := by rw [← he_w0]; congr 1; exact Fin.ext hxw0
           change e x ∈ N at hxN; rw [this] at hxN; exact absurd hxN hw0N
         · have hxw1 : x.1 = G.degree v + 2 := by omega
           have : e x = w1 := by rw [← he_w1]; congr 1; exact Fin.ext hxw1
           change e x ∈ N at hxN; rw [this] at hxN; exact absurd hxN hw1N
   · rintro ⟨hx1, hx2⟩
     have hmem : verts[x.1]'(by omega) ∈ N.toList := by
       rw [getElem_congr_list hveq x.1 (by omega), getElem_cons_pos _ _ x.1 hx1,
         List.getElem_append_left (by omega)]
       exact List.getElem_mem _
     exact Finset.mem_toList.mp hmem
 have hHsym : H.degree ⟨G.degree v + 1, by omega⟩ ≤ H.degree ⟨G.degree v + 2, by omega⟩ := by
   rw [comap_degree_eq G e, comap_degree_eq G e, he_w0, he_w1]; exact hd01
 apply antimagic_of_iso φ
 rcases (show G.degree v = 2 ∨ G.degree v = 3 by omega) with hD2 | hD3
 · obtain rfl : n = 5 := by omega
   have hStar' : ∀ x : Fin 5, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ 2 := by simpa [hD2] using hStar
   have hHmax' : ∀ u : Fin 5, H.degree u ≤ 2 := by simpa [hD2] using hHmax
   have hHsym' : H.degree ⟨3, by omega⟩ ≤ H.degree ⟨4, by omega⟩ := by
     have h3 : (⟨3, by omega⟩ : Fin 5) = ⟨G.degree v + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
     have h4 : (⟨4, by omega⟩ : Fin 5) = ⟨G.degree v + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
     rw [h3, h4]; exact hHsym
   exact antimagic_of_tiny_mask (n := 5) (D := 2) (by omega) true pairs52 [(0, 2), (0, 0)]
     (by decide) (by decide) (by decide)
     (fun m hm => tiny_5_2_ok ⟨m, hm⟩) H hHconn hStar' hHmax' (fun _ => hHsym')
 · obtain rfl : n = 6 := by omega
   have hStar' : ∀ x : Fin 6, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ 3 := by simpa [hD3] using hStar
   have hHmax' : ∀ u : Fin 6, H.degree u ≤ 3 := by simpa [hD3] using hHmax
   have hHsym' : H.degree ⟨4, by omega⟩ ≤ H.degree ⟨5, by omega⟩ := by
     have h4 : (⟨4, by omega⟩ : Fin 6) = ⟨G.degree v + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
     have h5 : (⟨5, by omega⟩ : Fin 6) = ⟨G.degree v + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
     rw [h4, h5]; exact hHsym
   refine antimagic_of_tiny_mask (n := 6) (D := 3) (by omega) true pairs63 [(10, 0), (5, 3), (3, 2), (2, 0)]
     (by decide) (by decide) (by decide) ?_ H hHconn hStar' hHmax' (fun _ => hHsym')
   intro m hm hval
   have hm1024 : m < 1024 := hm
   have hsplit : (m / 32) * 32 + m % 32 = m := by omega
   rw [← hsplit] at hval ⊢
   exact tiny_6_3_ok ⟨m / 32, by omega⟩ ⟨m % 32, by omega⟩ hval
lemma antimagic_of_d4_fixed (fixed : List (Fin 7 × Fin 7)) (cands : List (ℕ × ℕ))
   (hOrd : ∀ p ∈ fixed ++ pairsD4, 1 ≤ p.1.1 ∧ p.1.1 < p.2.1)
   (hNdFP : (fixed ++ pairsD4).Nodup)
   (hDec : ∀ a b : Fin 32,
     validD4 fixed pairsD4 (a.1 * 32 + b.1) = true →
     checkCands 7 4 (by omega) cands (fixed ++ maskEdges pairsD4 (a.1 * 32 + b.1)) = true)
   (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj]
   (hStar : ∀ x : Fin 7, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ 4)
   (hFixAdj : ∀ p ∈ fixed, H.Adj p.1 p.2)
   (hCover : ∀ u z : Fin 7, 1 ≤ u.1 → u.1 < z.1 → H.Adj u z → (u, z) ∈ fixed ∨ (u, z) ∈ pairsD4)
   (hMax : ∀ u : Fin 7, H.degree u ≤ 4)
   (hd5 : 3 ≤ H.degree ⟨5, by omega⟩) (hd56 : H.degree ⟨5, by omega⟩ ≤ H.degree ⟨6, by omega⟩)
   (k : ℕ) (hk : k + 4 = H.edgeFinset.card)
   (hNot21 : ∃ x : Fin 7, 1 ≤ x.1 ∧ x.1 ≤ 4 ∧
     2 * k + (H.degree x - 1) * H.degree x ≤ H.degree ⟨5, by omega⟩ * (H.degree ⟨5, by omega⟩ + 1)) :
   Antimagic H := by
 let m := maskOfGraph H pairsD4
 let oe := fixed ++ maskEdges pairsD4 m
 let L := starEdges 7 4 (by omega) ++ oe
 have hH_eq : H = listGraph L := graph_eq_listGraph (n := 7) (D := 4) (by omega) H fixed pairsD4 hStar hFixAdj hOrd hCover
 have ⟨hirr, hndS⟩ := irrefl_and_nodup_of_star_fixed_pairs (n := 7) (D := 4) (by omega) fixed pairsD4 m hOrd hNdFP
 have hdeg : ∀ u : Fin 7, degInList L u = H.degree u := by
   intro u
   rw [degInList_eq_degree L hirr hndS u, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
   congr 1; ext z; simp only [mem_neighborFinset, hH_eq]
 have hAllIrr : L.all (fun p => !(Nat.beq p.1.1 p.2.1)) = true := by
   simp only [List.all_eq_true, Bool.not_eq_true', nat_beq_false]
   exact fun p hp h => hirr p hp (Fin.ext h)
 have hAllNd : allDistinctPairs L = true := allDistinctPairs_of_nodup L hndS
 have hoe_len : oe.length = k := by
   have hcard := card_edgeFinset_listGraph L hAllIrr hAllNd
   have hHcard : H.edgeFinset.card = (listGraph L).edgeFinset.card := by
     congr 1; ext e; simp only [mem_edgeFinset, hH_eq]
   have hLlen : L.length = 4 + oe.length := by
     simp only [L, List.length_append, starEdges, List.length_map, List.length_attach, List.length_range]
   omega
 have hValid : validD4 fixed pairsD4 m = true := by
   simp only [validD4, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, List.any_eq_true]
   refine ⟨⟨⟨fun u _ => ?_, ?_⟩, ?_⟩, ?_⟩
   · rw [hdeg u]; exact hMax u
   · rw [hdeg]; exact hd5
   · rw [hdeg, hdeg]; exact hd56
   · obtain ⟨x, hx1, hx4, hxcond⟩ := hNot21
     refine ⟨x, ?_, ?_⟩
     · simp only [starVerts, List.mem_map, List.mem_attach, true_and, Subtype.exists]
       exact ⟨x.1 - 1, List.mem_range.mpr (by omega), by apply Fin.ext; dsimp; omega⟩
     · rw [hdeg x, hdeg, hoe_len]; exact hxcond
 have hm1024 : m < 1024 := maskOfGraph_lt H pairsD4
 have hsplit : (m / 32) * 32 + m % 32 = m := by omega
 have hChk : checkCands 7 4 (by omega) cands oe = true := by
   change checkCands 7 4 (by omega) cands (fixed ++ maskEdges pairsD4 m) = true
   rw [← hsplit] at hValid ⊢
   exact hDec ⟨m / 32, by omega⟩ ⟨m % 32, by omega⟩ hValid
 rw [hH_eq]
 exact antimagic_of_checkCands 7 4 (by omega) cands oe hChk
lemma antimagic_of_r2_d4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hD : G.degree v = 4)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (k : ℕ) (hk : k + G.degree v = G.edgeFinset.card)
   (hNot21 : ∃ x ∈ G.neighborFinset v,
     2 * k + (G.degree x - 1) * G.degree x ≤ G.degree w0 * (G.degree w0 + 1)) :
   Antimagic G := by
 let N := G.neighborFinset v
 have hNcard : N.card = 4 := by rw [G.card_neighborFinset_eq_degree v, hD]
 have hvN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hnw0_sub : nw0 ⊆ N := inter_subset_right
 have hnw1_sub : nw1 ⊆ N := inter_subset_right
 have hd0_eq : G.degree w0 = nw0.card + (if G.Adj w0 w1 then 1 else 0) := by
   rw [← G.card_neighborFinset_eq_degree w0]
   by_cases h01 : G.Adj w0 w1
   · have heq : G.neighborFinset w0 = insert w1 nw0 := by
       ext z; simp only [mem_neighborFinset, mem_insert, nw0, mem_inter]
       constructor
       · intro hadj
         rcases hAll z with rfl | rfl | rfl | hzN
         · exact absurd hadj.symm (fun h => hw0N ((mem_neighborFinset G _ _).mpr h))
         · exact absurd rfl (G.ne_of_adj hadj)
         · exact Or.inl rfl
         · exact Or.inr ⟨hadj, hzN⟩
       · rintro (rfl | ⟨hadj, _⟩)
         · exact h01
         · exact hadj
     rw [heq, card_insert_of_notMem (fun h => hw1N (mem_inter.mp h).2), if_pos h01]
   · have heq : G.neighborFinset w0 = nw0 := by
       ext z; simp only [mem_neighborFinset, nw0, mem_inter]
       constructor
       · intro hadj
         rcases hAll z with rfl | rfl | rfl | hzN
         · exact absurd hadj.symm (fun h => hw0N ((mem_neighborFinset G _ _).mpr h))
         · exact absurd rfl (G.ne_of_adj hadj)
         · exact absurd hadj h01
         · exact ⟨hadj, hzN⟩
       · exact fun h => h.1
     rw [heq, if_neg h01, add_zero]
 have hd1_eq : G.degree w1 = nw1.card + (if G.Adj w0 w1 then 1 else 0) := by
   rw [← G.card_neighborFinset_eq_degree w1]
   by_cases h01 : G.Adj w0 w1
   · have heq : G.neighborFinset w1 = insert w0 nw1 := by
       ext z; simp only [mem_neighborFinset, mem_insert, nw1, mem_inter]
       constructor
       · intro hadj
         rcases hAll z with rfl | rfl | rfl | hzN
         · exact absurd hadj.symm (fun h => hw1N ((mem_neighborFinset G _ _).mpr h))
         · exact Or.inl rfl
         · exact absurd rfl (G.ne_of_adj hadj)
         · exact Or.inr ⟨hadj, hzN⟩
       · rintro (rfl | ⟨hadj, _⟩)
         · exact h01.symm
         · exact hadj
     rw [heq, card_insert_of_notMem (fun h => hw0N (mem_inter.mp h).2), if_pos h01]
   · have heq : G.neighborFinset w1 = nw1 := by
       ext z; simp only [mem_neighborFinset, nw1, mem_inter]
       constructor
       · intro hadj
         rcases hAll z with rfl | rfl | rfl | hzN
         · exact absurd hadj.symm (fun h => hw1N ((mem_neighborFinset G _ _).mpr h))
         · exact absurd hadj.symm h01
         · exact absurd rfl (G.ne_of_adj hadj)
         · exact ⟨hadj, hzN⟩
       · exact fun h => h.1
     rw [heq, if_neg h01, add_zero]
 have hs0_le : nw0.card ≤ 4 := by rw [← hNcard]; exact card_le_card hnw0_sub
 have hd0_le : G.degree w0 ≤ 4 := by rw [← hD]; exact hMax w0
 have hd1_le : G.degree w1 ≤ 4 := by rw [← hD]; exact hMax w1
 let verts : List (Fin n) := v :: nw0.toList ++ (N \ nw0).toList ++ [w0, w1]
 have hnd : verts.Nodup := by
   have hdisjN : ∀ a ∈ nw0.toList, ∀ b ∈ (N \ nw0).toList, a ≠ b := by
     intro x hx1 y hx2 hxy; subst hxy
     have h1 := Finset.mem_toList.mp hx1
     have h2 := Finset.mem_toList.mp hx2
     exact (mem_sdiff.mp h2).2 h1
   have hNnd : (nw0.toList ++ (N \ nw0).toList).Nodup :=
     List.nodup_append.mpr ⟨nw0.nodup_toList, (N \ nw0).nodup_toList, hdisjN⟩
   have hv_not : v ∉ nw0.toList ++ (N \ nw0).toList := by
     intro h; rcases List.mem_append.mp h with h1 | h2
     · exact hvN (hnw0_sub (Finset.mem_toList.mp h1))
     · exact hvN ((mem_sdiff.mp (Finset.mem_toList.mp h2)).1)
   have h1 : (v :: (nw0.toList ++ (N \ nw0).toList)).Nodup := List.nodup_cons.mpr ⟨hv_not, hNnd⟩
   have h2 : ([w0, w1] : List (Fin n)).Nodup := by simp [hw01]
   have hveq : verts = (v :: (nw0.toList ++ (N \ nw0).toList)) ++ [w0, w1] := by simp [verts]
   rw [hveq]
   refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
   intro x hx y hw hxy; subst hxy
   simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
   rcases List.mem_cons.mp hx with rfl | hxN
   · rcases hw with rfl | rfl
     · exact hw0v rfl
     · exact hw1v rfl
   · have hxN' : x ∈ N := by
       rcases List.mem_append.mp hxN with h1 | h2
       · exact hnw0_sub (Finset.mem_toList.mp h1)
       · exact (mem_sdiff.mp (Finset.mem_toList.mp h2)).1
     rcases hw with rfl | rfl
     · exact hw0N hxN'
     · exact hw1N hxN'
 have htoFin : verts.toFinset = Finset.univ := by
   ext u; simp only [List.mem_toFinset, mem_univ, iff_true, verts, List.mem_append,
     List.mem_cons, Finset.mem_toList, List.not_mem_nil, or_false]
   rcases hAll u with rfl | rfl | rfl | huN
   · exact Or.inl (Or.inl (Or.inl rfl))
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr rfl)
   · by_cases hu0 : u ∈ nw0
     · exact Or.inl (Or.inl (Or.inr hu0))
     · exact Or.inl (Or.inr (mem_sdiff.mpr ⟨huN, hu0⟩))
 have hlen : verts.length = n := by
   have h1 := List.toFinset_card_of_nodup hnd
   rw [htoFin, card_univ, Fintype.card_fin] at h1
   exact h1.symm
 have hlen7 : verts.length = 7 := by
   have hdiff : (N \ nw0).card = 4 - nw0.card := by
     rw [card_sdiff, inter_eq_left.mpr hnw0_sub, hNcard]
   simp only [verts, List.length_append, List.length_cons, List.length_nil,
     Finset.length_toList, hdiff]; omega
 obtain rfl : n = 7 := by omega
 have hs0_ne4 : nw0.card ≠ 4 := by
   intro hs04
   have hnot01 : ¬ G.Adj w0 w1 := by intro h; rw [if_pos h] at hd0_eq; omega
   have hd0_4 : G.degree w0 = 4 := by rw [if_neg hnot01] at hd0_eq; omega
   have hd1_4 : G.degree w1 = 4 := by omega
   have hs1_4 : nw1.card = 4 := by rw [if_neg hnot01] at hd1_eq; omega
   have hnw0_eq : nw0 = N := eq_of_subset_of_card_le hnw0_sub (by omega)
   have hnw1_eq : nw1 = N := eq_of_subset_of_card_le hnw1_sub (by omega)
   have hdegN : ∀ x ∈ N, 3 ≤ G.degree x := by
     intro x hxN
     have hsub : ({v, w0, w1} : Finset (Fin 7)) ⊆ G.neighborFinset x := by
       intro z hz; simp only [mem_insert, mem_singleton] at hz
       rw [mem_neighborFinset]
       rcases hz with rfl | rfl | rfl
       · exact ((mem_neighborFinset G _ _).mp hxN).symm
       · have hx0 : x ∈ nw0 := hnw0_eq ▸ hxN
         exact ((mem_neighborFinset G _ _).mp (mem_inter.mp hx0).1).symm
       · have hx1 : x ∈ nw1 := hnw1_eq ▸ hxN
         exact ((mem_neighborFinset G _ _).mp (mem_inter.mp hx1).1).symm
     have h3 : ({v, w0, w1} : Finset (Fin 7)).card = 3 := by
       rw [card_insert_of_notMem (by simp [hw0v.symm, hw1v.symm]),
         card_insert_of_notMem (by simp [hw01]), card_singleton]
     rw [← G.card_neighborFinset_eq_degree x, ← h3]
     exact card_le_card hsub
   have hsum_ge : 24 ≤ ∑ u : Fin 7, G.degree u := by
     have huniv : (Finset.univ : Finset (Fin 7)) = insert v (insert w0 (insert w1 N)) := by
       ext u; simp only [mem_univ, mem_insert, true_iff]; exact hAll u
     rw [huniv, sum_insert (by simp [N, hw0v.symm, hw1v.symm, hvN]),
       sum_insert (by simp [N, hw01, hw0N]), sum_insert (show w1 ∉ N from hw1N), hD, hd0_4, hd1_4]
     have hNsum : 12 ≤ ∑ x ∈ N, G.degree x := by
       calc 12 = ∑ _x ∈ N, 3 := by simp [hNcard]
         _ ≤ ∑ x ∈ N, G.degree x := sum_le_sum hdegN
     omega
   have htwice := G.sum_degrees_eq_twice_card_edges
   have hk_ge8 : 8 ≤ k := by omega
   obtain ⟨x, hxN, hxcond⟩ := hNot21
   have hdx3 := hdegN x hxN
   have hprod : 6 ≤ (G.degree x - 1) * G.degree x := by
     have : 2 * 3 ≤ (G.degree x - 1) * G.degree x := Nat.mul_le_mul (by omega) hdx3
     omega
   rw [hd0_4] at hxcond; omega
 let e := equivOfList verts hlen hnd
 let H := G.comap e
 let φ : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
 have hHcard : H.edgeFinset.card = G.edgeFinset.card := φ.card_edgeFinset_eq
 have hHmax : ∀ u : Fin 7, H.degree u ≤ 4 := fun u => by
   rw [comap_degree_eq G e u, ← hD]; exact hMax (e u)
 have hveq : verts = v :: ((nw0.toList ++ (N \ nw0).toList) ++ [w0, w1]) := by simp [verts]
 have hLlen1 : nw0.toList.length = nw0.card := Finset.length_toList nw0
 have hLlen2 : (N \ nw0).toList.length = 4 - nw0.card := by
   rw [Finset.length_toList, card_sdiff, inter_eq_left.mpr hnw0_sub, hNcard]
 have hLlen12 : (nw0.toList ++ (N \ nw0).toList).length = 4 := by
   rw [List.length_append, hLlen1, hLlen2]; omega
 have he0 : e ⟨0, by omega⟩ = v := rfl
 have he5 : e ⟨5, by omega⟩ = w0 := by
   change verts[5]'(by omega) = w0
   rw [getElem_congr_list hveq 5 (by omega), getElem_cons_pos _ _ 5 (by omega),
     List.getElem_append_right (by omega)]
   have hidx : 5 - 1 - (nw0.toList ++ (N \ nw0).toList).length = 0 := by omega
   simp only [hidx]; rfl
 have he6 : e ⟨6, by omega⟩ = w1 := by
   change verts[6]'(by omega) = w1
   rw [getElem_congr_list hveq 6 (by omega), getElem_cons_pos _ _ 6 (by omega),
     List.getElem_append_right (by omega)]
   have hidx : 6 - 1 - (nw0.toList ++ (N \ nw0).toList).length = 1 := by omega
   simp only [hidx]; rfl
 have he_mem_nw0 : ∀ i : Fin 7, 1 ≤ i.1 → i.1 ≤ nw0.card → e i ∈ nw0 := by
   intro i hi1 hi2
   change verts[i.1]'(by omega) ∈ nw0
   rw [getElem_congr_list hveq i.1 (by omega), getElem_cons_pos _ _ i.1 hi1,
     List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
   exact Finset.mem_toList.mp (List.getElem_mem _)
 have he_mem_rest : ∀ i : Fin 7, nw0.card < i.1 → i.1 ≤ 4 → e i ∈ N \ nw0 := by
   intro i hi1 hi2
   change verts[i.1]'(by omega) ∈ N \ nw0
   rw [getElem_congr_list hveq i.1 (by omega), getElem_cons_pos _ _ i.1 (by omega),
     List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
   exact Finset.mem_toList.mp (List.getElem_mem _)
 have hStar : ∀ x : Fin 7, H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ 4 := by
   intro x
   change G.Adj (e ⟨0, by omega⟩) (e x) ↔ 1 ≤ x.1 ∧ x.1 ≤ 4
   rw [he0, ← mem_neighborFinset]
   constructor
   · intro hxN
     by_cases hx0 : x.1 = 0
     · have : e x = v := by rw [← he0]; congr 1; exact Fin.ext hx0
       rw [this] at hxN; exact absurd hxN hvN
     · by_cases hx4 : x.1 ≤ 4
       · exact ⟨by omega, hx4⟩
       · by_cases hx5 : x.1 = 5
         · have : e x = w0 := by rw [← he5]; congr 1; exact Fin.ext hx5
           rw [this] at hxN; exact absurd hxN hw0N
         · have : e x = w1 := by rw [← he6]; congr 1; apply Fin.ext; dsimp; omega
           rw [this] at hxN; exact absurd hxN hw1N
   · rintro ⟨hx1, hx4⟩
     by_cases hle : x.1 ≤ nw0.card
     · exact hnw0_sub (he_mem_nw0 x hx1 hle)
     · exact (mem_sdiff.mp (he_mem_rest x (by omega) hx4)).1
 have hHd5 : 3 ≤ H.degree ⟨5, by omega⟩ := by rw [comap_degree_eq G e, he5]; exact hd0
 have hHd56 : H.degree ⟨5, by omega⟩ ≤ H.degree ⟨6, by omega⟩ := by
   rw [comap_degree_eq G e, comap_degree_eq G e, he5, he6]; exact hd01
 have hHnot21 : ∃ x : Fin 7, 1 ≤ x.1 ∧ x.1 ≤ 4 ∧
     2 * k + (H.degree x - 1) * H.degree x ≤ H.degree ⟨5, by omega⟩ * (H.degree ⟨5, by omega⟩ + 1) := by
   obtain ⟨x, hxN, hxcond⟩ := hNot21
   let ix := e.symm x
   have hix_eq : e ix = x := e.apply_symm_apply x
   have hix_star : 1 ≤ ix.1 ∧ ix.1 ≤ 4 := (hStar ix).mp (by
     change G.Adj (e ⟨0, by omega⟩) (e ix); rw [he0, hix_eq]; exact (mem_neighborFinset G v x).mp hxN)
   refine ⟨ix, hix_star.1, hix_star.2, ?_⟩
   rw [comap_degree_eq G e ix, comap_degree_eq G e ⟨5, by omega⟩, hix_eq, he5]
   exact hxcond
 have hAdj5_iff : ∀ u : Fin 7, 1 ≤ u.1 → u.1 ≤ 4 → (H.Adj u ⟨5, by omega⟩ ↔ u.1 ≤ nw0.card) := by
   intro u hu1 hu4
   change G.Adj (e u) (e ⟨5, by omega⟩) ↔ u.1 ≤ nw0.card
   rw [he5]
   constructor
   · intro hadj
     by_contra hgt
     have hmem := he_mem_rest u (by omega) hu4
     exact (mem_sdiff.mp hmem).2 (mem_inter.mpr ⟨(mem_neighborFinset G w0 (e u)).mpr hadj.symm,
       (mem_sdiff.mp hmem).1⟩)
   · intro hle
     exact ((mem_neighborFinset G w0 (e u)).mp (mem_inter.mp (he_mem_nw0 u hu1 hle)).1).symm
 have hpairs_cov : ∀ u z : Fin 7, 1 ≤ u.1 → u.1 < z.1 → u.1 ≠ 5 → z.1 ≠ 5 → (u, z) ∈ pairsD4 := by
   decide
 apply antimagic_of_iso φ
 rcases (show nw0.card = 2 ∨ nw0.card = 3 by split_ifs at hd0_eq <;> omega) with hs02 | hs03
 · have h01 : G.Adj w0 w1 := by by_contra h; rw [if_neg h] at hd0_eq; omega
   have hFix : ∀ p ∈ fixedD4s2, H.Adj p.1 p.2 := by
     intro p hp
     simp only [fixedD4s2, List.mem_cons, List.not_mem_nil, or_false] at hp
     rcases hp with rfl | rfl | rfl
     · exact (hAdj5_iff ⟨1, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
     · exact (hAdj5_iff ⟨2, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
     · change G.Adj (e ⟨5, by decide⟩) (e ⟨6, by decide⟩); rw [he5, he6]; exact h01
   have hCov : ∀ u z : Fin 7, 1 ≤ u.1 → u.1 < z.1 → H.Adj u z →
       (u, z) ∈ fixedD4s2 ∨ (u, z) ∈ pairsD4 := by
     intro u z hu1 huz hadj
     by_cases hz5 : z.1 = 5
     · have hz_eq : z = ⟨5, by decide⟩ := Fin.ext hz5; subst hz_eq
       have hle := (hAdj5_iff u hu1 (by omega)).mp hadj
       left
       have hu12 : u = ⟨1, by decide⟩ ∨ u = ⟨2, by decide⟩ := by
         rcases (show u.1 = 1 ∨ u.1 = 2 by omega) with h | h
         · exact Or.inl (Fin.ext h)
         · exact Or.inr (Fin.ext h)
       rcases hu12 with rfl | rfl <;> simp [fixedD4s2]
     · by_cases hu5 : u.1 = 5
       · have hu_eq : u = ⟨5, by decide⟩ := Fin.ext hu5
         have hz_eq : z = ⟨6, by decide⟩ := by apply Fin.ext; dsimp; omega
         subst hu_eq; subst hz_eq; left; simp [fixedD4s2]
       · exact Or.inr (hpairs_cov u z hu1 huz hu5 hz5)
   exact antimagic_of_d4_fixed fixedD4s2 [(6, 4), (0, 2)] (by decide) (by decide) r2_d4_s2_ok
     H hStar hFix hCov hHmax hHd5 hHd56 k (by omega) hHnot21
 · by_cases h01 : G.Adj w0 w1
   · have hFix : ∀ p ∈ fixedD4s31, H.Adj p.1 p.2 := by
       intro p hp
       simp only [fixedD4s31, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl | rfl | rfl
       · exact (hAdj5_iff ⟨1, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
       · exact (hAdj5_iff ⟨2, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
       · exact (hAdj5_iff ⟨3, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
       · change G.Adj (e ⟨5, by decide⟩) (e ⟨6, by decide⟩); rw [he5, he6]; exact h01
     have hCov : ∀ u z : Fin 7, 1 ≤ u.1 → u.1 < z.1 → H.Adj u z →
         (u, z) ∈ fixedD4s31 ∨ (u, z) ∈ pairsD4 := by
       intro u z hu1 huz hadj
       by_cases hz5 : z.1 = 5
       · have hz_eq : z = ⟨5, by decide⟩ := Fin.ext hz5; subst hz_eq
         have hle := (hAdj5_iff u hu1 (by omega)).mp hadj
         left
         rcases (show u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 by omega) with h | h | h
         · rw [show u = ⟨1, by decide⟩ from Fin.ext h]; simp [fixedD4s31]
         · rw [show u = ⟨2, by decide⟩ from Fin.ext h]; simp [fixedD4s31]
         · rw [show u = ⟨3, by decide⟩ from Fin.ext h]; simp [fixedD4s31]
       · by_cases hu5 : u.1 = 5
         · have hu_eq : u = ⟨5, by decide⟩ := Fin.ext hu5
           have hz_eq : z = ⟨6, by decide⟩ := by apply Fin.ext; dsimp; omega
           subst hu_eq; subst hz_eq; left; simp [fixedD4s31]
         · exact Or.inr (hpairs_cov u z hu1 huz hu5 hz5)
     exact antimagic_of_d4_fixed fixedD4s31 [(10, 1)] (by decide) (by decide) r2_d4_s31_ok
       H hStar hFix hCov hHmax hHd5 hHd56 k (by omega) hHnot21
   · have hFix : ∀ p ∈ fixedD4s30, H.Adj p.1 p.2 := by
       intro p hp
       simp only [fixedD4s30, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl | rfl
       · exact (hAdj5_iff ⟨1, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
       · exact (hAdj5_iff ⟨2, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
       · exact (hAdj5_iff ⟨3, by decide⟩ (by decide) (by decide)).mpr (by dsimp; omega)
     have hCov : ∀ u z : Fin 7, 1 ≤ u.1 → u.1 < z.1 → H.Adj u z →
         (u, z) ∈ fixedD4s30 ∨ (u, z) ∈ pairsD4 := by
       intro u z hu1 huz hadj
       by_cases hz5 : z.1 = 5
       · have hz_eq : z = ⟨5, by decide⟩ := Fin.ext hz5; subst hz_eq
         have hle := (hAdj5_iff u hu1 (by omega)).mp hadj
         left
         rcases (show u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 by omega) with h | h | h
         · rw [show u = ⟨1, by decide⟩ from Fin.ext h]; simp [fixedD4s30]
         · rw [show u = ⟨2, by decide⟩ from Fin.ext h]; simp [fixedD4s30]
         · rw [show u = ⟨3, by decide⟩ from Fin.ext h]; simp [fixedD4s30]
       · by_cases hu5 : u.1 = 5
         · have hu_eq : u = ⟨5, by decide⟩ := Fin.ext hu5
           have hz_eq : z = ⟨6, by decide⟩ := by apply Fin.ext; dsimp; omega
           subst hu_eq; subst hz_eq
           change G.Adj (e ⟨5, by decide⟩) (e ⟨6, by decide⟩) at hadj
           rw [he5, he6] at hadj; exact absurd hadj h01
         · exact Or.inr (hpairs_cov u z hu1 huz hu5 hz5)
     exact antimagic_of_d4_fixed fixedD4s30 [(0, 0)] (by decide) (by decide) r2_d4_s30_ok
       H hStar hFix hCov hHmax hHd5 hHd56 k (by omega) hHnot21
lemma antimagic_of_r2_case26_core (D : ℕ) (hD_lo : 5 ≤ D) (hD_hi : D ≤ 9)
   (H : SimpleGraph (Fin (D + 3))) [DecidableRel H.Adj]
   (c : Fin 3) (qe : Option (Fin 6 × Fin 6)) (hqe_ok : validCase26 D qe = true)
   (hStar : ∀ x : Fin (D + 3), H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ D)
   (h01 : H.Adj ⟨D + 1, by omega⟩ ⟨D + 2, by omega⟩)
   (hw0 : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (H.Adj i ⟨D + 1, by omega⟩ ↔ i.1 = 1 ∨ i.1 = 2))
   (hw1 : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (H.Adj i ⟨D + 2, by omega⟩ ↔ match c.1 with
       | 0 => i.1 = 1 ∨ i.1 = 2
       | 1 => i.1 = 1 ∨ i.1 = 3
       | _ => i.1 = 3 ∨ i.1 = 4))
   (hN_adj : ∀ u z : Fin (D + 3), 1 ≤ u.1 → u.1 < z.1 → z.1 ≤ D →
     (H.Adj u z ↔ match qe with
       | none => False
       | some (a, b) => a.1 < b.1 ∧ b.1 < D ∧ u.1 = a.1 + 1 ∧ z.1 = b.1 + 1)) :
   Antimagic H := by
 have hFix : ∀ p ∈ case26Out D hD_lo c qe, H.Adj p.1 p.2 ∧ 1 ≤ p.1.1 ∧ p.1.1 < p.2.1 := by
   intro p hp
   simp only [case26Out, List.mem_append] at hp
   rcases hp with (h1 | h2) | h3
   · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
     rcases h1 with rfl | rfl | rfl
     · exact ⟨h01, by dsimp; omega, by dsimp; omega⟩
     · exact ⟨(hw0 ⟨1, by omega⟩ (show 1 ≤ 1 by omega) (show 1 ≤ D by omega)).mpr (Or.inl rfl),
         show 1 ≤ 1 by omega, show 1 < D + 1 by omega⟩
     · exact ⟨(hw0 ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (Or.inr rfl),
         by dsimp; omega, by dsimp; omega⟩
   · rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by omega) with hc0 | hc1 | hc2
     · rw [hc0] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
       rcases h2 with rfl | rfl
       · exact ⟨(hw1 ⟨1, by omega⟩ (show 1 ≤ 1 by omega) (show 1 ≤ D by omega)).mpr (by rw [hc0]; exact Or.inl rfl),
           show 1 ≤ 1 by omega, show 1 < D + 2 by omega⟩
       · exact ⟨(hw1 ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (by rw [hc0]; exact Or.inr rfl),
           by dsimp; omega, by dsimp; omega⟩
     · rw [hc1] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
       rcases h2 with rfl | rfl
       · exact ⟨(hw1 ⟨1, by omega⟩ (show 1 ≤ 1 by omega) (show 1 ≤ D by omega)).mpr (by rw [hc1]; exact Or.inl rfl),
           show 1 ≤ 1 by omega, show 1 < D + 2 by omega⟩
       · exact ⟨(hw1 ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (by rw [hc1]; exact Or.inr rfl),
           by dsimp; omega, by dsimp; omega⟩
     · rw [hc2] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
       rcases h2 with rfl | rfl
       · exact ⟨(hw1 ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (by rw [hc2]; exact Or.inl rfl),
           by dsimp; omega, by dsimp; omega⟩
       · exact ⟨(hw1 ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (by rw [hc2]; exact Or.inr rfl),
           by dsimp; omega, by dsimp; omega⟩
   · cases hqe : qe with
     | none => rw [hqe] at h3; simp at h3
     | some ab =>
       rcases ab with ⟨a, b⟩
       rw [hqe] at h3; dsimp only at h3
       split_ifs at h3 with hcond
       · rw [List.mem_singleton] at h3; subst h3
         refine ⟨(hN_adj _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).mpr ?_,
           by dsimp; omega, by dsimp; omega⟩
         rw [hqe]; exact ⟨hcond.1, hcond.2, rfl, rfl⟩
       · simp at h3
 have hG := graph_eq_listGraph (n := D + 3) (D := D) (by omega) H (case26Out D hD_lo c qe) []
   hStar
   (fun p hp => (hFix p hp).1)
   (fun p hp => (hFix p (by simpa using hp)).2)
   (fun u z hu1 huz hadj => by
     left
     simp only [case26Out, List.mem_append]
     by_cases hzD : z.1 ≤ D
     · right
       have hN := (hN_adj u z hu1 huz hzD).mp hadj
       cases hqe : qe with
       | none => rw [hqe] at hN; exact hN.elim
       | some ab =>
         rcases ab with ⟨a, b⟩
         rw [hqe] at hN
         have hcond : a.1 < b.1 ∧ b.1 < D := ⟨hN.1, hN.2.1⟩
         simp only [hcond, and_self, dite_true, List.mem_singleton]
         exact Prod.ext (by apply Fin.ext; dsimp; omega) (by apply Fin.ext; dsimp; omega)
     · left
       by_cases hz1 : z.1 = D + 1
       · left
         have hz_eq : z = ⟨D + 1, by omega⟩ := Fin.ext hz1
         rw [hz_eq] at hadj ⊢
         rcases (hw0 u hu1 (by omega)).mp hadj with hu1' | hu2'
         · rw [show u = ⟨1, by omega⟩ from Fin.ext hu1']; simp
         · rw [show u = ⟨2, by omega⟩ from Fin.ext hu2']; simp
       · have hz_eq : z = ⟨D + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
         by_cases huw0 : u.1 = D + 1
         · left; rw [hz_eq, show u = ⟨D + 1, by omega⟩ from Fin.ext huw0]; simp
         · right
           rw [hz_eq] at hadj ⊢
           have hnw := (hw1 u hu1 (by omega)).mp hadj
           rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by omega) with hc0 | hc1 | hc2
           · rw [hc0] at hnw ⊢
             rcases hnw with h | h
             · rw [show u = ⟨1, by omega⟩ from Fin.ext h]; simp
             · rw [show u = ⟨2, by omega⟩ from Fin.ext h]; simp
           · rw [hc1] at hnw ⊢
             rcases hnw with h | h
             · rw [show u = ⟨1, by omega⟩ from Fin.ext h]; simp
             · rw [show u = ⟨3, by omega⟩ from Fin.ext h]; simp
           · rw [hc2] at hnw ⊢
             rcases hnw with h | h
             · rw [show u = ⟨3, by omega⟩ from Fin.ext h]; simp
             · rw [show u = ⟨4, by omega⟩ from Fin.ext h]; simp)
 have hH_eq : H = listGraph (starEdges (D + 3) D (by omega) ++ case26Out D hD_lo c qe) := by
   simpa [maskEdges] using hG
 rw [hH_eq]
 rcases (show D = 5 ∨ D = 6 ∨ D = 7 ∨ D = 8 ∨ D = 9 by omega) with rfl | rfl | rfl | rfl | rfl
 · exact antimagic_of_checkCands 8 5 (by omega) [(9, 5), (4, 0)] _ (case26_d5_ok c qe hqe_ok)
 · exact antimagic_of_checkCands 9 6 (by omega) [(4, 4), (4, 6)] _ (case26_d6_ok c qe hqe_ok)
 · exact antimagic_of_checkCands 10 7 (by omega) [(4, 5), (4, 2)] _ (case26_d7_ok c qe hqe_ok)
 · exact antimagic_of_checkCands 11 8 (by omega) [(11, 6), (5, 7)] _ (case26_d8_ok c qe hqe_ok)
 · exact antimagic_of_checkCands 12 9 (by omega) [(8, 7), (4, 0)] _ (case26_d9_ok c qe hqe_ok)
lemma case26_extract_EN {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw01_adj : G.Adj w0 w1)
   (hs0 : (G.neighborFinset w0 ∩ G.neighborFinset v).card = 2)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 2)
   (k : ℕ) (hk : k + G.degree v = G.edgeFinset.card) (hk_le : k ≤ 6) :
   let N := G.neighborFinset v
   let E_N := G.edgeFinset.filter (fun e => v ∉ e ∧ w0 ∉ e ∧ w1 ∉ e)
   ∃ S_extra : Finset (Fin n), S_extra ⊆ N ∧ S_extra.card ≤ 2 ∧
     (E_N = ∅ ∧ S_extra = ∅ ∨
       ∃ a b : Fin n, a ∈ N ∧ b ∈ N ∧ a ≠ b ∧ G.Adj a b ∧ E_N = {s(a, b)} ∧ S_extra = {a, b}) := by
 intro N E_N
 have hvN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hnw0_sub : nw0 ⊆ N := inter_subset_right
 have hnw1_sub : nw1 ⊆ N := inter_subset_right
 have hEN_card : E_N.card ≤ 1 := by
   let E_v := G.incidenceFinset v
   let E_0 := nw0.image (fun x => s(w0, x))
   let E_1 := nw1.image (fun x => s(w1, x))
   let E_01 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
   have hsub : E_v ∪ (E_01 ∪ (E_0 ∪ (E_1 ∪ E_N))) ⊆ G.edgeFinset := by
     intro e he
     simp only [mem_union, E_v, E_01, E_0, E_1, E_N, mem_incidenceFinset,
       mem_singleton, mem_image, mem_filter, mem_edgeFinset] at he ⊢
     rcases he with he | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨he, _⟩
     · exact he.1
     · exact hw01_adj
     · exact (mem_neighborFinset G w0 x).mp (mem_inter.mp hx).1
     · exact (mem_neighborFinset G w1 x).mp (mem_inter.mp hx).1
     · exact he
   have hE0_card : E_0.card = 2 := by
     rw [card_image_of_injOn, hs0]
     intro a _ b _ h; rw [Sym2.eq_iff] at h
     rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
     · exact h
     · exact h2.trans h1
   have hE1_card : E_1.card = 2 := by
     rw [card_image_of_injOn, hs1]
     intro a _ b _ h; rw [Sym2.eq_iff] at h
     rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
     · exact h
     · exact h2.trans h1
   have hd_1N : Disjoint E_1 E_N := Finset.disjoint_left.mpr (by
     intro e h1 hN; simp only [E_1, mem_image] at h1; obtain ⟨x, _, rfl⟩ := h1
     exact (mem_filter.mp hN).2.2.2 (Sym2.mem_mk_left w1 x))
   have hd_0_1N : Disjoint E_0 (E_1 ∪ E_N) := Finset.disjoint_left.mpr (by
     intro e h0 h1N; simp only [E_0, mem_image] at h0; obtain ⟨x, hx, rfl⟩ := h0
     rcases mem_union.mp h1N with h1 | hN
     · simp only [E_1, mem_image] at h1; obtain ⟨y, hy, heq⟩ := h1
       rw [Sym2.eq_iff] at heq
       rcases heq with ⟨h, _⟩ | ⟨_, h⟩
       · exact hw01 h.symm
       · exact hw0N (h ▸ hnw1_sub hy)
     · exact (mem_filter.mp hN).2.2.1 (Sym2.mem_mk_left w0 x))
   have hd_01_rest : Disjoint E_01 (E_0 ∪ (E_1 ∪ E_N)) := Finset.disjoint_left.mpr (by
     intro e h01 hr; simp only [E_01, mem_singleton] at h01; subst h01
     rcases mem_union.mp hr with h0 | h1N
     · simp only [E_0, mem_image] at h0; obtain ⟨x, hx, heq⟩ := h0
       rw [Sym2.eq_iff] at heq
       rcases heq with ⟨_, h⟩ | ⟨h, _⟩
       · exact hw1N (h ▸ hnw0_sub hx)
       · exact hw01 h
     · rcases mem_union.mp h1N with h1 | hN
       · simp only [E_1, mem_image] at h1; obtain ⟨x, hx, heq⟩ := h1
         rw [Sym2.eq_iff] at heq
         rcases heq with ⟨h, _⟩ | ⟨_, h⟩
         · exact hw01 h.symm
         · exact hw0N (h ▸ hnw1_sub hx)
       · exact (mem_filter.mp hN).2.2.1 (Sym2.mem_mk_left w0 w1))
   have hd_v_rest : Disjoint E_v (E_01 ∪ (E_0 ∪ (E_1 ∪ E_N))) := Finset.disjoint_left.mpr (by
     intro e hv' hr
     have hv_mem : v ∈ e := ((mem_incidenceFinset G v e).mp hv').2
     rcases mem_union.mp hr with h01 | hr1
     · simp only [E_01, mem_singleton] at h01; subst h01
       rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
       · exact hw0v rfl
       · exact hw1v rfl
     · rcases mem_union.mp hr1 with h0 | hr2
       · simp only [E_0, mem_image] at h0; obtain ⟨x, hx, rfl⟩ := h0
         rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
         · exact hw0v rfl
         · exact hvN (hnw0_sub hx)
       · rcases mem_union.mp hr2 with h1 | hN
         · simp only [E_1, mem_image] at h1; obtain ⟨x, hx, rfl⟩ := h1
           rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
           · exact hw1v rfl
           · exact hvN (hnw1_sub hx)
         · exact (mem_filter.mp hN).2.1 hv_mem)
   have hcard_le := card_le_card hsub
   rw [card_union_of_disjoint hd_v_rest, card_union_of_disjoint hd_01_rest,
     card_union_of_disjoint hd_0_1N, card_union_of_disjoint hd_1N,
     card_incidenceFinset_eq_degree, card_singleton, hE0_card, hE1_card] at hcard_le
   omega
 by_cases hE0 : E_N = ∅
 · exact ⟨∅, empty_subset N, by simp, Or.inl ⟨hE0, rfl⟩⟩
 · have hc1 : E_N.card = 1 := by
     have hpos : 0 < E_N.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hE0)
     omega
   obtain ⟨e0, he0⟩ := card_eq_one.mp hc1
   induction e0 using Sym2.ind with
   | _ a b =>
     have hmem : s(a, b) ∈ E_N := by rw [he0]; simp
     have hflt := mem_filter.mp hmem
     have hadj : G.Adj a b := by simpa [mem_edgeFinset] using hflt.1
     have hab : a ≠ b := G.ne_of_adj hadj
     have haN : a ∈ N := by
       rcases hAll a with rfl | rfl | rfl | ha
       · exact absurd (Sym2.mem_mk_left a b) hflt.2.1
       · exact absurd (Sym2.mem_mk_left a b) hflt.2.2.1
       · exact absurd (Sym2.mem_mk_left a b) hflt.2.2.2
       · exact ha
     have hbN : b ∈ N := by
       rcases hAll b with rfl | rfl | rfl | hb
       · exact absurd (Sym2.mem_mk_right a b) hflt.2.1
       · exact absurd (Sym2.mem_mk_right a b) hflt.2.2.1
       · exact absurd (Sym2.mem_mk_right a b) hflt.2.2.2
       · exact hb
     refine ⟨{a, b}, ?_, ?_, Or.inr ⟨a, b, haN, hbN, hab, hadj, he0, rfl⟩⟩
     · intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl <;> assumption
     · exact card_le_two
lemma antimagic_of_r2_case26_d59 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hD_lo : 5 ≤ G.degree v) (hD_hi : G.degree v ≤ 9)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw01_adj : G.Adj w0 w1) (hd0 : G.degree w0 = 3) (hd1 : G.degree w1 = 3)
   (k : ℕ) (hk : k + G.degree v = G.edgeFinset.card) (hk_le : k ≤ 6) :
   Antimagic G := by
 let D := G.degree v
 let N := G.neighborFinset v
 have hNcard : N.card = D := G.card_neighborFinset_eq_degree v
 have hvN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hnw0_sub : nw0 ⊆ N := inter_subset_right
 have hnw1_sub : nw1 ⊆ N := inter_subset_right
 have hnw0_eq : G.neighborFinset w0 = insert w1 nw0 := by
   ext z; simp only [mem_neighborFinset, mem_insert, nw0, mem_inter]
   constructor
   · intro hadj
     rcases hAll z with rfl | rfl | rfl | hzN
     · exact absurd hadj.symm (fun h => hw0N ((mem_neighborFinset G _ _).mpr h))
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact Or.inl rfl
     · exact Or.inr ⟨hadj, hzN⟩
   · rintro (rfl | ⟨hadj, _⟩)
     · exact hw01_adj
     · exact hadj
 have hnw1_eq : G.neighborFinset w1 = insert w0 nw1 := by
   ext z; simp only [mem_neighborFinset, mem_insert, nw1, mem_inter]
   constructor
   · intro hadj
     rcases hAll z with rfl | rfl | rfl | hzN
     · exact absurd hadj.symm (fun h => hw1N ((mem_neighborFinset G _ _).mpr h))
     · exact Or.inl rfl
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact Or.inr ⟨hadj, hzN⟩
   · rintro (rfl | ⟨hadj, _⟩)
     · exact hw01_adj.symm
     · exact hadj
 have hs0 : nw0.card = 2 := by
   have h1 : (G.neighborFinset w0).card = G.degree w0 := G.card_neighborFinset_eq_degree w0
   rw [hnw0_eq, card_insert_of_notMem (fun h => hw1N (mem_inter.mp h).2), hd0] at h1
   exact Nat.succ_injective h1
 have hs1 : nw1.card = 2 := by
   have h1 : (G.neighborFinset w1).card = G.degree w1 := G.card_neighborFinset_eq_degree w1
   rw [hnw1_eq, card_insert_of_notMem (fun h => hw0N (mem_inter.mp h).2), hd1] at h1
   exact Nat.succ_injective h1
 let E_N := G.edgeFinset.filter (fun e => v ∉ e ∧ w0 ∉ e ∧ w1 ∉ e)
 obtain ⟨S_extra, hSe_sub, hSe_card, hSe_spec⟩ :=
   case26_extract_EN G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hw01_adj hs0 hs1 k hk hk_le
 change E_N = ∅ ∧ S_extra = ∅ ∨
   ∃ a b : Fin n, a ∈ N ∧ b ∈ N ∧ a ≠ b ∧ G.Adj a b ∧ E_N = {s(a, b)} ∧ S_extra = {a, b} at hSe_spec
 let U := nw0 ∪ nw1
 have hU_sub : U ⊆ N := union_subset hnw0_sub hnw1_sub
 let B := S_extra \ U
 have hB_sub : B ⊆ N \ U := sdiff_subset_sdiff hSe_sub (Subset.refl U)
 have hB_card : B.card ≤ 2 := (card_le_card sdiff_subset).trans hSe_card
 let A1 := nw0 ∩ nw1
 let A2 := nw0 \ nw1
 let A3 := nw1 \ nw0
 let A5 := (N \ U) \ B
 let L_N : List (Fin n) := A1.toList ++ A2.toList ++ A3.toList ++ B.toList ++ A5.toList
 have hLN_nd : L_N.Nodup := by
   have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr (fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)
   have hd12_3 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr (fun x h12 h3 => by
     have hx0 : x ∈ nw0 := by
       rcases mem_union.mp h12 with h1 | h2
       · exact (mem_inter.mp h1).1
       · exact (mem_sdiff.mp h2).1
     exact (mem_sdiff.mp h3).2 hx0)
   have hU_eq : A1 ∪ A2 ∪ A3 = U := by
     ext x; simp only [A1, A2, A3, U, mem_union, mem_inter, mem_sdiff]; tauto
   have hdU_B : Disjoint U B := disjoint_sdiff
   have hdUB_5 : Disjoint (U ∪ B) A5 := Finset.disjoint_left.mpr (fun x hUB h5 => by
     have h5' := mem_sdiff.mp h5
     rcases mem_union.mp hUB with hU | hB
     · exact (mem_sdiff.mp h5'.1).2 hU
     · exact h5'.2 hB)
   have h12 : (A1.toList ++ A2.toList).Nodup :=
     List.nodup_append.mpr ⟨A1.nodup_toList, A2.nodup_toList, fun x h1 y h2 hxy => by
       subst hxy; exact Finset.disjoint_left.mp hd12 (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2)⟩
   have h123 : (A1.toList ++ A2.toList ++ A3.toList).Nodup :=
     List.nodup_append.mpr ⟨h12, A3.nodup_toList, fun x h12' y h3 hxy => by
       subst hxy
       have hx12 : x ∈ A1 ∪ A2 := by
         rcases List.mem_append.mp h12' with h1 | h2
         · exact mem_union_left _ (Finset.mem_toList.mp h1)
         · exact mem_union_right _ (Finset.mem_toList.mp h2)
       exact Finset.disjoint_left.mp hd12_3 hx12 (Finset.mem_toList.mp h3)⟩
   have h123B : (A1.toList ++ A2.toList ++ A3.toList ++ B.toList).Nodup :=
     List.nodup_append.mpr ⟨h123, B.nodup_toList, fun x h123' y hB hxy => by
       subst hxy
       have hxU : x ∈ U := by
         rw [← hU_eq]
         rcases List.mem_append.mp h123' with h12' | h3
         · rcases List.mem_append.mp h12' with h1 | h2
           · exact mem_union_left _ (mem_union_left _ (Finset.mem_toList.mp h1))
           · exact mem_union_left _ (mem_union_right _ (Finset.mem_toList.mp h2))
         · exact mem_union_right _ (Finset.mem_toList.mp h3)
       exact Finset.disjoint_left.mp hdU_B hxU (Finset.mem_toList.mp hB)⟩
   refine List.nodup_append.mpr ⟨h123B, A5.nodup_toList, fun x h123B' y h5 hxy => ?_⟩
   subst hxy
   have hxUB : x ∈ U ∪ B := by
     rcases List.mem_append.mp h123B' with h123' | hB
     · apply mem_union_left
       rw [← hU_eq]
       rcases List.mem_append.mp h123' with h12' | h3
       · rcases List.mem_append.mp h12' with h1 | h2
         · exact mem_union_left _ (mem_union_left _ (Finset.mem_toList.mp h1))
         · exact mem_union_left _ (mem_union_right _ (Finset.mem_toList.mp h2))
       · exact mem_union_right _ (Finset.mem_toList.mp h3)
     · exact mem_union_right _ (Finset.mem_toList.mp hB)
   exact Finset.disjoint_left.mp hdUB_5 hxUB (Finset.mem_toList.mp h5)
 have hLN_mem : ∀ x : Fin n, x ∈ L_N ↔ x ∈ N := by
   intro x
   simp only [L_N, List.mem_append, Finset.mem_toList, A1, A2, A3, B, A5, U,
     mem_inter, mem_sdiff, mem_union]
   constructor
   · rintro ((((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨⟨h1, _⟩, _⟩)
     · exact hnw0_sub h1
     · exact hnw0_sub h1
     · exact hnw1_sub h1
     · exact hSe_sub h1
     · exact h1
   · intro hxN
     by_cases h0 : x ∈ nw0
     · by_cases h1 : x ∈ nw1
       · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h0, h1⟩)))
       · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, h1⟩)))
     · by_cases h1 : x ∈ nw1
       · exact Or.inl (Or.inl (Or.inr ⟨h1, h0⟩))
       · by_cases hS : x ∈ S_extra
         · exact Or.inl (Or.inr ⟨hS, fun h => h.elim h0 h1⟩)
         · exact Or.inr ⟨⟨hxN, fun h => h.elim h0 h1⟩, fun h => hS h.1⟩
 have hLN_len : L_N.length = D := by
   have hto : L_N.toFinset = N := by ext x; simp [hLN_mem]
   have h1 := List.toFinset_card_of_nodup hLN_nd
   rw [hto, hNcard] at h1; exact h1.symm
 let verts : List (Fin n) := v :: L_N ++ [w0, w1]
 have hnd : verts.Nodup := by
   have h1 : (v :: L_N).Nodup := List.nodup_cons.mpr ⟨fun h => hvN ((hLN_mem v).mp h), hLN_nd⟩
   have h2 : ([w0, w1] : List (Fin n)).Nodup := by simp [hw01]
   refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
   intro x hx y hw hxy; subst hxy
   simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
   rcases List.mem_cons.mp hx with rfl | hxL
   · rcases hw with rfl | rfl
     · exact hw0v rfl
     · exact hw1v rfl
   · have hxN := (hLN_mem x).mp hxL
     rcases hw with rfl | rfl
     · exact hw0N hxN
     · exact hw1N hxN
 have htoFin : verts.toFinset = Finset.univ := by
   ext u; simp only [List.mem_toFinset, mem_univ, iff_true, verts, List.mem_append,
     List.mem_cons, List.not_mem_nil, or_false, hLN_mem]
   rcases hAll u with rfl | rfl | rfl | huN
   · exact Or.inl (Or.inl rfl)
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr rfl)
   · exact Or.inl (Or.inr huN)
 have hlen : verts.length = n := by
   have h1 := List.toFinset_card_of_nodup hnd
   rw [htoFin, card_univ, Fintype.card_fin] at h1; exact h1.symm
 have hn_eq : D + 3 = n := by
   have hlen' : verts.length = D + 3 := by
     simp only [verts, List.length_append, List.length_cons, List.length_nil, hLN_len]
   omega
 let e : Fin (D + 3) ≃ Fin n := (finCongr hn_eq).trans (equivOfList verts hlen hnd)
 let H : SimpleGraph (Fin (D + 3)) := G.comap e
 let φ : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
 have hveq : verts = v :: (L_N ++ [w0, w1]) := by simp [verts]
 have he0 : e ⟨0, by omega⟩ = v := rfl
 have he_w0 : e ⟨D + 1, by omega⟩ = w0 := by
   change verts[D + 1]'(by omega) = w0
   rw [getElem_congr_list hveq _ (by omega), getElem_cons_pos _ _ _ (by omega),
     List.getElem_append_right (by omega)]
   have hidx : D + 1 - 1 - L_N.length = 0 := by omega
   simp only [hidx]; rfl
 have he_w1 : e ⟨D + 2, by omega⟩ = w1 := by
   change verts[D + 2]'(by omega) = w1
   rw [getElem_congr_list hveq _ (by omega), getElem_cons_pos _ _ _ (by omega),
     List.getElem_append_right (by omega)]
   have hidx : D + 2 - 1 - L_N.length = 1 := by omega
   simp only [hidx]; rfl
 have he_LN : ∀ (i : Fin (D + 3)) (hi1 : 1 ≤ i.1) (hiD : i.1 ≤ D),
     e i = L_N[i.1 - 1]'(by omega) := by
   intro i hi1 hiD
   change verts[i.1]'(by omega) = L_N[i.1 - 1]'(by omega)
   rw [getElem_congr_list hveq i.1 (by omega), getElem_cons_pos _ _ i.1 hi1,
     List.getElem_append_left (by omega)]
 have hStar : ∀ x : Fin (D + 3), H.Adj ⟨0, by omega⟩ x ↔ 1 ≤ x.1 ∧ x.1 ≤ D := by
   intro x
   change G.Adj (e ⟨0, by omega⟩) (e x) ↔ 1 ≤ x.1 ∧ x.1 ≤ D
   rw [he0, ← mem_neighborFinset]
   constructor
   · intro hxN
     by_cases hx0 : x.1 = 0
     · have : e x = v := by rw [← he0]; congr 1; exact Fin.ext hx0
       rw [this] at hxN; exact absurd hxN hvN
     · by_cases hxD : x.1 ≤ D
       · exact ⟨by omega, hxD⟩
       · by_cases hxw0 : x.1 = D + 1
         · have : e x = w0 := by rw [← he_w0]; congr 1; exact Fin.ext hxw0
           rw [this] at hxN; exact absurd hxN hw0N
         · have : e x = w1 := by rw [← he_w1]; congr 1; apply Fin.ext; dsimp; omega
           rw [this] at hxN; exact absurd hxN hw1N
   · rintro ⟨hx1, hxD⟩
     rw [he_LN x hx1 hxD]; exact (hLN_mem _).mp (List.getElem_mem _)
 have hcA : A1.card + A2.card = 2 ∧ A1.card + A3.card = 2 := by
   have h1 : A1.card + A2.card = nw0.card := card_inter_add_card_sdiff nw0 nw1
   have h2 : A1.card + A3.card = nw1.card := by
     have := card_inter_add_card_sdiff nw1 nw0
     rw [inter_comm] at this; exact this
   omega
 have hc_le2 : A1.card ≤ 2 := by omega
 let c : Fin 3 := ⟨2 - A1.card, by omega⟩
 have hA1len : A1.toList.length = A1.card := Finset.length_toList A1
 have hA2len : A2.toList.length = 2 - A1.card := by rw [Finset.length_toList]; omega
 have hA3len : A3.toList.length = 2 - A1.card := by rw [Finset.length_toList]; omega
 have hBlen : B.toList.length = B.card := Finset.length_toList B
 have hA12_eq : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (e i ∈ nw0 ↔ i.1 = 1 ∨ i.1 = 2) := by
   intro i hi1 hiD
   rw [he_LN i hi1 hiD]
   have hLsplit : L_N = (A1.toList ++ A2.toList) ++ (A3.toList ++ B.toList ++ A5.toList) := by
     simp [L_N]
   have h12len : (A1.toList ++ A2.toList).length = 2 := by
     simp only [List.length_append, hA1len, hA2len]; omega
   constructor
   · intro hmem
     by_contra hnot
     have hge2 : 2 ≤ i.1 - 1 := by omega
     have hright : L_N[i.1 - 1]'(by omega) ∈ A3.toList ++ B.toList ++ A5.toList := by
       rw [getElem_congr_list hLsplit (i.1 - 1) (by omega), List.getElem_append_right (by omega)]
       exact List.getElem_mem _
     simp only [List.mem_append, Finset.mem_toList, A3, B, A5, U, mem_sdiff, mem_union] at hright
     rcases hright with (⟨_, hn0⟩ | ⟨_, hnU⟩) | ⟨⟨_, hnU⟩, _⟩
     · exact hn0 hmem
     · exact hnU (Or.inl hmem)
     · exact hnU (Or.inl hmem)
   · intro hi12
     have hlt2 : i.1 - 1 < (A1.toList ++ A2.toList).length := by omega
     have hleft : L_N[i.1 - 1]'(by omega) ∈ A1.toList ++ A2.toList := by
       rw [getElem_congr_list hLsplit (i.1 - 1) (by omega), List.getElem_append_left hlt2]
       exact List.getElem_mem _
     rcases List.mem_append.mp hleft with h1 | h2
     · exact (mem_inter.mp (Finset.mem_toList.mp h1)).1
     · exact (mem_sdiff.mp (Finset.mem_toList.mp h2)).1
 have hA1_mem : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ A1.card → e i ∈ A1 := by
   intro i hi1 hiA
   rw [he_LN i hi1 (by omega)]
   have hLsplit : L_N = A1.toList ++ (A2.toList ++ A3.toList ++ B.toList ++ A5.toList) := by simp [L_N]
   rw [getElem_congr_list hLsplit (i.1 - 1) (by omega), List.getElem_append_left (by omega)]
   exact Finset.mem_toList.mp (List.getElem_mem _)
 have hA2_mem : ∀ i : Fin (D + 3), A1.card < i.1 → i.1 ≤ 2 → e i ∈ A2 := by
   intro i hi1 hi2
   rw [he_LN i (by omega) (by omega)]
   have hLsplit : L_N = (A1.toList ++ A2.toList) ++ (A3.toList ++ B.toList ++ A5.toList) := by simp [L_N]
   rw [getElem_congr_list hLsplit (i.1 - 1) (by omega),
     List.getElem_append_left (by simp only [List.length_append, hA1len, hA2len]; omega),
     List.getElem_append_right (by omega)]
   exact Finset.mem_toList.mp (List.getElem_mem _)
 have hA3_mem : ∀ i : Fin (D + 3), 2 < i.1 → i.1 ≤ 4 - A1.card → e i ∈ A3 := by
   intro i hi1 hi2
   rw [he_LN i (by omega) (by omega)]
   have hLsplit : L_N = ((A1.toList ++ A2.toList) ++ A3.toList) ++ (B.toList ++ A5.toList) := by simp [L_N]
   rw [getElem_congr_list hLsplit (i.1 - 1) (by omega),
     List.getElem_append_left (by simp only [List.length_append, hA1len, hA2len, hA3len]; omega),
     List.getElem_append_right (by simp only [List.length_append, hA1len, hA2len]; omega)]
   exact Finset.mem_toList.mp (List.getElem_mem _)
 have hRest_not_U : ∀ i : Fin (D + 3), 4 - A1.card < i.1 → i.1 ≤ D → e i ∉ U := by
   intro i hi1 hiD
   rw [he_LN i (by omega) hiD]
   have hLsplit : L_N = (A1.toList ++ A2.toList ++ A3.toList) ++ (B.toList ++ A5.toList) := by simp [L_N]
   have hmem : L_N[i.1 - 1]'(by omega) ∈ B.toList ++ A5.toList := by
     rw [getElem_congr_list hLsplit (i.1 - 1) (by omega),
       List.getElem_append_right (by simp only [List.length_append, hA1len, hA2len, hA3len]; omega)]
     exact List.getElem_mem _
   rcases List.mem_append.mp hmem with hB | h5
   · exact (mem_sdiff.mp (Finset.mem_toList.mp hB)).2
   · exact (mem_sdiff.mp (mem_sdiff.mp (Finset.mem_toList.mp h5)).1).2
 have hnw1_iff : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (e i ∈ nw1 ↔ match c.1 with
       | 0 => i.1 = 1 ∨ i.1 = 2
       | 1 => i.1 = 1 ∨ i.1 = 3
       | _ => i.1 = 3 ∨ i.1 = 4) := by
   intro i hi1 hiD
   have hA1_cases : A1.card = 2 ∨ A1.card = 1 ∨ A1.card = 0 := by omega
   rcases hA1_cases with hc2 | hc1 | hc0
   · have hcval : c.1 = 0 := by dsimp [c]; omega
     rw [hcval]; change e i ∈ nw1 ↔ i.1 = 1 ∨ i.1 = 2
     constructor
     · intro hmem
       by_contra hgt
       exact hRest_not_U i (by omega) hiD (mem_union_right _ hmem)
     · rintro (h | h) <;> exact (mem_inter.mp (hA1_mem i (by omega) (by omega))).2
   · have hcval : c.1 = 1 := by dsimp [c]; omega
     rw [hcval]; change e i ∈ nw1 ↔ i.1 = 1 ∨ i.1 = 3
     constructor
     · intro hmem
       by_cases h1 : i.1 = 1
       · exact Or.inl h1
       · by_cases h2 : i.1 = 2
         · exact absurd hmem (mem_sdiff.mp (hA2_mem i (by omega) (by omega))).2
         · by_cases h3 : i.1 = 3
           · exact Or.inr h3
           · exact absurd (mem_union_right _ hmem) (hRest_not_U i (by omega) hiD)
     · rintro (h | h)
       · exact (mem_inter.mp (hA1_mem i (by omega) (by omega))).2
       · exact (mem_sdiff.mp (hA3_mem i (by omega) (by omega))).1
   · have hcval : c.1 = 2 := by dsimp [c]; omega
     rw [hcval]; change e i ∈ nw1 ↔ i.1 = 3 ∨ i.1 = 4
     constructor
     · intro hmem
       by_cases h12 : i.1 ≤ 2
       · exact absurd hmem (mem_sdiff.mp (hA2_mem i (by omega) h12)).2
       · by_cases h34 : i.1 ≤ 4
         · omega
         · exact absurd (mem_union_right _ hmem) (hRest_not_U i (by omega) hiD)
     · rintro (h | h) <;> exact (mem_sdiff.mp (hA3_mem i (by omega) (by omega))).1
 have hSe_idx : ∀ x ∈ S_extra, 1 ≤ (e.symm x).1 ∧ (e.symm x).1 ≤ 6 ∧ (e.symm x).1 ≤ D := by
   intro x hxS
   have hxN : x ∈ N := hSe_sub hxS
   have hxstar := (hStar (e.symm x)).mp (by
     change G.Adj (e ⟨0, by omega⟩) (e (e.symm x))
     rw [he0, e.apply_symm_apply]; exact (mem_neighborFinset G v x).mp hxN)
   refine ⟨hxstar.1, ?_, hxstar.2⟩
   by_contra hgt6
   have hidx : e (e.symm x) = L_N[(e.symm x).1 - 1]'(by omega) := he_LN (e.symm x) hxstar.1 hxstar.2
   rw [e.apply_symm_apply] at hidx
   have hLsplit : L_N = (A1.toList ++ A2.toList ++ A3.toList ++ B.toList) ++ A5.toList := by simp [L_N]
   have hpre_le : (A1.toList ++ A2.toList ++ A3.toList ++ B.toList).length ≤ 6 := by
     simp only [List.length_append, hA1len, hA2len, hA3len, hBlen]; omega
   have hmem5 : x ∈ A5.toList := by
     rw [hidx, getElem_congr_list hLsplit ((e.symm x).1 - 1) (by omega),
       List.getElem_append_right (by omega)]
     exact List.getElem_mem _
   have h5 := mem_sdiff.mp (Finset.mem_toList.mp hmem5)
   by_cases hxU : x ∈ U
   · exact (mem_sdiff.mp h5.1).2 hxU
   · exact h5.2 (mem_sdiff.mpr ⟨hxS, hxU⟩)
 have hH01 : H.Adj ⟨D + 1, by omega⟩ ⟨D + 2, by omega⟩ := by
   change G.Adj (e ⟨D + 1, by omega⟩) (e ⟨D + 2, by omega⟩); rw [he_w0, he_w1]; exact hw01_adj
 have hHw0 : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (H.Adj i ⟨D + 1, by omega⟩ ↔ i.1 = 1 ∨ i.1 = 2) := by
   intro i hi1 hiD
   rw [← hA12_eq i hi1 hiD]
   change G.Adj (e i) (e ⟨D + 1, by omega⟩) ↔ e i ∈ nw0
   rw [he_w0]
   have heiN : e i ∈ N := (mem_neighborFinset G v (e i)).mpr (by
     rw [← he0]; exact (hStar i).mpr ⟨hi1, hiD⟩)
   simp only [nw0, mem_inter, mem_neighborFinset, heiN, and_true]
   exact ⟨fun h => h.symm, fun h => h.symm⟩
 have hHw1 : ∀ i : Fin (D + 3), 1 ≤ i.1 → i.1 ≤ D →
     (H.Adj i ⟨D + 2, by omega⟩ ↔ match c.1 with
       | 0 => i.1 = 1 ∨ i.1 = 2
       | 1 => i.1 = 1 ∨ i.1 = 3
       | _ => i.1 = 3 ∨ i.1 = 4) := by
   intro i hi1 hiD
   rw [← hnw1_iff i hi1 hiD]
   change G.Adj (e i) (e ⟨D + 2, by omega⟩) ↔ e i ∈ nw1
   rw [he_w1]
   have heiN : e i ∈ N := (mem_neighborFinset G v (e i)).mpr (by
     rw [← he0]; exact (hStar i).mpr ⟨hi1, hiD⟩)
   simp only [nw1, mem_inter, mem_neighborFinset, heiN, and_true]
   exact ⟨fun h => h.symm, fun h => h.symm⟩
 have hEdge_in_EN : ∀ u z : Fin (D + 3), 1 ≤ u.1 → u.1 < z.1 → z.1 ≤ D →
     H.Adj u z → s(e u, e z) ∈ E_N := by
   intro u z hu1 huz hzD hadj
   rw [mem_filter]
   refine ⟨mem_edgeFinset.mpr hadj, ?_, ?_, ?_⟩
   · intro hv_in; rcases Sym2.mem_iff.mp hv_in with h | h
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he0.symm)); dsimp at h0; omega
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he0.symm)); dsimp at h0; omega
   · intro hw0_in; rcases Sym2.mem_iff.mp hw0_in with h | h
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he_w0.symm)); dsimp at h0; omega
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he_w0.symm)); dsimp at h0; omega
   · intro hw1_in; rcases Sym2.mem_iff.mp hw1_in with h | h
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he_w1.symm)); dsimp at h0; omega
     · have h0 := congrArg Fin.val (e.injective (h.symm.trans he_w1.symm)); dsimp at h0; omega
 apply antimagic_of_iso φ
 rcases hSe_spec with ⟨hEN0, _⟩ | ⟨a, b, haN, hbN, hab, hadj_ab, hEN_eq, hSe_eq⟩
 · refine antimagic_of_r2_case26_core D hD_lo hD_hi H c none rfl hStar hH01 hHw0 hHw1 ?_
   intro u z hu1 huz hzD
   constructor
   · intro hadj
     have hmem := hEdge_in_EN u z hu1 huz hzD hadj
     rw [hEN0] at hmem; exact absurd hmem (notMem_empty _)
   · exact False.elim
 · have ha_idx := hSe_idx a (by rw [hSe_eq]; simp)
   have hb_idx := hSe_idx b (by rw [hSe_eq]; simp)
   have hne_idx : (e.symm a).1 ≠ (e.symm b).1 := fun h => hab (e.symm.injective (Fin.ext h))
   have hqe_ord : ∀ (x y : Fin n), G.Adj x y → E_N = {s(x, y)} →
       1 ≤ (e.symm x).1 → (e.symm x).1 < (e.symm y).1 → (e.symm y).1 ≤ 6 → (e.symm y).1 ≤ D →
       Antimagic H := by
     intro x y hxy hEN_xy hx1 hxy_lt hy6 hyD
     let ix : Fin 6 := ⟨(e.symm x).1 - 1, by omega⟩
     let iy : Fin 6 := ⟨(e.symm y).1 - 1, by omega⟩
     have hqe_ok : validCase26 D (some (ix, iy)) = true := by
       simp only [validCase26, Bool.and_eq_true, Nat.blt_eq]
       exact ⟨by dsimp [ix, iy]; omega, by dsimp [iy]; omega⟩
     refine antimagic_of_r2_case26_core D hD_lo hD_hi H c (some (ix, iy)) hqe_ok hStar hH01 hHw0 hHw1 ?_
     intro u z hu1 huz hzD
     dsimp only
     constructor
     · intro hadj
       have hmem := hEdge_in_EN u z hu1 huz hzD hadj
       rw [hEN_xy, mem_singleton, Sym2.eq_iff] at hmem
       have huz_eq : u.1 = (e.symm x).1 ∧ z.1 = (e.symm y).1 := by
         rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · have hu' : u = e.symm x := by rw [← h1, e.symm_apply_apply]
           have hz' : z = e.symm y := by rw [← h2, e.symm_apply_apply]
           rw [hu', hz']; exact ⟨rfl, rfl⟩
         · have hu' : u = e.symm y := by rw [← h1, e.symm_apply_apply]
           have hz' : z = e.symm x := by rw [← h2, e.symm_apply_apply]
           rw [hu', hz'] at huz; omega
       exact ⟨by dsimp [ix, iy]; omega, by dsimp [iy]; omega,
         by dsimp [ix]; omega, by dsimp [iy]; omega⟩
     · rintro ⟨_, _, hu_eq, hz_eq⟩
       have h1 : u = e.symm x := by apply Fin.ext; dsimp [ix] at hu_eq; omega
       have h2 : z = e.symm y := by apply Fin.ext; dsimp [iy] at hz_eq; omega
       rw [h1, h2]; change G.Adj (e (e.symm x)) (e (e.symm y))
       rw [e.apply_symm_apply, e.apply_symm_apply]; exact hxy
   rcases lt_or_gt_of_ne hne_idx with hlt | hgt
   · exact hqe_ord a b hadj_ab hEN_eq ha_idx.1 hlt hb_idx.2.1 hb_idx.2.2
   · exact hqe_ord b a hadj_ab.symm (by rw [hEN_eq, Sym2.eq_swap]) hb_idx.1 hgt ha_idx.2.1 ha_idx.2.2
end FiniteCases
section BasicHelpersCont
lemma two_mul_sum_le_of_injOn {α : Type*} :
   ∀ (c : ℕ) (s : Finset α) (f : α → ℕ) (M : ℕ),
     s.card = c → Set.InjOn f s → (∀ x ∈ s, f x ≤ M) →
     2 * (∑ x ∈ s, f x) + c * (c - 1) ≤ 2 * c * M := by
 classical
 intro c
 induction c with
 | zero =>
   intro s f M hc _ _
   have hs : s = ∅ := card_eq_zero.mp hc
   subst hs; simp
 | succ c ih =>
   intro s f M hc hInj hLe
   have hne : s.Nonempty := card_pos.mp (by omega)
   obtain ⟨m, hm_mem, hm_max⟩ := exists_max_image s f hne
   set s' := s.erase m with hs'_def
   have hc' : s'.card = c := by
     have := card_erase_add_one hm_mem; rw [← hs'_def] at this; omega
   have hsum : ∑ x ∈ s, f x = f m + ∑ x ∈ s', f x := (add_sum_erase s f hm_mem).symm
   have hfm : f m ≤ M := hLe m hm_mem
   cases c with
   | zero =>
     have hs' : s' = ∅ := card_eq_zero.mp hc'
     rw [hsum, hs', sum_empty]
     omega
   | succ c' =>
     have hs'_ne : s'.Nonempty := card_pos.mp (by omega)
     obtain ⟨y, hy⟩ := hs'_ne
     have hy_mem : y ∈ s := mem_of_mem_erase hy
     have hne_ym : y ≠ m := ne_of_mem_erase hy
     have hfm_pos : 1 ≤ f m := by
       have h1 := hm_max y hy_mem
       have h2 : f y ≠ f m := fun h => hne_ym (hInj hy_mem hm_mem h)
       omega
     have hLe' : ∀ x ∈ s', f x ≤ M - 1 := by
       intro x hx
       have hx_mem : x ∈ s := mem_of_mem_erase hx
       have h1 := hm_max x hx_mem
       have h2 : f x ≠ f m := fun h => ne_of_mem_erase hx (hInj hx_mem hm_mem h)
       omega
     have hsub := ih s' f (M - 1) hc' (hInj.mono (erase_subset m s)) hLe'
     rw [hsum]
     have hM_pos : 1 ≤ M := by omega
     simp only [Nat.add_sub_cancel] at hsub ⊢
     zify [hM_pos] at hsub ⊢
     nlinarith
lemma two_mul_sum_ge_of_injOn {α : Type*} :
   ∀ (c : ℕ) (s : Finset α) (f : α → ℕ) (a : ℕ),
     s.card = c → Set.InjOn f s → (∀ x ∈ s, a ≤ f x) →
     2 * c * a + c * (c - 1) ≤ 2 * (∑ x ∈ s, f x) := by
 classical
 intro c
 induction c with
 | zero =>
   intro s f a hc _ _
   have hs : s = ∅ := card_eq_zero.mp hc
   subst hs; simp
 | succ c ih =>
   intro s f a hc hInj hGe
   have hne : s.Nonempty := card_pos.mp (by omega)
   obtain ⟨m, hm_mem, hm_min⟩ := exists_min_image s f hne
   set s' := s.erase m with hs'_def
   have hc' : s'.card = c := by
     have := card_erase_add_one hm_mem; rw [← hs'_def] at this; omega
   have hsum : ∑ x ∈ s, f x = f m + ∑ x ∈ s', f x := (add_sum_erase s f hm_mem).symm
   have hfm : a ≤ f m := hGe m hm_mem
   have hGe' : ∀ x ∈ s', a + 1 ≤ f x := by
     intro x hx
     have hx_mem : x ∈ s := mem_of_mem_erase hx
     have h1 := hm_min x hx_mem
     have h2 : f m ≠ f x := fun h => ne_of_mem_erase hx (hInj hm_mem hx_mem h).symm
     omega
   have hsub := ih s' f (a + 1) hc' (hInj.mono (erase_subset m s)) hGe'
   rw [hsum]
   cases c with
   | zero =>
     have hs' : s' = ∅ := card_eq_zero.mp hc'
     rw [hs', sum_empty]
     omega
   | succ c' =>
     simp only [Nat.add_sub_cancel] at hsub ⊢
     zify at hsub ⊢
     nlinarith
lemma two_mul_sum_range_add (d a : ℕ) :
   2 * (∑ i ∈ range d, (a + i)) = 2 * d * a + d * (d - 1) := by
 induction d with
 | zero => simp
 | succ d ih =>
   rw [sum_range_succ, mul_add, ih]
   cases d with
   | zero => simp
   | succ d' =>
     simp only [Nat.add_sub_cancel]
     ring
end BasicHelpersCont
section RankEngine
def rankIn {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) (x : Fin n) : ℕ :=
 (N.filter (fun z => a z < a x ∨ (a z = a x ∧ z < x))).card
lemma rankIn_lt {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) {x : Fin n} (hx : x ∈ N) :
   rankIn N a x < N.card := by
 unfold rankIn
 apply Finset.card_lt_card
 rw [Finset.ssubset_iff_subset_ne]
 refine ⟨filter_subset _ _, ?_⟩
 intro hEq
 have hx' : x ∈ N.filter (fun z => a z < a x ∨ (a z = a x ∧ z < x)) := by
   rw [hEq]; exact hx
 simp only [mem_filter, lt_self_iff_false, and_false, or_self] at hx'
lemma rankIn_lt_of_lex {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) {x z : Fin n}
   (hx : x ∈ N) (hlex : a x < a z ∨ (a x = a z ∧ x < z)) :
   rankIn N a x < rankIn N a z := by
 unfold rankIn
 apply Finset.card_lt_card
 rw [Finset.ssubset_iff_subset_ne]
 refine ⟨?_, ?_⟩
 · intro u hu
   simp only [mem_filter] at hu ⊢
   refine ⟨hu.1, ?_⟩
   rcases hu.2 with h1 | ⟨h1, h2⟩ <;> rcases hlex with h3 | ⟨h3, h4⟩
   · exact Or.inl (lt_trans h1 h3)
   · exact Or.inl (h3 ▸ h1)
   · exact Or.inl (h1 ▸ h3)
   · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
 · intro hEq
   have hx_in : x ∈ N.filter (fun u => a u < a z ∨ (a u = a z ∧ u < z)) := by
     simp [hx, hlex]
   rw [← hEq] at hx_in
   simp only [mem_filter, lt_self_iff_false, and_false, or_self] at hx_in
lemma rankIn_injOn {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) :
   Set.InjOn (rankIn N a) N := by
 intro x hx z hz hEq
 by_contra hne
 rcases lt_trichotomy (a x) (a z) with hlt | heq | hgt
 · exact ne_of_lt (rankIn_lt_of_lex N a hx (Or.inl hlt)) hEq
 · rcases lt_or_gt_of_ne hne with hxz | hzx
   · exact ne_of_lt (rankIn_lt_of_lex N a hx (Or.inr ⟨heq, hxz⟩)) hEq
   · exact ne_of_gt (rankIn_lt_of_lex N a hz (Or.inr ⟨heq.symm, hzx⟩)) hEq
 · exact ne_of_gt (rankIn_lt_of_lex N a hz (Or.inl hgt)) hEq
lemma rankIn_bijOn {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) :
   Set.BijOn (rankIn N a) N (Finset.range N.card : Set ℕ) := by
 have hmaps : Set.MapsTo (rankIn N a) N (Finset.range N.card : Set ℕ) := by
   intro x hx
   simp [rankIn_lt N a hx]
 have hinj : Set.InjOn (rankIn N a) N := rankIn_injOn N a
 have hsurj : Set.SurjOn (rankIn N a) N (Finset.range N.card : Set ℕ) := by
   have hcard : (N.image (rankIn N a)).card = (Finset.range N.card).card := by
     rw [card_image_of_injOn hinj, card_range]
   have hsub : N.image (rankIn N a) ⊆ Finset.range N.card := by
     intro y hy
     rcases mem_image.mp hy with ⟨x, hx, rfl⟩
     exact hmaps hx
   have heq : N.image (rankIn N a) = Finset.range N.card := eq_of_subset_of_card_le hsub (by omega)
   intro y hy
   have hy' : y ∈ N.image (rankIn N a) := by rw [heq]; exact hy
   rcases mem_image.mp hy' with ⟨x, hx, rfl⟩
   exact ⟨x, hx, rfl⟩
 exact ⟨hmaps, hinj, hsurj⟩
lemma rankIn_mono_other {n : ℕ} (N : Finset (Fin n)) (a a' : Fin n → ℕ) {x : Fin n}
   (hx_eq : a' x = a x) (hge : ∀ z ∈ N, a z ≤ a' z) :
   rankIn N a' x ≤ rankIn N a x := by
 unfold rankIn
 apply card_le_card
 intro z hz
 simp only [mem_filter] at hz ⊢
 refine ⟨hz.1, ?_⟩
 have hzg := hge z hz.1
 rcases hz.2 with hlt | ⟨heq, hzx⟩
 · left; omega
 · rcases lt_or_eq_of_le hzg with hlt' | heq'
   · left; omega
   · right; exact ⟨by omega, hzx⟩
lemma rankIn_mono_moved {n : ℕ} (N : Finset (Fin n)) (a a' : Fin n → ℕ) {y : Fin n}
   (hy_ge : a y ≤ a' y) (hother : ∀ z ∈ N, z ≠ y → a' z ≤ a z) :
   rankIn N a y ≤ rankIn N a' y := by
 unfold rankIn
 apply card_le_card
 intro z hz
 simp only [mem_filter] at hz ⊢
 refine ⟨hz.1, ?_⟩
 have hne : z ≠ y := by
   intro h; subst h; simp at hz
 have hzo := hother z hz.1 hne
 rcases hz.2 with hlt | ⟨heq, hzy⟩
 · left; omega
 · rcases lt_or_eq_of_le hzo with hlt' | heq'
   · left; omega
   · rcases lt_or_eq_of_le hy_ge with hlt2 | heq2
     · left; omega
     · right; exact ⟨by omega, hzy⟩
lemma lex_of_rankIn_lt {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) {x z : Fin n}
   (_hx : x ∈ N) (hz : z ∈ N) (hr : rankIn N a x < rankIn N a z) :
   a x ≤ a z := by
 by_contra hgt
 push Not at hgt
 have := rankIn_lt_of_lex N a hz (Or.inl hgt)
 omega
def skip1 {Δ : ℕ} (p : Fin (Δ + 1) → ℕ) (t : Fin (Δ + 1)) (j : ℕ) : ℕ :=
 if h : j < Δ then
   if hlt : j < t.1 then p ⟨j, by omega⟩ else p ⟨j + 1, by omega⟩
 else 0
lemma skip1_strictMono_j {Δ : ℕ} {p : Fin (Δ + 1) → ℕ} (hp : StrictMono p)
   (t : Fin (Δ + 1)) {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ < Δ) :
   skip1 p t j₁ < skip1 p t j₂ := by
 have hj₁ : j₁ < Δ := lt_trans hj hj₂
 unfold skip1
 rw [dif_pos hj₁, dif_pos hj₂]
 split_ifs with h1 h2 h2
 · exact hp (by change j₁ < j₂; omega)
 · exact hp (by change j₁ < j₂ + 1; omega)
 · omega
 · exact hp (by change j₁ + 1 < j₂ + 1; omega)
lemma skip1_anti_t {Δ : ℕ} {p : Fin (Δ + 1) → ℕ} (hp : StrictMono p)
   {t₁ t₂ : Fin (Δ + 1)} (ht : t₁ ≤ t₂) {j : ℕ} (hj : j < Δ) :
   skip1 p t₂ j ≤ skip1 p t₁ j := by
 unfold skip1
 rw [dif_pos hj, dif_pos hj]
 split_ifs with h2 h1 h1
 · exact le_rfl
 · exact le_of_lt (hp (by change j < j + 1; omega))
 · have : t₁.1 ≤ t₂.1 := ht; omega
 · exact le_rfl
lemma skip1_ne_self {Δ : ℕ} {p : Fin (Δ + 1) → ℕ} (hp : StrictMono p)
   (t : Fin (Δ + 1)) {j : ℕ} (hj : j < Δ) :
   skip1 p t j ≠ p t := by
 unfold skip1
 rw [dif_pos hj]
 split_ifs with hlt
 · exact ne_of_lt (hp (by change j < t.1; omega))
 · exact ne_of_gt (hp (by change t.1 < j + 1; omega))
lemma skip1_eq_iff {Δ : ℕ} {p : Fin (Δ + 1) → ℕ} (hp : StrictMono p)
   (t m : Fin (Δ + 1)) {j : ℕ} (hj : j < Δ) :
   skip1 p t j = p m ↔ (j < t.1 ∧ j = m.1) ∨ (t.1 ≤ j ∧ j + 1 = m.1) := by
 unfold skip1
 rw [dif_pos hj]
 split_ifs with hlt
 · constructor
   · intro h
     have h' : (⟨j, by omega⟩ : Fin (Δ + 1)) = m := hp.injective h
     left; exact ⟨hlt, congrArg Fin.val h'⟩
   · rintro (⟨_, hm⟩ | ⟨hge, _⟩)
     · congr 1; exact Fin.ext hm
     · omega
 · constructor
   · intro h
     have h' : (⟨j + 1, by omega⟩ : Fin (Δ + 1)) = m := hp.injective h
     right; exact ⟨by omega, congrArg Fin.val h'⟩
   · rintro (⟨h1, _⟩ | ⟨_, hm⟩)
     · omega
     · congr 1; exact Fin.ext hm
theorem one_edge_shift_exists {n Δ : ℕ} (N : Finset (Fin n)) (hN : N.card = Δ)
   (y : Fin n) (hy : y ∈ N) (a : Fin n → ℕ) (Aw : ℕ)
   (p : Fin (Δ + 1) → ℕ) (hp : StrictMono p) :
   ∃ t : Fin (Δ + 1), ∀ x ∈ N,
     Aw + p t ≠ (a x + if x = y then p t else 0) +
       skip1 p t (rankIn N (fun z => a z + if z = y then p t else 0) x) := by
 classical
 let atf : Fin (Δ + 1) → Fin n → ℕ := fun t z => a z + if z = y then p t else 0
 let st : Fin (Δ + 1) → Fin n → ℕ := fun t x => atf t x + skip1 p t (rankIn N (atf t) x)
 have hst_mono_rank : ∀ t x z, x ∈ N → z ∈ N →
     rankIn N (atf t) x < rankIn N (atf t) z → st t x < st t z := by
   intro t x z hx hz hr
   have ha_le : atf t x ≤ atf t z := lex_of_rankIn_lt N (atf t) hx hz hr
   have hb_lt : skip1 p t (rankIn N (atf t) x) < skip1 p t (rankIn N (atf t) z) :=
     skip1_strictMono_j hp t hr (by rw [← hN]; exact rankIn_lt N (atf t) hz)
   show atf t x + skip1 p t (rankIn N (atf t) x) < atf t z + skip1 p t (rankIn N (atf t) z)
   omega
 have hst_anti : ∀ t₁ t₂ x, t₁ ≤ t₂ → x ∈ N → x ≠ y → st t₂ x ≤ st t₁ x := by
   intro t₁ t₂ x ht hx hxy
   have hx_eq : atf t₂ x = atf t₁ x := by simp [atf, hxy]
   have hge : ∀ z ∈ N, atf t₁ z ≤ atf t₂ z := by
     intro z _
     by_cases hzy : z = y
     · simp [atf, hzy]; exact hp.monotone ht
     · simp [atf, hzy]
   have hr_le : rankIn N (atf t₂) x ≤ rankIn N (atf t₁) x :=
     rankIn_mono_other N (atf t₁) (atf t₂) hx_eq hge
   have hr1_lt : rankIn N (atf t₁) x < Δ := by rw [← hN]; exact rankIn_lt N (atf t₁) hx
   have hr2_lt : rankIn N (atf t₂) x < Δ := by rw [← hN]; exact rankIn_lt N (atf t₂) hx
   have hb1 : skip1 p t₂ (rankIn N (atf t₂) x) ≤ skip1 p t₂ (rankIn N (atf t₁) x) := by
     rcases lt_or_eq_of_le hr_le with hlt | heq
     · exact le_of_lt (skip1_strictMono_j hp t₂ hlt hr1_lt)
     · rw [heq]
   have hb2 : skip1 p t₂ (rankIn N (atf t₁) x) ≤ skip1 p t₁ (rankIn N (atf t₁) x) :=
     skip1_anti_t hp ht hr1_lt
   show atf t₂ x + skip1 p t₂ (rankIn N (atf t₂) x) ≤
     atf t₁ x + skip1 p t₁ (rankIn N (atf t₁) x)
   omega
 have hry_mono : ∀ t₁ t₂, t₁ ≤ t₂ → rankIn N (atf t₁) y ≤ rankIn N (atf t₂) y := by
   intro t₁ t₂ ht
   apply rankIn_mono_moved N (atf t₁) (atf t₂)
   · simp [atf]; exact hp.monotone ht
   · intro z _ hzy; simp [atf, hzy]
 by_contra hall
 push Not at hall
 choose xf hxf_mem hxf_eq using hall
 let Tother : Finset (Fin (Δ + 1)) := univ.filter (fun t => xf t ≠ y)
 let Ty : Finset (Fin (Δ + 1)) := univ.filter (fun t => xf t = y)
 have hxf_inj : Set.InjOn xf Tother := by
   intro t₁ ht₁ t₂ ht₂ hEq
   by_contra hne
   have h1 : xf t₁ ≠ y := (mem_filter.mp ht₁).2
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have hanti := hst_anti t₁ t₂ (xf t₁) (le_of_lt hlt) (hxf_mem t₁) h1
     have hp_lt : p t₁ < p t₂ := hp hlt
     have heq1 : Aw + p t₁ = st t₁ (xf t₁) := hxf_eq t₁
     have heq2 : Aw + p t₂ = st t₂ (xf t₂) := hxf_eq t₂
     rw [← hEq] at heq2
     omega
   · have hanti := hst_anti t₂ t₁ (xf t₁) (le_of_lt hgt) (hxf_mem t₁) h1
     have hp_lt : p t₂ < p t₁ := hp hgt
     have heq1 : Aw + p t₁ = st t₁ (xf t₁) := hxf_eq t₁
     have heq2 : Aw + p t₂ = st t₂ (xf t₂) := hxf_eq t₂
     rw [← hEq] at heq2
     omega
 have hTother_le : Tother.card ≤ Δ - 1 := by
   have hsub : Tother.image xf ⊆ N.erase y := by
     intro x hx
     rcases mem_image.mp hx with ⟨t, ht, rfl⟩
     exact mem_erase.mpr ⟨(mem_filter.mp ht).2, hxf_mem t⟩
   have hc1 := card_le_card hsub
   rw [card_image_of_injOn hxf_inj, card_erase_of_mem hy, hN] at hc1
   exact hc1
 have hTy_nonempty : Ty.Nonempty := by
   have hpart : Tother.card + Ty.card = Δ + 1 := by
     have hunion : Tother ∪ Ty = univ := by
       ext t; simp [Tother, Ty]; tauto
     have hdisj : Disjoint Tother Ty := by
       rw [Finset.disjoint_left]; intro t ht1 ht2
       exact (mem_filter.mp ht1).2 (mem_filter.mp ht2).2
     rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
   exact card_pos.mp (by omega)
 have ⟨t0, ht0_mem⟩ := hTy_nonempty
 have ht0_y : xf t0 = y := (mem_filter.mp ht0_mem).2
 have hAw_eq0 : Aw = a y + skip1 p t0 (rankIn N (atf t0) y) := by
   have heq : Aw + p t0 = atf t0 (xf t0) + skip1 p t0 (rankIn N (atf t0) (xf t0)) := hxf_eq t0
   rw [ht0_y] at heq
   have hay : atf t0 y = a y + p t0 := by simp [atf]
   rw [hay] at heq
   omega
 have hry0_lt : rankIn N (atf t0) y < Δ := by rw [← hN]; exact rankIn_lt N (atf t0) hy
 obtain ⟨m0, hm0_eq⟩ : ∃ m0 : Fin (Δ + 1), Aw = a y + p m0 := by
   unfold skip1 at hAw_eq0
   rw [dif_pos hry0_lt] at hAw_eq0
   split_ifs at hAw_eq0 with hlt
   · exact ⟨⟨rankIn N (atf t0) y, by omega⟩, hAw_eq0⟩
   · exact ⟨⟨rankIn N (atf t0) y + 1, by omega⟩, hAw_eq0⟩
 have hTy_skip : ∀ t ∈ Ty, skip1 p t (rankIn N (atf t) y) = p m0 := by
   intro t ht
   have hty : xf t = y := (mem_filter.mp ht).2
   have heq : Aw + p t = atf t (xf t) + skip1 p t (rankIn N (atf t) (xf t)) := hxf_eq t
   rw [hty] at heq
   have hay : atf t y = a y + p t := by simp [atf]
   rw [hay] at heq
   omega
 have hm0_not_Ty : m0 ∉ Ty := by
   intro hm0
   have h1 := hTy_skip m0 hm0
   have hlt : rankIn N (atf m0) y < Δ := by rw [← hN]; exact rankIn_lt N (atf m0) hy
   exact skip1_ne_self hp m0 hlt h1
 set z := xf m0
 have hz_mem : z ∈ N := hxf_mem m0
 have hz_ne_y : z ≠ y := by
   intro h; exact hm0_not_Ty (mem_filter.mpr ⟨mem_univ _, h⟩)
 have hrz_lt : rankIn N (atf m0) z < Δ := by rw [← hN]; exact rankIn_lt N (atf m0) hz_mem
 have hz_eq : a z + skip1 p m0 (rankIn N (atf m0) z) = a y + p m0 + p m0 := by
   have h1 : Aw + p m0 = atf m0 z + skip1 p m0 (rankIn N (atf m0) z) := hxf_eq m0
   have haz : atf m0 z = a z := by simp [atf, hz_ne_y]
   rw [haz] at h1
   omega
 by_cases hcase : rankIn N (atf m0) z < m0.1
 ·
   have hskip_lt : skip1 p m0 (rankIn N (atf m0) z) < p m0 := by
     unfold skip1
     rw [dif_pos hrz_lt, dif_pos hcase]
     exact hp (by change rankIn N (atf m0) z < m0.1; exact hcase)
   have haz_gt : atf m0 y < atf m0 z := by
     simp only [atf, ↓reduceIte, hz_ne_y, add_zero]
     omega
   have hry_lt_rz : rankIn N (atf m0) y < rankIn N (atf m0) z :=
     rankIn_lt_of_lex N (atf m0) hy (Or.inl haz_gt)
   have hno_lt : ∀ t ∈ Ty, m0 < t := by
     intro t ht
     have hne_tm : t ≠ m0 := fun h => hm0_not_Ty (h ▸ ht)
     rcases lt_or_gt_of_ne hne_tm with hlt | hgt
     · exfalso
       have hsk := hTy_skip t ht
       have hry_t_lt : rankIn N (atf t) y < Δ := by rw [← hN]; exact rankIn_lt N (atf t) hy
       rw [skip1_eq_iff hp t m0 hry_t_lt] at hsk
       have hmono := hry_mono t m0 (le_of_lt hlt)
       have ht_lt : t.1 < m0.1 := hlt
       omega
     · exact hgt
   set t1 := Ty.min' hTy_nonempty
   have ht1_mem : t1 ∈ Ty := min'_mem Ty hTy_nonempty
   have ht1_gt : m0 < t1 := hno_lt t1 ht1_mem
   have ht1_y : xf t1 = y := (mem_filter.mp ht1_mem).2
   have hry_t1 : rankIn N (atf t1) y = m0.1 := by
     have hsk := hTy_skip t1 ht1_mem
     have hry_t1_lt : rankIn N (atf t1) y < Δ := by rw [← hN]; exact rankIn_lt N (atf t1) hy
     rw [skip1_eq_iff hp t1 m0 hry_t1_lt] at hsk
     have hgt_val : m0.1 < t1.1 := ht1_gt
     omega
   let S : Finset (Fin (Δ + 1)) := univ.filter (fun t => t < t1)
   have hS_sub_Tother : S ⊆ Tother := by
     intro t ht
     have hlt : t < t1 := (mem_filter.mp ht).2
     have hnot : t ∉ Ty := fun hty => not_lt_of_ge (min'_le Ty t hty) hlt
     exact mem_filter.mpr ⟨mem_univ _, fun heq => hnot (mem_filter.mpr ⟨mem_univ _, heq⟩)⟩
   have hS_maps : Set.MapsTo (fun t => rankIn N (atf t1) (xf t)) S (Finset.range m0.1 : Set ℕ) := by
     intro t ht
     have hlt : t < t1 := (mem_filter.mp ht).2
     have ht_oth : t ∈ Tother := hS_sub_Tother ht
     have hne_y : xf t ≠ y := (mem_filter.mp ht_oth).2
     simp only [mem_coe, mem_range]
     rw [← hry_t1]
     have hne_r : rankIn N (atf t1) (xf t) ≠ rankIn N (atf t1) y :=
       fun h => hne_y (rankIn_injOn N (atf t1) (hxf_mem t) hy h)
     by_contra hge
     have hgt_r : rankIn N (atf t1) y < rankIn N (atf t1) (xf t) := by omega
     have hst_gt : st t1 y < st t1 (xf t) := hst_mono_rank t1 y (xf t) hy (hxf_mem t) hgt_r
     have hanti := hst_anti t t1 (xf t) (le_of_lt hlt) (hxf_mem t) hne_y
     have hp_lt : p t < p t1 := hp hlt
     have heq1 : Aw + p t = st t (xf t) := hxf_eq t
     have heq2 : Aw + p t1 = st t1 y := by rw [← ht1_y]; exact hxf_eq t1
     omega
   have hS_inj : Set.InjOn (fun t => rankIn N (atf t1) (xf t)) S := by
     intro t₁ ht₁ t₂ ht₂ hEq
     have hEqx : xf t₁ = xf t₂ :=
       rankIn_injOn N (atf t1) (hxf_mem t₁) (hxf_mem t₂) hEq
     exact hxf_inj (hS_sub_Tother ht₁) (hS_sub_Tother ht₂) hEqx
   have hcard_le : S.card ≤ m0.1 := by
     have hsub : S.image (fun t => rankIn N (atf t1) (xf t)) ⊆ Finset.range m0.1 := by
       intro r hr
       rcases mem_image.mp hr with ⟨t, ht, rfl⟩
       exact hS_maps ht
     have hc := card_le_card hsub
     rw [card_image_of_injOn hS_inj, card_range] at hc
     exact hc
   have hS_card : S.card = t1.1 := by
     have hbij : S.image Fin.val = Finset.range t1.1 := by
       ext k
       simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, S]
       constructor
       · rintro ⟨t, ht, rfl⟩; exact ht
       · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
     rw [← card_range t1.1, ← hbij, card_image_of_injective S Fin.val_injective]
   have ht1_val : m0.1 < t1.1 := ht1_gt
   omega
 ·
   push Not at hcase
   have hskip_gt : p m0 < skip1 p m0 (rankIn N (atf m0) z) := by
     unfold skip1
     rw [dif_pos hrz_lt, dif_neg (not_lt.mpr hcase)]
     exact hp (by change m0.1 < rankIn N (atf m0) z + 1; omega)
   have haz_lt : atf m0 z < atf m0 y := by
     simp only [atf, ↓reduceIte, hz_ne_y, add_zero]
     omega
   have hrz_lt_ry : rankIn N (atf m0) z < rankIn N (atf m0) y :=
     rankIn_lt_of_lex N (atf m0) hz_mem (Or.inl haz_lt)
   have hno_gt : ∀ t ∈ Ty, t < m0 := by
     intro t ht
     have hne_tm : t ≠ m0 := fun h => hm0_not_Ty (h ▸ ht)
     rcases lt_or_gt_of_ne hne_tm with hlt | hgt
     · exact hlt
     · exfalso
       have hsk := hTy_skip t ht
       have hry_t_lt : rankIn N (atf t) y < Δ := by rw [← hN]; exact rankIn_lt N (atf t) hy
       rw [skip1_eq_iff hp t m0 hry_t_lt] at hsk
       have hmono := hry_mono m0 t (le_of_lt hgt)
       have ht_gt : m0.1 < t.1 := hgt
       omega
   set t2 := Ty.max' hTy_nonempty
   have ht2_mem : t2 ∈ Ty := max'_mem Ty hTy_nonempty
   have ht2_lt : t2 < m0 := hno_gt t2 ht2_mem
   have ht2_y : xf t2 = y := (mem_filter.mp ht2_mem).2
   have hry_t2 : rankIn N (atf t2) y + 1 = m0.1 := by
     have hsk := hTy_skip t2 ht2_mem
     have hry_t2_lt : rankIn N (atf t2) y < Δ := by rw [← hN]; exact rankIn_lt N (atf t2) hy
     rw [skip1_eq_iff hp t2 m0 hry_t2_lt] at hsk
     have hlt_val : t2.1 < m0.1 := ht2_lt
     omega
   let S : Finset (Fin (Δ + 1)) := univ.filter (fun t => t2 < t)
   have hS_sub_Tother : S ⊆ Tother := by
     intro t ht
     have hgt : t2 < t := (mem_filter.mp ht).2
     have hnot : t ∉ Ty := fun hty => not_lt_of_ge (le_max' Ty t hty) hgt
     exact mem_filter.mpr ⟨mem_univ _, fun heq => hnot (mem_filter.mpr ⟨mem_univ _, heq⟩)⟩
   have hS_maps : Set.MapsTo (fun t => rankIn N (atf t2) (xf t)) S (Ico m0.1 Δ : Set ℕ) := by
     intro t ht
     have hgt : t2 < t := (mem_filter.mp ht).2
     have ht_oth : t ∈ Tother := hS_sub_Tother ht
     have hne_y : xf t ≠ y := (mem_filter.mp ht_oth).2
     simp only [mem_coe, mem_Ico]
     refine ⟨?_, by rw [← hN]; exact rankIn_lt N (atf t2) (hxf_mem t)⟩
     have hne_r : rankIn N (atf t2) (xf t) ≠ rankIn N (atf t2) y :=
       fun h => hne_y (rankIn_injOn N (atf t2) (hxf_mem t) hy h)
     by_contra hlt_m0
     have hlt_r : rankIn N (atf t2) (xf t) < rankIn N (atf t2) y := by omega
     have hst_lt : st t2 (xf t) < st t2 y := hst_mono_rank t2 (xf t) y (hxf_mem t) hy hlt_r
     have hanti := hst_anti t2 t (xf t) (le_of_lt hgt) (hxf_mem t) hne_y
     have hp_lt : p t2 < p t := hp hgt
     have heq1 : Aw + p t = st t (xf t) := hxf_eq t
     have heq2 : Aw + p t2 = st t2 y := by rw [← ht2_y]; exact hxf_eq t2
     omega
   have hS_inj : Set.InjOn (fun t => rankIn N (atf t2) (xf t)) S := by
     intro t₁ ht₁ t₂ ht₂ hEq
     have hEqx : xf t₁ = xf t₂ :=
       rankIn_injOn N (atf t2) (hxf_mem t₁) (hxf_mem t₂) hEq
     exact hxf_inj (hS_sub_Tother ht₁) (hS_sub_Tother ht₂) hEqx
   have hcard_le : S.card ≤ Δ - m0.1 := by
     have hsub : S.image (fun t => rankIn N (atf t2) (xf t)) ⊆ Ico m0.1 Δ := by
       intro r hr
       rcases mem_image.mp hr with ⟨t, ht, rfl⟩
       exact hS_maps ht
     have hc := card_le_card hsub
     rw [card_image_of_injOn hS_inj, Nat.card_Ico] at hc
     exact hc
   have hS_card : S.card = Δ - t2.1 := by
     have hbij : S.image Fin.val = Ico (t2.1 + 1) (Δ + 1) := by
       ext k
       simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico, S]
       constructor
       · rintro ⟨t, ht, rfl⟩
         exact ⟨by change t2.1 < t.1 at ht; omega, t.2⟩
       · rintro ⟨h1, h2⟩
         exact ⟨⟨k, h2⟩, by change t2.1 < k; omega, rfl⟩
     rw [← card_image_of_injective S Fin.val_injective, hbij, Nat.card_Ico]
     omega
   have ht2_val : t2.1 < m0.1 := ht2_lt
   have hm0_le : m0.1 ≤ Δ := by omega
   omega
def skip2 (k0 Δ : ℕ) (i j : Fin (Δ + 2)) (r : ℕ) : ℕ :=
 let lo := min i.1 j.1
 let hi := max i.1 j.1
 if r < lo then k0 + r
 else if r + 1 < hi then k0 + r + 1
 else k0 + r + 2
lemma skip2_comm (k0 Δ : ℕ) (i j : Fin (Δ + 2)) (r : ℕ) :
   skip2 k0 Δ i j r = skip2 k0 Δ j i r := by
 simp only [skip2, min_comm, max_comm]
lemma skip2_strictMono_r (k0 Δ : ℕ) (i j : Fin (Δ + 2)) {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
   skip2 k0 Δ i j r₁ < skip2 k0 Δ i j r₂ := by
 unfold skip2
 dsimp only
 split_ifs <;> omega
lemma skip2_bounds (k0 Δ : ℕ) (i j : Fin (Δ + 2)) (r : ℕ) :
   k0 + r ≤ skip2 k0 Δ i j r ∧ skip2 k0 Δ i j r ≤ k0 + r + 2 := by
 unfold skip2; dsimp only; split_ifs <;> omega
lemma skip2_anti_i (k0 Δ : ℕ) {i₁ i₂ j : Fin (Δ + 2)} (hi : i₁ ≤ i₂) (r : ℕ) :
   skip2 k0 Δ i₂ j r ≤ skip2 k0 Δ i₁ j r := by
 have hi' : i₁.1 ≤ i₂.1 := hi
 unfold skip2
 dsimp only
 have hmin : min i₁.1 j.1 ≤ min i₂.1 j.1 := min_le_min_right j.1 hi'
 have hmax : max i₁.1 j.1 ≤ max i₂.1 j.1 := max_le_max_right j.1 hi'
 split_ifs <;> omega
lemma skip2_anti_j (k0 Δ : ℕ) {i j₁ j₂ : Fin (Δ + 2)} (hj : j₁ ≤ j₂) (r : ℕ) :
   skip2 k0 Δ i j₂ r ≤ skip2 k0 Δ i j₁ r := by
 rw [skip2_comm k0 Δ i j₂, skip2_comm k0 Δ i j₁]
 exact skip2_anti_i k0 Δ hj r
lemma skip2_mem_pool (k0 Δ : ℕ) {i j : Fin (Δ + 2)} (hij : i ≠ j) {r : ℕ} (hr : r < Δ) :
   k0 ≤ skip2 k0 Δ i j r ∧ skip2 k0 Δ i j r ≤ k0 + Δ + 1 ∧
     skip2 k0 Δ i j r ≠ k0 + i.1 ∧ skip2 k0 Δ i j r ≠ k0 + j.1 := by
 have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
 have hlo : min i.1 j.1 < max i.1 j.1 := by omega
 have hhi : max i.1 j.1 ≤ Δ + 1 := by omega
 unfold skip2
 dsimp only
 split_ifs <;> omega
theorem two_edge_shift_exists {n Δ : ℕ} (hΔ : 2 ≤ Δ) (N : Finset (Fin n)) (hN : N.card = Δ)
   (y0 y1 : Fin n) (hy0 : y0 ∈ N) (hy1 : y1 ∈ N) (hy01 : y0 ≠ y1)
   (a : Fin n → ℕ) (A0 A1 k0 : ℕ)
   (hH1 : ∀ r : Fin (Δ + 2), A0 ≠ a y0 + (k0 + r.1))
   (hH2 : ∀ r : Fin (Δ + 2), A1 ≠ a y1 + (k0 + r.1))
   (hH3 : A0 + Δ + 6 ≤ A1)
   (hH4 : ∀ i j : Fin (Δ + 2), i ≠ j →
     let sumP := ∑ r ∈ range (Δ + 2), (k0 + r)
     let sv := sumP - (k0 + i.1) - (k0 + j.1)
     A0 + (k0 + i.1) < sv ∧
     ∀ x ∈ N,
       (a x + (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0)) +
         skip2 k0 Δ i j (rankIn N (fun z => a z + (if z = y0 then k0 + i.1 else 0) +
           (if z = y1 then k0 + j.1 else 0)) x) < sv) :
   ∃ i j : Fin (Δ + 2), i ≠ j ∧
     let aij : Fin n → ℕ := fun z =>
       a z + (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)
     let sij : Fin n → ℕ := fun x => aij x + skip2 k0 Δ i j (rankIn N aij x)
     let sw0 := A0 + (k0 + i.1)
     let sw1 := A1 + (k0 + j.1)
     let sv := (∑ r ∈ range (Δ + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1)
     sw0 ≠ sw1 ∧ sw0 ≠ sv ∧ sw1 ≠ sv ∧
     (∀ x ∈ N, sij x ≠ sw0 ∧ sij x ≠ sw1 ∧ sij x ≠ sv) := by
 classical
 let sumP := ∑ r ∈ range (Δ + 2), (k0 + r)
 let aij : Fin (Δ + 2) → Fin (Δ + 2) → Fin n → ℕ := fun i j z =>
   a z + (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)
 let sij : Fin (Δ + 2) → Fin (Δ + 2) → Fin n → ℕ := fun i j x =>
   aij i j x + skip2 k0 Δ i j (rankIn N (aij i j) x)
 let sw0 : Fin (Δ + 2) → ℕ := fun i => A0 + (k0 + i.1)
 let sw1 : Fin (Δ + 2) → ℕ := fun j => A1 + (k0 + j.1)
 let sv : Fin (Δ + 2) → Fin (Δ + 2) → ℕ := fun i j => sumP - (k0 + i.1) - (k0 + j.1)
 let Pairs : Finset (Fin (Δ + 2) × Fin (Δ + 2)) := univ.filter (fun p => p.1 ≠ p.2)
 have hPairs_card : Pairs.card = (Δ + 2) * (Δ + 1) := by
   have hdiag : (univ.filter (fun p : Fin (Δ + 2) × Fin (Δ + 2) => p.1 = p.2)).card = Δ + 2 := by
     have hbij : (univ.filter (fun p : Fin (Δ + 2) × Fin (Δ + 2) => p.1 = p.2)) =
         univ.image (fun i : Fin (Δ + 2) => (i, i)) := by
       ext ⟨i, j⟩
       simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
       exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨u, hu1, hu2⟩ => hu1.symm.trans hu2⟩
     rw [hbij, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ, Fintype.card_fin]
   have hunion : (univ.filter (fun p : Fin (Δ + 2) × Fin (Δ + 2) => p.1 = p.2)) ∪ Pairs = univ := by
     ext p; simp [Pairs, em]
   have hdisj : Disjoint (univ.filter (fun p : Fin (Δ + 2) × Fin (Δ + 2) => p.1 = p.2)) Pairs := by
     rw [Finset.disjoint_left]; intro p hp1 hp2
     exact (mem_filter.mp hp2).2 (mem_filter.mp hp1).2
   have htot := card_union_of_disjoint hdisj
   rw [hunion, hdiag, card_univ, Fintype.card_prod, Fintype.card_fin] at htot
   nlinarith
 have hsij_anti_i : ∀ i₁ i₂ j x, i₁ ≤ i₂ → x ∈ N → x ≠ y0 → sij i₂ j x ≤ sij i₁ j x := by
   intro i₁ i₂ j x hi hx hxy0
   have hxeq : aij i₂ j x = aij i₁ j x := by simp [aij, hxy0]
   have hge : ∀ z ∈ N, aij i₁ j z ≤ aij i₂ j z := by
     intro z _
     by_cases hzy : z = y0
     · have hi' : i₁.1 ≤ i₂.1 := hi; simp [aij, hzy]; omega
     · simp [aij, hzy]
   have hr := rankIn_mono_other N (aij i₁ j) (aij i₂ j) hxeq hge
   have hb1 : skip2 k0 Δ i₂ j (rankIn N (aij i₂ j) x) ≤
       skip2 k0 Δ i₂ j (rankIn N (aij i₁ j) x) := by
     rcases lt_or_eq_of_le hr with hlt | heq
     · exact le_of_lt (skip2_strictMono_r k0 Δ i₂ j hlt)
     · rw [heq]
   have hb2 := skip2_anti_i k0 Δ (j := j) hi (rankIn N (aij i₁ j) x)
   show aij i₂ j x + skip2 k0 Δ i₂ j (rankIn N (aij i₂ j) x) ≤
     aij i₁ j x + skip2 k0 Δ i₁ j (rankIn N (aij i₁ j) x)
   omega
 have hsij_anti_j : ∀ i j₁ j₂ x, j₁ ≤ j₂ → x ∈ N → x ≠ y1 → sij i j₂ x ≤ sij i j₁ x := by
   intro i j₁ j₂ x hj hx hxy1
   have hxeq : aij i j₂ x = aij i j₁ x := by simp [aij, hxy1]
   have hge : ∀ z ∈ N, aij i j₁ z ≤ aij i j₂ z := by
     intro z _
     by_cases hzy : z = y1
     · have hj' : j₁.1 ≤ j₂.1 := hj; simp [aij, hzy]; omega
     · simp [aij, hzy]
   have hr := rankIn_mono_other N (aij i j₁) (aij i j₂) hxeq hge
   have hb1 : skip2 k0 Δ i j₂ (rankIn N (aij i j₂) x) ≤
       skip2 k0 Δ i j₂ (rankIn N (aij i j₁) x) := by
     rcases lt_or_eq_of_le hr with hlt | heq
     · exact le_of_lt (skip2_strictMono_r k0 Δ i j₂ hlt)
     · rw [heq]
   have hb2 := skip2_anti_j k0 Δ (i := i) hj (rankIn N (aij i j₁) x)
   show aij i j₂ x + skip2 k0 Δ i j₂ (rankIn N (aij i j₂) x) ≤
     aij i j₁ x + skip2 k0 Δ i j₁ (rankIn N (aij i j₁) x)
   omega
 let N' : Finset (Fin n) := (N.erase y0).erase y1
 have hN'_card : N'.card = Δ - 2 := by
   dsimp only [N']
   have hy1' : y1 ∈ N.erase y0 := mem_erase.mpr ⟨hy01.symm, hy1⟩
   rw [card_erase_of_mem hy1', card_erase_of_mem hy0, hN]
   omega
 have hrank_bounds : ∀ i j x, x ∈ N' →
     rankIn N' a x ≤ rankIn N (aij i j) x ∧ rankIn N (aij i j) x ≤ rankIn N' a x + 2 := by
   intro i j x hx
   have hx_ne1 : x ≠ y1 := (mem_erase.mp hx).1
   have hx_ne0 : x ≠ y0 := (mem_erase.mp (mem_erase.mp hx).2).1
   have hax : aij i j x = a x := by simp [aij, hx_ne0, hx_ne1]
   let S_base := N'.filter (fun z => a z < a x ∨ (a z = a x ∧ z < x))
   let S_full := N.filter (fun z => aij i j z < aij i j x ∨ (aij i j z = aij i j x ∧ z < x))
   have hsub1 : S_base ⊆ S_full := by
     intro z hz
     simp only [S_base, S_full, mem_filter] at hz ⊢
     have hz1 : z ≠ y1 := (mem_erase.mp hz.1).1
     have hz0 : z ≠ y0 := (mem_erase.mp (mem_erase.mp hz.1).2).1
     have hzN : z ∈ N := (mem_erase.mp (mem_erase.mp hz.1).2).2
     have haz : aij i j z = a z := by simp [aij, hz0, hz1]
     rw [haz, hax]; exact ⟨hzN, hz.2⟩
   have hsub2 : S_full ⊆ S_base ∪ {y0, y1} := by
     intro z hz
     simp only [S_base, S_full, mem_filter, mem_union, mem_insert, mem_singleton] at hz ⊢
     by_cases hz0 : z = y0
     · right; left; exact hz0
     · by_cases hz1 : z = y1
       · right; right; exact hz1
       · left
         have hzN' : z ∈ N' := mem_erase.mpr ⟨hz1, mem_erase.mpr ⟨hz0, hz.1⟩⟩
         have haz : aij i j z = a z := by simp [aij, hz0, hz1]
         rw [haz, hax] at hz
         exact ⟨hzN', hz.2⟩
   refine ⟨card_le_card hsub1, ?_⟩
   have hle := card_le_card hsub2
   have hu := card_union_le S_base {y0, y1}
   have h2 : ({y0, y1} : Finset (Fin n)).card ≤ 2 := card_le_two
   change S_full.card ≤ S_base.card + 2
   omega
 let N0s : Finset (Fin n) := N'.filter (fun x => a x + rankIn N' a x ≤ A0 + Δ + 1)
 let N1s : Finset (Fin n) := N'.filter (fun x => A1 ≤ a x + rankIn N' a x + 4)
 have hDisj01 : Disjoint N0s N1s := by
   rw [Finset.disjoint_left]
   intro x hx0 hx1
   have h0 := (mem_filter.mp hx0).2
   have h1 := (mem_filter.mp hx1).2
   omega
 have hN01_card : N0s.card + N1s.card ≤ Δ - 2 := by
   have hsub : N0s ∪ N1s ⊆ N' := union_subset (filter_subset _ _) (filter_subset _ _)
   rw [← card_union_of_disjoint hDisj01]
   exact (card_le_card hsub).trans (by omega)
 let Bad0 : Finset (Fin (Δ + 2) × Fin (Δ + 2)) :=
   Pairs.filter (fun p => ∃ x ∈ N, sij p.1 p.2 x = sw0 p.1)
 let Bad1 : Finset (Fin (Δ + 2) × Fin (Δ + 2)) :=
   Pairs.filter (fun p => ∃ x ∈ N, sij p.1 p.2 x = sw1 p.2)
 let BadV : Finset (Fin (Δ + 2) × Fin (Δ + 2)) :=
   Pairs.filter (fun p => sw1 p.2 = sv p.1 p.2)
 have hBad0_card : Bad0.card ≤ (Δ + 2) * (N0s.card + 1) := by
   have hex : ∀ p ∈ Bad0, ∃ x ∈ insert y1 N0s, sij p.1 p.2 x = sw0 p.1 := by
     intro p hp
     obtain ⟨hpP, x, hxN, hxeq⟩ := mem_filter.mp hp
     have hij : p.1 ≠ p.2 := (mem_filter.mp hpP).2
     have hx_ne0 : x ≠ y0 := by
       intro hxy0
       rw [hxy0] at hxeq
       have hr_lt : rankIn N (aij p.1 p.2) y0 < Δ :=
         lt_of_lt_of_eq (rankIn_lt N (aij p.1 p.2) hy0) hN
       have hpool := skip2_mem_pool k0 Δ hij hr_lt
       have hA0_eq : A0 = a y0 + skip2 k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) y0) := by
         dsimp only [sij, sw0] at hxeq
         have hy0_val : aij p.1 p.2 y0 = a y0 + (k0 + p.1.1) := by
           dsimp only [aij]; rw [if_pos rfl, if_neg hy01, add_zero]
         rw [hy0_val] at hxeq
         omega
       let r_idx : Fin (Δ + 2) := ⟨skip2 k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) y0) - k0, by omega⟩
       exact hH1 r_idx (by dsimp [r_idx]; omega)
     by_cases hxy1 : x = y1
     · exact ⟨y1, mem_insert_self _ _, hxy1 ▸ hxeq⟩
     · have hxN' : x ∈ N' := mem_erase.mpr ⟨hxy1, mem_erase.mpr ⟨hx_ne0, hxN⟩⟩
       have hrb := hrank_bounds p.1 p.2 x hxN'
       have hsb := skip2_bounds k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) x)
       have hax : aij p.1 p.2 x = a x := by simp [aij, hx_ne0, hxy1]
       have hxN0s : x ∈ N0s := by
         refine mem_filter.mpr ⟨hxN', ?_⟩
         have hp1_le : p.1.1 ≤ Δ + 1 := by omega
         simp only [sij, sw0] at hxeq
         omega
       exact ⟨x, mem_insert_of_mem hxN0s, hxeq⟩
   let target : Finset (Fin (Δ + 2) × Fin n) := univ ×ˢ (insert y1 N0s)
   have hchoose : ∀ p : Fin (Δ + 2) × Fin (Δ + 2), p ∈ Bad0 →
       ∃ q ∈ target, q.1 = p.2 ∧ sij p.1 p.2 q.2 = sw0 p.1 := by
     intro p hp
     obtain ⟨x, hx, hxeq⟩ := hex p hp
     exact ⟨(p.2, x), mem_product.mpr ⟨mem_univ _, hx⟩, rfl, hxeq⟩
   let f : Fin (Δ + 2) × Fin (Δ + 2) → Fin (Δ + 2) × Fin n := fun p =>
     if h : p ∈ Bad0 then (p.2, Classical.choose (hex p h)) else (p.2, y1)
   have hf_maps : ∀ p ∈ Bad0, f p ∈ target := by
     intro p hp
     simp only [f, dif_pos hp]
     exact mem_product.mpr ⟨mem_univ _, (Classical.choose_spec (hex p hp)).1⟩
   have hf_inj : Set.InjOn f Bad0 := by
     intro p₁ hp₁ p₂ hp₂ hEq
     have hp₁' : p₁ ∈ Bad0 := hp₁
     have hp₂' : p₂ ∈ Bad0 := hp₂
     dsimp only [f] at hEq
     rw [dif_pos hp₁', dif_pos hp₂'] at hEq
     obtain ⟨hj_eq, hx_eq⟩ := Prod.mk.inj hEq
     set x := Classical.choose (hex p₁ hp₁)
     have hx_mem : x ∈ insert y1 N0s := (Classical.choose_spec (hex p₁ hp₁)).1
     have h1 : sij p₁.1 p₁.2 x = sw0 p₁.1 := (Classical.choose_spec (hex p₁ hp₁)).2
     have h2 : sij p₂.1 p₂.2 x = sw0 p₂.1 := by
       rw [hx_eq]; exact (Classical.choose_spec (hex p₂ hp₂)).2
     have hxN : x ∈ N := by
       rcases mem_insert.mp hx_mem with hxy | hx'
       · rw [hxy]; exact hy1
       · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp hx').1).2).2
     have hx_ne0 : x ≠ y0 := by
       rcases mem_insert.mp hx_mem with hxy | hx'
       · rw [hxy]; exact hy01.symm
       · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp hx').1).2).1
     have hi_eq : p₁.1 = p₂.1 := by
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · have hanti := hsij_anti_i p₁.1 p₂.1 p₁.2 x (le_of_lt hlt) hxN hx_ne0
         rw [← hj_eq] at h2
         have hlt' : p₁.1.1 < p₂.1.1 := hlt
         simp only [sw0] at h1 h2; omega
       · have hanti := hsij_anti_i p₂.1 p₁.1 p₁.2 x (le_of_lt hgt) hxN hx_ne0
         rw [← hj_eq] at h2
         have hgt' : p₂.1.1 < p₁.1.1 := hgt
         simp only [sw0] at h1 h2; omega
     exact Prod.ext hi_eq hj_eq
   have hc := card_le_card (show Bad0.image f ⊆ target by
     intro q hq; rcases mem_image.mp hq with ⟨p, hp, rfl⟩; exact hf_maps p hp)
   rw [card_image_of_injOn hf_inj] at hc
   have htc : target.card ≤ (Δ + 2) * (N0s.card + 1) := by
     simp only [target, card_product, card_univ, Fintype.card_fin]
     exact Nat.mul_le_mul_left _ (card_insert_le _ _)
   exact hc.trans htc
 have hBad1_card : Bad1.card ≤ (Δ + 2) * (N1s.card + 1) := by
   have hex : ∀ p ∈ Bad1, ∃ x ∈ insert y0 N1s, sij p.1 p.2 x = sw1 p.2 := by
     intro p hp
     obtain ⟨hpP, x, hxN, hxeq⟩ := mem_filter.mp hp
     have hij : p.1 ≠ p.2 := (mem_filter.mp hpP).2
     have hx_ne1 : x ≠ y1 := by
       intro hxy1
       rw [hxy1] at hxeq
       have hr_lt : rankIn N (aij p.1 p.2) y1 < Δ :=
         lt_of_lt_of_eq (rankIn_lt N (aij p.1 p.2) hy1) hN
       have hpool := skip2_mem_pool k0 Δ hij hr_lt
       have hA1_eq : A1 = a y1 + skip2 k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) y1) := by
         dsimp only [sij, sw1] at hxeq
         have hy1_val : aij p.1 p.2 y1 = a y1 + (k0 + p.2.1) := by
           dsimp only [aij]; rw [if_neg hy01.symm, add_zero, if_pos rfl]
         rw [hy1_val] at hxeq
         omega
       let r_idx : Fin (Δ + 2) := ⟨skip2 k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) y1) - k0, by omega⟩
       exact hH2 r_idx (by dsimp [r_idx]; omega)
     by_cases hxy0 : x = y0
     · exact ⟨y0, mem_insert_self _ _, hxy0 ▸ hxeq⟩
     · have hxN' : x ∈ N' := mem_erase.mpr ⟨hx_ne1, mem_erase.mpr ⟨hxy0, hxN⟩⟩
       have hrb := hrank_bounds p.1 p.2 x hxN'
       have hsb := skip2_bounds k0 Δ p.1 p.2 (rankIn N (aij p.1 p.2) x)
       have hax : aij p.1 p.2 x = a x := by simp [aij, hxy0, hx_ne1]
       have hxN1s : x ∈ N1s := by
         refine mem_filter.mpr ⟨hxN', ?_⟩
         simp only [sij, sw1] at hxeq
         omega
       exact ⟨x, mem_insert_of_mem hxN1s, hxeq⟩
   let target : Finset (Fin (Δ + 2) × Fin n) := univ ×ˢ (insert y0 N1s)
   let f : Fin (Δ + 2) × Fin (Δ + 2) → Fin (Δ + 2) × Fin n := fun p =>
     if h : p ∈ Bad1 then (p.1, Classical.choose (hex p h)) else (p.1, y0)
   have hf_maps : ∀ p ∈ Bad1, f p ∈ target := by
     intro p hp
     simp only [f, dif_pos hp]
     exact mem_product.mpr ⟨mem_univ _, (Classical.choose_spec (hex p hp)).1⟩
   have hf_inj : Set.InjOn f Bad1 := by
     intro p₁ hp₁ p₂ hp₂ hEq
     have hp₁' : p₁ ∈ Bad1 := hp₁
     have hp₂' : p₂ ∈ Bad1 := hp₂
     dsimp only [f] at hEq
     rw [dif_pos hp₁', dif_pos hp₂'] at hEq
     obtain ⟨hi_eq, hx_eq⟩ := Prod.mk.inj hEq
     set x := Classical.choose (hex p₁ hp₁)
     have hx_mem : x ∈ insert y0 N1s := (Classical.choose_spec (hex p₁ hp₁)).1
     have h1 : sij p₁.1 p₁.2 x = sw1 p₁.2 := (Classical.choose_spec (hex p₁ hp₁)).2
     have h2 : sij p₂.1 p₂.2 x = sw1 p₂.2 := by
       rw [hx_eq]; exact (Classical.choose_spec (hex p₂ hp₂)).2
     have hxN : x ∈ N := by
       rcases mem_insert.mp hx_mem with hxy | hx'
       · rw [hxy]; exact hy0
       · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp hx').1).2).2
     have hx_ne1 : x ≠ y1 := by
       rcases mem_insert.mp hx_mem with hxy | hx'
       · rw [hxy]; exact hy01
       · exact (mem_erase.mp (mem_filter.mp hx').1).1
     have hj_eq : p₁.2 = p₂.2 := by
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · have hanti := hsij_anti_j p₁.1 p₁.2 p₂.2 x (le_of_lt hlt) hxN hx_ne1
         rw [← hi_eq] at h2
         have hlt' : p₁.2.1 < p₂.2.1 := hlt
         simp only [sw1] at h1 h2; omega
       · have hanti := hsij_anti_j p₁.1 p₂.2 p₁.2 x (le_of_lt hgt) hxN hx_ne1
         rw [← hi_eq] at h2
         have hgt' : p₂.2.1 < p₁.2.1 := hgt
         simp only [sw1] at h1 h2; omega
     exact Prod.ext hi_eq hj_eq
   have hc := card_le_card (show Bad1.image f ⊆ target by
     intro q hq; rcases mem_image.mp hq with ⟨p, hp, rfl⟩; exact hf_maps p hp)
   rw [card_image_of_injOn hf_inj] at hc
   have htc : target.card ≤ (Δ + 2) * (N1s.card + 1) := by
     simp only [target, card_product, card_univ, Fintype.card_fin]
     exact Nat.mul_le_mul_left _ (card_insert_le _ _)
   exact hc.trans htc
 have hBadV_lt : BadV.card < Δ + 2 := by
   have hsumP_ge : ∀ i j : Fin (Δ + 2), i ≠ j → (k0 + i.1) + (k0 + j.1) ≤ sumP := by
     intro i j hij
     have hsub : ({i.1, j.1} : Finset ℕ) ⊆ range (Δ + 2) := by
       intro u hu
       simp only [mem_insert, mem_singleton, mem_range] at hu ⊢
       rcases hu with rfl | rfl <;> omega
     have hle := sum_le_sum_of_subset_of_nonneg (f := fun r => k0 + r) hsub (fun _ _ _ => Nat.zero_le _)
     rw [sum_pair (fun h => hij (Fin.ext h))] at hle
     exact hle
   have hinv : ∀ p₁ ∈ BadV, ∀ p₂ ∈ BadV, p₁.1.1 + 2 * p₁.2.1 = p₂.1.1 + 2 * p₂.2.1 := by
     intro p₁ hp₁ p₂ hp₂
     have h1P := (mem_filter.mp hp₁).1; have h1 := (mem_filter.mp hp₁).2
     have h2P := (mem_filter.mp hp₂).1; have h2 := (mem_filter.mp hp₂).2
     have hg1 := hsumP_ge p₁.1 p₁.2 (mem_filter.mp h1P).2
     have hg2 := hsumP_ge p₂.1 p₂.2 (mem_filter.mp h2P).2
     simp only [sw1, sv] at h1 h2
     omega
   have hdiv_inj : Set.InjOn (fun p : Fin (Δ + 2) × Fin (Δ + 2) => p.1.1 / 2) BadV := by
     intro p₁ hp₁ p₂ hp₂ hEq
     dsimp only at hEq
     have hi := hinv p₁ hp₁ p₂ hp₂
     have h1 : p₁.1.1 = p₂.1.1 := by omega
     have h2 : p₁.2.1 = p₂.2.1 := by omega
     exact Prod.ext (Fin.ext h1) (Fin.ext h2)
   have hsub : BadV.image (fun p => p.1.1 / 2) ⊆ range ((Δ + 3) / 2) := by
     intro q hq
     rcases mem_image.mp hq with ⟨p, _, rfl⟩
     simp only [mem_range]
     have hp1 : p.1.1 < Δ + 2 := p.1.2
     omega
   have hc := card_le_card hsub
   rw [card_image_of_injOn hdiv_inj, card_range] at hc
   omega
 have hUnion_lt : (Bad0 ∪ Bad1 ∪ BadV).card < Pairs.card := by
   have h1 := card_union_le (Bad0 ∪ Bad1) BadV
   have h2 := card_union_le Bad0 Bad1
   have hsum_bad : Bad0.card + Bad1.card ≤ (Δ + 2) * Δ := by
     calc Bad0.card + Bad1.card
         ≤ (Δ + 2) * (N0s.card + 1) + (Δ + 2) * (N1s.card + 1) := Nat.add_le_add hBad0_card hBad1_card
       _ = (Δ + 2) * (N0s.card + N1s.card + 2) := by ring
       _ ≤ (Δ + 2) * Δ := Nat.mul_le_mul_left _ (by omega)
   rw [hPairs_card]
   nlinarith
 have hDiff_ne : (Pairs \ (Bad0 ∪ Bad1 ∪ BadV)).Nonempty := by
   apply card_pos.mp
   have hsub : Bad0 ∪ Bad1 ∪ BadV ⊆ Pairs :=
     union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
   have hadd := Finset.card_sdiff_add_card_eq_card hsub
   omega
 obtain ⟨⟨i, j⟩, hij_mem⟩ := hDiff_ne
 rw [mem_sdiff] at hij_mem
 obtain ⟨hP, hNotBad⟩ := hij_mem
 have hij : i ≠ j := (mem_filter.mp hP).2
 have hNot0 : (i, j) ∉ Bad0 := fun h => hNotBad (mem_union_left _ (mem_union_left _ h))
 have hNot1 : (i, j) ∉ Bad1 := fun h => hNotBad (mem_union_left _ (mem_union_right _ h))
 have hNotV : (i, j) ∉ BadV := fun h => hNotBad (mem_union_right _ h)
 have h4 := hH4 i j hij
 refine ⟨i, j, hij, ?_, ?_, ?_, ?_⟩
 ·
   have hi_le : i.1 ≤ Δ + 1 := by omega
   show A0 + (k0 + i.1) ≠ A1 + (k0 + j.1); omega
 ·
   exact ne_of_lt h4.1
 ·
   intro h; exact hNotV (mem_filter.mpr ⟨hP, h⟩)
 · intro x hx
   refine ⟨?_, ?_, ?_⟩
   · intro h; exact hNot0 (mem_filter.mpr ⟨hP, x, hx, h⟩)
   · intro h; exact hNot1 (mem_filter.mpr ⟨hP, x, hx, h⟩)
   · exact ne_of_lt (h4.2 x hx)
end RankEngine
section GraphWiring
def outEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
   Finset (Sym2 (Fin n)) :=
 G.edgeFinset \ G.incidenceFinset v
def outInc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) :
   Finset (Sym2 (Fin n)) :=
 (outEdges G v).filter (fun e => u ∈ e)
def outSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
   (f : Sym2 (Fin n) → ℕ) (u : Fin n) : ℕ :=
 ∑ e ∈ outInc G v u, f e
lemma incidenceFinset_subset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) : G.incidenceFinset v ⊆ G.edgeFinset := by
 intro e he
 rw [mem_incidenceFinset] at he
 rw [mem_edgeFinset]
 exact he.1
lemma edgeFinset_card_eq_out_add_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) : G.edgeFinset.card = (outEdges G v).card + G.degree v := by
 unfold outEdges
 have hsub := incidenceFinset_subset_edgeFinset G v
 have h1 := Finset.card_sdiff_add_card_eq_card hsub
 rw [G.card_incidenceFinset_eq_degree v] at h1
 omega
lemma adj_of_mem_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
   {v x : Fin n} (h : x ∈ G.neighborFinset v) : G.Adj v x := by
 rwa [mem_neighborFinset] at h
lemma mem_neighbor_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
   {v x : Fin n} (h : G.Adj v x) : x ∈ G.neighborFinset v := by
 rwa [mem_neighborFinset]
lemma adj_of_mem_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)}
   {a b : Fin n} (h : s(a, b) ∈ G.edgeSet) : G.Adj a b := by
 rwa [mem_edgeSet] at h
lemma mem_edgeSet_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
   {a b : Fin n} (h : G.Adj a b) : s(a, b) ∈ G.edgeSet := by
 rwa [mem_edgeSet]
lemma mem_incidenceFinset_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (e : Sym2 (Fin n)) :
   e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
 rw [mem_incidenceFinset]; rfl
lemma mem_incidenceFinset_iff_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (e : Sym2 (Fin n)) :
   e ∈ G.incidenceFinset v ↔ ∃ x ∈ G.neighborFinset v, e = s(v, x) := by
 rw [mem_incidenceFinset_iff]
 constructor
 · rintro ⟨he, hv⟩
   rcases Sym2.mem_iff_exists.mp hv with ⟨x, rfl⟩
   exact ⟨x, mem_neighbor_of_adj (adj_of_mem_edgeSet he), rfl⟩
 · rintro ⟨x, hx, rfl⟩
   exact ⟨mem_edgeSet_of_adj (adj_of_mem_neighbor hx), Sym2.mem_mk_left v x⟩
lemma sym2_pair_eq_right {α : Type*} {v x y : α} (hvx : v ≠ x) (h : s(v, x) = s(v, y)) :
   x = y := by
 rw [Sym2.eq_iff] at h
 rcases h with ⟨_, hxy⟩ | ⟨_, hxv⟩
 · exact hxy
 · exact absurd hxv.symm hvx
lemma incidenceFinset_eq_image_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) : G.incidenceFinset v = (G.neighborFinset v).image (fun x => s(v, x)) := by
 ext e
 rw [mem_incidenceFinset_iff_neighbor, mem_image]
 tauto
lemma vSum_center {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (l : Sym2 (Fin n) → ℕ) (v : Fin n) :
   vSum G l v = ∑ x ∈ G.neighborFinset v, l s(v, x) := by
 unfold vSum
 rw [incidenceFinset_eq_image_neighbor G v, Finset.sum_image]
 intro x hx y hy hEq
 have hvx : v ≠ x := G.ne_of_adj (adj_of_mem_neighbor hx)
 exact sym2_pair_eq_right hvx hEq
lemma incidenceFinset_neighbor_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) {x : Fin n} (hx : x ∈ G.neighborFinset v) :
   G.incidenceFinset x = insert s(v, x) (outInc G v x) ∧ s(v, x) ∉ outInc G v x := by
 have hvx : G.Adj v x := adj_of_mem_neighbor hx
 have hnot : s(v, x) ∉ outInc G v x := by
   simp only [outInc, outEdges, mem_filter, mem_sdiff, mem_incidenceFinset_iff]
   intro h
   exact h.1.2 ⟨mem_edgeSet_of_adj hvx, Sym2.mem_mk_left v x⟩
 refine ⟨?_, hnot⟩
 ext e
 simp only [mem_insert, outInc, outEdges, mem_filter, mem_sdiff, mem_incidenceFinset_iff,
   mem_edgeFinset]
 constructor
 · rintro ⟨he, hxe⟩
   by_cases hve : v ∈ e
   · left
     rcases Sym2.mem_iff_exists.mp hve with ⟨y, rfl⟩
     have hxy : x = y := by
       rcases Sym2.mem_iff.mp hxe with rfl | rfl
       · exact absurd rfl (G.ne_of_adj hvx)
       · rfl
     rw [hxy]
   · right
     exact ⟨⟨he, fun h => hve h.2⟩, hxe⟩
 · rintro (rfl | ⟨⟨he, _⟩, hxe⟩)
   · exact ⟨mem_edgeSet_of_adj hvx, Sym2.mem_mk_right v x⟩
   · exact ⟨he, hxe⟩
lemma vSum_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (l : Sym2 (Fin n) → ℕ) (v : Fin n) {x : Fin n} (hx : x ∈ G.neighborFinset v) :
   vSum G l x = outSum G v l x + l s(v, x) := by
 unfold vSum outSum
 obtain ⟨hsplit, hnot⟩ := incidenceFinset_neighbor_split G v hx
 rw [hsplit, sum_insert hnot, add_comm]
lemma outInc_card_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) {x : Fin n} (hx : x ∈ G.neighborFinset v) :
   (outInc G v x).card = G.degree x - 1 := by
 obtain ⟨hsplit, hnot⟩ := incidenceFinset_neighbor_split G v hx
 have h1 := G.card_incidenceFinset_eq_degree x
 rw [hsplit, card_insert_of_notMem hnot] at h1
 omega
lemma incidenceFinset_nonneighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) {w : Fin n} (hwv : w ≠ v) (hwN : w ∉ G.neighborFinset v) :
   G.incidenceFinset w = outInc G v w := by
 ext e
 simp only [outInc, outEdges, mem_filter, mem_sdiff, mem_incidenceFinset_iff, mem_edgeFinset]
 constructor
 · rintro ⟨he, hwe⟩
   refine ⟨⟨he, ?_⟩, hwe⟩
   rintro ⟨_, hve⟩
   rcases Sym2.mem_iff_exists.mp hve with ⟨y, rfl⟩
   rcases Sym2.mem_iff.mp hwe with rfl | rfl
   · exact hwv rfl
   · exact hwN (mem_neighbor_of_adj (adj_of_mem_edgeSet he))
 · rintro ⟨⟨he, _⟩, hwe⟩
   exact ⟨he, hwe⟩
lemma vSum_nonneighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (l : Sym2 (Fin n) → ℕ) (v : Fin n) {w : Fin n} (hwv : w ≠ v) (hwN : w ∉ G.neighborFinset v) :
   vSum G l w = outSum G v l w := by
 unfold vSum outSum
 rw [incidenceFinset_nonneighbor G v hwv hwN]
lemma outInc_card_nonneighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) {w : Fin n} (hwv : w ≠ v) (hwN : w ∉ G.neighborFinset v) :
   (outInc G v w).card = G.degree w := by
 rw [← incidenceFinset_nonneighbor G v hwv hwN, G.card_incidenceFinset_eq_degree w]
lemma outSum_congr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
   {f g : Sym2 (Fin n) → ℕ} (h : ∀ e ∈ outEdges G v, f e = g e) (u : Fin n) :
   outSum G v f u = outSum G v g u := by
 unfold outSum
 apply sum_congr rfl
 intro e he
 exact h e (mem_filter.mp he).1
lemma exists_star_sorted_labelling {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (f_out : Sym2 (Fin n) → ℕ) (b : ℕ → ℕ)
   (hRange : ((outEdges G v).image f_out) ∪ ((range (G.degree v)).image b) =
     Icc 1 G.edgeFinset.card) :
   ∃ l : Sym2 (Fin n) → ℕ,
     Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
     vSum G l v = ∑ j ∈ range (G.degree v), b j ∧
     (∀ x ∈ G.neighborFinset v,
       vSum G l x = outSum G v f_out x +
         b (rankIn (G.neighborFinset v) (outSum G v f_out) x)) ∧
     (∀ w : Fin n, w ≠ v → w ∉ G.neighborFinset v →
       vSum G l w = outSum G v f_out w) := by
 classical
 let N := G.neighborFinset v
 let a := outSum G v f_out
 let l : Sym2 (Fin n) → ℕ := fun e =>
   if h : ∃ x ∈ N, e = s(v, x) then b (rankIn N a (Classical.choose h)) else f_out e
 have hl_star : ∀ x ∈ N, l s(v, x) = b (rankIn N a x) := by
   intro x hx
   have hex : ∃ z ∈ N, s(v, x) = s(v, z) := ⟨x, hx, rfl⟩
   dsimp only [l]
   rw [dif_pos hex]
   have hch := Classical.choose_spec hex
   have hvx : v ≠ x := G.ne_of_adj (adj_of_mem_neighbor hx)
   have heq : x = Classical.choose hex := sym2_pair_eq_right hvx hch.2
   rw [← heq]
 have hl_out : ∀ e ∈ outEdges G v, l e = f_out e := by
   intro e he
   have hnot : ¬ ∃ x ∈ N, e = s(v, x) := by
     intro hex
     have hinc : e ∈ G.incidenceFinset v := (mem_incidenceFinset_iff_neighbor G v e).mpr hex
     exact (mem_sdiff.mp he).2 hinc
   dsimp only [l]
   rw [dif_neg hnot]
 have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
 have hrank_bij := rankIn_bijOn N a
 rw [hNcard] at hrank_bij
 have hEdgeImg : G.edgeFinset.image l = Icc 1 G.edgeFinset.card := by
   have hpart : G.edgeFinset = outEdges G v ∪ G.incidenceFinset v := by
     unfold outEdges
     rw [sdiff_union_of_subset (incidenceFinset_subset_edgeFinset G v)]
   conv_lhs => rw [hpart]
   rw [image_union, ← hRange]
   congr 1
   · ext y; simp only [mem_image]
     exact ⟨fun ⟨e, he, hle⟩ => ⟨e, he, hl_out e he ▸ hle⟩,
            fun ⟨e, he, hfe⟩ => ⟨e, he, (hl_out e he).trans hfe⟩⟩
   · ext y; simp only [mem_image]
     constructor
     · rintro ⟨e, he, rfl⟩
       obtain ⟨x, hx, rfl⟩ := (mem_incidenceFinset_iff_neighbor G v e).mp he
       refine ⟨rankIn N a x, ?_, (hl_star x hx).symm⟩
       exact hrank_bij.mapsTo hx
     · rintro ⟨j, hj, rfl⟩
       obtain ⟨x, hx, hrx⟩ := hrank_bij.surjOn hj
       refine ⟨s(v, x), (mem_incidenceFinset_iff_neighbor G v _).mpr ⟨x, hx, rfl⟩, ?_⟩
       rw [hl_star x hx, hrx]
 have hInjOn_edge : Set.InjOn l (G.edgeFinset : Set (Sym2 (Fin n))) := by
   apply Finset.injOn_of_card_image_eq
   rw [hEdgeImg, Nat.card_Icc]
   omega
 have hBij : Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
   have hset : (G.edgeFinset : Set (Sym2 (Fin n))) = G.edgeSet := by
     ext e; simp
   refine ⟨?_, ?_, ?_⟩
   · intro e he
     have he' : e ∈ G.edgeFinset := by rw [mem_edgeFinset]; exact he
     have hmem : l e ∈ G.edgeFinset.image l := mem_image_of_mem l he'
     rw [hEdgeImg, mem_Icc] at hmem
     exact hmem
   · rwa [← hset]
   · intro y hy
     have hy' : y ∈ Icc 1 G.edgeFinset.card := mem_Icc.mpr hy
     rw [← hEdgeImg] at hy'
     rcases mem_image.mp hy' with ⟨e, he, rfl⟩
     exact ⟨e, mem_edgeFinset.mp he, rfl⟩
 refine ⟨l, hBij, ?_, ?_, ?_⟩
 ·
   rw [vSum_center]
   have h1 : ∑ x ∈ N, l s(v, x) = ∑ x ∈ N, b (rankIn N a x) :=
     sum_congr rfl (fun x hx => hl_star x hx)
   rw [h1]
   exact Finset.sum_nbij (rankIn N a) (fun x hx => hrank_bij.mapsTo hx)
     hrank_bij.injOn (fun j hj => by
       obtain ⟨x, hx, hrx⟩ := hrank_bij.surjOn hj; exact ⟨x, hx, hrx⟩)
     (fun _ _ => rfl)
 · intro x hx
   rw [vSum_neighbor G l v hx, hl_star x hx, outSum_congr G v hl_out x]
 · intro w hwv hwN
   rw [vSum_nonneighbor G l v hwv hwN, outSum_congr G v hl_out w]
lemma star_sorted_neighbor_ne {n : ℕ} (N : Finset (Fin n)) (a : Fin n → ℕ) (b : ℕ → ℕ)
   (hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < N.card → b j₁ < b j₂)
   {x z : Fin n} (hx : x ∈ N) (hz : z ∈ N) (hxz : x ≠ z) :
   a x + b (rankIn N a x) ≠ a z + b (rankIn N a z) := by
 have hne : rankIn N a x ≠ rankIn N a z := fun h => hxz (rankIn_injOn N a hx hz h)
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have ha : a x ≤ a z := lex_of_rankIn_lt N a hx hz hlt
   have hb : b (rankIn N a x) < b (rankIn N a z) := hStarMono _ _ hlt (rankIn_lt N a hz)
   omega
 · have ha : a z ≤ a x := lex_of_rankIn_lt N a hz hx hgt
   have hb : b (rankIn N a z) < b (rankIn N a x) := hStarMono _ _ hgt (rankIn_lt N a hx)
   omega
lemma exists_consecutive_labelling {α : Type*} [DecidableEq α] (s : Finset α) (a₀ : ℕ) :
   ∃ f : α → ℕ, Set.InjOn f s ∧ s.image f = Ico a₀ (a₀ + s.card) := by
 classical
 let e : s ≃ Fin s.card := s.equivFin
 let f : α → ℕ := fun x => if h : x ∈ s then a₀ + (e ⟨x, h⟩).1 else 0
 have hinj : Set.InjOn f s := by
   intro x hx y hy hEq
   have hx' : x ∈ s := hx; have hy' : y ∈ s := hy
   dsimp only [f] at hEq
   rw [dif_pos hx', dif_pos hy'] at hEq
   have hval : (e ⟨x, hx'⟩).1 = (e ⟨y, hy'⟩).1 := by omega
   have hsub : (⟨x, hx'⟩ : s) = ⟨y, hy'⟩ := e.injective (Fin.ext hval)
   exact congrArg Subtype.val hsub
 have himg : s.image f = Ico a₀ (a₀ + s.card) := by
   ext m
   simp only [mem_image, mem_Ico]
   constructor
   · rintro ⟨x, hx, rfl⟩
     dsimp only [f]; rw [dif_pos hx]
     have := (e ⟨x, hx⟩).2
     omega
   · rintro ⟨h1, h2⟩
     let idx : Fin s.card := ⟨m - a₀, by omega⟩
     let x := e.symm idx
     refine ⟨x.1, x.2, ?_⟩
     dsimp only [f]; rw [dif_pos x.2]
     have : e ⟨x.1, x.2⟩ = idx := e.apply_symm_apply idx
     rw [this]
     dsimp only [idx]; omega
 exact ⟨f, hinj, himg⟩
end GraphWiring
section BaseAndSmallR
lemma antimagic_of_n_le_two {n : ℕ} (hn : n ≤ 2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (hNotK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
   Antimagic G := by
 have hne : Nonempty (Fin n) := hConn.nonempty
 interval_cases n
 · exfalso; exact Fin.elim0 (Classical.arbitrary (Fin 0))
 · refine antimagic_of_dec G (fun _ => 0) ?_ ?_
   · have hEmpty : G.edgeSet = ∅ := by
       ext e; simp only [Set.mem_empty_iff_false, iff_false]
       induction e using Sym2.ind with
       | _ a b =>
         intro h
         have hab : a = b := Subsingleton.elim a b
         rw [hab] at h
         exact absurd rfl (G.ne_of_adj (adj_of_mem_edgeSet h))
     have hcard0 : G.edgeFinset.card = 0 := by
       rw [card_eq_zero, eq_empty_iff_forall_notMem]
       intro e he
       rw [mem_edgeFinset, hEmpty] at he
       exact he
     rw [hEmpty, hcard0]
     simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
   · intro u w huw; exact absurd (Subsingleton.elim u w) huw
 · exfalso
   apply hNotK2
   refine ⟨⟨Equiv.refl (Fin 2), ?_⟩⟩
   intro a b
   simp only [Equiv.refl_apply, top_adj]
   constructor
   · intro hab
     have hreach : G.Reachable a b := hConn a b
     obtain ⟨p⟩ := hreach
     by_contra hnot
     have hstep : ∃ c, G.Adj a c := by
       cases p with
       | nil => exact absurd rfl hab
       | cons h _ => exact ⟨_, h⟩
     obtain ⟨c, hac⟩ := hstep
     have hca : c ≠ a := (G.ne_of_adj hac).symm
     have hcb : c = b := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
     rw [hcb] at hac
     exact hnot hac
   · exact G.ne_of_adj
lemma antimagic_of_deg_eq_pred {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hv : G.degree v = n - 1) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 have hNcard : N.card = n - 1 := by rw [G.card_neighborFinset_eq_degree v, hv]
 have hΔ : 2 ≤ G.degree v := by omega
 let k := (outEdges G v).card
 obtain ⟨f_out, hOutInj, hOutImg⟩ := exists_consecutive_labelling (outEdges G v) 1
 let b : ℕ → ℕ := fun j => k + 1 + j
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < G.degree v → b j₁ < b j₂ := by
   intro j₁ j₂ h _; dsimp only [b]; omega
 have hStarImg : (range (G.degree v)).image b = Ico (k + 1) (k + 1 + G.degree v) := by
   ext m; simp only [mem_image, mem_range, mem_Ico, b]
   constructor
   · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
   · rintro ⟨h1, h2⟩; exact ⟨m - (k + 1), by omega, by omega⟩
 have hRange : ((outEdges G v).image f_out) ∪ ((range (G.degree v)).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [hOutImg, hStarImg, edgeFinset_card_eq_out_add_deg G v]
   ext m; simp only [mem_union, mem_Ico, mem_Icc]; omega
 obtain ⟨l, hBij, hvSum, hxSum, _⟩ :=
   exists_star_sorted_labelling G v f_out b hRange
 have hAllN : ∀ u : Fin n, u ≠ v → u ∈ N := by
   intro u huv
   have hsub : N ⊆ univ.erase v := by
     intro x hx
     exact mem_erase.mpr ⟨(G.ne_of_adj (adj_of_mem_neighbor hx)).symm, mem_univ _⟩
   have hcard_eq : N.card = (univ.erase v).card := by
     rw [hNcard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
   have hEq := eq_of_subset_of_card_le hsub (by omega)
   rw [hEq]
   exact mem_erase.mpr ⟨huv, mem_univ _⟩
 have hx_lt_v : ∀ x ∈ N, vSum G l x < vSum G l v := by
   intro x hx
   rw [hxSum x hx, hvSum]
   have hdeg_le : G.degree x ≤ G.degree v := by
     have h1 := G.degree_lt_card_verts x
     rw [Fintype.card_fin] at h1; omega
   have hout_card : (outInc G v x).card ≤ G.degree v - 1 := by
     rw [outInc_card_neighbor G v hx]; omega
   have hout_le : outSum G v f_out x ≤ (G.degree v - 1) * k := by
     unfold outSum
     have hle : ∀ e ∈ outInc G v x, f_out e ≤ k := by
       intro e he
       have he_out : e ∈ outEdges G v := (mem_filter.mp he).1
       have hmem : f_out e ∈ (outEdges G v).image f_out := mem_image_of_mem f_out he_out
       rw [hOutImg, mem_Ico] at hmem; omega
     calc ∑ e ∈ outInc G v x, f_out e
         ≤ ∑ _e ∈ outInc G v x, k := sum_le_sum hle
       _ = (outInc G v x).card * k := by simp
       _ ≤ (G.degree v - 1) * k := Nat.mul_le_mul_right k hout_card
   have hb_le : b (rankIn N (outSum G v f_out) x) ≤ k + G.degree v := by
     have hr : rankIn N (outSum G v f_out) x < G.degree v :=
       lt_of_lt_of_eq (rankIn_lt N _ hx) (G.card_neighborFinset_eq_degree v)
     dsimp only [b]; omega
   have hsv2 := two_mul_sum_range_add (G.degree v) (k + 1)
   have hsum_eq : ∑ j ∈ range (G.degree v), b j = ∑ j ∈ range (G.degree v), (k + 1 + j) := rfl
   rw [hsum_eq]
   have hd_pos : 1 ≤ G.degree v := by omega
   zify [hd_pos] at hout_le hsv2 ⊢
   nlinarith
 refine antimagic_of_dec G l hBij ?_
 intro u w huw
 by_cases huv : u = v
 · subst huv
   exact (ne_of_lt (hx_lt_v w (hAllN w huw.symm))).symm
 · by_cases hwv : w = v
   · subst hwv
     exact ne_of_lt (hx_lt_v u (hAllN u huv))
   · have huN := hAllN u huv
     have hwN := hAllN w hwv
     rw [hxSum u huN, hxSum w hwN]
     exact star_sorted_neighbor_ne N _ b (by
       intro j₁ j₂ hlt hlt'; rw [G.card_neighborFinset_eq_degree v] at hlt'; exact hStarMono j₁ j₂ hlt hlt')
       huN hwN huw
lemma arith_one_shift_sv_gt_y {Δ k t a b sv : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (ht : t ≤ Δ)
   (ha : a ≤ (Δ - 2) * (k - 1)) (hb : b ≤ k + Δ - (if t = Δ then 1 else 0))
   (hsv : 2 * sv + 2 * (k + t) = 2 * (Δ + 1) * k + (Δ + 1) * Δ) :
   a + (k + t) + b < sv := by
 have h1 : 2 ≤ Δ := by omega
 split_ifs at hb with hteq
 · subst hteq
   have h2 : 1 ≤ k + t := by omega
   zify [h1, hk, h2] at ha hb hsv ⊢
   nlinarith
 · have ht_lt : t + 1 ≤ Δ := by omega
   have hb' : b ≤ k + Δ := by omega
   zify [h1, hk] at ha hb' ht_lt hsv ⊢
   nlinarith
lemma arith_one_shift_sv_gt_N {Δ k t a b sv : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (ht : t ≤ Δ)
   (ha : a ≤ (Δ - 1) * (k - 1)) (hb : b ≤ k + Δ)
   (hsv : 2 * sv + 2 * (k + t) = 2 * (Δ + 1) * k + (Δ + 1) * Δ) :
   a + b < sv := by
 have h1 : 1 ≤ Δ := by omega
 zify [h1, hk] at ha hb ht hsv ⊢
 nlinarith
lemma arith_one_shift_sv_gt_w {Δ k t a sv : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (ht : t ≤ Δ)
   (ha : a ≤ (Δ - 1) * (k - 1))
   (hsv : 2 * sv + 2 * (k + t) = 2 * (Δ + 1) * k + (Δ + 1) * Δ) :
   a + (k + t) < sv := by
 have h1 : 1 ≤ Δ := by omega
 zify [h1, hk] at ha ht hsv ⊢
 nlinarith
lemma arith_one_shift_sv_gt_other {Δ k t a sv : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (ht : t ≤ Δ)
   (ha : a ≤ Δ * (k - 1))
   (hsv : 2 * sv + 2 * (k + t) = 2 * (Δ + 1) * k + (Δ + 1) * Δ) :
   a < sv := by
 zify [hk] at ha ht hsv ⊢
 nlinarith
lemma exists_one_edge_shift_labelling {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 4 ≤ G.degree v)
   (w y : Fin n) (hwv : w ≠ v) (hwN : w ∉ G.neighborFinset v)
   (hyN : y ∈ G.neighborFinset v) (hwy : G.Adj w y)
   (f_fixed : Sym2 (Fin n) → ℕ)
   (hFixInj : Set.InjOn f_fixed ((outEdges G v).erase s(w, y)))
   (hFixImg : ((outEdges G v).erase s(w, y)).image f_fixed = Ico 1 (outEdges G v).card) :
   ∃ l : Sym2 (Fin n) → ℕ,
     Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
     (∀ u : Fin n, u ≠ v → vSum G l u < vSum G l v) ∧
     (∀ x ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset v, x ≠ z → vSum G l x ≠ vSum G l z) ∧
     (∀ x ∈ G.neighborFinset v, vSum G l w ≠ vSum G l x) ∧
     (∀ x ∈ G.neighborFinset v, (outEdges G v).card +
       (if x = y then (outEdges G v).card else 0) +
       (∑ e ∈ (outInc G v x).erase s(w, y), f_fixed e) ≤ vSum G l x) ∧
     (outEdges G v).card + (∑ e ∈ (outInc G v w).erase s(w, y), f_fixed e) ≤ vSum G l w ∧
     (∀ u : Fin n, u ≠ v → u ≠ w → u ∉ G.neighborFinset v →
       vSum G l u = ∑ e ∈ outInc G v u, f_fixed e) := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let k := (outEdges G v).card
 let e_star : Sym2 (Fin n) := s(w, y)
 have he_star_out : e_star ∈ outEdges G v := by
   simp only [outEdges, e_star, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hwy, ?_⟩
   rintro ⟨_, hv_mem⟩
   rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hwv rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hyN) rfl
 have hk_pos : 1 ≤ k := card_pos.mpr ⟨e_star, he_star_out⟩
 have hFixLe : ∀ e ∈ (outEdges G v).erase e_star, f_fixed e ≤ k - 1 := by
   intro e he
   have hmem : f_fixed e ∈ ((outEdges G v).erase e_star).image f_fixed := mem_image_of_mem _ he
   rw [hFixImg, mem_Ico] at hmem; omega
 let a_base : Fin n → ℕ := fun u => ∑ e ∈ (outInc G v u).erase e_star, f_fixed e
 let p : Fin (Δ + 1) → ℕ := fun r => k + r.1
 have hp : StrictMono p := fun r₁ r₂ h => by
   dsimp only [p]; have : r₁.1 < r₂.1 := h; omega
 obtain ⟨t, ht_good⟩ := one_edge_shift_exists N (G.card_neighborFinset_eq_degree v)
   y hyN a_base (a_base w) p hp
 let f_out : Sym2 (Fin n) → ℕ := fun e => if e = e_star then k + t.1 else f_fixed e
 let b : ℕ → ℕ := skip1 p t
 have hOutImg : (outEdges G v).image f_out = insert (k + t.1) (Ico 1 k) := by
   have hsplit : outEdges G v = insert e_star ((outEdges G v).erase e_star) :=
     (insert_erase he_star_out).symm
   rw [hsplit, image_insert]
   have h1 : f_out e_star = k + t.1 := if_pos rfl
   have h2 : ((outEdges G v).erase e_star).image f_out = Ico 1 k := by
     rw [← hFixImg]
     apply image_congr
     intro e he
     exact if_neg (ne_of_mem_erase he)
   rw [h1, h2]
 have hOutInj : Set.InjOn f_out (outEdges G v) := by
   apply Finset.injOn_of_card_image_eq
   rw [hOutImg, card_insert_of_notMem (by simp [mem_Ico]), Nat.card_Ico]
   omega
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ :=
   fun _ _ h1 h2 => skip1_strictMono_j hp t h1 h2
 have hStarImg : (range Δ).image b = (Ico k (k + Δ + 1)).erase (k + t.1) := by
   ext m
   simp only [mem_image, mem_range, mem_erase, mem_Ico, b]
   constructor
   · rintro ⟨j, hj, rfl⟩
     refine ⟨skip1_ne_self hp t hj, ?_, ?_⟩
     · unfold skip1; rw [dif_pos hj]; split_ifs <;> dsimp [p] <;> omega
     · unfold skip1; rw [dif_pos hj]; split_ifs <;> dsimp [p] <;> omega
   · rintro ⟨hne, h1, h2⟩
     by_cases hlt : m < k + t.1
     · refine ⟨m - k, by omega, ?_⟩
       unfold skip1; rw [dif_pos (by omega), dif_pos (by omega)]; dsimp [p]; omega
     · refine ⟨m - k - 1, by omega, ?_⟩
       unfold skip1; rw [dif_pos (by omega), dif_neg (by omega)]; dsimp [p]; omega
 have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [hOutImg, hStarImg, edgeFinset_card_eq_out_add_deg G v]
   ext m
   simp only [mem_union, mem_insert, mem_erase, mem_Ico, mem_Icc]
   have ht_le : t.1 ≤ Δ := by omega
   omega
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ :=
   exists_star_sorted_labelling G v f_out b hRange
 have houtSum_eq : ∀ u : Fin n,
     outSum G v f_out u = a_base u + (if u = w ∨ u = y then k + t.1 else 0) := by
   intro u
   unfold outSum a_base
   by_cases hu : u = w ∨ u = y
   · have he_in : e_star ∈ outInc G v u := by
       refine mem_filter.mpr ⟨he_star_out, ?_⟩
       rcases hu with rfl | rfl
       · exact Sym2.mem_mk_left _ _
       · exact Sym2.mem_mk_right _ _
     rw [← add_sum_erase _ _ he_in, if_pos hu, add_comm]
     congr 1
     · apply sum_congr rfl; intro e he; exact if_neg (ne_of_mem_erase he)
     · exact if_pos rfl
   · have he_not : e_star ∉ outInc G v u := by
       intro h
       have hmem : u ∈ s(w, y) := (mem_filter.mp h).2
       rw [Sym2.mem_iff] at hmem
       exact hu hmem
     rw [if_neg hu, add_zero, erase_eq_of_notMem he_not]
     apply sum_congr rfl
     intro e he
     exact if_neg (fun h => he_not (by rw [← h]; exact he))
 have houtSum_N : ∀ x ∈ N, outSum G v f_out x = a_base x + (if x = y then p t else 0) := by
   intro x hx
   rw [houtSum_eq x]
   have hxw : x ≠ w := fun h => hwN (h ▸ hx)
   simp only [hxw, false_or, p]
 have hrank_eq : ∀ x ∈ N,
     rankIn N (outSum G v f_out) x = rankIn N (fun z => a_base z + if z = y then p t else 0) x := by
   intro x _
   unfold rankIn
   congr 1
   apply filter_congr
   intro z hz
   rw [houtSum_N z hz, houtSum_N x (by assumption)]
 have hvSum_formula : 2 * vSum G l v + 2 * (k + t.1) = 2 * (Δ + 1) * k + (Δ + 1) * Δ := by
   rw [hvSum]
   have h1 : ∑ j ∈ range Δ, b j = ∑ m ∈ (range Δ).image b, m :=
     (Finset.sum_image (f := id) (fun j₁ hj₁ j₂ hj₂ hEq => by
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · exact ne_of_lt (hStarMono j₁ j₂ hlt (mem_range.mp hj₂)) hEq
       · exact ne_of_gt (hStarMono j₂ j₁ hgt (mem_range.mp hj₁)) hEq)).symm
   rw [h1, hStarImg]
   have hkt_mem : k + t.1 ∈ Ico k (k + Δ + 1) := by simp [mem_Ico]; omega
   have hadd := add_sum_erase (Ico k (k + Δ + 1)) id hkt_mem
   have hico_sum : ∑ m ∈ Ico k (k + Δ + 1), m = ∑ r ∈ range (Δ + 1), (k + r) := by
     apply Finset.sum_nbij (fun m => m - k)
     · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
     · intro m₁ hm₁ m₂ hm₂ hEq; simp only [mem_coe, mem_Ico] at hm₁ hm₂; dsimp only at hEq; omega
     · intro r hr; simp only [mem_coe, mem_range] at hr
       exact ⟨k + r, by simp; omega, by dsimp only; omega⟩
     · intro m hm; simp only [mem_Ico] at hm; omega
   have h2 := two_mul_sum_range_add (Δ + 1) k
   simp only [Nat.add_sub_cancel] at h2
   simp only [id_eq] at hadd
   omega
 have hu_lt_v : ∀ u : Fin n, u ≠ v → vSum G l u < vSum G l v := by
   intro u huv
   let su := (outInc G v u).erase e_star
   have hsu_sub : su ⊆ (outEdges G v).erase e_star :=
     erase_subset_erase e_star (filter_subset _ _)
   have hsu_le : ∀ e ∈ su, f_fixed e ≤ k - 1 := fun e he => hFixLe e (hsu_sub he)
   have hbase_le : a_base u ≤ su.card * (k - 1) := by
     calc a_base u = ∑ e ∈ su, f_fixed e := rfl
       _ ≤ ∑ _e ∈ su, (k - 1) := sum_le_sum hsu_le
       _ = su.card * (k - 1) := by simp
   have ht_le : t.1 ≤ Δ := by omega
   by_cases huN : u ∈ N
   · rw [hxSum u huN, houtSum_N u huN]
     have hru_lt : rankIn N (outSum G v f_out) u < Δ :=
       lt_of_lt_of_eq (rankIn_lt N _ huN) (G.card_neighborFinset_eq_degree v)
     have hb_le : b (rankIn N (outSum G v f_out) u) ≤ k + Δ - (if t.1 = Δ then 1 else 0) := by
       unfold b skip1; rw [dif_pos hru_lt]
       split_ifs <;> dsimp [p] <;> omega
     have hdeg_u : G.degree u ≤ Δ := hMax u
     have hout_u : (outInc G v u).card = G.degree u - 1 := outInc_card_neighbor G v huN
     by_cases huy : u = y
     · have he_in : e_star ∈ outInc G v u := by
         refine mem_filter.mpr ⟨he_star_out, ?_⟩
         rw [huy]; exact Sym2.mem_mk_right w y
       have hsu_card : su.card ≤ Δ - 2 := by
         have := card_erase_add_one he_in; dsimp only [su]; omega
       rw [if_pos huy]
       exact arith_one_shift_sv_gt_y hΔ hk_pos ht_le
         (hbase_le.trans (Nat.mul_le_mul_right _ hsu_card)) hb_le hvSum_formula
     · have hsu_card : su.card ≤ Δ - 1 := by
         have := card_erase_le (a := e_star) (s := outInc G v u); dsimp only [su]; omega
       rw [if_neg huy, add_zero]
       have hb_le' : b (rankIn N (outSum G v f_out) u) ≤ k + Δ := by
         split_ifs at hb_le <;> omega
       exact arith_one_shift_sv_gt_N hΔ hk_pos ht_le
         (hbase_le.trans (Nat.mul_le_mul_right _ hsu_card)) hb_le' hvSum_formula
   · rw [hwSum u huv huN, houtSum_eq u]
     have hdeg_u : G.degree u ≤ Δ := hMax u
     have hout_u : (outInc G v u).card = G.degree u := outInc_card_nonneighbor G v huv huN
     by_cases huw : u = w
     · have he_in : e_star ∈ outInc G v u := by
         refine mem_filter.mpr ⟨he_star_out, ?_⟩
         rw [huw]; exact Sym2.mem_mk_left w y
       have hsu_card : su.card ≤ Δ - 1 := by
         have := card_erase_add_one he_in; dsimp only [su]; omega
       rw [if_pos (Or.inl huw)]
       exact arith_one_shift_sv_gt_w hΔ hk_pos ht_le
         (hbase_le.trans (Nat.mul_le_mul_right _ hsu_card)) hvSum_formula
     · have huy : u ≠ y := fun h => huN (h ▸ hyN)
       rw [if_neg (by tauto), add_zero]
       have hsu_card : su.card ≤ Δ := by
         have := card_erase_le (a := e_star) (s := outInc G v u); dsimp only [su]; omega
       exact arith_one_shift_sv_gt_other hΔ hk_pos ht_le
         (hbase_le.trans (Nat.mul_le_mul_right _ hsu_card)) hvSum_formula
 refine ⟨l, hBij, hu_lt_v, ?_, ?_, ?_, ?_, ?_⟩
 · intro x hx z hz hxz
   rw [hxSum x hx, hxSum z hz]
   exact star_sorted_neighbor_ne N _ b (by
     intro j₁ j₂ h1 h2; rw [G.card_neighborFinset_eq_degree v] at h2; exact hStarMono j₁ j₂ h1 h2)
     hx hz hxz
 · intro x hx
   rw [hwSum w hwv hwN, houtSum_eq w, if_pos (Or.inl rfl)]
   rw [hxSum x hx, houtSum_N x hx, hrank_eq x hx]
   exact ht_good x hx
 · intro x hx
   rw [hxSum x hx, houtSum_N x hx]
   have hru_lt : rankIn N (outSum G v f_out) x < Δ :=
     lt_of_lt_of_eq (rankIn_lt N _ hx) (G.card_neighborFinset_eq_degree v)
   have hb_ge : k ≤ b (rankIn N (outSum G v f_out) x) := by
     unfold b skip1; rw [dif_pos hru_lt]; split_ifs <;> dsimp [p] <;> omega
   dsimp only [a_base, p, k, e_star, N] at *
   split_ifs <;> omega
 · rw [hwSum w hwv hwN, houtSum_eq w, if_pos (Or.inl rfl)]
   dsimp only [a_base, k, e_star]
   omega
 · intro u huv huw huN
   rw [hwSum u huv huN, houtSum_eq u]
   have huy : u ≠ y := fun h => huN (h ▸ hyN)
   rw [if_neg (by tauto), add_zero]
   dsimp only [a_base]
   have he_not : e_star ∉ outInc G v u := by
     intro h; have := (mem_filter.mp h).2; rw [Sym2.mem_iff] at this; tauto
   rw [erase_eq_of_notMem he_not]
lemma antimagic_of_r1_ge4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hv : G.degree v + 2 = n) (hΔ : 4 ≤ G.degree v) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let R := (univ.erase v) \ N
 have hRcard : R.card = 1 := by
   have hsub : N ⊆ univ.erase v := by
     intro x hx
     exact mem_erase.mpr ⟨(G.ne_of_adj (adj_of_mem_neighbor hx)).symm, mem_univ _⟩
   have h1 := Finset.card_sdiff_add_card_eq_card hsub
   change R.card + N.card = (univ.erase v).card at h1
   rw [G.card_neighborFinset_eq_degree v, card_erase_of_mem (mem_univ v), card_univ,
     Fintype.card_fin] at h1
   omega
 obtain ⟨w, hw_eq⟩ := card_eq_one.mp hRcard
 have hw_mem : w ∈ R := by rw [hw_eq]; exact mem_singleton_self w
 have hwv : w ≠ v := (mem_erase.mp (mem_sdiff.mp hw_mem).1).1
 have hwN : w ∉ N := (mem_sdiff.mp hw_mem).2
 have hAll : ∀ u : Fin n, u = v ∨ u = w ∨ u ∈ N := by
   intro u
   by_cases huv : u = v
   · left; exact huv
   · by_cases huN : u ∈ N
     · right; right; exact huN
     · right; left
       have huR : u ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨huv, mem_univ _⟩, huN⟩
       rw [hw_eq, mem_singleton] at huR
       exact huR
 have ⟨y, hwy⟩ : ∃ y, G.Adj w y := by
   obtain ⟨p⟩ := hConn w v
   cases p with
   | nil => exact absurd rfl hwv
   | cons h _ => exact ⟨_, h⟩
 have hyN : y ∈ N := by
   rcases hAll y with rfl | rfl | hy
   · exact absurd hwy.symm (by intro h; exact hwN (mem_neighbor_of_adj h))
   · exact absurd rfl (G.ne_of_adj hwy)
   · exact hy
 obtain ⟨f_fixed, hFixInj, hFixImg⟩ :=
   exists_consecutive_labelling ((outEdges G v).erase s(w, y)) 1
 have he_star_out : s(w, y) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hwy, ?_⟩
   rintro ⟨_, hv_mem⟩
   rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hwv rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hyN) rfl
 have hFixImg' : ((outEdges G v).erase s(w, y)).image f_fixed = Ico 1 (outEdges G v).card := by
   rw [hFixImg, card_erase_of_mem he_star_out]
   have hpos : 1 ≤ (outEdges G v).card := card_pos.mpr ⟨s(w, y), he_star_out⟩
   congr 1; omega
 obtain ⟨l, hBij, hlt_v, hN_ne, hw_ne, _, _, _⟩ :=
   exists_one_edge_shift_labelling G v hMax hΔ w y hwv hwN hyN hwy f_fixed hFixInj hFixImg'
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | huN <;> rcases hAll z with rfl | rfl | hzN
 · exact absurd rfl huz
 · exact (ne_of_lt (hlt_v _ hwv)).symm
 · exact (ne_of_lt (hlt_v z (G.ne_of_adj (adj_of_mem_neighbor hzN)).symm)).symm
 · exact ne_of_lt (hlt_v _ hwv)
 · exact absurd rfl huz
 · exact hw_ne z hzN
 · exact ne_of_lt (hlt_v u (G.ne_of_adj (adj_of_mem_neighbor huN)).symm)
 · exact (hw_ne u huN).symm
 · exact hN_ne u huN z hzN huz
lemma antimagic_of_r2_case21 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hΔ : 4 ≤ G.degree v) (w0 w1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd01 : G.degree w0 ≤ G.degree w1)
   (hCond : ∀ x ∈ G.neighborFinset v,
     G.degree w0 * (G.degree w0 + 1) <
       2 * (outEdges G v).card + (G.degree x - 1) * G.degree x) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let k := (outEdges G v).card
 have ⟨y1, hw1y1, hy1N⟩ : ∃ y1, G.Adj w1 y1 ∧ y1 ∈ N := by
   by_contra hnone
   push Not at hnone
   have hdeg1_le : G.degree w1 ≤ 1 := by
     have hsub : G.neighborFinset w1 ⊆ {w0} := by
       intro u hu
       have hadj := adj_of_mem_neighbor hu
       rcases hAll u with rfl | rfl | rfl | huN
       · exact absurd hadj.symm (by intro h; exact hw1N (mem_neighbor_of_adj h))
       · exact mem_singleton_self _
       · exact absurd rfl (G.ne_of_adj hadj)
       · exact absurd huN (hnone u hadj)
     exact (card_le_card hsub).trans (by simp)
   have ⟨u, hu⟩ : ∃ u, G.Adj w1 u := by
     obtain ⟨p⟩ := hConn w1 v
     cases p with
     | nil => exact absurd rfl hw1v
     | cons h _ => exact ⟨_, h⟩
   have hu_w0 : u = w0 := by
     rcases hAll u with rfl | rfl | rfl | huN
     · exact absurd hu.symm (by intro h; exact hw1N (mem_neighbor_of_adj h))
     · rfl
     · exact absurd rfl (G.ne_of_adj hu)
     · exact absurd huN (hnone u hu)
   rw [hu_w0] at hu
   have hdeg0_eq : G.degree w0 = 1 := by
     have h1 : 1 ≤ G.degree w0 := by
       rw [← G.card_neighborFinset_eq_degree w0]
       exact card_pos.mpr ⟨w1, mem_neighbor_of_adj hu.symm⟩
     omega
   have hnbr0 : ∀ z, G.Adj w0 z → z = w1 := by
     intro z hz
     have h1 : ({w1} : Finset (Fin n)) = G.neighborFinset w0 :=
       eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_neighbor_of_adj hu.symm))
         (by rw [G.card_neighborFinset_eq_degree w0, hdeg0_eq, card_singleton])
     have hz_mem : z ∈ G.neighborFinset w0 := mem_neighbor_of_adj hz
     rw [← h1, mem_singleton] at hz_mem
     exact hz_mem
   have hnbr1 : ∀ z, G.Adj w1 z → z = w0 := by
     intro z hz
     rcases hAll z with rfl | rfl | rfl | hzN
     · exact absurd hz.symm (by intro h; exact hw1N (mem_neighbor_of_adj h))
     · rfl
     · exact absurd rfl (G.ne_of_adj hz)
     · exact absurd hzN (hnone z hz)
   have hstay : ∀ {a b : Fin n}, G.Walk a b → (a = w0 ∨ a = w1) → (b = w0 ∨ b = w1) := by
     intro a b q
     induction q with
     | nil => exact id
     | @cons a b c hab _ ih =>
       rintro (rfl | rfl)
       · exact ih (Or.inr (hnbr0 b hab))
       · exact ih (Or.inl (hnbr1 b hab))
   obtain ⟨p⟩ := hConn w0 v
   rcases hstay p (Or.inl rfl) with hv0 | hv1
   · exact hw0v hv0.symm
   · exact hw1v hv1.symm
 have he1_out : s(w1, y1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv_mem⟩
   rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have he1_not_w0 : s(w1, y1) ∉ outInc G v w0 := by
   intro h
   have hmem := (mem_filter.mp h).2
   rw [Sym2.mem_iff] at hmem
   rcases hmem with h1 | h2
   · exact hw01 h1
   · exact hw0N (h2 ▸ hy1N)
 let E0 := outInc G v w0
 let Erest := ((outEdges G v).erase s(w1, y1)) \ E0
 have hE0_sub : E0 ⊆ (outEdges G v).erase s(w1, y1) := by
   intro e he
   exact mem_erase.mpr ⟨fun h => he1_not_w0 (h ▸ he), (mem_filter.mp he).1⟩
 have hE0_card : E0.card = G.degree w0 := outInc_card_nonneighbor G v hw0v hw0N
 obtain ⟨f0, hf0_inj, hf0_img⟩ := exists_consecutive_labelling E0 1
 obtain ⟨fr, hfr_inj, hfr_img⟩ := exists_consecutive_labelling Erest (1 + E0.card)
 let f_fixed : Sym2 (Fin n) → ℕ := fun e => if e ∈ E0 then f0 e else fr e
 have hFixImg : ((outEdges G v).erase s(w1, y1)).image f_fixed = Ico 1 k := by
   have hpart : (outEdges G v).erase s(w1, y1) = E0 ∪ Erest :=
     (union_sdiff_of_subset hE0_sub).symm
   have hcard_sum : E0.card + Erest.card = k - 1 := by
     have h1 := Finset.card_sdiff_add_card_eq_card hE0_sub
     change Erest.card + E0.card = ((outEdges G v).erase s(w1, y1)).card at h1
     rw [card_erase_of_mem he1_out] at h1
     dsimp only [k]
     omega
   have hk_pos : 1 ≤ k := card_pos.mpr ⟨s(w1, y1), he1_out⟩
   rw [hpart, image_union]
   have hi0 : E0.image f_fixed = Ico 1 (1 + E0.card) := by
     rw [← hf0_img]; apply image_congr; intro e he; exact if_pos he
   have hir : Erest.image f_fixed = Ico (1 + E0.card) (1 + E0.card + Erest.card) := by
     rw [← hfr_img]; apply image_congr; intro e he; exact if_neg (mem_sdiff.mp he).2
   rw [hi0, hir]
   ext m; simp only [mem_union, mem_Ico]; omega
 have hFixInj : Set.InjOn f_fixed ((outEdges G v).erase s(w1, y1)) := by
   apply Finset.injOn_of_card_image_eq
   rw [hFixImg, card_erase_of_mem he1_out, Nat.card_Ico]
 obtain ⟨l, hBij, hlt_v, hN_ne, hw1_ne, hx_lb, hw1_lb, hw0_eq⟩ :=
   exists_one_edge_shift_labelling G v hMax hΔ w1 y1 hw1v hw1N hy1N hw1y1 f_fixed hFixInj hFixImg
 have hw0_sum : 2 * vSum G l w0 = G.degree w0 * (G.degree w0 + 1) := by
   rw [hw0_eq w0 hw0v hw01 hw0N]
   have h1 : ∑ e ∈ E0, f_fixed e = ∑ e ∈ E0, f0 e :=
     sum_congr rfl (fun e he => if_pos he)
   change 2 * ∑ e ∈ E0, f_fixed e = _
   rw [h1]
   have h2 : ∑ e ∈ E0, f0 e = ∑ m ∈ E0.image f0, m := (Finset.sum_image (f := id) (by
     intro a ha b hb h; exact hf0_inj ha hb h)).symm
   rw [h2, hf0_img]
   have h3 : ∑ m ∈ Ico 1 (1 + E0.card), m = ∑ r ∈ range E0.card, (1 + r) := by
     apply Finset.sum_nbij (fun m => m - 1)
     · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
     · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_coe, mem_Ico] at hm₁ hm₂; dsimp only at h; omega
     · intro r hr; simp only [mem_coe, mem_range] at hr
       exact ⟨1 + r, by simp; omega, by dsimp only; omega⟩
     · intro m hm; simp only [mem_Ico] at hm; omega
   rw [h3, two_mul_sum_range_add, hE0_card]
   cases h : G.degree w0 with
   | zero => simp
   | succ d' => simp only [Nat.add_sub_cancel]; ring
 have hw0_lt_x : ∀ x ∈ N, vSum G l w0 < vSum G l x := by
   intro x hx
   have hlb := hx_lb x hx
   let sx := (outInc G v x).erase s(w1, y1)
   have hsx_sub : sx ⊆ (outEdges G v).erase s(w1, y1) :=
     erase_subset_erase _ (filter_subset _ _)
   have hge1 : ∀ e ∈ sx, 1 ≤ f_fixed e := by
     intro e he
     have hm : f_fixed e ∈ ((outEdges G v).erase s(w1, y1)).image f_fixed :=
       mem_image_of_mem _ (hsx_sub he)
     rw [hFixImg, mem_Ico] at hm; exact hm.1
   have hsum_lb := two_mul_sum_ge_of_injOn sx.card sx f_fixed 1 rfl (hFixInj.mono hsx_sub) hge1
   have hout_x := outInc_card_neighbor G v hx
   have hcond_x := hCond x hx
   by_cases hxy1 : x = y1
   · rw [if_pos hxy1] at hlb
     have he_in : s(w1, y1) ∈ outInc G v x := by
       refine mem_filter.mpr ⟨he1_out, ?_⟩
       rw [hxy1]; exact Sym2.mem_mk_right w1 y1
     have hsx_card : sx.card = G.degree x - 2 := by
       have h1 := card_erase_add_one he_in; dsimp only [sx]; omega
     have hd_le_k : G.degree x - 1 ≤ k := by
       rw [← hout_x]
       exact card_le_card (filter_subset _ _)
     rw [hsx_card] at hsum_lb
     have hdx_ge2 : 2 ≤ G.degree x := by
       have : 1 ≤ (outInc G v x).card := card_pos.mpr ⟨s(w1, y1), he_in⟩
       omega
     have hdx_eq : 2 * (G.degree x - 2) * 1 + (G.degree x - 2) * (G.degree x - 2 - 1) +
         2 * (G.degree x - 1) = (G.degree x - 1) * G.degree x := by
       have h1 : 1 ≤ G.degree x := by omega
       by_cases h2 : G.degree x = 2
       · rw [h2]
       · zify [h1, hdx_ge2, show 1 ≤ G.degree x - 2 by omega]
         ring
     dsimp only [sx, k] at *
     omega
   · rw [if_neg hxy1, add_zero] at hlb
     have he_not : s(w1, y1) ∉ outInc G v x := by
       intro h; have := (mem_filter.mp h).2; rw [Sym2.mem_iff] at this
       rcases this with rfl | rfl
       · exact hw1N hx
       · exact hxy1 rfl
     have hsx_card : sx.card = G.degree x - 1 := by
       dsimp only [sx]; rw [erase_eq_of_notMem he_not, hout_x]
     rw [hsx_card] at hsum_lb
     have hdx_eq : 2 * (G.degree x - 1) * 1 + (G.degree x - 1) * (G.degree x - 1 - 1) =
         (G.degree x - 1) * G.degree x := by
       cases h : G.degree x with
       | zero => simp
       | succ d' =>
         cases d' with
         | zero => simp
         | succ d'' => simp only [Nat.add_sub_cancel]; ring
     rw [hdx_eq] at hsum_lb
     dsimp only [sx, k] at *
     omega
 have hw0_lt_w1 : vSum G l w0 < vSum G l w1 := by
   let sw1 := (outInc G v w1).erase s(w1, y1)
   have hsw1_sub : sw1 ⊆ (outEdges G v).erase s(w1, y1) :=
     erase_subset_erase _ (filter_subset _ _)
   have hge1 : ∀ e ∈ sw1, 1 ≤ f_fixed e := by
     intro e he
     have hm : f_fixed e ∈ ((outEdges G v).erase s(w1, y1)).image f_fixed :=
       mem_image_of_mem _ (hsw1_sub he)
     rw [hFixImg, mem_Ico] at hm; exact hm.1
   have hsum_lb := two_mul_sum_ge_of_injOn sw1.card sw1 f_fixed 1 rfl (hFixInj.mono hsw1_sub) hge1
   have he_in : s(w1, y1) ∈ outInc G v w1 :=
     mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left w1 y1⟩
   have hsw1_card : sw1.card = G.degree w1 - 1 := by
     have h1 := card_erase_add_one he_in
     rw [outInc_card_nonneighbor G v hw1v hw1N] at h1
     dsimp only [sw1]
     omega
   rw [hsw1_card] at hsum_lb
   have hd1_pos : 1 ≤ G.degree w1 := by
     rw [← G.card_neighborFinset_eq_degree w1]
     exact card_pos.mpr ⟨y1, mem_neighbor_of_adj hw1y1⟩
   have hd1_eq : 2 * (G.degree w1 - 1) * 1 + (G.degree w1 - 1) * (G.degree w1 - 1 - 1) =
       (G.degree w1 - 1) * G.degree w1 := by
     cases h : G.degree w1 with
     | zero => omega
     | succ d' =>
       cases d' with
       | zero => simp
       | succ d'' => simp only [Nat.add_sub_cancel]; ring
   rw [hd1_eq] at hsum_lb
   have hk_gt_d0 : G.degree w0 < k := by
     have hc := card_le_card (insert_subset he1_out (fun e he => (mem_filter.mp he).1 : E0 ⊆ outEdges G v))
     rw [card_insert_of_notMem he1_not_w0, hE0_card] at hc
     dsimp only [k]
     omega
   have hmul : G.degree w0 * (G.degree w0 - 1) ≤ (G.degree w1 - 1) * G.degree w1 := by
     have h1 : G.degree w0 - 1 ≤ G.degree w1 - 1 := by omega
     calc G.degree w0 * (G.degree w0 - 1)
         = (G.degree w0 - 1) * G.degree w0 := mul_comm _ _
       _ ≤ (G.degree w1 - 1) * G.degree w1 := Nat.mul_le_mul h1 hd01
   have hd0_split : G.degree w0 * (G.degree w0 + 1) =
       G.degree w0 * (G.degree w0 - 1) + 2 * G.degree w0 := by
     cases h : G.degree w0 with
     | zero => simp
     | succ d' => simp only [Nat.add_sub_cancel]; ring
   dsimp only [sw1, k] at *
   omega
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · exact (ne_of_lt (hlt_v _ hw0v)).symm
 · exact (ne_of_lt (hlt_v _ hw1v)).symm
 · exact (ne_of_lt (hlt_v z (G.ne_of_adj (adj_of_mem_neighbor hzN)).symm)).symm
 · exact ne_of_lt (hlt_v _ hw0v)
 · exact absurd rfl huz
 · exact ne_of_lt hw0_lt_w1
 · exact ne_of_lt (hw0_lt_x z hzN)
 · exact ne_of_lt (hlt_v _ hw1v)
 · exact (ne_of_lt hw0_lt_w1).symm
 · exact absurd rfl huz
 · exact hw1_ne z hzN
 · exact ne_of_lt (hlt_v u (G.ne_of_adj (adj_of_mem_neighbor huN)).symm)
 · exact (ne_of_lt (hw0_lt_x u huN)).symm
 · exact (hw1_ne u huN).symm
 · exact hN_ne u huN z hzN huz
end BaseAndSmallR
section TwoShiftWiring
lemma skip2_eq_add_exists (k0 Δ : ℕ) (i j : Fin (Δ + 2)) (hij : i ≠ j)
   {r : ℕ} (hr : r < Δ) :
   ∃ z : ℕ, z < Δ + 2 ∧ z ≠ i.1 ∧ z ≠ j.1 ∧ skip2 k0 Δ i j r = k0 + z := by
 have hmp := skip2_mem_pool k0 Δ hij hr
 exact ⟨skip2 k0 Δ i j r - k0, by omega, by omega, by omega, by omega⟩
lemma exists_two_edge_shift_labelling {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 2 ≤ G.degree v)
   (w0 w1 y0 y1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hy01 : y0 ≠ y1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1)
   (k0 : ℕ) (hk0_pos : 1 ≤ k0) (hk0_hi : k0 + G.degree v + 1 ≤ G.edgeFinset.card)
   (f_fixed : Sym2 (Fin n) → ℕ)
   (hFixImg : (((outEdges G v).erase s(w0, y0)).erase s(w1, y1)).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + G.degree v + 2) (G.edgeFinset.card + 1))
   (hH1 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w0).erase s(w0, y0)).erase s(w1, y1), f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase s(w0, y0)).erase s(w1, y1), f_fixed e) + (k0 + r.1))
   (hH2 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w1).erase s(w0, y0)).erase s(w1, y1), f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase s(w0, y0)).erase s(w1, y1), f_fixed e) + (k0 + r.1))
   (hH3 : (∑ e ∈ ((outInc G v w0).erase s(w0, y0)).erase s(w1, y1), f_fixed e) + G.degree v + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase s(w0, y0)).erase s(w1, y1), f_fixed e))
   (hH4 : ∀ i j : Fin (G.degree v + 2), i ≠ j →
     (∑ e ∈ ((outInc G v w0).erase s(w0, y0)).erase s(w1, y1), f_fixed e) + (k0 + i.1) <
       (∑ r ∈ range (G.degree v + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1) ∧
     ∀ x ∈ G.neighborFinset v,
       ((∑ e ∈ ((outInc G v x).erase s(w0, y0)).erase s(w1, y1), f_fixed e) +
         (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0)) +
         skip2 k0 (G.degree v) i j (rankIn (G.neighborFinset v) (fun z =>
           (∑ e ∈ ((outInc G v z).erase s(w0, y0)).erase s(w1, y1), f_fixed e) +
             (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x) <
       (∑ r ∈ range (G.degree v + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1)) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 have he0_out : e0 ∈ outEdges G v := by
   simp only [outEdges, e0, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv_mem⟩
   rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : e1 ∈ outEdges G v := by
   simp only [outEdges, e1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv_mem⟩
   rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have he01_ne : e0 ≠ e1 := by
   intro h
   rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 let a_base : Fin n → ℕ := fun u => ∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e
 obtain ⟨i, j, hij, hsw01, hsw0v, hsw1v, hN_avoid⟩ :=
   two_edge_shift_exists hΔ N (G.card_neighborFinset_eq_degree v)
     y0 y1 hy0N hy1N hy01 a_base (a_base w0) (a_base w1) k0 hH1 hH2 hH3 hH4
 let f_out : Sym2 (Fin n) → ℕ := fun e =>
   if e = e0 then k0 + i.1 else if e = e1 then k0 + j.1 else f_fixed e
 let b : ℕ → ℕ := skip2 k0 Δ i j
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ :=
   fun _ _ h1 _ => skip2_strictMono_r k0 Δ i j h1
 have hOutImg : (outEdges G v).image f_out =
     insert (k0 + i.1) (insert (k0 + j.1)
       (Ico 1 k0 ∪ Ico (k0 + Δ + 2) (G.edgeFinset.card + 1))) := by
   have hsplit1 : outEdges G v = insert e0 ((outEdges G v).erase e0) :=
     (insert_erase he0_out).symm
   have he1_in : e1 ∈ (outEdges G v).erase e0 := mem_erase.mpr ⟨he01_ne.symm, he1_out⟩
   have hsplit2 : (outEdges G v).erase e0 = insert e1 (((outEdges G v).erase e0).erase e1) :=
     (insert_erase he1_in).symm
   rw [hsplit1, image_insert, hsplit2, image_insert]
   have hf0 : f_out e0 = k0 + i.1 := if_pos rfl
   have hf1 : f_out e1 = k0 + j.1 := by
     dsimp only [f_out]; rw [if_neg he01_ne.symm, if_pos rfl]
   have hfr : (((outEdges G v).erase e0).erase e1).image f_out =
       Ico 1 k0 ∪ Ico (k0 + Δ + 2) (G.edgeFinset.card + 1) := by
     rw [← hFixImg]
     apply image_congr
     intro e he
     have hne1 : e ≠ e1 := ne_of_mem_erase he
     have hne0 : e ≠ e0 := ne_of_mem_erase (mem_of_mem_erase he)
     dsimp only [f_out]; rw [if_neg hne0, if_neg hne1]
   rw [hf0, hf1, hfr]
 have hStarImg : (range Δ).image b =
     ((Ico k0 (k0 + Δ + 2)).erase (k0 + i.1)).erase (k0 + j.1) := by
   ext m
   simp only [mem_image, mem_range, mem_erase, mem_Ico, b]
   constructor
   · rintro ⟨r, hr, rfl⟩
     obtain ⟨z, hz_lt, hzi, hzj, hz_eq⟩ := skip2_eq_add_exists k0 Δ i j hij hr
     rw [hz_eq]
     exact ⟨by omega, by omega, by omega, by omega⟩
   · rintro ⟨hnej, hnei, hge, hlt⟩
     let lo := min i.1 j.1
     let hi := max i.1 j.1
     have hlt_lh : lo < hi := by
       have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
       omega
     let z := m - k0
     have hz_ne_lo : z ≠ lo := by omega
     have hz_ne_hi : z ≠ hi := by omega
     by_cases h1 : z < lo
     · refine ⟨z, by omega, ?_⟩
       unfold skip2; dsimp only; rw [if_pos h1]; omega
     · by_cases h2 : z < hi
       · refine ⟨z - 1, by omega, ?_⟩
         unfold skip2; dsimp only; rw [if_neg (by omega), if_pos (by omega)]; omega
       · refine ⟨z - 2, by omega, ?_⟩
         unfold skip2; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; omega
 have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [hOutImg, hStarImg]
   ext m
   simp only [mem_union, mem_insert, mem_erase, mem_Ico, mem_Icc]
   have hi_lt : i.1 < Δ + 2 := i.2
   have hj_lt : j.1 < Δ + 2 := j.2
   omega
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ :=
   exists_star_sorted_labelling G v f_out b hRange
 have houtSum_eq : ∀ u : Fin n,
     outSum G v f_out u = a_base u +
       (if u = w0 ∨ u = y0 then k0 + i.1 else 0) +
       (if u = w1 ∨ u = y1 then k0 + j.1 else 0) := by
   intro u
   unfold outSum a_base
   have hstep1 : ∑ e ∈ outInc G v u, f_out e =
       (∑ e ∈ (outInc G v u).erase e0, f_out e) + (if u = w0 ∨ u = y0 then k0 + i.1 else 0) := by
     by_cases hu0 : u = w0 ∨ u = y0
     · have he_in : e0 ∈ outInc G v u := by
         refine mem_filter.mpr ⟨he0_out, ?_⟩
         rcases hu0 with rfl | rfl
         · exact Sym2.mem_mk_left _ _
         · exact Sym2.mem_mk_right _ _
       rw [← add_sum_erase _ _ he_in, if_pos hu0, add_comm]
       congr 1; exact if_pos rfl
     · have he_not : e0 ∉ outInc G v u := by
         intro h; have hm := (mem_filter.mp h).2; rw [Sym2.mem_iff] at hm; exact hu0 hm
       rw [if_neg hu0, add_zero, erase_eq_of_notMem he_not]
   have hstep2 : ∑ e ∈ (outInc G v u).erase e0, f_out e =
       (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_out e) +
         (if u = w1 ∨ u = y1 then k0 + j.1 else 0) := by
     by_cases hu1 : u = w1 ∨ u = y1
     · have he_in : e1 ∈ (outInc G v u).erase e0 := by
         refine mem_erase.mpr ⟨he01_ne.symm, mem_filter.mpr ⟨he1_out, ?_⟩⟩
         rcases hu1 with rfl | rfl
         · exact Sym2.mem_mk_left _ _
         · exact Sym2.mem_mk_right _ _
       rw [← add_sum_erase _ _ he_in, if_pos hu1, add_comm]
       congr 1
       dsimp only [f_out]; rw [if_neg he01_ne.symm, if_pos rfl]
     · have he_not : e1 ∉ (outInc G v u).erase e0 := by
         intro h
         have hm := (mem_filter.mp (mem_of_mem_erase h)).2
         rw [Sym2.mem_iff] at hm; exact hu1 hm
       rw [if_neg hu1, add_zero, erase_eq_of_notMem he_not]
   have hstep3 : ∑ e ∈ ((outInc G v u).erase e0).erase e1, f_out e =
       ∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e := by
     apply sum_congr rfl
     intro e he
     have hne1 : e ≠ e1 := ne_of_mem_erase he
     have hne0 : e ≠ e0 := ne_of_mem_erase (mem_of_mem_erase he)
     dsimp only [f_out]; rw [if_neg hne0, if_neg hne1]
   rw [hstep1, hstep2, hstep3]; omega
 have houtSum_N : ∀ x ∈ N, outSum G v f_out x =
     a_base x + (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0) := by
   intro x hx
   rw [houtSum_eq x]
   have hxw0 : x ≠ w0 := fun h => hw0N (h ▸ hx)
   have hxw1 : x ≠ w1 := fun h => hw1N (h ▸ hx)
   simp [hxw0, hxw1]
 have hrank_eq : ∀ x ∈ N,
     rankIn N (outSum G v f_out) x =
     rankIn N (fun z => a_base z + (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x := by
   intro x hx
   unfold rankIn; congr 1
   apply filter_congr
   intro z hz
   rw [houtSum_N z hz, houtSum_N x hx]
 have hvSum_eq : vSum G l v = (∑ r ∈ range (Δ + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1) := by
   rw [hvSum]
   have h1 : ∑ r ∈ range Δ, b r = ∑ m ∈ (range Δ).image b, m :=
     (Finset.sum_image (f := id) (fun r₁ hr₁ r₂ hr₂ hEq => by
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · exact ne_of_lt (hStarMono r₁ r₂ hlt (mem_range.mp hr₂)) hEq
       · exact ne_of_gt (hStarMono r₂ r₁ hgt (mem_range.mp hr₁)) hEq)).symm
   rw [h1, hStarImg]
   have hi_mem : k0 + i.1 ∈ Ico k0 (k0 + Δ + 2) := by simp [mem_Ico]; omega
   have hj_mem : k0 + j.1 ∈ (Ico k0 (k0 + Δ + 2)).erase (k0 + i.1) := by
     refine mem_erase.mpr ⟨fun h => hij (Fin.ext (by omega)), by simp [mem_Ico]; omega⟩
   have hadd1 := add_sum_erase (Ico k0 (k0 + Δ + 2)) id hi_mem
   have hadd2 := add_sum_erase ((Ico k0 (k0 + Δ + 2)).erase (k0 + i.1)) id hj_mem
   have hico_sum : ∑ m ∈ Ico k0 (k0 + Δ + 2), m = ∑ r ∈ range (Δ + 2), (k0 + r) := by
     apply Finset.sum_nbij (fun m => m - k0)
     · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
     · intro m₁ hm₁ m₂ hm₂ hEq; simp only [mem_coe, mem_Ico] at hm₁ hm₂; dsimp only at hEq; omega
     · intro r hr; simp only [mem_coe, mem_range] at hr
       exact ⟨k0 + r, by simp; omega, by dsimp only; omega⟩
     · intro m hm; simp only [mem_Ico] at hm; omega
   simp only [id_eq] at hadd1 hadd2
   omega
 have hw0_val : vSum G l w0 = a_base w0 + (k0 + i.1) := by
   rw [hwSum w0 hw0v hw0N, houtSum_eq w0]
   have hne_y1 : w0 ≠ y1 := fun h => hw0N (h ▸ hy1N)
   simp [hw01, hne_y1]
 have hw1_val : vSum G l w1 = a_base w1 + (k0 + j.1) := by
   rw [hwSum w1 hw1v hw1N, houtSum_eq w1]
   have hne_y0 : w1 ≠ y0 := fun h => hw1N (h ▸ hy0N)
   simp [hw01.symm, hne_y0]
 have hx_val : ∀ x ∈ N, vSum G l x =
     a_base x + (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0) +
       b (rankIn N (fun z => a_base z + (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x) := by
   intro x hx
   rw [hxSum x hx, houtSum_N x hx, hrank_eq x hx]
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · rw [hvSum_eq, hw0_val]; exact hsw0v.symm
 · rw [hvSum_eq, hw1_val]; exact hsw1v.symm
 · rw [hvSum_eq, hx_val z hzN]; exact (hN_avoid z hzN).2.2.symm
 · rw [hvSum_eq, hw0_val]; exact hsw0v
 · exact absurd rfl huz
 · rw [hw0_val, hw1_val]; exact hsw01
 · rw [hw0_val, hx_val z hzN]; exact (hN_avoid z hzN).1.symm
 · rw [hvSum_eq, hw1_val]; exact hsw1v
 · rw [hw0_val, hw1_val]; exact hsw01.symm
 · exact absurd rfl huz
 · rw [hw1_val, hx_val z hzN]; exact (hN_avoid z hzN).2.1.symm
 · rw [hvSum_eq, hx_val u huN]; exact (hN_avoid u huN).2.2
 · rw [hw0_val, hx_val u huN]; exact (hN_avoid u huN).1
 · rw [hw1_val, hx_val u huN]; exact (hN_avoid u huN).2.1
 · rw [hxSum u huN, hxSum z hzN]
   exact star_sorted_neighbor_ne N _ b (by
     intro j₁ j₂ h1 h2; rw [G.card_neighborFinset_eq_degree v] at h2; exact hStarMono j₁ j₂ h1 h2)
     huN hzN huz
lemma two_mul_sum_of_image_Ico {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (a₀ : ℕ)
   (hImg : S.image f = Ico a₀ (a₀ + S.card)) :
   2 * (∑ x ∈ S, f x) = 2 * S.card * a₀ + S.card * (S.card - 1) := by
 have hInj : Set.InjOn f S := by
   apply Finset.injOn_of_card_image_eq
   rw [hImg, Nat.card_Ico]; omega
 have h1 : ∑ x ∈ S, f x = ∑ m ∈ S.image f, m :=
   (Finset.sum_image (f := id) (fun a ha b hb h => hInj ha hb h)).symm
 rw [h1, hImg]
 have h2 : ∑ m ∈ Ico a₀ (a₀ + S.card), m = ∑ r ∈ range S.card, (a₀ + r) := by
   apply Finset.sum_nbij (fun m => m - a₀)
   · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
   · intro m₁ hm₁ m₂ hm₂ hEq; simp only [mem_coe, mem_Ico] at hm₁ hm₂; dsimp only at hEq; omega
   · intro r hr; simp only [mem_coe, mem_range] at hr
     exact ⟨a₀ + r, by simp; omega, by dsimp only; omega⟩
   · intro m hm; simp only [mem_Ico] at hm; omega
 rw [h2, two_mul_sum_range_add]
lemma exists_quad_consecutive_labelling {α : Type*} [DecidableEq α]
   (S1 S2 S3 S4 : Finset α) (a₀ : ℕ)
   (h12 : Disjoint S1 S2) (h13 : Disjoint S1 S3) (h14 : Disjoint S1 S4)
   (h23 : Disjoint S2 S3) (h24 : Disjoint S2 S4) (h34 : Disjoint S3 S4) :
   ∃ f : α → ℕ,
     S1.image f = Ico a₀ (a₀ + S1.card) ∧
     S2.image f = Ico (a₀ + S1.card) (a₀ + S1.card + S2.card) ∧
     S3.image f = Ico (a₀ + S1.card + S2.card) (a₀ + S1.card + S2.card + S3.card) ∧
     S4.image f = Ico (a₀ + S1.card + S2.card + S3.card)
       (a₀ + S1.card + S2.card + S3.card + S4.card) ∧
     (S1 ∪ S2 ∪ S3 ∪ S4).image f =
       Ico a₀ (a₀ + S1.card + S2.card + S3.card + S4.card) ∧
     Set.InjOn f ↑(S1 ∪ S2 ∪ S3 ∪ S4) := by
 classical
 obtain ⟨f1, _, hi1⟩ := exists_consecutive_labelling S1 a₀
 obtain ⟨f2, _, hi2⟩ := exists_consecutive_labelling S2 (a₀ + S1.card)
 obtain ⟨f3, _, hi3⟩ := exists_consecutive_labelling S3 (a₀ + S1.card + S2.card)
 obtain ⟨f4, _, hi4⟩ := exists_consecutive_labelling S4 (a₀ + S1.card + S2.card + S3.card)
 let f : α → ℕ := fun x =>
   if x ∈ S1 then f1 x else if x ∈ S2 then f2 x else if x ∈ S3 then f3 x else f4 x
 have h1 : S1.image f = Ico a₀ (a₀ + S1.card) := by
   rw [← hi1]; apply image_congr; intro x hx; exact if_pos (mem_coe.mp hx)
 have h2 : S2.image f = Ico (a₀ + S1.card) (a₀ + S1.card + S2.card) := by
   rw [← hi2]; apply image_congr; intro x hx
   have hx' : x ∈ S2 := mem_coe.mp hx
   dsimp only [f]; rw [if_neg (Finset.disjoint_right.mp h12 hx'), if_pos hx']
 have h3 : S3.image f = Ico (a₀ + S1.card + S2.card) (a₀ + S1.card + S2.card + S3.card) := by
   rw [← hi3]; apply image_congr; intro x hx
   have hx' : x ∈ S3 := mem_coe.mp hx
   dsimp only [f]
   rw [if_neg (Finset.disjoint_right.mp h13 hx'), if_neg (Finset.disjoint_right.mp h23 hx'), if_pos hx']
 have h4 : S4.image f = Ico (a₀ + S1.card + S2.card + S3.card)
     (a₀ + S1.card + S2.card + S3.card + S4.card) := by
   rw [← hi4]; apply image_congr; intro x hx
   have hx' : x ∈ S4 := mem_coe.mp hx
   dsimp only [f]
   rw [if_neg (Finset.disjoint_right.mp h14 hx'), if_neg (Finset.disjoint_right.mp h24 hx'),
     if_neg (Finset.disjoint_right.mp h34 hx')]
 have hu : (S1 ∪ S2 ∪ S3 ∪ S4).image f =
     Ico a₀ (a₀ + S1.card + S2.card + S3.card + S4.card) := by
   rw [image_union, image_union, image_union, h1, h2, h3, h4]
   ext m; simp only [mem_union, mem_Ico]; omega
 have hinj : Set.InjOn f ↑(S1 ∪ S2 ∪ S3 ∪ S4) := by
   apply Finset.injOn_of_card_image_eq
   rw [hu, Nat.card_Ico]
   have hc12 : (S1 ∪ S2).card = S1.card + S2.card := card_union_of_disjoint h12
   have h12_3 : Disjoint (S1 ∪ S2) S3 := disjoint_union_left.mpr ⟨h13, h23⟩
   have hc123 : (S1 ∪ S2 ∪ S3).card = S1.card + S2.card + S3.card := by
     rw [card_union_of_disjoint h12_3, hc12]
   have h123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
   rw [card_union_of_disjoint h123_4, hc123]; omega
 exact ⟨f, h1, h2, h3, h4, hu, hinj⟩
lemma arith_rest_w0_sub_w1 {sum0 sum1 e01 r0 r1 R : ℕ}
   (he01 : e01 ≤ 1) (hR : e01 + r0 + r1 ≤ R) (hdiff : r0 ≤ r1 + 3)
   (hs0 : 2 * sum0 = 2 * r0 * (1 + e01) + r0 * (r0 - 1))
   (hs1 : 2 * sum1 = 2 * r1 * (R + 1 - r1) + r1 * (r1 - 1)) :
   sum0 ≤ sum1 + 9 := by
 have hle_R : r1 ≤ R + 1 := by omega
 by_cases hr0 : r0 = 0
 · subst hr0; simp at hs0; omega
 · by_cases hr1 : r1 = 0
   · subst hr1
     have h1 : 1 ≤ r0 := by omega
     have h2 : r0 ≤ 3 := by omega
     zify [h1] at hs0
     nlinarith
   · have h1 : 1 ≤ r0 := by omega
     have h2 : 1 ≤ r1 := by omega
     zify [h1, h2, hle_R] at hs0 hs1 he01 hR hdiff ⊢
     by_cases hlt : (r0 : ℤ) ≤ r1
     · nlinarith [mul_nonneg (show (0 : ℤ) ≤ r1 - r0 by omega) (show (0 : ℤ) ≤ r1 + r0 + 1 by omega)]
     · have hd1 : (1 : ℤ) ≤ r0 - r1 := by omega
       have hd3 : (r0 : ℤ) - r1 ≤ 3 := by omega
       nlinarith [mul_nonneg (show (0 : ℤ) ≤ r0 - r1 by omega) (show (0 : ℤ) ≤ 3 - (r0 - r1) by omega),
         mul_nonneg (show (0 : ℤ) ≤ r1 by omega) (show (0 : ℤ) ≤ r1 by omega)]
lemma arith_two_shift_h4_w0 {Δ k0 t_top s alow atop i j sumP : ℕ}
   (hΔ : 7 ≤ Δ) (hk0 : 2 ≤ k0) (ht : t_top ≤ 5) (hi : i < Δ + 2) (hj : j < Δ + 2) (hij : i ≠ j)
   (hsumP : 2 * sumP = (Δ + 2) * (2 * k0 + Δ + 1))
   (hs_bound : (s ≤ Δ - 2 ∧ atop ≤ k0 + Δ + 1 + t_top) ∨ (s ≤ Δ - 1 ∧ atop = 0))
   (hs_k0 : s ≤ k0 - 1)
   (halow : 2 * alow + s * (s - 1) ≤ 2 * s * (k0 - 1)) :
   alow + atop + (k0 + i) < sumP - (k0 + i) - (k0 + j) := by
 suffices alow + atop + (k0 + i) + (k0 + i) + (k0 + j) < sumP by omega
 have hij_bd : 2 * i + j ≤ 3 * Δ + 2 := by omega
 rcases hs_bound with ⟨hsD, hatop⟩ | ⟨hsD, hatop⟩
 · by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 ht hi hj hij_bd hsumP hatop ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 2 ≤ Δ := by omega
     have h3 : 1 ≤ k0 := by omega
     zify [h1, h2, h3] at hΔ hk0 ht hi hj hij_bd hsumP hsD hatop hs_k0 halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 2 - s by omega) (show (0 : ℤ) ≤ k0 - s - 1 by omega),
       mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ Δ - 2 - s by omega)]
 · subst hatop
   by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 hi hj hij_bd hsumP ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 1 ≤ Δ := by omega
     have h3 : 1 ≤ k0 := by omega
     zify [h1, h2, h3] at hΔ hk0 hi hj hij_bd hsumP hsD hs_k0 halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 1 - s by omega) (show (0 : ℤ) ≤ k0 - s - 1 by omega),
       mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ Δ - 1 - s by omega)]
lemma arith_two_shift_h4_y0 {Δ k0 t_top s alow atop i j z sumP : ℕ}
   (hΔ : 7 ≤ Δ) (hk0 : 2 ≤ k0) (ht : t_top ≤ 5)
   (hi : i < Δ + 2) (hj : j < Δ + 2) (hz : z < Δ + 2)
   (hij : i ≠ j) (hiz : i ≠ z) (hjz : j ≠ z)
   (hsumP : 2 * sumP = (Δ + 2) * (2 * k0 + Δ + 1))
   (hs_bound : (s ≤ Δ - 3 ∧ atop ≤ k0 + Δ + 1 + t_top) ∨ (s ≤ Δ - 2 ∧ atop = 0))
   (hs_k0 : s ≤ k0 - 1)
   (halow : 2 * alow + s * (s - 1) ≤ 2 * s * (k0 - 1)) :
   alow + atop + (k0 + i) + (k0 + z) < sumP - (k0 + i) - (k0 + j) := by
 suffices alow + atop + (k0 + i) + (k0 + z) + (k0 + i) + (k0 + j) < sumP by omega
 have hijz_bd : 2 * i + j + z ≤ 4 * Δ + 1 := by omega
 rcases hs_bound with ⟨hsD, hatop⟩ | ⟨hsD, hatop⟩
 · by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 ht hijz_bd hsumP hatop ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 3 ≤ Δ := by omega
     have h3 : 1 ≤ k0 := by omega
     zify [h1, h2, h3] at hΔ hk0 ht hijz_bd hsumP hsD hatop hs_k0 halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 3 - s by omega) (show (0 : ℤ) ≤ k0 - s - 1 by omega),
       mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ Δ - 3 - s by omega)]
 · subst hatop
   by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 hijz_bd hsumP ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 2 ≤ Δ := by omega
     have h3 : 1 ≤ k0 := by omega
     zify [h1, h2, h3] at hΔ hk0 hijz_bd hsumP hsD hs_k0 halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 2 - s by omega) (show (0 : ℤ) ≤ k0 - s - 1 by omega),
       mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ Δ - 2 - s by omega)]
lemma arith_two_shift_h4_y1 {Δ k0 s alow i j z sumP : ℕ}
   (hΔ : 6 ≤ Δ) (hk0 : 1 ≤ k0)
   (hi : i < Δ + 2) (hj : j < Δ + 2) (hz : z < Δ + 2)
   (hij : i ≠ j) (hiz : i ≠ z) (hjz : j ≠ z)
   (hsumP : 2 * sumP = (Δ + 2) * (2 * k0 + Δ + 1))
   (hsD : s ≤ Δ - 2) (hs_k0 : s ≤ k0 - 1)
   (halow : 2 * alow + s * (s - 1) ≤ 2 * s * (k0 - 1)) :
   alow + (k0 + j) + (k0 + z) < sumP - (k0 + i) - (k0 + j) := by
 suffices alow + (k0 + j) + (k0 + z) + (k0 + i) + (k0 + j) < sumP by omega
 have hijz_bd : i + 2 * j + z ≤ 4 * Δ + 1 := by omega
 by_cases hs0 : s = 0
 · subst hs0; simp at halow
   zify at hΔ hk0 hijz_bd hsumP ⊢
   nlinarith
 · have h1 : 1 ≤ s := by omega
   have h2 : 2 ≤ Δ := by omega
   zify [h1, h2, hk0] at hΔ hk0 hijz_bd hsumP hsD hs_k0 halow ⊢
   nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 2 - s by omega) (show (0 : ℤ) ≤ k0 by omega)]
lemma arith_two_shift_h4_N1 {Δ k0 t_top s alow atop i j z sumP : ℕ}
   (hΔ : 7 ≤ Δ) (hk0 : 1 ≤ k0) (ht : t_top ≤ 5)
   (hi : i < Δ + 2) (hj : j < Δ + 2) (hz : z < Δ + 2)
   (hij : i ≠ j) (hiz : i ≠ z) (hjz : j ≠ z)
   (hsumP : 2 * sumP = (Δ + 2) * (2 * k0 + Δ + 1))
   (hs_bound : (s ≤ Δ - 2 ∧ atop ≤ k0 + Δ + 1 + t_top) ∨ (s ≤ Δ - 1 ∧ atop = 0))
   (halow : 2 * alow + s * (s - 1) ≤ 2 * s * (k0 - 1)) :
   alow + atop + (k0 + z) < sumP - (k0 + i) - (k0 + j) := by
 suffices alow + atop + (k0 + z) + (k0 + i) + (k0 + j) < sumP by omega
 have hijz_bd : i + j + z ≤ 3 * Δ := by omega
 rcases hs_bound with ⟨hsD, hatop⟩ | ⟨hsD, hatop⟩
 · by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 ht hijz_bd hsumP hatop ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 2 ≤ Δ := by omega
     zify [h1, h2, hk0] at hΔ hk0 ht hijz_bd hsumP hsD hatop halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 2 - s by omega) (show (0 : ℤ) ≤ k0 by omega)]
 · subst hatop
   by_cases hs0 : s = 0
   · subst hs0; simp at halow
     zify at hΔ hk0 hijz_bd hsumP ⊢
     nlinarith
   · have h1 : 1 ≤ s := by omega
     have h2 : 1 ≤ Δ := by omega
     zify [h1, h2, hk0] at hΔ hk0 hijz_bd hsumP hsD halow ⊢
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 1 - s by omega) (show (0 : ℤ) ≤ k0 by omega)]
lemma arith_two_shift_h4_N2 {Δ k0 t_top s alow atop i j z sumP : ℕ}
   (hΔ : 7 ≤ Δ) (ht : t_top ≤ 5)
   (hi : i < Δ + 2) (hj : j < Δ + 2) (hz : z < Δ + 2)
   (hij : i ≠ j) (hiz : i ≠ z) (hjz : j ≠ z)
   (hsumP : 2 * sumP = (Δ + 2) * (2 * k0 + Δ + 1))
   (hsD : s ≤ Δ - 3) (hsk0 : s + 2 ≤ k0)
   (hatop : atop ≤ (k0 + Δ + 2) + (k0 + Δ + 1 + t_top))
   (halow : 2 * alow + s * (s - 1) ≤ 2 * s * (k0 - 1)) :
   alow + atop + (k0 + z) < sumP - (k0 + i) - (k0 + j) := by
 suffices alow + atop + (k0 + z) + (k0 + i) + (k0 + j) < sumP by omega
 have hijz_bd : i + j + z ≤ 3 * Δ := by omega
 have hk0 : 2 ≤ k0 := by omega
 by_cases hs0 : s = 0
 · subst hs0; simp at halow
   zify at hΔ hk0 ht hijz_bd hsumP hatop ⊢
   nlinarith
 · have h1 : 1 ≤ s := by omega
   have h2 : 3 ≤ Δ := by omega
   have h3 : 1 ≤ k0 := by omega
   zify [h1, h2, h3] at hΔ hk0 ht hijz_bd hsumP hsD hsk0 hatop halow ⊢
   nlinarith [mul_nonneg (show (0 : ℤ) ≤ Δ - 3 - s by omega) (show (0 : ℤ) ≤ k0 - s - 2 by omega),
     mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ Δ - 3 - s by omega)]
lemma card_outInc_inter_inc_le_one {n : ℕ}
   (a b : Fin n) (hab : a ≠ b) (S : Finset (Sym2 (Fin n)))
   (hS : ∀ e ∈ S, a ∈ e) :
   (S.filter (fun e => b ∈ e)).card ≤ 1 := by
 have hsub : S.filter (fun e => b ∈ e) ⊆ {s(a, b)} := by
   intro e he
   have heS : e ∈ S := (mem_filter.mp he).1
   have hb : b ∈ e := (mem_filter.mp he).2
   have ha : a ∈ e := hS e heS
   rw [mem_singleton]
   rcases Sym2.mem_iff_exists.mp ha with ⟨c, rfl⟩
   rcases Sym2.mem_iff.mp hb with rfl | rfl
   · exact absurd rfl hab
   · rfl
 exact (card_le_card hsub).trans (by simp)
lemma verify_h4_top_low_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 y0 y1 y0' : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v)
   (hy01 : y0 ≠ y1) (hy00' : y0 ≠ y0') (hy10' : y1 ≠ y0')
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1)
   (k0 : ℕ) (hk0 : 2 ≤ k0)
   (Low Top : Finset (Sym2 (Fin n)))
   (hPart : Low ∪ Top = ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hDisj : Disjoint Low Top)
   (hTopCard : Top.card ≤ 5)
   (f_fixed : Sym2 (Fin n) → ℕ)
   (hLowImg : Low.image f_fixed = Ico 1 k0)
   (hTopImg : Top.image f_fixed = Ico (k0 + G.degree v + 2) (G.edgeFinset.card + 1))
   (hTopEdge : ∀ e ∈ Top,
     (e = s(w0, y0') ∧ f_fixed e = k0 + G.degree v + 2 ∧ ∃ ew ∈ Low, w0 ∈ ew) ∨
     (w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e)) :
   ∀ i j : Fin (G.degree v + 2), i ≠ j →
     (∑ e ∈ ((outInc G v w0).erase s(w0, y0)).erase s(w1, y1), f_fixed e) + (k0 + i.1) <
       (∑ r ∈ range (G.degree v + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1) ∧
     ∀ x ∈ G.neighborFinset v,
       ((∑ e ∈ ((outInc G v x).erase s(w0, y0)).erase s(w1, y1), f_fixed e) +
         (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0)) +
         skip2 k0 (G.degree v) i j (rankIn (G.neighborFinset v) (fun z =>
           (∑ e ∈ ((outInc G v z).erase s(w0, y0)).erase s(w1, y1), f_fixed e) +
             (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x) <
       (∑ r ∈ range (G.degree v + 2), (k0 + r)) - (k0 + i.1) - (k0 + j.1) := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let F := ((outEdges G v).erase e0).erase e1
 have he0_out : e0 ∈ outEdges G v := by
   simp only [outEdges, e0, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv_mem⟩; rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : e1 ∈ outEdges G v := by
   simp only [outEdges, e1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv_mem⟩; rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have he01_ne : e0 ≠ e1 := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 have hF_card : F.card = (outEdges G v).card - 2 := by
   dsimp only [F]
   rw [card_erase_of_mem (mem_erase.mpr ⟨he01_ne.symm, he1_out⟩), card_erase_of_mem he0_out]
   omega
 have hLowCard : Low.card = k0 - 1 := by
   have h1 : Low.card + Top.card = F.card := by
     rw [← card_union_of_disjoint hDisj, hPart]
   have hL_ge : k0 - 1 ≤ Low.card := by
     have hc := card_image_le (f := f_fixed) (s := Low)
     rw [hLowImg, Nat.card_Ico] at hc; exact hc
   have hT_ge : G.edgeFinset.card + 1 - (k0 + Δ + 2) ≤ Top.card := by
     have hc := card_image_le (f := f_fixed) (s := Top)
     rw [hTopImg, Nat.card_Ico] at hc; exact hc
   have hEcard := edgeFinset_card_eq_out_add_deg G v
   have hk_ge2 : 2 ≤ (outEdges G v).card := by
     have hc := card_le_card (insert_subset he0_out (singleton_subset_iff.mpr he1_out))
     rw [card_insert_of_notMem (by simp [he01_ne]), card_singleton] at hc; exact hc
   dsimp only [Δ] at hT_ge
   omega
 have hTopCard_eq : G.edgeFinset.card = k0 + Δ + 1 + Top.card := by
   have h1 : Low.card + Top.card = F.card := by
     rw [← card_union_of_disjoint hDisj, hPart]
   have hEcard := edgeFinset_card_eq_out_add_deg G v
   have hk_ge2 : 2 ≤ (outEdges G v).card := by
     have hc := card_le_card (insert_subset he0_out (singleton_subset_iff.mpr he1_out))
     rw [card_insert_of_notMem (by simp [he01_ne]), card_singleton] at hc; exact hc
   dsimp only [Δ]; omega
 have hLowInj : Set.InjOn f_fixed Low := by
   apply Finset.injOn_of_card_image_eq
   rw [hLowImg, Nat.card_Ico]; exact hLowCard.symm
 have hLowLe : ∀ e ∈ Low, f_fixed e ≤ k0 - 1 := by
   intro e he
   have hm : f_fixed e ∈ Low.image f_fixed := mem_image_of_mem _ he
   rw [hLowImg, mem_Ico] at hm; omega
 have hTopLe : ∀ e ∈ Top, f_fixed e ≤ k0 + Δ + 1 + Top.card := by
   intro e he
   have hm : f_fixed e ∈ Top.image f_fixed := mem_image_of_mem _ he
   rw [hTopImg, mem_Ico] at hm; omega
 have hsplit_u : ∀ u : Fin n,
     ((outInc G v u).erase e0).erase e1 =
       (Low.filter (fun e => u ∈ e)) ∪ (Top.filter (fun e => u ∈ e)) := by
   intro u; ext e
   simp only [mem_erase, outInc, mem_filter, mem_union]
   have hmem : e ∈ Low ∨ e ∈ Top ↔ e ≠ e1 ∧ e ≠ e0 ∧ e ∈ outEdges G v := by
     rw [← mem_union, hPart, mem_erase, mem_erase]
   tauto
 have hsum_u : ∀ u : Fin n,
     ∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e =
       (∑ e ∈ Low.filter (fun e => u ∈ e), f_fixed e) +
       (∑ e ∈ Top.filter (fun e => u ∈ e), f_fixed e) := by
   intro u; rw [hsplit_u u]
   exact sum_union (hDisj.mono (filter_subset _ _) (filter_subset _ _))
 have hcard_u : ∀ u : Fin n,
     (((outInc G v u).erase e0).erase e1).card =
       (Low.filter (fun e => u ∈ e)).card + (Top.filter (fun e => u ∈ e)).card := by
   intro u; rw [hsplit_u u]
   exact card_union_of_disjoint (hDisj.mono (filter_subset _ _) (filter_subset _ _))
 have halow_bd : ∀ u : Fin n,
     let s := (Low.filter (fun e => u ∈ e)).card
     s ≤ k0 - 1 ∧
     2 * (∑ e ∈ Low.filter (fun e => u ∈ e), f_fixed e) + s * (s - 1) ≤ 2 * s * (k0 - 1) := by
   intro u
   refine ⟨(card_le_card (filter_subset _ _)).trans (le_of_eq hLowCard), ?_⟩
   exact two_mul_sum_le_of_injOn _ _ f_fixed (k0 - 1) rfl
     (hLowInj.mono (filter_subset _ _)) (fun e he => hLowLe e (mem_filter.mp he).1)
 have hsumP_eq : 2 * (∑ r ∈ range (Δ + 2), (k0 + r)) = (Δ + 2) * (2 * k0 + Δ + 1) := by
   have h := two_mul_sum_range_add (Δ + 2) k0
   have hsub : Δ + 2 - 1 = Δ + 1 := by omega
   rw [hsub] at h
   linarith
 intro i j hij
 have hi_lt : i.1 < Δ + 2 := i.2
 have hj_lt : j.1 < Δ + 2 := j.2
 have hij_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
 refine ⟨?_, ?_⟩
 ·
   rw [hsum_u w0]
   obtain ⟨hsk0, halow⟩ := halow_bd w0
   have hcard_w0 : (((outInc G v w0).erase e0).erase e1).card ≤ Δ - 1 := by
     have he0_in : e0 ∈ outInc G v w0 := mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left w0 y0⟩
     have h1 : ((outInc G v w0).erase e0).card + 1 = (outInc G v w0).card := card_erase_add_one he0_in
     have h2 := card_erase_le (a := e1) (s := (outInc G v w0).erase e0)
     have h3 := outInc_card_nonneighbor G v hw0v hw0N
     have h4 := hMax w0
     dsimp only [Δ]; omega
   have hTop_w0_sub : Top.filter (fun e => w0 ∈ e) ⊆ {s(w0, y0')} := by
     intro e he
     rcases hTopEdge e (mem_filter.mp he).1 with ⟨rfl, _, _⟩ | ⟨_, hnot, _⟩
     · exact mem_singleton_self _
     · exact absurd (mem_filter.mp he).2 hnot
   have hTop_w0_card : (Top.filter (fun e => w0 ∈ e)).card ≤ 1 :=
     (card_le_card hTop_w0_sub).trans (by simp)
   have hcu := hcard_u w0
   have hbounds :
       ((Low.filter (fun e => w0 ∈ e)).card ≤ Δ - 2 ∧
         ∑ e ∈ Top.filter (fun e => w0 ∈ e), f_fixed e ≤ k0 + Δ + 1 + Top.card) ∨
       ((Low.filter (fun e => w0 ∈ e)).card ≤ Δ - 1 ∧
         ∑ e ∈ Top.filter (fun e => w0 ∈ e), f_fixed e = 0) := by
     by_cases h0 : (Top.filter (fun e => w0 ∈ e)).card = 0
     · right
       rw [card_eq_zero.mp h0, sum_empty]
       exact ⟨by omega, rfl⟩
     · left
       have h1 : (Top.filter (fun e => w0 ∈ e)).card = 1 := by omega
       refine ⟨by omega, ?_⟩
       calc ∑ e ∈ Top.filter (fun e => w0 ∈ e), f_fixed e
           ≤ ∑ _e ∈ Top.filter (fun e => w0 ∈ e), (k0 + Δ + 1 + Top.card) :=
             sum_le_sum (fun e he => hTopLe e (mem_filter.mp he).1)
         _ = (Top.filter (fun e => w0 ∈ e)).card * (k0 + Δ + 1 + Top.card) := by simp
         _ = k0 + Δ + 1 + Top.card := by rw [h1, one_mul]
   exact arith_two_shift_h4_w0 hΔ hk0 hTopCard hi_lt hj_lt hij_ne hsumP_eq hbounds hsk0 halow
 ·
   intro x hx
   let a_cur : Fin n → ℕ := fun z =>
     (∑ e ∈ ((outInc G v z).erase s(w0, y0)).erase s(w1, y1), f_fixed e) +
       (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)
   have hrx : rankIn N a_cur x < Δ :=
     lt_of_lt_of_eq (rankIn_lt N a_cur hx) (G.card_neighborFinset_eq_degree v)
   obtain ⟨z, hz_lt, hzi, hzj, hz_eq⟩ := skip2_eq_add_exists k0 Δ i j hij hrx
   change (∑ e ∈ ((outInc G v x).erase e0).erase e1, f_fixed e) +
     (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0) +
     skip2 k0 Δ i j (rankIn N a_cur x) < _
   rw [hz_eq, hsum_u x]
   obtain ⟨hsk0, halow⟩ := halow_bd x
   have hcu := hcard_u x
   have hout_x : (outInc G v x).card = G.degree x - 1 := outInc_card_neighbor G v hx
   have hdeg_x : G.degree x ≤ Δ := hMax x
   by_cases hxy0 : x = y0
   ·
     have hxy1 : x ≠ y1 := hxy0 ▸ hy01
     rw [if_pos hxy0, if_neg hxy1, add_zero]
     have hcard_x : (((outInc G v x).erase e0).erase e1).card ≤ Δ - 2 := by
       have he0_in : e0 ∈ outInc G v x :=
         mem_filter.mpr ⟨he0_out, hxy0 ▸ Sym2.mem_mk_right w0 y0⟩
       have h1 := card_erase_add_one he0_in
       have h2 := card_erase_le (a := e1) (s := (outInc G v x).erase e0)
       dsimp only [Δ]; omega
     have hTop_x_sub : Top.filter (fun e => x ∈ e) ⊆ {s(w1, x)} := by
       intro e he
       rcases hTopEdge e (mem_filter.mp he).1 with ⟨rfl, _, _⟩ | ⟨hw1_e, _, _⟩
       · exfalso
         have hmem : y0 ∈ s(w0, y0') := hxy0 ▸ (mem_filter.mp he).2
         rcases Sym2.mem_iff.mp hmem with h1 | h2
         · exact hw0N (h1 ▸ hy0N)
         · exact hy00' h2
       · rw [mem_singleton]
         rcases Sym2.mem_iff_exists.mp hw1_e with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp (mem_filter.mp he).2 with h1 | h2
         · exact absurd (h1 ▸ hx) hw1N
         · rw [h2]
     have hTop_x_card : (Top.filter (fun e => x ∈ e)).card ≤ 1 :=
       (card_le_card hTop_x_sub).trans (by simp)
     have hbounds :
         ((Low.filter (fun e => x ∈ e)).card ≤ Δ - 3 ∧
           ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e ≤ k0 + Δ + 1 + Top.card) ∨
         ((Low.filter (fun e => x ∈ e)).card ≤ Δ - 2 ∧
           ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e = 0) := by
       by_cases h0 : (Top.filter (fun e => x ∈ e)).card = 0
       · right; rw [card_eq_zero.mp h0, sum_empty]; exact ⟨by omega, rfl⟩
       · left
         have h1 : (Top.filter (fun e => x ∈ e)).card = 1 := by omega
         refine ⟨by omega, ?_⟩
         calc ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e
             ≤ ∑ _e ∈ Top.filter (fun e => x ∈ e), (k0 + Δ + 1 + Top.card) :=
               sum_le_sum (fun e he => hTopLe e (mem_filter.mp he).1)
           _ = (Top.filter (fun e => x ∈ e)).card * (k0 + Δ + 1 + Top.card) := by simp
           _ = k0 + Δ + 1 + Top.card := by rw [h1, one_mul]
     exact arith_two_shift_h4_y0 hΔ hk0 hTopCard hi_lt hj_lt hz_lt hij_ne hzi.symm hzj.symm
       hsumP_eq hbounds hsk0 halow
   · by_cases hxy1 : x = y1
     ·
       rw [if_neg hxy0, if_pos hxy1, add_zero]
       have hTop_empty : Top.filter (fun e => x ∈ e) = ∅ := by
         rw [eq_empty_iff_forall_notMem]
         intro e he
         rcases hTopEdge e (mem_filter.mp he).1 with ⟨rfl, _, _⟩ | ⟨_, _, hny1⟩
         · have hmem : y1 ∈ s(w0, y0') := hxy1 ▸ (mem_filter.mp he).2
           rcases Sym2.mem_iff.mp hmem with h1 | h2
           · exact hw0N (h1 ▸ hy1N)
           · exact hy10' h2
         · exact hny1 (hxy1 ▸ (mem_filter.mp he).2)
       rw [hTop_empty, sum_empty, add_zero]
       have hcard_x : (((outInc G v x).erase e0).erase e1).card ≤ Δ - 2 := by
         have he1_in : e1 ∈ (outInc G v x).erase e0 :=
           mem_erase.mpr ⟨he01_ne.symm, mem_filter.mpr ⟨he1_out, hxy1 ▸ Sym2.mem_mk_right w1 y1⟩⟩
         have h1 := card_erase_add_one he1_in
         have h2 := card_erase_le (a := e0) (s := outInc G v x)
         dsimp only [Δ]; omega
       have hsD : (Low.filter (fun e => x ∈ e)).card ≤ Δ - 2 := by
         rw [hTop_empty, card_empty, add_zero] at hcu; omega
       exact arith_two_shift_h4_y1 (by omega) (by omega) hi_lt hj_lt hz_lt hij_ne hzi.symm hzj.symm
         hsumP_eq hsD hsk0 halow
     ·
       rw [if_neg hxy0, if_neg hxy1, add_zero, add_zero]
       have hcard_x : (((outInc G v x).erase e0).erase e1).card ≤ Δ - 1 := by
         have h1 := card_erase_le (a := e1) (s := (outInc G v x).erase e0)
         have h2 := card_erase_le (a := e0) (s := outInc G v x)
         dsimp only [Δ]; omega
       have hTop_sub : Top.filter (fun e => x ∈ e) ⊆ {s(w0, y0'), s(w1, x)} := by
         intro e he
         simp only [mem_insert, mem_singleton]
         rcases hTopEdge e (mem_filter.mp he).1 with ⟨rfl, _, _⟩ | ⟨hw1_e, _, _⟩
         · left; rfl
         · right
           rcases Sym2.mem_iff_exists.mp hw1_e with ⟨c, rfl⟩
           rcases Sym2.mem_iff.mp (mem_filter.mp he).2 with h1 | h2
           · exact absurd (h1 ▸ hx) hw1N
           · rw [h2]
       by_cases h2top : (Top.filter (fun e => x ∈ e)).card = 2
       ·
         have hne_pair : s(w0, y0') ≠ s(w1, x) := by
           intro h; rw [Sym2.eq_iff] at h
           rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
           · exact hw01 h1
           · exact hw0N (h1 ▸ hx)
         have hEq_pair : Top.filter (fun e => x ∈ e) = {s(w0, y0'), s(w1, x)} :=
           eq_of_subset_of_card_le hTop_sub (by rw [card_pair hne_pair, h2top])
         have hmem0 : s(w0, y0') ∈ Top.filter (fun e => x ∈ e) := by rw [hEq_pair]; simp
         have hmem1 : s(w1, x) ∈ Top.filter (fun e => x ∈ e) := by rw [hEq_pair]; simp
         have hx_y0' : x = y0' := by
           rcases Sym2.mem_iff.mp (mem_filter.mp hmem0).2 with h1 | h2
           · exact absurd (h1 ▸ hx) hw0N
           · exact h2
         rcases hTopEdge s(w0, y0') (mem_filter.mp hmem0).1 with ⟨_, hf0_val, ew, hew_low, hw0_ew⟩ | ⟨_, hnot, _⟩
         ·
           have hew_not_x : ew ∉ Low.filter (fun e => x ∈ e) := by
             intro hm
             have hx_ew : x ∈ ew := (mem_filter.mp hm).2
             have hew_eq : ew = s(w0, y0') := by
               rcases Sym2.mem_iff_exists.mp hw0_ew with ⟨c, rfl⟩
               rcases Sym2.mem_iff.mp hx_ew with h1 | h2
               · exact absurd (h1 ▸ hx) hw0N
               · rw [← hx_y0', h2]
             exact Finset.disjoint_left.mp hDisj hew_low (hew_eq ▸ (mem_filter.mp hmem0).1)
           have hsk0_tight : (Low.filter (fun e => x ∈ e)).card + 2 ≤ k0 := by
             have hsub : insert ew (Low.filter (fun e => x ∈ e)) ⊆ Low :=
               insert_subset hew_low (filter_subset _ _)
             have hc := card_le_card hsub
             rw [card_insert_of_notMem hew_not_x, hLowCard] at hc
             omega
           have hsum_top : ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e ≤
               (k0 + Δ + 2) + (k0 + Δ + 1 + Top.card) := by
             rw [hEq_pair, sum_pair hne_pair, hf0_val]
             have h1 := hTopLe s(w1, x) (mem_filter.mp hmem1).1
             omega
           have hsD : (Low.filter (fun e => x ∈ e)).card ≤ Δ - 3 := by omega
           exact arith_two_shift_h4_N2 hΔ hTopCard hi_lt hj_lt hz_lt hij_ne hzi.symm hzj.symm
             hsumP_eq hsD hsk0_tight hsum_top halow
         · exact absurd (Sym2.mem_mk_left w0 y0') hnot
       ·
         have hTop_card_le1 : (Top.filter (fun e => x ∈ e)).card ≤ 1 := by
           have hle2 := (card_le_card hTop_sub).trans (card_le_two)
           omega
         have hbounds :
             ((Low.filter (fun e => x ∈ e)).card ≤ Δ - 2 ∧
               ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e ≤ k0 + Δ + 1 + Top.card) ∨
             ((Low.filter (fun e => x ∈ e)).card ≤ Δ - 1 ∧
               ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e = 0) := by
           by_cases h0 : (Top.filter (fun e => x ∈ e)).card = 0
           · right; rw [card_eq_zero.mp h0, sum_empty]; exact ⟨by omega, rfl⟩
           · left
             have h1 : (Top.filter (fun e => x ∈ e)).card = 1 := by omega
             refine ⟨by omega, ?_⟩
             calc ∑ e ∈ Top.filter (fun e => x ∈ e), f_fixed e
                 ≤ ∑ _e ∈ Top.filter (fun e => x ∈ e), (k0 + Δ + 1 + Top.card) :=
                   sum_le_sum (fun e he => hTopLe e (mem_filter.mp he).1)
               _ = (Top.filter (fun e => x ∈ e)).card * (k0 + Δ + 1 + Top.card) := by simp
               _ = k0 + Δ + 1 + Top.card := by rw [h1, one_mul]
         exact arith_two_shift_h4_N1 hΔ (by omega) hTopCard hi_lt hj_lt hz_lt hij_ne hzi.symm hzj.symm
           hsumP_eq hbounds halow
end TwoShiftWiring
section R2LargeDelta
lemma arith_case22_sv_quad {a D : ℕ} (h2 : 2 ≤ D) (ha : 2 * a = (D - 2) * (D - 1)) :
   2 * (a + (D + 2) + (D + 3)) = D * D + D + 12 := by
 have h1 : 1 ≤ D := by omega
 zify [h2, h1] at ha ⊢
 nlinarith
lemma arith_case22_lt_sv_2 {a sv D : ℕ} (hD : 4 ≤ D) (hsv : 2 * sv = D * D + D + 12)
   (ha : a ≤ 2 * D + 4) : a < sv := by
 zify at hD hsv ha ⊢; nlinarith
lemma arith_case22_lt_sv_3 {a sv D : ℕ} (hD : 5 ≤ D) (hsv : 2 * sv = D * D + D + 12)
   (ha : a ≤ 3 * D + 4) : a < sv := by
 zify at hD hsv ha ⊢; nlinarith
lemma antimagic_of_r2_case22_same {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 5 ≤ G.degree v)
   (w0 w1 y0 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hk : (outEdges G v).card = 3)
   (hne_01_0 : s(w0, w1) ≠ s(w0, y0)) (hne_01_1 : s(w0, w1) ≠ s(w1, y0)) (hne_0_1 : s(w0, y0) ≠ s(w1, y0))
   (hout_eq : outEdges G v = {s(w0, w1), s(w0, y0), s(w1, y0)}) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 have hNcard : N.card = Δ := G.card_neighborFinset_eq_degree v
 have houtSum_3 : ∀ (f_out : Sym2 (Fin n) → ℕ) (u : Fin n),
     outSum G v f_out u =
       (if u = w0 ∨ u = w1 then f_out s(w0, w1) else 0) +
       (if u = w0 ∨ u = y0 then f_out s(w0, y0) else 0) +
       (if u = w1 ∨ u = y0 then f_out s(w1, y0) else 0) := by
   intro f_out u; unfold outSum outInc
   rw [hout_eq, sum_filter, sum_insert (by simp [hne_01_0, hne_01_1]),
     sum_insert (by simp [hne_0_1]), sum_singleton]
   simp only [Sym2.mem_iff]; omega
 let f_out : Sym2 (Fin n) → ℕ := fun e =>
   if e = s(w0, w1) then Δ - 1 else if e = s(w0, y0) then Δ else Δ + 1
 let b : ℕ → ℕ := fun j => if j < Δ - 2 then j + 1 else j + 4
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ := by
   intro j₁ j₂ h1 h2; dsimp only [b]; split_ifs <;> omega
 have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [hout_eq, edgeFinset_card_eq_out_add_deg G v, hk]
   ext m
   simp only [mem_union, mem_image, mem_insert, mem_singleton, mem_range, mem_Icc, f_out, b]
   constructor
   · rintro (⟨e, rfl | rfl | rfl, rfl⟩ | ⟨j, hj, rfl⟩)
     · simp; dsimp only [Δ]; omega
     · simp [hne_01_0.symm]; dsimp only [Δ]; omega
     · simp [hne_01_1.symm, hne_0_1.symm]; dsimp only [Δ]; omega
     · split_ifs <;> dsimp only [Δ] at * <;> omega
   · rintro ⟨h1, h2⟩
     by_cases hm1 : m ≤ Δ - 2
     · right; exact ⟨m - 1, by dsimp only [Δ] at *; omega, by rw [if_pos (by omega)]; omega⟩
     · by_cases hm2 : m = Δ - 1
       · left; exact ⟨s(w0, w1), Or.inl rfl, by simp [hm2]⟩
       · by_cases hm3 : m = Δ
         · left; exact ⟨s(w0, y0), Or.inr (Or.inl rfl), by simp [hne_01_0.symm, hm3]⟩
         · by_cases hm4 : m = Δ + 1
           · left; exact ⟨s(w1, y0), Or.inr (Or.inr rfl), by simp [hne_01_1.symm, hne_0_1.symm, hm4]⟩
           · right; exact ⟨m - 4, by dsimp only [Δ] at *; omega, by rw [if_neg (by omega)]; omega⟩
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ := exists_star_sorted_labelling G v f_out b hRange
 have hf01 : f_out s(w0, w1) = Δ - 1 := if_pos rfl
 have hf0 : f_out s(w0, y0) = Δ := by dsimp only [f_out]; rw [if_neg hne_01_0.symm, if_pos rfl]
 have hf1 : f_out s(w1, y0) = Δ + 1 := by
   dsimp only [f_out]; rw [if_neg hne_01_1.symm, if_neg hne_0_1.symm]
 have hsv_eq : 2 * vSum G l v = Δ * Δ + Δ + 12 := by
   rw [hvSum]
   have hsplit : ∑ j ∈ range Δ, b j =
       (∑ j ∈ range (Δ - 2), (j + 1)) + b (Δ - 2) + b (Δ - 1) := by
     have h1 : Δ = (Δ - 2) + 1 + 1 := by dsimp only [Δ]; omega
     conv_lhs => rw [h1, sum_range_succ, sum_range_succ]
     have h_eq1 : (Δ - 2) + 1 = Δ - 1 := by dsimp only [Δ]; omega
     rw [h_eq1]; congr 1; congr 1
     apply sum_congr rfl; intro j hj; rw [mem_range] at hj; dsimp only [b]; rw [if_pos hj]
   change 2 * (∑ j ∈ range Δ, b j) = _
   rw [hsplit]
   have hb1 : b (Δ - 2) = Δ + 2 := by dsimp only [b]; rw [if_neg (by omega)]; omega
   have hb2 : b (Δ - 1) = Δ + 3 := by dsimp only [b]; rw [if_neg (by omega)]; omega
   have hsum_low : 2 * ∑ j ∈ range (Δ - 2), (j + 1) = (Δ - 2) * (Δ - 1) := by
     have h := two_mul_sum_range_add (Δ - 2) 1
     have hcongr : ∑ j ∈ range (Δ - 2), (j + 1) = ∑ j ∈ range (Δ - 2), (1 + j) :=
       sum_congr rfl (fun _ _ => add_comm _ _)
     rw [hcongr, h]
     have hD2 : 2 ≤ Δ := by omega
     have hD3 : 1 ≤ Δ - 2 := by omega
     have hD1 : 1 ≤ Δ := by omega
     zify [hD2, hD3, hD1]; ring
   rw [hb1, hb2]; exact arith_case22_sv_quad (by omega) hsum_low
 have hsw0_val : vSum G l w0 = 2 * Δ - 1 := by
   rw [hwSum w0 hw0v hw0N, houtSum_3 f_out w0, hf01, hf0, hf1]
   have : w0 ≠ y0 := fun h => hw0N (h ▸ hy0N)
   simp [hw01, this]; omega
 have hsw1_val : vSum G l w1 = 2 * Δ := by
   rw [hwSum w1 hw1v hw1N, houtSum_3 f_out w1, hf01, hf0, hf1]
   have : w1 ≠ y0 := fun h => hw1N (h ▸ hy0N)
   simp [hw01.symm, this]; omega
 have ha_y0 : outSum G v f_out y0 = 2 * Δ + 1 := by
   rw [houtSum_3 f_out y0, hf01, hf0, hf1]
   have h1 : y0 ≠ w0 := fun h => hw0N (h ▸ hy0N)
   have h2 : y0 ≠ w1 := fun h => hw1N (h ▸ hy0N)
   simp [h1, h2]; omega
 have ha_other : ∀ z ∈ N, z ≠ y0 → outSum G v f_out z = 0 := by
   intro z hz hzy0
   rw [houtSum_3 f_out z, hf01, hf0, hf1]
   have h1 : z ≠ w0 := fun h => hw0N (h ▸ hz)
   have h2 : z ≠ w1 := fun h => hw1N (h ▸ hz)
   simp [h1, h2, hzy0]
 have hrank_y0 : rankIn N (outSum G v f_out) y0 = Δ - 1 := by
   unfold rankIn
   have hfilt : N.filter (fun z => outSum G v f_out z < outSum G v f_out y0 ∨
       (outSum G v f_out z = outSum G v f_out y0 ∧ z < y0)) = N.erase y0 := by
     ext z; simp only [mem_filter, mem_erase]
     constructor
     · rintro ⟨hzN, hlt | ⟨_, hlt⟩⟩
       · exact ⟨fun h => by subst h; omega, hzN⟩
       · exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hzN⟩
     · rintro ⟨hzy, hzN⟩
       exact ⟨hzN, Or.inl (by rw [ha_other z hzN hzy, ha_y0]; omega)⟩
   rw [hfilt, card_erase_of_mem hy0N, hNcard]
 have hne_all : ∀ x ∈ N, vSum G l x ≠ vSum G l v ∧ vSum G l x ≠ vSum G l w0 ∧ vSum G l x ≠ vSum G l w1 := by
   intro x hx
   by_cases hxy0 : x = y0
   · subst hxy0
     have hsy0 : vSum G l x = 3 * Δ + 4 := by
       rw [hxSum x hx, ha_y0]; change 2 * Δ + 1 + b (rankIn N (outSum G v f_out) x) = 3 * Δ + 4
       rw [hrank_y0]; dsimp only [b]; rw [if_neg (by omega)]; omega
     have hlt_v := arith_case22_lt_sv_3 hΔ hsv_eq (show vSum G l x ≤ 3 * Δ + 4 by omega)
     omega
   · have hsx_le : vSum G l x ≤ Δ + 2 := by
       rw [hxSum x hx, ha_other x hx hxy0, zero_add]
       have hr_lt : rankIn N (outSum G v f_out) x < Δ :=
         lt_of_lt_of_eq (rankIn_lt N (outSum G v f_out) hx) hNcard
       have hr_ne : rankIn N (outSum G v f_out) x ≠ Δ - 1 := by
         rw [← hrank_y0]; exact fun h => hxy0 (rankIn_injOn N _ hx hy0N h)
       change b (rankIn N (outSum G v f_out) x) ≤ Δ + 2
       generalize rankIn N (outSum G v f_out) x = rx at hr_lt hr_ne ⊢
       dsimp only [b]; split_ifs <;> omega
     have hlt_v := arith_case22_lt_sv_3 hΔ hsv_eq (show vSum G l x ≤ 3 * Δ + 4 by omega)
     omega
 have hw0_lt_v := arith_case22_lt_sv_3 hΔ hsv_eq (show vSum G l w0 ≤ 3 * Δ + 4 by omega)
 have hw1_lt_v := arith_case22_lt_sv_3 hΔ hsv_eq (show vSum G l w1 ≤ 3 * Δ + 4 by omega)
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · exact (ne_of_lt hw0_lt_v).symm
 · exact (ne_of_lt hw1_lt_v).symm
 · exact (hne_all z hzN).1.symm
 · exact ne_of_lt hw0_lt_v
 · exact absurd rfl huz
 · rw [hsw0_val, hsw1_val]; omega
 · exact (hne_all z hzN).2.1.symm
 · exact ne_of_lt hw1_lt_v
 · rw [hsw0_val, hsw1_val]; omega
 · exact absurd rfl huz
 · exact (hne_all z hzN).2.2.symm
 · exact (hne_all u huN).1
 · exact (hne_all u huN).2.1
 · exact (hne_all u huN).2.2
 · rw [hxSum u huN, hxSum z hzN]
   exact star_sorted_neighbor_ne N _ b (by
     intro j₁ j₂ h1 h2; rw [hNcard] at h2; exact hStarMono j₁ j₂ h1 h2) huN hzN huz
lemma case22_p_sub2_setup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 4 ≤ G.degree v)
   (w0 w1 y0 y1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v)
   (hk : (outEdges G v).card = 3)
   (hne_01_0 : s(w0, w1) ≠ s(w0, y0)) (hne_01_1 : s(w0, w1) ≠ s(w1, y1)) (hne_0_1 : s(w0, y0) ≠ s(w1, y1))
   (hout_eq : outEdges G v = {s(w0, w1), s(w0, y0), s(w1, y1)}) :
   let Δ := G.degree v
   let f_out : Sym2 (Fin n) → ℕ := fun e =>
     if e = s(w0, w1) then Δ - 1 else if e = s(w0, y0) then Δ else Δ + 1
   let b : ℕ → ℕ := fun j => if j < Δ - 2 then j + 1 else j + 4
   ∃ l : Sym2 (Fin n) → ℕ,
     Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
     2 * vSum G l v = Δ * Δ + Δ + 12 ∧
     vSum G l w0 = 2 * Δ - 1 ∧
     vSum G l w1 = 2 * Δ ∧
     (∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂) ∧
     (∀ x ∈ G.neighborFinset v,
       vSum G l x = outSum G v f_out x + b (rankIn (G.neighborFinset v) (outSum G v f_out) x)) ∧
     (∀ u : Fin n,
       outSum G v f_out u =
         (if u = w0 ∨ u = w1 then Δ - 1 else 0) +
         (if u = w0 ∨ u = y0 then Δ else 0) +
         (if u = w1 ∨ u = y1 then Δ + 1 else 0)) := by
 classical
 let Δ := G.degree v
 let f_out : Sym2 (Fin n) → ℕ := fun e =>
   if e = s(w0, w1) then Δ - 1 else if e = s(w0, y0) then Δ else Δ + 1
 let b : ℕ → ℕ := fun j => if j < Δ - 2 then j + 1 else j + 4
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ := by
   intro j₁ j₂ h1 h2; dsimp only [b]; split_ifs <;> omega
 have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [hout_eq, edgeFinset_card_eq_out_add_deg G v, hk]
   ext m
   simp only [mem_union, mem_image, mem_insert, mem_singleton, mem_range, mem_Icc, f_out, b]
   constructor
   · rintro (⟨e, rfl | rfl | rfl, rfl⟩ | ⟨j, hj, rfl⟩)
     · simp; dsimp only [Δ]; omega
     · simp [hne_01_0.symm]; dsimp only [Δ]; omega
     · simp [hne_01_1.symm, hne_0_1.symm]; dsimp only [Δ]; omega
     · split_ifs <;> dsimp only [Δ] at * <;> omega
   · rintro ⟨h1, h2⟩
     by_cases hm1 : m ≤ Δ - 2
     · right; exact ⟨m - 1, by dsimp only [Δ] at *; omega, by rw [if_pos (by omega)]; omega⟩
     · by_cases hm2 : m = Δ - 1
       · left; exact ⟨s(w0, w1), Or.inl rfl, by simp [hm2]⟩
       · by_cases hm3 : m = Δ
         · left; exact ⟨s(w0, y0), Or.inr (Or.inl rfl), by simp [hne_01_0.symm, hm3]⟩
         · by_cases hm4 : m = Δ + 1
           · left; exact ⟨s(w1, y1), Or.inr (Or.inr rfl), by simp [hne_01_1.symm, hne_0_1.symm, hm4]⟩
           · right; exact ⟨m - 4, by dsimp only [Δ] at *; omega, by rw [if_neg (by omega)]; omega⟩
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ := exists_star_sorted_labelling G v f_out b hRange
 have hf01 : f_out s(w0, w1) = Δ - 1 := if_pos rfl
 have hf0 : f_out s(w0, y0) = Δ := by dsimp only [f_out]; rw [if_neg hne_01_0.symm, if_pos rfl]
 have hf1 : f_out s(w1, y1) = Δ + 1 := by
   dsimp only [f_out]; rw [if_neg hne_01_1.symm, if_neg hne_0_1.symm]
 have houtSum_3 : ∀ u : Fin n,
     outSum G v f_out u =
       (if u = w0 ∨ u = w1 then Δ - 1 else 0) +
       (if u = w0 ∨ u = y0 then Δ else 0) +
       (if u = w1 ∨ u = y1 then Δ + 1 else 0) := by
   intro u; unfold outSum outInc
   rw [hout_eq, sum_filter, sum_insert (by simp [hne_01_0, hne_01_1]),
     sum_insert (by simp [hne_0_1]), sum_singleton, hf01, hf0, hf1]
   simp only [Sym2.mem_iff]; omega
 have hsv_eq : 2 * vSum G l v = Δ * Δ + Δ + 12 := by
   rw [hvSum]
   have hsplit : ∑ j ∈ range Δ, b j =
       (∑ j ∈ range (Δ - 2), (j + 1)) + b (Δ - 2) + b (Δ - 1) := by
     have h1 : Δ = (Δ - 2) + 1 + 1 := by dsimp only [Δ]; omega
     conv_lhs => rw [h1, sum_range_succ, sum_range_succ]
     have h_eq1 : (Δ - 2) + 1 = Δ - 1 := by dsimp only [Δ]; omega
     rw [h_eq1]; congr 1; congr 1
     apply sum_congr rfl; intro j hj; rw [mem_range] at hj; dsimp only [b]; rw [if_pos hj]
   change 2 * (∑ j ∈ range Δ, b j) = _
   rw [hsplit]
   have hb1 : b (Δ - 2) = Δ + 2 := by dsimp only [b]; rw [if_neg (by omega)]; omega
   have hb2 : b (Δ - 1) = Δ + 3 := by dsimp only [b]; rw [if_neg (by omega)]; omega
   have hsum_low : 2 * ∑ j ∈ range (Δ - 2), (j + 1) = (Δ - 2) * (Δ - 1) := by
     have h := two_mul_sum_range_add (Δ - 2) 1
     have hcongr : ∑ j ∈ range (Δ - 2), (j + 1) = ∑ j ∈ range (Δ - 2), (1 + j) :=
       sum_congr rfl (fun _ _ => add_comm _ _)
     rw [hcongr, h]
     have hD2 : 2 ≤ Δ := by omega
     have hD3 : 1 ≤ Δ - 2 := by omega
     have hD1 : 1 ≤ Δ := by omega
     zify [hD2, hD3, hD1]; ring
   rw [hb1, hb2]; exact arith_case22_sv_quad (by omega) hsum_low
 have hsw0_val : vSum G l w0 = 2 * Δ - 1 := by
   rw [hwSum w0 hw0v hw0N, houtSum_3 w0]
   have : w0 ≠ y1 := fun h => hw0N (h ▸ hy1N)
   simp [hw01, this]; omega
 have hsw1_val : vSum G l w1 = 2 * Δ := by
   rw [hwSum w1 hw1v hw1N, houtSum_3 w1]
   have : w1 ≠ y0 := fun h => hw1N (h ▸ hy0N)
   simp [hw01.symm, this]; omega
 exact ⟨l, hBij, hsv_eq, hsw0_val, hsw1_val, hStarMono, hxSum, houtSum_3⟩
lemma antimagic_of_r2_case22_diff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 4 ≤ G.degree v)
   (w0 w1 y0 y1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hy_ne : y0 ≠ y1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hk : (outEdges G v).card = 3)
   (hne_01_0 : s(w0, w1) ≠ s(w0, y0)) (hne_01_1 : s(w0, w1) ≠ s(w1, y1)) (hne_0_1 : s(w0, y0) ≠ s(w1, y1))
   (hout_eq : outEdges G v = {s(w0, w1), s(w0, y0), s(w1, y1)}) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 have hNcard : N.card = Δ := G.card_neighborFinset_eq_degree v
 let f_out : Sym2 (Fin n) → ℕ := fun e =>
   if e = s(w0, w1) then Δ - 1 else if e = s(w0, y0) then Δ else Δ + 1
 let b : ℕ → ℕ := fun j => if j < Δ - 2 then j + 1 else j + 4
 obtain ⟨l, hBij, hsv_eq, hsw0_val, hsw1_val, hStarMono, hxSum, houtSum_3⟩ :=
   case22_p_sub2_setup G v hΔ w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N hy0N hy1N hk
     hne_01_0 hne_01_1 hne_0_1 hout_eq
 have ha_y0 : outSum G v f_out y0 = Δ := by
   rw [houtSum_3 y0]
   have h1 : y0 ≠ w0 := fun h => hw0N (h ▸ hy0N)
   have h2 : y0 ≠ w1 := fun h => hw1N (h ▸ hy0N)
   simp [h1, h2, hy_ne]; rfl
 have ha_y1 : outSum G v f_out y1 = Δ + 1 := by
   rw [houtSum_3 y1]
   have h1 : y1 ≠ w0 := fun h => hw0N (h ▸ hy1N)
   have h2 : y1 ≠ w1 := fun h => hw1N (h ▸ hy1N)
   simp [h1, h2, hy_ne.symm]; rfl
 have ha_other : ∀ z ∈ N, z ≠ y0 → z ≠ y1 → outSum G v f_out z = 0 := by
   intro z hz hzy0 hzy1
   rw [houtSum_3 z]
   have h1 : z ≠ w0 := fun h => hw0N (h ▸ hz)
   have h2 : z ≠ w1 := fun h => hw1N (h ▸ hz)
   simp [h1, h2, hzy0, hzy1]
 have hrank_y1 : rankIn N (outSum G v f_out) y1 = Δ - 1 := by
   unfold rankIn
   have hfilt : N.filter (fun z => outSum G v f_out z < outSum G v f_out y1 ∨
       (outSum G v f_out z = outSum G v f_out y1 ∧ z < y1)) = N.erase y1 := by
     ext z; simp only [mem_filter, mem_erase]
     constructor
     · rintro ⟨hzN, hlt | ⟨_, hlt⟩⟩
       · exact ⟨fun h => by subst h; omega, hzN⟩
       · exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hzN⟩
     · rintro ⟨hzy1, hzN⟩
       refine ⟨hzN, Or.inl ?_⟩
       by_cases hzy0 : z = y0
       · subst hzy0; rw [ha_y0, ha_y1]; omega
       · rw [ha_other z hzN hzy0 hzy1, ha_y1]; omega
   rw [hfilt, card_erase_of_mem hy1N, hNcard]
 have hrank_y0 : rankIn N (outSum G v f_out) y0 = Δ - 2 := by
   unfold rankIn
   have hfilt : N.filter (fun z => outSum G v f_out z < outSum G v f_out y0 ∨
       (outSum G v f_out z = outSum G v f_out y0 ∧ z < y0)) = (N.erase y1).erase y0 := by
     ext z; simp only [mem_filter, mem_erase]
     constructor
     · rintro ⟨hzN, hlt | ⟨heq, hlt⟩⟩
       · refine ⟨fun h => by subst h; omega, fun h => ?_, hzN⟩
         subst h; rw [ha_y1, ha_y0] at hlt; omega
       · refine ⟨fun h => by subst h; exact lt_irrefl _ hlt, fun h => ?_, hzN⟩
         subst h; rw [ha_y1, ha_y0] at heq; omega
     · rintro ⟨hzy0, hzy1, hzN⟩
       exact ⟨hzN, Or.inl (by rw [ha_other z hzN hzy0 hzy1, ha_y0]; omega)⟩
   rw [hfilt, card_erase_of_mem (mem_erase.mpr ⟨hy_ne, hy0N⟩), card_erase_of_mem hy1N, hNcard]
   omega
 have hne_all : ∀ x ∈ N, vSum G l x ≠ vSum G l v ∧ vSum G l x ≠ vSum G l w0 ∧ vSum G l x ≠ vSum G l w1 := by
   intro x hx
   by_cases hxy0 : x = y0
   · subst hxy0
     have hsy0 : vSum G l x = 2 * Δ + 2 := by
       rw [hxSum x hx, ha_y0]; change Δ + b (rankIn N (outSum G v f_out) x) = 2 * Δ + 2
       rw [hrank_y0]; dsimp only [b]; rw [if_neg (by omega)]; omega
     have hlt_v := arith_case22_lt_sv_2 hΔ hsv_eq (show vSum G l x ≤ 2 * Δ + 4 by omega)
     exact ⟨ne_of_lt hlt_v, by rw [hsy0, hsw0_val]; omega, by rw [hsy0, hsw1_val]; omega⟩
   · by_cases hxy1 : x = y1
     · subst hxy1
       have hsy1 : vSum G l x = 2 * Δ + 4 := by
         rw [hxSum x hx, ha_y1]; change Δ + 1 + b (rankIn N (outSum G v f_out) x) = 2 * Δ + 4
         rw [hrank_y1]; dsimp only [b]; rw [if_neg (by omega)]; omega
       have hlt_v := arith_case22_lt_sv_2 hΔ hsv_eq (show vSum G l x ≤ 2 * Δ + 4 by omega)
       exact ⟨ne_of_lt hlt_v, by rw [hsy1, hsw0_val]; omega, by rw [hsy1, hsw1_val]; omega⟩
     · have hsx_le : vSum G l x ≤ Δ - 2 := by
         rw [hxSum x hx, ha_other x hx hxy0 hxy1, zero_add]
         have hr_lt : rankIn N (outSum G v f_out) x < Δ :=
           lt_of_lt_of_eq (rankIn_lt N (outSum G v f_out) hx) hNcard
         have hr_ne0 : rankIn N (outSum G v f_out) x ≠ Δ - 2 := by
           rw [← hrank_y0]; exact fun h => hxy0 (rankIn_injOn N _ hx hy0N h)
         have hr_ne1 : rankIn N (outSum G v f_out) x ≠ Δ - 1 := by
           rw [← hrank_y1]; exact fun h => hxy1 (rankIn_injOn N _ hx hy1N h)
         change b (rankIn N (outSum G v f_out) x) ≤ Δ - 2
         generalize rankIn N (outSum G v f_out) x = rx at hr_lt hr_ne0 hr_ne1 ⊢
         have hr : rx < Δ - 2 := by omega
         dsimp only [b]; rw [if_pos hr]; omega
       have hlt_v := arith_case22_lt_sv_2 hΔ hsv_eq (show vSum G l x ≤ 2 * Δ + 4 by omega)
       exact ⟨ne_of_lt hlt_v, by rw [hsw0_val]; omega, by rw [hsw1_val]; omega⟩
 have hw0_lt_v := arith_case22_lt_sv_2 hΔ hsv_eq (show vSum G l w0 ≤ 2 * Δ + 4 by rw [hsw0_val]; omega)
 have hw1_lt_v := arith_case22_lt_sv_2 hΔ hsv_eq (show vSum G l w1 ≤ 2 * Δ + 4 by rw [hsw1_val]; omega)
 have hw0_ne_w1 : vSum G l w0 ≠ vSum G l w1 := by rw [hsw0_val, hsw1_val]; omega
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · exact (ne_of_lt hw0_lt_v).symm
 · exact (ne_of_lt hw1_lt_v).symm
 · exact (hne_all z hzN).1.symm
 · exact ne_of_lt hw0_lt_v
 · exact absurd rfl huz
 · exact hw0_ne_w1
 · exact (hne_all z hzN).2.1.symm
 · exact ne_of_lt hw1_lt_v
 · exact hw0_ne_w1.symm
 · exact absurd rfl huz
 · exact (hne_all z hzN).2.2.symm
 · exact (hne_all u huN).1
 · exact (hne_all u huN).2.1
 · exact (hne_all u huN).2.2
 · rw [hxSum u huN, hxSum z hzN]
   exact star_sorted_neighbor_ne N _ b (by
     intro j₁ j₂ h1 h2; rw [hNcard] at h2; exact hStarMono j₁ j₂ h1 h2) huN hzN huz
lemma antimagic_of_r2_case22 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 4 ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw01_adj : G.Adj w0 w1) (hd0 : G.degree w0 = 2) (hd1 : G.degree w1 = 2)
   (hk : (outEdges G v).card = 3) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 have hNcard : N.card = Δ := G.card_neighborFinset_eq_degree v
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw01_adj, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 have ⟨y0, hy0N, hw0y0⟩ : ∃ y0 ∈ N, G.Adj w0 y0 := by
   have hcard : ((G.neighborFinset w0).erase w1).card = 1 := by
     rw [card_erase_of_mem (mem_neighbor_of_adj hw01_adj), G.card_neighborFinset_eq_degree w0, hd0]
   obtain ⟨y0, hy0_eq⟩ := card_eq_one.mp hcard
   have hy0_mem : y0 ∈ (G.neighborFinset w0).erase w1 := by rw [hy0_eq]; simp
   have hy0_w1 : y0 ≠ w1 := ne_of_mem_erase hy0_mem
   have hadj : G.Adj w0 y0 := adj_of_mem_neighbor (mem_of_mem_erase hy0_mem)
   have hy0_in_N : y0 ∈ N := by
     rcases hAll y0 with rfl | rfl | rfl | hyN
     · exact absurd hadj.symm (fun h => hw0N (mem_neighbor_of_adj h))
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact absurd rfl hy0_w1
     · exact hyN
   exact ⟨y0, hy0_in_N, hadj⟩
 have ⟨y1, hy1N, hw1y1⟩ : ∃ y1 ∈ N, G.Adj w1 y1 := by
   have hcard : ((G.neighborFinset w1).erase w0).card = 1 := by
     rw [card_erase_of_mem (mem_neighbor_of_adj hw01_adj.symm), G.card_neighborFinset_eq_degree w1, hd1]
   obtain ⟨y1, hy1_eq⟩ := card_eq_one.mp hcard
   have hy1_mem : y1 ∈ (G.neighborFinset w1).erase w0 := by rw [hy1_eq]; simp
   have hy1_w0 : y1 ≠ w0 := ne_of_mem_erase hy1_mem
   have hadj : G.Adj w1 y1 := adj_of_mem_neighbor (mem_of_mem_erase hy1_mem)
   have hy1_in_N : y1 ∈ N := by
     rcases hAll y1 with rfl | rfl | rfl | hyN
     · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
     · exact absurd rfl hy1_w0
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact hyN
   exact ⟨y1, hy1_in_N, hadj⟩
 have he0_out : s(w0, y0) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : s(w1, y1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have hne_01_0 : s(w0, w1) ≠ s(w0, y0) := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
   · exact hw1N (h1 ▸ hy0N)
   · exact hw0N (h1 ▸ hy0N)
 have hne_01_1 : s(w0, w1) ≠ s(w1, y1) := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 have hne_0_1 : s(w0, y0) ≠ s(w1, y1) := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 have hout_eq : outEdges G v = {s(w0, w1), s(w0, y0), s(w1, y1)} := by
   symm
   apply eq_of_subset_of_card_le
   · intro e he; simp only [mem_insert, mem_singleton] at he
     rcases he with rfl | rfl | rfl <;> assumption
   · rw [card_insert_of_notMem (by simp [hne_01_0, hne_01_1]),
       card_insert_of_notMem (by simp [hne_0_1]), card_singleton, hk]
 by_cases hTiny : Δ = 4 ∧ y0 = y1
 · rcases hTiny with ⟨hD4, hy_eq⟩
   have houtSum_3 : ∀ (f_out : Sym2 (Fin n) → ℕ) (u : Fin n),
       outSum G v f_out u =
         (if u = w0 ∨ u = w1 then f_out s(w0, w1) else 0) +
         (if u = w0 ∨ u = y0 then f_out s(w0, y0) else 0) +
         (if u = w1 ∨ u = y1 then f_out s(w1, y1) else 0) := by
     intro f_out u; unfold outSum outInc
     rw [hout_eq, sum_filter, sum_insert (by simp [hne_01_0, hne_01_1]),
       sum_insert (by simp [hne_0_1]), sum_singleton]
     simp only [Sym2.mem_iff]; omega
   let f_out : Sym2 (Fin n) → ℕ := fun e =>
     if e = s(w0, w1) then 4 else if e = s(w0, y0) then 5 else 6
   let b : ℕ → ℕ := fun j => if j < 3 then j + 1 else 7
   have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ := by
     intro j₁ j₂ h1 h2; dsimp only [b]; split_ifs <;> omega
   have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
       Icc 1 G.edgeFinset.card := by
     rw [hout_eq, edgeFinset_card_eq_out_add_deg G v, hk]
     have hΔ' : G.degree v = 4 := hD4
     rw [hΔ']
     ext m
     simp only [mem_union, mem_image, mem_insert, mem_singleton, mem_range, mem_Icc, f_out, b]
     constructor
     · rintro (⟨e, rfl | rfl | rfl, rfl⟩ | ⟨j, hj, rfl⟩)
       · simp
       · simp [hne_01_0.symm]
       · simp [hne_01_1.symm, hne_0_1.symm]
       · split_ifs <;> omega
     · rintro ⟨h1, h2⟩
       have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
       rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · right; exact ⟨0, by omega, by simp⟩
       · right; exact ⟨1, by omega, by simp⟩
       · right; exact ⟨2, by omega, by simp⟩
       · left; exact ⟨s(w0, w1), Or.inl rfl, by simp⟩
       · left; exact ⟨s(w0, y0), Or.inr (Or.inl rfl), by simp [hne_01_0.symm]⟩
       · left; exact ⟨s(w1, y1), Or.inr (Or.inr rfl), by simp [hne_01_1.symm, hne_0_1.symm]⟩
       · right; exact ⟨3, by omega, by simp⟩
   obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ := exists_star_sorted_labelling G v f_out b hRange
   have hf01 : f_out s(w0, w1) = 4 := if_pos rfl
   have hf0 : f_out s(w0, y0) = 5 := by dsimp only [f_out]; rw [if_neg hne_01_0.symm, if_pos rfl]
   have hf1 : f_out s(w1, y1) = 6 := by
     dsimp only [f_out]; rw [if_neg hne_01_1.symm, if_neg hne_0_1.symm]
   have hsv_val : vSum G l v = 13 := by
     rw [hvSum]; change ∑ j ∈ range Δ, b j = 13; rw [hD4]; decide
   have hsw0_val : vSum G l w0 = 9 := by
     rw [hwSum w0 hw0v hw0N, houtSum_3 f_out w0, hf01, hf0, hf1]
     have : w0 ≠ y1 := fun h => hw0N (h ▸ hy1N)
     simp [hw01, this]
   have hsw1_val : vSum G l w1 = 10 := by
     rw [hwSum w1 hw1v hw1N, houtSum_3 f_out w1, hf01, hf0, hf1]
     have : w1 ≠ y0 := fun h => hw1N (h ▸ hy0N)
     simp [hw01.symm, this]
   have ha_y0 : outSum G v f_out y0 = 11 := by
     rw [houtSum_3 f_out y0, hf01, hf0, hf1, ← hy_eq]
     have h1 : y0 ≠ w0 := fun h => hw0N (h ▸ hy0N)
     have h2 : y0 ≠ w1 := fun h => hw1N (h ▸ hy0N)
     simp [h1, h2]
   have ha_other : ∀ x ∈ N, x ≠ y0 → outSum G v f_out x = 0 := by
     intro x hx hxy0
     rw [houtSum_3 f_out x, hf01, hf0, hf1, ← hy_eq]
     have h1 : x ≠ w0 := fun h => hw0N (h ▸ hx)
     have h2 : x ≠ w1 := fun h => hw1N (h ▸ hx)
     simp [h1, h2, hxy0]
   have hrank_y0 : rankIn N (outSum G v f_out) y0 = 3 := by
     unfold rankIn
     have hfilt : N.filter (fun z => outSum G v f_out z < outSum G v f_out y0 ∨
         (outSum G v f_out z = outSum G v f_out y0 ∧ z < y0)) = N.erase y0 := by
       ext z; simp only [mem_filter, mem_erase]
       constructor
       · rintro ⟨hzN, hlt | ⟨_, hlt⟩⟩
         · exact ⟨fun h => by subst h; omega, hzN⟩
         · exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hzN⟩
       · rintro ⟨hzy, hzN⟩
         exact ⟨hzN, Or.inl (by rw [ha_other z hzN hzy, ha_y0]; omega)⟩
     rw [hfilt, card_erase_of_mem hy0N, hNcard, hD4]
   have hsy0_val : vSum G l y0 = 18 := by
     rw [hxSum y0 hy0N, ha_y0]; change 11 + b (rankIn N (outSum G v f_out) y0) = 18
     rw [hrank_y0]; simp [b]
   have hsother_le : ∀ x ∈ N, x ≠ y0 → vSum G l x ≤ 3 := by
     intro x hx hxy0
     rw [hxSum x hx, ha_other x hx hxy0, zero_add]
     have hr : rankIn N (outSum G v f_out) x < 3 := by
       have hlt := rankIn_lt N (outSum G v f_out) hx
       have hne : rankIn N (outSum G v f_out) x ≠ 3 := by
         rw [← hrank_y0]; exact fun h => hxy0 (rankIn_injOn N _ hx hy0N h)
       omega
     change b (rankIn N (outSum G v f_out) x) ≤ 3
     dsimp only [b]; rw [if_pos hr]; omega
   refine antimagic_of_dec G l hBij ?_
   intro u z huz
   have hne_all : ∀ x ∈ N, vSum G l x ≠ vSum G l v ∧ vSum G l x ≠ vSum G l w0 ∧ vSum G l x ≠ vSum G l w1 := by
     intro x hx
     by_cases hxy : x = y0
     · subst hxy; omega
     · have hle := hsother_le x hx hxy; omega
   rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
   · exact absurd rfl huz
   · omega
   · omega
   · exact (hne_all z hzN).1.symm
   · omega
   · exact absurd rfl huz
   · omega
   · exact (hne_all z hzN).2.1.symm
   · omega
   · omega
   · exact absurd rfl huz
   · exact (hne_all z hzN).2.2.symm
   · exact (hne_all u huN).1
   · exact (hne_all u huN).2.1
   · exact (hne_all u huN).2.2
   · rw [hxSum u huN, hxSum z hzN]
     exact star_sorted_neighbor_ne N _ b (by
       intro j₁ j₂ h1 h2; rw [hNcard] at h2; exact hStarMono j₁ j₂ h1 h2) huN hzN huz
 · by_cases hy_eq : y0 = y1
   · subst hy_eq
     exact antimagic_of_r2_case22_same G v (by dsimp only [Δ] at hTiny ⊢; omega) w0 w1 y0
       hw0v hw1v hw01 hw0N hw1N hy0N hAll hk hne_01_0 hne_01_1 hne_0_1 hout_eq
   · exact antimagic_of_r2_case22_diff G v hΔ w0 w1 y0 y1
       hw0v hw1v hw01 hw0N hw1N hy0N hy1N hy_eq hAll hk hne_01_0 hne_01_1 hne_0_1 hout_eq
lemma antimagic_of_r2_case26_ge10 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hΔ : 10 ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw01_adj : G.Adj w0 w1) (hd0 : G.degree w0 = 3) (hd1 : G.degree w1 = 3)
   (hk : (outEdges G v).card ≤ 6) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 have hNcard : N.card = Δ := G.card_neighborFinset_eq_degree v
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw01_adj, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 let S1 := (outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 let S2 := (outInc G v w0).erase s(w0, w1)
 let S3 := (outInc G v w1).erase s(w0, w1)
 let S4 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
 have hS2_card : S2.card = 2 := by
   have h1 : S2.card = (outInc G v w0).card - 1 :=
     card_erase_of_mem (mem_filter.mpr ⟨he01_out, Sym2.mem_mk_left w0 w1⟩)
   rw [outInc_card_nonneighbor G v hw0v hw0N, hd0] at h1; exact h1
 have hS3_card : S3.card = 2 := by
   have h1 : S3.card = (outInc G v w1).card - 1 :=
     card_erase_of_mem (mem_filter.mpr ⟨he01_out, Sym2.mem_mk_right w0 w1⟩)
   rw [outInc_card_nonneighbor G v hw1v hw1N, hd1] at h1; exact h1
 have hS4_card : S4.card = 1 := card_singleton _
 have h12 : Disjoint S1 S2 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   exact (mem_filter.mp h1).2.1 (mem_filter.mp (mem_of_mem_erase h2)).2
 have h13 : Disjoint S1 S3 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   exact (mem_filter.mp h1).2.2 (mem_filter.mp (mem_of_mem_erase h2)).2
 have h14 : Disjoint S1 S4 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   rw [mem_singleton.mp h2] at h1; exact (mem_filter.mp h1).2.1 (Sym2.mem_mk_left w0 w1)
 have h23 : Disjoint S2 S3 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   have hw0_e : w0 ∈ e := (mem_filter.mp (mem_of_mem_erase h1)).2
   have hw1_e : w1 ∈ e := (mem_filter.mp (mem_of_mem_erase h2)).2
   have heq : e = s(w0, w1) := by
     rcases Sym2.mem_iff_exists.mp hw0_e with ⟨c, rfl⟩
     rcases Sym2.mem_iff.mp hw1_e with h | h
     · exact absurd h.symm hw01
     · rw [h]
   exact ne_of_mem_erase h1 heq
 have h24 : Disjoint S2 S4 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   exact ne_of_mem_erase h1 (mem_singleton.mp h2)
 have h34 : Disjoint S3 S4 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   exact ne_of_mem_erase h1 (mem_singleton.mp h2)
 have hUnion : S1 ∪ S2 ∪ S3 ∪ S4 = outEdges G v := by
   ext e
   simp only [mem_union, S1, S2, S3, S4, mem_filter, mem_erase, mem_singleton, outInc]
   constructor
   · rintro (((⟨he, _, _⟩ | ⟨_, he, _⟩) | ⟨_, he, _⟩) | rfl) <;> assumption
   · intro he
     by_cases h4 : e = s(w0, w1)
     · right; exact h4
     · by_cases h2 : w0 ∈ e
       · left; left; right; exact ⟨h4, he, h2⟩
       · by_cases h3 : w1 ∈ e
         · left; right; exact ⟨h4, he, h3⟩
         · left; left; left; exact ⟨he, h2, h3⟩
 have hq_le1 : S1.card ≤ 1 := by
   have hc12 := card_union_of_disjoint h12
   have h12_3 : Disjoint (S1 ∪ S2) S3 := disjoint_union_left.mpr ⟨h13, h23⟩
   have hc123 := card_union_of_disjoint h12_3
   have h123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
   have hc := card_union_of_disjoint h123_4
   rw [hUnion, hc123, hc12, hS2_card, hS3_card, hS4_card] at hc
   omega
 let q := S1.card
 obtain ⟨f_out, hi1, hi2, hi3, hi4, hiU, _⟩ :=
   exists_quad_consecutive_labelling S1 S2 S3 S4 (Δ + 1) h12 h13 h14 h23 h24 h34
 let b : ℕ → ℕ := fun j => j + 1
 have hStarMono : ∀ j₁ j₂, j₁ < j₂ → j₂ < Δ → b j₁ < b j₂ := by
   intro j₁ j₂ h1 _; dsimp only [b]; omega
 have hOutCard : (outEdges G v).card = q + 5 := by
   have hc12 := card_union_of_disjoint h12
   have h12_3 : Disjoint (S1 ∪ S2) S3 := disjoint_union_left.mpr ⟨h13, h23⟩
   have hc123 := card_union_of_disjoint h12_3
   have h123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
   have hc := card_union_of_disjoint h123_4
   rw [hUnion, hc123, hc12, hS2_card, hS3_card, hS4_card] at hc
   dsimp only [q]; omega
 have hRange : ((outEdges G v).image f_out) ∪ ((range Δ).image b) =
     Icc 1 G.edgeFinset.card := by
   rw [← hUnion, hiU, hS2_card, hS3_card, hS4_card, edgeFinset_card_eq_out_add_deg G v, hOutCard]
   ext m
   simp only [mem_union, mem_Ico, mem_image, mem_range, mem_Icc, b]
   constructor
   · rintro (⟨h1, h2⟩ | ⟨j, hj, rfl⟩) <;> dsimp only [Δ, q] at * <;> omega
   · rintro ⟨h1, h2⟩
     by_cases hm : m ≤ Δ
     · right; exact ⟨m - 1, by dsimp only [Δ] at *; omega, by omega⟩
     · left; dsimp only [Δ, q] at *; omega
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ := exists_star_sorted_labelling G v f_out b hRange
 have hsv_eq : 2 * vSum G l v = Δ * (Δ + 1) := by
   rw [hvSum]
   have h := two_mul_sum_range_add Δ 1
   have hcongr : ∑ j ∈ range Δ, b j = ∑ j ∈ range Δ, (1 + j) :=
     sum_congr rfl (fun _ _ => add_comm _ _)
   change 2 * ∑ j ∈ range Δ, b j = _
   rw [hcongr, h]
   have h1 : 1 ≤ Δ := by omega
   zify [h1]; ring
 have hf4_val : f_out s(w0, w1) = Δ + q + 5 := by
   have hm : f_out s(w0, w1) ∈ S4.image f_out := mem_image_of_mem _ (mem_singleton_self _)
   rw [hi4, hS2_card, hS3_card, hS4_card, mem_Ico] at hm
   dsimp only [q]; omega
 have hsum2 : ∑ e ∈ S2, f_out e = 2 * Δ + 2 * q + 3 := by
   have h := two_mul_sum_of_image_Ico S2 f_out (Δ + 1 + q) (by rw [hi2])
   rw [hS2_card] at h; omega
 have hsum3 : ∑ e ∈ S3, f_out e = 2 * Δ + 2 * q + 7 := by
   have h := two_mul_sum_of_image_Ico S3 f_out (Δ + 1 + q + S2.card) (by rw [hi3])
   rw [hS2_card, hS3_card] at h; omega
 have hsw0_val : vSum G l w0 = 3 * Δ + 3 * q + 8 := by
   rw [hwSum w0 hw0v hw0N]
   unfold outSum
   have hsplit : outInc G v w0 = insert s(w0, w1) S2 :=
     (insert_erase (mem_filter.mpr ⟨he01_out, Sym2.mem_mk_left w0 w1⟩)).symm
   rw [hsplit, sum_insert (notMem_erase _ _), hf4_val, hsum2]; omega
 have hsw1_val : vSum G l w1 = 3 * Δ + 3 * q + 12 := by
   rw [hwSum w1 hw1v hw1N]
   unfold outSum
   have hsplit : outInc G v w1 = insert s(w0, w1) S3 :=
     (insert_erase (mem_filter.mpr ⟨he01_out, Sym2.mem_mk_right w0 w1⟩)).symm
   rw [hsplit, sum_insert (notMem_erase _ _), hf4_val, hsum3]; omega
 have hS_x_split : ∀ x ∈ N,
     outSum G v f_out x =
       (∑ e ∈ S1.filter (fun e => x ∈ e), f_out e) +
       (∑ e ∈ S2.filter (fun e => x ∈ e), f_out e) +
       (∑ e ∈ S3.filter (fun e => x ∈ e), f_out e) := by
   intro x hx
   unfold outSum outInc
   have hfilt : (outEdges G v).filter (fun e => x ∈ e) =
       (S1.filter (fun e => x ∈ e)) ∪ (S2.filter (fun e => x ∈ e)) ∪ (S3.filter (fun e => x ∈ e)) := by
     rw [← hUnion]
     ext e
     simp only [mem_filter, mem_union, S4, mem_singleton]
     constructor
     · rintro ⟨(((h | h) | h) | rfl), hxe⟩
       · exact Or.inl (Or.inl ⟨h, hxe⟩)
       · exact Or.inl (Or.inr ⟨h, hxe⟩)
       · exact Or.inr ⟨h, hxe⟩
       · exfalso; rcases Sym2.mem_iff.mp hxe with rfl | rfl
         · exact hw0N hx
         · exact hw1N hx
     · rintro ((⟨h, hxe⟩ | ⟨h, hxe⟩) | ⟨h, hxe⟩)
       · exact ⟨Or.inl (Or.inl (Or.inl h)), hxe⟩
       · exact ⟨Or.inl (Or.inl (Or.inr h)), hxe⟩
       · exact ⟨Or.inl (Or.inr h), hxe⟩
   rw [hfilt, sum_union, sum_union]
   · exact h12.mono (filter_subset _ _) (filter_subset _ _)
   · exact disjoint_union_left.mpr ⟨h13.mono (filter_subset _ _) (filter_subset _ _),
       h23.mono (filter_subset _ _) (filter_subset _ _)⟩
 have hc1_le : ∀ x ∈ N, (S1.filter (fun e => x ∈ e)).card ≤ 1 :=
   fun _ _ => (card_le_card (filter_subset _ _)).trans hq_le1
 have hc2_le : ∀ x ∈ N, (S2.filter (fun e => x ∈ e)).card ≤ 1 := by
   intro x hx
   exact card_outInc_inter_inc_le_one w0 x (fun h => hw0N (h ▸ hx)) S2
     (fun e he => (mem_filter.mp (mem_of_mem_erase he)).2)
 have hc3_le : ∀ x ∈ N, (S3.filter (fun e => x ∈ e)).card ≤ 1 := by
   intro x hx
   exact card_outInc_inter_inc_le_one w1 x (fun h => hw1N (h ▸ hx)) S3
     (fun e he => (mem_filter.mp (mem_of_mem_erase he)).2)
 have hf1_bd : ∀ e ∈ S1, f_out e = Δ + 1 := by
   intro e he
   have hm : f_out e ∈ S1.image f_out := mem_image_of_mem _ he
   rw [hi1, mem_Ico] at hm; omega
 have hf2_bd : ∀ e ∈ S2, Δ + 1 + q ≤ f_out e ∧ f_out e ≤ Δ + 2 + q := by
   intro e he
   have hm : f_out e ∈ S2.image f_out := mem_image_of_mem _ he
   rw [hi2, hS2_card, mem_Ico] at hm; dsimp only [q]; omega
 have hf3_bd : ∀ e ∈ S3, Δ + 3 + q ≤ f_out e ∧ f_out e ≤ Δ + 4 + q := by
   intro e he
   have hm : f_out e ∈ S3.image f_out := mem_image_of_mem _ he
   rw [hi3, hS2_card, hS3_card, mem_Ico] at hm; dsimp only [q]; omega
 have ha_dichot : ∀ x ∈ N,
     outSum G v f_out x ≤ 2 * Δ + 2 * q + 6 ∨
     (q = 1 ∧ (S1.filter (fun e => x ∈ e)).card = 1 ∧ 3 * Δ + 7 ≤ outSum G v f_out x ∧ outSum G v f_out x ≤ 3 * Δ + 9) := by
   intro x hx
   rw [hS_x_split x hx]
   have h1 := hc1_le x hx; have h2 := hc2_le x hx; have h3 := hc3_le x hx
   have hs1_le : ∑ e ∈ S1.filter (fun e => x ∈ e), f_out e ≤ (S1.filter (fun e => x ∈ e)).card * (Δ + 1) := by
     calc _ ≤ ∑ _e ∈ S1.filter (fun e => x ∈ e), (Δ + 1) :=
             sum_le_sum (fun e he => le_of_eq (hf1_bd e (mem_filter.mp he).1))
       _ = _ := by simp
   have hs2_le : ∑ e ∈ S2.filter (fun e => x ∈ e), f_out e ≤ (S2.filter (fun e => x ∈ e)).card * (Δ + 2 + q) := by
     calc _ ≤ ∑ _e ∈ S2.filter (fun e => x ∈ e), (Δ + 2 + q) :=
             sum_le_sum (fun e he => (hf2_bd e (mem_filter.mp he).1).2)
       _ = _ := by simp
   have hs3_le : ∑ e ∈ S3.filter (fun e => x ∈ e), f_out e ≤ (S3.filter (fun e => x ∈ e)).card * (Δ + 4 + q) := by
     calc _ ≤ ∑ _e ∈ S3.filter (fun e => x ∈ e), (Δ + 4 + q) :=
             sum_le_sum (fun e he => (hf3_bd e (mem_filter.mp he).1).2)
       _ = _ := by simp
   by_cases hall3 : (S1.filter (fun e => x ∈ e)).card = 1 ∧
       (S2.filter (fun e => x ∈ e)).card = 1 ∧ (S3.filter (fun e => x ∈ e)).card = 1
   · rcases hall3 with ⟨hc1, hc2, hc3⟩
     have hq1 : q = 1 := by
       have := card_le_card (filter_subset (fun e => x ∈ e) S1); dsimp only [q]; omega
     obtain ⟨e1, he1⟩ := card_eq_one.mp hc1
     obtain ⟨e2, he2⟩ := card_eq_one.mp hc2
     obtain ⟨e3, he3⟩ := card_eq_one.mp hc3
     have hm1 : e1 ∈ S1 := (mem_filter.mp (by rw [he1]; simp : e1 ∈ S1.filter _)).1
     have hm2 : e2 ∈ S2 := (mem_filter.mp (by rw [he2]; simp : e2 ∈ S2.filter _)).1
     have hm3 : e3 ∈ S3 := (mem_filter.mp (by rw [he3]; simp : e3 ∈ S3.filter _)).1
     have hb1 := hf1_bd e1 hm1
     have hb2 := hf2_bd e2 hm2
     have hb3 := hf3_bd e3 hm3
     have hsum_val :
         (∑ e ∈ S1.filter (fun e => x ∈ e), f_out e) +
         (∑ e ∈ S2.filter (fun e => x ∈ e), f_out e) +
         (∑ e ∈ S3.filter (fun e => x ∈ e), f_out e) = f_out e1 + f_out e2 + f_out e3 := by
       rw [he1, he2, he3, sum_singleton, sum_singleton, sum_singleton]
     right; refine ⟨hq1, hc1, by omega, by omega⟩
   · left
     have h1' : (S1.filter (fun e => x ∈ e)).card * (Δ + 1) ≤ Δ + 1 :=
       (Nat.mul_le_mul_right _ h1).trans (le_of_eq (one_mul _))
     have h2' : (S2.filter (fun e => x ∈ e)).card * (Δ + 2 + q) ≤ Δ + 2 + q :=
       (Nat.mul_le_mul_right _ h2).trans (le_of_eq (one_mul _))
     have h3' : (S3.filter (fun e => x ∈ e)).card * (Δ + 4 + q) ≤ Δ + 4 + q :=
       (Nat.mul_le_mul_right _ h3).trans (le_of_eq (one_mul _))
     have hcases : (S1.filter (fun e => x ∈ e)).card = 0 ∨
         (S2.filter (fun e => x ∈ e)).card = 0 ∨ (S3.filter (fun e => x ∈ e)).card = 0 := by omega
     rcases hcases with h0 | h0 | h0
     · rw [h0, zero_mul] at hs1_le; omega
     · rw [h0, zero_mul] at hs2_le; omega
     · rw [h0, zero_mul] at hs3_le; omega
 have hlt_sv : ∀ a sv D : ℕ, 10 ≤ D → 2 * sv = D * (D + 1) → a ≤ 4 * D + 9 → a < sv := by
   intro a sv D hD hsv ha; zify at hD hsv ha ⊢; nlinarith
 have hne_all : ∀ x ∈ N, vSum G l x ≠ vSum G l v ∧ vSum G l x ≠ vSum G l w0 ∧ vSum G l x ≠ vSum G l w1 := by
   intro x hx
   rcases ha_dichot x hx with hlow | ⟨hq1, hc1, hhi_lo, hhi_hi⟩
   · have hsx_le : vSum G l x ≤ 3 * Δ + 2 * q + 6 := by
       rw [hxSum x hx]
       have hr : rankIn N (outSum G v f_out) x < Δ :=
         lt_of_lt_of_eq (rankIn_lt N _ hx) hNcard
       change outSum G v f_out x + b (rankIn N (outSum G v f_out) x) ≤ 3 * Δ + 2 * q + 6
       dsimp only [b]; omega
     have hlt_v : vSum G l x < vSum G l v := hlt_sv _ _ Δ hΔ hsv_eq (by omega)
     omega
   ·
     obtain ⟨eN, heN_eq⟩ := card_eq_one.mp hq1
     have hr_ge : Δ - 2 ≤ rankIn N (outSum G v f_out) x := by
       have hcard_in : (N.filter (fun z => z ∈ eN)).card ≤ 2 := by
         induction eN using Sym2.ind with
         | _ c0 c1 =>
           have hsub : N.filter (fun z => z ∈ s(c0, c1)) ⊆ {c0, c1} := by
             intro z hz; simp only [mem_filter, Sym2.mem_iff] at hz
             simp only [mem_insert, mem_singleton]; exact hz.2
           exact (card_le_card hsub).trans card_le_two
       have hsub : N.filter (fun z => z ∉ eN) ⊆
           N.filter (fun z => outSum G v f_out z < outSum G v f_out x ∨
             (outSum G v f_out z = outSum G v f_out x ∧ z < x)) := by
         intro z hz
         have hzN := (mem_filter.mp hz).1
         have hz_not := (mem_filter.mp hz).2
         refine mem_filter.mpr ⟨hzN, Or.inl ?_⟩
         rcases ha_dichot z hzN with hzl | ⟨_, hzc1, _, _⟩
         · omega
         · exfalso
           obtain ⟨ez, hez⟩ := card_eq_one.mp hzc1
           have hmem : ez ∈ S1.filter (fun e => z ∈ e) := by rw [hez]; simp
           have hez_eq : ez = eN := by
             have hm := (mem_filter.mp hmem).1; rw [heN_eq, mem_singleton] at hm; exact hm
           exact hz_not (hez_eq ▸ (mem_filter.mp hmem).2)
       have hpart : (N.filter (fun z => z ∈ eN)).card + (N.filter (fun z => z ∉ eN)).card = Δ := by
         have hu := card_union_of_disjoint (show Disjoint (N.filter (fun z => z ∈ eN)) (N.filter (fun z => z ∉ eN)) by
           rw [Finset.disjoint_left]; intro z h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)
         have heq : N.filter (fun z => z ∈ eN) ∪ N.filter (fun z => z ∉ eN) = N := by
           ext z; simp only [mem_union, mem_filter]; tauto
         rw [heq, hNcard] at hu; exact hu.symm
       have hc := card_le_card hsub
       unfold rankIn; omega
     have hsx_ge : 4 * Δ + 6 ≤ vSum G l x := by
       rw [hxSum x hx]; change 4 * Δ + 6 ≤ outSum G v f_out x + b (rankIn N (outSum G v f_out) x)
       dsimp only [b]; omega
     have hsx_le : vSum G l x ≤ 4 * Δ + 9 := by
       rw [hxSum x hx]
       have hr : rankIn N (outSum G v f_out) x < Δ :=
         lt_of_lt_of_eq (rankIn_lt N _ hx) hNcard
       change outSum G v f_out x + b (rankIn N (outSum G v f_out) x) ≤ 4 * Δ + 9
       dsimp only [b]; omega
     have hlt_v : vSum G l x < vSum G l v := hlt_sv _ _ Δ hΔ hsv_eq (by omega)
     omega
 have hw0_lt_v : vSum G l w0 < vSum G l v := hlt_sv _ _ Δ hΔ hsv_eq (by omega)
 have hw1_lt_v : vSum G l w1 < vSum G l v := hlt_sv _ _ Δ hΔ hsv_eq (by omega)
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · exact (ne_of_lt hw0_lt_v).symm
 · exact (ne_of_lt hw1_lt_v).symm
 · exact (hne_all z hzN).1.symm
 · exact ne_of_lt hw0_lt_v
 · exact absurd rfl huz
 · rw [hsw0_val, hsw1_val]; omega
 · exact (hne_all z hzN).2.1.symm
 · exact ne_of_lt hw1_lt_v
 · rw [hsw0_val, hsw1_val]; omega
 · exact absurd rfl huz
 · exact (hne_all z hzN).2.2.symm
 · exact (hne_all u huN).1
 · exact (hne_all u huN).2.1
 · exact (hne_all u huN).2.2
 · rw [hxSum u huN, hxSum z hzN]
   exact star_sorted_neighbor_ne N _ b (by
     intro j₁ j₂ h1 h2; rw [hNcard] at h2; exact hStarMono j₁ j₂ h1 h2) huN hzN huz
lemma r2_neighbor_counts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v) :
   let N := G.neighborFinset v
   let nw0 := G.neighborFinset w0 ∩ N
   let nw1 := G.neighborFinset w1 ∩ N
   let e01 := if G.Adj w0 w1 then 1 else 0
   G.degree w0 = nw0.card + e01 ∧
   G.degree w1 = nw1.card + e01 ∧
   ((outInc G v w0).filter (fun e => w1 ∉ e)).card = nw0.card ∧
   ((outInc G v w1).filter (fun e => w0 ∉ e)).card = nw1.card ∧
   nw0.card + nw1.card + e01 ≤ (outEdges G v).card := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 let e01 := if G.Adj w0 w1 then 1 else 0
 have hnb0_sub : G.neighborFinset w0 ⊆ insert w1 N := by
   intro u hu
   have hadj := adj_of_mem_neighbor hu
   rcases hAll u with rfl | rfl | rfl | huN
   · exact absurd hadj.symm (fun h => hw0N (mem_neighbor_of_adj h))
   · exact absurd rfl (G.ne_of_adj hadj)
   · exact mem_insert_self _ _
   · exact mem_insert_of_mem huN
 have hnb1_sub : G.neighborFinset w1 ⊆ insert w0 N := by
   intro u hu
   have hadj := adj_of_mem_neighbor hu
   rcases hAll u with rfl | rfl | rfl | huN
   · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
   · exact mem_insert_self _ _
   · exact absurd rfl (G.ne_of_adj hadj)
   · exact mem_insert_of_mem huN
 have hnb0_split : G.neighborFinset w0 = if G.Adj w0 w1 then insert w1 nw0 else nw0 := by
   ext u
   by_cases hadj : G.Adj w0 w1
   · rw [if_pos hadj]
     simp only [mem_insert, nw0, mem_inter]
     constructor
     · intro hu
       have hm := hnb0_sub hu; simp only [mem_insert] at hm
       rcases hm with rfl | huN
       · left; rfl
       · right; exact ⟨hu, huN⟩
     · rintro (rfl | ⟨hu, _⟩)
       · exact mem_neighbor_of_adj hadj
       · exact hu
   · rw [if_neg hadj]
     simp only [nw0, mem_inter]
     constructor
     · intro hu
       have hm := hnb0_sub hu; simp only [mem_insert] at hm
       rcases hm with rfl | huN
       · exact absurd (adj_of_mem_neighbor hu) hadj
       · exact ⟨hu, huN⟩
     · exact fun h => h.1
 have hnb1_split : G.neighborFinset w1 = if G.Adj w0 w1 then insert w0 nw1 else nw1 := by
   ext u
   by_cases hadj : G.Adj w0 w1
   · rw [if_pos hadj]
     simp only [mem_insert, nw1, mem_inter]
     constructor
     · intro hu
       have hm := hnb1_sub hu; simp only [mem_insert] at hm
       rcases hm with rfl | huN
       · left; rfl
       · right; exact ⟨hu, huN⟩
     · rintro (rfl | ⟨hu, _⟩)
       · exact mem_neighbor_of_adj hadj.symm
       · exact hu
   · rw [if_neg hadj]
     simp only [nw1, mem_inter]
     constructor
     · intro hu
       have hm := hnb1_sub hu; simp only [mem_insert] at hm
       rcases hm with rfl | huN
       · exact absurd (adj_of_mem_neighbor hu).symm hadj
       · exact ⟨hu, huN⟩
     · exact fun h => h.1
 have hd0 : G.degree w0 = nw0.card + e01 := by
   rw [← G.card_neighborFinset_eq_degree w0, hnb0_split]
   dsimp only [e01]
   split_ifs with h
   · rw [card_insert_of_notMem (fun hm => hw1N (mem_inter.mp hm).2)]
   · omega
 have hd1 : G.degree w1 = nw1.card + e01 := by
   rw [← G.card_neighborFinset_eq_degree w1, hnb1_split]
   dsimp only [e01]
   split_ifs with h
   · rw [card_insert_of_notMem (fun hm => hw0N (mem_inter.mp hm).2)]
   · omega
 have he0_eq : (outInc G v w0).filter (fun e => w1 ∉ e) = nw0.image (fun x => s(w0, x)) := by
   ext e
   simp only [mem_filter, outInc, outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff,
     mem_image, nw0, mem_inter]
   constructor
   · rintro ⟨⟨⟨he, _⟩, hw0_e⟩, hw1_not⟩
     rcases Sym2.mem_iff_exists.mp hw0_e with ⟨x, rfl⟩
     have hadj := adj_of_mem_edgeSet he
     have hxN : x ∈ N := by
       rcases hAll x with rfl | rfl | rfl | hxN
       · exact absurd hadj.symm (fun h => hw0N (mem_neighbor_of_adj h))
       · exact absurd rfl (G.ne_of_adj hadj)
       · exact absurd (Sym2.mem_mk_right _ _) hw1_not
       · exact hxN
     exact ⟨x, ⟨mem_neighbor_of_adj hadj, hxN⟩, rfl⟩
   · rintro ⟨x, ⟨hxw0, hxN⟩, rfl⟩
     refine ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor hxw0), ?_⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
     · rintro ⟨_, hv_e⟩
       rcases Sym2.mem_iff.mp hv_e with rfl | rfl
       · exact hw0v rfl
       · exact G.ne_of_adj (adj_of_mem_neighbor hxN) rfl
     · intro h
       rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1.symm
       · exact hw1N (h2 ▸ hxN)
 have he1_eq : (outInc G v w1).filter (fun e => w0 ∉ e) = nw1.image (fun x => s(w1, x)) := by
   ext e
   simp only [mem_filter, outInc, outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff,
     mem_image, nw1, mem_inter]
   constructor
   · rintro ⟨⟨⟨he, _⟩, hw1_e⟩, hw0_not⟩
     rcases Sym2.mem_iff_exists.mp hw1_e with ⟨x, rfl⟩
     have hadj := adj_of_mem_edgeSet he
     have hxN : x ∈ N := by
       rcases hAll x with rfl | rfl | rfl | hxN
       · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
       · exact absurd (Sym2.mem_mk_right _ _) hw0_not
       · exact absurd rfl (G.ne_of_adj hadj)
       · exact hxN
     exact ⟨x, ⟨mem_neighbor_of_adj hadj, hxN⟩, rfl⟩
   · rintro ⟨x, ⟨hxw1, hxN⟩, rfl⟩
     refine ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor hxw1), ?_⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
     · rintro ⟨_, hv_e⟩
       rcases Sym2.mem_iff.mp hv_e with rfl | rfl
       · exact hw1v rfl
       · exact G.ne_of_adj (adj_of_mem_neighbor hxN) rfl
     · intro h
       rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hxN)
 have hc0 : ((outInc G v w0).filter (fun e => w1 ∉ e)).card = nw0.card := by
   rw [he0_eq, card_image_of_injOn]
   intro x hx y hy hEq
   exact sym2_pair_eq_right (v := w0) (fun h => hw0N (h ▸ (mem_inter.mp hx).2)) hEq
 have hc1 : ((outInc G v w1).filter (fun e => w0 ∉ e)).card = nw1.card := by
   rw [he1_eq, card_image_of_injOn]
   intro x hx y hy hEq
   exact sym2_pair_eq_right (v := w1) (fun h => hw1N (h ▸ (mem_inter.mp hx).2)) hEq
 have hklb : nw0.card + nw1.card + e01 ≤ (outEdges G v).card := by
   let E0 := (outInc G v w0).filter (fun e => w1 ∉ e)
   let E1 := (outInc G v w1).filter (fun e => w0 ∉ e)
   let E01 : Finset (Sym2 (Fin n)) := if G.Adj w0 w1 then {s(w0, w1)} else ∅
   have hd01 : Disjoint E0 E1 := by
     rw [Finset.disjoint_left]; intro e h0 h1
     exact (mem_filter.mp h1).2 (mem_filter.mp (mem_filter.mp h0).1).2
   have hd0_01 : Disjoint E0 E01 := by
     rw [Finset.disjoint_left]; intro e h0 h01
     dsimp only [E01] at h01; split_ifs at h01
     · rw [mem_singleton.mp h01] at h0; exact (mem_filter.mp h0).2 (Sym2.mem_mk_right _ _)
     · exact absurd h01 (notMem_empty _)
   have hd1_01 : Disjoint E1 E01 := by
     rw [Finset.disjoint_left]; intro e h1 h01
     dsimp only [E01] at h01; split_ifs at h01
     · rw [mem_singleton.mp h01] at h1; exact (mem_filter.mp h1).2 (Sym2.mem_mk_left _ _)
     · exact absurd h01 (notMem_empty _)
   have hsub : E0 ∪ E1 ∪ E01 ⊆ outEdges G v := by
     intro e he
     simp only [mem_union] at he
     rcases he with (h0 | h1) | h01
     · exact (mem_filter.mp (mem_filter.mp h0).1).1
     · exact (mem_filter.mp (mem_filter.mp h1).1).1
     · dsimp only [E01] at h01; split_ifs at h01 with hadj
       · rw [mem_singleton.mp h01]
         simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
         refine ⟨mem_edgeSet_of_adj hadj, ?_⟩
         rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
         · exact hw0v rfl
         · exact hw1v rfl
       · exact absurd h01 (notMem_empty _)
   have hc := card_le_card hsub
   rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd0_01, hd1_01⟩),
     card_union_of_disjoint hd01, hc0, hc1] at hc
   have hc01 : E01.card = e01 := by dsimp only [E01, e01]; split_ifs <;> simp
   rw [hc01] at hc; exact hc
 exact ⟨hd0, hd1, hc0, hc1, hklb⟩
lemma exists_rest_labelling_w0_w1 {n : ℕ} (w0 w1 : Fin n) (hw01 : w0 ≠ w1)
   (rest : Finset (Sym2 (Fin n))) :
   let R01 := rest.filter (fun e => w0 ∈ e ∧ w1 ∈ e)
   let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
   let R1 := rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)
   ∃ f_rest : Sym2 (Fin n) → ℕ,
     rest.image f_rest = Ico 1 (1 + rest.card) ∧
     Set.InjOn f_rest rest ∧
     R01.card ≤ 1 ∧
     (R0.card ≤ R1.card + 3 →
       (∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e) ≤
       (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + 9) ∧
     (R1.card = 0 → R0.card ≤ 2 →
       (∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e) ≤
       (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + 5) ∧
     (R1.card = 0 → R0.card = 0 →
       (∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e) ≤
       (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e)) ∧
     (R1.card = 0 → R0.card = 1 → R01.card = 0 →
       (∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e) ≤
       (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + 1) ∧
     (R1.card = 0 → R0.card = 1 →
       (∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e) ≤
       (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + 2) := by
 classical
 let R01 := rest.filter (fun e => w0 ∈ e ∧ w1 ∈ e)
 let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
 let Rmid := rest.filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 let R1 := rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)
 have h12 : Disjoint R01 R0 := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
 have h13 : Disjoint R01 Rmid := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
 have h14 : Disjoint R01 R1 := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.1
 have h23 : Disjoint R0 Rmid := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
 have h24 : Disjoint R0 R1 := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.1
 have h34 : Disjoint Rmid R1 := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1
 have hU : R01 ∪ R0 ∪ Rmid ∪ R1 = rest := by
   ext e; simp only [mem_union, R01, R0, Rmid, R1, mem_filter]; tauto
 have hcardU : R01.card + R0.card + Rmid.card + R1.card = rest.card := by
   rw [← hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
     card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12]
 have hR01_le1 : R01.card ≤ 1 := by
   have hsub : R01 ⊆ {s(w0, w1)} := by
     intro e he
     have h0 := (mem_filter.mp he).2.1
     have h1 := (mem_filter.mp he).2.2
     rw [mem_singleton]
     rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
     rcases Sym2.mem_iff.mp h1 with h | h
     · exact absurd h.symm hw01
     · rw [h]
   exact (card_le_card hsub).trans (by simp)
 obtain ⟨f_rest, hi1, hi2, _, hi4, hiU, hinj⟩ :=
   exists_quad_consecutive_labelling R01 R0 Rmid R1 1 h12 h13 h14 h23 h24 h34
 rw [hU] at hiU hinj
 have hImg : rest.image f_rest = Ico 1 (1 + rest.card) := by
   rw [hiU]; congr 1; omega
 have hw0_split : ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e =
     (∑ e ∈ R01, f_rest e) + (∑ e ∈ R0, f_rest e) := by
   have heq : rest.filter (fun e => w0 ∈ e) = R01 ∪ R0 := by
     ext e; simp only [mem_filter, mem_union, R01, R0]; tauto
   rw [heq, sum_union h12]
 have hw1_split : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e =
     (∑ e ∈ R01, f_rest e) + (∑ e ∈ R1, f_rest e) := by
   have heq : rest.filter (fun e => w1 ∈ e) = R01 ∪ R1 := by
     ext e; simp only [mem_filter, mem_union, R01, R1]; tauto
   rw [heq, sum_union h14]
 have hsum0 := two_mul_sum_of_image_Ico R0 f_rest (1 + R01.card) hi2
 have hsum1 : 2 * (∑ e ∈ R1, f_rest e) =
     2 * R1.card * (rest.card + 1 - R1.card) + R1.card * (R1.card - 1) := by
   have h := two_mul_sum_of_image_Ico R1 f_rest (1 + R01.card + R0.card + Rmid.card) hi4
   have heq : 1 + R01.card + R0.card + Rmid.card = rest.card + 1 - R1.card := by omega
   rw [heq] at h; exact h
 refine ⟨f_rest, hImg, hinj, hR01_le1, ?_, ?_, ?_, ?_, ?_⟩
 · intro hdiff
   rw [hw0_split, hw1_split]
   have h := arith_rest_w0_sub_w1 hR01_le1 (by omega : R01.card + R0.card + R1.card ≤ rest.card)
     hdiff hsum0 hsum1
   omega
 · intro hr1 hr0
   change R0.card ≤ 2 at hr0
   rw [hw0_split, hw1_split]
   have hs0_le : ∑ e ∈ R0, f_rest e ≤ 5 := by
     have hcases : R0.card = 0 ∨ R0.card = 1 ∨ R0.card = 2 := by omega
     rcases hcases with h | h | h <;> rw [h] at hsum0 <;> omega
   omega
 · intro hr1 hr0
   change R0.card = 0 at hr0
   rw [hw0_split, hw1_split, card_eq_zero.mp hr0, sum_empty, add_zero]
   omega
 · intro hr1 hr0 hr01
   change R0.card = 1 at hr0; change R01.card = 0 at hr01
   rw [hw0_split, hw1_split]
   rw [hr0, hr01] at hsum0
   omega
 · intro hr1 hr0
   change R0.card = 1 at hr0
   rw [hw0_split, hw1_split]
   rw [hr0] at hsum0
   omega
lemma antimagic_of_r2_one_toggle_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 y0 y1 y0' : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v)
   (hy0'N : y0' ∈ G.neighborFinset v)
   (hy01 : y0 ≠ y1) (hy00' : y0 ≠ y0') (hy10' : y1 ≠ y0')
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1)
   (rest TopPerm : Finset (Sym2 (Fin n)))
   (hPartAll : rest ∪ insert s(w0, y0') TopPerm = ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hDisjRT : Disjoint rest (insert s(w0, y0') TopPerm))
   (htog_not_TP : s(w0, y0') ∉ TopPerm)
   (hTP_card : TopPerm.card ≤ 4)
   (hTP_edge : ∀ e ∈ TopPerm, w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e)
   (f_base : Sym2 (Fin n) → ℕ)
   (hRestImg : rest.image f_base = Ico 1 (1 + rest.card))
   (hTPImg : TopPerm.image f_base =
     Ico (G.edgeFinset.card + 1 - TopPerm.card) (G.edgeFinset.card + 1))
   (u0 : Bool)
   (hu0_choice : if u0 then
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e) <
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e)
     else
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) ≤
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e))
   (hH2_base : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) ≠
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) +
       ((if u0 then rest.card + 1 else rest.card + 2) + r.1))
   (hH3_base :
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) +
       (G.edgeFinset.card - TopPerm.card) + G.degree v + 6 ≤
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e)) :
   Antimagic G := by
 classical
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let etog : Sym2 (Fin n) := s(w0, y0')
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 have he0_out : e0 ∈ outEdges G v := by
   simp only [outEdges, e0, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : e1 ∈ outEdges G v := by
   simp only [outEdges, e1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have he01_ne : e0 ≠ e1 := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 have hcard_sum : rest.card + 1 + TopPerm.card = k - 2 := by
   have h1 : (rest ∪ insert etog TopPerm).card = rest.card + (insert etog TopPerm).card :=
     card_union_of_disjoint hDisjRT
   rw [hPartAll, card_erase_of_mem (mem_erase.mpr ⟨he01_ne.symm, he1_out⟩),
     card_erase_of_mem he0_out, card_insert_of_notMem htog_not_TP] at h1
   dsimp only [k]; omega
 have hDisjRT0 : Disjoint rest TopPerm := hDisjRT.mono_right (subset_insert _ _)
 have htog_not_rest : etog ∉ rest :=
   fun h => Finset.disjoint_left.mp hDisjRT h (mem_insert_self _ _)
 have htog_not_base : etog ∉ rest ∪ TopPerm := by
   rw [mem_union]; push Not; exact ⟨htog_not_rest, htog_not_TP⟩
 let k0 : ℕ := if u0 then rest.card + 1 else rest.card + 2
 let f_fixed : Sym2 (Fin n) → ℕ := fun e =>
   if e = etog then (if u0 then m - TopPerm.card else rest.card + 1) else f_base e
 let Low : Finset (Sym2 (Fin n)) := if u0 then rest else insert etog rest
 let Top : Finset (Sym2 (Fin n)) := if u0 then insert etog TopPerm else TopPerm
 have hPart : Low ∪ Top = ((outEdges G v).erase e0).erase e1 := by
   rw [← hPartAll]
   cases u0 <;> simp only [Low, Top, Bool.false_eq_true, ↓reduceIte]
   · rw [Finset.insert_union, Finset.union_insert]
   · rfl
 have hDisj : Disjoint Low Top := by
   cases u0 <;> simp only [Low, Top, Bool.false_eq_true, ↓reduceIte]
   · rw [Finset.disjoint_left]; intro e hL hT
     rcases mem_insert.mp hL with rfl | hr
     · exact htog_not_TP hT
     · exact Finset.disjoint_left.mp hDisjRT0 hr hT
   · exact hDisjRT
 have hu0_wit : u0 = true → ∃ ew ∈ rest, w0 ∈ ew := by
   intro hu
   rw [hu, if_pos rfl] at hu0_choice
   have hpos : 0 < ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e := by omega
   have hne : ((rest ∪ TopPerm).filter (fun e => w0 ∈ e)).Nonempty := by
     by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
     rw [hem, sum_empty] at hpos; omega
   obtain ⟨ew, hew⟩ := hne
   rcases mem_union.mp (mem_filter.mp hew).1 with hr | ht
   · exact ⟨ew, hr, (mem_filter.mp hew).2⟩
   · exact absurd (mem_filter.mp hew).2 (hTP_edge ew ht).2.1
 have hk0_ge2 : 2 ≤ k0 := by
   cases hu : u0 <;> dsimp only [k0] <;> rw [hu]
   · simp
   · simp; obtain ⟨ew, hew, _⟩ := hu0_wit hu; exact ⟨ew, hew⟩
 have hLowImg : Low.image f_fixed = Ico 1 k0 := by
   have hcongr_r : rest.image f_fixed = Ico 1 (1 + rest.card) := by
     rw [← hRestImg]; apply image_congr; intro e he
     have hne : e ≠ etog := fun h => htog_not_rest (by rw [← h]; exact mem_coe.mp he)
     dsimp only [f_fixed]; rw [if_neg hne]
   cases hu : u0 <;> simp only [Low, k0, hu, Bool.false_eq_true, ↓reduceIte]
   · rw [image_insert, hcongr_r]
     have hf : f_fixed etog = rest.card + 1 := by dsimp only [f_fixed]; rw [if_pos rfl, hu]; rfl
     rw [hf]; ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [hcongr_r]; congr 1; omega
 have hTopImg : Top.image f_fixed = Ico (k0 + Δ + 2) (m + 1) := by
   have hcongr_t : TopPerm.image f_fixed = Ico (m + 1 - TopPerm.card) (m + 1) := by
     rw [← hTPImg]; apply image_congr; intro e he
     have hne : e ≠ etog := fun h => htog_not_TP (by subst h; exact mem_coe.mp he)
     dsimp only [f_fixed]; rw [if_neg hne]
   cases hu : u0 <;> simp only [Top, k0, hu, Bool.false_eq_true, ↓reduceIte]
   · rw [hcongr_t]; congr 1; omega
   · rw [image_insert, hcongr_t]
     have hf : f_fixed etog = m - TopPerm.card := by dsimp only [f_fixed]; rw [if_pos rfl, hu]; rfl
     rw [hf]; ext c; simp only [mem_insert, mem_Ico]; omega
 have hTopCard : Top.card ≤ 5 := by
   cases u0 <;> simp only [Top, Bool.false_eq_true, ↓reduceIte]
   · omega
   · rw [card_insert_of_notMem htog_not_TP]; omega
 have hTopEdge : ∀ e ∈ Top,
     (e = s(w0, y0') ∧ f_fixed e = k0 + Δ + 2 ∧ ∃ ew ∈ Low, w0 ∈ ew) ∨
     (w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e) := by
   intro e he
   cases hu : u0 <;> simp only [Top, Low, k0, hu, Bool.false_eq_true, ↓reduceIte] at he ⊢
   · right; exact hTP_edge e he
   · rcases mem_insert.mp he with rfl | ht
     · left
       refine ⟨rfl, ?_, hu0_wit hu⟩
       dsimp only [f_fixed]; rw [if_pos rfl, hu]; simp; omega
     · right; exact hTP_edge e ht
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_base e) +
       (if u = w0 ∨ u = y0' then f_fixed etog else 0) := by
   intro u
   have hu_eq : ((outEdges G v).erase e0).erase e1 = insert etog (rest ∪ TopPerm) := by
     rw [← hPartAll, Finset.union_insert]
   have hfilt : ((outInc G v u).erase e0).erase e1 =
       (insert etog (rest ∪ TopPerm)).filter (fun e => u ∈ e) := by
     ext e
     rw [mem_filter, ← hu_eq, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   rw [hfilt, filter_insert]
   have hcongr : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_fixed e =
       ∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_base e := by
     apply sum_congr rfl; intro e he
     have hne : e ≠ etog := fun h => htog_not_base (by rw [← h]; exact (mem_filter.mp he).1)
     dsimp only [f_fixed]; rw [if_neg hne]
   by_cases hu_in : u ∈ etog
   · have hu' : u = w0 ∨ u = y0' := Sym2.mem_iff.mp hu_in
     rw [if_pos hu_in, if_pos hu', sum_insert (fun h => htog_not_base (mem_filter.mp h).1), hcongr, add_comm]
   · have hu' : ¬(u = w0 ∨ u = y0') := fun h => hu_in (Sym2.mem_iff.mpr h)
     rw [if_neg hu_in, if_neg hu', add_zero, hcongr]
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + Δ + 2) (m + 1) := by
   rw [← hPart, image_union, hLowImg, hTopImg]
 have hH1 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, if_pos (Or.inl rfl), if_neg (by
     rintro (h | h)
     · exact hw0N (h ▸ hy0N)
     · exact hy00' h), add_zero]
   have hr_lt : r.1 < Δ + 2 := r.2
   cases hu : u0
   · rw [hu, if_neg (by simp)] at hu0_choice
     have hf : f_fixed etog = rest.card + 1 := by dsimp only [f_fixed]; rw [if_pos rfl, hu]; rfl
     have hk0_eq : k0 = rest.card + 2 := by dsimp only [k0]; rw [hu]; rfl
     omega
   · rw [hu, if_pos rfl] at hu0_choice
     have hf : f_fixed etog = m - TopPerm.card := by dsimp only [f_fixed]; rw [if_pos rfl, hu]; rfl
     have hk0_eq : k0 = rest.card + 1 := by dsimp only [k0]; rw [hu]; rfl
     omega
 have hH2 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1,
     if_neg (fun h => h.elim (fun h1 => hw01.symm h1) (fun h2 => hw1N (h2 ▸ hy0'N))),
     if_neg (fun h => h.elim (fun h1 => hw0N (h1 ▸ hy1N)) (fun h2 => hy10' h2)),
     add_zero, add_zero]
   exact hH2_base r
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + Δ + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw01.symm h1) (fun h2 => hw1N (h2 ▸ hy0'N))), add_zero]
   have hftog_le : f_fixed etog ≤ m - TopPerm.card := by
     dsimp only [f_fixed]; rw [if_pos rfl]; split_ifs <;> omega
   omega
 have hH4 := verify_h4_top_low_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hy00' hy10' hw0y0 hw1y1 k0 hk0_ge2 Low Top hPart hDisj hTopCard
   f_fixed hLowImg hTopImg hTopEdge
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hAll hw0y0 hw1y1 k0 (by omega) (by dsimp only [k0]; split_ifs <;> omega)
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma arith_case25_sum_le {s k : ℕ} (hk : 6 ≤ k)
   (hs : 2 * s ≤ 2 * (k - 5) * 1 + (k - 5) * (k - 5 - 1)) :
   2 * s ≤ (k - 5) * (k - 4) := by
 have h1 : 1 ≤ k - 5 := by omega
 have h5 : 5 ≤ k := by omega
 have h4 : 4 ≤ k := by omega
 zify [h1, h5, h4] at hs ⊢; nlinarith
lemma arith_case25_h2_gap {k D : ℕ} (h1 : 6 ≤ k) (h2 : k ≤ 10) (h3 : 7 ≤ D) :
   (k - 5) * (k - 4) < 2 * (k + D + 1) := by
 have h5 : 5 ≤ k := by omega
 have h4 : 4 ≤ k := by omega
 zify [h5, h4] at h1 h2 h3 ⊢; nlinarith
lemma antimagic_of_r2_case25_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 3)
   (hNot21 : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1)) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 obtain ⟨hd0_eq, hd1_eq, hcw0, _, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_ge2 : 2 ≤ nw0.card := by
   dsimp only [nw0, N] at hd0_eq ⊢; split_ifs at hd0_eq <;> omega
 have hs0_le3 : nw0.card ≤ 3 := by
   dsimp only [nw0, nw1, N] at hd0_eq hd1_eq hs1 ⊢; split_ifs at hd0_eq hd1_eq <;> omega
 have hk_le10 : k ≤ 10 := by
   have hd1_le4 : G.degree w1 ≤ 4 := by
     split_ifs at hd1_eq <;> omega
   have hd0_le4 : G.degree w0 ≤ 4 := by omega
   have hprod : G.degree w0 * (G.degree w0 + 1) ≤ 20 := by
     have h1 : G.degree w0 ≤ 4 := hd0_le4
     have h2 : G.degree w0 + 1 ≤ 5 := by omega
     exact (Nat.mul_le_mul h1 h2).trans (by decide)
   dsimp only [k]; omega
 have hk_ge6 : 6 ≤ k := by
   dsimp only [k, nw0, nw1, N] at hklb hd0_eq hs1 ⊢; split_ifs at hklb hd0_eq <;> omega
 obtain ⟨S0, hS0_sub, hS0_card⟩ := exists_subset_card_eq hs0_ge2
 obtain ⟨y0, y0', hy00', hS0_eq⟩ := card_eq_two.mp hS0_card
 have hy0_mem : y0 ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0'_mem : y0' ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hy0'N : y0' ∈ N := (mem_inter.mp hy0'_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hw0y0' : G.Adj w0 y0' := adj_of_mem_neighbor (mem_inter.mp hy0'_mem).1
 have hcand1_pos : 0 < ((nw1.erase y0).erase y0').card := by
   have h2 : nw1.card - 1 ≤ (nw1.erase y0).card := by
     by_cases hm : y0 ∈ nw1
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have h3 : (nw1.erase y0).card - 1 ≤ ((nw1.erase y0).erase y0').card := by
     by_cases hm : y0' ∈ nw1.erase y0
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have hnw1_c : nw1.card = 3 := hs1
   omega
 obtain ⟨y1, hy1_c⟩ := card_pos.mp hcand1_pos
 have hy10' : y1 ≠ y0' := ne_of_mem_erase hy1_c
 have hy10 : y1 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1_mem : y1 ∈ nw1 := mem_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hrem1_card : (nw1.erase y1).card = 2 := by
   rw [card_erase_of_mem hy1_mem]; exact hs1 ▸ rfl
 obtain ⟨z1, z2, hz12, hrem1_eq⟩ := card_eq_two.mp hrem1_card
 have hz1_mem : z1 ∈ nw1.erase y1 := by rw [hrem1_eq]; simp
 have hz2_mem : z2 ∈ nw1.erase y1 := by rw [hrem1_eq]; simp
 have hz1_y1 : z1 ≠ y1 := ne_of_mem_erase hz1_mem
 have hz2_y1 : z2 ≠ y1 := ne_of_mem_erase hz2_mem
 have hz1N : z1 ∈ N := (mem_inter.mp (mem_of_mem_erase hz1_mem)).2
 have hz2N : z2 ∈ N := (mem_inter.mp (mem_of_mem_erase hz2_mem)).2
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz1_mem)).1
 have hw1z2 : G.Adj w1 z2 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz2_mem)).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let etog : Sym2 (Fin n) := s(w0, y0')
 let et1 : Sym2 (Fin n) := s(w1, z1)
 let et2 : Sym2 (Fin n) := s(w1, z2)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have hetog_out : etog ∈ outEdges G v := hmem_out hw0v hy0'N hw0y0'
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have het2_out : et2 ∈ outEdges G v := hmem_out hw1v hz2N hw1z2
 have hne_0_t : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have he_ne_e0_tog : e0 ≠ etog := fun h => hy00' (sym2_pair_eq_right (v := w0) (fun h' => hw0N (h' ▸ hy0N)) h)
 have he_ne_e0_t1 : e0 ≠ et1 := hne_0_t hy0N hz1N
 have he_ne_e0_t2 : e0 ≠ et2 := hne_0_t hy0N hz2N
 have he_ne_e1_tog : e1 ≠ etog := (hne_0_t hy0'N hy1N).symm
 have he_ne_e1_t1 : e1 ≠ et1 := fun h => hz1_y1.symm (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hy1N)) h)
 have he_ne_e1_t2 : e1 ≠ et2 := fun h => hz2_y1.symm (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hy1N)) h)
 have he_ne_tog_t1 : etog ≠ et1 := hne_0_t hy0'N hz1N
 have he_ne_tog_t2 : etog ≠ et2 := hne_0_t hy0'N hz2N
 have he_ne_t1_t2 : et1 ≠ et2 := fun h => hz12 (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hz1N)) h)
 let TopPerm : Finset (Sym2 (Fin n)) := {et1, et2}
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1) \ insert etog TopPerm
 have hIns_sub : insert etog TopPerm ⊆ ((outEdges G v).erase e0).erase e1 := by
   intro e he; simp only [TopPerm, mem_insert, mem_singleton] at he
   rcases he with rfl | rfl | rfl
   · exact mem_erase.mpr ⟨he_ne_e1_tog.symm, mem_erase.mpr ⟨he_ne_e0_tog.symm, hetog_out⟩⟩
   · exact mem_erase.mpr ⟨he_ne_e1_t1.symm, mem_erase.mpr ⟨he_ne_e0_t1.symm, het1_out⟩⟩
   · exact mem_erase.mpr ⟨he_ne_e1_t2.symm, mem_erase.mpr ⟨he_ne_e0_t2.symm, het2_out⟩⟩
 have hPartAll : rest ∪ insert etog TopPerm = ((outEdges G v).erase e0).erase e1 :=
   sdiff_union_of_subset hIns_sub
 have hDisjRT : Disjoint rest (insert etog TopPerm) := disjoint_sdiff_self_left
 have htog_not_TP : etog ∉ TopPerm := by simp [TopPerm, he_ne_tog_t1, he_ne_tog_t2]
 have hTP_card : TopPerm.card = 2 := card_pair he_ne_t1_t2
 have hrest_card : rest.card = k - 5 := by
   have h1 := card_sdiff_add_card_eq_card hIns_sub
   have he01 : e0 ≠ e1 := hne_0_t hy0N hy1N
   rw [card_insert_of_notMem htog_not_TP, hTP_card,
     card_erase_of_mem (mem_erase.mpr ⟨he01.symm, he1_out⟩), card_erase_of_mem he0_out] at h1
   change rest.card + (2 + 1) = k - 1 - 1 at h1; omega
 have hTP_edge : ∀ e ∈ TopPerm, w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e := by
   intro e he; rcases mem_insert.mp he with rfl | h2
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz1N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz1_y1 h2.symm
   · rw [mem_singleton.mp h2]
     refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz2N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz2_y1 h2.symm
 have hR1_zero : (rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)).card = 0 := by
   rw [card_eq_zero, eq_empty_iff_forall_notMem]
   intro e he
   have he_rest := (mem_filter.mp he).1
   have hw1_e := (mem_filter.mp he).2.1
   have hw0_not := (mem_filter.mp he).2.2
   have he_er := (mem_sdiff.mp he_rest).1
   have he_ns := (mem_sdiff.mp he_rest).2
   have he_out := mem_of_mem_erase (mem_of_mem_erase he_er)
   rcases Sym2.mem_iff_exists.mp hw1_e with ⟨x, rfl⟩
   have hadj : G.Adj w1 x := adj_of_mem_edgeSet (mem_edgeFinset.mp (mem_sdiff.mp he_out).1)
   have hxN : x ∈ N := by
     rcases hAll x with rfl | rfl | rfl | hxN
     · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
     · exact absurd (Sym2.mem_mk_right _ _) hw0_not
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact hxN
   have hx_nw1 : x ∈ nw1 := mem_inter.mpr ⟨mem_neighbor_of_adj hadj, hxN⟩
   by_cases hxy1 : x = y1
   · subst hxy1; exact ne_of_mem_erase he_er rfl
   · have hx_er : x ∈ nw1.erase y1 := mem_erase.mpr ⟨hxy1, hx_nw1⟩
     rw [hrem1_eq] at hx_er
     rcases mem_insert.mp hx_er with rfl | h2
     · exact he_ns (by simp [TopPerm, et1])
     · have hx2 : x = z2 := mem_singleton.mp h2; subst hx2
       exact he_ns (by simp [TopPerm, et2])
 have hR0_card : (rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)).card = nw0.card - 2 := by
   have heq : rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e) =
       (((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0).erase etog := by
     ext e
     simp only [mem_filter, rest, TopPerm, mem_sdiff, mem_insert, mem_singleton, mem_erase, outInc]
     constructor
     · rintro ⟨⟨⟨_, hn0, he⟩, hns⟩, hw0_e, hw1_n⟩
       exact ⟨fun h => hns (Or.inl h), hn0, ⟨he, hw0_e⟩, hw1_n⟩
     · rintro ⟨hnt, hn0, ⟨he, hw0_e⟩, hw1_n⟩
       refine ⟨⟨⟨?_, hn0, he⟩, ?_⟩, hw0_e, hw1_n⟩
       · rintro rfl; exact hw1_n (Sym2.mem_mk_left _ _)
       · rintro (rfl | rfl | rfl)
         · exact hnt rfl
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
   rw [heq]
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) := by
     refine mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩, ?_⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0N)
   have hetog_in : etog ∈ ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     refine mem_erase.mpr ⟨he_ne_e0_tog.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨hetog_out, Sym2.mem_mk_left _ _⟩, ?_⟩⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0'N)
   rw [card_erase_of_mem hetog_in, card_erase_of_mem he0_in, hcw0]
   dsimp only [nw0, N]; omega
 obtain ⟨f_rest, hRestImg, _, _, _, _, hDiff0, hDiff1_0, hDiff1⟩ :=
   exists_rest_labelling_w0_w1 w0 w1 hw01 rest
 let f_base : Sym2 (Fin n) → ℕ := fun e =>
   if e = et1 then m - 1 else if e = et2 then m else f_rest e
 have hBaseRestImg : rest.image f_base = Ico 1 (1 + rest.card) := by
   rw [← hRestImg]; apply image_congr; intro e he
   have hnot : e ∉ insert etog TopPerm := Finset.disjoint_left.mp hDisjRT (mem_coe.mp he)
   have h1 : e ≠ et1 := fun h => hnot (by simp [TopPerm, h])
   have h2 : e ≠ et2 := fun h => hnot (by simp [TopPerm, h])
   dsimp only [f_base]; rw [if_neg h1, if_neg h2]
 have hBaseTPImg : TopPerm.image f_base = Ico (m + 1 - TopPerm.card) (m + 1) := by
   rw [hTP_card]; dsimp only [TopPerm]
   rw [image_insert, image_singleton]
   have h1 : f_base et1 = m - 1 := if_pos rfl
   have h2 : f_base et2 = m := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
   rw [h1, h2]; ext c; simp only [mem_insert, mem_singleton, mem_Ico]; omega
 have hsum_w0 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e =
     ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e := by
   have heq : (rest ∪ TopPerm).filter (fun e => w0 ∈ e) = rest.filter (fun e => w0 ∈ e) := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => ⟨h.resolve_right (fun ht => (hTP_edge e ht).2.1 hw), hw⟩, fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩⟩
   rw [heq]; apply sum_congr rfl; intro e he
   have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
   dsimp only [f_base]
   rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h]))]
 have hsum_w1 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e =
     (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + (2 * m - 1) := by
   have heq : (rest ∪ TopPerm).filter (fun e => w1 ∈ e) = rest.filter (fun e => w1 ∈ e) ∪ TopPerm := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => h.imp (fun hr => ⟨hr, hw⟩) id,
       fun h => h.elim (fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩) (fun ht => ⟨Or.inr ht, (hTP_edge e ht).1⟩)⟩
   rw [heq, sum_union ((hDisjRT.mono_right (subset_insert _ _)).mono_left (filter_subset _ _))]
   have h1 : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_base e =
       ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e := by
     apply sum_congr rfl; intro e he
     have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
     dsimp only [f_base]
     rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h]))]
   have h2 : ∑ e ∈ TopPerm, f_base e = 2 * m - 1 := by
     dsimp only [TopPerm]; rw [sum_pair he_ne_t1_t2]
     have ha : f_base et1 = m - 1 := if_pos rfl
     have hb : f_base et2 = m := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
     rw [ha, hb]; omega
   rw [h1, h2]
 have hsum_y1_le : 2 * (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) ≤ (k - 5) * (k - 4) := by
   have heq : (rest ∪ TopPerm).filter (fun e => y1 ∈ e) = rest.filter (fun e => y1 ∈ e) := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hy⟩ => ⟨h.resolve_right (fun ht => (hTP_edge e ht).2.2 hy), hy⟩, fun ⟨hr, hy⟩ => ⟨Or.inl hr, hy⟩⟩
   rw [heq]
   have h1 : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_base e =
       ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e := by
     apply sum_congr rfl; intro e he
     have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
     dsimp only [f_base]
     rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h]))]
   rw [h1]
   have hle_all : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e ≤ ∑ e ∈ rest, f_rest e :=
     sum_le_sum_of_subset (filter_subset _ _)
   have hsum_all := two_mul_sum_of_image_Ico rest f_rest 1 hRestImg
   rw [hrest_card] at hsum_all
   exact arith_case25_sum_le hk_ge6 (by omega)
 have hH2_ok : ∀ (u0 : Bool) (r : Fin (Δ + 2)),
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) ≠
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) +
       ((if u0 then rest.card + 1 else rest.card + 2) + r.1) := by
   intro u0 r
   rw [hsum_w1]
   have hr_lt : r.1 < Δ + 2 := r.2
   have hgap := arith_case25_h2_gap hk_ge6 hk_le10 hΔ
   cases u0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
 have hH3_ok :
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) +
       (m - TopPerm.card) + Δ + 6 ≤
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) := by
   rw [hsum_w0, hsum_w1, hTP_card]
   by_cases hs02 : nw0.card = 2
   · have hr0 : (rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)).card = 0 := by omega
     have hd := hDiff0 hR1_zero hr0; omega
   · have hs03 : nw0.card = 3 := by omega
     have hr0 : (rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)).card = 1 := by omega
     by_cases hadj : G.Adj w0 w1
     · have hk_ge7 : 7 ≤ k := by
         dsimp only [k, nw0, nw1, N] at hklb hs03 hs1 ⊢; rw [if_pos hadj] at hklb; omega
       have hd := hDiff1 hR1_zero hr0; omega
     · have hr01 : (rest.filter (fun e => w0 ∈ e ∧ w1 ∈ e)).card = 0 := by
         rw [card_eq_zero, eq_empty_iff_forall_notMem]
         intro e he
         have he_out := mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp (mem_filter.mp he).1).1)
         have hw0_e := (mem_filter.mp he).2.1
         have hw1_e := (mem_filter.mp he).2.2
         rcases Sym2.mem_iff_exists.mp hw0_e with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp hw1_e with h | h
         · exact hw01 h.symm
         · rw [← h] at he_out; exact hadj (adj_of_mem_edgeSet (mem_edgeFinset.mp (mem_sdiff.mp he_out).1))
       have hd := hDiff1_0 hR1_zero hr0 hr01; omega
 by_cases hlt : (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e) <
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e)
 · exact antimagic_of_r2_one_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
     hy0N hy1N hy0'N hy10.symm hy00' hy10' hAll hw0y0 hw1y1 rest TopPerm hPartAll hDisjRT htog_not_TP
     (by omega) hTP_edge f_base hBaseRestImg hBaseTPImg true hlt (hH2_ok true) hH3_ok
 · exact antimagic_of_r2_one_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
     hy0N hy1N hy0'N hy10.symm hy00' hy10' hAll hw0y0 hw1y1 rest TopPerm hPartAll hDisjRT htog_not_TP
     (by omega) hTP_edge f_base hBaseRestImg hBaseTPImg false
     (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (hH2_ok false) hH3_ok
lemma arith_case24_h2_small {s k D : ℕ} (hk1 : 6 ≤ k) (hk2 : k ≤ 10) (hD : 7 ≤ D)
   (hs : 2 * s ≤ 2 * (k - 6) * 1 + (k - 6) * (k - 6 - 1)) :
   s < 2 * k + 2 * D := by
 by_cases hk6 : k = 6
 · subst hk6; simp at hs; omega
 · have h1 : 1 ≤ k - 6 := by omega
   have h6 : 6 ≤ k := by omega
   zify [h1, h6] at hk1 hk2 hD hs ⊢; nlinarith
lemma arith_case24_h2_large {s c k D : ℕ} (hk1 : 11 ≤ k) (hk2 : k ≤ 15) (hD : 7 ≤ D)
   (hc : c ≤ k - 8) (hs : 2 * s + c * (c - 1) ≤ 2 * c * (k - 6)) :
   s < 2 * k + 2 * D := by
 by_cases hc0 : c = 0
 · subst hc0; simp at hs; omega
 · have h1 : 1 ≤ c := by omega
   have h6 : 6 ≤ k := by omega
   have h8 : 8 ≤ k := by omega
   zify [h1, h6, h8] at hk1 hk2 hD hc hs ⊢
   nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 8 - c by omega) (show (0 : ℤ) ≤ k - 4 by omega),
     mul_nonneg (show (0 : ℤ) ≤ k - 11 by omega) (show (0 : ℤ) ≤ 15 - k by omega)]
lemma antimagic_of_r2_case24_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 4)
   (hNot21 : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1)) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 obtain ⟨hd0_eq, hd1_eq, hcw0, _, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_ge2 : 2 ≤ nw0.card := by
   dsimp only [nw0, N] at hd0_eq ⊢; split_ifs at hd0_eq <;> omega
 have hs0_le4 : nw0.card ≤ 4 := by
   dsimp only [nw0, nw1, N] at hd0_eq hd1_eq ⊢; split_ifs at hd0_eq hd1_eq <;> omega
 have hd1_le5 : G.degree w1 ≤ 5 := by split_ifs at hd1_eq <;> omega
 have hk_le15 : k ≤ 15 := by
   have hprod : G.degree w0 * (G.degree w0 + 1) ≤ 30 := by
     have h1 : G.degree w0 ≤ 5 := by omega
     have h2 : G.degree w0 + 1 ≤ 6 := by omega
     exact (Nat.mul_le_mul h1 h2).trans (by decide)
   dsimp only [k]; omega
 have hk_ge6 : 6 ≤ k := by
   dsimp only [k, nw0, nw1, N] at hklb hd0_eq ⊢; split_ifs at hklb hd0_eq <;> omega
 obtain ⟨S0, hS0_sub, hS0_card⟩ := exists_subset_card_eq hs0_ge2
 obtain ⟨y0, y0', hy00', hS0_eq⟩ := card_eq_two.mp hS0_card
 have hy0_mem : y0 ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0'_mem : y0' ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hy0'N : y0' ∈ N := (mem_inter.mp hy0'_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hw0y0' : G.Adj w0 y0' := adj_of_mem_neighbor (mem_inter.mp hy0'_mem).1
 have hcand1_pos : 0 < ((nw1.erase y0).erase y0').card := by
   have h2 : nw1.card - 1 ≤ (nw1.erase y0).card := by
     by_cases hm : y0 ∈ nw1
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have h3 : (nw1.erase y0).card - 1 ≤ ((nw1.erase y0).erase y0').card := by
     by_cases hm : y0' ∈ nw1.erase y0
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have hnw1_c : nw1.card = 4 := hs1
   omega
 obtain ⟨y1, hy1_c⟩ := card_pos.mp hcand1_pos
 have hy10' : y1 ≠ y0' := ne_of_mem_erase hy1_c
 have hy10 : y1 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1_mem : y1 ∈ nw1 := mem_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hrem1_card : (nw1.erase y1).card = 3 := by
   rw [card_erase_of_mem hy1_mem]; exact hs1 ▸ rfl
 obtain ⟨z1, z2, z3, hz12, hz13, hz23, hrem1_eq⟩ := card_eq_three.mp hrem1_card
 have hz1_mem : z1 ∈ nw1.erase y1 := by rw [hrem1_eq]; simp
 have hz2_mem : z2 ∈ nw1.erase y1 := by rw [hrem1_eq]; simp
 have hz3_mem : z3 ∈ nw1.erase y1 := by rw [hrem1_eq]; simp
 have hz1_y1 : z1 ≠ y1 := ne_of_mem_erase hz1_mem
 have hz2_y1 : z2 ≠ y1 := ne_of_mem_erase hz2_mem
 have hz3_y1 : z3 ≠ y1 := ne_of_mem_erase hz3_mem
 have hz1N : z1 ∈ N := (mem_inter.mp (mem_of_mem_erase hz1_mem)).2
 have hz2N : z2 ∈ N := (mem_inter.mp (mem_of_mem_erase hz2_mem)).2
 have hz3N : z3 ∈ N := (mem_inter.mp (mem_of_mem_erase hz3_mem)).2
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz1_mem)).1
 have hw1z2 : G.Adj w1 z2 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz2_mem)).1
 have hw1z3 : G.Adj w1 z3 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz3_mem)).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let etog : Sym2 (Fin n) := s(w0, y0')
 let et1 : Sym2 (Fin n) := s(w1, z1)
 let et2 : Sym2 (Fin n) := s(w1, z2)
 let et3 : Sym2 (Fin n) := s(w1, z3)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have hetog_out : etog ∈ outEdges G v := hmem_out hw0v hy0'N hw0y0'
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have het2_out : et2 ∈ outEdges G v := hmem_out hw1v hz2N hw1z2
 have het3_out : et3 ∈ outEdges G v := hmem_out hw1v hz3N hw1z3
 have hne_0_t : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have he_ne_e0_tog : e0 ≠ etog := fun h => hy00' (sym2_pair_eq_right (v := w0) (fun h' => hw0N (h' ▸ hy0N)) h)
 have he_ne_e0_t1 : e0 ≠ et1 := hne_0_t hy0N hz1N
 have he_ne_e0_t2 : e0 ≠ et2 := hne_0_t hy0N hz2N
 have he_ne_e0_t3 : e0 ≠ et3 := hne_0_t hy0N hz3N
 have he_ne_e1_tog : e1 ≠ etog := (hne_0_t hy0'N hy1N).symm
 have he_ne_e1_t1 : e1 ≠ et1 := fun h => hz1_y1.symm (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hy1N)) h)
 have he_ne_e1_t2 : e1 ≠ et2 := fun h => hz2_y1.symm (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hy1N)) h)
 have he_ne_e1_t3 : e1 ≠ et3 := fun h => hz3_y1.symm (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hy1N)) h)
 have he_ne_tog_t1 : etog ≠ et1 := hne_0_t hy0'N hz1N
 have he_ne_tog_t2 : etog ≠ et2 := hne_0_t hy0'N hz2N
 have he_ne_tog_t3 : etog ≠ et3 := hne_0_t hy0'N hz3N
 have he_ne_t1_t2 : et1 ≠ et2 := fun h => hz12 (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hz1N)) h)
 have he_ne_t1_t3 : et1 ≠ et3 := fun h => hz13 (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hz1N)) h)
 have he_ne_t2_t3 : et2 ≠ et3 := fun h => hz23 (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ hz2N)) h)
 let TopPerm : Finset (Sym2 (Fin n)) := {et1, et2, et3}
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1) \ insert etog TopPerm
 have hIns_sub : insert etog TopPerm ⊆ ((outEdges G v).erase e0).erase e1 := by
   intro e he; simp only [TopPerm, mem_insert, mem_singleton] at he
   rcases he with rfl | rfl | rfl | rfl
   · exact mem_erase.mpr ⟨he_ne_e1_tog.symm, mem_erase.mpr ⟨he_ne_e0_tog.symm, hetog_out⟩⟩
   · exact mem_erase.mpr ⟨he_ne_e1_t1.symm, mem_erase.mpr ⟨he_ne_e0_t1.symm, het1_out⟩⟩
   · exact mem_erase.mpr ⟨he_ne_e1_t2.symm, mem_erase.mpr ⟨he_ne_e0_t2.symm, het2_out⟩⟩
   · exact mem_erase.mpr ⟨he_ne_e1_t3.symm, mem_erase.mpr ⟨he_ne_e0_t3.symm, het3_out⟩⟩
 have hPartAll : rest ∪ insert etog TopPerm = ((outEdges G v).erase e0).erase e1 :=
   sdiff_union_of_subset hIns_sub
 have hDisjRT : Disjoint rest (insert etog TopPerm) := disjoint_sdiff_self_left
 have htog_not_TP : etog ∉ TopPerm := by simp [TopPerm, he_ne_tog_t1, he_ne_tog_t2, he_ne_tog_t3]
 have hTP_card : TopPerm.card = 3 := by
   dsimp only [TopPerm]
   rw [card_insert_of_notMem (by simp [he_ne_t1_t2, he_ne_t1_t3]), card_pair he_ne_t2_t3]
 have hrest_card : rest.card = k - 6 := by
   have h1 := card_sdiff_add_card_eq_card hIns_sub
   have he01 : e0 ≠ e1 := hne_0_t hy0N hy1N
   rw [card_insert_of_notMem htog_not_TP, hTP_card,
     card_erase_of_mem (mem_erase.mpr ⟨he01.symm, he1_out⟩), card_erase_of_mem he0_out] at h1
   change rest.card + (3 + 1) = k - 1 - 1 at h1; omega
 have hTP_edge : ∀ e ∈ TopPerm, w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e := by
   intro e he; simp only [TopPerm, mem_insert, mem_singleton] at he
   rcases he with rfl | rfl | rfl
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz1N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz1_y1 h2.symm
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz2N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz2_y1 h2.symm
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz3N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz3_y1 h2.symm
 have hR1_zero : (rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)).card = 0 := by
   rw [card_eq_zero, eq_empty_iff_forall_notMem]
   intro e he
   have he_rest := (mem_filter.mp he).1
   have hw1_e := (mem_filter.mp he).2.1
   have hw0_not := (mem_filter.mp he).2.2
   have he_er := (mem_sdiff.mp he_rest).1
   have he_ns := (mem_sdiff.mp he_rest).2
   have he_out := mem_of_mem_erase (mem_of_mem_erase he_er)
   rcases Sym2.mem_iff_exists.mp hw1_e with ⟨x, rfl⟩
   have hadj : G.Adj w1 x := adj_of_mem_edgeSet (mem_edgeFinset.mp (mem_sdiff.mp he_out).1)
   have hxN : x ∈ N := by
     rcases hAll x with rfl | rfl | rfl | hxN
     · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
     · exact absurd (Sym2.mem_mk_right _ _) hw0_not
     · exact absurd rfl (G.ne_of_adj hadj)
     · exact hxN
   have hx_nw1 : x ∈ nw1 := mem_inter.mpr ⟨mem_neighbor_of_adj hadj, hxN⟩
   by_cases hxy1 : x = y1
   · subst hxy1; exact ne_of_mem_erase he_er rfl
   · have hx_er : x ∈ nw1.erase y1 := mem_erase.mpr ⟨hxy1, hx_nw1⟩
     rw [hrem1_eq] at hx_er
     simp only [mem_insert, mem_singleton] at hx_er
     rcases hx_er with rfl | rfl | rfl
     · exact he_ns (by simp [TopPerm, et1])
     · exact he_ns (by simp [TopPerm, et2])
     · exact he_ns (by simp [TopPerm, et3])
 have hR0_card : (rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)).card = nw0.card - 2 := by
   have heq : rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e) =
       (((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0).erase etog := by
     ext e
     simp only [mem_filter, rest, TopPerm, mem_sdiff, mem_insert, mem_singleton, mem_erase, outInc]
     constructor
     · rintro ⟨⟨⟨_, hn0, he⟩, hns⟩, hw0_e, hw1_n⟩
       exact ⟨fun h => hns (Or.inl h), hn0, ⟨he, hw0_e⟩, hw1_n⟩
     · rintro ⟨hnt, hn0, ⟨he, hw0_e⟩, hw1_n⟩
       refine ⟨⟨⟨?_, hn0, he⟩, ?_⟩, hw0_e, hw1_n⟩
       · rintro rfl; exact hw1_n (Sym2.mem_mk_left _ _)
       · rintro (rfl | rfl | rfl | rfl)
         · exact hnt rfl
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
   rw [heq]
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) := by
     refine mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩, ?_⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0N)
   have hetog_in : etog ∈ ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     refine mem_erase.mpr ⟨he_ne_e0_tog.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨hetog_out, Sym2.mem_mk_left _ _⟩, ?_⟩⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0'N)
   rw [card_erase_of_mem hetog_in, card_erase_of_mem he0_in, hcw0]
   dsimp only [nw0, N]; omega
 obtain ⟨f_rest, hRestImg, hRestInj, _, _, hDiff2, _, _, _⟩ :=
   exists_rest_labelling_w0_w1 w0 w1 hw01 rest
 let f_base : Sym2 (Fin n) → ℕ := fun e =>
   if e = et1 then m - 2 else if e = et2 then m - 1 else if e = et3 then m else f_rest e
 have hBaseRestImg : rest.image f_base = Ico 1 (1 + rest.card) := by
   rw [← hRestImg]; apply image_congr; intro e he
   have hnot : e ∉ insert etog TopPerm := Finset.disjoint_left.mp hDisjRT (mem_coe.mp he)
   dsimp only [f_base]
   rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
     if_neg (fun h => hnot (by simp [TopPerm, h]))]
 have hBaseTPImg : TopPerm.image f_base = Ico (m + 1 - TopPerm.card) (m + 1) := by
   rw [hTP_card]; dsimp only [TopPerm]
   rw [image_insert, image_insert, image_singleton]
   have h1 : f_base et1 = m - 2 := if_pos rfl
   have h2 : f_base et2 = m - 1 := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
   have h3 : f_base et3 = m := by
     dsimp only [f_base]; rw [if_neg he_ne_t1_t3.symm, if_neg he_ne_t2_t3.symm, if_pos rfl]
   rw [h1, h2, h3]; ext c; simp only [mem_insert, mem_singleton, mem_Ico]; omega
 have hsum_w0 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e =
     ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e := by
   have heq : (rest ∪ TopPerm).filter (fun e => w0 ∈ e) = rest.filter (fun e => w0 ∈ e) := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => ⟨h.resolve_right (fun ht => (hTP_edge e ht).2.1 hw), hw⟩, fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩⟩
   rw [heq]; apply sum_congr rfl; intro e he
   have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
   dsimp only [f_base]
   rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
     if_neg (fun h => hnot (by simp [TopPerm, h]))]
 have hsum_w1 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e =
     (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + (3 * m - 3) := by
   have heq : (rest ∪ TopPerm).filter (fun e => w1 ∈ e) = rest.filter (fun e => w1 ∈ e) ∪ TopPerm := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => h.imp (fun hr => ⟨hr, hw⟩) id,
       fun h => h.elim (fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩) (fun ht => ⟨Or.inr ht, (hTP_edge e ht).1⟩)⟩
   rw [heq, sum_union ((hDisjRT.mono_right (subset_insert _ _)).mono_left (filter_subset _ _))]
   have h1 : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_base e =
       ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e := by
     apply sum_congr rfl; intro e he
     have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
     dsimp only [f_base]
     rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
       if_neg (fun h => hnot (by simp [TopPerm, h]))]
   have h2 : ∑ e ∈ TopPerm, f_base e = 3 * m - 3 := by
     dsimp only [TopPerm]
     rw [sum_insert (by simp [he_ne_t1_t2, he_ne_t1_t3]), sum_pair he_ne_t2_t3]
     have ha : f_base et1 = m - 2 := if_pos rfl
     have hb : f_base et2 = m - 1 := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
     have hc : f_base et3 = m := by
       dsimp only [f_base]; rw [if_neg he_ne_t1_t3.symm, if_neg he_ne_t2_t3.symm, if_pos rfl]
     rw [ha, hb, hc]; omega
   rw [h1, h2]
 have hsum_y1_lt : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e < 2 * k + 2 * Δ := by
   have heq : (rest ∪ TopPerm).filter (fun e => y1 ∈ e) = rest.filter (fun e => y1 ∈ e) := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hy⟩ => ⟨h.resolve_right (fun ht => (hTP_edge e ht).2.2 hy), hy⟩, fun ⟨hr, hy⟩ => ⟨Or.inl hr, hy⟩⟩
   rw [heq]
   have h1 : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_base e =
       ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e := by
     apply sum_congr rfl; intro e he
     have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
     dsimp only [f_base]
     rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
       if_neg (fun h => hnot (by simp [TopPerm, h]))]
   rw [h1]
   by_cases hk10 : k ≤ 10
   · have hle_all : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e ≤ ∑ e ∈ rest, f_rest e :=
       sum_le_sum_of_subset (filter_subset _ _)
     have hsum_all := two_mul_sum_of_image_Ico rest f_rest 1 hRestImg
     rw [hrest_card] at hsum_all
     exact arith_case24_h2_small hk_ge6 hk10 hΔ (by omega)
   ·
     have hd0_5 : G.degree w0 = 5 := by
       by_contra hne
       have hle4 : G.degree w0 ≤ 4 := by omega
       have hprod : G.degree w0 * (G.degree w0 + 1) ≤ 20 := by
         have h2 : G.degree w0 + 1 ≤ 5 := by omega
         exact (Nat.mul_le_mul hle4 h2).trans (by decide)
       dsimp only [k] at hk10; omega
     have hadj01 : G.Adj w0 w1 := by
       by_contra hnot
       rw [if_neg hnot] at hd1_eq
       have : G.degree w1 = 4 := by omega
       omega
     have hnw0_4 : nw0.card = 4 := by
       dsimp only [nw0, N] at hd0_eq ⊢; rw [if_pos hadj01] at hd0_eq; omega
     have he01_in_rest : s(w0, w1) ∈ rest := by
       refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, ?_⟩⟩, ?_⟩
       · intro h; rw [Sym2.eq_iff] at h
         rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
         · exact hw01 h1
         · exact hw0N (h1 ▸ hy1N)
       · intro h; rw [Sym2.eq_iff] at h
         rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
         · exact hw1N (h2 ▸ hy0N)
         · exact hw0N (h1 ▸ hy0N)
       · simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
         refine ⟨mem_edgeSet_of_adj hadj01, ?_⟩
         rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
         · exact hw0v rfl
         · exact hw1v rfl
       · simp only [TopPerm, mem_insert, mem_singleton]; push Not
         refine ⟨?_, ?_, ?_, ?_⟩
         · intro h; rw [Sym2.eq_iff] at h
           rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
           · exact hw1N (h2 ▸ hy0'N)
           · exact hw0N (h1 ▸ hy0'N)
         · intro h; rw [Sym2.eq_iff] at h
           rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
           · exact hw01 h1
           · exact hw0N (h1 ▸ hz1N)
         · intro h; rw [Sym2.eq_iff] at h
           rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
           · exact hw01 h1
           · exact hw0N (h1 ▸ hz2N)
         · intro h; rw [Sym2.eq_iff] at h
           rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
           · exact hw01 h1
           · exact hw0N (h1 ▸ hz3N)
     let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
     have hR0_miss_pos : 0 < (R0.filter (fun e => y1 ∉ e)).card := by
       have hhit : (R0.filter (fun e => y1 ∈ e)).card ≤ 1 :=
         card_outInc_inter_inc_le_one w0 y1 (fun h => hw0N (h ▸ hy1N)) R0
           (fun e he => (mem_filter.mp he).2.1)
       have hpart : (R0.filter (fun e => y1 ∈ e)).card + (R0.filter (fun e => y1 ∉ e)).card = R0.card := by
         rw [← card_union_of_disjoint (by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)]
         congr 1; ext e; by_cases h : y1 ∈ e <;> simp [h]
       have hR0_2 : R0.card = 2 := by dsimp only [R0]; omega
       omega
     obtain ⟨emiss, hemiss⟩ := card_pos.mp hR0_miss_pos
     have hemiss_rest : emiss ∈ rest := (mem_filter.mp (mem_filter.mp hemiss).1).1
     have hemiss_nw1 : w1 ∉ emiss := (mem_filter.mp (mem_filter.mp hemiss).1).2.2
     have hemiss_ny1 : y1 ∉ emiss := (mem_filter.mp hemiss).2
     have he01_ne_miss : s(w0, w1) ≠ emiss := fun h => hemiss_nw1 (h ▸ Sym2.mem_mk_right _ _)
     have he01_ny1 : y1 ∉ s(w0, w1) := by
       intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw0N (h1 ▸ hy1N)
       · exact hw1N (h2 ▸ hy1N)
     have hc_le : (rest.filter (fun e => y1 ∈ e)).card ≤ k - 8 := by
       have hsub : insert s(w0, w1) (insert emiss (rest.filter (fun e => y1 ∈ e))) ⊆ rest :=
         insert_subset he01_in_rest (insert_subset hemiss_rest (filter_subset _ _))
       have hnot1 : emiss ∉ rest.filter (fun e => y1 ∈ e) := fun h => hemiss_ny1 (mem_filter.mp h).2
       have hnot2 : s(w0, w1) ∉ insert emiss (rest.filter (fun e => y1 ∈ e)) := by
         simp only [mem_insert, mem_filter]; push Not
         exact ⟨he01_ne_miss, fun _ => he01_ny1⟩
       have hc := card_le_card hsub
       rw [card_insert_of_notMem hnot2, card_insert_of_notMem hnot1, hrest_card] at hc
       omega
     have hbd := two_mul_sum_le_of_injOn _ (rest.filter (fun e => y1 ∈ e)) f_rest (k - 6) rfl
       (hRestInj.mono (filter_subset _ _)) (fun e he => by
         have hm : f_rest e ∈ rest.image f_rest := mem_image_of_mem _ (mem_filter.mp he).1
         rw [hRestImg, hrest_card, mem_Ico] at hm; omega)
     exact arith_case24_h2_large (by omega) hk_le15 hΔ hc_le hbd
 have hH2_ok : ∀ (u0 : Bool) (r : Fin (Δ + 2)),
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) ≠
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) +
       ((if u0 then rest.card + 1 else rest.card + 2) + r.1) := by
   intro u0 r
   rw [hsum_w1]
   have hr_lt : r.1 < Δ + 2 := r.2
   cases u0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
 have hH3_ok :
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) +
       (m - TopPerm.card) + Δ + 6 ≤
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) := by
   rw [hsum_w0, hsum_w1, hTP_card]
   have hd := hDiff2 hR1_zero (by omega)
   omega
 by_cases hlt : (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e) <
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e)
 · exact antimagic_of_r2_one_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
     hy0N hy1N hy0'N hy10.symm hy00' hy10' hAll hw0y0 hw1y1 rest TopPerm hPartAll hDisjRT htog_not_TP
     (by omega) hTP_edge f_base hBaseRestImg hBaseTPImg true hlt (hH2_ok true) hH3_ok
 · exact antimagic_of_r2_one_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
     hy0N hy1N hy0'N hy10.symm hy00' hy10' hAll hw0y0 hw1y1 rest TopPerm hPartAll hDisjRT htog_not_TP
     (by omega) hTP_edge f_base hBaseRestImg hBaseTPImg false
     (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (hH2_ok false) hH3_ok
lemma antimagic_of_r2_two_toggle_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 y0 y1 y0' y1_4 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v)
   (hy0'N : y0' ∈ G.neighborFinset v) (hy14N : y1_4 ∈ G.neighborFinset v)
   (hy01 : y0 ≠ y1) (hy00' : y0 ≠ y0') (hy10' : y1 ≠ y0')
   (hy14_0 : y1_4 ≠ y0) (hy14_1 : y1_4 ≠ y1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1)
   (rest TopPerm : Finset (Sym2 (Fin n)))
   (hPartAll : rest ∪ insert s(w0, y0') (insert s(w1, y1_4) TopPerm) =
     ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hDisjRT : Disjoint rest (insert s(w0, y0') (insert s(w1, y1_4) TopPerm)))
   (htog0_not : s(w0, y0') ∉ insert s(w1, y1_4) TopPerm)
   (htog1_not : s(w1, y1_4) ∉ TopPerm)
   (hTP_card : TopPerm.card = 3)
   (hTP_edge : ∀ e ∈ TopPerm, w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e)
   (f_base : Sym2 (Fin n) → ℕ)
   (hRestImg : rest.image f_base = Ico 1 (1 + rest.card))
   (hTPImg : TopPerm.image f_base =
     Ico (G.edgeFinset.card - 2) (G.edgeFinset.card + 1))
   (u0 u1 : Bool)
   (hu0_choice : if u0 then
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e) <
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e)
     else
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) ≤
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e))
   (hu1_choice : if u1 then
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) <
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e)
     else
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) ≤
         (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e))
   (hH3_base :
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) +
       (G.edgeFinset.card - 3) + G.degree v + 6 ≤
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) + (rest.card + 1)) :
   Antimagic G := by
 classical
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let etog0 : Sym2 (Fin n) := s(w0, y0')
 let etog1 : Sym2 (Fin n) := s(w1, y1_4)
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 have he0_out : e0 ∈ outEdges G v := by
   simp only [outEdges, e0, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : e1 ∈ outEdges G v := by
   simp only [outEdges, e1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have he01_ne : e0 ≠ e1 := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hy1N)
 have htog0_ne_tog1 : etog0 ≠ etog1 := fun h =>
   htog0_not (by dsimp only [etog0, etog1] at h; rw [h]; exact mem_insert_self _ _)
 have htog0_not_TP : etog0 ∉ TopPerm := fun h => htog0_not (mem_insert_of_mem h)
 have htog0_not_rest : etog0 ∉ rest :=
   fun h => Finset.disjoint_left.mp hDisjRT h (mem_insert_self _ _)
 have htog1_not_rest : etog1 ∉ rest :=
   fun h => Finset.disjoint_left.mp hDisjRT h (mem_insert_of_mem (mem_insert_self _ _))
 have hDisjRT0 : Disjoint rest TopPerm :=
   hDisjRT.mono_right ((subset_insert _ _).trans (subset_insert _ _))
 have htog0_not_base : etog0 ∉ rest ∪ TopPerm := by
   rw [mem_union]; push Not; exact ⟨htog0_not_rest, htog0_not_TP⟩
 have htog1_not_base : etog1 ∉ rest ∪ TopPerm := by
   rw [mem_union]; push Not; exact ⟨htog1_not_rest, htog1_not⟩
 have hcard_sum : rest.card + 5 = k - 2 := by
   have h1 : (rest ∪ insert etog0 (insert etog1 TopPerm)).card =
       rest.card + (insert etog0 (insert etog1 TopPerm)).card := card_union_of_disjoint hDisjRT
   rw [hPartAll, card_erase_of_mem (mem_erase.mpr ⟨he01_ne.symm, he1_out⟩),
     card_erase_of_mem he0_out, card_insert_of_notMem htog0_not,
     card_insert_of_notMem htog1_not, hTP_card] at h1
   dsimp only [k]; omega
 let k0 : ℕ := match u0, u1 with
   | false, false => rest.card + 3
   | true, false => rest.card + 2
   | false, true => rest.card + 2
   | true, true => rest.card + 1
 let c0 : ℕ := match u0, u1 with
   | false, _ => rest.card + 1
   | true, false => m - 3
   | true, true => m - 4
 let c1 : ℕ := match u0, u1 with
   | false, false => rest.card + 2
   | true, false => rest.card + 1
   | _, true => m - 3
 let f_fixed : Sym2 (Fin n) → ℕ := fun e =>
   if e = etog0 then c0 else if e = etog1 then c1 else f_base e
 let Low : Finset (Sym2 (Fin n)) := match u0, u1 with
   | false, false => insert etog0 (insert etog1 rest)
   | true, false => insert etog1 rest
   | false, true => insert etog0 rest
   | true, true => rest
 let Top : Finset (Sym2 (Fin n)) := match u0, u1 with
   | false, false => TopPerm
   | true, false => insert etog0 TopPerm
   | false, true => insert etog1 TopPerm
   | true, true => insert etog0 (insert etog1 TopPerm)
 have hPart : Low ∪ Top = ((outEdges G v).erase e0).erase e1 := by
   rw [← hPartAll]
   cases u0 <;> cases u1 <;> dsimp only [Low, Top]
   · rw [Finset.insert_union, Finset.insert_union, Finset.union_insert, Finset.union_insert]
   · rw [Finset.insert_union, Finset.union_insert, Finset.union_insert, Finset.union_insert]
   · rw [Finset.insert_union, Finset.union_insert, Finset.union_insert, Finset.union_insert, Finset.insert_comm]
 have hDisj : Disjoint Low Top := by
   cases u0 <;> cases u1 <;> dsimp only [Low, Top]
   · rw [Finset.disjoint_left]; intro e hL hT
     rcases mem_insert.mp hL with rfl | hL'
     · exact htog0_not_TP hT
     · rcases mem_insert.mp hL' with rfl | hr
       · exact htog1_not hT
       · exact Finset.disjoint_left.mp hDisjRT0 hr hT
   · rw [Finset.disjoint_left]; intro e hL hT
     rcases mem_insert.mp hL with rfl | hr
     · exact htog0_not hT
     · rcases mem_insert.mp hT with rfl | ht
       · exact htog1_not_rest hr
       · exact Finset.disjoint_left.mp hDisjRT0 hr ht
   · rw [Finset.disjoint_left]; intro e hL hT
     rcases mem_insert.mp hL with rfl | hr
     · rcases mem_insert.mp hT with h | ht
       · exact htog0_ne_tog1 h.symm
       · exact htog1_not ht
     · rcases mem_insert.mp hT with rfl | ht
       · exact htog0_not_rest hr
       · exact Finset.disjoint_left.mp hDisjRT0 hr ht
   · exact hDisjRT
 have hu0_wit : u0 = true → ∃ ew ∈ rest, w0 ∈ ew := by
   intro hu
   rw [hu, if_pos rfl] at hu0_choice
   have hpos : 0 < ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e := by omega
   have hne : ((rest ∪ TopPerm).filter (fun e => w0 ∈ e)).Nonempty := by
     by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
     rw [hem, sum_empty] at hpos; omega
   obtain ⟨ew, hew⟩ := hne
   rcases mem_union.mp (mem_filter.mp hew).1 with hr | ht
   · exact ⟨ew, hr, (mem_filter.mp hew).2⟩
   · exact absurd (mem_filter.mp hew).2 (hTP_edge ew ht).2.1
 have hk0_ge2 : 2 ≤ k0 := by
   cases u0 <;> cases u1 <;> dsimp only [k0]
   · omega
   · omega
   · omega
   · obtain ⟨ew, hew, _⟩ := hu0_wit rfl
     have hpos : 1 ≤ rest.card := card_pos.mpr ⟨ew, hew⟩
     omega
 have hf_tog0 : f_fixed etog0 = c0 := if_pos rfl
 have hf_tog1 : f_fixed etog1 = c1 := by
   dsimp only [f_fixed]; rw [if_neg htog0_ne_tog1.symm, if_pos rfl]
 have hcongr_r : rest.image f_fixed = Ico 1 (1 + rest.card) := by
   rw [← hRestImg]; apply image_congr; intro e he
   have h1 : e ≠ etog0 := fun h => htog0_not_rest (by subst h; exact mem_coe.mp he)
   have h2 : e ≠ etog1 := fun h => htog1_not_rest (by subst h; exact mem_coe.mp he)
   dsimp only [f_fixed]; rw [if_neg h1, if_neg h2]
 have hcongr_t : TopPerm.image f_fixed = Ico (m - 2) (m + 1) := by
   rw [← hTPImg]; apply image_congr; intro e he
   have h1 : e ≠ etog0 := fun h => htog0_not_TP (by subst h; exact mem_coe.mp he)
   have h2 : e ≠ etog1 := fun h => htog1_not (by subst h; exact mem_coe.mp he)
   dsimp only [f_fixed]; rw [if_neg h1, if_neg h2]
 have hLowImg : Low.image f_fixed = Ico 1 k0 := by
   cases u0 <;> cases u1 <;> dsimp only [Low, k0]
   · rw [image_insert, image_insert, hcongr_r, hf_tog0, hf_tog1]; dsimp only [c0, c1]
     ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [image_insert, hcongr_r, hf_tog0]; dsimp only [c0]
     ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [image_insert, hcongr_r, hf_tog1]; dsimp only [c1]
     ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [hcongr_r]; congr 1; omega
 have hTopImg : Top.image f_fixed = Ico (k0 + Δ + 2) (m + 1) := by
   cases u0 <;> cases u1 <;> dsimp only [Top, k0]
   · rw [hcongr_t]; congr 1; omega
   · rw [image_insert, hcongr_t, hf_tog1]; dsimp only [c1]
     ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [image_insert, hcongr_t, hf_tog0]; dsimp only [c0]
     ext c; simp only [mem_insert, mem_Ico]; omega
   · rw [image_insert, image_insert, hcongr_t, hf_tog0, hf_tog1]; dsimp only [c0, c1]
     ext c; simp only [mem_insert, mem_Ico]; omega
 have hTopCard : Top.card ≤ 5 := by
   cases u0 <;> cases u1 <;> dsimp only [Top]
   · omega
   · rw [card_insert_of_notMem htog1_not]; omega
   · rw [card_insert_of_notMem htog0_not_TP]; omega
   · rw [card_insert_of_notMem htog0_not, card_insert_of_notMem htog1_not]; omega
 have hetog1_ok : w1 ∈ etog1 ∧ w0 ∉ etog1 ∧ y1 ∉ etog1 := by
   refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
   · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1
     · exact hw0N (h2 ▸ hy14N)
   · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw1N (h1 ▸ hy1N)
     · exact hy14_1 h2.symm
 have hTopEdge : ∀ e ∈ Top,
     (e = s(w0, y0') ∧ f_fixed e = k0 + Δ + 2 ∧ ∃ ew ∈ Low, w0 ∈ ew) ∨
     (w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e) := by
   intro e he
   cases u0 <;> cases u1 <;> dsimp only [Top, Low, k0] at he ⊢
   · right; exact hTP_edge e he
   · rcases mem_insert.mp he with rfl | ht
     · right; exact hetog1_ok
     · right; exact hTP_edge e ht
   · rcases mem_insert.mp he with rfl | ht
     · left
       obtain ⟨ew, hew, hw0_ew⟩ := hu0_wit rfl
       refine ⟨rfl, ?_, ew, mem_insert_of_mem hew, hw0_ew⟩
       rw [hf_tog0]; dsimp only [c0]; omega
     · right; exact hTP_edge e ht
   · rcases mem_insert.mp he with rfl | he'
     · left
       refine ⟨rfl, ?_, hu0_wit rfl⟩
       rw [hf_tog0]; dsimp only [c0]; omega
     · rcases mem_insert.mp he' with rfl | ht
       · right; exact hetog1_ok
       · right; exact hTP_edge e ht
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_base e) +
       (if u = w0 ∨ u = y0' then c0 else 0) +
       (if u = w1 ∨ u = y1_4 then c1 else 0) := by
   intro u
   have hu_eq : ((outEdges G v).erase e0).erase e1 = insert etog0 (insert etog1 (rest ∪ TopPerm)) := by
     rw [← hPartAll, Finset.union_insert, Finset.union_insert]
   have hfilt : ((outInc G v u).erase e0).erase e1 =
       (insert etog0 (insert etog1 (rest ∪ TopPerm))).filter (fun e => u ∈ e) := by
     ext e
     rw [mem_filter, ← hu_eq, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   have hcongr : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_fixed e =
       ∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_base e := by
     apply sum_congr rfl; intro e he
     have h1 : e ≠ etog0 := fun h => htog0_not_base (by subst h; exact (mem_filter.mp he).1)
     have h2 : e ≠ etog1 := fun h => htog1_not_base (by subst h; exact (mem_filter.mp he).1)
     dsimp only [f_fixed]; rw [if_neg h1, if_neg h2]
   have hstep1 : ∑ e ∈ (insert etog1 (rest ∪ TopPerm)).filter (fun e => u ∈ e), f_fixed e =
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => u ∈ e), f_base e) +
       (if u = w1 ∨ u = y1_4 then c1 else 0) := by
     rw [filter_insert]
     by_cases hu1 : u ∈ etog1
     · have hu1' : u = w1 ∨ u = y1_4 := Sym2.mem_iff.mp hu1
       rw [if_pos hu1, if_pos hu1', sum_insert (fun h => htog1_not_base (mem_filter.mp h).1),
         hf_tog1, hcongr, add_comm]
     · have hu1' : ¬(u = w1 ∨ u = y1_4) := fun h => hu1 (Sym2.mem_iff.mpr h)
       rw [if_neg hu1, if_neg hu1', add_zero, hcongr]
   rw [hfilt, filter_insert]
   have hnot0 : etog0 ∉ (insert etog1 (rest ∪ TopPerm)).filter (fun e => u ∈ e) := by
     intro h
     rcases mem_insert.mp (mem_filter.mp h).1 with h1 | h2
     · exact htog0_ne_tog1 h1
     · exact htog0_not_base h2
   by_cases hu0 : u ∈ etog0
   · have hu0' : u = w0 ∨ u = y0' := Sym2.mem_iff.mp hu0
     rw [if_pos hu0, if_pos hu0', sum_insert hnot0, hf_tog0, hstep1]; omega
   · have hu0' : ¬(u = w0 ∨ u = y0') := fun h => hu0 (Sym2.mem_iff.mpr h)
     rw [if_neg hu0, if_neg hu0', add_zero, hstep1]
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + Δ + 2) (m + 1) := by
   rw [← hPart, image_union, hLowImg, hTopImg]
 have hH1 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hy14N))),
     if_neg (fun h => h.elim (fun h1 => hw0N (h1 ▸ hy0N)) (fun h2 => hy00' h2)),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy0N)) (fun h2 => hy14_0 h2.symm)),
     add_zero, add_zero, add_zero]
   have hr_lt : r.1 < Δ + 2 := r.2
   cases u0 <;> cases u1 <;> dsimp only [c0, k0]
   · simp only [Bool.false_eq_true, ↓reduceIte] at hu0_choice; omega
   · simp only [Bool.false_eq_true, ↓reduceIte] at hu0_choice; omega
   · simp only [↓reduceIte] at hu0_choice; omega
   · simp only [↓reduceIte] at hu0_choice; omega
 have hH2 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1,
     if_neg (fun h => h.elim (fun h1 => hw01.symm h1) (fun h2 => hw1N (h2 ▸ hy0'N))),
     if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw0N (h1 ▸ hy1N)) (fun h2 => hy10' h2)),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy1N)) (fun h2 => hy14_1 h2.symm)),
     add_zero, add_zero, add_zero]
   have hr_lt : r.1 < Δ + 2 := r.2
   cases u0 <;> cases u1 <;> dsimp only [c1, k0]
   · simp only [Bool.false_eq_true, ↓reduceIte] at hu1_choice; omega
   · simp only [↓reduceIte] at hu1_choice; omega
   · simp only [Bool.false_eq_true, ↓reduceIte] at hu1_choice; omega
   · simp only [↓reduceIte] at hu1_choice; omega
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + Δ + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hy14N))),
     if_neg (fun h => h.elim (fun h1 => hw01.symm h1) (fun h2 => hw1N (h2 ▸ hy0'N))),
     if_pos (Or.inl rfl), add_zero, add_zero]
   have hc0_le : c0 ≤ m - 3 := by cases u0 <;> cases u1 <;> dsimp only [c0] <;> omega
   have hc1_ge : rest.card + 1 ≤ c1 := by cases u0 <;> cases u1 <;> dsimp only [c1] <;> omega
   omega
 have hH4 := verify_h4_top_low_ge7 G v hMax hΔ w0 w1 y0 y1 y0' hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hy00' hy10' hw0y0 hw1y1 k0 hk0_ge2 Low Top hPart hDisj hTopCard
   f_fixed hLowImg hTopImg hTopEdge
 have hk0_hi : k0 + Δ + 1 ≤ m := by cases u0 <;> cases u1 <;> dsimp only [k0] <;> omega
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hAll hw0y0 hw1y1 k0 (by omega) hk0_hi
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma antimagic_of_r2_case23_ge7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hΔ : 7 ≤ G.degree v)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hs1 : 5 ≤ (G.neighborFinset w1 ∩ G.neighborFinset v).card) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 obtain ⟨hd0_eq, hd1_eq, hcw0, hcw1, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_ge2 : 2 ≤ nw0.card := by
   dsimp only [nw0, N] at hd0_eq ⊢; split_ifs at hd0_eq <;> omega
 have hs0_le_s1 : nw0.card ≤ nw1.card := by
   dsimp only [nw0, nw1, N] at hd0_eq hd1_eq ⊢; split_ifs at hd0_eq hd1_eq <;> omega
 have hnw1_ge5 : 5 ≤ nw1.card := hs1
 have hk_ge7 : 7 ≤ k := by
   change nw0.card + nw1.card + (if G.Adj w0 w1 then 1 else 0) ≤ k at hklb
   split_ifs at hklb <;> omega
 obtain ⟨S0, hS0_sub, hS0_card⟩ := exists_subset_card_eq hs0_ge2
 obtain ⟨y0, y0', hy00', hS0_eq⟩ := card_eq_two.mp hS0_card
 have hy0_mem : y0 ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0'_mem : y0' ∈ nw0 := hS0_sub (by rw [hS0_eq]; simp)
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hy0'N : y0' ∈ N := (mem_inter.mp hy0'_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hw0y0' : G.Adj w0 y0' := adj_of_mem_neighbor (mem_inter.mp hy0'_mem).1
 have hcand1_pos : 0 < ((nw1.erase y0).erase y0').card := by
   have h2 : nw1.card - 1 ≤ (nw1.erase y0).card := by
     by_cases hm : y0 ∈ nw1
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have h3 : (nw1.erase y0).card - 1 ≤ ((nw1.erase y0).erase y0').card := by
     by_cases hm : y0' ∈ nw1.erase y0
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have hnw1_c : 5 ≤ nw1.card := hs1
   omega
 obtain ⟨y1, hy1_c⟩ := card_pos.mp hcand1_pos
 have hy10' : y1 ≠ y0' := ne_of_mem_erase hy1_c
 have hy10 : y1 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1_mem : y1 ∈ nw1 := mem_of_mem_erase (mem_of_mem_erase hy1_c)
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hcand14_pos : 0 < ((nw1.erase y0).erase y1).card := by
   have h2 : nw1.card - 1 ≤ (nw1.erase y0).card := by
     by_cases hm : y0 ∈ nw1
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have h3 : (nw1.erase y0).card - 1 ≤ ((nw1.erase y0).erase y1).card := by
     by_cases hm : y1 ∈ nw1.erase y0
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have hnw1_c : 5 ≤ nw1.card := hs1
   omega
 obtain ⟨y1_4, hy14_c⟩ := card_pos.mp hcand14_pos
 have hy14_1 : y1_4 ≠ y1 := ne_of_mem_erase hy14_c
 have hy14_0 : y1_4 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase hy14_c)
 have hy14_mem : y1_4 ∈ nw1 := mem_of_mem_erase (mem_of_mem_erase hy14_c)
 have hy14N : y1_4 ∈ N := (mem_inter.mp hy14_mem).2
 have hw1y14 : G.Adj w1 y1_4 := adj_of_mem_neighbor (mem_inter.mp hy14_mem).1
 have hrem1_ge3 : 3 ≤ ((nw1.erase y1).erase y1_4).card := by
   rw [card_erase_of_mem (mem_erase.mpr ⟨hy14_1, hy14_mem⟩), card_erase_of_mem hy1_mem]
   have hnw1_c : 5 ≤ nw1.card := hs1
   omega
 obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hrem1_ge3
 obtain ⟨z1, z2, z3, hz12, hz13, hz23, hS3_eq⟩ := card_eq_three.mp hS3_card
 have hz1_mem : z1 ∈ (nw1.erase y1).erase y1_4 := hS3_sub (by rw [hS3_eq]; simp)
 have hz2_mem : z2 ∈ (nw1.erase y1).erase y1_4 := hS3_sub (by rw [hS3_eq]; simp)
 have hz3_mem : z3 ∈ (nw1.erase y1).erase y1_4 := hS3_sub (by rw [hS3_eq]; simp)
 have hz1_14 : z1 ≠ y1_4 := ne_of_mem_erase hz1_mem
 have hz2_14 : z2 ≠ y1_4 := ne_of_mem_erase hz2_mem
 have hz3_14 : z3 ≠ y1_4 := ne_of_mem_erase hz3_mem
 have hz1_y1 : z1 ≠ y1 := ne_of_mem_erase (mem_of_mem_erase hz1_mem)
 have hz2_y1 : z2 ≠ y1 := ne_of_mem_erase (mem_of_mem_erase hz2_mem)
 have hz3_y1 : z3 ≠ y1 := ne_of_mem_erase (mem_of_mem_erase hz3_mem)
 have hz1N : z1 ∈ N := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz1_mem))).2
 have hz2N : z2 ∈ N := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz2_mem))).2
 have hz3N : z3 ∈ N := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz3_mem))).2
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz1_mem))).1
 have hw1z2 : G.Adj w1 z2 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz2_mem))).1
 have hw1z3 : G.Adj w1 z3 := adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz3_mem))).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let etog0 : Sym2 (Fin n) := s(w0, y0')
 let etog1 : Sym2 (Fin n) := s(w1, y1_4)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 let et2 : Sym2 (Fin n) := s(w1, z2)
 let et3 : Sym2 (Fin n) := s(w1, z3)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have hetog0_out : etog0 ∈ outEdges G v := hmem_out hw0v hy0'N hw0y0'
 have hetog1_out : etog1 ∈ outEdges G v := hmem_out hw1v hy14N hw1y14
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have het2_out : et2 ∈ outEdges G v := hmem_out hw1v hz2N hw1z2
 have het3_out : et3 ∈ outEdges G v := hmem_out hw1v hz3N hw1z3
 have hne_0_t : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have hne_w1 : ∀ {a b : Fin n}, a ∈ N → a ≠ b → s(w1, a) ≠ s(w1, b) :=
   fun haN hab h => hab (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ haN)) h)
 have he_ne_e0_tog0 : e0 ≠ etog0 := fun h => hy00' (sym2_pair_eq_right (v := w0) (fun h' => hw0N (h' ▸ hy0N)) h)
 have he_ne_t1_t2 : et1 ≠ et2 := hne_w1 hz1N hz12
 have he_ne_t1_t3 : et1 ≠ et3 := hne_w1 hz1N hz13
 have he_ne_t2_t3 : et2 ≠ et3 := hne_w1 hz2N hz23
 let TopPerm : Finset (Sym2 (Fin n)) := {et1, et2, et3}
 let rest : Finset (Sym2 (Fin n)) :=
   (((outEdges G v).erase e0).erase e1) \ insert etog0 (insert etog1 TopPerm)
 have hIns_sub : insert etog0 (insert etog1 TopPerm) ⊆ ((outEdges G v).erase e0).erase e1 := by
   intro e he; simp only [TopPerm, mem_insert, mem_singleton] at he
   rcases he with rfl | rfl | rfl | rfl | rfl
   · exact mem_erase.mpr ⟨(hne_0_t hy0'N hy1N), mem_erase.mpr ⟨he_ne_e0_tog0.symm, hetog0_out⟩⟩
   · exact mem_erase.mpr ⟨hne_w1 hy14N hy14_1, mem_erase.mpr ⟨(hne_0_t hy0N hy14N).symm, hetog1_out⟩⟩
   · exact mem_erase.mpr ⟨hne_w1 hz1N hz1_y1, mem_erase.mpr ⟨(hne_0_t hy0N hz1N).symm, het1_out⟩⟩
   · exact mem_erase.mpr ⟨hne_w1 hz2N hz2_y1, mem_erase.mpr ⟨(hne_0_t hy0N hz2N).symm, het2_out⟩⟩
   · exact mem_erase.mpr ⟨hne_w1 hz3N hz3_y1, mem_erase.mpr ⟨(hne_0_t hy0N hz3N).symm, het3_out⟩⟩
 have hPartAll : rest ∪ insert etog0 (insert etog1 TopPerm) = ((outEdges G v).erase e0).erase e1 :=
   sdiff_union_of_subset hIns_sub
 have hDisjRT : Disjoint rest (insert etog0 (insert etog1 TopPerm)) := disjoint_sdiff_self_left
 have htog0_not : etog0 ∉ insert etog1 TopPerm := by
   simp [TopPerm, etog0, etog1, et1, et2, et3, hne_0_t hy0'N hy14N, hne_0_t hy0'N hz1N, hne_0_t hy0'N hz2N, hne_0_t hy0'N hz3N]
 have htog1_not : etog1 ∉ TopPerm := by
   simp [TopPerm, etog1, et1, et2, et3, hne_w1 hy14N hz1_14.symm, hne_w1 hy14N hz2_14.symm, hne_w1 hy14N hz3_14.symm]
 have hTP_card : TopPerm.card = 3 := by
   dsimp only [TopPerm]
   rw [card_insert_of_notMem (by simp [he_ne_t1_t2, he_ne_t1_t3]), card_pair he_ne_t2_t3]
 have hrest_card : rest.card = k - 7 := by
   have h1 := card_sdiff_add_card_eq_card hIns_sub
   have he01 : e0 ≠ e1 := hne_0_t hy0N hy1N
   rw [card_insert_of_notMem htog0_not, card_insert_of_notMem htog1_not, hTP_card,
     card_erase_of_mem (mem_erase.mpr ⟨he01.symm, he1_out⟩), card_erase_of_mem he0_out] at h1
   change rest.card + (3 + 1 + 1) = k - 1 - 1 at h1; omega
 have hTP_edge : ∀ e ∈ TopPerm, w1 ∈ e ∧ w0 ∉ e ∧ y1 ∉ e := by
   intro e he; simp only [TopPerm, mem_insert, mem_singleton] at he
   rcases he with rfl | rfl | rfl
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz1N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz1_y1 h2.symm
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz2N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz2_y1 h2.symm
   · refine ⟨Sym2.mem_mk_left _ _, ?_, ?_⟩
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw01 h1
       · exact hw0N (h2 ▸ hz3N)
     · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
       · exact hw1N (h1 ▸ hy1N)
       · exact hz3_y1 h2.symm
 have hR0_card : (rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)).card = nw0.card - 2 := by
   have heq : rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e) =
       (((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0).erase etog0 := by
     ext e
     simp only [mem_filter, rest, TopPerm, mem_sdiff, mem_insert, mem_singleton, mem_erase, outInc]
     constructor
     · rintro ⟨⟨⟨_, hn0, he⟩, hns⟩, hw0_e, hw1_n⟩
       exact ⟨fun h => hns (Or.inl h), hn0, ⟨he, hw0_e⟩, hw1_n⟩
     · rintro ⟨hnt, hn0, ⟨he, hw0_e⟩, hw1_n⟩
       refine ⟨⟨⟨?_, hn0, he⟩, ?_⟩, hw0_e, hw1_n⟩
       · rintro rfl; exact hw1_n (Sym2.mem_mk_left _ _)
       · rintro (rfl | rfl | rfl | rfl | rfl)
         · exact hnt rfl
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
         · exact hw1_n (Sym2.mem_mk_left _ _)
   rw [heq]
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) := by
     refine mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩, ?_⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0N)
   have hetog_in : etog0 ∈ ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     refine mem_erase.mpr ⟨he_ne_e0_tog0.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨hetog0_out, Sym2.mem_mk_left _ _⟩, ?_⟩⟩
     intro h; rcases Sym2.mem_iff.mp h with h1 | h2
     · exact hw01 h1.symm
     · exact hw1N (h2 ▸ hy0'N)
   rw [card_erase_of_mem hetog_in, card_erase_of_mem he0_in, hcw0]
   dsimp only [nw0, N]; omega
 have hR1_card : (rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)).card = nw1.card - 5 := by
   let E1 := (outInc G v w1).filter (fun e => w0 ∉ e)
   let Rem5 : Finset (Sym2 (Fin n)) := {e1, etog1, et1, et2, et3}
   have hRem5_sub : Rem5 ⊆ E1 := by
     intro e he; simp only [Rem5, mem_insert, mem_singleton] at he
     rcases he with rfl | rfl | rfl | rfl | rfl
     · refine mem_filter.mpr ⟨mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left _ _⟩, ?_⟩
       intro h; exact (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hy1N))
     · refine mem_filter.mpr ⟨mem_filter.mpr ⟨hetog1_out, Sym2.mem_mk_left _ _⟩, ?_⟩
       intro h; exact (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hy14N))
     · refine mem_filter.mpr ⟨mem_filter.mpr ⟨het1_out, Sym2.mem_mk_left _ _⟩, ?_⟩
       intro h; exact (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hz1N))
     · refine mem_filter.mpr ⟨mem_filter.mpr ⟨het2_out, Sym2.mem_mk_left _ _⟩, ?_⟩
       intro h; exact (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hz2N))
     · refine mem_filter.mpr ⟨mem_filter.mpr ⟨het3_out, Sym2.mem_mk_left _ _⟩, ?_⟩
       intro h; exact (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1) (fun h2 => hw0N (h2 ▸ hz3N))
   have hRem5_card : Rem5.card = 5 := by
     dsimp only [Rem5]
     rw [card_insert_of_notMem (by simp [e1, etog1, et1, et2, et3, hne_w1 hy1N hy14_1.symm, hne_w1 hy1N hz1_y1.symm, hne_w1 hy1N hz2_y1.symm, hne_w1 hy1N hz3_y1.symm]),
       card_insert_of_notMem (by simp [etog1, et1, et2, et3, hne_w1 hy14N hz1_14.symm, hne_w1 hy14N hz2_14.symm, hne_w1 hy14N hz3_14.symm]),
       card_insert_of_notMem (by simp [he_ne_t1_t2, he_ne_t1_t3]), card_pair he_ne_t2_t3]
   have heq : rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e) = E1 \ Rem5 := by
     ext e
     simp only [mem_filter, rest, TopPerm, E1, Rem5, mem_sdiff, mem_insert, mem_singleton, mem_erase, outInc]
     constructor
     · rintro ⟨⟨⟨hn1, _, he⟩, hns⟩, hw1_e, hw0_n⟩
       refine ⟨⟨⟨he, hw1_e⟩, hw0_n⟩, ?_⟩
       rintro (rfl | rfl | rfl | rfl | rfl)
       · exact hn1 rfl
       · exact hns (Or.inr (Or.inl rfl))
       · exact hns (Or.inr (Or.inr (Or.inl rfl)))
       · exact hns (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
       · exact hns (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
     · rintro ⟨⟨⟨he, hw1_e⟩, hw0_n⟩, hnr⟩
       refine ⟨⟨⟨fun h => hnr (Or.inl h), ?_, he⟩, ?_⟩, hw1_e, hw0_n⟩
       · rintro rfl; exact hw0_n (Sym2.mem_mk_left _ _)
       · rintro (rfl | rfl | rfl | rfl | rfl)
         · exact hw0_n (Sym2.mem_mk_left _ _)
         · exact hnr (Or.inr (Or.inl rfl))
         · exact hnr (Or.inr (Or.inr (Or.inl rfl)))
         · exact hnr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
         · exact hnr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
   rw [heq]
   have hc := card_sdiff_add_card_eq_card hRem5_sub
   rw [hRem5_card] at hc
   have hE1_card : E1.card = nw1.card := hcw1
   omega
 obtain ⟨f_rest, hRestImg, _, _, hDiff3, _, _, _, _⟩ :=
   exists_rest_labelling_w0_w1 w0 w1 hw01 rest
 let f_base : Sym2 (Fin n) → ℕ := fun e =>
   if e = et1 then m - 2 else if e = et2 then m - 1 else if e = et3 then m else f_rest e
 have hBaseRestImg : rest.image f_base = Ico 1 (1 + rest.card) := by
   rw [← hRestImg]; apply image_congr; intro e he
   have hnot := Finset.disjoint_left.mp hDisjRT (mem_coe.mp he)
   dsimp only [f_base]
   rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
     if_neg (fun h => hnot (by simp [TopPerm, h]))]
 have hBaseTPImg : TopPerm.image f_base = Ico (m - 2) (m + 1) := by
   dsimp only [TopPerm]
   rw [image_insert, image_insert, image_singleton]
   have h1 : f_base et1 = m - 2 := if_pos rfl
   have h2 : f_base et2 = m - 1 := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
   have h3 : f_base et3 = m := by
     dsimp only [f_base]; rw [if_neg he_ne_t1_t3.symm, if_neg he_ne_t2_t3.symm, if_pos rfl]
   rw [h1, h2, h3]; ext c; simp only [mem_insert, mem_singleton, mem_Ico]; omega
 have hsum_w0 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e =
     ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e := by
   have heq : (rest ∪ TopPerm).filter (fun e => w0 ∈ e) = rest.filter (fun e => w0 ∈ e) := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => ⟨h.resolve_right (fun ht => (hTP_edge e ht).2.1 hw), hw⟩, fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩⟩
   rw [heq]; apply sum_congr rfl; intro e he
   have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
   dsimp only [f_base]
   rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
     if_neg (fun h => hnot (by simp [TopPerm, h]))]
 have hsum_w1 : ∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e =
     (∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e) + (3 * m - 3) := by
   have heq : (rest ∪ TopPerm).filter (fun e => w1 ∈ e) = rest.filter (fun e => w1 ∈ e) ∪ TopPerm := by
     ext e; simp only [mem_filter, mem_union]
     exact ⟨fun ⟨h, hw⟩ => h.imp (fun hr => ⟨hr, hw⟩) id,
       fun h => h.elim (fun ⟨hr, hw⟩ => ⟨Or.inl hr, hw⟩) (fun ht => ⟨Or.inr ht, (hTP_edge e ht).1⟩)⟩
   rw [heq, sum_union (((hDisjRT.mono_right ((subset_insert _ _).trans (subset_insert _ _)))).mono_left (filter_subset _ _))]
   have h1 : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_base e =
       ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e := by
     apply sum_congr rfl; intro e he
     have hnot := Finset.disjoint_left.mp hDisjRT (mem_filter.mp he).1
     dsimp only [f_base]
     rw [if_neg (fun h => hnot (by simp [TopPerm, h])), if_neg (fun h => hnot (by simp [TopPerm, h])),
       if_neg (fun h => hnot (by simp [TopPerm, h]))]
   have h2 : ∑ e ∈ TopPerm, f_base e = 3 * m - 3 := by
     dsimp only [TopPerm]
     rw [sum_insert (by simp [he_ne_t1_t2, he_ne_t1_t3]), sum_pair he_ne_t2_t3]
     have ha : f_base et1 = m - 2 := if_pos rfl
     have hb : f_base et2 = m - 1 := by dsimp only [f_base]; rw [if_neg he_ne_t1_t2.symm, if_pos rfl]
     have hc : f_base et3 = m := by
       dsimp only [f_base]; rw [if_neg he_ne_t1_t3.symm, if_neg he_ne_t2_t3.symm, if_pos rfl]
     rw [ha, hb, hc]; omega
   rw [h1, h2]
 have hH3_ok :
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e) +
       (m - 3) + Δ + 6 ≤
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e) + (rest.card + 1) := by
   rw [hsum_w0, hsum_w1]
   have hd := hDiff3 (by omega)
   omega
 by_cases hlt0 : (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y0 ∈ e), f_base e) <
     (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w0 ∈ e), f_base e)
 · by_cases hlt1 : (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) <
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e)
   · exact antimagic_of_r2_two_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' y1_4 hw0v hw1v hw01 hw0N hw1N
       hy0N hy1N hy0'N hy14N hy10.symm hy00' hy10' hy14_0 hy14_1 hAll hw0y0 hw1y1 rest TopPerm
       hPartAll hDisjRT htog0_not htog1_not hTP_card hTP_edge f_base hBaseRestImg hBaseTPImg
       true true hlt0 hlt1 hH3_ok
   · exact antimagic_of_r2_two_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' y1_4 hw0v hw1v hw01 hw0N hw1N
       hy0N hy1N hy0'N hy14N hy10.symm hy00' hy10' hy14_0 hy14_1 hAll hw0y0 hw1y1 rest TopPerm
       hPartAll hDisjRT htog0_not htog1_not hTP_card hTP_edge f_base hBaseRestImg hBaseTPImg
       true false hlt0 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hH3_ok
 · by_cases hlt1 : (∑ e ∈ (rest ∪ TopPerm).filter (fun e => y1 ∈ e), f_base e) <
       (∑ e ∈ (rest ∪ TopPerm).filter (fun e => w1 ∈ e), f_base e)
   · exact antimagic_of_r2_two_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' y1_4 hw0v hw1v hw01 hw0N hw1N
       hy0N hy1N hy0'N hy14N hy10.symm hy00' hy10' hy14_0 hy14_1 hAll hw0y0 hw1y1 rest TopPerm
       hPartAll hDisjRT htog0_not htog1_not hTP_card hTP_edge f_base hBaseRestImg hBaseTPImg
       false true (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hlt1 hH3_ok
   · exact antimagic_of_r2_two_toggle_ge7 G v hMax hΔ w0 w1 y0 y1 y0' y1_4 hw0v hw1v hw01 hw0N hw1N
       hy0N hy1N hy0'N hy14N hy10.symm hy00' hy10' hy14_0 hy14_1 hAll hw0y0 hw1y1 rest TopPerm
       hPartAll hDisjRT htog0_not htog1_not hTP_card hTP_edge f_base hBaseRestImg hBaseTPImg
       false false (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
       (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hH3_ok
end R2LargeDelta
section R2Delta56
lemma arith_h4_t1_d56_top {D k0 c s ci cj b sumP : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hk0 : 4 ≤ k0)
   (hc1 : c ≤ D - 2) (hc2 : c ≤ k0 - 1)
   (hs : 2 * s ≤ c * (2 * k0 - 1 - c))
   (hci : ci ≤ k0 + D + 1) (hcj : cj ≤ k0 + D + 1) (hne : ci ≠ cj) (hb : b ≤ k0 + D + 1)
   (hsumP : 2 * sumP = (D + 2) * (2 * k0 + D + 1)) :
   s + (k0 + D + 2) + b < sumP - ci - cj := by
 suffices h : s + (k0 + D + 2) + b + ci + cj < sumP by omega
 have h1 : c ≤ 4 := by omega
 interval_cases D <;> interval_cases c <;> omega
lemma arith_h4_t1_d56_plain {D k0 c s ci cj b sumP : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hk0 : 4 ≤ k0)
   (hc1 : c ≤ D - 1) (hc2 : c ≤ k0 - 1)
   (hs : 2 * s ≤ c * (2 * k0 - 1 - c))
   (hci : ci ≤ k0 + D + 1) (hcj : cj ≤ k0 + D + 1) (hne : ci ≠ cj) (hb : b ≤ k0 + D + 1)
   (hsumP : 2 * sumP = (D + 2) * (2 * k0 + D + 1)) :
   s + b < sumP - ci - cj := by
 suffices h : s + b + ci + cj < sumP by omega
 have h1 : c ≤ 5 := by omega
 interval_cases D <;> interval_cases c <;> omega
lemma arith_h4_t1_d56_y {D k0 c s ci cj ce b sumP : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hk0 : 4 ≤ k0)
   (hc1 : c ≤ D - 2) (hc2 : c ≤ k0 - 1)
   (hs : 2 * s ≤ c * (2 * k0 - 1 - c))
   (hci : ci ≤ k0 + D + 1) (hcj : cj ≤ k0 + D + 1) (hne : ci ≠ cj)
   (hce : ce ≤ k0 + D + 1) (hb : b ≤ k0 + D + 1)
   (hsumP : 2 * sumP = (D + 2) * (2 * k0 + D + 1)) :
   s + ce + b < sumP - ci - cj := by
 suffices h : s + ce + b + ci + cj < sumP by omega
 have h1 : c ≤ 4 := by omega
 interval_cases D <;> interval_cases c <;> omega
lemma verify_h4_t1_d56 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 y0 y1 z1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hz1N : z1 ∈ G.neighborFinset v)
   (hy01 : y0 ≠ y1) (hy0z1 : y0 ≠ z1) (hy1z1 : y1 ≠ z1)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1) (hw1z1 : G.Adj w1 z1)
   (k0 : ℕ) (hk0 : 4 ≤ k0)
   (rest : Finset (Sym2 (Fin n)))
   (hPart : insert s(w1, z1) rest = ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hz1_not : s(w1, z1) ∉ rest)
   (hRestCard : rest.card = k0 - 1)
   (f_fixed : Sym2 (Fin n) → ℕ)
   (hRestImg : rest.image f_fixed = Ico 1 k0)
   (hfz1 : f_fixed s(w1, z1) = k0 + G.degree v + 2) :
   let Δ := G.degree v
   let N := G.neighborFinset v
   let e0 := s(w0, y0)
   let e1 := s(w1, y1)
   let a_base : Fin n → ℕ := fun u => ∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e
   let sumP : ℕ := ∑ r ∈ range (Δ + 2), (k0 + r)
   ∀ (i j : Fin (Δ + 2)), i ≠ j →
     let sv := sumP - (k0 + i.1) - (k0 + j.1)
     a_base w0 + (k0 + i.1) < sv ∧
     (∀ x ∈ N,
       a_base x + (if x = y0 then k0 + i.1 else 0) + (if x = y1 then k0 + j.1 else 0) +
         skip2 k0 Δ i j
           (rankIn N (fun z => a_base z + (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x) < sv) := by
 classical
 let Δ := G.degree v
 let N := G.neighborFinset v
 let e0 := s(w0, y0)
 let e1 := s(w1, y1)
 let et1 := s(w1, z1)
 have hsumP_eq : 2 * (∑ r ∈ range (Δ + 2), (k0 + r)) = (Δ + 2) * (2 * k0 + Δ + 1) := by
   have h := two_mul_sum_range_add (Δ + 2) k0
   have hsub : Δ + 2 - 1 = Δ + 1 := by omega
   rw [hsub] at h; linarith
 have hRestInj : Set.InjOn f_fixed rest :=
   Finset.injOn_of_card_image_eq (by rw [hRestImg, Nat.card_Ico]; omega)
 have hRest_le : ∀ e ∈ rest, f_fixed e ≤ k0 - 1 := by
   intro e he
   have hm : f_fixed e ∈ rest.image f_fixed := mem_image_of_mem _ he
   rw [hRestImg, mem_Ico] at hm; omega
 have he0_out : e0 ∈ outEdges G v := by
   simp only [outEdges, e0, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw0y0, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy0N) rfl
 have he1_out : e1 ∈ outEdges G v := by
   simp only [outEdges, e1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1y1, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hy1N) rfl
 have het1_out : et1 ∈ outEdges G v := by
   simp only [outEdges, et1, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hw1z1, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw1v rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hz1N) rfl
 have hbase_split : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ rest.filter (fun e => u ∈ e), f_fixed e) +
       (if u = w1 ∨ u = z1 then k0 + Δ + 2 else 0) := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 =
       (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hz1_not (mem_filter.mp h).1), hfz1, add_comm]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero]
 have hrest_bd : ∀ u : Fin n,
     let S := rest.filter (fun e => u ∈ e)
     S.card ≤ k0 - 1 ∧
     2 * (∑ e ∈ S, f_fixed e) ≤ S.card * (2 * k0 - 1 - S.card) := by
   intro u
   let S := rest.filter (fun e => u ∈ e)
   have hsub : S ⊆ rest := filter_subset _ _
   have hc : S.card ≤ k0 - 1 := (card_le_card hsub).trans (le_of_eq hRestCard)
   have h2 := two_mul_sum_le_of_injOn S.card S f_fixed (k0 - 1) rfl
     (hRestInj.mono hsub) (fun e he => hRest_le e (hsub he))
   refine ⟨hc, ?_⟩
   have heq : S.card * (S.card - 1) + S.card * (2 * k0 - 1 - S.card) = 2 * S.card * (k0 - 1) := by
     cases hs : S.card with
     | zero => simp
     | succ c' =>
       rw [Nat.add_sub_cancel]
       have h1 : 1 ≤ k0 := by omega
       have h2 : c' + 1 ≤ 2 * k0 - 1 := by omega
       have h3 : 1 ≤ 2 * k0 := by omega
       zify [h1, h2, h3]; ring
   linarith
 have hcard_base : ∀ u : Fin n,
     (rest.filter (fun e => u ∈ e)).card + (if u = w1 ∨ u = z1 then 1 else 0) =
     (((outInc G v u).erase e0).erase e1).card := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 = (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', card_insert_of_notMem (fun h => hz1_not (mem_filter.mp h).1)]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero]
 have hcard_w0 : (rest.filter (fun e => w0 ∈ e)).card ≤ Δ - 1 := by
   have h1 := hcard_base w0
   have hnot : ¬(w0 = w1 ∨ w0 = z1) := fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))
   rw [if_neg hnot, add_zero] at h1
   have he0_in : e0 ∈ outInc G v w0 := mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩
   have hc1 : (((outInc G v w0).erase e0).erase e1).card ≤ ((outInc G v w0).erase e0).card :=
     card_le_card (erase_subset _ _)
   have hc2 : ((outInc G v w0).erase e0).card = G.degree w0 - 1 := by
     rw [card_erase_of_mem he0_in, outInc_card_nonneighbor G v hw0v hw0N]
   have hdeg := hMax w0; omega
 have hcard_w1 : (rest.filter (fun e => w1 ∈ e)).card ≤ Δ - 2 := by
   have h1 := hcard_base w1
   rw [if_pos (Or.inl rfl)] at h1
   have he1_in : e1 ∈ outInc G v w1 := mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left _ _⟩
   have he0_not : e0 ∉ outInc G v w1 := by
     intro h; rcases Sym2.mem_iff.mp (mem_filter.mp h).2 with h2 | h2
     · exact hw01 h2.symm
     · exact hw1N (h2 ▸ hy0N)
   rw [erase_eq_of_notMem he0_not, card_erase_of_mem he1_in,
     outInc_card_nonneighbor G v hw1v hw1N] at h1
   have hdeg := hMax w1; omega
 have hcard_x : ∀ x ∈ N,
     (rest.filter (fun e => x ∈ e)).card + (if x = z1 then 1 else 0) +
     (if x = y0 then 1 else 0) + (if x = y1 then 1 else 0) ≤ Δ - 1 := by
   intro x hx
   have h1 := hcard_base x
   have hx_ne_w1 : x ≠ w1 := fun h => hw1N (h ▸ hx)
   have hcond : (x = w1 ∨ x = z1) ↔ x = z1 := ⟨fun h => h.resolve_left hx_ne_w1, Or.inr⟩
   simp only [hcond] at h1
   have hinc := outInc_card_neighbor G v hx
   have hdeg := hMax x
   have hc_e0 : ((outInc G v x).erase e0).card + (if x = y0 then 1 else 0) = (outInc G v x).card := by
     by_cases hxy0 : x = y0
     · subst hxy0; rw [if_pos rfl]
       exact card_erase_add_one (mem_filter.mpr ⟨he0_out, Sym2.mem_mk_right _ _⟩)
     · rw [if_neg hxy0, add_zero, erase_eq_of_notMem]
       intro h; rcases Sym2.mem_iff.mp (mem_filter.mp h).2 with h2 | h2
       · exact hw0N (h2 ▸ hx)
       · exact hxy0 h2
   have hc_e1 : (((outInc G v x).erase e0).erase e1).card + (if x = y1 then 1 else 0) =
       ((outInc G v x).erase e0).card := by
     by_cases hxy1 : x = y1
     · subst hxy1; rw [if_pos rfl]
       have he10 : e1 ≠ e0 := by
         intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h2, _⟩ | ⟨h2, _⟩
         · exact hw01 h2.symm
         · exact hw1N (h2 ▸ hy0N)
       exact card_erase_add_one (mem_erase.mpr ⟨he10, mem_filter.mpr ⟨he1_out, Sym2.mem_mk_right _ _⟩⟩)
     · rw [if_neg hxy1, add_zero, erase_eq_of_notMem]
       intro h; rcases Sym2.mem_iff.mp (mem_filter.mp (mem_of_mem_erase h)).2 with h2 | h2
       · exact hw1N (h2 ▸ hx)
       · exact hxy1 h2
   omega
 dsimp only
 intro i j hij
 have hi_le : k0 + i.1 ≤ k0 + Δ + 1 := by have := i.2; omega
 have hj_le : k0 + j.1 ≤ k0 + Δ + 1 := by have := j.2; omega
 have hne : k0 + i.1 ≠ k0 + j.1 := fun h => hij (Fin.ext (by omega))
 refine ⟨?_, ?_⟩
 · rw [hbase_split w0, if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))), add_zero]
   obtain ⟨hc2, hs⟩ := hrest_bd w0
   exact arith_h4_t1_d56_plain hD1 hD2 hk0 hcard_w0 hc2 hs hi_le hj_le hne hi_le hsumP_eq
 · intro x hx
   have hsk_le : skip2 k0 Δ i j
       (rankIn N (fun z => (∑ e ∈ ((outInc G v z).erase e0).erase e1, f_fixed e) +
         (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x) ≤ k0 + Δ + 1 := by
     have hr : rankIn N (fun z => (∑ e ∈ ((outInc G v z).erase e0).erase e1, f_fixed e) +
         (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) x < Δ := by
       have := rankIn_lt N (fun z => (∑ e ∈ ((outInc G v z).erase e0).erase e1, f_fixed e) +
         (if z = y0 then k0 + i.1 else 0) + (if z = y1 then k0 + j.1 else 0)) hx
       rw [G.card_neighborFinset_eq_degree v] at this; exact this
     obtain ⟨z, hz, _, _, hval⟩ := skip2_eq_add_exists k0 Δ i j hij hr
     rw [hval]; omega
   rw [hbase_split x]
   have hx_ne_w1 : x ≠ w1 := fun h => hw1N (h ▸ hx)
   have hcx := hcard_x x hx
   obtain ⟨hc2, hs⟩ := hrest_bd x
   by_cases hxy0 : x = y0
   · subst hxy0
     rw [if_neg (fun h => h.elim hx_ne_w1 hy0z1), add_zero, if_pos rfl, if_neg hy01, add_zero]
     rw [if_neg hy0z1, if_pos rfl, if_neg hy01] at hcx
     exact arith_h4_t1_d56_y hD1 hD2 hk0 (by omega) hc2 hs hi_le hj_le hne hi_le hsk_le hsumP_eq
   · by_cases hxy1 : x = y1
     · subst hxy1
       rw [if_neg (fun h => h.elim hx_ne_w1 hy1z1), add_zero, if_neg hxy0, add_zero, if_pos rfl]
       rw [if_neg hy1z1, if_neg hxy0, if_pos rfl] at hcx
       exact arith_h4_t1_d56_y hD1 hD2 hk0 (by omega) hc2 hs hi_le hj_le hne hj_le hsk_le hsumP_eq
     · rw [if_neg hxy0, if_neg hxy1, add_zero, add_zero]
       rw [if_neg hxy0, if_neg hxy1] at hcx
       by_cases hxz1 : x = z1
       · subst hxz1
         rw [if_pos (Or.inr rfl)]
         rw [if_pos rfl] at hcx
         exact arith_h4_t1_d56_top hD1 hD2 hk0 (by omega) hc2 hs hi_le hj_le hne hsk_le hsumP_eq
       · rw [if_neg (fun h => h.elim hx_ne_w1 hxz1), add_zero]
         rw [if_neg hxz1] at hcx
         exact arith_h4_t1_d56_plain hD1 hD2 hk0 (by omega) hc2 hs hi_le hj_le hne hsk_le hsumP_eq
lemma antimagic_of_r2_d6_spec4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hD : G.degree v = 6)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hadj01 : G.Adj w0 w1)
   (hs0 : (G.neighborFinset w0 ∩ G.neighborFinset v).card = 3)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 3)
   (hDisj01 : Disjoint (G.neighborFinset w0 ∩ G.neighborFinset v) (G.neighborFinset w1 ∩ G.neighborFinset v))
   (hk_le : (outEdges G v).card ≤ 8) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hNcard : N.card = 6 := by rw [G.card_neighborFinset_eq_degree v, hD]
 obtain ⟨_, _, hcw0, hcw1, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hUnion01 : nw0 ∪ nw1 = N :=
   eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
     (by rw [card_union_of_disjoint hDisj01, hNcard]; omega)
 let S1 := (outInc G v w0).filter (fun e => w1 ∉ e)
 let S2 := (outInc G v w1).filter (fun e => w0 ∉ e)
 let S3 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
 let S4 := (outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hadj01, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 have hS1_card : S1.card = 3 := by rw [hcw0]; exact hs0
 have hS2_card : S2.card = 3 := by rw [hcw1]; exact hs1
 have hS3_card : S3.card = 1 := card_singleton _
 have h12 : Disjoint S1 S2 := by
   rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp (mem_filter.mp h1).1).2
 have h13 : Disjoint S1 S3 := by
   rw [Finset.disjoint_left]; intro e h1 h3; rw [mem_singleton.mp h3] at h1; exact (mem_filter.mp h1).2 (Sym2.mem_mk_right _ _)
 have h14 : Disjoint S1 S4 := by
   rw [Finset.disjoint_left]; intro e h1 h4; exact (mem_filter.mp h4).2.1 (mem_filter.mp (mem_filter.mp h1).1).2
 have h23 : Disjoint S2 S3 := by
   rw [Finset.disjoint_left]; intro e h2 h3; rw [mem_singleton.mp h3] at h2; exact (mem_filter.mp h2).2 (Sym2.mem_mk_left _ _)
 have h24 : Disjoint S2 S4 := by
   rw [Finset.disjoint_left]; intro e h2 h4; exact (mem_filter.mp h4).2.2 (mem_filter.mp (mem_filter.mp h2).1).2
 have h34 : Disjoint S3 S4 := by
   rw [Finset.disjoint_left]; intro e h3 h4; rw [mem_singleton.mp h3] at h4; exact (mem_filter.mp h4).2.1 (Sym2.mem_mk_left _ _)
 have hUnion : S1 ∪ S2 ∪ S3 ∪ S4 = outEdges G v := by
   ext e; simp only [mem_union, S1, S2, S3, S4, mem_filter, mem_singleton, outInc]
   constructor
   · rintro (((⟨⟨he, _⟩, _⟩ | ⟨⟨he, _⟩, _⟩) | rfl) | ⟨he, _, _⟩) <;> assumption
   · intro he
     by_cases h0 : w0 ∈ e
     · by_cases h1 : w1 ∈ e
       · left; right
         rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp h1 with h | h
         · exact absurd h.symm hw01
         · rw [h]
       · left; left; left; exact ⟨⟨he, h0⟩, h1⟩
     · by_cases h1 : w1 ∈ e
       · left; left; right; exact ⟨⟨he, h1⟩, h0⟩
       · right; exact ⟨he, h0, h1⟩
 have hOutCard : (outEdges G v).card = 7 + S4.card := by
   have hc := card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩)
   rw [hUnion, card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
     card_union_of_disjoint h12, hS1_card, hS2_card, hS3_card] at hc
   omega
 have hS4_le1 : S4.card ≤ 1 := by omega
 obtain ⟨f_out, hi1, hi2, hi3, hi4, hiU, _⟩ :=
   exists_quad_consecutive_labelling S1 S2 S3 S4 7 h12 h13 h14 h23 h24 h34
 let b : ℕ → ℕ := fun j => j + 1
 have hRange : ((outEdges G v).image f_out) ∪ ((range 6).image b) = Icc 1 G.edgeFinset.card := by
   rw [← hUnion, hiU, hS1_card, hS2_card, hS3_card, edgeFinset_card_eq_out_add_deg G v, hD, hOutCard]
   ext c; simp only [mem_union, mem_Ico, mem_image, mem_range, mem_Icc, b]
   constructor
   · rintro (⟨h1, h2⟩ | ⟨j, hj, rfl⟩) <;> omega
   · rintro ⟨h1, h2⟩
     by_cases hc : c ≤ 6
     · right; exact ⟨c - 1, by omega, by omega⟩
     · left; omega
 rw [← hD] at hRange
 obtain ⟨l, hBij, hvSum, hxSum, hwSum⟩ := exists_star_sorted_labelling G v f_out b hRange
 have hsv_val : vSum G l v = 21 := by
   rw [hvSum, hD]; decide
 have hf3_val : f_out s(w0, w1) = 13 := by
   have hm : f_out s(w0, w1) ∈ S3.image f_out := mem_image_of_mem _ (mem_singleton_self _)
   rw [hi3, hS1_card, hS2_card, hS3_card, mem_Ico] at hm; omega
 have hsum1 : ∑ e ∈ S1, f_out e = 24 := by
   have h := two_mul_sum_of_image_Ico S1 f_out 7 hi1; rw [hS1_card] at h; omega
 have hsum2 : ∑ e ∈ S2, f_out e = 33 := by
   have h := two_mul_sum_of_image_Ico S2 f_out (7 + S1.card) hi2; rw [hS1_card, hS2_card] at h; omega
 have hsw0_val : vSum G l w0 = 37 := by
   rw [hwSum w0 hw0v hw0N]; unfold outSum
   have heq : outInc G v w0 = insert s(w0, w1) S1 := by
     ext e; simp only [outInc, S1, mem_insert, mem_filter]
     constructor
     · intro ⟨he, h0⟩
       by_cases h1 : w1 ∈ e
       · left; rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp h1 with h | h
         · exact absurd h.symm hw01
         · rw [h]
       · right; exact ⟨⟨he, h0⟩, h1⟩
     · rintro (rfl | ⟨⟨he, h0⟩, _⟩)
       · exact ⟨he01_out, Sym2.mem_mk_left _ _⟩
       · exact ⟨he, h0⟩
   rw [heq, sum_insert (show s(w0, w1) ∉ S1 from fun h => (mem_filter.mp h).2 (Sym2.mem_mk_right _ _)), hf3_val, hsum1]
 have hsw1_val : vSum G l w1 = 46 := by
   rw [hwSum w1 hw1v hw1N]; unfold outSum
   have heq : outInc G v w1 = insert s(w0, w1) S2 := by
     ext e; simp only [outInc, S2, mem_insert, mem_filter]
     constructor
     · intro ⟨he, h1⟩
       by_cases h0 : w0 ∈ e
       · left; rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp h1 with h | h
         · exact absurd h.symm hw01
         · rw [h]
       · right; exact ⟨⟨he, h1⟩, h0⟩
     · rintro (rfl | ⟨⟨he, h1⟩, _⟩)
       · exact ⟨he01_out, Sym2.mem_mk_right _ _⟩
       · exact ⟨he, h1⟩
   rw [heq, sum_insert (show s(w0, w1) ∉ S2 from fun h => (mem_filter.mp h).2 (Sym2.mem_mk_left _ _)), hf3_val, hsum2]
 have ha_dichot : ∀ x ∈ N,
     (7 ≤ outSum G v f_out x ∧ outSum G v f_out x ≤ 12) ∨
     ((S4.filter (fun e => x ∈ e)).card = 1 ∧ 21 ≤ outSum G v f_out x ∧ outSum G v f_out x ≤ 26) := by
   intro x hx
   have hsplit : outInc G v x = (S1 ∪ S2).filter (fun e => x ∈ e) ∪ S4.filter (fun e => x ∈ e) := by
     unfold outInc; rw [← hUnion]; ext e
     simp only [mem_filter, mem_union, S3, mem_singleton]
     constructor
     · rintro ⟨(((h | h) | rfl) | h), hxe⟩
       · exact Or.inl ⟨Or.inl h, hxe⟩
       · exact Or.inl ⟨Or.inr h, hxe⟩
       · exfalso; rcases Sym2.mem_iff.mp hxe with rfl | rfl
         · exact hw0N hx
         · exact hw1N hx
       · exact Or.inr ⟨h, hxe⟩
     · rintro (⟨h | h, hxe⟩ | ⟨h, hxe⟩)
       · exact ⟨Or.inl (Or.inl (Or.inl h)), hxe⟩
       · exact ⟨Or.inl (Or.inl (Or.inr h)), hxe⟩
       · exact ⟨Or.inr h, hxe⟩
   have hdisj12_4 : Disjoint ((S1 ∪ S2).filter (fun e => x ∈ e)) (S4.filter (fun e => x ∈ e)) :=
     (disjoint_union_left.mpr ⟨h14, h24⟩).mono (filter_subset _ _) (filter_subset _ _)
   have hex12 : ∃ e12, (S1 ∪ S2).filter (fun e => x ∈ e) = {e12} ∧ 7 ≤ f_out e12 ∧ f_out e12 ≤ 12 := by
     have hx01 : x ∈ nw0 ∪ nw1 := hUnion01.symm ▸ hx
     rcases mem_union.mp hx01 with hx0 | hx1
     · have hnot1 : x ∉ nw1 := Finset.disjoint_left.mp hDisj01 hx0
       refine ⟨s(w0, x), ?_, ?_⟩
       · ext e; simp only [mem_filter, mem_union, mem_singleton, S1, S2, outInc, outEdges, mem_sdiff,
           mem_edgeFinset, mem_incidenceFinset_iff]
         constructor
         · rintro ⟨⟨⟨⟨he, _⟩, h0⟩, _⟩ | ⟨⟨⟨he, _⟩, h1⟩, _⟩, hxe⟩
           · rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
             rcases Sym2.mem_iff.mp hxe with h | h
             · exact absurd h (fun h' => hw0N (h' ▸ hx))
             · rw [h]
           · rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
             rcases Sym2.mem_iff.mp hxe with h | h
             · exact absurd h (fun h' => hw1N (h' ▸ hx))
             · rw [← h] at he; exact absurd (mem_inter.mpr ⟨mem_neighbor_of_adj (adj_of_mem_edgeSet he), hx⟩) hnot1
         · rintro rfl
           refine ⟨Or.inl ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor (mem_inter.mp hx0).1), ?_⟩,
             Sym2.mem_mk_left _ _⟩, ?_⟩, Sym2.mem_mk_right _ _⟩
           · rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
             · exact hw0v rfl
             · exact G.ne_of_adj (adj_of_mem_neighbor hx) rfl
           · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
             · exact hw01 h1.symm
             · exact hw1N (h2 ▸ hx)
       · have hm : s(w0, x) ∈ S1 := by
           simp only [S1, mem_filter, outInc, outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
           refine ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor (mem_inter.mp hx0).1), ?_⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
           · rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
             · exact hw0v rfl
             · exact G.ne_of_adj (adj_of_mem_neighbor hx) rfl
           · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
             · exact hw01 h1.symm
             · exact hw1N (h2 ▸ hx)
         have hmf := mem_image_of_mem f_out hm; rw [hi1, hS1_card, mem_Ico] at hmf; omega
     · have hnot0 : x ∉ nw0 := Finset.disjoint_right.mp hDisj01 hx1
       refine ⟨s(w1, x), ?_, ?_⟩
       · ext e; simp only [mem_filter, mem_union, mem_singleton, S1, S2, outInc, outEdges, mem_sdiff,
           mem_edgeFinset, mem_incidenceFinset_iff]
         constructor
         · rintro ⟨⟨⟨⟨he, _⟩, h0⟩, _⟩ | ⟨⟨⟨he, _⟩, h1⟩, _⟩, hxe⟩
           · rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
             rcases Sym2.mem_iff.mp hxe with h | h
             · exact absurd h (fun h' => hw0N (h' ▸ hx))
             · rw [← h] at he; exact absurd (mem_inter.mpr ⟨mem_neighbor_of_adj (adj_of_mem_edgeSet he), hx⟩) hnot0
           · rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
             rcases Sym2.mem_iff.mp hxe with h | h
             · exact absurd h (fun h' => hw1N (h' ▸ hx))
             · rw [h]
         · rintro rfl
           refine ⟨Or.inr ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor (mem_inter.mp hx1).1), ?_⟩,
             Sym2.mem_mk_left _ _⟩, ?_⟩, Sym2.mem_mk_right _ _⟩
           · rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
             · exact hw1v rfl
             · exact G.ne_of_adj (adj_of_mem_neighbor hx) rfl
           · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
             · exact hw01 h1
             · exact hw0N (h2 ▸ hx)
       · have hm : s(w1, x) ∈ S2 := by
           simp only [S2, mem_filter, outInc, outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
           refine ⟨⟨⟨mem_edgeSet_of_adj (adj_of_mem_neighbor (mem_inter.mp hx1).1), ?_⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
           · rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
             · exact hw1v rfl
             · exact G.ne_of_adj (adj_of_mem_neighbor hx) rfl
           · intro h; rcases Sym2.mem_iff.mp h with h1 | h2
             · exact hw01 h1
             · exact hw0N (h2 ▸ hx)
         have hmf := mem_image_of_mem f_out hm; rw [hi2, hS1_card, hS2_card, mem_Ico] at hmf; omega
   obtain ⟨e12, he12_eq, hlo, hhi⟩ := hex12
   unfold outSum; rw [hsplit, sum_union hdisj12_4, he12_eq, sum_singleton]
   have hc4 : (S4.filter (fun e => x ∈ e)).card ≤ 1 := (card_le_card (filter_subset _ _)).trans hS4_le1
   by_cases h0 : (S4.filter (fun e => x ∈ e)).card = 0
   · rw [card_eq_zero.mp h0, sum_empty, add_zero]; left; omega
   · have h1 : (S4.filter (fun e => x ∈ e)).card = 1 := by omega
     obtain ⟨e4, he4_eq⟩ := card_eq_one.mp h1
     have hm4 : e4 ∈ S4 := (mem_filter.mp (by rw [he4_eq]; simp : e4 ∈ S4.filter _)).1
     have hmf := mem_image_of_mem f_out hm4
     rw [hi4, hS1_card, hS2_card, hS3_card, mem_Ico] at hmf
     have hsum4 : ∑ e ∈ S4.filter (fun e => x ∈ e), f_out e = f_out e4 := by rw [he4_eq, sum_singleton]
     rw [hsum4]; right; exact ⟨h1, ⟨by omega, by omega⟩⟩
 have hne_all : ∀ x ∈ N, vSum G l x ≠ vSum G l v ∧ vSum G l x ≠ vSum G l w0 ∧ vSum G l x ≠ vSum G l w1 := by
   intro x hx
   have hr : rankIn N (outSum G v f_out) x < 6 := lt_of_lt_of_eq (rankIn_lt N _ hx) hNcard
   dsimp only [N] at hr
   rcases ha_dichot x hx with ⟨hlo, hhi⟩ | ⟨_, hlo, hhi⟩
   · rw [hxSum x hx, hsv_val, hsw0_val, hsw1_val]; change outSum G v f_out x + b (rankIn (G.neighborFinset v) (outSum G v f_out) x) ≠ _ ∧ _
     dsimp only [b]; omega
   · rw [hxSum x hx, hsv_val, hsw0_val, hsw1_val]; change outSum G v f_out x + b (rankIn (G.neighborFinset v) (outSum G v f_out) x) ≠ _ ∧ _
     dsimp only [b]; omega
 refine antimagic_of_dec G l hBij ?_
 intro u z huz
 rcases hAll u with rfl | rfl | rfl | huN <;> rcases hAll z with rfl | rfl | rfl | hzN
 · exact absurd rfl huz
 · omega
 · omega
 · exact (hne_all z hzN).1.symm
 · omega
 · exact absurd rfl huz
 · omega
 · exact (hne_all z hzN).2.1.symm
 · omega
 · omega
 · exact absurd rfl huz
 · exact (hne_all z hzN).2.2.symm
 · exact (hne_all u huN).1
 · exact (hne_all u huN).2.1
 · exact (hne_all u huN).2.2
 · rw [hxSum u huN, hxSum z hzN]
   exact star_sorted_neighbor_ne N _ b (fun j₁ j₂ h1 _ => by dsimp only [b]; omega) huN hzN huz
lemma arith_two_mul_sum_Ico_1 {c s : ℕ} (h : 2 * s = 2 * c * 1 + c * (c - 1)) :
   2 * s = c * (c + 1) := by
 cases c with
 | zero => simp at h ⊢; exact h
 | succ c' => simp only [Nat.add_sub_cancel] at h; linarith
lemma arith_two_mul_sum_Ico_add {a c s : ℕ} (h : 2 * s = 2 * c * (a + 1) + c * (c - 1)) :
   2 * s = c * (2 * a + 1 + c) := by
 cases c with
 | zero => simp at h ⊢; exact h
 | succ c' => simp only [Nat.add_sub_cancel] at h; linarith
lemma arith_two_mul_sum_le_sub {c hi s : ℕ} (hc : c ≤ hi)
   (h : 2 * s + c * (c - 1) ≤ 2 * c * hi) :
   2 * s ≤ c * (2 * hi + 1 - c) := by
 cases c with
 | zero => simp at h ⊢; exact h
 | succ c' =>
   rw [Nat.add_sub_cancel] at h
   have heq : (c' + 1) * c' + (c' + 1) * (2 * hi + 1 - (c' + 1)) = 2 * (c' + 1) * hi := by
     have h1 : c' + 1 ≤ 2 * hi + 1 := by omega
     zify [h1]; ring
   linarith
lemma arith_d56_h3 {r0 r1 k0 s0 s1 : ℕ} (hr1 : 1 ≤ r1) (h01 : r0 ≤ r1 + 1)
   (hk0 : r0 + r1 + 1 ≤ k0)
   (hs0 : 2 * s0 = r0 * (r0 + 1)) (hs1 : 2 * s1 = r1 * (2 * k0 - 1 - r1)) :
   s0 ≤ s1 := by
 have h1 : 1 ≤ 2 * k0 := by omega
 have h2 : r1 ≤ 2 * k0 - 1 := by omega
 zify [h1, h2] at hr1 h01 hk0 hs0 hs1 ⊢
 nlinarith
lemma arith_d56_e01_zero_h2 {D r0 r1 q c0 cm s0 sm s1 : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hr0_lo : 2 ≤ r0) (hr0_hi : r0 ≤ D - 1)
   (hr1_lo : 1 ≤ r1) (hr1_hi : r1 ≤ D - 2) (h01 : r0 ≤ r1 + 1)
   (hq_hi : 2 * (r0 + r1 + q + 3) ≤ (r0 + 1) * (r0 + 2))
   (hc0 : c0 ≤ 1) (hcm : cm ≤ q) (hc_sum : c0 + cm ≤ D - 2)
   (hs0 : s0 ≤ c0 * r0) (hsm : 2 * sm ≤ cm * (2 * (r0 + q) + 1 - cm))
   (hs1 : 2 * s1 = r1 * (2 * (r0 + q) + 1 + r1)) :
   s0 + sm ≤ s1 := by
 have hr0_b : r0 ≤ 5 := by omega
 have hr1_b : r1 ≤ 4 := by omega
 have hcm_b : cm ≤ 4 := by omega
 interval_cases D <;> interval_cases r0 <;> interval_cases r1 <;>
   interval_cases c0 <;> interval_cases cm <;> omega
lemma arith_d56_e01_zero_h1 {D r0 r1 q : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hr0_lo : 2 ≤ r0) (hr0_hi : r0 ≤ D - 1)
   (hr1_lo : 1 ≤ r1) (hr1_hi : r1 ≤ D - 2) (h01 : r0 ≤ r1 + 1)
   (hov : D < (r0 + 1) + (r1 + 2)) :
   r0 * (r0 + 1) < 2 * (2 * (r0 + r1 + q + 1) - r1) := by
 interval_cases D <;> interval_cases r0 <;> interval_cases r1 <;> omega
lemma arith_d56_e01_one_h2 {D r0 r1 q c0 cm s0 sm s1 : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hr0_lo : 1 ≤ r0) (hr0_hi : r0 ≤ D - 2)
   (hr1_lo : 1 ≤ r1) (hr1_hi : r1 ≤ D - 2) (h01 : r0 ≤ r1 + 1)
   (hq_hi : 2 * (r0 + r1 + q + 4) ≤ (r0 + 2) * (r0 + 3))
   (hc0 : c0 ≤ 1) (hcm : cm ≤ q) (hc_sum : c0 + cm ≤ D - 2)
   (hcm_spec : (D = 6 ∧ r0 = 2 ∧ r1 = 1 ∧ q = 3) → cm ≤ 2)
   (hs0 : s0 ≤ c0 * r0) (hsm : 2 * sm ≤ cm * (2 * (r0 + q) + 1 - cm))
   (hs1 : 2 * s1 = r1 * (2 * (r0 + q + 1) + 1 + r1)) :
   s0 + sm ≤ (r0 + q + 1) + s1 := by
 have hr0_b : r0 ≤ 4 := by omega
 have hr1_b : r1 ≤ 4 := by omega
 have hcm_b : cm ≤ 4 := by omega
 interval_cases D <;> interval_cases r0 <;> interval_cases r1 <;>
   interval_cases c0 <;> interval_cases cm <;> omega
lemma arith_d56_e01_one_h1 {D r0 r1 q : ℕ}
   (hD1 : 5 ≤ D) (hD2 : D ≤ 6) (hr0_lo : 2 ≤ r0) (hr0_hi : r0 ≤ D - 2)
   (hr1_lo : 1 ≤ r1) (hr1_hi : r1 ≤ D - 2) (h01 : r0 ≤ r1 + 1)
   (hnot550 : ¬(D = 6 ∧ r0 = 4 ∧ r1 = 3 ∧ q = 0)) :
   r0 * (r0 + 1) + 2 * (r0 + q + 1) < 2 * (2 * (r0 + r1 + q + 2) - r1) := by
 interval_cases D <;> interval_cases r0 <;> interval_cases r1 <;> omega
lemma antimagic_of_r2_d56_e01_zero_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 y0 y1 z1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hz1N : z1 ∈ G.neighborFinset v)
   (hy10 : y1 ≠ y0) (hz10 : z1 ≠ y0) (hy1z1 : y1 ≠ z1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1) (hw1z1 : G.Adj w1 z1)
   (rest R0 Rmid R1 : Finset (Sym2 (Fin n)))
   (hPart : insert s(w1, z1) rest = ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hz1_not : s(w1, z1) ∉ rest)
   (hrest_card : rest.card = (outEdges G v).card - 3)
   (h0m : Disjoint R0 Rmid) (h01 : Disjoint R0 R1) (hm1 : Disjoint Rmid R1)
   (hU : R0 ∪ Rmid ∪ R1 = rest)
   (hR0_eq : R0 = rest.filter (fun e => w0 ∈ e))
   (hR1_eq : R1 = rest.filter (fun e => w1 ∈ e))
   (hR0_lo : 2 ≤ R0.card) (hR0_hi : R0.card ≤ G.degree v - 1)
   (hR1_lo : 1 ≤ R1.card) (hR1_hi : R1.card ≤ G.degree v - 2)
   (h01_le : R0.card ≤ R1.card + 1)
   (hq_hi : 2 * (R0.card + R1.card + Rmid.card + 3) ≤ (R0.card + 1) * (R0.card + 2))
   (hy0_ov : G.degree v < (R0.card + 1) + (R1.card + 2) → s(w1, y0) ∈ R1)
   (hy1_no_R1 : ∀ e ∈ R1, y1 ∉ e)
   (hc_sum : (R0.filter (fun e => y1 ∈ e)).card + (Rmid.filter (fun e => y1 ∈ e)).card ≤ G.degree v - 2) :
   Antimagic G := by
 classical
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 have hRcard_sum : R0.card + Rmid.card + R1.card = rest.card := by
   rw [← hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨h01, hm1⟩), card_union_of_disjoint h0m]
 have hk_ge6 : 6 ≤ k := by omega
 let k0 := k - 2
 have hk0_lb : R0.card + R1.card + 1 ≤ k0 := by omega
 have hk0_eq : 2 * (R0.card + Rmid.card) + 1 + R1.card = 2 * k0 - 1 - R1.card := by omega
 obtain ⟨f_rest, hi0, him, hi1, _, hiU, hRestInj⟩ :=
   exists_quad_consecutive_labelling R0 Rmid R1 ∅ 1 h0m h01 (disjoint_empty_right _) hm1 (disjoint_empty_right _) (disjoint_empty_right _)
 rw [union_empty, hU] at hiU hRestInj
 let f_fixed : Sym2 (Fin n) → ℕ := fun e => if e = et1 then m else f_rest e
 have hRestImg : rest.image f_fixed = Ico 1 k0 := by
   have hc : rest.image f_fixed = rest.image f_rest := image_congr (fun e he => by
     dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact mem_coe.mp he))])
   rw [hc, hiU, card_empty]; congr 1; omega
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + Δ + 2) (m + 1) := by
   rw [← hPart, image_insert, hRestImg]; dsimp only [f_fixed]; rw [if_pos rfl]
   ext c; simp only [mem_insert, mem_union, mem_Ico]; dsimp only [k0]; omega
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e) + (if u = w1 ∨ u = z1 then m else 0) := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 = (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   have hcongr : ∑ e ∈ rest.filter (fun e => u ∈ e), f_fixed e = ∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e :=
     sum_congr rfl (fun e he => by dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact (mem_filter.mp he).1))])
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hz1_not (mem_filter.mp h).1), hcongr]
     dsimp only [f_fixed]; rw [if_pos rfl, add_comm]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero, hcongr]
 have hsum_R0 : 2 * (∑ e ∈ R0, f_rest e) = R0.card * (R0.card + 1) :=
   arith_two_mul_sum_Ico_1 (two_mul_sum_of_image_Ico R0 f_rest 1 hi0)
 have hsum_R1 : 2 * (∑ e ∈ R1, f_rest e) = R1.card * (2 * (R0.card + Rmid.card) + 1 + R1.card) := by
   have h := two_mul_sum_of_image_Ico R1 f_rest (1 + R0.card + Rmid.card) hi1
   have h1 : 1 + R0.card + Rmid.card = R0.card + Rmid.card + 1 := by omega
   rw [h1] at h; exact arith_two_mul_sum_Ico_add h
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + Δ + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, ← hR0_eq, ← hR1_eq,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))), add_zero, if_pos (Or.inl rfl)]
   have hle : ∑ e ∈ R0, f_rest e ≤ ∑ e ∈ R1, f_rest e := by
     have hs1' : 2 * (∑ e ∈ R1, f_rest e) = R1.card * (2 * k0 - 1 - R1.card) := by
       rw [hsum_R1, hk0_eq]
     exact arith_d56_h3 hR1_lo h01_le hk0_lb hsum_R0 hs1'
   omega
 have hH1 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, ← hR0_eq,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy0N)) hz10.symm), add_zero, add_zero]
   by_cases hov : G.degree v < (R0.card + 1) + (R1.card + 2)
   · have he_in : s(w1, y0) ∈ R1 := hy0_ov hov
     have hge_f : 1 + R0.card + Rmid.card ≤ f_rest s(w1, y0) := by
       have hm := mem_image_of_mem f_rest he_in; rw [hi1, mem_Ico] at hm; exact hm.1
     have hmem_rest : s(w1, y0) ∈ rest := by rw [← hU]; exact mem_union_right _ he_in
     have hay0_ge : f_rest s(w1, y0) ≤ ∑ e ∈ rest.filter (fun e => y0 ∈ e), f_rest e :=
       single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmem_rest, Sym2.mem_mk_right _ _⟩)
     have hlt := arith_d56_e01_zero_h1 (r0 := R0.card) (r1 := R1.card) (q := Rmid.card) hD1 hD2
       hR0_lo hR0_hi hR1_lo hR1_hi h01_le hov
     omega
   · have hr0_eq : R0.card = 2 := by omega
     rw [hr0_eq] at hsum_R0; omega
 have hH2 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1, ← hR1_eq, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy1N)) hy1z1), add_zero]
   have hr_lt : r.1 < Δ + 2 := r.2
   have hfilt_y1 : rest.filter (fun e => y1 ∈ e) =
       R0.filter (fun e => y1 ∈ e) ∪ Rmid.filter (fun e => y1 ∈ e) := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union]
     constructor
     · rintro ⟨(h | h) | h, hy1e⟩
       · exact Or.inl ⟨h, hy1e⟩
       · exact Or.inr ⟨h, hy1e⟩
       · exact absurd hy1e (hy1_no_R1 e h)
     · rintro (⟨h, hy1e⟩ | ⟨h, hy1e⟩)
       · exact ⟨Or.inl (Or.inl h), hy1e⟩
       · exact ⟨Or.inl (Or.inr h), hy1e⟩
   have hdisj_y1 : Disjoint (R0.filter (fun e => y1 ∈ e)) (Rmid.filter (fun e => y1 ∈ e)) :=
     h0m.mono (filter_subset _ _) (filter_subset _ _)
   rw [hfilt_y1, sum_union hdisj_y1]
   have hc0 : (R0.filter (fun e => y1 ∈ e)).card ≤ 1 :=
     card_outInc_inter_inc_le_one w0 y1 (fun h => hw0N (h ▸ hy1N)) R0 (fun e he => by rw [hR0_eq] at he; exact (mem_filter.mp he).2)
   have hcm : (Rmid.filter (fun e => y1 ∈ e)).card ≤ Rmid.card := card_le_card (filter_subset _ _)
   have hs0_bd : ∑ e ∈ R0.filter (fun e => y1 ∈ e), f_rest e ≤ (R0.filter (fun e => y1 ∈ e)).card * R0.card := by
     calc _ ≤ ∑ _e ∈ R0.filter (fun e => y1 ∈ e), R0.card := sum_le_sum (fun e he => by
           have hm := mem_image_of_mem f_rest (mem_filter.mp he).1; rw [hi0, mem_Ico] at hm; omega)
       _ = _ := by simp
   have hsm_bd : 2 * (∑ e ∈ Rmid.filter (fun e => y1 ∈ e), f_rest e) ≤
       (Rmid.filter (fun e => y1 ∈ e)).card * (2 * (R0.card + Rmid.card) + 1 - (Rmid.filter (fun e => y1 ∈ e)).card) := by
     let Sm := Rmid.filter (fun e => y1 ∈ e)
     have hsub : Sm ⊆ rest := (filter_subset _ _).trans (by rw [← hU]; exact subset_union_right.trans subset_union_left)
     have h2 := two_mul_sum_le_of_injOn Sm.card Sm f_rest (R0.card + Rmid.card) rfl (hRestInj.mono hsub) (fun e he => by
       have hm := mem_image_of_mem f_rest (mem_filter.mp he).1; rw [him, mem_Ico] at hm; omega)
     exact arith_two_mul_sum_le_sub (by omega) h2
   have hle := arith_d56_e01_zero_h2 hD1 hD2 hR0_lo hR0_hi hR1_lo hR1_hi h01_le hq_hi hc0 hcm hc_sum hs0_bd hsm_bd hsum_R1
   omega
 have hH4 := verify_h4_t1_d56 G v hMax hD1 hD2 w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy10.symm hz10.symm hy1z1 hw0y0 hw1y1 hw1z1 k0 (by omega)
   rest hPart hz1_not (by omega) f_fixed hRestImg (by dsimp only [f_fixed]; rw [if_pos rfl]; omega)
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy10.symm hAll hw0y0 hw1y1 k0 (by omega) (by omega)
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma antimagic_of_r2_d56_e01_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hnot01 : ¬ G.Adj w0 w1)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hk_le : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1)) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
 obtain ⟨hd0_eq, hd1_eq, hcw0, hcw1, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_eq : nw0.card = G.degree w0 := by dsimp only [nw0, N] at hd0_eq ⊢; rw [if_neg hnot01] at hd0_eq; omega
 have hs1_eq : nw1.card = G.degree w1 := by dsimp only [nw1, N] at hd1_eq ⊢; rw [if_neg hnot01] at hd1_eq; omega
 have hs0_ge3 : 3 ≤ nw0.card := by omega
 have hs1_ge3 : 3 ≤ nw1.card := by omega
 have hs0_le_s1 : nw0.card ≤ nw1.card := by omega
 have hs0_le_D : nw0.card ≤ G.degree v := by have := hMax w0; omega
 have hs1_le_D : nw1.card ≤ G.degree v := by have := hMax w1; omega
 have hk_lb : nw0.card + nw1.card ≤ (outEdges G v).card := by
   change nw0.card + nw1.card + (if G.Adj w0 w1 then 1 else 0) ≤ (outEdges G v).card at hklb
   rw [if_neg hnot01] at hklb; omega
 have hy0_ex : ∃ y0 ∈ nw0, G.degree v < nw0.card + nw1.card → y0 ∈ nw1 := by
   by_cases hov : G.degree v < nw0.card + nw1.card
   · have hne : (nw0 ∩ nw1).Nonempty := by
       have hu := card_union_add_card_inter nw0 nw1
       have hsub : (nw0 ∪ nw1).card ≤ N.card := card_le_card (union_subset inter_subset_right inter_subset_right)
       rw [hNcard] at hsub; exact card_pos.mp (by omega)
     obtain ⟨y0, hy0⟩ := hne
     exact ⟨y0, (mem_inter.mp hy0).1, fun _ => (mem_inter.mp hy0).2⟩
   · obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < nw0.card)
     exact ⟨y0, hy0, fun h => absurd h hov⟩
 obtain ⟨y0, hy0_mem, hy0_ov⟩ := hy0_ex
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hrem1_ge2 : 2 ≤ (nw1.erase y0).card := by
   by_cases hm : y0 ∈ nw1
   · rw [card_erase_of_mem hm]; omega
   · rw [erase_eq_of_notMem hm]; omega
 obtain ⟨S2, hS2_sub, hS2_card⟩ := exists_subset_card_eq hrem1_ge2
 obtain ⟨y1, z1, hy1z1, hS2_eq⟩ := card_eq_two.mp hS2_card
 have hy1_er : y1 ∈ nw1.erase y0 := hS2_sub (by rw [hS2_eq]; simp)
 have hz1_er : z1 ∈ nw1.erase y0 := hS2_sub (by rw [hS2_eq]; simp)
 have hy10 : y1 ≠ y0 := ne_of_mem_erase hy1_er
 have hz10 : z1 ≠ y0 := ne_of_mem_erase hz1_er
 have hy1_mem : y1 ∈ nw1 := mem_of_mem_erase hy1_er
 have hz1_mem : z1 ∈ nw1 := mem_of_mem_erase hz1_er
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hz1N : z1 ∈ N := (mem_inter.mp hz1_mem).2
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp hz1_mem).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have hne_01 : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have hne_w1 : ∀ {a b : Fin n}, a ∈ N → a ≠ b → s(w1, a) ≠ s(w1, b) :=
   fun haN hab h => hab (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ haN)) h)
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1).erase et1
 have het1_in : et1 ∈ ((outEdges G v).erase e0).erase e1 :=
   mem_erase.mpr ⟨hne_w1 hz1N hy1z1.symm, mem_erase.mpr ⟨(hne_01 hy0N hz1N).symm, het1_out⟩⟩
 have hPart : insert et1 rest = ((outEdges G v).erase e0).erase e1 := insert_erase het1_in
 have hz1_not : et1 ∉ rest := notMem_erase _ _
 have hrest_card : rest.card = (outEdges G v).card - 3 := by
   dsimp only [rest]
   rw [card_erase_of_mem het1_in,
     card_erase_of_mem (mem_erase.mpr ⟨(hne_01 hy0N hy1N).symm, he1_out⟩),
     card_erase_of_mem he0_out]; omega
 let R0 := rest.filter (fun e => w0 ∈ e)
 let Rmid := rest.filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 let R1 := rest.filter (fun e => w1 ∈ e)
 have hno01 : ∀ e ∈ outEdges G v, ¬(w0 ∈ e ∧ w1 ∈ e) := by
   intro e he ⟨h0, h1⟩
   rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
   rcases Sym2.mem_iff.mp h1 with h | h
   · exact hw01 h.symm
   · rw [← h] at he; exact hnot01 (adj_of_mem_edgeSet (mem_edgeFinset.mp (mem_sdiff.mp he).1))
 have h0m : Disjoint R0 Rmid := by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
 have h01 : Disjoint R0 R1 := by
   rw [Finset.disjoint_left]; intro e h1 h2
   exact hno01 e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp h1).1))) ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
 have hm1 : Disjoint Rmid R1 := by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
 have hU : R0 ∪ Rmid ∪ R1 = rest := by
   ext e; simp only [mem_union, R0, Rmid, R1, mem_filter]
   constructor
   · rintro ((⟨h, _⟩ | ⟨h, _, _⟩) | ⟨h, _⟩) <;> exact h
   · intro h
     by_cases h0 : w0 ∈ e
     · exact Or.inl (Or.inl ⟨h, h0⟩)
     · by_cases h1 : w1 ∈ e
       · exact Or.inr ⟨h, h1⟩
       · exact Or.inl (Or.inr ⟨h, h0, h1⟩)
 have hR0_card : R0.card = nw0.card - 1 := by
   have heq : R0 = ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     ext e; simp only [R0, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨_, _, hn0, he⟩, h0⟩; exact ⟨hn0, ⟨he, h0⟩, fun h1 => hno01 e he ⟨h0, h1⟩⟩
     · rintro ⟨hn0, ⟨he, h0⟩, hw1n⟩
       refine ⟨⟨?_, ?_, hn0, he⟩, h0⟩
       · rintro rfl; exact hw1n (Sym2.mem_mk_left _ _)
       · rintro rfl; exact hw1n (Sym2.mem_mk_left _ _)
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩,
       fun h => hno01 e0 he0_out ⟨Sym2.mem_mk_left _ _, h⟩⟩
   rw [heq, card_erase_of_mem he0_in, hcw0]
 have hR1_card : R1.card = nw1.card - 2 := by
   have heq : R1 = (((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1).erase et1 := by
     ext e; simp only [R1, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨hnt, hn1, _, he⟩, h1⟩; exact ⟨hnt, hn1, ⟨he, h1⟩, fun h0 => hno01 e he ⟨h0, h1⟩⟩
     · rintro ⟨hnt, hn1, ⟨he, h1⟩, hw0n⟩
       refine ⟨⟨hnt, hn1, ?_, he⟩, h1⟩
       rintro rfl; exact hw0n (Sym2.mem_mk_left _ _)
   have he1_in : e1 ∈ (outInc G v w1).filter (fun e => w0 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left _ _⟩,
       fun h => hno01 e1 he1_out ⟨h, Sym2.mem_mk_left _ _⟩⟩
   have het1_in' : et1 ∈ ((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1 :=
     mem_erase.mpr ⟨hne_w1 hz1N hy1z1.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨het1_out, Sym2.mem_mk_left _ _⟩,
       fun h => hno01 et1 het1_out ⟨h, Sym2.mem_mk_left _ _⟩⟩⟩
   rw [heq, card_erase_of_mem het1_in', card_erase_of_mem he1_in, hcw1]; dsimp only [nw1, N]; omega
 have hRcard_sum : R0.card + Rmid.card + R1.card = rest.card := by
   rw [← hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨h01, hm1⟩), card_union_of_disjoint h0m]
 have hq_hi : 2 * (R0.card + R1.card + Rmid.card + 3) ≤ (R0.card + 1) * (R0.card + 2) := by
   have hd : G.degree w0 = R0.card + 1 := by omega
   have hkeq : (outEdges G v).card = R0.card + R1.card + Rmid.card + 3 := by omega
   rw [hd, hkeq] at hk_le; exact hk_le
 have hy1_no_R1 : ∀ e ∈ R1, y1 ∉ e := by
   intro e he hy1e
   have h1 := (mem_filter.mp he).2
   have hne : e ≠ e1 := ne_of_mem_erase (mem_of_mem_erase (mem_filter.mp he).1)
   rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
   rcases Sym2.mem_iff.mp hy1e with h' | h'
   · exact hw1N (h' ▸ hy1N)
   · exact hne (by rw [← h'])
 have hc_sum : (R0.filter (fun e => y1 ∈ e)).card + (Rmid.filter (fun e => y1 ∈ e)).card ≤ G.degree v - 2 := by
   have hdisj_y1 : Disjoint (R0.filter (fun e => y1 ∈ e)) (Rmid.filter (fun e => y1 ∈ e)) :=
     h0m.mono (filter_subset _ _) (filter_subset _ _)
   have hsub : R0.filter (fun e => y1 ∈ e) ∪ Rmid.filter (fun e => y1 ∈ e) ⊆ (outInc G v y1).erase e1 := by
     intro e he
     have hr : e ∈ rest ∧ y1 ∈ e := by
       rcases mem_union.mp he with h | h
       · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
       · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
     exact mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hr.1),
       mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr.1)), hr.2⟩⟩
   have hc := card_le_card hsub
   rw [card_union_of_disjoint hdisj_y1] at hc
   have he1_in_y1 : e1 ∈ outInc G v y1 := mem_filter.mpr ⟨he1_out, Sym2.mem_mk_right _ _⟩
   rw [card_erase_of_mem he1_in_y1, outInc_card_neighbor G v hy1N] at hc
   have hdeg := hMax y1; omega
 have hy0_R1 : G.degree v < (R0.card + 1) + (R1.card + 2) → s(w1, y0) ∈ R1 := by
   intro hov
   have hy0_w1 : y0 ∈ nw1 := hy0_ov (by omega)
   exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_w1 hy0N hz10.symm, mem_erase.mpr ⟨hne_w1 hy0N hy10.symm,
     mem_erase.mpr ⟨(hne_01 hy0N hy0N).symm, hmem_out hw1v hy0N (adj_of_mem_neighbor (mem_inter.mp hy0_w1).1)⟩⟩⟩,
     Sym2.mem_mk_left _ _⟩
 exact antimagic_of_r2_d56_e01_zero_core G v hMax hD1 hD2 w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy10 hz10 hy1z1 hAll hw0y0 hw1y1 hw1z1 rest R0 Rmid R1 hPart hz1_not hrest_card
   h0m h01 hm1 hU rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) hq_hi hy0_R1 hy1_no_R1 hc_sum
lemma antimagic_of_r2_d6_spec23 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hD : G.degree v = 6)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hadj01 : G.Adj w0 w1)
   (hs0 : (G.neighborFinset w0 ∩ G.neighborFinset v).card = 3)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 3)
   (hDisj01 : Disjoint (G.neighborFinset w0 ∩ G.neighborFinset v) (G.neighborFinset w1 ∩ G.neighborFinset v))
   (hk_lo : 9 ≤ (outEdges G v).card) (hk_hi : (outEdges G v).card ≤ 10) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hm_eq : m = k + 6 := by change G.edgeFinset.card = k + 6; rw [edgeFinset_card_eq_out_add_deg G v, hD]
 have hnw0_c : nw0.card = 3 := hs0
 have hnw1_c : nw1.card = 3 := hs1
 obtain ⟨_, _, hcw0, hcw1, _⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 let EN := (outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hadj01, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 obtain ⟨f_EN, hEN_inj, hEN_img⟩ := exists_consecutive_labelling EN 4
 have hEN_card : EN.card = k - 7 := by
   let E0 := (outInc G v w0).filter (fun e => w1 ∉ e)
   let E1 := (outInc G v w1).filter (fun e => w0 ∉ e)
   let E01 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
   have hd01 : Disjoint E0 E1 := by rw [Finset.disjoint_left]; intro e h0 h1; exact (mem_filter.mp h1).2 (mem_filter.mp (mem_filter.mp h0).1).2
   have hd0_01 : Disjoint E0 E01 := by rw [Finset.disjoint_left]; intro e h0 h; rw [mem_singleton.mp h] at h0; exact (mem_filter.mp h0).2 (Sym2.mem_mk_right _ _)
   have hd1_01 : Disjoint E1 E01 := by rw [Finset.disjoint_left]; intro e h1 h; rw [mem_singleton.mp h] at h1; exact (mem_filter.mp h1).2 (Sym2.mem_mk_left _ _)
   have hd_EN : Disjoint (E0 ∪ E1 ∪ E01) EN := by
     rw [Finset.disjoint_left]; intro e h hN
     simp only [mem_union, E0, E1, E01, mem_filter, mem_singleton, outInc] at h
     rcases h with (⟨⟨_, h0⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) | rfl
     · exact (mem_filter.mp hN).2.1 h0
     · exact (mem_filter.mp hN).2.2 h1
     · exact (mem_filter.mp hN).2.1 (Sym2.mem_mk_left _ _)
   have hU : E0 ∪ E1 ∪ E01 ∪ EN = outEdges G v := by
     ext e; simp only [mem_union, E0, E1, E01, EN, mem_filter, mem_singleton, outInc]
     constructor
     · rintro (((⟨⟨he, _⟩, _⟩ | ⟨⟨he, _⟩, _⟩) | rfl) | ⟨he, _, _⟩) <;> assumption
     · intro he
       by_cases h0 : w0 ∈ e
       · by_cases h1 : w1 ∈ e
         · left; right; rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
           rcases Sym2.mem_iff.mp h1 with h | h
           · exact absurd h.symm hw01
           · rw [h]
         · left; left; left; exact ⟨⟨he, h0⟩, h1⟩
       · by_cases h1 : w1 ∈ e
         · left; left; right; exact ⟨⟨he, h1⟩, h0⟩
         · right; exact ⟨he, h0, h1⟩
   have hc := card_union_of_disjoint hd_EN
   rw [hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd0_01, hd1_01⟩),
     card_union_of_disjoint hd01, hcw0, hcw1, card_singleton] at hc
   dsimp only [k, nw0, nw1, N] at hc hs0 hs1 ⊢; omega
 have hmax_mem : 3 + EN.card ∈ EN.image f_EN := by rw [hEN_img, mem_Ico]; omega
 obtain ⟨emax, hemax_in, hemax_val⟩ := mem_image.mp hmax_mem
 have hy1_ex : ∃ y1 ∈ nw1, y1 ∉ emax := by
   have hsub : nw1.filter (fun x => x ∈ emax) ⊆ emax.toFinset := by
     intro x hx; exact Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
   have hcard_in : (nw1.filter (fun x => x ∈ emax)).card ≤ 2 := by
     have h2 : emax.toFinset.card ≤ 2 := by
       induction emax using Sym2.ind with
       | _ a b =>
         have : (s(a, b) : Sym2 (Fin n)).toFinset ⊆ {a, b} := by intro z hz; simp [Sym2.mem_toFinset] at hz ⊢; exact hz
         exact (card_le_card this).trans card_le_two
     exact (card_le_card hsub).trans h2
   have hpos : 0 < (nw1.filter (fun x => x ∉ emax)).card := by
     have hu := card_union_of_disjoint (show Disjoint (nw1.filter (fun x => x ∈ emax)) (nw1.filter (fun x => x ∉ emax)) by
       rw [Finset.disjoint_left]; intro z h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)
     have heq : nw1.filter (fun x => x ∈ emax) ∪ nw1.filter (fun x => x ∉ emax) = nw1 := by
       ext z; simp only [mem_union, mem_filter]
       exact ⟨fun h => h.elim And.left And.left, fun hz => by by_cases h : z ∈ emax <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩]⟩
     rw [heq] at hu; omega
   obtain ⟨y1, hy1⟩ := card_pos.mp hpos
   exact ⟨y1, (mem_filter.mp hy1).1, (mem_filter.mp hy1).2⟩
 obtain ⟨y1, hy1_mem, hy1_not_emax⟩ := hy1_ex
 obtain ⟨z1, hz1_er⟩ := card_pos.mp (by rw [card_erase_of_mem hy1_mem]; omega : 0 < (nw1.erase y1).card)
 have hz1_y1 : z1 ≠ y1 := ne_of_mem_erase hz1_er
 have hz1_mem : z1 ∈ nw1 := mem_of_mem_erase hz1_er
 obtain ⟨y0, hy0_mem⟩ := card_pos.mp (by omega : 0 < nw0.card)
 have hy0_not1 : y0 ∉ nw1 := Finset.disjoint_left.mp hDisj01 hy0_mem
 have hy1_not0 : y1 ∉ nw0 := Finset.disjoint_right.mp hDisj01 hy1_mem
 have hy01 : y0 ≠ y1 := fun h => hy0_not1 (h ▸ hy1_mem)
 have hy0z1 : y0 ≠ z1 := fun h => hy0_not1 (h ▸ hz1_mem)
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hz1N : z1 ∈ N := (mem_inter.mp hz1_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp hz1_mem).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have hne_01 : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have hne_w1 : ∀ {a b : Fin n}, a ∈ N → a ≠ b → s(w1, a) ≠ s(w1, b) :=
   fun haN hab h => hab (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ haN)) h)
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1).erase et1
 have het1_in : et1 ∈ ((outEdges G v).erase e0).erase e1 :=
   mem_erase.mpr ⟨hne_w1 hz1N hz1_y1, mem_erase.mpr ⟨(hne_01 hy0N hz1N).symm, het1_out⟩⟩
 have hPart : insert et1 rest = ((outEdges G v).erase e0).erase e1 := insert_erase het1_in
 have hz1_not : et1 ∉ rest := notMem_erase _ _
 have hrest_card : rest.card = k - 3 := by
   dsimp only [rest]
   rw [card_erase_of_mem het1_in,
     card_erase_of_mem (mem_erase.mpr ⟨(hne_01 hy0N hy1N).symm, he1_out⟩),
     card_erase_of_mem he0_out]
   dsimp only [k]; omega
 let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
 let R01 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
 let R1 := rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)
 have hR0_card : R0.card = 2 := by
   have heq : R0 = ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     ext e; simp only [R0, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨_, _, hn0, he⟩, h0, h1⟩; exact ⟨hn0, ⟨he, h0⟩, h1⟩
     · rintro ⟨hn0, ⟨he, h0⟩, h1⟩
       refine ⟨⟨?_, ?_, hn0, he⟩, h0, h1⟩
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1.symm) (fun h2 => hw1N (h2 ▸ hy0N))⟩
   rw [heq, card_erase_of_mem he0_in, hcw0]; omega
 have hR1_card : R1.card = 1 := by
   have heq : R1 = (((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1).erase et1 := by
     ext e; simp only [R1, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨hnt, hn1, _, he⟩, h1, h0⟩; exact ⟨hnt, hn1, ⟨he, h1⟩, h0⟩
     · rintro ⟨hnt, hn1, ⟨he, h1⟩, h0⟩
       refine ⟨⟨hnt, hn1, ?_, he⟩, h1, h0⟩
       rintro rfl; exact h0 (Sym2.mem_mk_left _ _)
   have he1_in : e1 ∈ (outInc G v w1).filter (fun e => w0 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hy1N))⟩
   have het1_in' : et1 ∈ ((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1 :=
     mem_erase.mpr ⟨hne_w1 hz1N hz1_y1, mem_filter.mpr ⟨mem_filter.mpr ⟨het1_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))⟩⟩
   rw [heq, card_erase_of_mem het1_in', card_erase_of_mem he1_in, hcw1]; omega
 have hEN_eq : EN = rest.filter (fun e => w0 ∉ e ∧ w1 ∉ e) := by
   ext e; simp only [EN, rest, mem_filter, mem_erase]
   constructor
   · intro ⟨he, h0, h1⟩
     refine ⟨⟨?_, ?_, ?_, he⟩, h0, h1⟩
     · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
     · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
     · rintro rfl; exact h0 (Sym2.mem_mk_left _ _)
   · rintro ⟨⟨_, _, _, he⟩, h0, h1⟩; exact ⟨he, h0, h1⟩
 have hU : R0 ∪ R01 ∪ EN ∪ R1 = rest := by
   ext e; simp only [mem_union, R0, R01, EN, R1, mem_filter, mem_singleton]
   constructor
   · rintro (((⟨h, _, _⟩ | rfl) | ⟨he, h0, h1⟩) | ⟨h, _, _⟩)
     · exact h
     · refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, he01_out⟩⟩⟩
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
         · exact hw01 h1
         · exact hw0N (h1 ▸ hz1N)
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
         · exact hw01 h1
         · exact hw0N (h1 ▸ hy1N)
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
         · exact hw1N (h2 ▸ hy0N)
         · exact hw0N (h1 ▸ hy0N)
     · have hmem : e ∈ EN := mem_filter.mpr ⟨he, h0, h1⟩
       rw [hEN_eq] at hmem; exact (mem_filter.mp hmem).1
     · exact h
   · intro hr
     by_cases h0 : w0 ∈ e
     · by_cases h1 : w1 ∈ e
       · left; left; right
         rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp h1 with h | h
         · exact absurd h.symm hw01
         · rw [h]
       · left; left; left; exact ⟨hr, h0, h1⟩
     · by_cases h1 : w1 ∈ e
       · right; exact ⟨hr, h1, h0⟩
       · left; right; exact ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr)), h0, h1⟩
 obtain ⟨f0, _, hf0_img⟩ := exists_consecutive_labelling R0 1
 obtain ⟨f1, _, hf1_img⟩ := exists_consecutive_labelling R1 (4 + EN.card)
 let f_rest : Sym2 (Fin n) → ℕ := fun e =>
   if e ∈ R0 then f0 e else if e = s(w0, w1) then 3 else if e ∈ EN then f_EN e else f1 e
 let k0 := k - 2
 let f_fixed : Sym2 (Fin n) → ℕ := fun e => if e = et1 then m else f_rest e
 have hR0_img : R0.image f_rest = Ico 1 3 := by
   have hc : R0.image f_rest = R0.image f0 := image_congr (fun e he => by dsimp only [f_rest]; rw [if_pos (mem_coe.mp he)])
   rw [hc, hf0_img, hR0_card]
 have hR01_img : R01.image f_rest = {3} := by
   dsimp only [R01]; rw [image_singleton]
   have hn0 : s(w0, w1) ∉ R0 := fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_right _ _)
   dsimp only [f_rest]; rw [if_neg hn0, if_pos rfl]
 have hEN_img' : EN.image f_rest = Ico 4 (4 + EN.card) := by
   have hc : EN.image f_rest = EN.image f_EN := image_congr (fun e he => by
     have hm := mem_coe.mp he
     have hn0 : e ∉ R0 := fun h => (mem_filter.mp hm).2.1 (mem_filter.mp h).2.1
     have hn01 : e ≠ s(w0, w1) := fun h => (mem_filter.mp hm).2.1 (h ▸ Sym2.mem_mk_left _ _)
     dsimp only [f_rest]; rw [if_neg hn0, if_neg hn01, if_pos hm])
   rw [hc, hEN_img]
 have hR1_img : R1.image f_rest = {4 + EN.card} := by
   have hc : R1.image f_rest = R1.image f1 := image_congr (fun e he => by
     have hm := mem_coe.mp he
     have hn0 : e ∉ R0 := fun h => (mem_filter.mp hm).2.2 (mem_filter.mp h).2.1
     have hn01 : e ≠ s(w0, w1) := fun h => (mem_filter.mp hm).2.2 (h ▸ Sym2.mem_mk_left _ _)
     have hnE : e ∉ EN := fun h => (mem_filter.mp h).2.2 (mem_filter.mp hm).2.1
     dsimp only [f_rest]; rw [if_neg hn0, if_neg hn01, if_neg hnE])
   rw [hc, hf1_img, hR1_card]; ext c; simp only [mem_Ico, mem_singleton]; omega
 have hRestImg : rest.image f_fixed = Ico 1 k0 := by
   have hc : rest.image f_fixed = rest.image f_rest := image_congr (fun e he => by
     dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact mem_coe.mp he))])
   rw [hc, ← hU, image_union, image_union, image_union, hR0_img, hR01_img, hEN_img', hR1_img]
   ext c; simp only [mem_union, mem_Ico, mem_singleton]; dsimp only [k0]; omega
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + 6 + 2) (m + 1) := by
   rw [← hPart, image_insert, hRestImg]; dsimp only [f_fixed]; rw [if_pos rfl]
   ext c; simp only [mem_insert, mem_union, mem_Ico]; dsimp only [k0]; omega
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e) + (if u = w1 ∨ u = z1 then m else 0) := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 = (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   have hcongr : ∑ e ∈ rest.filter (fun e => u ∈ e), f_fixed e = ∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e :=
     sum_congr rfl (fun e he => by dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact (mem_filter.mp he).1))])
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hz1_not (mem_filter.mp h).1), hcongr]
     dsimp only [f_fixed]; rw [if_pos rfl, add_comm]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero, hcongr]
 have hsum_w0 : ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e = 6 := by
   have heq : rest.filter (fun e => w0 ∈ e) = insert s(w0, w1) R0 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, R0, R01, EN, R1, mem_singleton]
     constructor
     · rintro ⟨(((h | rfl) | h) | h), h0⟩
       · exact Or.inr h
       · exact Or.inl rfl
       · exact absurd h0 h.2.1
       · exact absurd h0 h.2.2
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inl (Or.inr rfl)), Sym2.mem_mk_left _ _⟩
       · exact ⟨Or.inl (Or.inl (Or.inl h)), h.2.1⟩
   rw [heq, sum_insert (fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_right _ _))]
   have h3 : f_rest s(w0, w1) = 3 := by
     have hm := mem_image_of_mem f_rest (mem_singleton_self s(w0, w1)); rw [hR01_img, mem_singleton] at hm; exact hm
   have h12 := two_mul_sum_of_image_Ico R0 f_rest 1 (by rw [hR0_img, hR0_card])
   rw [hR0_card] at h12; omega
 have hsum_w1 : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e = 7 + EN.card := by
   have heq : rest.filter (fun e => w1 ∈ e) = insert s(w0, w1) R1 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, R0, R01, EN, R1, mem_singleton]
     constructor
     · rintro ⟨(((h | rfl) | h) | h), h1⟩
       · exact absurd h1 h.2.2
       · exact Or.inl rfl
       · exact absurd h1 h.2.2
       · exact Or.inr h
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inl (Or.inr rfl)), Sym2.mem_mk_right _ _⟩
       · exact ⟨Or.inr h, h.2.1⟩
   rw [heq, sum_insert (fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_left _ _))]
   have h3 : f_rest s(w0, w1) = 3 := by
     have hm := mem_image_of_mem f_rest (mem_singleton_self s(w0, w1)); rw [hR01_img, mem_singleton] at hm; exact hm
   obtain ⟨er1, her1⟩ := card_eq_one.mp hR1_card
   have h4 : ∑ e ∈ R1, f_rest e = 4 + EN.card := by
     rw [her1, sum_singleton]
     have hm : f_rest er1 ∈ R1.image f_rest := mem_image_of_mem _ (by rw [her1]; simp)
     rw [hR1_img, mem_singleton] at hm; exact hm
   omega
 have hH1 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, hsum_w0,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy0N)) hy0z1), add_zero, add_zero]
   dsimp only [k0]; omega
 have hH2 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1, hsum_w1, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy1N)) hz1_y1.symm), add_zero]
   have hr_lt : r.1 < 8 := by have := r.2; omega
   have hsub : rest.filter (fun e => y1 ∈ e) ⊆ EN.erase emax := by
     intro e he
     have hr := (mem_filter.mp he).1
     have hy1e := (mem_filter.mp he).2
     have hne_max : e ≠ emax := fun h => hy1_not_emax (h ▸ hy1e)
     refine mem_erase.mpr ⟨hne_max, mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr)), ?_, ?_⟩⟩
     · intro h0
       rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
       rcases Sym2.mem_iff.mp hy1e with h | h
       · exact hw0N (h ▸ hy1N)
       · rw [← h] at hr
         exact hy1_not0 (mem_inter.mpr ⟨mem_neighbor_of_adj (adj_of_mem_edgeSet
           (mem_edgeFinset.mp (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr)))).1)), hy1N⟩)
     · intro h1
       rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
       rcases Sym2.mem_iff.mp hy1e with h | h
       · exact hw1N (h ▸ hy1N)
       · rw [← h] at hr; exact ne_of_mem_erase (mem_of_mem_erase hr) rfl
   have hsum_le : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e ≤ ∑ e ∈ EN.erase emax, f_rest e :=
     sum_le_sum_of_subset hsub
   have hsum_EN : 2 * (∑ e ∈ EN, f_rest e) = EN.card * (7 + EN.card) := by
     have h := two_mul_sum_of_image_Ico EN f_rest 4 hEN_img'
     have h2 := arith_two_mul_sum_Ico_add (a := 3) h
     omega
   have hfer_max : f_rest emax = 3 + EN.card := by
     have hn0 : emax ∉ R0 := fun h => (mem_filter.mp hemax_in).2.1 (mem_filter.mp h).2.1
     have hn01 : emax ≠ s(w0, w1) := fun h => (mem_filter.mp hemax_in).2.1 (h ▸ Sym2.mem_mk_left _ _)
     dsimp only [f_rest]; rw [if_neg hn0, if_neg hn01, if_pos hemax_in, hemax_val]
   have hsplit_EN : ∑ e ∈ EN.erase emax, f_rest e + f_rest emax = ∑ e ∈ EN, f_rest e :=
     sum_erase_add EN f_rest hemax_in
   have hEN_bd : EN.card = 2 ∨ EN.card = 3 := by omega
   rcases hEN_bd with h2 | h3
   · rw [h2] at hsum_EN hfer_max; omega
   · rw [h3] at hsum_EN hfer_max; omega
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + G.degree v + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, hsum_w0, hsum_w1,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))), add_zero, if_pos (Or.inl rfl)]
   omega
 have hH4 := verify_h4_t1_d56 G v hMax (by omega) (by omega) w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy01 hy0z1 hz1_y1.symm hw0y0 hw1y1 hw1z1 k0 (by omega)
   rest hPart hz1_not (by omega) f_fixed hRestImg (by dsimp only [f_fixed]; rw [if_pos rfl]; omega)
 rw [← hD] at hFixImg
 dsimp only [m] at hFixImg
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hAll hw0y0 hw1y1 k0 (by omega) (by omega)
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma antimagic_of_r2_d6_550 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) (hD : G.degree v = 6)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hadj01 : G.Adj w0 w1)
   (hs0 : (G.neighborFinset w0 ∩ G.neighborFinset v).card = 5)
   (hs1 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 5)
   (hk_eq : (outEdges G v).card = 11) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hNcard : N.card = 6 := by rw [G.card_neighborFinset_eq_degree v, hD]
 have hm_eq : G.edgeFinset.card = 17 := by rw [edgeFinset_card_eq_out_add_deg G v, hD, hk_eq]
 have hnw0_c : nw0.card = 5 := hs0
 have hnw1_c : nw1.card = 5 := hs1
 obtain ⟨_, _, hcw0, hcw1, _⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 obtain ⟨S2, hS2_sub, hS2_card⟩ := exists_subset_card_eq (by omega : 2 ≤ nw1.card)
 obtain ⟨y1, z1, hy1z1, hS2_eq⟩ := card_eq_two.mp hS2_card
 have hy1_mem : y1 ∈ nw1 := hS2_sub (by rw [hS2_eq]; simp)
 have hz1_mem : z1 ∈ nw1 := hS2_sub (by rw [hS2_eq]; simp)
 have hy1N : y1 ∈ N := (mem_inter.mp hy1_mem).2
 have hz1N : z1 ∈ N := (mem_inter.mp hz1_mem).2
 have hw1y1 : G.Adj w1 y1 := adj_of_mem_neighbor (mem_inter.mp hy1_mem).1
 have hw1z1 : G.Adj w1 z1 := adj_of_mem_neighbor (mem_inter.mp hz1_mem).1
 let nw1_rem := (nw1.erase y1).erase z1
 have hrem1_card : nw1_rem.card = 3 := by
   dsimp only [nw1_rem]; rw [card_erase_of_mem (mem_erase.mpr ⟨hy1z1.symm, hz1_mem⟩), card_erase_of_mem hy1_mem]; omega
 obtain ⟨g1, hg1_inj, hg1_img⟩ := exists_consecutive_labelling nw1_rem 6
 have hov_ge4 : 4 ≤ (nw0 ∩ nw1).card := by
   have hu := card_union_add_card_inter nw0 nw1
   have hsub : (nw0 ∪ nw1).card ≤ N.card := card_le_card (union_subset inter_subset_right inter_subset_right)
   rw [hNcard] at hsub; omega
 have hcand0_ge2 : 2 ≤ (nw0 ∩ nw1_rem).card := by
   have h1 : nw0 ∩ nw1_rem = ((nw0 ∩ nw1).erase y1).erase z1 := by
     ext x; simp only [nw1_rem, mem_inter, mem_erase]; exact ⟨fun ⟨h0, hz, hy, h1⟩ => ⟨hz, hy, h0, h1⟩, fun ⟨hz, hy, h0, h1⟩ => ⟨h0, hz, hy, h1⟩⟩
   rw [h1]
   have ha : (nw0 ∩ nw1).card - 1 ≤ ((nw0 ∩ nw1).erase y1).card := by
     by_cases h : y1 ∈ nw0 ∩ nw1
     · rw [card_erase_of_mem h]
     · rw [erase_eq_of_notMem h]; omega
   have hb : ((nw0 ∩ nw1).erase y1).card - 1 ≤ (((nw0 ∩ nw1).erase y1).erase z1).card := by
     by_cases h : z1 ∈ (nw0 ∩ nw1).erase y1
     · rw [card_erase_of_mem h]
     · rw [erase_eq_of_notMem h]; omega
   omega
 obtain ⟨C0, hC0_sub, hC0_card⟩ := exists_subset_card_eq hcand0_ge2
 obtain ⟨u1, u2, hu12, hC0_eq⟩ := card_eq_two.mp hC0_card
 have hu1_in : u1 ∈ nw0 ∩ nw1_rem := hC0_sub (by rw [hC0_eq]; simp)
 have hu2_in : u2 ∈ nw0 ∩ nw1_rem := hC0_sub (by rw [hC0_eq]; simp)
 have hgu1_ge : 6 ≤ g1 u1 := by have hm := mem_image_of_mem g1 (mem_inter.mp hu1_in).2; rw [hg1_img, mem_Ico] at hm; exact hm.1
 have hgu2_ge : 6 ≤ g1 u2 := by have hm := mem_image_of_mem g1 (mem_inter.mp hu2_in).2; rw [hg1_img, mem_Ico] at hm; exact hm.1
 have hgu_ne : g1 u1 ≠ g1 u2 := fun h => hu12 (hg1_inj (mem_inter.mp hu1_in).2 (mem_inter.mp hu2_in).2 h)
 have hy0_ex : ∃ y0 ∈ nw0 ∩ nw1_rem, 7 ≤ g1 y0 := by
   by_cases h : 7 ≤ g1 u1
   · exact ⟨u1, hu1_in, h⟩
   · exact ⟨u2, hu2_in, by omega⟩
 obtain ⟨y0, hy0_in, hgy0_ge7⟩ := hy0_ex
 have hy0_mem : y0 ∈ nw0 := (mem_inter.mp hy0_in).1
 have hy0_rem : y0 ∈ nw1_rem := (mem_inter.mp hy0_in).2
 have hy0z1 : y0 ≠ z1 := ne_of_mem_erase hy0_rem
 have hy01 : y0 ≠ y1 := ne_of_mem_erase (mem_of_mem_erase hy0_rem)
 have hy0_w1 : y0 ∈ nw1 := mem_of_mem_erase (mem_of_mem_erase hy0_rem)
 have hy0N : y0 ∈ N := (mem_inter.mp hy0_mem).2
 have hw0y0 : G.Adj w0 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_mem).1
 have hw1y0 : G.Adj w1 y0 := adj_of_mem_neighbor (mem_inter.mp hy0_w1).1
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hadj01, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 have hne_01 : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have hne_w1 : ∀ {a b : Fin n}, a ∈ N → a ≠ b → s(w1, a) ≠ s(w1, b) :=
   fun haN hab h => hab (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ haN)) h)
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1).erase et1
 have het1_in : et1 ∈ ((outEdges G v).erase e0).erase e1 :=
   mem_erase.mpr ⟨hne_w1 hz1N hy1z1.symm, mem_erase.mpr ⟨(hne_01 hy0N hz1N).symm, het1_out⟩⟩
 have hPart : insert et1 rest = ((outEdges G v).erase e0).erase e1 := insert_erase het1_in
 have hz1_not : et1 ∉ rest := notMem_erase _ _
 have hrest_card : rest.card = 8 := by
   dsimp only [rest]
   rw [card_erase_of_mem het1_in,
     card_erase_of_mem (mem_erase.mpr ⟨(hne_01 hy0N hy1N).symm, he1_out⟩),
     card_erase_of_mem he0_out, hk_eq]
 let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
 let R01 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
 let R1 := rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)
 have hR0_card : R0.card = 4 := by
   have heq : R0 = ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     ext e; simp only [R0, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨_, _, hn0, he⟩, h0, h1⟩; exact ⟨hn0, ⟨he, h0⟩, h1⟩
     · rintro ⟨hn0, ⟨he, h0⟩, h1⟩
       refine ⟨⟨?_, ?_, hn0, he⟩, h0, h1⟩
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1.symm) (fun h2 => hw1N (h2 ▸ hy0N))⟩
   rw [heq, card_erase_of_mem he0_in, hcw0]; omega
 have hR1_eq : R1 = nw1_rem.image (fun x => s(w1, x)) := by
   ext e; simp only [R1, rest, nw1_rem, mem_filter, mem_erase, mem_image, outEdges, mem_sdiff,
     mem_edgeFinset, mem_incidenceFinset_iff, nw1, mem_inter]
   constructor
   · rintro ⟨⟨hnt, hn1, _, ⟨he, _⟩⟩, h1, h0⟩
     rcases Sym2.mem_iff_exists.mp h1 with ⟨x, rfl⟩
     have hadj := adj_of_mem_edgeSet he
     have hxN : x ∈ N := by
       rcases hAll x with rfl | rfl | rfl | hxN
       · exact absurd hadj.symm (fun h => hw1N (mem_neighbor_of_adj h))
       · exact absurd (Sym2.mem_mk_right _ _) h0
       · exact absurd rfl (G.ne_of_adj hadj)
       · exact hxN
     refine ⟨x, ⟨fun h => hnt (by rw [h]), fun h => hn1 (by rw [h]), mem_neighbor_of_adj hadj, hxN⟩, rfl⟩
   · rintro ⟨x, ⟨hxz, hxy, hxw1, hxN⟩, rfl⟩
     refine ⟨⟨hne_w1 hxN hxz, hne_w1 hxN hxy, (hne_01 hy0N hxN).symm,
       ⟨mem_edgeSet_of_adj (adj_of_mem_neighbor hxw1), ?_⟩⟩, Sym2.mem_mk_left _ _, ?_⟩
     · rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
       · exact hw1v rfl
       · exact G.ne_of_adj (adj_of_mem_neighbor hxN) rfl
     · intro h; exact (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hxN))
 have hR1_card : R1.card = 3 := by
   rw [hR1_eq, card_image_of_injOn (fun x hx y hy h => sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hx))).2)) h), hrem1_card]
 have hU : R0 ∪ R01 ∪ R1 = rest := by
   have hd0_01 : Disjoint R0 R01 := by rw [Finset.disjoint_left]; intro e h0 h; rw [mem_singleton.mp h] at h0; exact (mem_filter.mp h0).2.2 (Sym2.mem_mk_right _ _)
   have hd0_1 : Disjoint R0 R1 := by rw [Finset.disjoint_left]; intro e h0 h1; exact (mem_filter.mp h1).2.2 (mem_filter.mp h0).2.1
   have hd01_1 : Disjoint R01 R1 := by rw [Finset.disjoint_left]; intro e h h1; rw [mem_singleton.mp h] at h1; exact (mem_filter.mp h1).2.2 (Sym2.mem_mk_left _ _)
   have hsub : R0 ∪ R01 ∪ R1 ⊆ rest := by
     refine union_subset (union_subset (filter_subset _ _) ?_) (filter_subset _ _)
     rw [singleton_subset_iff]
     refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, he01_out⟩⟩⟩
     · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
       · exact hw01 h1
       · exact hw0N (h1 ▸ hz1N)
     · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
       · exact hw01 h1
       · exact hw0N (h1 ▸ hy1N)
     · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
       · exact hw1N (h2 ▸ hy0N)
       · exact hw0N (h1 ▸ hy0N)
   exact eq_of_subset_of_card_le hsub (by
     rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd0_1, hd01_1⟩), card_union_of_disjoint hd0_01,
       hR0_card, card_singleton, hR1_card, hrest_card])
 obtain ⟨f0, _, hf0_img⟩ := exists_consecutive_labelling R0 1
 let f_R1 : Sym2 (Fin n) → ℕ := fun e => if h : ∃ x ∈ nw1_rem, e = s(w1, x) then g1 (Classical.choose h) else 0
 have hf_R1_eq : ∀ x ∈ nw1_rem, f_R1 s(w1, x) = g1 x := by
   intro x hx
   have hex : ∃ y ∈ nw1_rem, s(w1, x) = s(w1, y) := ⟨x, hx, rfl⟩
   dsimp only [f_R1]; rw [dif_pos hex]
   have hch := Classical.choose_spec hex
   have hxy : x = Classical.choose hex := sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hx))).2)) hch.2
   exact congrArg g1 hxy.symm
 let f_rest : Sym2 (Fin n) → ℕ := fun e => if e ∈ R0 then f0 e else if e = s(w0, w1) then 5 else f_R1 e
 let f_fixed : Sym2 (Fin n) → ℕ := fun e => if e = et1 then 17 else f_rest e
 have hR0_img : R0.image f_rest = Ico 1 5 := by
   have hc : R0.image f_rest = R0.image f0 := image_congr (fun e he => by dsimp only [f_rest]; rw [if_pos (mem_coe.mp he)])
   rw [hc, hf0_img, hR0_card]
 have hR01_img : R01.image f_rest = {5} := by
   dsimp only [R01]; rw [image_singleton]
   have hn0 : s(w0, w1) ∉ R0 := fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_right _ _)
   dsimp only [f_rest]; rw [if_neg hn0, if_pos rfl]
 have hR1_img : R1.image f_rest = Ico 6 9 := by
   have hc : R1.image f_rest = nw1_rem.image g1 := by
     rw [hR1_eq, image_image]
     apply image_congr; intro x hx
     have hxm := mem_coe.mp hx
     have hxN : x ∈ N := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hxm))).2
     have hn0 : s(w1, x) ∉ R0 := fun h => (Sym2.mem_iff.mp (mem_filter.mp h).2.1).elim hw01 (fun h2 => hw0N (h2 ▸ hxN))
     have hn01 : s(w1, x) ≠ s(w0, w1) := fun h => by
       rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
       · exact hw01 h1.symm
       · exact hw0N (h2 ▸ hxN)
     dsimp only [Function.comp_def, f_rest]; rw [if_neg hn0, if_neg hn01, hf_R1_eq x hxm]
   rw [hc, hg1_img, hrem1_card]
 have hRestImg : rest.image f_fixed = Ico 1 9 := by
   have hc : rest.image f_fixed = rest.image f_rest := image_congr (fun e he => by
     dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact mem_coe.mp he))])
   rw [hc, ← hU, image_union, image_union, hR0_img, hR01_img, hR1_img]
   ext c; simp only [mem_union, mem_Ico, mem_singleton]; omega
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 9 ∪ Ico (9 + 6 + 2) (17 + 1) := by
   rw [← hPart, image_insert, hRestImg]; dsimp only [f_fixed]; rw [if_pos rfl]
   ext c; simp only [mem_insert, mem_union, mem_Ico]; omega
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e) + (if u = w1 ∨ u = z1 then 17 else 0) := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 = (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   have hcongr : ∑ e ∈ rest.filter (fun e => u ∈ e), f_fixed e = ∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e :=
     sum_congr rfl (fun e he => by dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact (mem_filter.mp he).1))])
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hz1_not (mem_filter.mp h).1), hcongr]
     dsimp only [f_fixed]; rw [if_pos rfl, add_comm]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero, hcongr]
 have hsum_w0 : ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e = 15 := by
   have heq : rest.filter (fun e => w0 ∈ e) = insert s(w0, w1) R0 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, R0, R01, R1, mem_singleton]
     constructor
     · rintro ⟨((h | rfl) | h), h0⟩
       · exact Or.inr h
       · exact Or.inl rfl
       · exact absurd h0 h.2.2
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inr rfl), Sym2.mem_mk_left _ _⟩
       · exact ⟨Or.inl (Or.inl h), h.2.1⟩
   rw [heq, sum_insert (fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_right _ _))]
   have h5 : f_rest s(w0, w1) = 5 := by
     have hm := mem_image_of_mem f_rest (mem_singleton_self s(w0, w1)); rw [hR01_img, mem_singleton] at hm; exact hm
   have h14 := two_mul_sum_of_image_Ico R0 f_rest 1 (by rw [hR0_img, hR0_card]); rw [hR0_card] at h14; omega
 have hsum_w1 : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e = 26 := by
   have heq : rest.filter (fun e => w1 ∈ e) = insert s(w0, w1) R1 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, R0, R01, R1, mem_singleton]
     constructor
     · rintro ⟨((h | rfl) | h), h1⟩
       · exact absurd h1 h.2.2
       · exact Or.inl rfl
       · exact Or.inr h
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inr rfl), Sym2.mem_mk_right _ _⟩
       · exact ⟨Or.inr h, h.2.1⟩
   rw [heq, sum_insert (fun h => (mem_filter.mp h).2.2 (Sym2.mem_mk_left _ _))]
   have h5 : f_rest s(w0, w1) = 5 := by
     have hm := mem_image_of_mem f_rest (mem_singleton_self s(w0, w1)); rw [hR01_img, mem_singleton] at hm; exact hm
   have h68 := two_mul_sum_of_image_Ico R1 f_rest 6 (by rw [hR1_img, hR1_card]); rw [hR1_card] at h68; omega
 have hH1 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (9 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, hsum_w0,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy0N)) hy0z1), add_zero, add_zero]
   have hmem_y0 : s(w1, y0) ∈ R1 := by rw [hR1_eq]; exact mem_image_of_mem _ hy0_rem
   have hf_y0 : f_rest s(w1, y0) = g1 y0 := by
     have hn0 : s(w1, y0) ∉ R0 := fun h => (Sym2.mem_iff.mp (mem_filter.mp h).2.1).elim hw01 (fun h2 => hw0N (h2 ▸ hy0N))
     have hn01 : s(w1, y0) ≠ s(w0, w1) := fun h => by
       rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
       · exact hw01 h1.symm
       · exact hw0N (h2 ▸ hy0N)
     dsimp only [f_rest]; rw [if_neg hn0, if_neg hn01, hf_R1_eq y0 hy0_rem]
   have hle : g1 y0 ≤ ∑ e ∈ rest.filter (fun e => y0 ∈ e), f_rest e := by
     rw [← hf_y0]
     exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨(mem_filter.mp hmem_y0).1, Sym2.mem_mk_right _ _⟩)
   omega
 have hH2 : ∀ r : Fin (G.degree v + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (9 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1, hsum_w1, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy1N)) hy1z1), add_zero]
   have hr_lt : r.1 < 8 := by have := r.2; omega
   have hsub : rest.filter (fun e => y1 ∈ e) ⊆ R0 := by
     rw [← hU]; intro e he
     have hr := (mem_filter.mp he).1; have hy1e := (mem_filter.mp he).2
     simp only [mem_union, R01, mem_singleton] at hr
     rcases hr with (h | rfl) | h
     · exact h
     · exfalso; exact (Sym2.mem_iff.mp hy1e).elim (fun h1 => hw0N (h1 ▸ hy1N)) (fun h2 => hw1N (h2 ▸ hy1N))
     · exfalso; rw [hR1_eq, mem_image] at h; rcases h with ⟨x, hx, rfl⟩
       exact (Sym2.mem_iff.mp hy1e).elim (fun h1 => hw1N (h1 ▸ hy1N)) (fun h2 => ne_of_mem_erase (mem_of_mem_erase hx) h2.symm)
   have hle : ∑ e ∈ rest.filter (fun e => y1 ∈ e), f_rest e ≤ ∑ e ∈ R0, f_rest e := sum_le_sum_of_subset hsub
   have h14 := two_mul_sum_of_image_Ico R0 f_rest 1 (by rw [hR0_img, hR0_card]); rw [hR0_card] at h14; omega
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + G.degree v + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, hsum_w0, hsum_w1,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))), add_zero, if_pos (Or.inl rfl)]
   omega
 have hH4 := verify_h4_t1_d56 G v hMax (by omega) (by omega) w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy01 hy0z1 hy1z1 hw0y0 hw1y1 hw1z1 9 (by omega)
   rest hPart hz1_not (by omega) f_fixed hRestImg (by dsimp only [f_fixed]; rw [if_pos rfl]; omega)
 rw [← hD, ← hm_eq] at hFixImg
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy01 hAll hw0y0 hw1y1 9 (by omega) (by omega)
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma antimagic_of_r2_d56_e01_one_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 y0 y1 z1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hz1N : z1 ∈ G.neighborFinset v)
   (hy10 : y1 ≠ y0) (hz10 : z1 ≠ y0) (hy1z1 : y1 ≠ z1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1) (hw1z1 : G.Adj w1 z1)
   (rest R0 Rmid R1 : Finset (Sym2 (Fin n)))
   (hPart : insert s(w1, z1) rest = ((outEdges G v).erase s(w0, y0)).erase s(w1, y1))
   (hz1_not : s(w1, z1) ∉ rest)
   (hrest_card : rest.card = (outEdges G v).card - 3)
   (h0m : Disjoint R0 Rmid) (h0_01 : Disjoint R0 {s(w0, w1)}) (h01' : Disjoint R0 R1)
   (hm_01 : Disjoint Rmid {s(w0, w1)}) (hm1 : Disjoint Rmid R1) (h01_1 : Disjoint {s(w0, w1)} R1)
   (hU : R0 ∪ Rmid ∪ {s(w0, w1)} ∪ R1 = rest)
   (hR0_w0 : ∀ e ∈ R0, w0 ∈ e ∧ w1 ∉ e)
   (hRm_no : ∀ e ∈ Rmid, w0 ∉ e ∧ w1 ∉ e)
   (hR1_w1 : ∀ e ∈ R1, w1 ∈ e ∧ w0 ∉ e)
   (hR0_lo : 1 ≤ R0.card) (hR0_hi : R0.card ≤ G.degree v - 2)
   (hR1_lo : 1 ≤ R1.card) (hR1_hi : R1.card ≤ G.degree v - 2)
   (h01_le : R0.card ≤ R1.card + 1)
   (hq_hi : 2 * (R0.card + R1.card + Rmid.card + 4) ≤ (R0.card + 2) * (R0.card + 3))
   (hnot550 : ¬(G.degree v = 6 ∧ R0.card = 4 ∧ R1.card = 3 ∧ Rmid.card = 0))
   (hy0_ov : 2 ≤ R0.card → s(w1, y0) ∈ R1)
   (hy1_no_R1 : ∀ e ∈ R1, y1 ∉ e)
   (hc_sum : (R0.filter (fun e => y1 ∈ e)).card + (Rmid.filter (fun e => y1 ∈ e)).card ≤ G.degree v - 2)
   (hcm_spec : (G.degree v = 6 ∧ R0.card = 2 ∧ R1.card = 1 ∧ Rmid.card = 3) →
     (Rmid.filter (fun e => y1 ∈ e)).card ≤ 2) :
   Antimagic G := by
 classical
 let Δ := G.degree v
 let k := (outEdges G v).card
 let m := G.edgeFinset.card
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 let R01 : Finset (Sym2 (Fin n)) := {s(w0, w1)}
 have hm_eq : m = k + Δ := edgeFinset_card_eq_out_add_deg G v
 have hRcard_sum : R0.card + Rmid.card + 1 + R1.card = rest.card := by
   have hc := card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h01', hm1⟩, h01_1⟩)
   rw [hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨h0_01, hm_01⟩),
     card_union_of_disjoint h0m, card_singleton] at hc; exact hc.symm
 have hk_ge6 : 6 ≤ k := by omega
 let k0 := k - 2
 have hk0_lb : R0.card + R1.card + 1 ≤ k0 := by omega
 have hk0_eq : 2 * (R0.card + Rmid.card + 1) + 1 + R1.card = 2 * k0 - 1 - R1.card := by omega
 obtain ⟨f_rest, hi0, him, hi01, hi1, hiU, hRestInj⟩ :=
   exists_quad_consecutive_labelling R0 Rmid R01 R1 1 h0m h0_01 h01' hm_01 hm1 h01_1
 rw [hU] at hiU hRestInj
 let f_fixed : Sym2 (Fin n) → ℕ := fun e => if e = et1 then m else f_rest e
 have hRestImg : rest.image f_fixed = Ico 1 k0 := by
   have hc : rest.image f_fixed = rest.image f_rest := image_congr (fun e he => by
     dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact mem_coe.mp he))])
   rw [hc, hiU, card_singleton]; congr 1; omega
 have hFixImg : (((outEdges G v).erase e0).erase e1).image f_fixed =
     Ico 1 k0 ∪ Ico (k0 + Δ + 2) (m + 1) := by
   rw [← hPart, image_insert, hRestImg]; dsimp only [f_fixed]; rw [if_pos rfl]
   ext c; simp only [mem_insert, mem_union, mem_Ico]; dsimp only [k0]; omega
 have habase_eq : ∀ u : Fin n,
     (∑ e ∈ ((outInc G v u).erase e0).erase e1, f_fixed e) =
       (∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e) + (if u = w1 ∨ u = z1 then m else 0) := by
   intro u
   have hfilt : ((outInc G v u).erase e0).erase e1 = (insert et1 rest).filter (fun e => u ∈ e) := by
     ext e; rw [mem_filter, hPart, mem_erase, mem_erase, mem_erase, mem_erase, outInc, mem_filter]
     exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
   have hcongr : ∑ e ∈ rest.filter (fun e => u ∈ e), f_fixed e = ∑ e ∈ rest.filter (fun e => u ∈ e), f_rest e :=
     sum_congr rfl (fun e he => by dsimp only [f_fixed]; rw [if_neg (fun h => hz1_not (by subst h; exact (mem_filter.mp he).1))])
   rw [hfilt, filter_insert]
   by_cases hu : u ∈ et1
   · have hu' : u = w1 ∨ u = z1 := Sym2.mem_iff.mp hu
     rw [if_pos hu, if_pos hu', sum_insert (fun h => hz1_not (mem_filter.mp h).1), hcongr]
     dsimp only [f_fixed]; rw [if_pos rfl, add_comm]
   · have hu' : ¬(u = w1 ∨ u = z1) := fun h => hu (Sym2.mem_iff.mpr h)
     rw [if_neg hu, if_neg hu', add_zero, hcongr]
 have hf01_val : f_rest s(w0, w1) = R0.card + Rmid.card + 1 := by
   have hm := mem_image_of_mem f_rest (mem_singleton_self s(w0, w1))
   rw [hi01, card_singleton, mem_Ico] at hm; omega
 have hsum_R0 : 2 * (∑ e ∈ R0, f_rest e) = R0.card * (R0.card + 1) :=
   arith_two_mul_sum_Ico_1 (two_mul_sum_of_image_Ico R0 f_rest 1 hi0)
 have hsum_R1 : 2 * (∑ e ∈ R1, f_rest e) = R1.card * (2 * (R0.card + Rmid.card + 1) + 1 + R1.card) := by
   have h := two_mul_sum_of_image_Ico R1 f_rest (1 + R0.card + Rmid.card + R01.card) hi1
   rw [card_singleton] at h
   have h1 : 1 + R0.card + Rmid.card + 1 = (R0.card + Rmid.card + 1) + 1 := by omega
   rw [h1] at h; exact arith_two_mul_sum_Ico_add h
 have hsum_w0_eq : ∑ e ∈ rest.filter (fun e => w0 ∈ e), f_rest e = (∑ e ∈ R0, f_rest e) + (R0.card + Rmid.card + 1) := by
   have heq : rest.filter (fun e => w0 ∈ e) = insert s(w0, w1) R0 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
     constructor
     · rintro ⟨(((h | h) | rfl) | h), h0⟩
       · exact Or.inr h
       · exact absurd h0 (hRm_no e h).1
       · exact Or.inl rfl
       · exact absurd h0 (hR1_w1 e h).2
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inr rfl), Sym2.mem_mk_left _ _⟩
       · exact ⟨Or.inl (Or.inl (Or.inl h)), (hR0_w0 e h).1⟩
   rw [heq, sum_insert (show s(w0, w1) ∉ R0 from fun h => (hR0_w0 _ h).2 (Sym2.mem_mk_right _ _)), hf01_val, add_comm]
 have hsum_w1_eq : ∑ e ∈ rest.filter (fun e => w1 ∈ e), f_rest e = (R0.card + Rmid.card + 1) + (∑ e ∈ R1, f_rest e) := by
   have heq : rest.filter (fun e => w1 ∈ e) = insert s(w0, w1) R1 := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
     constructor
     · rintro ⟨(((h | h) | rfl) | h), h1⟩
       · exact absurd h1 (hR0_w0 e h).2
       · exact absurd h1 (hRm_no e h).2
       · exact Or.inl rfl
       · exact Or.inr h
     · rintro (rfl | h)
       · exact ⟨Or.inl (Or.inr rfl), Sym2.mem_mk_right _ _⟩
       · exact ⟨Or.inr h, (hR1_w1 e h).1⟩
   rw [heq, sum_insert (show s(w0, w1) ∉ R1 from fun h => (hR1_w1 _ h).2 (Sym2.mem_mk_left _ _)), hf01_val]
 have hH3 : (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) + Δ + 6 ≤
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) := by
   rw [habase_eq w0, habase_eq w1, hsum_w0_eq, hsum_w1_eq,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))), add_zero, if_pos (Or.inl rfl)]
   have hle : ∑ e ∈ R0, f_rest e ≤ ∑ e ∈ R1, f_rest e := by
     have hs1' : 2 * (∑ e ∈ R1, f_rest e) = R1.card * (2 * k0 - 1 - R1.card) := by
       rw [hsum_R1, hk0_eq]
     exact arith_d56_h3 hR1_lo h01_le hk0_lb hsum_R0 hs1'
   omega
 have hH1 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w0).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y0).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w0, habase_eq y0, hsum_w0_eq,
     if_neg (fun h => h.elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy0N)) hz10.symm), add_zero, add_zero]
   by_cases hr02 : 2 ≤ R0.card
   · have he_in : s(w1, y0) ∈ R1 := hy0_ov hr02
     have hge_f : 1 + R0.card + Rmid.card + 1 ≤ f_rest s(w1, y0) := by
       have hm := mem_image_of_mem f_rest he_in; rw [hi1, card_singleton, mem_Ico] at hm; exact hm.1
     have hmem_rest : s(w1, y0) ∈ rest := by rw [← hU]; exact mem_union_right _ he_in
     have hay0_ge : f_rest s(w1, y0) ≤ ∑ e ∈ rest.filter (fun e => y0 ∈ e), f_rest e :=
       single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmem_rest, Sym2.mem_mk_right _ _⟩)
     have hlt := arith_d56_e01_one_h1 (r0 := R0.card) (r1 := R1.card) (q := Rmid.card) hD1 hD2
       hr02 hR0_hi hR1_lo hR1_hi h01_le hnot550
     omega
   · have hr0_eq : R0.card = 1 := by omega
     rw [hr0_eq] at hsum_R0; omega
 have hH2 : ∀ r : Fin (Δ + 2),
     (∑ e ∈ ((outInc G v w1).erase e0).erase e1, f_fixed e) ≠
     (∑ e ∈ ((outInc G v y1).erase e0).erase e1, f_fixed e) + (k0 + r.1) := by
   intro r
   rw [habase_eq w1, habase_eq y1, hsum_w1_eq, if_pos (Or.inl rfl),
     if_neg (fun h => h.elim (fun h1 => hw1N (h1 ▸ hy1N)) hy1z1), add_zero]
   have hr_lt : r.1 < Δ + 2 := r.2
   have hfilt_y1 : rest.filter (fun e => y1 ∈ e) =
       R0.filter (fun e => y1 ∈ e) ∪ Rmid.filter (fun e => y1 ∈ e) := by
     rw [← hU]; ext e; simp only [mem_filter, mem_union, mem_singleton]
     constructor
     · rintro ⟨((h | h) | rfl) | h, hy1e⟩
       · exact Or.inl ⟨h, hy1e⟩
       · exact Or.inr ⟨h, hy1e⟩
       · exfalso; exact (Sym2.mem_iff.mp hy1e).elim (fun h1 => hw0N (h1 ▸ hy1N)) (fun h2 => hw1N (h2 ▸ hy1N))
       · exact absurd hy1e (hy1_no_R1 e h)
     · rintro (⟨h, hy1e⟩ | ⟨h, hy1e⟩)
       · exact ⟨Or.inl (Or.inl (Or.inl h)), hy1e⟩
       · exact ⟨Or.inl (Or.inl (Or.inr h)), hy1e⟩
   have hdisj_y1 : Disjoint (R0.filter (fun e => y1 ∈ e)) (Rmid.filter (fun e => y1 ∈ e)) :=
     h0m.mono (filter_subset _ _) (filter_subset _ _)
   rw [hfilt_y1, sum_union hdisj_y1]
   have hc0 : (R0.filter (fun e => y1 ∈ e)).card ≤ 1 :=
     card_outInc_inter_inc_le_one w0 y1 (fun h => hw0N (h ▸ hy1N)) R0 (fun e he => (hR0_w0 e he).1)
   have hcm : (Rmid.filter (fun e => y1 ∈ e)).card ≤ Rmid.card := card_le_card (filter_subset _ _)
   have hs0_bd : ∑ e ∈ R0.filter (fun e => y1 ∈ e), f_rest e ≤ (R0.filter (fun e => y1 ∈ e)).card * R0.card := by
     calc _ ≤ ∑ _e ∈ R0.filter (fun e => y1 ∈ e), R0.card := sum_le_sum (fun e he => by
           have hm := mem_image_of_mem f_rest (mem_filter.mp he).1; rw [hi0, mem_Ico] at hm; omega)
       _ = _ := by simp
   have hsm_bd : 2 * (∑ e ∈ Rmid.filter (fun e => y1 ∈ e), f_rest e) ≤
       (Rmid.filter (fun e => y1 ∈ e)).card * (2 * (R0.card + Rmid.card) + 1 - (Rmid.filter (fun e => y1 ∈ e)).card) := by
     let Sm := Rmid.filter (fun e => y1 ∈ e)
     have hsub : Sm ⊆ rest := (filter_subset _ _).trans (by rw [← hU]; exact subset_union_right.trans (subset_union_left.trans subset_union_left))
     have h2 := two_mul_sum_le_of_injOn Sm.card Sm f_rest (R0.card + Rmid.card) rfl (hRestInj.mono hsub) (fun e he => by
       have hm := mem_image_of_mem f_rest (mem_filter.mp he).1; rw [him, mem_Ico] at hm; omega)
     exact arith_two_mul_sum_le_sub (by omega) h2
   have hle := arith_d56_e01_one_h2 hD1 hD2 hR0_lo hR0_hi hR1_lo hR1_hi h01_le hq_hi hc0 hcm hc_sum
     hcm_spec hs0_bd hsm_bd hsum_R1
   omega
 have hH4 := verify_h4_t1_d56 G v hMax hD1 hD2 w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy10.symm hz10.symm hy1z1 hw0y0 hw1y1 hw1z1 k0 (by omega)
   rest hPart hz1_not (by omega) f_fixed hRestImg (by dsimp only [f_fixed]; rw [if_pos rfl]; omega)
 exact exists_two_edge_shift_labelling G v (by omega) w0 w1 y0 y1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hy10.symm hAll hw0y0 hw1y1 k0 (by omega) (by omega)
   f_fixed hFixImg hH1 hH2 hH3 hH4
lemma card_filter_le_two_of_card_three {n : ℕ} (EN : Finset (Sym2 (Fin n))) (y1 z1 : Fin n)
   (hy1z1 : y1 ≠ z1) (hle : (EN.filter (fun e => y1 ∈ e)).card ≤ (EN.filter (fun e => z1 ∈ e)).card)
   (hcard : EN.card = 3) :
   (EN.filter (fun e => y1 ∈ e)).card ≤ 2 := by
 have hinter : ((EN.filter (fun e => y1 ∈ e)) ∩ (EN.filter (fun e => z1 ∈ e))).card ≤ 1 := by
   have hsub : (EN.filter (fun e => y1 ∈ e)) ∩ (EN.filter (fun e => z1 ∈ e)) ⊆ {s(y1, z1)} := by
     intro e he; rw [mem_singleton]
     have h1 := (mem_filter.mp (mem_inter.mp he).1).2
     have h2 := (mem_filter.mp (mem_inter.mp he).2).2
     rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
     rcases Sym2.mem_iff.mp h2 with h | h
     · exact absurd h.symm hy1z1
     · rw [h]
   exact (card_le_card hsub).trans (by simp)
 have hunion : ((EN.filter (fun e => y1 ∈ e)) ∪ (EN.filter (fun e => z1 ∈ e))).card ≤ EN.card :=
   card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
 have hadd := card_union_add_card_inter (EN.filter (fun e => y1 ∈ e)) (EN.filter (fun e => z1 ∈ e))
 omega
lemma antimagic_of_r2_d56_e01_one_main {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 y0 y1 z1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hy0N : y0 ∈ G.neighborFinset v) (hy1N : y1 ∈ G.neighborFinset v) (hz1N : z1 ∈ G.neighborFinset v)
   (hy10 : y1 ≠ y0) (hz10 : z1 ≠ y0) (hy1z1 : y1 ≠ z1)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hadj01 : G.Adj w0 w1) (hw0y0 : G.Adj w0 y0) (hw1y1 : G.Adj w1 y1) (hw1z1 : G.Adj w1 z1)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hs1 : 3 ≤ (G.neighborFinset w1 ∩ G.neighborFinset v).card)
   (hk_le : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1))
   (hspec550 : ¬(G.degree v = 6 ∧ (G.neighborFinset w0 ∩ G.neighborFinset v).card = 5 ∧
     (G.neighborFinset w1 ∩ G.neighborFinset v).card = 5 ∧ (outEdges G v).card = 11))
   (hy0_ov : 3 ≤ (G.neighborFinset w0 ∩ G.neighborFinset v).card →
     y0 ∈ G.neighborFinset w1 ∩ G.neighborFinset v)
   (hy1_minEN : (((outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)).filter (fun e => y1 ∈ e)).card ≤
     (((outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)).filter (fun e => z1 ∈ e)).card) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 let EN := (outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 obtain ⟨hd0_eq, hd1_eq, hcw0, hcw1, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_eq : nw0.card + 1 = G.degree w0 := by dsimp only [nw0, N] at hd0_eq ⊢; rw [if_pos hadj01] at hd0_eq; omega
 have hs1_eq : nw1.card + 1 = G.degree w1 := by dsimp only [nw1, N] at hd1_eq ⊢; rw [if_pos hadj01] at hd1_eq; omega
 have hs0_ge2 : 2 ≤ nw0.card := by omega
 have hs1_ge3 : 3 ≤ nw1.card := hs1
 have hs0_le_s1 : nw0.card ≤ nw1.card := by omega
 have hs0_le_Dm1 : nw0.card ≤ G.degree v - 1 := by have := hMax w0; omega
 have hs1_le_Dm1 : nw1.card ≤ G.degree v - 1 := by have := hMax w1; omega
 have hk_lb : nw0.card + nw1.card + 1 ≤ (outEdges G v).card := by
   change nw0.card + nw1.card + (if G.Adj w0 w1 then 1 else 0) ≤ (outEdges G v).card at hklb
   rw [if_pos hadj01] at hklb; omega
 let e0 : Sym2 (Fin n) := s(w0, y0)
 let e1 : Sym2 (Fin n) := s(w1, y1)
 let et1 : Sym2 (Fin n) := s(w1, z1)
 have hmem_out : ∀ {a b : Fin n}, a ≠ v → b ∈ N → G.Adj a b → s(a, b) ∈ outEdges G v := by
   intro a b hav hbN hab
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hab, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hav rfl
   · exact G.ne_of_adj (adj_of_mem_neighbor hbN) rfl
 have he0_out : e0 ∈ outEdges G v := hmem_out hw0v hy0N hw0y0
 have he1_out : e1 ∈ outEdges G v := hmem_out hw1v hy1N hw1y1
 have het1_out : et1 ∈ outEdges G v := hmem_out hw1v hz1N hw1z1
 have he01_out : s(w0, w1) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hadj01, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hw0v rfl
   · exact hw1v rfl
 have hne_01 : ∀ {a b : Fin n}, a ∈ N → b ∈ N → s(w0, a) ≠ s(w1, b) := by
   intro a b _ hbN h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact hw01 h1
   · exact hw0N (h1 ▸ hbN)
 have hne_w1 : ∀ {a b : Fin n}, a ∈ N → a ≠ b → s(w1, a) ≠ s(w1, b) :=
   fun haN hab h => hab (sym2_pair_eq_right (v := w1) (fun h' => hw1N (h' ▸ haN)) h)
 let rest : Finset (Sym2 (Fin n)) := (((outEdges G v).erase e0).erase e1).erase et1
 have het1_in : et1 ∈ ((outEdges G v).erase e0).erase e1 :=
   mem_erase.mpr ⟨hne_w1 hz1N hy1z1.symm, mem_erase.mpr ⟨(hne_01 hy0N hz1N).symm, het1_out⟩⟩
 have hPart : insert et1 rest = ((outEdges G v).erase e0).erase e1 := insert_erase het1_in
 have hz1_not : et1 ∉ rest := notMem_erase _ _
 have hrest_card : rest.card = (outEdges G v).card - 3 := by
   dsimp only [rest]
   rw [card_erase_of_mem het1_in,
     card_erase_of_mem (mem_erase.mpr ⟨(hne_01 hy0N hy1N).symm, he1_out⟩),
     card_erase_of_mem he0_out]; omega
 let R0 := rest.filter (fun e => w0 ∈ e ∧ w1 ∉ e)
 let Rmid := rest.filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 let R1 := rest.filter (fun e => w1 ∈ e ∧ w0 ∉ e)
 have hRmid_eq : Rmid = EN := by
   ext e; simp only [Rmid, EN, rest, mem_filter, mem_erase]
   constructor
   · rintro ⟨⟨_, _, _, he⟩, h0, h1⟩; exact ⟨he, h0, h1⟩
   · intro ⟨he, h0, h1⟩
     refine ⟨⟨?_, ?_, ?_, he⟩, h0, h1⟩
     · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
     · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
     · rintro rfl; exact h0 (Sym2.mem_mk_left _ _)
 have hR0_card : R0.card = nw0.card - 1 := by
   have heq : R0 = ((outInc G v w0).filter (fun e => w1 ∉ e)).erase e0 := by
     ext e; simp only [R0, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨_, _, hn0, he⟩, h0, h1⟩; exact ⟨hn0, ⟨he, h0⟩, h1⟩
     · rintro ⟨hn0, ⟨he, h0⟩, h1⟩
       refine ⟨⟨?_, ?_, hn0, he⟩, h0, h1⟩
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
       · rintro rfl; exact h1 (Sym2.mem_mk_left _ _)
   have he0_in : e0 ∈ (outInc G v w0).filter (fun e => w1 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he0_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim (fun h1 => hw01 h1.symm) (fun h2 => hw1N (h2 ▸ hy0N))⟩
   rw [heq, card_erase_of_mem he0_in, hcw0]
 have hR1_card : R1.card = nw1.card - 2 := by
   have heq : R1 = (((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1).erase et1 := by
     ext e; simp only [R1, rest, mem_filter, mem_erase, outInc]
     constructor
     · rintro ⟨⟨hnt, hn1, _, he⟩, h1, h0⟩; exact ⟨hnt, hn1, ⟨he, h1⟩, h0⟩
     · rintro ⟨hnt, hn1, ⟨he, h1⟩, h0⟩
       refine ⟨⟨hnt, hn1, ?_, he⟩, h1, h0⟩
       rintro rfl; exact h0 (Sym2.mem_mk_left _ _)
   have he1_in : e1 ∈ (outInc G v w1).filter (fun e => w0 ∉ e) :=
     mem_filter.mpr ⟨mem_filter.mpr ⟨he1_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hy1N))⟩
   have het1_in' : et1 ∈ ((outInc G v w1).filter (fun e => w0 ∉ e)).erase e1 :=
     mem_erase.mpr ⟨hne_w1 hz1N hy1z1.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨het1_out, Sym2.mem_mk_left _ _⟩,
       fun h => (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hz1N))⟩⟩
   rw [heq, card_erase_of_mem het1_in', card_erase_of_mem he1_in, hcw1]; dsimp only [nw1, N]; omega
 have h0m : Disjoint R0 Rmid := by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
 have h0_01 : Disjoint R0 {s(w0, w1)} := by rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_singleton.mp h2] at h1; exact (mem_filter.mp h1).2.2 (Sym2.mem_mk_right _ _)
 have h01' : Disjoint R0 R1 := by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.1
 have hm_01 : Disjoint Rmid {s(w0, w1)} := by rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_singleton.mp h2] at h1; exact (mem_filter.mp h1).2.1 (Sym2.mem_mk_left _ _)
 have hm1 : Disjoint Rmid R1 := by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1
 have h01_1 : Disjoint {s(w0, w1)} R1 := by rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_singleton.mp h1] at h2; exact (mem_filter.mp h2).2.2 (Sym2.mem_mk_left _ _)
 have hU : R0 ∪ Rmid ∪ {s(w0, w1)} ∪ R1 = rest := by
   ext e; simp only [mem_union, R0, Rmid, R1, mem_filter, mem_singleton]
   constructor
   · rintro (((⟨h, _, _⟩ | ⟨h, _, _⟩) | rfl) | ⟨h, _, _⟩)
     · exact h
     · exact h
     · refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, he01_out⟩⟩⟩
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
         · exact hw01 h1
         · exact hw0N (h1 ▸ hz1N)
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
         · exact hw01 h1
         · exact hw0N (h1 ▸ hy1N)
       · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
         · exact hw1N (h2 ▸ hy0N)
         · exact hw0N (h1 ▸ hy0N)
     · exact h
   · intro hr
     by_cases h0 : w0 ∈ e
     · by_cases h1 : w1 ∈ e
       · left; right
         rcases Sym2.mem_iff_exists.mp h0 with ⟨c, rfl⟩
         rcases Sym2.mem_iff.mp h1 with h | h
         · exact absurd h.symm hw01
         · rw [h]
       · left; left; left; exact ⟨hr, h0, h1⟩
     · by_cases h1 : w1 ∈ e
       · right; exact ⟨hr, h1, h0⟩
       · left; left; right; exact ⟨hr, h0, h1⟩
 have hRcard_sum : R0.card + Rmid.card + 1 + R1.card = rest.card := by
   have hc := card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h01', hm1⟩, h01_1⟩)
   rw [hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨h0_01, hm_01⟩),
     card_union_of_disjoint h0m, card_singleton] at hc; exact hc.symm
 have hnot550 : ¬(G.degree v = 6 ∧ R0.card = 4 ∧ R1.card = 3 ∧ Rmid.card = 0) := by
   rintro ⟨h1, h2, h3, h4⟩
   have h50 : nw0.card = 5 := by omega
   have h51 : nw1.card = 5 := by omega
   exact hspec550 ⟨h1, h50, h51, by omega⟩
 have hq_hi : 2 * (R0.card + R1.card + Rmid.card + 4) ≤ (R0.card + 2) * (R0.card + 3) := by
   have hd : G.degree w0 = R0.card + 2 := by omega
   have hkeq : (outEdges G v).card = R0.card + R1.card + Rmid.card + 4 := by omega
   rw [hd, hkeq] at hk_le; exact hk_le
 have hy0_R1 : 2 ≤ R0.card → s(w1, y0) ∈ R1 := by
   intro hr02
   have h30 : 3 ≤ nw0.card := by omega
   have hy0_w1 : y0 ∈ nw1 := hy0_ov h30
   exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_w1 hy0N hz10.symm, mem_erase.mpr ⟨hne_w1 hy0N hy10.symm,
     mem_erase.mpr ⟨(hne_01 hy0N hy0N).symm, hmem_out hw1v hy0N (adj_of_mem_neighbor (mem_inter.mp hy0_w1).1)⟩⟩⟩,
     Sym2.mem_mk_left _ _, fun h => (Sym2.mem_iff.mp h).elim hw01 (fun h2 => hw0N (h2 ▸ hy0N))⟩
 have hy1_no_R1 : ∀ e ∈ R1, y1 ∉ e := by
   intro e he hy1e
   have h1 := (mem_filter.mp he).2.1
   have hne : e ≠ e1 := ne_of_mem_erase (mem_of_mem_erase (mem_filter.mp he).1)
   rcases Sym2.mem_iff_exists.mp h1 with ⟨c, rfl⟩
   rcases Sym2.mem_iff.mp hy1e with h' | h'
   · exact hw1N (h' ▸ hy1N)
   · exact hne (by rw [← h'])
 have hc_sum : (R0.filter (fun e => y1 ∈ e)).card + (Rmid.filter (fun e => y1 ∈ e)).card ≤ G.degree v - 2 := by
   have hdisj_y1 : Disjoint (R0.filter (fun e => y1 ∈ e)) (Rmid.filter (fun e => y1 ∈ e)) :=
     h0m.mono (filter_subset _ _) (filter_subset _ _)
   have hsub : R0.filter (fun e => y1 ∈ e) ∪ Rmid.filter (fun e => y1 ∈ e) ⊆ (outInc G v y1).erase e1 := by
     intro e he
     have hr : e ∈ rest ∧ y1 ∈ e := by
       rcases mem_union.mp he with h | h
       · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
       · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
     exact mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hr.1),
       mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr.1)), hr.2⟩⟩
   have hc := card_le_card hsub
   rw [card_union_of_disjoint hdisj_y1] at hc
   have he1_in_y1 : e1 ∈ outInc G v y1 := mem_filter.mpr ⟨he1_out, Sym2.mem_mk_right _ _⟩
   rw [card_erase_of_mem he1_in_y1, outInc_card_neighbor G v hy1N] at hc
   have hdeg := hMax y1; omega
 have hcm_spec : (G.degree v = 6 ∧ R0.card = 2 ∧ R1.card = 1 ∧ Rmid.card = 3) →
     (Rmid.filter (fun e => y1 ∈ e)).card ≤ 2 := by
   rintro ⟨_, _, _, hq3⟩
   rw [hRmid_eq] at hq3 ⊢
   exact card_filter_le_two_of_card_three EN y1 z1 hy1z1 hy1_minEN hq3
 exact antimagic_of_r2_d56_e01_one_core G v hMax hD1 hD2 w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   hy0N hy1N hz1N hy10 hz10 hy1z1 hAll hw0y0 hw1y1 hw1z1 rest R0 Rmid R1 hPart hz1_not hrest_card
   h0m h0_01 h01' hm_01 hm1 h01_1 hU (fun e he => (mem_filter.mp he).2) (fun e he => (mem_filter.mp he).2)
   (fun e he => (mem_filter.mp he).2) (by omega) (by omega) (by omega) (by omega) (by omega)
   hq_hi hnot550 hy0_R1 hy1_no_R1 hc_sum hcm_spec
lemma antimagic_of_r2_d56_e01_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v)
   (hD1 : 5 ≤ G.degree v) (hD2 : G.degree v ≤ 6)
   (w0 w1 : Fin n) (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v)
   (hAll : ∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v)
   (hadj01 : G.Adj w0 w1)
   (hd0 : 3 ≤ G.degree w0) (hd01 : G.degree w0 ≤ G.degree w1)
   (hs1 : 3 ≤ (G.neighborFinset w1 ∩ G.neighborFinset v).card)
   (hk_le : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1)) :
   Antimagic G := by
 classical
 let N := G.neighborFinset v
 let nw0 := G.neighborFinset w0 ∩ N
 let nw1 := G.neighborFinset w1 ∩ N
 have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
 obtain ⟨hd0_eq, hd1_eq, _, _, hklb⟩ := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
 have hs0_eq : nw0.card + 1 = G.degree w0 := by dsimp only [nw0, N] at hd0_eq ⊢; rw [if_pos hadj01] at hd0_eq; omega
 have hs1_eq : nw1.card + 1 = G.degree w1 := by dsimp only [nw1, N] at hd1_eq ⊢; rw [if_pos hadj01] at hd1_eq; omega
 have hs0_ge2 : 2 ≤ nw0.card := by omega
 have hs1_ge3 : 3 ≤ nw1.card := hs1
 have hs0_le_s1 : nw0.card ≤ nw1.card := by omega
 have hk_lb : nw0.card + nw1.card + 1 ≤ (outEdges G v).card := by
   change nw0.card + nw1.card + (if G.Adj w0 w1 then 1 else 0) ≤ (outEdges G v).card at hklb
   rw [if_pos hadj01] at hklb; omega
 by_cases hspec633 : G.degree v = 6 ∧ nw0.card = 3 ∧ nw1.card = 3 ∧ Disjoint nw0 nw1
 · rcases hspec633 with ⟨hD6, hs03, hs13, hdisj⟩
   by_cases hk8 : (outEdges G v).card ≤ 8
   · exact antimagic_of_r2_d6_spec4 G v hD6 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hadj01 hs03 hs13 hdisj hk8
   · have hd0_4 : G.degree w0 = 4 := by omega
     rw [hd0_4] at hk_le
     exact antimagic_of_r2_d6_spec23 G v hMax hD6 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hadj01 hs03 hs13 hdisj (by omega) (by omega)
 by_cases hspec550 : G.degree v = 6 ∧ nw0.card = 5 ∧ nw1.card = 5 ∧ (outEdges G v).card = 11
 · rcases hspec550 with ⟨hD6, hs05, hs15, hk11⟩
   exact antimagic_of_r2_d6_550 G v hMax hD6 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hadj01 hs05 hs15 hk11
 have hy0_ex : ∃ y0 ∈ nw0, 3 ≤ nw0.card → y0 ∈ nw1 := by
   by_cases hs03 : 3 ≤ nw0.card
   · have hne : (nw0 ∩ nw1).Nonempty := by
       by_cases hov : G.degree v < nw0.card + nw1.card
       · have hu := card_union_add_card_inter nw0 nw1
         have hsub : (nw0 ∪ nw1).card ≤ N.card := card_le_card (union_subset inter_subset_right inter_subset_right)
         rw [hNcard] at hsub; exact card_pos.mp (by omega)
       · have hnd : ¬ Disjoint nw0 nw1 := fun hd => hspec633 ⟨by omega, by omega, by omega, hd⟩
         rw [Finset.disjoint_iff_inter_eq_empty] at hnd
         exact nonempty_iff_ne_empty.mpr hnd
     obtain ⟨y0, hy0⟩ := hne
     exact ⟨y0, (mem_inter.mp hy0).1, fun _ => (mem_inter.mp hy0).2⟩
   · obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < nw0.card)
     exact ⟨y0, hy0, fun h => absurd h hs03⟩
 obtain ⟨y0, hy0_mem, hy0_ov⟩ := hy0_ex
 have hrem1_ge2 : 2 ≤ (nw1.erase y0).card := by
   by_cases hm : y0 ∈ nw1
   · rw [card_erase_of_mem hm]; omega
   · rw [erase_eq_of_notMem hm]; omega
 obtain ⟨S2, hS2_sub, hS2_card⟩ := exists_subset_card_eq hrem1_ge2
 obtain ⟨a1, a2, ha12, hS2_eq⟩ := card_eq_two.mp hS2_card
 let EN := (outEdges G v).filter (fun e => w0 ∉ e ∧ w1 ∉ e)
 have hy1z1_ex : ∃ y1 z1, y1 ∈ nw1.erase y0 ∧ z1 ∈ nw1.erase y0 ∧ y1 ≠ z1 ∧
     (EN.filter (fun e => y1 ∈ e)).card ≤ (EN.filter (fun e => z1 ∈ e)).card := by
   have ha1_m : a1 ∈ nw1.erase y0 := hS2_sub (by rw [hS2_eq]; simp)
   have ha2_m : a2 ∈ nw1.erase y0 := hS2_sub (by rw [hS2_eq]; simp)
   by_cases hle : (EN.filter (fun e => a1 ∈ e)).card ≤ (EN.filter (fun e => a2 ∈ e)).card
   · exact ⟨a1, a2, ha1_m, ha2_m, ha12, hle⟩
   · exact ⟨a2, a1, ha2_m, ha1_m, ha12.symm, by omega⟩
 obtain ⟨y1, z1, hy1_er, hz1_er, hy1z1, hy1_minEN⟩ := hy1z1_ex
 exact antimagic_of_r2_d56_e01_one_main G v hMax hD1 hD2 w0 w1 y0 y1 z1 hw0v hw1v hw01 hw0N hw1N
   (mem_inter.mp hy0_mem).2 (mem_inter.mp (mem_of_mem_erase hy1_er)).2 (mem_inter.mp (mem_of_mem_erase hz1_er)).2
   (ne_of_mem_erase hy1_er) (ne_of_mem_erase hz1_er) hy1z1 hAll hadj01
   (adj_of_mem_neighbor (mem_inter.mp hy0_mem).1)
   (adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hy1_er)).1)
   (adj_of_mem_neighbor (mem_inter.mp (mem_of_mem_erase hz1_er)).1)
   hd0 hd01 hs1 hk_le hspec550 hy0_ov hy1_minEN
end R2Delta56
section MainTheorem
lemma max_degree_ge_two {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v : Fin n) (hMax : ∀ u : Fin n, G.degree u ≤ G.degree v) :
   2 ≤ G.degree v := by
 by_contra hlt
 have hdv1 : G.degree v ≤ 1 := by omega
 have hne_ex : ∃ u : Fin n, u ≠ v := by
   by_cases hv0 : v.1 = 0
   · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
   · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
 obtain ⟨u, huv⟩ := hne_ex
 obtain ⟨p⟩ := hConn v u
 have hnb : ∃ u0 : Fin n, G.Adj v u0 := by
   cases p with
   | nil => exact absurd rfl huv
   | cons hadj _ => exact ⟨_, hadj⟩
 obtain ⟨u0, hvu0⟩ := hnb
 have hNv : G.neighborFinset v = {u0} := by
   have hsub : ({u0} : Finset (Fin n)) ⊆ G.neighborFinset v := by
     intro x hx; rw [mem_singleton] at hx; subst hx; exact mem_neighbor_of_adj hvu0
   have hcard : (G.neighborFinset v).card ≤ ({u0} : Finset (Fin n)).card := by
     rw [G.card_neighborFinset_eq_degree v, card_singleton]; exact hdv1
   exact (eq_of_subset_of_card_le hsub hcard).symm
 have hNu0 : G.neighborFinset u0 = {v} := by
   have hsub : ({v} : Finset (Fin n)) ⊆ G.neighborFinset u0 := by
     intro x hx; rw [mem_singleton] at hx; subst hx; exact mem_neighbor_of_adj hvu0.symm
   have hdu0 : G.degree u0 ≤ 1 := (hMax u0).trans hdv1
   have hcard : (G.neighborFinset u0).card ≤ ({v} : Finset (Fin n)).card := by
     rw [G.card_neighborFinset_eq_degree u0, card_singleton]; exact hdu0
   exact (eq_of_subset_of_card_le hsub hcard).symm
 have hrem_ne : ((Finset.univ : Finset (Fin n)) \ {v, u0}).Nonempty := by
   apply card_pos.mp
   have hsub : ({v, u0} : Finset (Fin n)) ⊆ Finset.univ := subset_univ _
   rw [card_sdiff, inter_eq_left.mpr hsub, card_univ, Fintype.card_fin]
   have hle2 : ({v, u0} : Finset (Fin n)).card ≤ 2 := card_le_two
   omega
 obtain ⟨z, hz⟩ := hrem_ne
 simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz
 obtain ⟨q⟩ := hConn v z
 have hstay : ∀ {a b : Fin n} (w : G.Walk a b), (a = v ∨ a = u0) → (b = v ∨ b = u0) := by
   intro a b w
   induction w with
   | nil => exact id
   | @cons x y c hxy _ ih =>
     intro hx
     apply ih
     rcases hx with rfl | rfl
     · right; have hy := mem_neighbor_of_adj hxy; rw [hNv, mem_singleton] at hy; exact hy
     · left; have hy := mem_neighbor_of_adj hxy; rw [hNu0, mem_singleton] at hy; exact hy
 rcases hstay q (Or.inl rfl) with hzv | hzu0
 · exact hz.1 hzv
 · exact hz.2 hzu0
lemma outEdges_card_ge_two_of_r2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (hConn : G.Connected) (v w0 w1 : Fin n)
   (hw0v : w0 ≠ v) (hw1v : w1 ≠ v) (hw01 : w0 ≠ w1)
   (hw0N : w0 ∉ G.neighborFinset v) (hw1N : w1 ∉ G.neighborFinset v) :
   2 ≤ (outEdges G v).card := by
 have hcross : ∀ {a b : Fin n} (w : G.Walk a b),
     (a ≠ w0 ∧ a ≠ w1) → (b = w0 ∨ b = w1) →
     ∃ x y : Fin n, (x ≠ w0 ∧ x ≠ w1) ∧ (y = w0 ∨ y = w1) ∧ G.Adj x y := by
   intro a b w
   induction w with
   | nil => intro ha hb; rcases hb with rfl | rfl; exact absurd rfl ha.1; exact absurd rfl ha.2
   | @cons a c b hac _ ih =>
     intro ha hb
     by_cases hc : c = w0 ∨ c = w1
     · exact ⟨a, c, ha, hc, hac⟩
     · exact ih ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩ hb
 obtain ⟨p⟩ := hConn v w0
 obtain ⟨x, y, hx, hy, hxy⟩ := hcross p ⟨hw0v.symm, hw1v.symm⟩ (Or.inl rfl)
 have hxv : x ≠ v := by
   intro h; subst h
   rcases hy with rfl | rfl
   · exact hw0N (mem_neighbor_of_adj hxy)
   · exact hw1N (mem_neighbor_of_adj hxy)
 have hyv : y ≠ v := by rcases hy with rfl | rfl; exact hw0v; exact hw1v
 have he1 : s(x, y) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hxy, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hxv rfl
   · exact hyv rfl
 let y' : Fin n := if y = w0 then w1 else w0
 have hy'_ne_y : y' ≠ y := by
   dsimp only [y']; rcases hy with rfl | rfl
   · simp [hw01.symm]
   · simp [hw01.symm, hw01]
 have hy'_ne_v : y' ≠ v := by dsimp only [y']; split_ifs <;> assumption
 have hy'_notN : y' ∉ G.neighborFinset v := by dsimp only [y']; split_ifs <;> assumption
 have hy'_ne_x : y' ≠ x := by dsimp only [y']; split_ifs; exact hx.2.symm; exact hx.1.symm
 have hwalk_nb : ∀ a b : Fin n, G.Walk a b → a ≠ b → ∃ z : Fin n, G.Adj a z := by
   intro a b w hab
   cases w with
   | nil => exact absurd rfl hab
   | cons hadj _ => exact ⟨_, hadj⟩
 obtain ⟨q⟩ := hConn y' v
 obtain ⟨z, hy'z⟩ := hwalk_nb y' v q hy'_ne_v
 have hzv : z ≠ v := fun h => hy'_notN (mem_neighbor_of_adj (h ▸ hy'z).symm)
 have he2 : s(y', z) ∈ outEdges G v := by
   simp only [outEdges, mem_sdiff, mem_edgeFinset, mem_incidenceFinset_iff]
   refine ⟨mem_edgeSet_of_adj hy'z, ?_⟩
   rintro ⟨_, hv⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
   · exact hy'_ne_v rfl
   · exact hzv rfl
 have hne_e : s(x, y) ≠ s(y', z) := by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
   · exact hy'_ne_x h1.symm
   · exact hy'_ne_y h2.symm
 have hsub : ({s(x, y), s(y', z)} : Finset (Sym2 (Fin n))) ⊆ outEdges G v := by
   intro e he; simp only [mem_insert, mem_singleton] at he
   rcases he with rfl | rfl; exact he1; exact he2
 have hc2 : ({s(x, y), s(y', z)} : Finset (Sym2 (Fin n))).card = 2 := by
   rw [card_insert_of_notMem (by simp [hne_e]), card_singleton]
 rw [← hc2]; exact card_le_card hsub
theorem hartsfield_r3_h1_main : OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H1 := by
 intro n G _ hConn hNotK2 hEx
 by_cases hn2 : n ≤ 2
 · exact antimagic_of_n_le_two hn2 G hConn hNotK2
 · have hn3 : 3 ≤ n := by omega
   have huniv : (Finset.univ : Finset (Fin n)).Nonempty := by
     refine ⟨⟨0, by omega⟩, mem_univ _⟩
   obtain ⟨v, _, hvMax⟩ := exists_max_image (Finset.univ : Finset (Fin n)) (fun u => G.degree u) huniv
   have hMax : ∀ u : Fin n, G.degree u ≤ G.degree v := fun u => hvMax u (mem_univ u)
   obtain ⟨v0, hv0⟩ := hEx
   have hv_hi : n ≤ G.degree v + 3 := by have := hMax v0; omega
   have hvN : v ∉ G.neighborFinset v := fun h => G.ne_of_adj (adj_of_mem_neighbor h) rfl
   have hv_lt : G.degree v < n := by
     have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := subset_univ _
     have hc := card_le_card hsub
     rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree v, card_univ, Fintype.card_fin] at hc
     omega
   have hD_ge2 : 2 ≤ G.degree v := max_degree_ge_two hn3 G hConn v hMax
   have hr_cases : G.degree v + 1 = n ∨ G.degree v + 2 = n ∨ G.degree v + 3 = n := by omega
   rcases hr_cases with hr0 | hr1 | hr2
   · exact antimagic_of_deg_eq_pred hn3 G v (by omega)
   · by_cases hD4 : 4 ≤ G.degree v
     · exact antimagic_of_r1_ge4 G hConn v hMax hr1 hD4
     · exact antimagic_of_tiny_r1 G hConn v hMax hr1 hD_ge2 (by omega)
   · let rem := (Finset.univ : Finset (Fin n)) \ insert v (G.neighborFinset v)
     have hrem_card : rem.card = 2 := by
       have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := subset_univ _
       rw [card_sdiff, inter_eq_left.mpr hsub, card_univ, Fintype.card_fin,
         card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree v]
       omega
     obtain ⟨a, b, hab, hrem_eq⟩ := card_eq_two.mp hrem_card
     have ha_rem : a ∈ rem := by rw [hrem_eq]; simp
     have hb_rem : b ∈ rem := by rw [hrem_eq]; simp
     have hpair : ∃ w0 w1 : Fin n, w0 ≠ v ∧ w1 ≠ v ∧ w0 ≠ w1 ∧
         w0 ∉ G.neighborFinset v ∧ w1 ∉ G.neighborFinset v ∧
         (∀ u : Fin n, u = v ∨ u = w0 ∨ u = w1 ∨ u ∈ G.neighborFinset v) ∧
         G.degree w0 ≤ G.degree w1 := by
       have hAll_ab : ∀ u : Fin n, u = v ∨ u = a ∨ u = b ∨ u ∈ G.neighborFinset v := by
         intro u
         by_cases hu : u ∈ insert v (G.neighborFinset v)
         · rcases mem_insert.mp hu with rfl | huN
           · exact Or.inl rfl
           · exact Or.inr (Or.inr (Or.inr huN))
         · have hurem : u ∈ rem := mem_sdiff.mpr ⟨mem_univ u, hu⟩
           rw [hrem_eq, mem_insert, mem_singleton] at hurem
           rcases hurem with rfl | rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr (Or.inl rfl))
       simp only [rem, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at ha_rem hb_rem
       by_cases hle : G.degree a ≤ G.degree b
       · exact ⟨a, b, ha_rem.1, hb_rem.1, hab, ha_rem.2, hb_rem.2, hAll_ab, hle⟩
       · refine ⟨b, a, hb_rem.1, ha_rem.1, hab.symm, hb_rem.2, ha_rem.2, ?_, by omega⟩
         intro u; rcases hAll_ab u with h | h | h | h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inl h)
         · exact Or.inr (Or.inr (Or.inr h))
     obtain ⟨w0, w1, hw0v, hw1v, hw01, hw0N, hw1N, hAll, hd01⟩ := hpair
     by_cases hD3 : G.degree v ≤ 3
     · exact antimagic_of_tiny_r2 G hConn v hMax w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hd01 hD_ge2 hD3
     · have hD4 : 4 ≤ G.degree v := by omega
       by_cases h21 : ∀ x ∈ G.neighborFinset v,
           G.degree w0 * (G.degree w0 + 1) <
             2 * (outEdges G v).card + (G.degree x - 1) * G.degree x
       · exact antimagic_of_r2_case21 G hConn v hMax hD4 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll hd01 h21
       · push Not at h21
         obtain ⟨x0, hx0N, hx0_le⟩ := h21
         have hk_le : 2 * (outEdges G v).card ≤ G.degree w0 * (G.degree w0 + 1) := by omega
         have hk_ge2 : 2 ≤ (outEdges G v).card :=
           outEdges_card_ge_two_of_r2 G hConn v w0 w1 hw0v hw1v hw01 hw0N hw1N
         have hd0_ge2 : 2 ≤ G.degree w0 := by
           by_contra hlt
           have hle1 : G.degree w0 ≤ 1 := by omega
           have hmul : G.degree w0 * (G.degree w0 + 1) ≤ 2 := by
             rcases (show G.degree w0 = 0 ∨ G.degree w0 = 1 by omega) with h | h <;> simp [h]
           omega
         have hcnt := r2_neighbor_counts G v w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
         dsimp only at hcnt
         by_cases hd0_eq2 : G.degree w0 = 2
         · have hk3_le : (outEdges G v).card ≤ 3 := by rw [hd0_eq2] at hk_le; omega
           have h01 : G.Adj w0 w1 := by
             by_contra hn01
             rw [if_neg hn01] at hcnt; omega
           rw [if_pos h01] at hcnt
           have hd1_eq2 : G.degree w1 = 2 := by omega
           have hk3 : (outEdges G v).card = 3 := by omega
           exact antimagic_of_r2_case22 G v hD4 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll h01 hd0_eq2 hd1_eq2 hk3
         · have hd0_ge3 : 3 ≤ G.degree w0 := by omega
           by_cases hD4_eq : G.degree v = 4
           · exact antimagic_of_r2_d4 G v hMax hD4_eq w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
               hd0_ge3 hd01 (outEdges G v).card (edgeFinset_card_eq_out_add_deg G v).symm
               ⟨x0, hx0N, hx0_le⟩
           · have hD5 : 5 ≤ G.degree v := by omega
             by_cases h26 : G.degree w0 = 3 ∧ G.degree w1 = 3 ∧ G.Adj w0 w1
             · have hk6 : (outEdges G v).card ≤ 6 := by rw [h26.1] at hk_le; omega
               by_cases hD10 : 10 ≤ G.degree v
               · exact antimagic_of_r2_case26_ge10 G v hD10 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                   h26.2.2 h26.1 h26.2.1 hk6
               · exact antimagic_of_r2_case26_d59 G v hD5 (by omega) w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                   h26.2.2 h26.1 h26.2.1 (outEdges G v).card (edgeFinset_card_eq_out_add_deg G v).symm hk6
             · have hs1_ge3 : 3 ≤ (G.neighborFinset w1 ∩ G.neighborFinset v).card := by
                 by_contra hlt
                 by_cases h01 : G.Adj w0 w1
                 · rw [if_pos h01] at hcnt
                   exact h26 ⟨by omega, by omega, h01⟩
                 · rw [if_neg h01] at hcnt; omega
               by_cases hD6 : G.degree v ≤ 6
               · by_cases h01 : G.Adj w0 w1
                 · exact antimagic_of_r2_d56_e01_one G v hMax hD5 hD6 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                     h01 hd0_ge3 hd01 hs1_ge3 hk_le
                 · exact antimagic_of_r2_d56_e01_zero G v hMax hD5 hD6 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                     h01 hd0_ge3 hd01 hk_le
               · have hD7 : 7 ≤ G.degree v := by omega
                 by_cases hs1_3 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 3
                 · exact antimagic_of_r2_case25_ge7 G v hMax hD7 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                     hd0_ge3 hd01 hs1_3 hk_le
                 · by_cases hs1_4 : (G.neighborFinset w1 ∩ G.neighborFinset v).card = 4
                   · exact antimagic_of_r2_case24_ge7 G v hMax hD7 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                       hd0_ge3 hd01 hs1_4 hk_le
                   · exact antimagic_of_r2_case23_ge7 G v hMax hD7 w0 w1 hw0v hw1v hw01 hw0N hw1N hAll
                       hd0_ge3 hd01 (by omega)
end MainTheorem
end OMA.HartsfieldR3H1
theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H1 :=
 OMA.HartsfieldR3H1.hartsfield_r3_h1_main
