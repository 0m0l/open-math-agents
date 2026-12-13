import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H4_R1

/-! Adapted from merged Apache-2.0 proofs in this repository:
   proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H2.lean
-/

namespace TailCertificate

open SimpleGraph AlspachConjecture
open scoped Classical

private abbrev K (n : Nat) := completeGraph (Fin n)

private def matchSubgraph (n : Nat) (hn : Even n) (hpos : 0 < n) : (K n).Subgraph where
  verts := Set.univ
  Adj u v := u.val + n / 2 = v.val ∨ v.val + n / 2 = u.val
  adj_sub {u v} h := by
    intro heq
    subst heq
    obtain ⟨r, hr⟩ := hn
    omega
  edge_vert _ := trivial
  symm := ⟨fun _ _ h => Or.symm h⟩

private theorem matchSubgraph_perfect (n : Nat) (hn : Even n) (hpos : 0 < n) :
    (matchSubgraph n hn hpos).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  obtain ⟨r, hr⟩ := hn
  intro v
  by_cases hv : v.val < n / 2
  · refine ⟨⟨v.val + n / 2, by omega⟩, Or.inl rfl, ?_⟩
    intro y hy
    ext
    rcases hy with h | h <;> dsimp at h ⊢ <;> omega
  · refine ⟨⟨v.val - n / 2, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
    intro y hy
    ext
    rcases hy with h | h <;> dsimp at h ⊢ <;> omega

private def chain {n : Nat} (a b : Fin n) : List (Fin n) → Bool
  | [] => a != b
  | x::xs => (a != x) && chain x b xs

private def trail {n : Nat} (a b : Fin n) : (l : List (Fin n)) → chain a b l = true → (K n).Walk a b
  | [], h => .cons (by simpa [chain] using h) .nil
  | x::xs, h => .cons (by simpa [chain] using (Bool.and_eq_true_iff.mp h).1)
      (trail x b xs ((Bool.and_eq_true_iff.mp h).2))

private def arcs {n : Nat} (a b : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => [(a,b)]
  | x::xs => (a,x)::arcs x b xs

private lemma trail_length {n : Nat} (a b : Fin n) (l : List (Fin n)) (h) :
    (trail a b l h).length=l.length+1 := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [trail,ih]

private lemma trail_support {n : Nat} (a b : Fin n) (l : List (Fin n)) (h) :
    (trail a b l h).support=a::(l++[b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [trail,ih]

private lemma trail_edges {n : Nat} (a b : Fin n) (l : List (Fin n)) (h) :
    (trail a b l h).edges=(arcs a b l).map (fun p => s(p.1,p.2)) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [trail,arcs,ih]

private abbrev Code (n : Nat) := Fin n × List (Fin n)

private def good {n : Nat} (c : Code n) : Bool :=
  chain c.1 c.1 c.2 && decide ((c.2++[c.1]).Nodup) && decide (3≤c.2.length+1)

private def cyc {n : Nat} (c : Code n) (h : good c=true) : Cycle (K n) := by
  have facts := Bool.and_eq_true_iff.mp h
  have hface := Bool.and_eq_true_iff.mp facts.1
  refine ⟨c.1, trail c.1 c.1 c.2 hface.1, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩⟩
  · apply (Walk.isPath_def _).mpr
    rw [Walk.support_tail_of_not_nil _ (by simp [← Walk.length_eq_zero_iff,trail_length]),trail_support]
    simpa using of_decide_eq_true hface.2
  · rw [trail_length]
    exact of_decide_eq_true facts.2

private lemma cyc_length {n : Nat} (c : Code n) (h : good c=true) :
    (cyc c h).length=c.2.length+1 := trail_length ..

private lemma cyc_edges {n : Nat} (c : Code n) (h : good c=true) :
    (cyc c h).edges=(arcs c.1 c.1 c.2).map (fun p => s(p.1,p.2)) := trail_edges ..

private def key {n : Nat} (p : Fin n × Fin n) :=
  Nat.pair (min p.1.val p.2.val) (max p.1.val p.2.val)

private theorem key_iff {n : Nat} (p q : Fin n × Fin n) :
    key p=key q ↔ s(p.1,p.2)=s(q.1,q.2) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [key,Nat.pair_eq_pair,Sym2.eq_iff,Fin.ext_iff]
  omega

private def bitmap {n : Nat} : List (Fin n × Fin n) → Nat
  | [] => 0
  | p::ps => (1 <<< key p) ||| bitmap ps

private lemma read_bitmap {n : Nat} (ps : List (Fin n × Fin n)) (q : Fin n × Fin n) :
    (bitmap ps).testBit (key q)=true ↔ s(q.1,q.2) ∈ ps.map (fun p => s(p.1,p.2)) := by
  induction ps with
  | nil => simp [bitmap]
  | cons p ps ih =>
    rw [bitmap,Nat.testBit_or,Bool.or_eq_true_iff]
    have bit : (1 <<< key p).testBit (key q) = decide (key p=key q) := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    rw [bit, decide_eq_true_eq, key_iff,ih,List.map_cons,List.mem_cons]
    exact or_congr_left eq_comm

private def pack {n : Nat} : List (Code n) → Option Nat
  | [] => some 0
  | c::cs => do
    let rest ← pack cs
    let b := bitmap (arcs c.1 c.1 c.2)
    if good c && (b &&& rest == 0) then some (b ||| rest) else none

private lemma packed {n : Nat} (cs : List (Code n)) (k : Nat) (hc : pack cs=some k) :
    ∃ C : Multiset (Cycle (K n)), lengths C = ((cs.map fun c => c.2.length+1) : List Nat) ∧
      ∀ q : Fin n × Fin n, (C.filter fun c => s(q.1,q.2) ∈ c.edges).card =
        (k.testBit (key q)).toNat := by
  classical
  induction cs generalizing k with
  | nil =>
    have z : k=0 := by simpa [pack,eq_comm] using hc
    exact ⟨0,rfl,fun q => by simp [z]⟩
  | cons c cs ih =>
    cases h : pack cs with
    | none => simp [pack,h] at hc
    | some r =>
      let bits := bitmap (arcs c.1 c.1 c.2)
      have facts : (good c=true ∧ bits &&& r=0) ∧ bits ||| r=k := by
        simpa [pack,h,bits] using hc
      obtain ⟨⟨cgood,dis⟩,get'⟩ := facts
      have get := get'.symm
      obtain ⟨C,lens,count⟩ := ih r h
      refine ⟨cyc c cgood ::ₘ C,?_,?_⟩
      · simpa [lengths,cyc_length] using congrArg (Multiset.cons (c.2.length+1)) lens
      · intro q
        have mem : s(q.1,q.2) ∈ (cyc c cgood).edges ↔ bits.testBit (key q)=true := by
          rw [cyc_edges]; exact (read_bitmap _ _).symm
        have distinct := congrArg (fun m : Nat => m.testBit (key q)) dis
        rw [get,Nat.testBit_or]
        by_cases own : bits.testBit (key q)=true
        · have zero : r.testBit (key q)=false := by simpa [own] using distinct
          rw [Multiset.filter_cons_of_pos (p:=fun v : Cycle (K n) => s(q.1,q.2) ∈ v.edges) C (mem.mpr own),Multiset.card_cons,count]
          simp [own,zero]
        · rw [Multiset.filter_cons_of_neg (p:=fun v : Cycle (K n) => s(q.1,q.2) ∈ v.edges) C (fun e => own (mem.mp e)),count]
          simp [own]


private def smallAdj {n : ℕ} [NeZero n] (w : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ ((1 ≤ (a-b).val ∧ (a-b).val ≤ w) ∨ (1 ≤ (b-a).val ∧ (b-a).val ≤ w))

private def diamAdj {n : ℕ} (a b : Fin n) : Prop :=
  a.val + n/2 = b.val ∨ b.val + n/2 = a.val

private theorem smallIff {n : ℕ} [NeZero n] (w : ℕ) (a b : Fin n) :
    (circulantGraph {d : Fin n | d.val ∈ Finset.Icc 1 w}).Adj a b ↔ smallAdj w a b := by
  change (_ ∧ (_ ∈ Finset.Icc 1 w ∨ _ ∈ Finset.Icc 1 w)) ↔ _
  simp only [Finset.mem_Icc, smallAdj]

private def FiniteGoal (n : Nat) (S : Finset Nat) [NeZero n] (m : Multiset Nat) : Prop :=
  let G := circulantGraph {d : Fin n | d.val ∈ S}
  let R := fun (g : SimpleGraph (Fin n)) (b : Multiset Nat) =>
    ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = b
  ∃ J : (K n).Subgraph, J.IsPerfectMatching ∧ G ≤ K n \ J.spanningCoe ∧
    R ((K n \ J.spanningCoe) \ G) m

private theorem certify {n w : Nat} [NeZero n] (hn : Even n) (mask : Nat)
    (cs : List (Code n)) (ok : pack cs = some mask) {m : Multiset Nat}
    (hl : (↑(cs.map fun c => c.2.length+1) : Multiset Nat) = m)
    (dis : ∀ a b : Fin n, smallAdj w a b → ¬ diamAdj a b)
    (bits : ∀ a b : Fin n, (a ≠ b ∧ ¬ diamAdj a b ∧ ¬ smallAdj w a b) ↔
      mask.testBit (key (a,b)) = true) : FiniteGoal n (Finset.Icc 1 w) m := by
  classical
  let J := matchSubgraph n hn (NeZero.pos n)
  let G := circulantGraph {d : Fin n | d.val ∈ Finset.Icc 1 w}
  let H := (K n \ J.spanningCoe) \ G
  obtain ⟨C, hlens, hcnt⟩ := packed _ _ ok
  have hlen := hlens.trans hl
  have hadj (a b : Fin n) : H.Adj a b ↔ mask.testBit (key (a,b)) = true := by
    change ((a ≠ b ∧ ¬ diamAdj a b) ∧ ¬ G.Adj a b) ↔ _
    rw [← bits, smallIff]
    tauto
  have hsub : ∀ c ∈ C, ∀ e ∈ c.walk.edges, e ∈ H.edgeSet := by
    intro c hc e he
    induction e using Sym2.ind with
    | _ a b =>
      have hpos_card : 0 < (C.filter fun v => s(a,b) ∈ v.edges).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨c, Multiset.mem_filter.mpr ⟨hc, he⟩⟩
      rw [hcnt (a,b)] at hpos_card
      have htb : mask.testBit (key (a,b)) = true := by
        cases hb : mask.testBit (key (a,b)) <;> simp_all
      exact (hadj a b).mpr htb
  let lift : ∀ c : Cycle (K n), (∀ e ∈ c.walk.edges, e ∈ H.edgeSet) → Cycle H := fun c hc =>
    ⟨c.base, c.walk.transfer H hc, by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      have hc' := Walk.isCycle_iff_isPath_tail_and_le_length.mp c.isCycle
      constructor
      · rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by
            have := hc'.2; rw [← Walk.length_eq_zero_iff, Walk.length_transfer]; omega),
          Walk.support_transfer]
        have hp := (Walk.isPath_def _).mp hc'.1
        rw [Walk.support_tail_of_not_nil _ (by
            have := hc'.2; rw [← Walk.length_eq_zero_iff]; omega)] at hp
        exact hp
      · rw [Walk.length_transfer]
        exact hc'.2⟩
  let D : Multiset (Cycle H) := C.attach.map fun c => lift c.1 (hsub c.1 c.2)
  refine ⟨J, matchSubgraph_perfect n hn _, fun {a b} he => ⟨he.ne, dis a b ((smallIff w a b).mp he)⟩, D, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have htb : mask.testBit (key (a,b)) = true := (hadj a b).mp hab
      have hcard : (D.filter fun d => s(a,b) ∈ d.edges).card =
          (C.filter fun c => s(a,b) ∈ c.edges).card := by
        dsimp only [D]
        rw [Multiset.filter_map, Multiset.card_map]
        have h1 : C.attach.filter ((fun d : Cycle H => s(a,b) ∈ d.edges) ∘
            fun c : {x // x ∈ C} => lift c.1 (hsub c.1 c.2)) =
            C.attach.filter (fun c : {x // x ∈ C} => s(a,b) ∈ c.1.edges) := by
          apply Multiset.filter_congr
          intro c _
          change s(a,b) ∈ (c.1.walk.transfer H (hsub c.1 c.2)).edges ↔ s(a,b) ∈ c.1.walk.edges
          rw [Walk.edges_transfer]
        rw [h1]
        have hattach : (C.filter fun c => s(a,b) ∈ c.edges) =
            (C.attach.filter fun c : {x // x ∈ C} => s(a,b) ∈ c.1.edges).map Subtype.val := by
          conv_lhs => rw [← Multiset.attach_map_val C]
          rw [Multiset.filter_map]
          rfl
        rw [hattach, Multiset.card_map]
      rw [hcard, hcnt (a,b), htb]
      rfl
  · have hlenD : lengths D = lengths C := by
      dsimp only [lengths, D]
      rw [Multiset.map_map]
      have hfn : ((fun d : Cycle H => d.length) ∘ fun c : {x // x ∈ C} => lift c.1 (hsub c.1 c.2)) =
          fun c : {x // x ∈ C} => c.1.length := by
        funext c
        exact Walk.length_transfer c.1.walk (hsub c.1 c.2)
      rw [hfn]
      conv_rhs => rw [← Multiset.attach_map_val C]
      rw [Multiset.map_map]
      rfl
    exact hlenD.trans hlen

private def rows22 : List (Code 22) := [
  (0, [5, 12]),
  (1, [6, 13]),
  (2, [7, 14]),
  (3, [8, 15]),
  (4, [9, 16]),
  (5, [10, 17]),
  (6, [11, 18]),
  (7, [12, 19]),
  (8, [13, 20]),
  (9, [14, 21]),
  (10, [15, 0]),
  (11, [16, 1]),
  (12, [17, 2]),
  (13, [18, 3]),
  (14, [19, 4]),
  (15, [20, 5]),
  (16, [21, 6]),
  (17, [0, 7]),
  (18, [1, 8]),
  (19, [2, 9]),
  (20, [3, 10]),
  (21, [4, 11]),
  (0, [16, 10, 4, 17, 1, 7, 13, 19, 3, 9, 15, 21, 5, 11, 20, 14, 8, 2, 18, 12, 6]),
  (0, [8, 16, 2, 10, 18, 4, 12, 20, 6, 14, 1, 15, 7, 21, 13, 5, 19, 11, 3, 17, 9]),
  (0, [13, 4, 20, 7, 16, 3, 12, 21, 8, 17, 11, 2, 15, 6, 19, 10, 1, 9, 18, 5, 14])]

set_option maxHeartbeats 4000000 in
private theorem finite22 : FiniteGoal 22 (Finset.Icc 1 4)
    (Multiset.replicate 22 3 + Multiset.replicate 3 22) := by
  apply certify (by decide) 738377289043967537494868174479936237756426842088540187048875673079471445983133725790668844494787095414704572532926394222341542906358136832 rows22
  · decide
  · rfl
  · unfold smallAdj diamAdj
    decide
  · unfold smallAdj diamAdj
    decide

private def rows28 : List (Code 28) := [
  (0, [8, 17]),
  (1, [9, 18]),
  (2, [10, 19]),
  (3, [11, 20]),
  (4, [12, 21]),
  (5, [13, 22]),
  (6, [14, 23]),
  (7, [15, 24]),
  (8, [16, 25]),
  (9, [17, 26]),
  (10, [18, 27]),
  (11, [19, 0]),
  (12, [20, 1]),
  (13, [21, 2]),
  (14, [22, 3]),
  (15, [23, 4]),
  (16, [24, 5]),
  (17, [25, 6]),
  (18, [26, 7]),
  (19, [27, 8]),
  (20, [0, 9]),
  (21, [1, 10]),
  (22, [2, 11]),
  (23, [3, 12]),
  (24, [4, 13]),
  (25, [5, 14]),
  (26, [6, 15]),
  (27, [7, 16]),
  (0, [13, 3, 21, 11, 1, 19, 9, 25, 7, 17, 27, 15, 5, 23, 10, 20, 2, 12, 22, 4, 14, 24, 8, 26, 16, 6, 18]),
  (0, [16, 4, 20, 5, 17, 1, 13, 25, 15, 3, 19, 7, 23, 11, 24, 6, 22, 10, 26, 14, 2, 18, 8, 21, 9, 27, 12]),
  (0, [10, 25, 12, 24, 9, 22, 7, 20, 8, 23, 13, 26, 11, 27, 14, 1, 16, 3, 18, 5, 21, 6, 19, 4, 17, 2, 15])]

set_option maxHeartbeats 4000000 in
private theorem finite28 : FiniteGoal 28 (Finset.Icc 1 7)
    (Multiset.replicate 28 3 + Multiset.replicate 3 28) := by
  apply certify (by decide) 2937697464629975663581260398513714823403258124621956712516878750312447081638036499690424844827073939473209897615335416658686485201826136813839784548939429936757600354028778425220112401014419182465901037210543221206484969848832 rows28
  · decide
  · rfl
  · unfold smallAdj diamAdj
    decide
  · unfold smallAdj diamAdj
    decide

end TailCertificate

open TailCertificate

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H4_R1.H3]
  intro n ev hn inst w hw total
  change FiniteGoal n (if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w) _
  obtain ⟨m, hm⟩ := ev
  rcases hw with rfl | rfl
  · obtain rfl : n = 22 := by omega
    simpa only [if_neg (by decide : ¬ (4 = 5 ∨ 4 = 6)), one_mul, zero_mul,
      Multiset.replicate_zero, add_zero] using finite22
  · obtain rfl : n = 28 := by omega
    simpa only [if_neg (by decide : ¬ (7 = 5 ∨ 7 = 6)), one_mul, zero_mul,
      Multiset.replicate_zero, add_zero] using finite28
