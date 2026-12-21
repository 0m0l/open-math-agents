import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1
import Mathlib

/-!
# A 26-vertex bound when there is no 5-cycle

The step assumes a connected bridgeless 4-regular triangle-free graph whose
4-cycles are degenerate, with no 8-cycle, diameter at least 4, no free
non-adjacent involution, and at least 22 vertices. If the graph also has no
5-cycle, the Moore count from one edge gives at least 26 vertices. The cycle
of length `2 ^ k` stays open, split by whether a 5-cycle is present.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: bf612074-7a4a-49d8-956e-722b6dfaa46b
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1

open SimpleGraph Finset

/-- The same graph, with a 5-cycle, still on at least 22 vertices. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    22 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- The same graph with no 5-cycle. The order bound is then 26. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    26 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ¬ cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem copy_of_periodic {X : Type} (K : SimpleGraph X) (N : ℕ) (hN : 2 ≤ N) (d : ℕ → X)
    (hper : ∀ n, d (n + N) = d n) (hadj : ∀ n, K.Adj (d n) (d (n + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t2 : Fin N, (t2 - t).val = 1 → K.Adj (d t.val) (d t2.val) := by
    intro t t2 h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht2 := t2.isLt
    by_cases hs : N - t.val + t2.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t2.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t2.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t2.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t2.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t2.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t2 h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t2 t h).symm
    · exact step t t2 h
  · intro t t2 h
    change d t.val = d t2.val at h
    exact Fin.ext (hinj _ _ t.isLt t2.isLt h)

lemma copy_five {W : Type} (H : SimpleGraph W) (a b c d e : W)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) (h5 : H.Adj e a)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : cycleGraph 5 ⊑ H := by
  apply copy_of_periodic H 5 (by omega)
    (fun n => if n % 5 = 0 then a else if n % 5 = 1 then b else if n % 5 = 2 then c
      else if n % 5 = 3 then d else e)
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    have hen : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    obtain h | h | h | h | h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      omega
    all_goals simp [hen, h, h1, h2, h3, h4, h5]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

lemma girth5_card_ge_17 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) : 17 ≤ Fintype.card W := by
  classical
  obtain ⟨v0⟩ := hne
  let N1 := H.neighborFinset v0
  have hN1 : N1.card = 4 := by rw [card_neighborFinset_eq_degree, hdeg v0]
  have hv0N : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  have hindep : ∀ a ∈ N1, ∀ b ∈ N1, a ≠ b → ¬ H.Adj a b := by
    intro a ha b hb hneab hab
    have hva := (H.mem_neighborFinset v0 a).mp ha
    have hvb := (H.mem_neighborFinset v0 b).mp hb
    exact absurd hvb.symm (htf v0 a b hva hab)
  let B := insert v0 N1
  have hB : B.card = 5 := by rw [card_insert_of_notMem hv0N, hN1]
  let E : W → Finset W := fun u => H.neighborFinset u \ B
  have hE : ∀ u ∈ N1, (E u).card = 3 := by
    intro u hu
    have hv0u : H.Adj v0 u := (H.mem_neighborFinset v0 u).mp hu
    have honly : H.neighborFinset u ∩ B = {v0} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwB⟩ := mem_inter.mp hw
        have huw := (H.mem_neighborFinset u w).mp hwN
        have hwEq : w = v0 := by
          rcases mem_insert.mp hwB with rfl | hwN1
          · rfl
          · exact absurd huw (hindep u hu w hwN1 (H.ne_of_adj huw))
        exact mem_singleton.mpr hwEq
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(H.mem_neighborFinset u v0).mpr hv0u.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (H.neighborFinset u) B
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg u] at hadd
    omega
  have hdisj : (N1 : Set W).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne12
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (H.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (H.mem_neighborFinset u2 w).mp h2.1
    have hv1 := (H.mem_neighborFinset v0 u1).mp hu1
    have hv2 := (H.mem_neighborFinset v0 u2).mp hu2
    rcases hsq v0 u1 w u2 hv1 hu1w hu2w.symm hv2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_self _ _)
    · exact hne12 h
  have hdisjB : Disjoint B (N1.biUnion E) := by
    rw [Finset.disjoint_left]
    intro w hwB hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwB
  have hbi : (N1.biUnion E).card = 12 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ u ∈ N1, (E u).card = ∑ _u ∈ N1, 3 :=
      sum_congr rfl fun u hu => hE u hu
    rw [hsum, sum_const, smul_eq_mul, hN1]
  have hle := card_le_univ (B ∪ N1.biUnion E)
  rw [card_union_of_disjoint hdisjB, hB, hbi] at hle
  omega

lemma girth6_card_ge_26 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H) : 26 ≤ Fintype.card W := by
  classical
  obtain ⟨u⟩ := hne
  have hNu : (H.neighborFinset u).card = 4 := by rw [card_neighborFinset_eq_degree, hdeg u]
  have hpos : 0 < (H.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv
  let A := (H.neighborFinset u).erase v
  let B := (H.neighborFinset v).erase u
  have hA : A.card = 3 := by
    rw [card_erase_of_mem hv, card_neighborFinset_eq_degree, hdeg u]
  have hB : B.card = 3 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hdeg v]
  have hune : u ≠ v := H.ne_of_adj huv
  have hAu : u ∉ A := by simp [A]
  have hAv : v ∉ A := by intro h; exact (mem_erase.mp h).1 rfl
  have hBu : u ∉ B := by intro h; exact (mem_erase.mp h).1 rfl
  have hBv : v ∉ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have huw := (H.mem_neighborFinset u w).mp (mem_of_mem_erase hwA)
    have hvw := (H.mem_neighborFinset v w).mp (mem_of_mem_erase hwB)
    exact absurd huw.symm (htf u v w huv hvw)
  have hAind : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ H.Adj a a' := by
    intro a ha a' ha' hneaa haa
    have hua := (H.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hua' := (H.mem_neighborFinset u a').mp (mem_of_mem_erase ha')
    exact absurd hua'.symm (htf u a a' hua haa)
  have hBind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ¬ H.Adj b b' := by
    intro b hb b' hb' hnebb hbb
    have hvb := (H.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have hvb' := (H.mem_neighborFinset v b').mp (mem_of_mem_erase hb')
    exact absurd hvb'.symm (htf v b b' hvb hbb)
  have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := by
    intro a ha b hb hab
    have hua := (H.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (H.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    rcases hsq u a b v hua hab hvb.symm huv.symm with h | h
    · exact absurd h.symm (mem_erase.mp hb).1
    · exact absurd h (mem_erase.mp ha).1
  let S0 := insert u (insert v (A ∪ B))
  have hvAB : v ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hAv h
    · exact hBv h
  have hmid : (insert v (A ∪ B)).card = 7 := by
    rw [card_insert_of_notMem hvAB, card_union_of_disjoint hAB, hA, hB]
  have huS : u ∉ insert v (A ∪ B) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hune h
    · rcases mem_union.mp h with h | h
      · exact hAu h
      · exact hBu h
  have hS0 : S0.card = 8 := by rw [card_insert_of_notMem huS, hmid]
  have honlyA : ∀ a ∈ A, H.neighborFinset a ∩ S0 = {u} := by
    intro a ha
    have hua : H.Adj u a := (H.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    ext w
    constructor
    · intro hw
      have ⟨hwN, hwS⟩ := mem_inter.mp hw
      have haw := (H.mem_neighborFinset a w).mp hwN
      have hwEq : w = u := by
        rcases mem_insert.mp hwS with hwu | hwRest
        · exact hwu
        rcases mem_insert.mp hwRest with hwv | hwAB
        · rw [hwv] at haw
          exact absurd hua.symm (htf u v a huv haw.symm)
        rcases mem_union.mp hwAB with hwA | hwB
        · exact absurd haw (hAind a ha w hwA (H.ne_of_adj haw))
        · exact absurd haw (hnoAB a ha w hwB)
      exact mem_singleton.mpr hwEq
    · intro hw
      rw [mem_singleton.mp hw]
      exact mem_inter.mpr ⟨(H.mem_neighborFinset a u).mpr hua.symm, mem_insert_self _ _⟩
  have honlyB : ∀ b ∈ B, H.neighborFinset b ∩ S0 = {v} := by
    intro b hb
    have hvb : H.Adj v b := (H.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    ext w
    constructor
    · intro hw
      have ⟨hwN, hwS⟩ := mem_inter.mp hw
      have hbw := (H.mem_neighborFinset b w).mp hwN
      have hwEq : w = v := by
        rcases mem_insert.mp hwS with hwu | hwRest
        · rw [hwu] at hbw
          exact absurd hvb.symm (htf v u b huv.symm hbw.symm)
        rcases mem_insert.mp hwRest with hwv | hwAB
        · exact hwv
        rcases mem_union.mp hwAB with hwA | hwB
        · exact absurd hbw.symm (hnoAB w hwA b hb)
        · exact absurd hbw (hBind b hb w hwB (H.ne_of_adj hbw))
      exact mem_singleton.mpr hwEq
    · intro hw
      rw [mem_singleton.mp hw]
      exact mem_inter.mpr ⟨(H.mem_neighborFinset b v).mpr hvb.symm,
        mem_insert_of_mem (mem_insert_self _ _)⟩
  let EA : W → Finset W := fun a => H.neighborFinset a \ S0
  let EB : W → Finset W := fun b => H.neighborFinset b \ S0
  have hEA : ∀ a ∈ A, (EA a).card = 3 := by
    intro a ha
    have hadd := card_inter_add_card_sdiff (H.neighborFinset a) S0
    dsimp [EA]
    rw [honlyA a ha, card_singleton, card_neighborFinset_eq_degree, hdeg a] at hadd
    omega
  have hEB : ∀ b ∈ B, (EB b).card = 3 := by
    intro b hb
    have hadd := card_inter_add_card_sdiff (H.neighborFinset b) S0
    dsimp [EB]
    rw [honlyB b hb, card_singleton, card_neighborFinset_eq_degree, hdeg b] at hadd
    omega
  have hdisjA : (A : Set W).PairwiseDisjoint EA := by
    intro a1 ha1 a2 ha2 hne12
    change Disjoint (EA a1) (EA a2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have ha1w := (H.mem_neighborFinset a1 w).mp h1.1
    have ha2w := (H.mem_neighborFinset a2 w).mp h2.1
    have hua1 := (H.mem_neighborFinset u a1).mp (mem_of_mem_erase ha1)
    have hua2 := (H.mem_neighborFinset u a2).mp (mem_of_mem_erase ha2)
    rcases hsq u a1 w a2 hua1 ha1w ha2w.symm hua2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_self _ _)
    · exact hne12 h
  have hdisjB : (B : Set W).PairwiseDisjoint EB := by
    intro b1 hb1 b2 hb2 hne12
    change Disjoint (EB b1) (EB b2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hb1w := (H.mem_neighborFinset b1 w).mp h1.1
    have hb2w := (H.mem_neighborFinset b2 w).mp h2.1
    have hvb1 := (H.mem_neighborFinset v b1).mp (mem_of_mem_erase hb1)
    have hvb2 := (H.mem_neighborFinset v b2).mp (mem_of_mem_erase hb2)
    rcases hsq v b1 w b2 hvb1 hb1w hb2w.symm hvb2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))
    · exact hne12 h
  have hdisjAB : Disjoint (A.biUnion EA) (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hwA
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwB
    have haw := (H.mem_neighborFinset a w).mp (mem_sdiff.mp hwa).1
    have hbw := (H.mem_neighborFinset b w).mp (mem_sdiff.mp hwb).1
    have hua := (H.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (H.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have hwu : w ≠ u := fun h => (mem_sdiff.mp hwa).2 (by rw [h]; exact mem_insert_self _ _)
    have hwv : w ≠ v := fun h => (mem_sdiff.mp hwa).2
      (by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
    have hab : a ≠ b := fun h => (Finset.disjoint_left.mp hAB) ha (by rw [h]; exact hb)
    have hav : a ≠ v := fun h => hAv (by rw [← h]; exact ha)
    have hbu : b ≠ u := fun h => hBu (by rw [← h]; exact hb)
    exact h5 (copy_five H u a w b v hua haw hbw.symm hvb.symm huv.symm
      hua.ne hwu.symm hbu.symm hune haw.ne hab hav hbw.ne.symm hwv hvb.ne.symm)
  have hS0A : Disjoint S0 (A.biUnion EA) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hS0B : Disjoint S0 (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbiA : (A.biUnion EA).card = 9 := by
    rw [card_biUnion hdisjA]
    have hsum : ∑ a ∈ A, (EA a).card = ∑ _a ∈ A, 3 := sum_congr rfl fun a ha => hEA a ha
    rw [hsum, sum_const, smul_eq_mul, hA]
  have hbiB : (B.biUnion EB).card = 9 := by
    rw [card_biUnion hdisjB]
    have hsum : ∑ b ∈ B, (EB b).card = ∑ _b ∈ B, 3 := sum_congr rfl fun b hb => hEB b hb
    rw [hsum, sum_const, smul_eq_mul, hB]
  have hrest : Disjoint (S0 ∪ A.biUnion EA) (B.biUnion EB) := by
    rw [disjoint_union_left]
    exact ⟨hS0B, hdisjAB⟩
  have hle := card_le_univ (S0 ∪ A.biUnion EA ∪ B.biUnion EB)
  rw [card_union_of_disjoint hrest, card_union_of_disjoint hS0A, hS0, hbiA, hbiB] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1.H1 := by
  intro hasFive noFive W H _ _ hconn hdeg hbridge htf hsq h8 hdiam h22 hinv
  have hne : Nonempty W := hconn.nonempty
  by_cases h5 : cycleGraph 5 ⊑ H
  · exact hasFive W H hconn hdeg hbridge htf hsq h8 hdiam h22 hinv h5
  · have h26 := girth6_card_ge_26 H hne hdeg hsq htf h5
    exact noFive W H hconn hdeg hbridge htf hsq h8 hdiam h26 hinv h5

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1
