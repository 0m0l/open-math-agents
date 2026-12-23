import OMAStatements.S_mo_323474
import Mathlib

-- Credit: @pankajarm
-- Edge sets and masks are transported to Finsets of bits; the merge map becomes the image under
-- the representative map, so it is functorial, and d^2 = 0 follows from the sign rule.

open OMA.S_mo_323474

namespace X410

/-! ### Lists and bits -/

lemma sumInt_acc {α : Type} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

lemma sumInt_eq {α : Type} (l : List α) (f : α → ℤ) : sumInt l f = (l.map f).sum := by
  unfold sumInt; rw [sumInt_acc]; simp

lemma sumInt_range (N : ℕ) (f : ℕ → ℤ) :
    sumInt (List.range N) f = ∑ i ∈ Finset.range N, f i := by
  rw [sumInt_eq, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

lemma sumInt_finRange (N : ℕ) (f : Fin N → ℤ) :
    sumInt (List.finRange N) f = ∑ i, f i := by
  rw [sumInt_eq, Fin.sum_univ_def]

lemma length_filter_finRange (n : ℕ) (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter (fun i => p i = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp

lemma length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length =
      ((Finset.range n).filter (fun i => p i = true)).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i; simp

/-- the set of bits below `n` -/
def bits (n S : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => S.testBit i.val = true)

lemma mem_bits {n S : ℕ} {i : Fin n} : i ∈ bits n S ↔ S.testBit i.val = true := by
  simp [bits]

lemma popcount_eq (n S : ℕ) :
    popcount n S = ((Finset.range n).filter (fun i => S.testBit i = true)).card := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    rw [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

lemma popcount_bits (n S : ℕ) : popcount n S = (bits n S).card := by
  rw [popcount_eq, bits]
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨i, h1⟩, h2, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact ⟨a.2, h⟩

lemma popcount_le (n S : ℕ) : popcount n S ≤ n := by
  rw [popcount_bits]; simpa using Finset.card_le_univ (bits n S)

lemma negOnePow_eq (k : ℕ) : negOnePow k = (-1) ^ k := by
  unfold negOnePow
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow]
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]

lemma bits_inj {n S T : ℕ} (hS : S < 2 ^ n) (hT : T < 2 ^ n) (h : bits n S = bits n T) :
    S = T := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    rw [mem_bits, mem_bits] at this
    exact Bool.eq_iff_iff.mpr this
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

lemma testBit_sum (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = true ↔ j ∈ s := by
  have h := Finset.toFinset_bitIndices_sum_two_pow s
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, h]

/-- the code of a set of bits -/
def code {n : ℕ} (F : Finset (Fin n)) : ℕ := ∑ i ∈ F, 2 ^ i.val

lemma code_eq {n : ℕ} (F : Finset (Fin n)) :
    code F = ∑ i ∈ F.map Fin.valEmbedding, 2 ^ i := by
  simp [code]

lemma testBit_code {n : ℕ} (F : Finset (Fin n)) (j : ℕ) :
    (code F).testBit j = true ↔ ∃ i ∈ F, i.val = j := by
  rw [code_eq, testBit_sum]; simp

lemma bits_code {n : ℕ} (F : Finset (Fin n)) : bits n (code F) = F := by
  ext i
  rw [mem_bits, testBit_code]
  constructor
  · rintro ⟨a, ha, h⟩; rwa [← Fin.ext h]
  · intro h; exact ⟨i, h, rfl⟩

lemma code_lt {n : ℕ} (F : Finset (Fin n)) : code F < 2 ^ n := by
  rw [code_eq]
  apply Nat.geomSum_lt le_rfl
  intro k hk
  simp only [Finset.mem_map, Fin.valEmbedding_apply] at hk
  obtain ⟨a, _, rfl⟩ := hk; exact a.2

lemma sum_codes {n : ℕ} (f : Finset (Fin n) → ℤ) :
    ∑ S ∈ Finset.range (2 ^ n), f (bits n S) = ∑ F : Finset (Fin n), f F := by
  refine Finset.sum_bij' (fun S _ => bits n S) (fun F _ => code F) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro F _; exact Finset.mem_range.mpr (code_lt F)
  · intro S hS
    exact bits_inj (code_lt _) (Finset.mem_range.mp hS) (bits_code _)
  · intro F _; exact bits_code F
  · intros; rfl

lemma testBit_sub {T a : ℕ} (h : T.testBit a = true) (j : ℕ) :
    (T - 2 ^ a).testBit j = true ↔ T.testBit j = true ∧ j ≠ a := by
  have h1 : ∑ i ∈ T.bitIndices.toFinset, 2 ^ i = T := Finset.sum_toFinset_bitIndices_two_pow T
  have ha : a ∈ T.bitIndices.toFinset := by
    rw [List.mem_toFinset, Nat.mem_bitIndices]; exact h
  have h2 : T - 2 ^ a = ∑ i ∈ T.bitIndices.toFinset.erase a, 2 ^ i := by
    have := Finset.sum_erase_add T.bitIndices.toFinset (fun i => 2 ^ i) ha
    omega
  rw [h2, testBit_sum, Finset.mem_erase, List.mem_toFinset, Nat.mem_bitIndices]
  tauto

lemma popcount_sub {T a : ℕ} (h : T.testBit a = true) (k : ℕ) :
    popcount k T = popcount k (T - 2 ^ a) + if a < k then 1 else 0 := by
  rw [popcount_eq, popcount_eq]
  have e : (Finset.range k).filter (fun i => (T - 2 ^ a).testBit i = true) =
      ((Finset.range k).filter (fun i => T.testBit i = true)).erase a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, testBit_sub h]
    tauto
  rw [e]
  split_ifs with hk
  · rw [Finset.card_erase_add_one]
    simp [hk, h]
  · rw [Finset.erase_eq_of_notMem (by simp [hk])]; rfl

/-! ### Connectivity -/

variable (G : FinGraph)

lemma stepReach_iff (S : ℕ) (u v : Fin G.numVerts) :
    stepReach G S u v = true ↔ u = v ∨ ∃ i : Fin G.edges.length, i ∈ bits _ S ∧
      ((G.edges.get i).1 = u ∧ (G.edges.get i).2 = v ∨
        (G.edges.get i).2 = u ∧ (G.edges.get i).1 = v) := by
  simp [stepReach, mem_bits]

lemma reachN_succ (S k : ℕ) (u v : Fin G.numVerts) :
    reachN G S (k + 1) u v = true ↔
      ∃ w, reachN G S k u w = true ∧ stepReach G S w v = true := by
  rw [reachN]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨v, h, by simp [stepReach]⟩
    · exact h
  · exact Or.inr

/-- the simple graph of the edges in `S` -/
def H (S : ℕ) : SimpleGraph (Fin G.numVerts) where
  Adj u v := u ≠ v ∧ stepReach G S u v = true
  symm := ⟨by
    rintro u v ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [stepReach_iff] at *
    rcases h2 with h2 | ⟨i, hi, h⟩
    · exact Or.inl h2.symm
    · exact Or.inr ⟨i, hi, by tauto⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma reachN_mono (S : ℕ) {k l : ℕ} (h : k ≤ l) (u v : Fin G.numVerts)
    (hk : reachN G S k u v = true) : reachN G S l u v = true := by
  induction l, h using Nat.le_induction with
  | base => exact hk
  | succ l _ ih => rw [reachN, ih]; rfl

lemma reachN_reachable (S k : ℕ) (u v : Fin G.numVerts) (h : reachN G S k u v = true) :
    (H G S).Reachable u v := by
  induction k generalizing v with
  | zero => simp [reachN] at h; subst h; rfl
  | succ k ih =>
    obtain ⟨w, h1, h2⟩ := (reachN_succ G S k u v).mp h
    by_cases hw : w = v
    · subst hw; exact ih w h1
    · exact (ih w h1).trans (SimpleGraph.Adj.reachable (show (H G S).Adj w v from ⟨hw, h2⟩))

lemma walk_reachN (S : ℕ) {u v : Fin G.numVerts} (p : (H G S).Walk u v) :
    reachN G S p.length u v = true := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simp [reachN]
  | Hconcat p h ih =>
    rw [SimpleGraph.Walk.length_concat, reachN_succ]
    exact ⟨_, ih, h.2⟩

lemma connected_iff (S : ℕ) (u v : Fin G.numVerts) :
    connected G S u v = true ↔ (H G S).Reachable u v := by
  constructor
  · exact reachN_reachable G S _ u v
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isPath
    have := hp.length_lt
    rw [Fintype.card_fin] at this
    exact reachN_mono G S this.le u v (walk_reachN G S p)

lemma conn_compRep (S : ℕ) (u : Fin G.numVerts) : (H G S).Reachable u (compRep G S u) := by
  rw [← connected_iff]
  unfold compRep
  have hu : u ∈ (List.finRange G.numVerts).filter (fun w => connected G S u w) := by
    simp [connected_iff]
  have hne : (List.finRange G.numVerts).filter (fun w => connected G S u w) ≠ [] :=
    List.ne_nil_of_mem hu
  have hm := List.head_mem hne
  rw [List.mem_filter] at hm
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne, Option.getD_some]
  exact hm.2

lemma compRep_eq_iff (S : ℕ) (u v : Fin G.numVerts) :
    compRep G S u = compRep G S v ↔ (H G S).Reachable u v := by
  constructor
  · intro h
    exact (conn_compRep G S u).trans (h ▸ (conn_compRep G S v).symm)
  · intro h
    have e : (List.finRange G.numVerts).filter (fun w => connected G S u w) =
        (List.finRange G.numVerts).filter (fun w => connected G S v w) := by
      apply List.filter_congr
      intro w _
      rw [Bool.eq_iff_iff, connected_iff, connected_iff]
      exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩
    have hv : v ∈ (List.finRange G.numVerts).filter (fun w => connected G S v w) := by
      simp [connected_iff]
    unfold compRep
    rw [e]
    have hne := List.ne_nil_of_mem hv
    rw [List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_some_head hne]
    rfl

lemma compRep_idem (S : ℕ) (u : Fin G.numVerts) :
    compRep G S (compRep G S u) = compRep G S u :=
  ((compRep_eq_iff G S u _).mpr (conn_compRep G S u)).symm

/-- component representatives -/
def reps (S : ℕ) : Finset (Fin G.numVerts) := Finset.univ.filter (fun u => compRep G S u = u)

lemma mem_reps {S : ℕ} {u : Fin G.numVerts} : u ∈ reps G S ↔ compRep G S u = u := by simp [reps]

lemma numComponents_eq (S : ℕ) : numComponents G S = (reps G S).card := by
  unfold numComponents
  rw [length_filter_finRange]
  congr 1
  ext u; simp [reps, isCompRep]

/-! ### Whitney -/

lemma reachable_const {S : ℕ} {α : Type} (c : Fin G.numVerts → α)
    (h : ∀ i ∈ bits G.edges.length S, c (G.edges.get i).1 = c (G.edges.get i).2)
    {u v : Fin G.numVerts} (huv : (H G S).Reachable u v) : c u = c v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hab _ ih =>
    rw [← ih]
    rcases (stepReach_iff G S _ _).mp hab.2 with h1 | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [h1]
    · rw [← h1, ← h2]; exact h i hi
    · rw [← h1, ← h2]; exact (h i hi).symm

lemma edge_reachable {S : ℕ} {i : Fin G.edges.length} (hi : i ∈ bits G.edges.length S) :
    (H G S).Reachable (G.edges.get i).1 (G.edges.get i).2 := by
  apply SimpleGraph.Adj.reachable
  refine ⟨G.loopless _ (List.get_mem _ _), ?_⟩
  rw [stepReach_iff]
  exact Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩

lemma pow_numComponents (S k : ℕ) :
    k ^ numComponents G S = (Finset.univ.filter (fun c : Fin G.numVerts → Fin k =>
      ∀ i ∈ bits G.edges.length S, c (G.edges.get i).1 = c (G.edges.get i).2)).card := by
  rw [numComponents_eq]
  have e : ({u // u ∈ reps G S} → Fin k) ≃ {c : Fin G.numVerts → Fin k //
      ∀ i ∈ bits G.edges.length S, c (G.edges.get i).1 = c (G.edges.get i).2} :=
    { toFun := fun f => ⟨fun u => f ⟨compRep G S u, (mem_reps G).mpr (compRep_idem G S u)⟩,
        fun i hi => by
          exact congrArg f (Subtype.ext ((compRep_eq_iff G S _ _).mpr (edge_reachable G hi)))⟩
      invFun := fun c u => c.1 u.1
      left_inv := fun f => by
        funext u
        simp only
        congr 1
        exact Subtype.ext ((mem_reps G).mp u.2)
      right_inv := fun c => by
        apply Subtype.ext
        funext u
        exact (reachable_const G c.1 c.2 (conn_compRep G S u)).symm }
  have := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_subtype] at this
  exact this

lemma proper_eq (k : ℕ) :
    properColoringCount G k = (Finset.univ.filter (fun c : Fin G.numVerts → Fin k =>
      ∀ i : Fin G.edges.length, c (G.edges.get i).1 ≠ c (G.edges.get i).2)).card := by
  unfold properColoringCount
  rw [length_filter_range]
  symm
  refine Finset.card_bij (fun c _ => (finFunctionFinEquiv c).val) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨(finFunctionFinEquiv c).2, ?_⟩
    have hd : ∀ u : Fin G.numVerts, decodeColor k (finFunctionFinEquiv c).val u.val = (c u).val := by
      intro u
      exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply c) u)
    unfold isProperColorCode
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    rw [decide_eq_true_iff, hd, hd]
    exact fun h => hc.2 i (Fin.ext h)
  · intro c _ c' _ h
    exact finFunctionFinEquiv.injective (Fin.ext h)
  · intro N hN
    rw [Finset.mem_filter, Finset.mem_range] at hN
    refine ⟨finFunctionFinEquiv.symm ⟨N, hN.1⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i h => ?_⟩
    have h2 := hN.2
    unfold isProperColorCode at h2
    rw [List.all_eq_true] at h2
    have h3 := of_decide_eq_true (h2 _ (List.get_mem _ i))
    exact h3 (congrArg Fin.val h)

lemma whitney (k : ℕ) : (properColoringCount G k : ℤ) = whitneyPoly G k := by
  unfold whitneyPoly
  rw [sumInt_range]
  have h1 : ∀ S ∈ Finset.range (2 ^ G.edges.length),
      negOnePow (popcount G.edges.length S) * (k : ℤ) ^ numComponents G S =
      (fun F : Finset (Fin G.edges.length) => (-1 : ℤ) ^ F.card *
        ∑ c : Fin G.numVerts → Fin k,
          if F ⊆ Finset.univ.filter (fun i => c (G.edges.get i).1 = c (G.edges.get i).2)
          then 1 else 0) (bits _ S) := by
    intro S _
    simp only
    rw [negOnePow_eq, popcount_bits]
    congr 1
    rw [Finset.sum_boole]
    have := pow_numComponents G S k
    rw [← Nat.cast_pow, this]
    congr 2
    ext c
    simp [Finset.subset_iff]
  rw [(Finset.sum_congr rfl h1).trans (sum_codes (fun F : Finset (Fin G.edges.length) =>
    (-1 : ℤ) ^ F.card * ∑ c : Fin G.numVerts → Fin k,
      if F ⊆ Finset.univ.filter (fun i => c (G.edges.get i).1 = c (G.edges.get i).2)
        then 1 else 0))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, proper_eq, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun c _ => ?_
  set B := Finset.univ.filter (fun i => c (G.edges.get i).1 = c (G.edges.get i).2) with hB
  have h2 : ∑ F : Finset (Fin G.edges.length), (-1 : ℤ) ^ F.card * (if F ⊆ B then 1 else 0) =
      ∑ F ∈ B.powerset, (-1 : ℤ) ^ F.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext F; simp
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  refine if_congr ?_ rfl rfl
  rw [hB, Finset.filter_eq_empty_iff]
  simp

/-! ### The states and the graded Euler characteristic -/

lemma valid_iff (S M : ℕ) : isValidState G S M = true ↔
    S < 2 ^ G.edges.length ∧ M < 2 ^ G.numVerts ∧ bits G.numVerts M ⊆ reps G S := by
  unfold isValidState
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_finRange, true_implies,
    and_assoc, Bool.or_eq_true, Bool.not_eq_true', Finset.subset_iff, mem_bits, mem_reps,
    isCompRep, beq_iff_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun v => ?_
  cases M.testBit v.val <;> simp

lemma foldl_ite (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (a : ℕ) :
    l.foldl (fun acc S => if p S then acc + f S else acc) a =
      a + (l.map (fun S => if p S then f S else 0)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    split_ifs <;> omega

lemma sum_range_nat (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

lemma chainRank_eq (i j : ℕ) : chainRank G i j =
    ∑ S ∈ Finset.range (2 ^ G.edges.length), if popcount G.edges.length S = i then
      ((Finset.range (2 ^ G.numVerts)).filter (fun M => isValidState G S M = true ∧
        popcount G.numVerts M = j)).card else 0 := by
  unfold chainRank
  rw [foldl_ite, zero_add, sum_range_nat]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [length_filter_range]
  simp

lemma sum_states (S : ℕ) (hS : S < 2 ^ G.edges.length) (x : ℤ) :
    ∑ M ∈ Finset.range (2 ^ G.numVerts),
      (if isValidState G S M = true then x ^ popcount G.numVerts M else 0) =
      (1 + x) ^ numComponents G S := by
  have h1 : ∀ M ∈ Finset.range (2 ^ G.numVerts),
      (if isValidState G S M = true then x ^ popcount G.numVerts M else 0) =
      (fun F : Finset (Fin G.numVerts) => if F ⊆ reps G S then x ^ F.card else 0)
        (bits _ M) := by
    intro M hM
    simp only [valid_iff, popcount_bits, hS, Finset.mem_range.mp hM, true_and]
  rw [(Finset.sum_congr rfl h1).trans (sum_codes (fun F : Finset (Fin G.numVerts) =>
    if F ⊆ reps G S then x ^ F.card else 0)), ← Finset.sum_filter, numComponents_eq, add_comm,
    ← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_congr ?_ fun _ _ => by simp
  ext F; simp

lemma graded (d : ℕ) (t : ℤ) : gradedEuler G d t = whitneyPoly G (1 + t ^ d) := by
  unfold gradedEuler whitneyPoly
  rw [sumInt_range, sumInt_range]
  have h1 : ∀ i, sumInt (List.range (G.numVerts + 1)) (fun j =>
      t ^ (d * j) * (chainRank G i j : ℤ)) =
      ∑ S ∈ Finset.range (2 ^ G.edges.length), if popcount G.edges.length S = i then
        (1 + t ^ d) ^ numComponents G S else 0 := by
    intro i
    rw [sumInt_range]
    simp_rw [chainRank_eq, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    split_ifs with hi
    · rw [← sum_states G S (Finset.mem_range.mp hS)]
      have h2 : ∀ j, t ^ (d * j) * ((((Finset.range (2 ^ G.numVerts)).filter
          (fun M => isValidState G S M = true ∧ popcount G.numVerts M = j)).card : ℕ) : ℤ) =
          ∑ M ∈ Finset.range (2 ^ G.numVerts), if popcount G.numVerts M = j then
            (if isValidState G S M = true then (t ^ d) ^ popcount G.numVerts M else 0) else 0 := by
        intro j
        rw [← Finset.sum_boole, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases ha : popcount G.numVerts M = j <;>
          by_cases hb : isValidState G S M = true <;> simp [ha, hb, pow_mul]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_ite_eq, if_pos]
      rw [Finset.mem_range]; have := popcount_le G.numVerts M; omega
    · simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos]
  rw [Finset.mem_range]; have := popcount_le G.edges.length S; omega

/-! ### The merge map -/

lemma foldl_pow {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (p : Fin n → Bool) (a : ℕ) :
    l.foldl (fun acc u => if p u then acc + 2 ^ u.val else acc) a =
      a + code (l.toFinset.filter (fun u => p u = true)) := by
  induction l generalizing a with
  | nil => simp [code]
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2, List.toFinset_cons, Finset.filter_insert]
    split_ifs with h
    · unfold code
      rw [Finset.sum_insert (by simp [hl.1])]
      omega
    · rfl

lemma count_eq {S T M : ℕ} (hM : bits G.numVerts M ⊆ reps G S) (u : Fin G.numVerts) :
    countXInTarget G S T M u =
      ((bits G.numVerts M).filter (fun w => compRep G T w = u)).card := by
  unfold countXInTarget
  rw [length_filter_finRange]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, isCompRep,
    beq_iff_eq, mem_bits]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(mem_reps G).mp (hM (mem_bits.mpr h1)), h1⟩, h2⟩

lemma merge_iff {S T M N : ℕ} (hM : bits G.numVerts M ⊆ reps G S) :
    mergeMask G S T M = some N ↔ N < 2 ^ G.numVerts ∧
      Set.InjOn (compRep G T) (bits G.numVerts M : Set (Fin G.numVerts)) ∧
      bits G.numVerts N = (bits G.numVerts M).image (compRep G T) := by
  have hinj : (∀ u, countXInTarget G S T M u ≤ 1) ↔
      Set.InjOn (compRep G T) (bits G.numVerts M : Set (Fin G.numVerts)) := by
    simp_rw [count_eq G hM, Finset.card_le_one, Finset.mem_filter]
    constructor
    · intro h a ha b hb hab
      exact h _ a ⟨ha, rfl⟩ b ⟨hb, hab.symm⟩
    · rintro h u a ⟨ha, h1⟩ b ⟨hb, h2⟩
      exact h ha hb (h1.trans h2.symm)
  have hzero : ∀ u, compRep G T u ≠ u → countXInTarget G S T M u = 0 := by
    intro u hu
    rw [count_eq G hM, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ h
    exact hu (by rw [← h, compRep_idem])
  unfold mergeMask
  simp only
  split_ifs with h
  · simp only [false_iff, not_and]
    intro _ hi
    rw [List.any_eq_true] at h
    obtain ⟨u, _, hu⟩ := h
    have := hinj.mpr hi u
    have := of_decide_eq_true hu
    omega
  · have hle : ∀ u, countXInTarget G S T M u ≤ 1 := by
      intro u
      by_cases hu : compRep G T u = u
      · by_contra hc
        apply h
        rw [List.any_eq_true]
        exact ⟨u, by simp [isCompRep, hu], decide_eq_true (by omega)⟩
      · rw [hzero u hu]; omega
    rw [foldl_pow _ ((List.nodup_finRange _).filter _), zero_add, Option.some_inj]
    set F := (((List.finRange G.numVerts).filter (isCompRep G T)).toFinset.filter
      (fun u => (countXInTarget G S T M u == 1) = true)) with hF
    have hFi : F = (bits G.numVerts M).image (compRep G T) := by
      ext u
      simp only [hF, Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, beq_iff_eq, Finset.mem_image, isCompRep]
      constructor
      · rintro ⟨_, h2⟩
        rw [count_eq G hM] at h2
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_eq Nat.one_pos h2.symm)
        exact ⟨w, (Finset.mem_filter.mp hw)⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨compRep_idem G T w, le_antisymm (hle _) ?_⟩
        rw [count_eq G hM]
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    rw [← hFi]
    constructor
    · rintro rfl
      exact ⟨code_lt _, hinj.mp hle, bits_code _⟩
    · rintro ⟨h1, _, h3⟩
      exact bits_inj (code_lt _) h1 (by rw [bits_code, h3])

lemma merge_popcount {S T M N : ℕ} (hM : bits G.numVerts M ⊆ reps G S)
    (h : mergeMask G S T M = some N) : popcount G.numVerts N = popcount G.numVerts M := by
  obtain ⟨_, h1, h2⟩ := (merge_iff G hM).mp h
  rw [popcount_bits, popcount_bits, h2, Finset.card_image_of_injOn h1]

lemma reachable_mono {S T : ℕ} (h : bits G.edges.length S ⊆ bits G.edges.length T)
    {u v : Fin G.numVerts} (huv : (H G S).Reachable u v) : (H G T).Reachable u v := by
  refine huv.mono ?_
  intro a b hab
  refine ⟨hab.1, ?_⟩
  have := hab.2
  rw [stepReach_iff] at *
  rcases this with h1 | ⟨i, hi, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨i, h hi, h1⟩

lemma compRep_comp {S T : ℕ} (h : bits G.edges.length S ⊆ bits G.edges.length T)
    (u : Fin G.numVerts) : compRep G T (compRep G S u) = compRep G T u :=
  (compRep_eq_iff G T _ _).mpr (reachable_mono G h (conn_compRep G S u)).symm

lemma merge_comp {S S' T M N : ℕ} (hM : bits G.numVerts M ⊆ reps G S)
    (hS' : S' < 2 ^ G.edges.length)
    (h2 : bits G.edges.length S' ⊆ bits G.edges.length T) (x : ℤ) :
    ∑ M' ∈ Finset.range (2 ^ G.numVerts),
      (if isValidState G S' M' = true ∧ mergeMask G S' T M' = some N ∧
        mergeMask G S S' M = some M' then x else 0) =
      if mergeMask G S T M = some N then x else 0 := by
  have key : ∀ M' : ℕ, (isValidState G S' M' = true ∧ mergeMask G S' T M' = some N ∧
        mergeMask G S S' M = some M') ↔
        (M' = code ((bits G.numVerts M).image (compRep G S')) ∧ mergeMask G S T M = some N) := by
    intro M'
    have himg : (bits G.numVerts M).image (compRep G S') ⊆ reps G S' := by
      intro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
      exact (mem_reps G).mpr (compRep_idem G S' z)
    have hii : ((bits G.numVerts M).image (compRep G S')).image (compRep G T) =
        (bits G.numVerts M).image (compRep G T) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun w _ => compRep_comp G h2 w
    rw [merge_iff G hM, merge_iff G hM]
    constructor
    · rintro ⟨h3, h4, h5, h6, h7⟩
      rw [merge_iff G (by rw [h7]; exact himg)] at h4
      obtain ⟨h8, h9, h10⟩ := h4
      refine ⟨bits_inj h5 (code_lt _) (by rw [bits_code, h7]), h8, ?_, by rw [h10, h7, hii]⟩
      intro a ha b hb hab
      apply h6 ha hb
      have ha' : compRep G S' a ∈ bits G.numVerts M' := by
        rw [h7]; exact Finset.mem_image_of_mem _ ha
      have hb' : compRep G S' b ∈ bits G.numVerts M' := by
        rw [h7]; exact Finset.mem_image_of_mem _ hb
      apply h9 ha' hb'
      rw [compRep_comp G h2, compRep_comp G h2, hab]
    · rintro ⟨rfl, h3, h4, h5⟩
      rw [merge_iff G (by rw [bits_code]; exact himg), bits_code, valid_iff, bits_code]
      refine ⟨⟨hS', code_lt _, himg⟩, ⟨h3, ?_, by rw [h5, hii]⟩, code_lt _, ?_, rfl⟩
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        rw [compRep_comp G h2, compRep_comp G h2] at hab
        rw [h4 ha hb hab]
      · intro a ha b hb hab
        apply h4 ha hb
        rw [← compRep_comp G h2 a, ← compRep_comp G h2 b, hab]
  simp_rw [key, ite_and]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (code_lt _))]

/-! ### The differential -/

lemma chromDiff_eq (v : Cochain) (T N : ℕ) : chromDiff G v T N =
    if isValidState G T N = true then
      ∑ a : Fin G.edges.length, if T.testBit a.val = true then
        (-1) ^ popcount a.val (T - 2 ^ a.val) *
          ∑ M ∈ Finset.range (2 ^ G.numVerts),
            if isValidState G (T - 2 ^ a.val) M = true ∧
              mergeMask G (T - 2 ^ a.val) T M = some N then v (T - 2 ^ a.val) M else 0
      else 0
    else 0 := by
  unfold chromDiff
  simp only [sumInt_finRange, sumInt_range, negOnePow_eq, Bool.and_eq_true, beq_iff_eq]

lemma degree (i j : ℕ) (v : Cochain)
    (hv : ∀ S M, (popcount G.edges.length S ≠ i ∨ popcount G.numVerts M ≠ j) → v S M = 0)
    (T N : ℕ) (h : popcount G.edges.length T ≠ i + 1 ∨ popcount G.numVerts N ≠ j) :
    chromDiff G v T N = 0 := by
  rw [chromDiff_eq]
  split_ifs with hT
  · refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rw [Finset.sum_eq_zero, mul_zero]
      intro M _
      split_ifs with hM
      · apply hv
        have h1 := popcount_sub ha G.edges.length
        rw [if_pos a.2] at h1
        have h2 := merge_popcount G ((valid_iff G _ _).mp hM.1).2.2 hM.2
        omega
      · rfl
    · rfl
  · rfl

lemma sign_swap {T a b : ℕ} (ha : T.testBit a = true) (hb : T.testBit b = true) (hab : a < b) :
    (-1 : ℤ) ^ popcount a (T - 2 ^ a) * (-1) ^ popcount b (T - 2 ^ a - 2 ^ b) =
      - ((-1 : ℤ) ^ popcount b (T - 2 ^ b) * (-1) ^ popcount a (T - 2 ^ b - 2 ^ a)) := by
  have hb' : (T - 2 ^ a).testBit b = true := (testBit_sub ha b).mpr ⟨hb, by omega⟩
  have ha' : (T - 2 ^ b).testBit a = true := (testBit_sub hb a).mpr ⟨ha, by omega⟩
  have h1 := popcount_sub ha a
  have h2 := popcount_sub ha b
  have h3 := popcount_sub hb b
  have h4 := popcount_sub hb a
  have h5 := popcount_sub hb' b
  have h6 := popcount_sub ha' a
  simp only [lt_irrefl, if_false, hab, if_true, not_lt.mpr hab.le, add_zero] at h1 h2 h3 h4 h5 h6
  rw [← h5, ← h6, ← h4, ← h1, ← h3, h2, pow_succ]
  ring

lemma dd (v : Cochain) (T N : ℕ) : chromDiff G (chromDiff G v) T N = 0 := by
  rw [chromDiff_eq]
  split_ifs with hT
  swap
  · rfl
  have hTlt := ((valid_iff G _ _).mp hT).1
  let K : ℕ → ℤ := fun S => ∑ M ∈ Finset.range (2 ^ G.numVerts),
    if isValidState G S M = true then (if mergeMask G S T M = some N then v S M else 0) else 0
  let g : Fin G.edges.length → Fin G.edges.length → ℤ := fun a b =>
    if T.testBit a.val = true ∧ T.testBit b.val = true ∧ b ≠ a then
      ((-1 : ℤ) ^ popcount a.val (T - 2 ^ a.val) *
        (-1) ^ popcount b.val (T - 2 ^ a.val - 2 ^ b.val)) * K (T - 2 ^ a.val - 2 ^ b.val) else 0
  have hg : ∀ a b, g a b = - g b a := by
    intro a b
    simp only [g]
    by_cases h : T.testBit a.val = true ∧ T.testBit b.val = true ∧ b ≠ a
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, Nat.sub_right_comm T (2 ^ b.val)]
      have hne : a.val ≠ b.val := fun h' => h.2.2 (Fin.ext h'.symm)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := sign_swap h.1 h.2.1 hlt
        rw [Nat.sub_right_comm T (2 ^ b.val)] at this
        rw [this]; ring
      · have := sign_swap h.2.1 h.1 hlt
        rw [Nat.sub_right_comm T (2 ^ b.val)] at this
        rw [this]; ring
    · rw [if_neg h, if_neg (by tauto)]; simp
  have hsum : ∀ a : Fin G.edges.length, (if T.testBit a.val = true then
        (-1) ^ popcount a.val (T - 2 ^ a.val) *
          ∑ M ∈ Finset.range (2 ^ G.numVerts),
            if isValidState G (T - 2 ^ a.val) M = true ∧
              mergeMask G (T - 2 ^ a.val) T M = some N then
                chromDiff G v (T - 2 ^ a.val) M else 0
      else 0) = ∑ b, g a b := by
    intro a
    split_ifs with ha
    swap
    · symm; apply Finset.sum_eq_zero; intro b _; simp [g, ha]
    have hS' : T - 2 ^ a.val < 2 ^ G.edges.length := lt_of_le_of_lt (Nat.sub_le _ _) hTlt
    have hsub1 : bits G.edges.length (T - 2 ^ a.val) ⊆ bits G.edges.length T := by
      intro i hi
      rw [mem_bits] at *
      exact ((testBit_sub ha _).mp hi).1
    have e1 : ∀ M ∈ Finset.range (2 ^ G.numVerts),
        (if isValidState G (T - 2 ^ a.val) M = true ∧
              mergeMask G (T - 2 ^ a.val) T M = some N then
                chromDiff G v (T - 2 ^ a.val) M else 0) =
        ∑ b : Fin G.edges.length, ∑ M'' ∈ Finset.range (2 ^ G.numVerts),
          if (T - 2 ^ a.val).testBit b.val = true ∧
              isValidState G (T - 2 ^ a.val - 2 ^ b.val) M'' = true then
            (if isValidState G (T - 2 ^ a.val) M = true ∧
              mergeMask G (T - 2 ^ a.val) T M = some N ∧
              mergeMask G (T - 2 ^ a.val - 2 ^ b.val) (T - 2 ^ a.val) M'' = some M then
              (-1) ^ popcount b.val (T - 2 ^ a.val - 2 ^ b.val) *
                v (T - 2 ^ a.val - 2 ^ b.val) M'' else 0) else 0 := by
      intro M _
      by_cases hc : isValidState G (T - 2 ^ a.val) M = true ∧
              mergeMask G (T - 2 ^ a.val) T M = some N
      · rw [if_pos hc, chromDiff_eq, if_pos hc.1]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : (T - 2 ^ a.val).testBit b.val = true
        · rw [if_pos hb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M'' _ => ?_
          simp only [hb, hc.1, hc.2, true_and, ite_and, mul_ite, mul_zero]
        · simp [hb]
      · rw [if_neg hc]
        symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun M'' _ => ?_
        split_ifs with h1 h2
        · exact absurd ⟨h2.1, h2.2.1⟩ hc
        · rfl
        · rfl
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp only [g]
    have hbiff := testBit_sub ha b.val
    by_cases hb : (T - 2 ^ a.val).testBit b.val = true
    · have hb2 := hbiff.mp hb
      rw [if_pos ⟨ha, hb2.1, fun h => hb2.2 (congrArg Fin.val h)⟩, mul_assoc]
      congr 1
      simp only [K]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M'' _ => ?_
      by_cases hv : isValidState G (T - 2 ^ a.val - 2 ^ b.val) M'' = true
      · simp only [hb, hv, true_and, if_true]
        rw [merge_comp G ((valid_iff G _ _).mp hv).2.2 hS' hsub1, mul_ite, mul_zero]
      · simp [hv]
    · rw [if_neg]
      · simp [hb]
      · rintro ⟨_, h2, h3⟩
        exact hb (hbiff.mpr ⟨h2, fun h => h3 (Fin.ext h)⟩)
  rw [Finset.sum_congr rfl fun a _ => hsum a]
  have h1 : ∑ a, ∑ b, g a b = - ∑ a, ∑ b, g a b := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hg b a
  omega

lemma euler_count (d : ℕ) (t : ℤ) (k : ℕ) (h : 1 + t ^ d = k) :
    gradedEuler G d t = (properColoringCount G k : ℤ) := by
  rw [graded, h, whitney]

end X410

open X410 in
theorem OMA.solution : type_of% @OMA.S_mo_323474.main := by
  refine ⟨whitney, degree, dd, graded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G k
    exact euler_count G 1 _ k (by ring)
  · intro G d hd hn
    rw [euler_count G d (-1) 0 (by rw [(Nat.odd_iff.mpr hd).neg_one_pow]; norm_num)]
    simp [properColoringCount, zero_pow (by omega : G.numVerts ≠ 0)]
  · intro G d hd
    exact euler_count G d (-1) 2 (by rw [(Nat.even_iff.mpr hd).neg_one_pow]; norm_num)
  · rw [euler_count _ 1 (-1) 0 (by norm_num)]; decide
  · rw [euler_count _ 2 (-1) 2 (by norm_num)]; decide
  · rw [euler_count _ 1 (-1) 0 (by norm_num)]; decide
  · rw [euler_count _ 2 (-1) 2 (by norm_num)]; decide
  · rw [euler_count _ 1 2 3 (by norm_num)]; decide +kernel
