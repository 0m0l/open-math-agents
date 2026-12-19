import OMAReductions.R_arxiv_1809_04421_R1

/-!
# A shortest witness for a fertility number

The preimages of a word under stack-sorting split at the largest letter, which gives the
decreasing-tree recurrence for their number N. Two different splits with preimages force a
preimage of the whole word; a word with a preimage gains at least length + 1 preimages when a
new maximum is appended. So a word either has at least as many preimages as letters, or its
count is a product of the counts of two shorter words, and products are realised by a word
of length l1 + l2 + 1. Induction gives a witness of length at most f.
-/

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

theorem stackSort_nil (st : List ℕ) : stackSort [] st = st := rfl

theorem stackSort_cons (x : ℕ) (xs st : List ℕ) :
    stackSort (x :: xs) st = (popUntil x st).1 ++ stackSort xs (x :: (popUntil x st).2) := rfl

theorem popUntil_nil (x : ℕ) : popUntil x [] = ([], []) := rfl

theorem popUntil_cons (x t : ℕ) (st : List ℕ) : popUntil x (t :: st) =
    if x < t then ([], t :: st) else (t :: (popUntil x st).1, (popUntil x st).2) := rfl

theorem popUntil_append (x : ℕ) : ∀ st : List ℕ,
    (popUntil x st).1 ++ (popUntil x st).2 = st
  | [] => by simp [popUntil_nil]
  | t :: st => by
    rw [popUntil_cons]
    split_ifs
    · simp
    · simp [popUntil_append x st]

theorem popUntil_all_lt (x : ℕ) : ∀ st : List ℕ, (∀ y ∈ st, y < x) →
    popUntil x st = (st, [])
  | [] => fun _ => popUntil_nil x
  | t :: st => by
    intro h
    rw [popUntil_cons]
    have ht : ¬ x < t := by have := h t (by simp); omega
    rw [if_neg ht, popUntil_all_lt x st (fun y hy => h y (by simp [hy]))]

theorem popUntil_append_big (x b : ℕ) (hb : x < b) (rest : List ℕ) : ∀ st : List ℕ,
    popUntil x (st ++ b :: rest) = ((popUntil x st).1, (popUntil x st).2 ++ b :: rest)
  | [] => by simp [popUntil_cons, popUntil_nil, hb]
  | t :: st => by
    rw [List.cons_append, popUntil_cons, popUntil_cons]
    split_ifs
    · simp
    · simp [popUntil_append_big x b hb rest st]

theorem stackSort_perm : ∀ (xs st : List ℕ), (stackSort xs st).Perm (xs ++ st)
  | [], st => by simp [stackSort_nil]
  | x :: xs, st => by
    rw [stackSort_cons]
    have ih := stackSort_perm xs (x :: (popUntil x st).2)
    have h1 := popUntil_append x st
    have h2 : ((popUntil x st).1 ++ stackSort xs (x :: (popUntil x st).2)).Perm
        ((popUntil x st).1 ++ xs ++ x :: (popUntil x st).2) := by
      rw [List.append_assoc]; exact ih.append_left _
    refine h2.trans (List.perm_middle.trans ?_)
    apply List.Perm.cons
    set A := (popUntil x st).1
    set B := (popUntil x st).2
    rw [← h1]
    show (A ++ xs ++ B).Perm (xs ++ (A ++ B))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right B

/-- The stack below a large bottom element is never touched. -/
theorem stackSort_append_big (b : ℕ) (rest : List ℕ) : ∀ (xs st : List ℕ),
    (∀ x ∈ xs, x < b) → stackSort xs (st ++ b :: rest) = stackSort xs st ++ b :: rest
  | [], st, _ => by simp [stackSort_nil]
  | x :: xs, st, h => by
    rw [stackSort_cons, stackSort_cons, popUntil_append_big x b (h x (by simp)) rest st]
    have := stackSort_append_big b rest xs (x :: (popUntil x st).2)
      (fun y hy => h y (by simp [hy]))
    simp only [List.cons_append] at this
    simp only
    rw [this, List.append_assoc]

theorem mem_popUntil_snd (x : ℕ) (st : List ℕ) : ∀ y ∈ (popUntil x st).2, y ∈ st := by
  intro y hy
  rw [← popUntil_append x st]
  exact List.mem_append_right _ hy

/-- Splitting the input at an entry larger than everything else. -/
theorem stackSort_split (m : ℕ) (ys : List ℕ) (hys : ∀ y ∈ ys, y < m) : ∀ (xs st : List ℕ),
    (∀ x ∈ xs, x < m) → (∀ y ∈ st, y < m) →
    stackSort (xs ++ m :: ys) st = stackSort xs st ++ stackSort ys [] ++ [m]
  | [], st, _, hst => by
    rw [List.nil_append, stackSort_cons, popUntil_all_lt m st hst]
    have := stackSort_append_big m [] ys [] hys
    simp only [List.nil_append] at this
    simp only
    rw [this, stackSort_nil, List.append_assoc]
  | x :: xs, st, hx, hst => by
    rw [List.cons_append, stackSort_cons, stackSort_cons,
      stackSort_split m ys hys xs (x :: (popUntil x st).2) (fun y hy => hx y (by simp [hy]))]
    · simp
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx _ (by simp)
      · exact hst y (mem_popUntil_snd x st y hy)

end FertH2

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

/-- The preimages of a word under the stack-sorting map, among its rearrangements. -/
def S (w : List ℕ) : Finset (List ℕ) :=
  w.permutations.toFinset.filter (fun σ => stackSort σ [] = w)

theorem mem_S {w σ : List ℕ} : σ ∈ S w ↔ σ.Perm w ∧ stackSort σ [] = w := by
  simp [S, List.mem_permutations]

/-- Every nonempty list without repetitions splits at its maximum. -/
theorem split_max (σ : List ℕ) (hσ : σ ≠ []) (hn : σ.Nodup) :
    ∃ L M R, σ = L ++ M :: R ∧ (∀ x ∈ L, x < M) ∧ (∀ x ∈ R, x < M) := by
  have hne : σ.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil σ hσ
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨M, hM, hle⟩ : ∃ M ∈ σ, ∀ x ∈ σ, x ≤ M :=
    ⟨σ.toFinset.max' hne, List.mem_toFinset.mp (σ.toFinset.max'_mem hne),
      fun x hx => σ.toFinset.le_max' x (List.mem_toFinset.mpr hx)⟩
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hM
  have hnd := hn
  rw [List.nodup_middle] at hnd
  have hML : M ∉ L := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hMR : M ∉ R := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ h)
  refine ⟨L, M, R, rfl, ?_, ?_⟩
  · intro x hx
    have := hle x (by simp [hx])
    have : x ≠ M := fun h => hML (h ▸ hx)
    omega
  · intro x hx
    have := hle x (by simp [hx])
    have : x ≠ M := fun h => hMR (h ▸ hx)
    omega

theorem S_nil : S [] = {[]} := by
  ext σ
  simp only [mem_S, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩; exact List.Perm.nil_eq h.symm |>.symm
  · rintro rfl; exact ⟨List.Perm.refl _, rfl⟩

/-- If the last letter is not the largest one, nothing sorts to the word. -/
theorem S_snoc_bad (v : List ℕ) (m : ℕ) (hn : (v ++ [m]).Nodup) (x : ℕ) (hx : x ∈ v)
    (hxm : ¬ x < m) : S (v ++ [m]) = ∅ := by
  ext σ
  simp only [mem_S, Finset.notMem_empty, iff_false, not_and]
  intro hp hs
  have hσn : σ.Nodup := hp.nodup_iff.mpr hn
  have hσ : σ ≠ [] := by
    rintro rfl
    have := hp.length_eq
    simp at this
  obtain ⟨L, M, R, rfl, hL, hR⟩ := split_max σ hσ hσn
  rw [stackSort_split M R hR L [] hL (by simp)] at hs
  have hlast : M = m := by
    have := congrArg List.getLast? hs
    simpa using this
  subst hlast
  have hxσ : x ∈ L ++ M :: R := hp.symm.subset (List.mem_append_left _ hx)
  have hxM : x ≠ M := by
    intro h
    subst h
    exact (List.nodup_append.mp hn).2.2 x hx x (by simp) rfl
  rcases List.mem_append.mp hxσ with h | h
  · exact hxm (hL x h)
  · rcases List.mem_cons.mp h with h | h
    · exact hxM h
    · exact hxm (hR x h)

end FertH2

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

theorem cons_inj (m : ℕ) : ∀ (L L' R R' : List ℕ), m ∉ L → m ∉ L' →
    L ++ m :: R = L' ++ m :: R' → L = L' ∧ R = R'
  | [], [], R, R', _, _, h => by simpa using h
  | [], a :: L', R, R', _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | a :: L, [], R, R', h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) h1
  | a :: L, b :: L', R, R', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := cons_inj m L L' R R' (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

/-- Number of stack-sorting preimages of a word among its rearrangements. -/
def N (w : List ℕ) : ℕ := (S w).card

/-- Sum over the splits of a word. -/
def G (v : List ℕ) : ℕ := ∑ i ∈ range (v.length + 1), N (v.take i) * N (v.drop i)

theorem N_nil : N [] = 1 := by simp [N, S_nil]

theorem N_snoc_bad (v : List ℕ) (m : ℕ) (hn : (v ++ [m]).Nodup) (x : ℕ) (hx : x ∈ v)
    (hxm : ¬ x < m) : N (v ++ [m]) = 0 := by
  simp [N, S_snoc_bad v m hn x hx hxm]

theorem N_snoc (v : List ℕ) (m : ℕ) (hn : (v ++ [m]).Nodup) (hv : ∀ x ∈ v, x < m) :
    N (v ++ [m]) = G v := by
  have hmv : m ∉ v := fun h => lt_irrefl m (hv m h)
  have hvn : v.Nodup := (List.nodup_append.mp hn).1
  let φ : List ℕ × List ℕ → List ℕ := fun p => p.1 ++ m :: p.2
  have key : S (v ++ [m]) = (range (v.length + 1)).biUnion
      (fun i => (S (v.take i) ×ˢ S (v.drop i)).image φ) := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · intro hσ
      rw [mem_S] at hσ
      obtain ⟨hp, hs⟩ := hσ
      have hσn : σ.Nodup := hp.nodup_iff.mpr hn
      have hσ0 : σ ≠ [] := by
        rintro rfl
        have := hp.length_eq
        simp at this
      obtain ⟨L, M, R, rfl, hL, hR⟩ := split_max σ hσ0 hσn
      rw [stackSort_split M R hR L [] hL (by simp)] at hs
      have hs' : (stackSort L [] ++ stackSort R []) ++ [M] = v ++ [m] := by
        simpa [List.append_assoc] using hs
      obtain ⟨h1, h2⟩ := List.append_inj' hs' rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      have hlen : (stackSort L []).length = L.length := by
        simpa using (stackSort_perm L []).length_eq
      have hLv : stackSort L [] = v.take L.length := by
        rw [← h1, ← hlen, List.take_left]
      have hRv : stackSort R [] = v.drop L.length := by
        rw [← h1, ← hlen, List.drop_left]
      refine ⟨L.length, ?_, (L, R), ⟨?_, ?_⟩, rfl⟩
      · have := congrArg List.length h1
        simp only [List.length_append] at this
        omega
      · rw [mem_S]
        exact ⟨((stackSort_perm L []).trans (by simp)).symm.trans (by rw [hLv]), hLv⟩
      · rw [mem_S]
        exact ⟨((stackSort_perm R []).trans (by simp)).symm.trans (by rw [hRv]), hRv⟩
    · rintro ⟨i, hi, ⟨L, R⟩, ⟨hL, hR⟩, rfl⟩
      rw [mem_S] at hL hR ⊢
      have hLm : ∀ x ∈ L, x < m := fun x hx =>
        hv x (List.mem_of_mem_take (hL.1.subset hx))
      have hRm : ∀ x ∈ R, x < m := fun x hx =>
        hv x (List.mem_of_mem_drop (hR.1.subset hx))
      refine ⟨?_, ?_⟩
      · show (L ++ m :: R).Perm (v ++ [m])
        refine List.perm_middle.trans ?_
        refine List.Perm.trans ?_ (List.perm_append_singleton m v).symm
        apply List.Perm.cons
        rw [← List.take_append_drop i v]
        exact hL.1.append hR.1
      · show stackSort (L ++ m :: R) [] = v ++ [m]
        rw [stackSort_split m R hRm L [] hLm (by simp), hL.2, hR.2, List.take_append_drop]
  have hdisj : ((range (v.length + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => (S (v.take i) ×ˢ S (v.drop i)).image φ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_image, Finset.mem_product] at h1 h2
    obtain ⟨⟨L, R⟩, ⟨hL, _⟩, rfl⟩ := h1
    obtain ⟨⟨L', R'⟩, ⟨hL', _⟩, he⟩ := h2
    rw [mem_S] at hL hL'
    have hmL : m ∉ L := fun h => hmv (List.mem_of_mem_take (hL.1.subset h))
    have hmL' : m ∉ L' := fun h => hmv (List.mem_of_mem_take (hL'.1.subset h))
    have := (cons_inj m L' L R' R hmL' hmL he).1
    have e1 := hL.1.length_eq
    have e2 := hL'.1.length_eq
    simp only [List.length_take] at e1 e2
    subst this
    omega
  rw [N, key, Finset.card_biUnion hdisj]
  unfold G
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.card_image_of_injOn, Finset.card_product]
  · rfl
  · rintro ⟨L, R⟩ hLR ⟨L', R'⟩ hLR' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_S] at hLR hLR'
    have hmL : m ∉ L := fun h => hmv (List.mem_of_mem_take (hLR.1.1.subset h))
    have hmL' : m ∉ L' := fun h => hmv (List.mem_of_mem_take (hLR'.1.1.subset h))
    have := cons_inj m L L' R R' hmL hmL' he
    simp [this.1, this.2]

end FertH2

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

theorem N_snoc_lt (v : List ℕ) (m : ℕ) (hn : (v ++ [m]).Nodup) (h : 1 ≤ N (v ++ [m])) :
    ∀ x ∈ v, x < m := by
  intro x hx
  by_contra hc
  rw [N_snoc_bad v m hn x hx hc] at h
  omega

theorem N_zero_of_big (P Q : List ℕ) (hn : (P ++ Q).Nodup) (hQ : Q ≠ []) (x : ℕ) (hx : x ∈ P)
    (hxQ : ∀ y ∈ Q, y < x) : N (P ++ Q) = 0 := by
  cases Q using List.reverseRecOn with
  | nil => exact absurd rfl hQ
  | append_singleton Q' e =>
    rw [← List.append_assoc] at hn ⊢
    exact N_snoc_bad (P ++ Q') e hn x (List.mem_append_left _ hx)
      (not_lt.mpr (le_of_lt (hxQ e (by simp))))

theorem term_le_G (v : List ℕ) (i : ℕ) (hi : i ≤ v.length) :
    N (v.take i) * N (v.drop i) ≤ G v :=
  Finset.single_le_sum (f := fun i => N (v.take i) * N (v.drop i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem N_le_G (v : List ℕ) : N v ≤ G v := by
  have := term_le_G v v.length le_rfl
  simpa [N_nil] using this

theorem G_nil : G [] = 1 := by simp [G, N_nil]

theorem exists_split {v : List ℕ} (h : 1 ≤ G v) :
    ∃ k ≤ v.length, 1 ≤ N (v.take k) ∧ 1 ≤ N (v.drop k) := by
  have hne : G v ≠ 0 := by omega
  obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_range] at hk
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hk0
  exact ⟨k, by omega, Nat.one_le_iff_ne_zero.mpr h1, Nat.one_le_iff_ne_zero.mpr h2⟩

theorem take_len_add (P Q : List ℕ) (j : ℕ) : (P ++ Q).take (P.length + j) = P ++ Q.take j := by
  simp [List.take_append]

theorem drop_len_add (P Q : List ℕ) (j : ℕ) : (P ++ Q).drop (P.length + j) = Q.drop j := by
  simp [List.drop_append]

/-- Gluing two overlapping words that both admit preimages. -/
theorem glue : ∀ n, ∀ A B C : List ℕ, C.length = n → (A ++ B ++ C).Nodup → B ≠ [] →
    1 ≤ N (A ++ B) → 1 ≤ N (B ++ C) → 1 ≤ N (A ++ B ++ C) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B C hC hn hB hAB hBC
  cases C using List.reverseRecOn with
  | nil => simpa using hAB
  | append_singleton C' c =>
    have hBeq := (List.dropLast_append_getLast hB).symm
    set b := B.getLast hB
    have hnAB : (A ++ B).Nodup := hn.sublist (List.sublist_append_left _ _)
    have hb : ∀ x ∈ A ++ B.dropLast, x < b := by
      have h1 : A ++ B = (A ++ B.dropLast) ++ [b] := by
        conv_lhs => rw [hBeq]
        simp
      rw [h1] at hnAB hAB
      exact N_snoc_lt _ b hnAB hAB
    have hnBC : (B ++ C' ++ [c]).Nodup := by
      have : (B ++ (C' ++ [c])).Nodup :=
        hn.sublist ((List.sublist_append_right A _).trans (by simp))
      simpa [List.append_assoc] using this
    have hBC' : 1 ≤ N (B ++ C' ++ [c]) := by simpa [List.append_assoc] using hBC
    have hc := N_snoc_lt _ c hnBC hBC'
    have hbc : b < c := hc b (List.mem_append_left _ (List.getLast_mem hB))
    have hall : ∀ x ∈ A ++ B ++ C', x < c := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact (hb x (List.mem_append_left _ hx)).trans hbc
        · exact hc x (List.mem_append_left _ hx)
      · exact hc x (List.mem_append_right _ hx)
    have hn' : (A ++ B ++ C' ++ [c]).Nodup := by simpa [List.append_assoc] using hn
    have hn'' : (A ++ B ++ C').Nodup := hn'.sublist (List.sublist_append_left _ _)
    rw [show A ++ B ++ (C' ++ [c]) = A ++ B ++ C' ++ [c] by simp, N_snoc _ c hn' hall]
    have hG : 1 ≤ G (B ++ C') := by rw [← N_snoc _ c hnBC (fun x hx => hc x hx)]; exact hBC'
    obtain ⟨k, hk, hk1, hk2⟩ := exists_split hG
    have hCl : C'.length < n := by simp at hC; omega
    by_cases hkB : B.length ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = B.length + j := ⟨k - B.length, by omega⟩
      have hk' : B.length + j ≤ B.length + C'.length := by simpa using hk
      rw [take_len_add] at hk1
      rw [drop_len_add] at hk2
      have hj : (C'.take j).length < n := by have := List.length_take_le j C'; omega
      have hsub : (A ++ B ++ C'.take j).Nodup :=
        hn''.sublist ((List.take_sublist j C').append_left _)
      have h3 := ih _ hj A B (C'.take j) rfl hsub hB hAB hk1
      have h4 := term_le_G (A ++ B ++ C') ((A ++ B).length + j) (by simp; omega)
      rw [take_len_add, drop_len_add] at h4
      nlinarith
    · push Not at hkB
      rw [List.take_append_of_le_length (by omega)] at hk1
      rw [List.drop_append_of_le_length (by omega)] at hk2
      have hB2 : B.drop k ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      have hsplit : A ++ B.take k ++ B.drop k = A ++ B := by
        rw [List.append_assoc, List.take_append_drop]
      have h3 := ih _ hCl (A ++ B.take k) (B.drop k) C' rfl (by rw [hsplit]; exact hn'')
        hB2 (by rw [hsplit]; exact hAB) hk2
      rw [hsplit] at h3
      exact h3.trans (N_le_G _)

/-- Two different splits with preimages force a preimage of the whole word. -/
theorem split_unique (v : List ℕ) (hv : v.Nodup) (i j : ℕ) (hij : i < j) (hj : j ≤ v.length)
    (h1 : 1 ≤ N (v.take j)) (h2 : 1 ≤ N (v.drop i)) : 1 ≤ N v := by
  have hAB : v.take i ++ (v.take j).drop i = v.take j := by
    have : (v.take j).take i = v.take i := by rw [List.take_take, min_eq_left hij.le]
    rw [← this, List.take_append_drop]
  have hBC : (v.take j).drop i ++ v.drop j = v.drop i := by
    conv_rhs => rw [← List.take_append_drop j v]
    rw [List.drop_append_of_le_length (by simp; omega)]
  have hABC : v.take i ++ (v.take j).drop i ++ v.drop j = v := by
    rw [hAB, List.take_append_drop]
  have hB : (v.take j).drop i ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have := glue _ (v.take i) ((v.take j).drop i) (v.drop j) rfl (by rw [hABC]; exact hv) hB
    (by rw [hAB]; exact h1) (by rw [hBC]; exact h2)
  rwa [hABC] at this

/-- A word with a preimage has many preimages once a new maximum is appended. -/
theorem G_ge : ∀ n, ∀ v : List ℕ, v.length = n → v.Nodup → 1 ≤ N v → v.length + 1 ≤ G v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hvn hn hpos
  cases v using List.reverseRecOn with
  | nil => simp [G_nil]
  | append_singleton u a =>
    have ha := N_snoc_lt u a hn hpos
    have hun : u.Nodup := hn.sublist (List.sublist_append_left _ _)
    have hGu : 1 ≤ G u := by rw [← N_snoc u a hn ha]; exact hpos
    obtain ⟨k, hk, hp, hq⟩ := exists_split hGu
    set X := u.take k with hXdef
    set Y := u.drop k with hYdef
    set p := N X
    set q := N Y
    have hXl : X.length = k := by simp [hXdef]; omega
    have hYl : Y.length = u.length - k := by simp [hYdef]
    have hlt : u.length < n := by simp at hvn; omega
    have hGX := ih X.length (by omega) X rfl (hun.sublist (List.take_sublist _ _)) hp
    have hGY := ih Y.length (by omega) Y rfl (hun.sublist (List.drop_sublist _ _)) hq
    -- the terms of G (u ++ [a])
    let T : ℕ → ℕ := fun i => N ((u ++ [a]).take i) * N ((u ++ [a]).drop i)
    have hTi : ∀ i ≤ u.length, T i = N (u.take i) * N (u.drop i ++ [a]) := by
      intro i hi
      simp only [T]
      rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
    have hdrop_n : ∀ i ≤ u.length, (u.drop i ++ [a]).Nodup := fun i _ =>
      hn.sublist ((List.drop_sublist i u).append_right _)
    have hdrop_lt : ∀ i, ∀ x ∈ u.drop i, x < a := fun i x hx => ha x (List.mem_of_mem_drop hx)
    have hGv : G (u ++ [a]) = (∑ i ∈ range (u.length + 1), T i) + T (u.length + 1) := by
      simp only [G, List.length_append, List.length_singleton]
      rw [Finset.sum_range_succ]
    have hTlast : T (u.length + 1) = G u := by
      simp only [T]
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp), N_nil, mul_one,
        N_snoc u a hn ha]
    have hpq : p * q ≤ G u := term_le_G u k hk
    have hsub : ∑ i ∈ range (k + 1), T i ≤ ∑ i ∈ range (u.length + 1), T i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    have hTk : T k = p * G Y := by
      rw [hTi k hk, N_snoc Y a (hdrop_n k hk) (hdrop_lt k)]
    have hTsmall : ∀ i ∈ range k, q * (N (X.take i) * N (X.drop i)) ≤ T i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hTi i (by omega), N_snoc _ a (hdrop_n i (by omega)) (hdrop_lt i)]
      have h1 := term_le_G (u.drop i) (k - i) (by simp; omega)
      have e1 : (u.drop i).take (k - i) = X.drop i := by rw [hXdef, List.drop_take]
      have e2 : (u.drop i).drop (k - i) = Y := by
        rw [List.drop_drop, hYdef]; congr 1; omega
      have e3 : u.take i = X.take i := by rw [hXdef, List.take_take, min_eq_left hi.le]
      rw [e1, e2] at h1
      rw [e3]
      calc q * (N (X.take i) * N (X.drop i)) = N (X.take i) * (N (X.drop i) * q) := by ring
        _ ≤ N (X.take i) * G (u.drop i) := Nat.mul_le_mul_left _ h1
    have hSX : G X = (∑ i ∈ range k, N (X.take i) * N (X.drop i)) + p := by
      simp only [G, hXl]
      rw [Finset.sum_range_succ, List.take_of_length_le (by omega),
        List.drop_of_length_le (by omega), N_nil, mul_one]
    set SX := ∑ i ∈ range k, N (X.take i) * N (X.drop i)
    have hsum1 : q * SX ≤ ∑ i ∈ range k, T i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hTsmall
    rw [Finset.sum_range_succ] at hsub
    have e4 : SX + p ≤ q * (SX + p) := Nat.le_mul_of_pos_left _ hq
    have e5 : G Y ≤ p * G Y := Nat.le_mul_of_pos_left _ hp
    have hbig : q * SX + p * G Y + p * q ≤ G (u ++ [a]) := by
      rw [hGv, hTlast]; rw [hTk] at hsub; linarith
    have e6 : q * (SX + p) = q * SX + p * q := by ring
    have hYl' : Y.length + k = u.length := by omega
    simp only [List.length_append, List.length_singleton]
    linarith

end FertH2

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

/-- The count only depends on the relative order of the letters. -/
theorem N_map (g : ℕ → ℕ) : ∀ n, ∀ w : List ℕ, w.length = n → w.Nodup →
    (∀ x ∈ w, ∀ y ∈ w, x < y → g x < g y) → N (w.map g) = N w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwl hn hg
  have hinj : ∀ x ∈ w, ∀ y ∈ w, g x = g y → x = y := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact absurd he (ne_of_lt (hg x hx y hy h))
    · exact h
    · exact absurd he (ne_of_gt (hg y hy x hx h))
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton v m =>
    have hmn : (List.map g v ++ [g m]).Nodup := by
      have := hn.map_on hinj
      simpa using this
    rw [List.map_append, List.map_singleton]
    by_cases hall : ∀ x ∈ v, x < m
    · have hall' : ∀ x ∈ List.map g v, x < g m := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hg x (by simp [hx]) m (by simp) (hall x hx)
      rw [N_snoc _ _ hmn hall', N_snoc _ _ hn hall]
      unfold G
      rw [List.length_map]
      apply Finset.sum_congr rfl
      intro i hi
      have hvn : v.Nodup := hn.sublist (List.sublist_append_left _ _)
      have hvl : v.length < n := by simp at hwl; omega
      have hgv : ∀ x ∈ v, ∀ y ∈ v, x < y → g x < g y := fun x hx y hy =>
        hg x (by simp [hx]) y (by simp [hy])
      rw [← List.map_take, ← List.map_drop,
        ih (v.take i).length (lt_of_le_of_lt (List.length_take_le' _ _) hvl) (v.take i) rfl
          (hvn.sublist (List.take_sublist _ _))
          (fun x hx y hy => hgv x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)),
        ih (v.drop i).length (lt_of_le_of_lt (by simp) hvl) (v.drop i) rfl
          (hvn.sublist (List.drop_sublist _ _))
          (fun x hx y hy => hgv x (List.mem_of_mem_drop hx) y (List.mem_of_mem_drop hy))]
    · push Not at hall
      obtain ⟨x, hx, hmx⟩ := hall
      have hxm : x ≠ m := by
        intro h
        subst h
        exact (List.nodup_append.mp hn).2.2 x hx x (by simp) rfl
      have hlt : m < x := lt_of_le_of_ne hmx (Ne.symm hxm)
      have hgx : ¬ g x < g m := not_lt.mpr (le_of_lt (hg m (by simp) x (by simp [hx]) hlt))
      rw [N_snoc_bad _ _ hmn (g x) (List.mem_map_of_mem hx) hgx, N_snoc_bad _ _ hn x hx (by omega)]

theorem le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Products of counts are counts of a slightly longer word. -/
theorem product (l1 l2 : List ℕ) (h1 : l1.Nodup) (h2 : l2.Nodup) (hl1 : l1 ≠ [])
    (hl2 : l2 ≠ []) : ∃ u : List ℕ, u.Nodup ∧ u.length = l1.length + l2.length + 1 ∧
      N u = N l1 * N l2 := by
  set K := l2.sum + 1
  set T := K + l1.sum + 1
  set l1' := l1.map (· + K) with hl1'
  have hK2 : ∀ y ∈ l2, y < K := fun y hy => by have := le_sum_of_mem' hy; omega
  have hK1 : ∀ x ∈ l1', K ≤ x := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    omega
  have hT1 : ∀ x ∈ l1', x < T := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have := le_sum_of_mem' hz
    omega
  have hn1 : l1'.Nodup := h1.map (fun a b h => by simpa using h)
  have hall : ∀ x ∈ l1' ++ l2, x < T := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT1 x hx
    · have := hK2 x hx; omega
  have hn12 : (l1' ++ l2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn1, h2, fun a ha b hb hab => ?_⟩
    have := hK1 a ha
    have := hK2 b hb
    omega
  have hnu : (l1' ++ l2 ++ [T]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn12, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb
    have := hall a ha
    omega
  have hl1'l : l1'.length = l1.length := by simp [hl1']
  refine ⟨l1' ++ l2 ++ [T], hnu, by simp only [List.length_append, List.length_singleton, hl1'l], ?_⟩
  rw [N_snoc _ _ hnu hall]
  unfold G
  rw [Finset.sum_eq_single_of_mem l1'.length (by simp)]
  · rw [List.take_left, List.drop_left,
      N_map (· + K) _ l1 rfl h1 (fun x _ y _ h => by omega)]
  · intro i hi hne
    rw [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with h | h
    · rw [List.drop_append_of_le_length h.le]
      have hne' : l1'.drop i ≠ [] := by
        intro he
        have := congrArg List.length he
        simp at this
        omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (l1'.drop i) hne'
      have hnd : (l1'.drop i ++ l2).Nodup := by
        rw [← List.drop_append_of_le_length h.le]
        exact hn12.sublist (List.drop_sublist _ _)
      have hz := N_zero_of_big (l1'.drop i) l2 hnd hl2 x hx
        (fun y hy => lt_of_lt_of_le (hK2 y hy) (hK1 x (List.mem_of_mem_drop hx)))
      rw [hz, mul_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, i = l1'.length + j := ⟨i - l1'.length, by omega⟩
      rw [take_len_add]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l1' (by simpa [hl1'] using hl1)
      have hj : l2.take j ≠ [] := by
        intro he
        rcases List.take_eq_nil_iff.mp he with h0 | h0
        · omega
        · exact hl2 h0
      have hnd : (l1' ++ l2.take j).Nodup := by
        rw [← take_len_add]
        exact hn12.sublist (List.take_sublist _ _)
      have hz := N_zero_of_big l1' (l2.take j) hnd hj x hx
        (fun y hy => lt_of_lt_of_le (hK2 y (List.mem_of_mem_take hy)) (hK1 x hx))
      rw [hz, zero_mul]

theorem N_single (x : ℕ) : N [x] = 1 := by
  rw [show [x] = [] ++ [x] from rfl, N_snoc [] x (by simp) (by simp), G_nil]

theorem N_10 : N [1, 0] = 0 :=
  N_snoc_bad [1] 0 (by decide) 1 (by simp) (by decide)

theorem N_02 : N [0, 2] = 2 := by
  rw [show [0, 2] = [0] ++ [2] from rfl, N_snoc _ _ (by decide) (by simp)]
  simp [G, Finset.sum_range_succ, N_nil, N_single]

theorem N_102 : N [1, 0, 2] = 1 := by
  rw [show [1, 0, 2] = [1, 0] ++ [2] from rfl, N_snoc _ _ (by decide) (by simp)]
  simp [G, Finset.sum_range_succ, N_nil, N_single, N_10]

theorem N_four : N [1, 0, 2, 3] = 4 := by
  rw [show [1, 0, 2, 3] = [1, 0, 2] ++ [3] from rfl, N_snoc _ _ (by decide) (by simp)]
  simp [G, Finset.sum_range_succ, N_nil, N_single, N_10, N_02, N_102]

end FertH2

namespace FertH2

open OMA.S_arxiv_1809_04421 Finset

/-- Every positive count is attained by a word of length at most the count. -/
theorem main_wit : ∀ n, ∀ w : List ℕ, w.length = n → w.Nodup → 1 ≤ N w →
    ∃ l : List ℕ, l.Nodup ∧ N l = N w ∧ l.length ≤ N w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwl hn hpos
  cases w using List.reverseRecOn with
  | nil => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | append_singleton v m =>
    have hall := N_snoc_lt v m hn hpos
    have hNw := N_snoc v m hn hall
    have hvn : v.Nodup := hn.sublist (List.sublist_append_left _ _)
    have hvl : v.length < n := by simp at hwl; omega
    by_cases hv0 : 1 ≤ N v
    · refine ⟨v ++ [m], hn, rfl, ?_⟩
      rw [hNw]
      have := G_ge _ v rfl hvn hv0
      simpa using this
    · have hG : 1 ≤ G v := by rw [← hNw]; exact hpos
      obtain ⟨i, hi, ha, hb⟩ := exists_split hG
      have hsingle : G v = N (v.take i) * N (v.drop i) := by
        unfold G
        apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))
        intro j hj hji
        rw [Finset.mem_range] at hj
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
        rcases lt_or_gt_of_ne hji with h | h
        · exact hv0 (split_unique v hvn j i h hi (by omega) (by omega))
        · exact hv0 (split_unique v hvn i j h (by omega) (by omega) hb)
      rw [hNw, hsingle]
      set a := N (v.take i)
      set b := N (v.drop i)
      obtain ⟨l1, hl1n, hl1N, hl1l⟩ := ih _ (lt_of_le_of_lt (List.length_take_le' _ _) hvl)
        (v.take i) rfl (hvn.sublist (List.take_sublist _ _)) ha
      obtain ⟨l2, hl2n, hl2N, hl2l⟩ := ih _ (lt_of_le_of_lt (by simp) hvl)
        (v.drop i) rfl (hvn.sublist (List.drop_sublist _ _)) hb
      by_cases ha1 : a = 1
      · exact ⟨l2, hl2n, by rw [hl2N, ha1, one_mul], by rw [ha1, one_mul]; exact hl2l⟩
      by_cases hb1 : b = 1
      · exact ⟨l1, hl1n, by rw [hl1N, hb1, mul_one], by rw [hb1, mul_one]; exact hl1l⟩
      by_cases h22 : a = 2 ∧ b = 2
      · refine ⟨[1, 0, 2, 3], by decide, ?_, ?_⟩
        · rw [N_four, h22.1, h22.2]
        · rw [h22.1, h22.2]; simp
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have hl1ne : l1 ≠ [] := by
        rintro rfl
        rw [N_nil] at hl1N
        omega
      have hl2ne : l2 ≠ [] := by
        rintro rfl
        rw [N_nil] at hl2N
        omega
      obtain ⟨u, hun, hul, huN⟩ := product l1 l2 hl1n hl2n hl1ne hl2ne
      refine ⟨u, hun, by rw [huN, hl1N, hl2N], ?_⟩
      rw [hul]
      have key : a + b + 1 ≤ a * b := by
        rcases Nat.lt_or_ge 2 a with h | h
        · nlinarith
        · have hA : a = 2 := by omega
          have hB : 3 ≤ b := by
            by_contra hc
            exact h22 ⟨hA, by omega⟩
          rw [hA]
          omega
      linarith

theorem word_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)

theorem word_injective {n : ℕ} : Function.Injective (word (n := n)) := by
  intro σ τ h
  have h' := List.ofFn_injective h
  ext i
  exact congrFun h' i

theorem perm_of_list (l : List ℕ) (hn : l.Nodup) (hl : ∀ x ∈ l, x < l.length) :
    ∃ σ : Equiv.Perm (Fin l.length), word σ = l := by
  let f : Fin l.length → Fin l.length := fun i => ⟨l.get i, hl _ (List.get_mem l i)⟩
  have hf : Function.Injective f := by
    intro i j h
    have : l.get i = l.get j := congrArg Fin.val h
    exact (hn.get_inj_iff).mp this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  simp only [word, Equiv.ofBijective_apply, f]
  exact List.ofFn_get l

theorem perm_of_list' (n : ℕ) (l : List ℕ) (hlen : l.length = n) (hn : l.Nodup)
    (hl : ∀ x ∈ l, x < n) : ∃ σ : Equiv.Perm (Fin n), word σ = l := by
  subst hlen
  exact perm_of_list l hn hl

theorem fertility_eq {n : ℕ} (π : Equiv.Perm (Fin n)) : fertility π = N (word π) := by
  unfold fertility N
  rw [← Finset.card_image_of_injective _ word_injective]
  congr 1
  ext l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_S]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨?_, hσ⟩
    have := stackSort_perm (word σ) []
    rw [hσ, List.append_nil] at this
    exact this.symm
  · rintro ⟨hp, hs⟩
    have hlen : l.length = n := by rw [hp.length_eq]; simp [word]
    have hln : l.Nodup := hp.nodup_iff.mpr (word_nodup π)
    have hlt : ∀ x ∈ l, x < n := by
      intro x hx
      have hx' := hp.subset hx
      simp only [word, List.mem_ofFn] at hx'
      obtain ⟨i, rfl⟩ := hx'
      exact (π i).isLt
    obtain ⟨σ, hσ⟩ := perm_of_list' n l hlen hln hlt
    exact ⟨σ, by rw [hσ]; exact hs, hσ⟩

/-- Replace the letters of a word by their ranks. -/
theorem standardize (l : List ℕ) (hn : l.Nodup) : ∃ l' : List ℕ, l'.length = l.length ∧
    l'.Nodup ∧ (∀ x ∈ l', x < l.length) ∧ N l' = N l := by
  let r : ℕ → ℕ := fun x => (l.toFinset.filter (· < x)).card
  have hmono : ∀ x ∈ l, ∀ y ∈ l, x < y → r x < r y := by
    intro x hx y hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simp [hx, hxy]
      · simp
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
  have hinj : ∀ x ∈ l, ∀ y ∈ l, r x = r y → x = y := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact absurd he (ne_of_lt (hmono x hx y hy h))
    · exact h
    · exact absurd he (ne_of_gt (hmono y hy x hx h))
  refine ⟨l.map r, by simp, hn.map_on hinj, ?_, N_map r _ l rfl hn hmono⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  rw [← List.toFinset_card_of_nodup hn]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨x, List.mem_toFinset.mpr hx, by simp⟩

theorem solution_main : OMA.R_arxiv_1809_04421_R1.H2 := by
  intro f hf hfert
  obtain ⟨n, π, hπ⟩ := hfert
  rw [fertility_eq] at hπ
  obtain ⟨l, hl, hNl, hlen⟩ := main_wit _ (word π) rfl (word_nodup π) (by omega)
  obtain ⟨l', h1, h2, h3, h4⟩ := standardize l hl
  obtain ⟨σ, hσ⟩ := perm_of_list' l.length l' h1 h2 h3
  refine ⟨l.length, by omega, σ, ?_⟩
  rw [fertility_eq, hσ, h4, hNl, hπ]

end FertH2

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1.H2 := FertH2.solution_main
