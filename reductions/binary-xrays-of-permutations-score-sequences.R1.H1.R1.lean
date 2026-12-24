import OMAReductions.R_binary_xrays_of_permutations_score_sequences_R1

-- Reduction binary-xrays-of-permutations-score-sequences.R1.H1.R1: step H1 of binary-xrays-of-permutations-score-sequences.R1 (every lattice point is reached, 5 ≤ n ≤ 12).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- What is proved here, with no gaps: the cases n = 5, 6, 7, 8, 9, 10 (9, 22, 59, 167, 490, 1486 lattice
-- points). A generator `G` (an explicit `Nat.rec` term, repeated inline because a reduction file may not
-- declare definitions) lists strictly increasing lists with the prefix bounds of the polytope;
-- `mem_gen` proves that every lattice point is listed (completeness, for every n). For each listed point
-- an explicit permutation `w` (as a list) is given, and the kernel checks by `decide +kernel` that `w` is
-- a permutation of `Fin n` and that `w_j + 1 + j` are distinct values of the point (`leaf` turns this into
-- a binary X-ray and the increasing rearrangement). The checks are split by the first one or two
-- coordinates, each its own kernel check.
-- What is left: H1 (n = 11, 4639 lattice points) and H2 (n = 12, 14805 lattice points), the same finite
-- check (a brute-force search finds witnesses for every point).

namespace OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1

/-- Every lattice point for `n = 11` is the increasing rearrangement of `(w_1, w_2 + 1, …, w_n + n - 1)`
for a permutation `w` with binary X-ray (a finite check). -/
def H1 : Prop :=
  ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 11, ∃ w : Equiv.Perm (Fin 11),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w)

/-- The same for `n = 12` (a finite check). -/
def H2 : Prop :=
  ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 12, ∃ w : Equiv.Perm (Fin 12),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w)

theorem sum_lb : ∀ (T : List ℕ) (m : ℕ), T.Pairwise (· < ·) → (∀ a ∈ T, m ≤ a) →
    2 * T.length * m + T.length * T.length ≤ 2 * T.sum + T.length
  | [], m, _, _ => by simp
  | a :: t, m, hp, hm => by
    rw [List.pairwise_cons] at hp
    have ha : m ≤ a := hm a (by simp)
    have ih := sum_lb t (a + 1) hp.2 (fun b hb => hp.1 b hb)
    simp only [List.length_cons, List.sum_cons]
    nlinarith

theorem mem_gen (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → List (List ℕ))
    (hG0 : ∀ k s lo, G 0 k s lo = if s = n * n then [[]] else [])
    (hGs : ∀ r k s lo, G (r + 1) k s lo =
      (List.range' lo ((2 * (n * n - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap
        (fun v => if (k + 1) * (k + 1) ≤ s + v then (G r (k + 1) (s + v) (v + 1)).map (v :: ·)
          else [])) :
    ∀ (T : List ℕ) (k s lo : ℕ), T.Pairwise (· < ·) → (∀ a ∈ T, lo ≤ a) →
      (∀ j, 1 ≤ j → j ≤ T.length → (k + j) * (k + j) ≤ s + (T.take j).sum) →
      s + T.sum = n * n → T ∈ G T.length k s lo := by
  intro T
  induction T with
  | nil =>
    intro k s lo _ _ _ hs
    simp only [List.sum_nil, Nat.add_zero] at hs
    simp [hG0, hs]
  | cons v t ih =>
    intro k s lo hp hlo hpre hs
    rw [List.pairwise_cons] at hp
    simp only [List.length_cons, List.sum_cons] at hs ⊢
    rw [hGs, List.mem_flatMap]
    refine ⟨v, ?_, ?_⟩
    · rw [List.mem_range'_1]
      have hlb := sum_lb t (v + 1) hp.2 (fun b hb => hp.1 b hb)
      have hv : v ≤ (2 * (n * n - s) - t.length * (t.length + 1)) / (2 * (t.length + 1)) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have e : n * n - s = v + t.sum := by omega
        rw [e]
        have : v * (2 * (t.length + 1)) + t.length * (t.length + 1) ≤ 2 * (v + t.sum) := by
          nlinarith
        omega
      have := hlo v (by simp)
      omega
    · have h1 := hpre 1 le_rfl (by simp)
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
        Nat.add_zero] at h1
      simp only [h1, ↓reduceIte]
      refine List.mem_map.2 ⟨t, ih (k + 1) (s + v) (v + 1) hp.2 (fun b hb => hp.1 b hb) ?_ ?_, rfl⟩
      · intro j hj1 hjl
        have := hpre (j + 1) (by omega) (by simp; omega)
        simp only [List.take_succ_cons, List.sum_cons] at this
        have e : k + 1 + j = k + (j + 1) := by omega
        rw [e]; omega
      · omega

theorem exists_of_zip {α β : Type} (P : α → β → Prop) : ∀ (A : List α) (B : List β),
    A.length = B.length → (∀ p ∈ A.zip B, P p.1 p.2) → ∀ a ∈ A, ∃ b ∈ B, P a b
  | [], _, _, _, a, ha => by simp at ha
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | a :: A, b :: B, hl, hp, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨b, by simp, hp (c, b) (by simp)⟩
    · obtain ⟨d, hd, hPd⟩ := exists_of_zip P A B (by simpa using hl)
        (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) c hc
      exact ⟨d, List.mem_cons_of_mem _ hd, hPd⟩

theorem leaf (n : ℕ) (x : Fin n → ℤ) (f : Fin n → ℕ) (hxf : ∀ i, x i = f i) (hf : StrictMono f)
    (hmono : Monotone x) (w : List ℕ) (hlen : w.length = n) (hlt : ∀ a ∈ w, a < n)
    (hnd : w.Nodup) (hmem : ∀ j : Fin n, w.getD j 0 + 1 + j ∈ List.ofFn f)
    (hnd2 : (List.ofFn fun j : Fin n => w.getD j 0 + 1 + j).Nodup) :
    ∃ p : Equiv.Perm (Fin n), OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray p ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq p) := by
  have hb : ∀ i : Fin n, w.getD i 0 < n := by
    intro i
    have hi : (i : ℕ) < w.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact hlt _ (List.getElem_mem hi)
  let pf : Fin n → Fin n := fun i => ⟨w.getD i 0, hb i⟩
  have hinj : Function.Injective pf := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [pf] at h
    have hi : (i : ℕ) < w.length := by omega
    have hj : (j : ℕ) < w.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective pf (Finite.injective_iff_bijective.1 hinj)
  let g : Fin n → ℕ := fun j => w.getD j 0 + 1 + j
  have hg : Function.Injective g := List.nodup_ofFn.1 hnd2
  have hsh : ∀ j, OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq p j = (g j : ℤ) := by
    intro j
    simp only [OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq, p, Equiv.ofBijective_apply, pf, g]
    push_cast; ring
  have hshinj : Function.Injective (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq p) := by
    intro i j hij
    rw [hsh, hsh] at hij
    exact hg (by exact_mod_cast hij)
  refine ⟨p, OMA.R_binary_xrays_of_permutations_score_sequences_R1.binary_of_inj hshinj, hmono, ?_⟩
  have hsub : Finset.univ.image g ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (hmem j)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have heq : Finset.univ.image g = Finset.univ.image f := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hg]
    exact Finset.card_image_le
  have hex : ∀ i, ∃ j, g j = f i := by
    intro i
    have : f i ∈ Finset.univ.image g := by rw [heq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  let τ : Fin n → Fin n := fun i => (hex i).choose
  have hτ : ∀ i, g (τ i) = f i := fun i => (hex i).choose_spec
  have hτinj : Function.Injective τ := by
    intro i j hij
    apply hf.injective
    rw [← hτ i, ← hτ j, hij]
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj), fun i => ?_⟩
  rw [Equiv.ofBijective_apply, hsh, hτ, hxf]


theorem descend (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → List (List ℕ))
    (hGs : ∀ r k s lo, G (r + 1) k s lo =
      (List.range' lo ((2 * (n * n - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap
        (fun v => if (k + 1) * (k + 1) ≤ s + v then (G r (k + 1) (s + v) (v + 1)).map (v :: ·)
          else []))
    (Q : List ℕ → Prop) (r k s lo : ℕ)
    (h : ∀ v ∈ List.range' lo ((2 * (n * n - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo),
      (k + 1) * (k + 1) ≤ s + v → ∀ T ∈ G r (k + 1) (s + v) (v + 1), Q (v :: T)) :
    ∀ T ∈ G (r + 1) k s lo, Q T := by
  intro T hT
  rw [hGs, List.mem_flatMap] at hT
  obtain ⟨v, hv, hT⟩ := hT
  by_cases hc : (k + 1) * (k + 1) ≤ s + v
  · simp only [hc, ↓reduceIte] at hT
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
    exact h v hv hc T' hT'
  · simp [hc] at hT

theorem chunk (n : ℕ) (pre : List ℕ) (A table : List (List ℕ))
    (hc : A.length = table.length ∧ ∀ p ∈ A.zip table, (p.2.length = n ∧ (∀ a ∈ p.2, a < n) ∧ p.2.Nodup ∧ (∀ j : Fin n, p.2.getD j 0 + 1 + j ∈ (pre ++ p.1)) ∧ (List.ofFn fun j : Fin n => p.2.getD j 0 + 1 + j).Nodup)) :
    ∀ T ∈ A, ∃ w : List ℕ, (w.length = n ∧ (∀ a ∈ w, a < n) ∧ w.Nodup ∧ (∀ j : Fin n, w.getD j 0 + 1 + j ∈ (pre ++ T)) ∧ (List.ofFn fun j : Fin n => w.getD j 0 + 1 + j).Nodup) := by
  intro T hT
  obtain ⟨w, -, hw⟩ := exists_of_zip (fun (L w : List ℕ) => (w.length = n ∧ (∀ a ∈ w, a < n) ∧ w.Nodup ∧ (∀ j : Fin n, w.getD j 0 + 1 + j ∈ (pre ++ L)) ∧ (List.ofFn fun j : Fin n => w.getD j 0 + 1 + j).Nodup)) _ _ hc.1 hc.2 _ hT
  exact ⟨w, hw⟩

theorem surj_of_check (n : ℕ) (hn : 1 ≤ n) (G : ℕ → ℕ → ℕ → ℕ → List (List ℕ))
    (hG0 : ∀ k s lo, G 0 k s lo = if s = n * n then [[]] else [])
    (hGs : ∀ r k s lo, G (r + 1) k s lo =
      (List.range' lo ((2 * (n * n - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap
        (fun v => if (k + 1) * (k + 1) ≤ s + v then (G r (k + 1) (s + v) (v + 1)).map (v :: ·)
          else []))
    (hall : ∀ T ∈ G n 0 0 0, ∃ w : List ℕ, (w.length = n ∧ (∀ a ∈ w, a < n) ∧ w.Nodup ∧ (∀ j : Fin n, w.getD j 0 + 1 + j ∈ T) ∧ (List.ofFn fun j : Fin n => w.getD j 0 + 1 + j).Nodup)) :
    ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints n, ∃ w : Equiv.Perm (Fin n),
      OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) := by
  intro x hx
  obtain ⟨hk, hs, hd⟩ := hx
  have inc : ∀ d i (h : i + d < n), x ⟨i, by omega⟩ + d ≤ x ⟨i + d, h⟩ := by
    intro d
    induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := hd ⟨i + d, by omega⟩ ⟨i + (d + 1), h⟩ (by simp; omega)
      push_cast; linarith
  have hmono' : ∀ i j : Fin n, i ≤ j → x i + ((j : ℕ) - (i : ℕ) : ℕ) ≤ x j := by
    intro i j hij
    have := inc ((j : ℕ) - i) i (by omega)
    have e : (⟨(i : ℕ) + ((j : ℕ) - i), by omega⟩ : Fin n) = j := by
      ext; simp; rw [Fin.le_def] at hij; omega
    rw [e] at this
    exact this
  have hmono : Monotone x := by
    intro i j hij
    have := hmono' i j hij
    have : (0 : ℤ) ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) := by positivity
    linarith
  have hx0 : 1 ≤ x ⟨0, hn⟩ := by
    have h := hk 1 le_rfl hn
    have e : Finset.univ.filter (fun i : Fin n => (i : ℕ) < 1) = {⟨0, hn⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [e, Finset.sum_singleton] at h
    simpa using h
  have hpos : ∀ i, 0 ≤ x i := by
    intro i
    have := hmono (show (⟨0, hn⟩ : Fin n) ≤ i from Fin.mk_le_of_le_val (Nat.zero_le _))
    linarith
  let f : Fin n → ℕ := fun i => (x i).toNat
  have hxf : ∀ i, x i = f i := fun i => (Int.toNat_of_nonneg (hpos i)).symm
  have hf : StrictMono f := by
    intro i j hij
    have := hmono' i j hij.le
    have h1 : (1 : ℤ) ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) := by
      rw [Fin.lt_def] at hij; exact_mod_cast (by omega : 1 ≤ (j : ℕ) - (i : ℕ))
    have : x i < x j := by linarith
    rw [hxf, hxf] at this
    exact_mod_cast this
  have hT := mem_gen n G hG0 hGs (List.ofFn f) 0 0 0
    (List.pairwise_ofFn.2 (fun i j hij => hf hij)) (fun a _ => Nat.zero_le a)
    (by
      intro j hj1 hjn
      rw [List.length_ofFn] at hjn
      have h := hk j hj1 hjn
      rw [List.sum_take_ofFn]
      simp_rw [hxf] at h
      rw [← Nat.cast_sum] at h
      have : j ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), f i := by
        exact_mod_cast h
      rw [Nat.zero_add, Nat.zero_add, ← pow_two]; exact this)
    (by
      rw [List.sum_ofFn, Nat.zero_add]
      simp_rw [hxf] at hs
      rw [← Nat.cast_sum] at hs
      have : ∑ i, f i = n ^ 2 := by exact_mod_cast hs
      rw [this, pow_two])
  rw [List.length_ofFn] at hT
  obtain ⟨w, hw1, hw2, hw3, hw4, hw5⟩ := hall _ hT
  exact leaf n x f hxf hf hmono w hw1 hw2 hw3 hw4 hw5


theorem surj5_1 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 5 * 5 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (5 * 5 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 4 1 1 2,
    ∃ w : List ℕ, (w.length = 5 ∧ (∀ a ∈ w, a < 5) ∧ w.Nodup ∧ (∀ j : Fin 5, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 5 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 5 [1] _ [[0, 1, 2, 3, 4], [0, 1, 3, 4, 2], [0, 2, 3, 1, 4], [0, 2, 4, 1, 3]]
    (by decide +kernel)

theorem surj5_2 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 5 * 5 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (5 * 5 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 4 1 2 3,
    ∃ w : List ℕ, (w.length = 5 ∧ (∀ a ∈ w, a < 5) ∧ w.Nodup ∧ (∀ j : Fin 5, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 5 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 5 [2] _ [[1, 2, 0, 3, 4], [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 2, 3, 4, 0]]
    (by decide +kernel)

theorem surj5_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 5 * 5 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (5 * 5 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 4 1 3 4,
    ∃ w : List ℕ, (w.length = 5 ∧ (∀ a ∈ w, a < 5) ∧ w.Nodup ∧ (∀ j : Fin 5, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 5 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 5 [3] _ [[2, 3, 4, 0, 1]]
    (by decide +kernel)

theorem surj5 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 5, ∃ w : Equiv.Perm (Fin 5),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 5 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 5 * 5 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (5 * 5 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 5 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 5 * 5 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (5 * 5 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 5 ∧ (∀ a ∈ w, a < 5) ∧ w.Nodup ∧ (∀ j : Fin 5, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 5 => w.getD j 0 + 1 + j).Nodup)) 4 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact surj5_1
      · exact surj5_2
      · exact surj5_3))

theorem surj6_1 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 6 * 6 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (6 * 6 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 5 1 1 2,
    ∃ w : List ℕ, (w.length = 6 ∧ (∀ a ∈ w, a < 6) ∧ w.Nodup ∧ (∀ j : Fin 6, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 6 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 6 [1] _ [[0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 5, 3], [0, 1, 3, 4, 2, 5], [0, 1, 3, 5, 2, 4], [0, 2, 3, 1, 4, 5], [0, 2, 4, 1, 3, 5], [0, 2, 4, 1, 5, 3], [0, 2, 3, 4, 5, 1], [0, 3, 4, 5, 1, 2]]
    (by decide +kernel)

theorem surj6_2 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 6 * 6 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (6 * 6 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 5 1 2 3,
    ∃ w : List ℕ, (w.length = 6 ∧ (∀ a ∈ w, a < 6) ∧ w.Nodup ∧ (∀ j : Fin 6, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 6 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 6 [2] _ [[1, 2, 0, 3, 4, 5], [1, 2, 0, 4, 5, 3], [1, 3, 0, 2, 4, 5], [1, 3, 0, 4, 2, 5], [1, 3, 0, 5, 2, 4], [1, 4, 0, 3, 5, 2], [1, 2, 3, 4, 0, 5], [1, 2, 3, 5, 0, 4], [1, 2, 5, 3, 0, 4], [1, 2, 4, 5, 3, 0]]
    (by decide +kernel)

theorem surj6_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 6 * 6 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (6 * 6 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 5 1 3 4,
    ∃ w : List ℕ, (w.length = 6 ∧ (∀ a ∈ w, a < 6) ∧ w.Nodup ∧ (∀ j : Fin 6, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 6 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 6 [3] _ [[2, 3, 4, 0, 1, 5], [2, 3, 1, 4, 5, 0], [2, 3, 5, 0, 4, 1]]
    (by decide +kernel)

theorem surj6 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 6, ∃ w : Equiv.Perm (Fin 6),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 6 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 6 * 6 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (6 * 6 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 6 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 6 * 6 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (6 * 6 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 6 ∧ (∀ a ∈ w, a < 6) ∧ w.Nodup ∧ (∀ j : Fin 6, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 6 => w.getD j 0 + 1 + j).Nodup)) 5 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact surj6_1
      · exact surj6_2
      · exact surj6_3))

theorem surj7_1 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 6 1 1 2,
    ∃ w : List ℕ, (w.length = 7 ∧ (∀ a ∈ w, a < 7) ∧ w.Nodup ∧ (∀ j : Fin 7, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 7 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 7 [1] _ [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 6, 4], [0, 1, 2, 4, 5, 3, 6], [0, 1, 2, 4, 6, 3, 5], [0, 1, 3, 4, 2, 5, 6], [0, 1, 3, 5, 2, 4, 6], [0, 1, 3, 5, 2, 6, 4], [0, 1, 3, 4, 5, 6, 2], [0, 1, 4, 5, 6, 2, 3], [0, 2, 3, 1, 4, 5, 6], [0, 2, 3, 1, 5, 6, 4], [0, 2, 4, 1, 3, 5, 6], [0, 2, 4, 1, 5, 3, 6], [0, 2, 4, 1, 6, 3, 5], [0, 2, 5, 1, 4, 6, 3], [0, 2, 3, 4, 5, 1, 6], [0, 2, 3, 4, 6, 1, 5], [0, 2, 3, 6, 4, 1, 5], [0, 2, 3, 5, 6, 4, 1], [0, 3, 4, 5, 1, 2, 6], [0, 3, 4, 2, 5, 6, 1], [0, 3, 4, 6, 1, 5, 2]]
    (by decide +kernel)

theorem surj7_2 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 6 1 2 3,
    ∃ w : List ℕ, (w.length = 7 ∧ (∀ a ∈ w, a < 7) ∧ w.Nodup ∧ (∀ j : Fin 7, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 7 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 7 [2] _ [[1, 2, 0, 3, 4, 5, 6], [1, 2, 0, 3, 5, 6, 4], [1, 2, 0, 4, 5, 3, 6], [1, 2, 0, 4, 6, 3, 5], [1, 3, 0, 2, 4, 5, 6], [1, 3, 0, 2, 5, 6, 4], [1, 3, 0, 4, 2, 5, 6], [1, 3, 0, 5, 2, 4, 6], [1, 3, 0, 5, 2, 6, 4], [1, 3, 0, 4, 5, 6, 2], [1, 4, 0, 3, 5, 2, 6], [1, 4, 0, 3, 6, 2, 5], [1, 4, 0, 3, 5, 6, 2], [1, 4, 0, 5, 6, 2, 3], [1, 2, 3, 4, 0, 5, 6], [1, 2, 3, 5, 0, 4, 6], [1, 2, 3, 5, 0, 6, 4], [1, 2, 5, 3, 0, 4, 6], [1, 2, 5, 3, 0, 6, 4], [1, 2, 4, 5, 0, 6, 3], [1, 2, 5, 6, 0, 3, 4], [1, 2, 4, 5, 3, 0, 6], [1, 2, 3, 4, 5, 6, 0], [1, 2, 3, 5, 6, 4, 0], [1, 3, 5, 2, 4, 6, 0], [1, 3, 5, 2, 6, 4, 0]]
    (by decide +kernel)

theorem surj7_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 6 1 3 4,
    ∃ w : List ℕ, (w.length = 7 ∧ (∀ a ∈ w, a < 7) ∧ w.Nodup ∧ (∀ j : Fin 7, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 7 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 7 [3] _ [[2, 3, 4, 0, 1, 5, 6], [2, 3, 1, 4, 5, 0, 6], [2, 3, 1, 4, 6, 0, 5], [2, 3, 1, 6, 4, 0, 5], [2, 3, 5, 0, 4, 1, 6], [2, 3, 1, 4, 5, 6, 0], [2, 3, 1, 5, 6, 4, 0], [2, 4, 1, 5, 3, 6, 0], [2, 4, 1, 6, 3, 5, 0], [2, 3, 4, 5, 6, 0, 1]]
    (by decide +kernel)

theorem surj7_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 6 1 4 5,
    ∃ w : List ℕ, (w.length = 7 ∧ (∀ a ∈ w, a < 7) ∧ w.Nodup ∧ (∀ j : Fin 7, w.getD j 0 + 1 + j ∈ ([4] ++ T)) ∧ (List.ofFn fun j : Fin 7 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 7 [4] _ [[3, 4, 5, 6, 0, 1, 2]]
    (by decide +kernel)

theorem surj7 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 7, ∃ w : Equiv.Perm (Fin 7),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 7 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 7 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 7 * 7 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (7 * 7 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 7 ∧ (∀ a ∈ w, a < 7) ∧ w.Nodup ∧ (∀ j : Fin 7, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 7 => w.getD j 0 + 1 + j).Nodup)) 6 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact surj7_1
      · exact surj7_2
      · exact surj7_3
      · exact surj7_4))

theorem surj8_1 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 1 1 2,
    ∃ w : List ℕ, (w.length = 8 ∧ (∀ a ∈ w, a < 8) ∧ w.Nodup ∧ (∀ j : Fin 8, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 8 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 8 [1] _ [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 6, 7, 5], [0, 1, 2, 3, 5, 6, 4, 7], [0, 1, 2, 3, 5, 7, 4, 6], [0, 1, 2, 4, 5, 3, 6, 7], [0, 1, 2, 4, 6, 3, 5, 7], [0, 1, 2, 4, 6, 3, 7, 5], [0, 1, 2, 4, 5, 6, 7, 3], [0, 1, 2, 5, 6, 7, 3, 4], [0, 1, 3, 4, 2, 5, 6, 7], [0, 1, 3, 4, 2, 6, 7, 5], [0, 1, 3, 5, 2, 4, 6, 7], [0, 1, 3, 5, 2, 6, 4, 7], [0, 1, 3, 5, 2, 7, 4, 6], [0, 1, 3, 6, 2, 5, 7, 4], [0, 1, 3, 4, 5, 6, 2, 7], [0, 1, 3, 4, 5, 7, 2, 6], [0, 1, 3, 4, 7, 5, 2, 6], [0, 1, 3, 4, 6, 7, 5, 2], [0, 1, 4, 5, 6, 2, 3, 7], [0, 1, 4, 5, 3, 6, 7, 2], [0, 1, 4, 5, 7, 2, 6, 3], [0, 2, 3, 1, 4, 5, 6, 7], [0, 2, 3, 1, 4, 6, 7, 5], [0, 2, 3, 1, 5, 6, 4, 7], [0, 2, 3, 1, 5, 7, 4, 6], [0, 2, 4, 1, 3, 5, 6, 7], [0, 2, 4, 1, 3, 6, 7, 5], [0, 2, 4, 1, 5, 3, 6, 7], [0, 2, 4, 1, 6, 3, 5, 7], [0, 2, 4, 1, 6, 3, 7, 5], [0, 2, 4, 1, 5, 6, 7, 3], [0, 2, 5, 1, 4, 6, 3, 7], [0, 2, 5, 1, 4, 7, 3, 6], [0, 2, 5, 1, 4, 6, 7, 3], [0, 2, 5, 1, 6, 7, 3, 4], [0, 2, 3, 4, 5, 1, 6, 7], [0, 2, 3, 4, 6, 1, 5, 7], [0, 2, 3, 4, 6, 1, 7, 5], [0, 2, 3, 6, 4, 1, 5, 7], [0, 2, 3, 6, 4, 1, 7, 5], [0, 2, 3, 5, 6, 1, 7, 4], [0, 2, 3, 6, 7, 1, 4, 5], [0, 2, 3, 5, 6, 4, 1, 7], [0, 2, 3, 4, 5, 6, 7, 1], [0, 2, 3, 4, 6, 7, 5, 1], [0, 2, 4, 6, 3, 5, 7, 1], [0, 2, 4, 6, 3, 7, 5, 1], [0, 3, 4, 5, 1, 2, 6, 7], [0, 3, 4, 2, 5, 6, 1, 7], [0, 3, 4, 2, 5, 7, 1, 6], [0, 3, 4, 2, 7, 5, 1, 6], [0, 3, 4, 6, 1, 5, 2, 7], [0, 3, 4, 2, 5, 6, 7, 1], [0, 3, 4, 2, 6, 7, 5, 1], [0, 3, 5, 2, 6, 4, 7, 1], [0, 3, 5, 2, 7, 4, 6, 1], [0, 3, 4, 5, 6, 7, 1, 2], [0, 4, 5, 6, 7, 1, 2, 3]]
    (by decide +kernel)

theorem surj8_2 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 1 2 3,
    ∃ w : List ℕ, (w.length = 8 ∧ (∀ a ∈ w, a < 8) ∧ w.Nodup ∧ (∀ j : Fin 8, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 8 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 8 [2] _ [[1, 2, 0, 3, 4, 5, 6, 7], [1, 2, 0, 3, 4, 6, 7, 5], [1, 2, 0, 3, 5, 6, 4, 7], [1, 2, 0, 3, 5, 7, 4, 6], [1, 2, 0, 4, 5, 3, 6, 7], [1, 2, 0, 4, 6, 3, 5, 7], [1, 2, 0, 4, 6, 3, 7, 5], [1, 2, 0, 4, 5, 6, 7, 3], [1, 2, 0, 5, 6, 7, 3, 4], [1, 3, 0, 2, 4, 5, 6, 7], [1, 3, 0, 2, 4, 6, 7, 5], [1, 3, 0, 2, 5, 6, 4, 7], [1, 3, 0, 2, 5, 7, 4, 6], [1, 3, 0, 4, 2, 5, 6, 7], [1, 3, 0, 4, 2, 6, 7, 5], [1, 3, 0, 5, 2, 4, 6, 7], [1, 3, 0, 5, 2, 6, 4, 7], [1, 3, 0, 5, 2, 7, 4, 6], [1, 3, 0, 6, 2, 5, 7, 4], [1, 3, 0, 4, 5, 6, 2, 7], [1, 3, 0, 4, 5, 7, 2, 6], [1, 3, 0, 4, 7, 5, 2, 6], [1, 3, 0, 4, 6, 7, 5, 2], [1, 4, 0, 3, 5, 2, 6, 7], [1, 4, 0, 3, 6, 2, 5, 7], [1, 4, 0, 3, 6, 2, 7, 5], [1, 4, 0, 3, 5, 6, 2, 7], [1, 4, 0, 3, 5, 7, 2, 6], [1, 4, 0, 3, 7, 5, 2, 6], [1, 4, 0, 3, 6, 7, 5, 2], [1, 4, 0, 5, 6, 2, 3, 7], [1, 4, 0, 5, 3, 6, 7, 2], [1, 4, 0, 5, 7, 2, 6, 3], [1, 5, 0, 4, 6, 3, 7, 2], [1, 5, 0, 4, 7, 3, 6, 2], [1, 2, 3, 4, 0, 5, 6, 7], [1, 2, 3, 4, 0, 6, 7, 5], [1, 2, 3, 5, 0, 4, 6, 7], [1, 2, 3, 5, 0, 6, 4, 7], [1, 2, 3, 5, 0, 7, 4, 6], [1, 2, 3, 6, 0, 5, 7, 4], [1, 2, 5, 3, 0, 4, 6, 7], [1, 2, 5, 3, 0, 6, 4, 7], [1, 2, 5, 3, 0, 7, 4, 6], [1, 2, 4, 5, 0, 6, 3, 7], [1, 2, 4, 5, 0, 7, 3, 6], [1, 2, 4, 5, 0, 6, 7, 3], [1, 2, 4, 6, 0, 7, 5, 3], [1, 2, 5, 6, 0, 3, 4, 7], [1, 2, 5, 6, 0, 3, 7, 4], [1, 2, 5, 7, 0, 3, 6, 4], [1, 2, 4, 5, 3, 0, 6, 7], [1, 2, 3, 4, 5, 6, 0, 7], [1, 2, 3, 4, 5, 7, 0, 6], [1, 2, 3, 4, 7, 5, 0, 6], [1, 2, 3, 5, 6, 4, 0, 7], [1, 2, 3, 5, 7, 4, 0, 6], [1, 2, 3, 5, 6, 7, 0, 4], [1, 2, 3, 5, 6, 4, 7, 0], [1, 2, 3, 5, 7, 4, 6, 0], [1, 2, 4, 5, 6, 7, 3, 0], [1, 3, 5, 2, 4, 6, 0, 7], [1, 3, 5, 2, 4, 7, 0, 6], [1, 3, 5, 2, 6, 4, 0, 7], [1, 3, 4, 2, 5, 6, 7, 0], [1, 3, 4, 2, 6, 7, 5, 0], [1, 3, 4, 5, 6, 0, 7, 2], [1, 3, 4, 5, 7, 0, 6, 2], [1, 3, 5, 7, 4, 0, 6, 2], [1, 3, 4, 6, 7, 5, 2, 0]]
    (by decide +kernel)

theorem surj8_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 1 3 4,
    ∃ w : List ℕ, (w.length = 8 ∧ (∀ a ∈ w, a < 8) ∧ w.Nodup ∧ (∀ j : Fin 8, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 8 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 8 [3] _ [[2, 3, 4, 0, 1, 5, 6, 7], [2, 3, 4, 0, 1, 6, 7, 5], [2, 3, 1, 4, 5, 0, 6, 7], [2, 3, 1, 4, 6, 0, 5, 7], [2, 3, 1, 4, 6, 0, 7, 5], [2, 3, 1, 6, 4, 0, 5, 7], [2, 3, 1, 6, 4, 0, 7, 5], [2, 3, 1, 5, 6, 0, 7, 4], [2, 3, 1, 6, 7, 0, 4, 5], [2, 3, 5, 0, 4, 1, 6, 7], [2, 3, 1, 4, 5, 6, 0, 7], [2, 3, 1, 4, 5, 7, 0, 6], [2, 3, 1, 4, 7, 5, 0, 6], [2, 3, 1, 5, 6, 4, 0, 7], [2, 3, 1, 5, 7, 4, 0, 6], [2, 3, 1, 5, 6, 7, 0, 4], [2, 3, 1, 5, 6, 4, 7, 0], [2, 3, 1, 5, 7, 4, 6, 0], [2, 4, 1, 5, 3, 6, 0, 7], [2, 4, 1, 5, 3, 7, 0, 6], [2, 4, 1, 6, 3, 5, 0, 7], [2, 4, 1, 3, 5, 6, 7, 0], [2, 4, 1, 3, 6, 7, 5, 0], [2, 4, 1, 7, 5, 3, 0, 6], [2, 4, 1, 6, 7, 3, 0, 5], [2, 4, 1, 5, 6, 7, 3, 0], [2, 5, 1, 6, 7, 3, 4, 0], [2, 3, 4, 5, 6, 0, 1, 7], [2, 3, 4, 5, 1, 6, 7, 0], [2, 3, 4, 6, 1, 5, 7, 0], [2, 3, 4, 6, 1, 7, 5, 0], [2, 3, 4, 7, 5, 0, 6, 1], [2, 3, 5, 6, 7, 0, 4, 1]]
    (by decide +kernel)

theorem surj8_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 1 4 5,
    ∃ w : List ℕ, (w.length = 8 ∧ (∀ a ∈ w, a < 8) ∧ w.Nodup ∧ (∀ j : Fin 8, w.getD j 0 + 1 + j ∈ ([4] ++ T)) ∧ (List.ofFn fun j : Fin 8 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 8 [4] _ [[3, 4, 5, 6, 0, 1, 2, 7], [3, 4, 2, 5, 6, 1, 7, 0], [3, 4, 2, 5, 7, 1, 6, 0], [3, 4, 2, 7, 5, 1, 6, 0], [3, 4, 2, 6, 7, 5, 0, 1]]
    (by decide +kernel)

theorem surj8 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 8, ∃ w : Equiv.Perm (Fin 8),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 8 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 8 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 8 * 8 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (8 * 8 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 8 ∧ (∀ a ∈ w, a < 8) ∧ w.Nodup ∧ (∀ j : Fin 8, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 8 => w.getD j 0 + 1 + j).Nodup)) 7 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact surj8_1
      · exact surj8_2
      · exact surj8_3
      · exact surj8_4))

theorem surj9_1_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 4 4,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([1, 3] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [1, 3] _ [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 7, 8, 6], [0, 1, 2, 3, 4, 6, 7, 5, 8], [0, 1, 2, 3, 4, 6, 8, 5, 7], [0, 1, 2, 3, 5, 6, 4, 7, 8], [0, 1, 2, 3, 5, 7, 4, 6, 8], [0, 1, 2, 3, 5, 7, 4, 8, 6], [0, 1, 2, 3, 5, 6, 7, 8, 4], [0, 1, 2, 3, 6, 7, 8, 4, 5], [0, 1, 2, 4, 5, 3, 6, 7, 8], [0, 1, 2, 4, 5, 3, 7, 8, 6], [0, 1, 2, 4, 6, 3, 5, 7, 8], [0, 1, 2, 4, 6, 3, 7, 5, 8], [0, 1, 2, 4, 6, 3, 8, 5, 7], [0, 1, 2, 4, 7, 3, 6, 8, 5], [0, 1, 2, 4, 5, 6, 7, 3, 8], [0, 1, 2, 4, 5, 6, 8, 3, 7], [0, 1, 2, 4, 5, 8, 6, 3, 7], [0, 1, 2, 4, 5, 7, 8, 6, 3], [0, 1, 2, 5, 6, 7, 3, 4, 8], [0, 1, 2, 5, 6, 4, 7, 8, 3], [0, 1, 2, 5, 6, 8, 3, 7, 4], [0, 1, 3, 4, 2, 5, 6, 7, 8], [0, 1, 3, 4, 2, 5, 7, 8, 6], [0, 1, 3, 4, 2, 6, 7, 5, 8], [0, 1, 3, 4, 2, 6, 8, 5, 7], [0, 1, 3, 5, 2, 4, 6, 7, 8], [0, 1, 3, 5, 2, 4, 7, 8, 6], [0, 1, 3, 5, 2, 6, 4, 7, 8], [0, 1, 3, 5, 2, 7, 4, 6, 8], [0, 1, 3, 5, 2, 7, 4, 8, 6], [0, 1, 3, 5, 2, 6, 7, 8, 4], [0, 1, 3, 6, 2, 5, 7, 4, 8], [0, 1, 3, 6, 2, 5, 8, 4, 7], [0, 1, 3, 6, 2, 5, 7, 8, 4], [0, 1, 3, 6, 2, 7, 8, 4, 5], [0, 1, 3, 4, 5, 6, 2, 7, 8], [0, 1, 3, 4, 5, 7, 2, 6, 8], [0, 1, 3, 4, 5, 7, 2, 8, 6], [0, 1, 3, 4, 7, 5, 2, 6, 8], [0, 1, 3, 4, 7, 5, 2, 8, 6], [0, 1, 3, 4, 6, 7, 2, 8, 5], [0, 1, 3, 4, 7, 8, 2, 5, 6], [0, 1, 3, 4, 6, 7, 5, 2, 8], [0, 1, 3, 4, 5, 6, 7, 8, 2], [0, 1, 3, 4, 5, 7, 8, 6, 2], [0, 1, 3, 5, 7, 4, 6, 8, 2], [0, 1, 3, 5, 7, 4, 8, 6, 2], [0, 1, 4, 5, 6, 2, 3, 7, 8], [0, 1, 4, 5, 3, 6, 7, 2, 8], [0, 1, 4, 5, 3, 6, 8, 2, 7], [0, 1, 4, 5, 3, 8, 6, 2, 7], [0, 1, 4, 5, 7, 2, 6, 3, 8], [0, 1, 4, 5, 3, 6, 7, 8, 2], [0, 1, 4, 5, 3, 7, 8, 6, 2], [0, 1, 4, 6, 3, 7, 5, 8, 2], [0, 1, 4, 6, 3, 8, 5, 7, 2], [0, 1, 4, 5, 6, 7, 8, 2, 3], [0, 1, 5, 6, 7, 8, 2, 3, 4]]
    (by decide +kernel)

theorem surj9_1_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 5 5,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([1, 4] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [1, 4] _ [[0, 2, 3, 1, 4, 5, 6, 7, 8], [0, 2, 3, 1, 4, 5, 7, 8, 6], [0, 2, 3, 1, 4, 6, 7, 5, 8], [0, 2, 3, 1, 4, 6, 8, 5, 7], [0, 2, 3, 1, 5, 6, 4, 7, 8], [0, 2, 3, 1, 5, 7, 4, 6, 8], [0, 2, 3, 1, 5, 7, 4, 8, 6], [0, 2, 3, 1, 5, 6, 7, 8, 4], [0, 2, 3, 1, 6, 7, 8, 4, 5], [0, 2, 4, 1, 3, 5, 6, 7, 8], [0, 2, 4, 1, 3, 5, 7, 8, 6], [0, 2, 4, 1, 3, 6, 7, 5, 8], [0, 2, 4, 1, 3, 6, 8, 5, 7], [0, 2, 4, 1, 5, 3, 6, 7, 8], [0, 2, 4, 1, 5, 3, 7, 8, 6], [0, 2, 4, 1, 6, 3, 5, 7, 8], [0, 2, 4, 1, 6, 3, 7, 5, 8], [0, 2, 4, 1, 6, 3, 8, 5, 7], [0, 2, 4, 1, 7, 3, 6, 8, 5], [0, 2, 4, 1, 5, 6, 7, 3, 8], [0, 2, 4, 1, 5, 6, 8, 3, 7], [0, 2, 4, 1, 5, 8, 6, 3, 7], [0, 2, 4, 1, 5, 7, 8, 6, 3], [0, 2, 5, 1, 4, 6, 3, 7, 8], [0, 2, 5, 1, 4, 7, 3, 6, 8], [0, 2, 5, 1, 4, 7, 3, 8, 6], [0, 2, 5, 1, 4, 6, 7, 3, 8], [0, 2, 5, 1, 4, 6, 8, 3, 7], [0, 2, 5, 1, 4, 8, 6, 3, 7], [0, 2, 5, 1, 4, 7, 8, 6, 3], [0, 2, 5, 1, 6, 7, 3, 4, 8], [0, 2, 5, 1, 6, 4, 7, 8, 3], [0, 2, 5, 1, 6, 8, 3, 7, 4], [0, 2, 6, 1, 5, 7, 4, 8, 3], [0, 2, 6, 1, 5, 8, 4, 7, 3], [0, 2, 3, 4, 5, 1, 6, 7, 8], [0, 2, 3, 4, 5, 1, 7, 8, 6], [0, 2, 3, 4, 6, 1, 5, 7, 8], [0, 2, 3, 4, 6, 1, 7, 5, 8], [0, 2, 3, 4, 6, 1, 8, 5, 7], [0, 2, 3, 4, 7, 1, 6, 8, 5], [0, 2, 3, 6, 4, 1, 5, 7, 8], [0, 2, 3, 6, 4, 1, 7, 5, 8], [0, 2, 3, 6, 4, 1, 8, 5, 7], [0, 2, 3, 5, 6, 1, 7, 4, 8], [0, 2, 3, 5, 6, 1, 8, 4, 7], [0, 2, 3, 5, 6, 1, 7, 8, 4], [0, 2, 3, 5, 7, 1, 8, 6, 4], [0, 2, 3, 6, 7, 1, 4, 5, 8], [0, 2, 3, 6, 7, 1, 4, 8, 5], [0, 2, 3, 6, 8, 1, 4, 7, 5], [0, 2, 3, 5, 6, 4, 1, 7, 8], [0, 2, 3, 4, 5, 6, 7, 1, 8], [0, 2, 3, 4, 5, 6, 8, 1, 7], [0, 2, 3, 4, 5, 8, 6, 1, 7], [0, 2, 3, 4, 6, 7, 5, 1, 8], [0, 2, 3, 4, 6, 8, 5, 1, 7], [0, 2, 3, 4, 6, 7, 8, 1, 5], [0, 2, 3, 4, 6, 7, 5, 8, 1], [0, 2, 3, 4, 6, 8, 5, 7, 1], [0, 2, 3, 5, 6, 7, 8, 4, 1], [0, 2, 4, 6, 3, 5, 7, 1, 8], [0, 2, 4, 6, 3, 5, 8, 1, 7], [0, 2, 4, 6, 3, 7, 5, 1, 8], [0, 2, 4, 5, 3, 6, 7, 8, 1], [0, 2, 4, 5, 3, 7, 8, 6, 1], [0, 2, 4, 5, 6, 7, 1, 8, 3], [0, 2, 4, 5, 6, 8, 1, 7, 3], [0, 2, 4, 6, 8, 5, 1, 7, 3], [0, 2, 4, 5, 7, 8, 6, 3, 1]]
    (by decide +kernel)

theorem surj9_1_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 6 6,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([1, 5] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [1, 5] _ [[0, 3, 4, 5, 1, 2, 6, 7, 8], [0, 3, 4, 5, 1, 2, 7, 8, 6], [0, 3, 4, 2, 5, 6, 1, 7, 8], [0, 3, 4, 2, 5, 7, 1, 6, 8], [0, 3, 4, 2, 5, 7, 1, 8, 6], [0, 3, 4, 2, 7, 5, 1, 6, 8], [0, 3, 4, 2, 7, 5, 1, 8, 6], [0, 3, 4, 2, 6, 7, 1, 8, 5], [0, 3, 4, 2, 7, 8, 1, 5, 6], [0, 3, 4, 6, 1, 5, 2, 7, 8], [0, 3, 4, 2, 5, 6, 7, 1, 8], [0, 3, 4, 2, 5, 6, 8, 1, 7], [0, 3, 4, 2, 5, 8, 6, 1, 7], [0, 3, 4, 2, 6, 7, 5, 1, 8], [0, 3, 4, 2, 6, 8, 5, 1, 7], [0, 3, 4, 2, 6, 7, 8, 1, 5], [0, 3, 4, 2, 6, 7, 5, 8, 1], [0, 3, 4, 2, 6, 8, 5, 7, 1], [0, 3, 5, 2, 6, 4, 7, 1, 8], [0, 3, 5, 2, 6, 4, 8, 1, 7], [0, 3, 5, 2, 7, 4, 6, 1, 8], [0, 3, 5, 2, 4, 6, 7, 8, 1], [0, 3, 5, 2, 4, 7, 8, 6, 1], [0, 3, 5, 2, 8, 6, 4, 1, 7], [0, 3, 5, 2, 7, 8, 4, 1, 6], [0, 3, 5, 2, 6, 7, 8, 4, 1], [0, 3, 6, 2, 7, 8, 4, 5, 1], [0, 3, 4, 5, 6, 7, 1, 2, 8], [0, 3, 4, 5, 6, 2, 7, 8, 1], [0, 3, 4, 5, 7, 2, 6, 8, 1], [0, 3, 4, 5, 7, 2, 8, 6, 1], [0, 3, 4, 5, 8, 6, 1, 7, 2], [0, 3, 4, 6, 7, 8, 1, 5, 2]]
    (by decide +kernel)

theorem surj9_1_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 7 7,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([1, 6] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [1, 6] _ [[0, 4, 5, 6, 7, 1, 2, 3, 8], [0, 4, 5, 3, 6, 7, 2, 8, 1], [0, 4, 5, 3, 6, 8, 2, 7, 1], [0, 4, 5, 3, 8, 6, 2, 7, 1], [0, 4, 5, 3, 7, 8, 6, 1, 2]]
    (by decide +kernel)

theorem surj9_2_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 5 4,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([2, 3] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [2, 3] _ [[1, 2, 0, 3, 4, 5, 6, 7, 8], [1, 2, 0, 3, 4, 5, 7, 8, 6], [1, 2, 0, 3, 4, 6, 7, 5, 8], [1, 2, 0, 3, 4, 6, 8, 5, 7], [1, 2, 0, 3, 5, 6, 4, 7, 8], [1, 2, 0, 3, 5, 7, 4, 6, 8], [1, 2, 0, 3, 5, 7, 4, 8, 6], [1, 2, 0, 3, 5, 6, 7, 8, 4], [1, 2, 0, 3, 6, 7, 8, 4, 5], [1, 2, 0, 4, 5, 3, 6, 7, 8], [1, 2, 0, 4, 5, 3, 7, 8, 6], [1, 2, 0, 4, 6, 3, 5, 7, 8], [1, 2, 0, 4, 6, 3, 7, 5, 8], [1, 2, 0, 4, 6, 3, 8, 5, 7], [1, 2, 0, 4, 7, 3, 6, 8, 5], [1, 2, 0, 4, 5, 6, 7, 3, 8], [1, 2, 0, 4, 5, 6, 8, 3, 7], [1, 2, 0, 4, 5, 8, 6, 3, 7], [1, 2, 0, 4, 5, 7, 8, 6, 3], [1, 2, 0, 5, 6, 7, 3, 4, 8], [1, 2, 0, 5, 6, 4, 7, 8, 3], [1, 2, 0, 5, 6, 8, 3, 7, 4], [1, 3, 0, 2, 4, 5, 6, 7, 8], [1, 3, 0, 2, 4, 5, 7, 8, 6], [1, 3, 0, 2, 4, 6, 7, 5, 8], [1, 3, 0, 2, 4, 6, 8, 5, 7], [1, 3, 0, 2, 5, 6, 4, 7, 8], [1, 3, 0, 2, 5, 7, 4, 6, 8], [1, 3, 0, 2, 5, 7, 4, 8, 6], [1, 3, 0, 2, 5, 6, 7, 8, 4], [1, 3, 0, 2, 6, 7, 8, 4, 5], [1, 3, 0, 4, 2, 5, 6, 7, 8], [1, 3, 0, 4, 2, 5, 7, 8, 6], [1, 3, 0, 4, 2, 6, 7, 5, 8], [1, 3, 0, 4, 2, 6, 8, 5, 7], [1, 3, 0, 5, 2, 4, 6, 7, 8], [1, 3, 0, 5, 2, 4, 7, 8, 6], [1, 3, 0, 5, 2, 6, 4, 7, 8], [1, 3, 0, 5, 2, 7, 4, 6, 8], [1, 3, 0, 5, 2, 7, 4, 8, 6], [1, 3, 0, 5, 2, 6, 7, 8, 4], [1, 3, 0, 6, 2, 5, 7, 4, 8], [1, 3, 0, 6, 2, 5, 8, 4, 7], [1, 3, 0, 6, 2, 5, 7, 8, 4], [1, 3, 0, 6, 2, 7, 8, 4, 5], [1, 3, 0, 4, 5, 6, 2, 7, 8], [1, 3, 0, 4, 5, 7, 2, 6, 8], [1, 3, 0, 4, 5, 7, 2, 8, 6], [1, 3, 0, 4, 7, 5, 2, 6, 8], [1, 3, 0, 4, 7, 5, 2, 8, 6], [1, 3, 0, 4, 6, 7, 2, 8, 5], [1, 3, 0, 4, 7, 8, 2, 5, 6], [1, 3, 0, 4, 6, 7, 5, 2, 8], [1, 3, 0, 4, 5, 6, 7, 8, 2], [1, 3, 0, 4, 5, 7, 8, 6, 2], [1, 3, 0, 5, 7, 4, 6, 8, 2], [1, 3, 0, 5, 7, 4, 8, 6, 2], [1, 4, 0, 3, 5, 2, 6, 7, 8], [1, 4, 0, 3, 5, 2, 7, 8, 6], [1, 4, 0, 3, 6, 2, 5, 7, 8], [1, 4, 0, 3, 6, 2, 7, 5, 8], [1, 4, 0, 3, 6, 2, 8, 5, 7], [1, 4, 0, 3, 7, 2, 6, 8, 5], [1, 4, 0, 3, 5, 6, 2, 7, 8], [1, 4, 0, 3, 5, 7, 2, 6, 8], [1, 4, 0, 3, 5, 7, 2, 8, 6], [1, 4, 0, 3, 7, 5, 2, 6, 8], [1, 4, 0, 3, 7, 5, 2, 8, 6], [1, 4, 0, 3, 6, 7, 2, 8, 5], [1, 4, 0, 3, 7, 8, 2, 5, 6], [1, 4, 0, 3, 6, 7, 5, 2, 8], [1, 4, 0, 3, 5, 6, 7, 8, 2], [1, 4, 0, 3, 5, 7, 8, 6, 2], [1, 4, 0, 5, 6, 2, 3, 7, 8], [1, 4, 0, 5, 3, 6, 7, 2, 8], [1, 4, 0, 5, 3, 6, 8, 2, 7], [1, 4, 0, 5, 3, 8, 6, 2, 7], [1, 4, 0, 5, 7, 2, 6, 3, 8], [1, 4, 0, 5, 3, 6, 7, 8, 2], [1, 4, 0, 5, 3, 7, 8, 6, 2], [1, 4, 0, 6, 3, 7, 5, 8, 2], [1, 4, 0, 6, 3, 8, 5, 7, 2], [1, 4, 0, 5, 6, 7, 8, 2, 3], [1, 5, 0, 4, 6, 3, 7, 2, 8], [1, 5, 0, 4, 6, 3, 8, 2, 7], [1, 5, 0, 4, 7, 3, 6, 2, 8], [1, 5, 0, 6, 3, 8, 2, 4, 7], [1, 5, 0, 4, 8, 3, 7, 2, 6], [1, 5, 0, 4, 6, 7, 2, 8, 3], [1, 5, 0, 4, 6, 8, 2, 7, 3], [1, 5, 0, 4, 6, 7, 8, 2, 3], [1, 5, 0, 6, 7, 8, 2, 3, 4]]
    (by decide +kernel)

theorem surj9_2_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 6 5,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([2, 4] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [2, 4] _ [[1, 2, 3, 4, 0, 5, 6, 7, 8], [1, 2, 3, 4, 0, 5, 7, 8, 6], [1, 2, 3, 4, 0, 6, 7, 5, 8], [1, 2, 3, 4, 0, 6, 8, 5, 7], [1, 2, 3, 5, 0, 4, 6, 7, 8], [1, 2, 3, 5, 0, 4, 7, 8, 6], [1, 2, 3, 5, 0, 6, 4, 7, 8], [1, 2, 3, 5, 0, 7, 4, 6, 8], [1, 2, 3, 5, 0, 7, 4, 8, 6], [1, 2, 3, 5, 0, 6, 7, 8, 4], [1, 2, 3, 6, 0, 5, 7, 4, 8], [1, 2, 3, 6, 0, 5, 8, 4, 7], [1, 2, 3, 6, 0, 5, 7, 8, 4], [1, 2, 3, 6, 0, 7, 8, 4, 5], [1, 2, 5, 3, 0, 4, 6, 7, 8], [1, 2, 5, 3, 0, 4, 7, 8, 6], [1, 2, 5, 3, 0, 6, 4, 7, 8], [1, 2, 5, 3, 0, 7, 4, 6, 8], [1, 2, 5, 3, 0, 7, 4, 8, 6], [1, 2, 5, 3, 0, 6, 7, 8, 4], [1, 2, 4, 5, 0, 6, 3, 7, 8], [1, 2, 4, 5, 0, 7, 3, 6, 8], [1, 2, 4, 5, 0, 7, 3, 8, 6], [1, 2, 4, 5, 0, 6, 7, 3, 8], [1, 2, 4, 5, 0, 6, 8, 3, 7], [1, 2, 4, 5, 0, 8, 6, 3, 7], [1, 2, 4, 5, 0, 7, 8, 6, 3], [1, 2, 4, 6, 0, 7, 5, 3, 8], [1, 2, 4, 6, 0, 5, 7, 8, 3], [1, 2, 4, 6, 0, 7, 8, 3, 5], [1, 2, 5, 6, 0, 3, 4, 7, 8], [1, 2, 5, 6, 0, 3, 7, 4, 8], [1, 2, 5, 6, 0, 3, 8, 4, 7], [1, 2, 5, 6, 0, 3, 7, 8, 4], [1, 2, 5, 7, 0, 3, 6, 4, 8], [1, 2, 5, 8, 0, 3, 4, 6, 7], [1, 2, 5, 7, 0, 3, 8, 6, 4], [1, 2, 5, 6, 0, 7, 4, 8, 3], [1, 2, 5, 6, 0, 8, 4, 7, 3], [1, 2, 6, 7, 0, 4, 8, 5, 3], [1, 2, 4, 5, 3, 0, 6, 7, 8], [1, 2, 4, 5, 3, 0, 7, 8, 6], [1, 2, 3, 4, 5, 6, 0, 7, 8], [1, 2, 3, 4, 5, 7, 0, 6, 8], [1, 2, 3, 4, 5, 7, 0, 8, 6], [1, 2, 3, 4, 7, 5, 0, 6, 8], [1, 2, 3, 4, 7, 5, 0, 8, 6], [1, 2, 3, 4, 6, 7, 0, 8, 5], [1, 2, 3, 4, 7, 8, 0, 5, 6], [1, 2, 3, 5, 6, 4, 0, 7, 8], [1, 2, 3, 5, 7, 4, 0, 6, 8], [1, 2, 3, 5, 7, 4, 0, 8, 6], [1, 2, 3, 5, 8, 4, 0, 6, 7], [1, 2, 3, 5, 6, 7, 0, 4, 8], [1, 2, 3, 5, 6, 8, 0, 4, 7], [1, 2, 3, 5, 6, 8, 0, 7, 4], [1, 2, 3, 6, 7, 5, 0, 8, 4], [1, 2, 3, 7, 5, 8, 0, 4, 6], [1, 2, 3, 5, 6, 4, 7, 0, 8], [1, 2, 3, 5, 6, 4, 8, 0, 7], [1, 2, 3, 5, 7, 4, 6, 0, 8], [1, 2, 3, 4, 5, 6, 7, 8, 0], [1, 2, 3, 4, 5, 7, 8, 6, 0], [1, 2, 3, 4, 6, 7, 5, 8, 0], [1, 2, 3, 4, 6, 8, 5, 7, 0], [1, 2, 3, 6, 7, 5, 8, 0, 4], [1, 2, 3, 6, 7, 8, 4, 5, 0], [1, 2, 4, 5, 6, 7, 3, 0, 8], [1, 2, 4, 5, 6, 8, 3, 0, 7], [1, 2, 4, 5, 8, 6, 3, 0, 7], [1, 2, 4, 5, 7, 8, 3, 0, 6], [1, 2, 4, 5, 6, 7, 8, 0, 3], [1, 2, 4, 6, 8, 5, 7, 0, 3]]
    (by decide +kernel)

theorem surj9_2_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 7 6,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([2, 5] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [2, 5] _ [[1, 3, 5, 2, 4, 6, 0, 7, 8], [1, 3, 5, 2, 4, 7, 0, 6, 8], [1, 3, 5, 2, 4, 7, 0, 8, 6], [1, 3, 5, 2, 6, 4, 0, 7, 8], [1, 3, 4, 2, 5, 6, 7, 0, 8], [1, 3, 4, 2, 5, 6, 8, 0, 7], [1, 3, 4, 2, 5, 8, 6, 0, 7], [1, 3, 4, 2, 6, 7, 5, 0, 8], [1, 3, 4, 2, 6, 8, 5, 0, 7], [1, 3, 4, 2, 6, 7, 8, 0, 5], [1, 3, 4, 5, 6, 0, 7, 2, 8], [1, 3, 4, 5, 6, 0, 8, 2, 7], [1, 3, 4, 5, 7, 0, 6, 2, 8], [1, 3, 4, 2, 5, 6, 7, 8, 0], [1, 3, 4, 2, 5, 7, 8, 6, 0], [1, 3, 4, 2, 6, 7, 5, 8, 0], [1, 3, 4, 2, 6, 8, 5, 7, 0], [1, 3, 4, 6, 7, 0, 8, 5, 2], [1, 3, 5, 7, 4, 0, 6, 2, 8], [1, 3, 5, 2, 6, 4, 7, 8, 0], [1, 3, 5, 2, 7, 4, 6, 8, 0], [1, 3, 5, 2, 7, 4, 8, 6, 0], [1, 3, 5, 2, 6, 7, 8, 4, 0], [1, 3, 5, 6, 8, 0, 7, 4, 2], [1, 3, 4, 6, 7, 5, 2, 0, 8], [1, 3, 4, 6, 8, 5, 2, 0, 7], [1, 3, 4, 7, 5, 2, 8, 6, 0], [1, 3, 4, 6, 7, 2, 8, 5, 0], [1, 3, 4, 5, 7, 8, 6, 0, 2]]
    (by decide +kernel)

theorem surj9_2_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 8 7,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([2, 6] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [2, 6] _ [[1, 4, 5, 6, 7, 3, 0, 8, 2], [1, 4, 5, 3, 6, 7, 8, 2, 0], [1, 4, 5, 3, 7, 8, 6, 2, 0]]
    (by decide +kernel)

theorem surj9_3_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 7 5,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([3, 4] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [3, 4] _ [[2, 3, 4, 0, 1, 5, 6, 7, 8], [2, 3, 4, 0, 1, 5, 7, 8, 6], [2, 3, 4, 0, 1, 6, 7, 5, 8], [2, 3, 4, 0, 1, 6, 8, 5, 7], [2, 3, 1, 4, 5, 0, 6, 7, 8], [2, 3, 1, 4, 5, 0, 7, 8, 6], [2, 3, 1, 4, 6, 0, 5, 7, 8], [2, 3, 1, 4, 6, 0, 7, 5, 8], [2, 3, 1, 4, 6, 0, 8, 5, 7], [2, 3, 1, 4, 7, 0, 6, 8, 5], [2, 3, 1, 6, 4, 0, 5, 7, 8], [2, 3, 1, 6, 4, 0, 7, 5, 8], [2, 3, 1, 6, 4, 0, 8, 5, 7], [2, 3, 1, 5, 6, 0, 7, 4, 8], [2, 3, 1, 5, 6, 0, 8, 4, 7], [2, 3, 1, 5, 6, 0, 7, 8, 4], [2, 3, 1, 5, 7, 0, 8, 6, 4], [2, 3, 1, 6, 7, 0, 4, 5, 8], [2, 3, 1, 6, 7, 0, 4, 8, 5], [2, 3, 1, 6, 8, 0, 4, 7, 5], [2, 3, 5, 0, 4, 1, 6, 7, 8], [2, 3, 5, 0, 4, 1, 7, 8, 6], [2, 3, 1, 4, 5, 6, 0, 7, 8], [2, 3, 1, 4, 5, 7, 0, 6, 8], [2, 3, 1, 4, 5, 7, 0, 8, 6], [2, 3, 1, 4, 7, 5, 0, 6, 8], [2, 3, 1, 4, 7, 5, 0, 8, 6], [2, 3, 1, 4, 6, 7, 0, 8, 5], [2, 3, 1, 4, 7, 8, 0, 5, 6], [2, 3, 1, 5, 6, 4, 0, 7, 8], [2, 3, 1, 5, 7, 4, 0, 6, 8], [2, 3, 1, 5, 7, 4, 0, 8, 6], [2, 3, 1, 5, 8, 4, 0, 6, 7], [2, 3, 1, 5, 6, 7, 0, 4, 8], [2, 3, 1, 5, 6, 8, 0, 4, 7], [2, 3, 1, 5, 6, 8, 0, 7, 4], [2, 3, 1, 6, 7, 5, 0, 8, 4], [2, 3, 1, 7, 5, 8, 0, 4, 6], [2, 3, 1, 5, 6, 4, 7, 0, 8], [2, 3, 1, 5, 6, 4, 8, 0, 7], [2, 3, 1, 5, 7, 4, 6, 0, 8], [2, 3, 1, 4, 5, 6, 7, 8, 0], [2, 3, 1, 4, 5, 7, 8, 6, 0], [2, 3, 1, 4, 6, 7, 5, 8, 0], [2, 3, 1, 4, 6, 8, 5, 7, 0], [2, 3, 1, 6, 7, 5, 8, 0, 4], [2, 3, 1, 6, 7, 8, 4, 5, 0], [2, 4, 1, 5, 3, 6, 0, 7, 8], [2, 4, 1, 5, 3, 7, 0, 6, 8], [2, 4, 1, 5, 3, 7, 0, 8, 6], [2, 4, 1, 6, 3, 5, 0, 7, 8], [2, 4, 1, 3, 5, 6, 7, 0, 8], [2, 4, 1, 3, 5, 6, 8, 0, 7], [2, 4, 1, 3, 5, 8, 6, 0, 7], [2, 4, 1, 3, 6, 7, 5, 0, 8], [2, 4, 1, 3, 6, 8, 5, 0, 7], [2, 4, 1, 3, 6, 7, 8, 0, 5], [2, 4, 1, 7, 5, 3, 0, 6, 8], [2, 4, 1, 7, 5, 3, 0, 8, 6], [2, 4, 1, 6, 7, 3, 0, 5, 8], [2, 4, 1, 3, 5, 6, 7, 8, 0], [2, 4, 1, 3, 5, 7, 8, 6, 0], [2, 4, 1, 3, 6, 7, 5, 8, 0], [2, 4, 1, 3, 6, 8, 5, 7, 0], [2, 4, 1, 6, 8, 5, 0, 7, 3], [2, 4, 1, 5, 6, 7, 3, 0, 8], [2, 4, 1, 5, 6, 8, 3, 0, 7], [2, 4, 1, 5, 8, 6, 3, 0, 7], [2, 4, 1, 5, 7, 8, 3, 0, 6], [2, 4, 1, 5, 6, 7, 8, 0, 3], [2, 4, 1, 6, 8, 5, 7, 0, 3], [2, 5, 1, 6, 7, 3, 4, 0, 8], [2, 5, 1, 4, 6, 7, 3, 8, 0], [2, 5, 1, 4, 6, 8, 3, 7, 0], [2, 5, 1, 4, 8, 6, 3, 7, 0], [2, 5, 1, 4, 7, 8, 6, 3, 0]]
    (by decide +kernel)

theorem surj9_3_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 8 6,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([3, 5] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [3, 5] _ [[2, 3, 4, 5, 6, 0, 1, 7, 8], [2, 3, 4, 5, 1, 6, 7, 0, 8], [2, 3, 4, 5, 1, 6, 8, 0, 7], [2, 3, 4, 5, 1, 8, 6, 0, 7], [2, 3, 4, 6, 1, 5, 7, 0, 8], [2, 3, 4, 6, 1, 5, 8, 0, 7], [2, 3, 4, 6, 1, 7, 5, 0, 8], [2, 3, 4, 6, 1, 8, 5, 0, 7], [2, 3, 4, 6, 1, 7, 8, 0, 5], [2, 3, 4, 8, 1, 5, 6, 0, 7], [2, 3, 4, 7, 1, 6, 8, 0, 5], [2, 3, 4, 7, 5, 0, 6, 1, 8], [2, 3, 4, 5, 6, 0, 7, 8, 1], [2, 3, 4, 5, 7, 0, 6, 8, 1], [2, 3, 4, 5, 7, 0, 8, 6, 1], [2, 3, 4, 7, 1, 6, 8, 5, 0], [2, 3, 4, 7, 8, 0, 5, 6, 1], [2, 3, 5, 6, 7, 0, 4, 1, 8], [2, 3, 5, 6, 1, 7, 4, 8, 0], [2, 3, 5, 6, 1, 8, 4, 7, 0], [2, 3, 5, 6, 1, 7, 8, 4, 0], [2, 3, 5, 7, 1, 8, 6, 4, 0], [2, 3, 4, 6, 7, 5, 1, 8, 0], [2, 3, 4, 5, 6, 7, 8, 0, 1], [2, 3, 4, 5, 7, 8, 6, 0, 1]]
    (by decide +kernel)

theorem surj9_3_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 9 7,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([3, 6] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [3, 6] _ [[2, 4, 5, 6, 7, 1, 8, 3, 0], [2, 4, 5, 6, 8, 1, 7, 3, 0]]
    (by decide +kernel)

theorem surj9_4_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 9 6,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([4, 5] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [4, 5] _ [[3, 4, 5, 6, 0, 1, 2, 7, 8], [3, 4, 2, 5, 6, 1, 7, 0, 8], [3, 4, 2, 5, 6, 1, 8, 0, 7], [3, 4, 2, 5, 7, 1, 6, 0, 8], [3, 4, 5, 1, 2, 6, 7, 8, 0], [3, 4, 2, 5, 8, 1, 7, 0, 6], [3, 4, 2, 7, 5, 1, 6, 0, 8], [3, 4, 5, 1, 6, 8, 0, 2, 7], [3, 4, 2, 6, 8, 1, 5, 0, 7], [3, 4, 2, 6, 7, 1, 8, 0, 5], [3, 4, 2, 7, 8, 1, 5, 0, 6], [3, 4, 2, 6, 7, 5, 0, 1, 8], [3, 4, 2, 5, 6, 7, 0, 8, 1], [3, 4, 2, 5, 6, 8, 0, 7, 1], [3, 4, 2, 5, 8, 6, 0, 7, 1], [3, 4, 2, 7, 8, 1, 5, 6, 0], [3, 4, 2, 6, 7, 5, 1, 8, 0], [3, 4, 2, 5, 6, 7, 8, 0, 1], [3, 4, 2, 5, 7, 8, 6, 0, 1], [3, 5, 2, 7, 4, 6, 8, 0, 1], [3, 5, 2, 7, 4, 8, 6, 0, 1]]
    (by decide +kernel)

theorem surj9_4_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 10 7,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([4, 6] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [4, 6] _ [[3, 4, 5, 6, 7, 8, 0, 1, 2]]
    (by decide +kernel)

theorem surj9_5_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 7 2 11 7,
    ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([5, 6] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 9 [5, 6] _ [[4, 5, 3, 7, 8, 6, 1, 2, 0]]
    (by decide +kernel)

theorem surj9 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 9, ∃ w : Equiv.Perm (Fin 9),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 9 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 8 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 7 1 1 2 (by
          intro v hv hc
          have hv' : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hc (by decide)
          · exact surj9_1_3
          · exact surj9_1_4
          · exact surj9_1_5
          · exact surj9_1_6)
      · exact descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 7 1 2 3 (by
          intro v hv hc
          have hv' : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl | rfl
          · exact surj9_2_3
          · exact surj9_2_4
          · exact surj9_2_5
          · exact surj9_2_6)
      · exact descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 7 1 3 4 (by
          intro v hv hc
          have hv' : v = 4 ∨ v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl
          · exact surj9_3_4
          · exact surj9_3_5
          · exact surj9_3_6)
      · exact descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([4] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 7 1 4 5 (by
          intro v hv hc
          have hv' : v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl
          · exact surj9_4_5
          · exact surj9_4_6)
      · exact descend 9 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 9 * 9 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (9 * 9 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 9 ∧ (∀ a ∈ w, a < 9) ∧ w.Nodup ∧ (∀ j : Fin 9, w.getD j 0 + 1 + j ∈ ([5] ++ T)) ∧ (List.ofFn fun j : Fin 9 => w.getD j 0 + 1 + j).Nodup)) 7 1 5 6 (by
          intro v hv hc
          have hv' : v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl
          · exact surj9_5_6)))

theorem surj10_1_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 4 4,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1, 3] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [1, 3] _ [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9, 7], [0, 1, 2, 3, 4, 5, 7, 8, 6, 9], [0, 1, 2, 3, 4, 5, 7, 9, 6, 8], [0, 1, 2, 3, 4, 6, 7, 5, 8, 9], [0, 1, 2, 3, 4, 6, 8, 5, 7, 9], [0, 1, 2, 3, 4, 6, 8, 5, 9, 7], [0, 1, 2, 3, 4, 6, 7, 8, 9, 5], [0, 1, 2, 3, 4, 7, 8, 9, 5, 6], [0, 1, 2, 3, 5, 6, 4, 7, 8, 9], [0, 1, 2, 3, 5, 6, 4, 8, 9, 7], [0, 1, 2, 3, 5, 7, 4, 6, 8, 9], [0, 1, 2, 3, 5, 7, 4, 8, 6, 9], [0, 1, 2, 3, 5, 7, 4, 9, 6, 8], [0, 1, 2, 3, 5, 8, 4, 7, 9, 6], [0, 1, 2, 3, 5, 6, 7, 8, 4, 9], [0, 1, 2, 3, 5, 6, 7, 9, 4, 8], [0, 1, 2, 3, 5, 6, 9, 7, 4, 8], [0, 1, 2, 3, 5, 6, 8, 9, 7, 4], [0, 1, 2, 3, 6, 7, 8, 4, 5, 9], [0, 1, 2, 3, 6, 7, 5, 8, 9, 4], [0, 1, 2, 3, 6, 7, 9, 4, 8, 5], [0, 1, 2, 4, 5, 3, 6, 7, 8, 9], [0, 1, 2, 4, 5, 3, 6, 8, 9, 7], [0, 1, 2, 4, 5, 3, 7, 8, 6, 9], [0, 1, 2, 4, 5, 3, 7, 9, 6, 8], [0, 1, 2, 4, 6, 3, 5, 7, 8, 9], [0, 1, 2, 4, 6, 3, 5, 8, 9, 7], [0, 1, 2, 4, 6, 3, 7, 5, 8, 9], [0, 1, 2, 4, 6, 3, 8, 5, 7, 9], [0, 1, 2, 4, 6, 3, 8, 5, 9, 7], [0, 1, 2, 4, 6, 3, 7, 8, 9, 5], [0, 1, 2, 4, 7, 3, 6, 8, 5, 9], [0, 1, 2, 4, 7, 3, 6, 9, 5, 8], [0, 1, 2, 4, 7, 3, 6, 8, 9, 5], [0, 1, 2, 4, 7, 3, 8, 9, 5, 6], [0, 1, 2, 4, 5, 6, 7, 3, 8, 9], [0, 1, 2, 4, 5, 6, 8, 3, 7, 9], [0, 1, 2, 4, 5, 6, 8, 3, 9, 7], [0, 1, 2, 4, 5, 8, 6, 3, 7, 9], [0, 1, 2, 4, 5, 8, 6, 3, 9, 7], [0, 1, 2, 4, 5, 7, 8, 3, 9, 6], [0, 1, 2, 4, 5, 8, 9, 3, 6, 7], [0, 1, 2, 4, 5, 7, 8, 6, 3, 9], [0, 1, 2, 4, 5, 6, 7, 8, 9, 3], [0, 1, 2, 4, 5, 6, 8, 9, 7, 3], [0, 1, 2, 4, 6, 8, 5, 7, 9, 3], [0, 1, 2, 4, 6, 8, 5, 9, 7, 3], [0, 1, 2, 5, 6, 7, 3, 4, 8, 9], [0, 1, 2, 5, 6, 4, 7, 8, 3, 9], [0, 1, 2, 5, 6, 4, 7, 9, 3, 8], [0, 1, 2, 5, 6, 4, 9, 7, 3, 8], [0, 1, 2, 5, 6, 8, 3, 7, 4, 9], [0, 1, 2, 5, 6, 4, 7, 8, 9, 3], [0, 1, 2, 5, 6, 4, 8, 9, 7, 3], [0, 1, 2, 5, 7, 4, 8, 6, 9, 3], [0, 1, 2, 5, 7, 4, 9, 6, 8, 3], [0, 1, 2, 5, 6, 7, 8, 9, 3, 4], [0, 1, 2, 6, 7, 8, 9, 3, 4, 5], [0, 1, 3, 4, 2, 5, 6, 7, 8, 9], [0, 1, 3, 4, 2, 5, 6, 8, 9, 7], [0, 1, 3, 4, 2, 5, 7, 8, 6, 9], [0, 1, 3, 4, 2, 5, 7, 9, 6, 8], [0, 1, 3, 4, 2, 6, 7, 5, 8, 9], [0, 1, 3, 4, 2, 6, 8, 5, 7, 9], [0, 1, 3, 4, 2, 6, 8, 5, 9, 7], [0, 1, 3, 4, 2, 6, 7, 8, 9, 5], [0, 1, 3, 4, 2, 7, 8, 9, 5, 6], [0, 1, 3, 5, 2, 4, 6, 7, 8, 9], [0, 1, 3, 5, 2, 4, 6, 8, 9, 7], [0, 1, 3, 5, 2, 4, 7, 8, 6, 9], [0, 1, 3, 5, 2, 4, 7, 9, 6, 8], [0, 1, 3, 5, 2, 6, 4, 7, 8, 9], [0, 1, 3, 5, 2, 6, 4, 8, 9, 7], [0, 1, 3, 5, 2, 7, 4, 6, 8, 9], [0, 1, 3, 5, 2, 7, 4, 8, 6, 9], [0, 1, 3, 5, 2, 7, 4, 9, 6, 8], [0, 1, 3, 5, 2, 8, 4, 7, 9, 6], [0, 1, 3, 5, 2, 6, 7, 8, 4, 9], [0, 1, 3, 5, 2, 6, 7, 9, 4, 8], [0, 1, 3, 5, 2, 6, 9, 7, 4, 8], [0, 1, 3, 5, 2, 6, 8, 9, 7, 4], [0, 1, 3, 6, 2, 5, 7, 4, 8, 9], [0, 1, 3, 6, 2, 5, 8, 4, 7, 9], [0, 1, 3, 6, 2, 5, 8, 4, 9, 7], [0, 1, 3, 6, 2, 5, 7, 8, 4, 9], [0, 1, 3, 6, 2, 5, 7, 9, 4, 8], [0, 1, 3, 6, 2, 5, 9, 7, 4, 8], [0, 1, 3, 6, 2, 5, 8, 9, 7, 4], [0, 1, 3, 6, 2, 7, 8, 4, 5, 9], [0, 1, 3, 6, 2, 7, 5, 8, 9, 4], [0, 1, 3, 6, 2, 7, 9, 4, 8, 5], [0, 1, 3, 7, 2, 6, 8, 5, 9, 4], [0, 1, 3, 7, 2, 6, 9, 5, 8, 4], [0, 1, 3, 4, 5, 6, 2, 7, 8, 9], [0, 1, 3, 4, 5, 6, 2, 8, 9, 7], [0, 1, 3, 4, 5, 7, 2, 6, 8, 9], [0, 1, 3, 4, 5, 7, 2, 8, 6, 9], [0, 1, 3, 4, 5, 7, 2, 9, 6, 8], [0, 1, 3, 4, 5, 8, 2, 7, 9, 6], [0, 1, 3, 4, 7, 5, 2, 6, 8, 9], [0, 1, 3, 4, 7, 5, 2, 8, 6, 9], [0, 1, 3, 4, 7, 5, 2, 9, 6, 8], [0, 1, 3, 4, 6, 7, 2, 8, 5, 9], [0, 1, 3, 4, 6, 7, 2, 9, 5, 8], [0, 1, 3, 4, 6, 7, 2, 8, 9, 5], [0, 1, 3, 4, 6, 8, 2, 9, 7, 5], [0, 1, 3, 4, 7, 8, 2, 5, 6, 9], [0, 1, 3, 4, 7, 8, 2, 5, 9, 6], [0, 1, 3, 4, 7, 9, 2, 5, 8, 6], [0, 1, 3, 4, 6, 7, 5, 2, 8, 9], [0, 1, 3, 4, 5, 6, 7, 8, 2, 9], [0, 1, 3, 4, 5, 6, 7, 9, 2, 8], [0, 1, 3, 4, 5, 6, 9, 7, 2, 8], [0, 1, 3, 4, 5, 7, 8, 6, 2, 9], [0, 1, 3, 4, 5, 7, 9, 6, 2, 8], [0, 1, 3, 4, 5, 7, 8, 9, 2, 6], [0, 1, 3, 4, 5, 7, 8, 6, 9, 2], [0, 1, 3, 4, 5, 7, 9, 6, 8, 2], [0, 1, 3, 4, 6, 7, 8, 9, 5, 2], [0, 1, 3, 5, 7, 4, 6, 8, 2, 9], [0, 1, 3, 5, 7, 4, 6, 9, 2, 8], [0, 1, 3, 5, 7, 4, 8, 6, 2, 9], [0, 1, 3, 5, 6, 4, 7, 8, 9, 2], [0, 1, 3, 5, 6, 4, 8, 9, 7, 2], [0, 1, 3, 5, 6, 7, 8, 2, 9, 4], [0, 1, 3, 5, 6, 7, 9, 2, 8, 4], [0, 1, 3, 5, 7, 9, 6, 2, 8, 4], [0, 1, 3, 5, 6, 8, 9, 7, 4, 2], [0, 1, 4, 5, 6, 2, 3, 7, 8, 9], [0, 1, 4, 5, 6, 2, 3, 8, 9, 7], [0, 1, 4, 5, 3, 6, 7, 2, 8, 9], [0, 1, 4, 5, 3, 6, 8, 2, 7, 9], [0, 1, 4, 5, 3, 6, 8, 2, 9, 7], [0, 1, 4, 5, 3, 8, 6, 2, 7, 9], [0, 1, 4, 5, 3, 8, 6, 2, 9, 7], [0, 1, 4, 5, 3, 7, 8, 2, 9, 6], [0, 1, 4, 5, 3, 8, 9, 2, 6, 7], [0, 1, 4, 5, 7, 2, 6, 3, 8, 9], [0, 1, 4, 5, 3, 6, 7, 8, 2, 9], [0, 1, 4, 5, 3, 6, 7, 9, 2, 8], [0, 1, 4, 5, 3, 6, 9, 7, 2, 8], [0, 1, 4, 5, 3, 7, 8, 6, 2, 9], [0, 1, 4, 5, 3, 7, 9, 6, 2, 8], [0, 1, 4, 5, 3, 7, 8, 9, 2, 6], [0, 1, 4, 5, 3, 7, 8, 6, 9, 2], [0, 1, 4, 5, 3, 7, 9, 6, 8, 2], [0, 1, 4, 6, 3, 7, 5, 8, 2, 9], [0, 1, 4, 6, 3, 7, 5, 9, 2, 8], [0, 1, 4, 6, 3, 8, 5, 7, 2, 9], [0, 1, 4, 6, 3, 5, 7, 8, 9, 2], [0, 1, 4, 6, 3, 5, 8, 9, 7, 2], [0, 1, 4, 6, 3, 9, 7, 5, 2, 8], [0, 1, 4, 6, 3, 8, 9, 5, 2, 7], [0, 1, 4, 6, 3, 7, 8, 9, 5, 2], [0, 1, 4, 7, 3, 8, 9, 5, 6, 2], [0, 1, 4, 5, 6, 7, 8, 2, 3, 9], [0, 1, 4, 5, 6, 7, 3, 8, 9, 2], [0, 1, 4, 5, 6, 8, 3, 7, 9, 2], [0, 1, 4, 5, 6, 8, 3, 9, 7, 2], [0, 1, 4, 5, 6, 9, 7, 2, 8, 3], [0, 1, 4, 5, 7, 8, 9, 2, 6, 3], [0, 1, 5, 6, 7, 8, 2, 3, 4, 9], [0, 1, 5, 6, 4, 7, 8, 3, 9, 2], [0, 1, 5, 6, 4, 7, 9, 3, 8, 2], [0, 1, 5, 6, 4, 9, 7, 3, 8, 2], [0, 1, 5, 6, 4, 8, 9, 7, 2, 3]]
    (by decide +kernel)

theorem surj10_1_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 5 5,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1, 4] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [1, 4] _ [[0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 8, 9, 7], [0, 2, 3, 1, 4, 5, 7, 8, 6, 9], [0, 2, 3, 1, 4, 5, 7, 9, 6, 8], [0, 2, 3, 1, 4, 6, 7, 5, 8, 9], [0, 2, 3, 1, 4, 6, 8, 5, 7, 9], [0, 2, 3, 1, 4, 6, 8, 5, 9, 7], [0, 2, 3, 1, 4, 6, 7, 8, 9, 5], [0, 2, 3, 1, 4, 7, 8, 9, 5, 6], [0, 2, 3, 1, 5, 6, 4, 7, 8, 9], [0, 2, 3, 1, 5, 6, 4, 8, 9, 7], [0, 2, 3, 1, 5, 7, 4, 6, 8, 9], [0, 2, 3, 1, 5, 7, 4, 8, 6, 9], [0, 2, 3, 1, 5, 7, 4, 9, 6, 8], [0, 2, 3, 1, 5, 8, 4, 7, 9, 6], [0, 2, 3, 1, 5, 6, 7, 8, 4, 9], [0, 2, 3, 1, 5, 6, 7, 9, 4, 8], [0, 2, 3, 1, 5, 6, 9, 7, 4, 8], [0, 2, 3, 1, 5, 6, 8, 9, 7, 4], [0, 2, 3, 1, 6, 7, 8, 4, 5, 9], [0, 2, 3, 1, 6, 7, 5, 8, 9, 4], [0, 2, 3, 1, 6, 7, 9, 4, 8, 5], [0, 2, 4, 1, 3, 5, 6, 7, 8, 9], [0, 2, 4, 1, 3, 5, 6, 8, 9, 7], [0, 2, 4, 1, 3, 5, 7, 8, 6, 9], [0, 2, 4, 1, 3, 5, 7, 9, 6, 8], [0, 2, 4, 1, 3, 6, 7, 5, 8, 9], [0, 2, 4, 1, 3, 6, 8, 5, 7, 9], [0, 2, 4, 1, 3, 6, 8, 5, 9, 7], [0, 2, 4, 1, 3, 6, 7, 8, 9, 5], [0, 2, 4, 1, 3, 7, 8, 9, 5, 6], [0, 2, 4, 1, 5, 3, 6, 7, 8, 9], [0, 2, 4, 1, 5, 3, 6, 8, 9, 7], [0, 2, 4, 1, 5, 3, 7, 8, 6, 9], [0, 2, 4, 1, 5, 3, 7, 9, 6, 8], [0, 2, 4, 1, 6, 3, 5, 7, 8, 9], [0, 2, 4, 1, 6, 3, 5, 8, 9, 7], [0, 2, 4, 1, 6, 3, 7, 5, 8, 9], [0, 2, 4, 1, 6, 3, 8, 5, 7, 9], [0, 2, 4, 1, 6, 3, 8, 5, 9, 7], [0, 2, 4, 1, 6, 3, 7, 8, 9, 5], [0, 2, 4, 1, 7, 3, 6, 8, 5, 9], [0, 2, 4, 1, 7, 3, 6, 9, 5, 8], [0, 2, 4, 1, 7, 3, 6, 8, 9, 5], [0, 2, 4, 1, 7, 3, 8, 9, 5, 6], [0, 2, 4, 1, 5, 6, 7, 3, 8, 9], [0, 2, 4, 1, 5, 6, 8, 3, 7, 9], [0, 2, 4, 1, 5, 6, 8, 3, 9, 7], [0, 2, 4, 1, 5, 8, 6, 3, 7, 9], [0, 2, 4, 1, 5, 8, 6, 3, 9, 7], [0, 2, 4, 1, 5, 7, 8, 3, 9, 6], [0, 2, 4, 1, 5, 8, 9, 3, 6, 7], [0, 2, 4, 1, 5, 7, 8, 6, 3, 9], [0, 2, 4, 1, 5, 6, 7, 8, 9, 3], [0, 2, 4, 1, 5, 6, 8, 9, 7, 3], [0, 2, 4, 1, 6, 8, 5, 7, 9, 3], [0, 2, 4, 1, 6, 8, 5, 9, 7, 3], [0, 2, 5, 1, 4, 6, 3, 7, 8, 9], [0, 2, 5, 1, 4, 6, 3, 8, 9, 7], [0, 2, 5, 1, 4, 7, 3, 6, 8, 9], [0, 2, 5, 1, 4, 7, 3, 8, 6, 9], [0, 2, 5, 1, 4, 7, 3, 9, 6, 8], [0, 2, 5, 1, 4, 8, 3, 7, 9, 6], [0, 2, 5, 1, 4, 6, 7, 3, 8, 9], [0, 2, 5, 1, 4, 6, 8, 3, 7, 9], [0, 2, 5, 1, 4, 6, 8, 3, 9, 7], [0, 2, 5, 1, 4, 8, 6, 3, 7, 9], [0, 2, 5, 1, 4, 8, 6, 3, 9, 7], [0, 2, 5, 1, 4, 7, 8, 3, 9, 6], [0, 2, 5, 1, 4, 8, 9, 3, 6, 7], [0, 2, 5, 1, 4, 7, 8, 6, 3, 9], [0, 2, 5, 1, 4, 6, 7, 8, 9, 3], [0, 2, 5, 1, 4, 6, 8, 9, 7, 3], [0, 2, 5, 1, 6, 7, 3, 4, 8, 9], [0, 2, 5, 1, 6, 4, 7, 8, 3, 9], [0, 2, 5, 1, 6, 4, 7, 9, 3, 8], [0, 2, 5, 1, 6, 4, 9, 7, 3, 8], [0, 2, 5, 1, 6, 8, 3, 7, 4, 9], [0, 2, 5, 1, 6, 4, 7, 8, 9, 3], [0, 2, 5, 1, 6, 4, 8, 9, 7, 3], [0, 2, 5, 1, 7, 4, 8, 6, 9, 3], [0, 2, 5, 1, 7, 4, 9, 6, 8, 3], [0, 2, 5, 1, 6, 7, 8, 9, 3, 4], [0, 2, 6, 1, 5, 7, 4, 8, 3, 9], [0, 2, 6, 1, 5, 7, 4, 9, 3, 8], [0, 2, 6, 1, 5, 8, 4, 7, 3, 9], [0, 2, 6, 1, 7, 4, 9, 3, 5, 8], [0, 2, 6, 1, 5, 9, 4, 8, 3, 7], [0, 2, 6, 1, 5, 7, 8, 3, 9, 4], [0, 2, 6, 1, 5, 7, 9, 3, 8, 4], [0, 2, 6, 1, 5, 7, 8, 9, 3, 4], [0, 2, 6, 1, 7, 8, 9, 3, 4, 5], [0, 2, 3, 4, 5, 1, 6, 7, 8, 9], [0, 2, 3, 4, 5, 1, 6, 8, 9, 7], [0, 2, 3, 4, 5, 1, 7, 8, 6, 9], [0, 2, 3, 4, 5, 1, 7, 9, 6, 8], [0, 2, 3, 4, 6, 1, 5, 7, 8, 9], [0, 2, 3, 4, 6, 1, 5, 8, 9, 7], [0, 2, 3, 4, 6, 1, 7, 5, 8, 9], [0, 2, 3, 4, 6, 1, 8, 5, 7, 9], [0, 2, 3, 4, 6, 1, 8, 5, 9, 7], [0, 2, 3, 4, 6, 1, 7, 8, 9, 5], [0, 2, 3, 4, 7, 1, 6, 8, 5, 9], [0, 2, 3, 4, 7, 1, 6, 9, 5, 8], [0, 2, 3, 4, 7, 1, 6, 8, 9, 5], [0, 2, 3, 4, 7, 1, 8, 9, 5, 6], [0, 2, 3, 6, 4, 1, 5, 7, 8, 9], [0, 2, 3, 6, 4, 1, 5, 8, 9, 7], [0, 2, 3, 6, 4, 1, 7, 5, 8, 9], [0, 2, 3, 6, 4, 1, 8, 5, 7, 9], [0, 2, 3, 6, 4, 1, 8, 5, 9, 7], [0, 2, 3, 6, 4, 1, 7, 8, 9, 5], [0, 2, 3, 5, 6, 1, 7, 4, 8, 9], [0, 2, 3, 5, 6, 1, 8, 4, 7, 9], [0, 2, 3, 5, 6, 1, 8, 4, 9, 7], [0, 2, 3, 5, 6, 1, 7, 8, 4, 9], [0, 2, 3, 5, 6, 1, 7, 9, 4, 8], [0, 2, 3, 5, 6, 1, 9, 7, 4, 8], [0, 2, 3, 5, 6, 1, 8, 9, 7, 4], [0, 2, 3, 5, 7, 1, 8, 6, 4, 9], [0, 2, 3, 5, 7, 1, 6, 8, 9, 4], [0, 2, 3, 5, 7, 1, 8, 9, 4, 6], [0, 2, 3, 6, 7, 1, 4, 5, 8, 9], [0, 2, 3, 6, 7, 1, 4, 8, 5, 9], [0, 2, 3, 6, 7, 1, 4, 9, 5, 8], [0, 2, 3, 6, 7, 1, 4, 8, 9, 5], [0, 2, 3, 6, 8, 1, 4, 7, 5, 9], [0, 2, 3, 6, 9, 1, 4, 5, 7, 8], [0, 2, 3, 6, 8, 1, 4, 9, 7, 5], [0, 2, 3, 6, 7, 1, 8, 5, 9, 4], [0, 2, 3, 6, 7, 1, 9, 5, 8, 4], [0, 2, 3, 7, 8, 1, 5, 9, 6, 4], [0, 2, 3, 5, 6, 4, 1, 7, 8, 9], [0, 2, 3, 5, 6, 4, 1, 8, 9, 7], [0, 2, 3, 4, 5, 6, 7, 1, 8, 9], [0, 2, 3, 4, 5, 6, 8, 1, 7, 9], [0, 2, 3, 4, 5, 6, 8, 1, 9, 7], [0, 2, 3, 4, 5, 8, 6, 1, 7, 9], [0, 2, 3, 4, 5, 8, 6, 1, 9, 7], [0, 2, 3, 4, 5, 7, 8, 1, 9, 6], [0, 2, 3, 4, 5, 8, 9, 1, 6, 7], [0, 2, 3, 4, 6, 7, 5, 1, 8, 9], [0, 2, 3, 4, 6, 8, 5, 1, 7, 9], [0, 2, 3, 4, 6, 8, 5, 1, 9, 7], [0, 2, 3, 4, 6, 9, 5, 1, 7, 8], [0, 2, 3, 4, 6, 7, 8, 1, 5, 9], [0, 2, 3, 4, 6, 7, 9, 1, 5, 8], [0, 2, 3, 4, 6, 7, 9, 1, 8, 5], [0, 2, 3, 4, 7, 8, 6, 1, 9, 5], [0, 2, 3, 4, 8, 6, 9, 1, 5, 7], [0, 2, 3, 4, 6, 7, 5, 8, 1, 9], [0, 2, 3, 4, 6, 7, 5, 9, 1, 8], [0, 2, 3, 4, 6, 8, 5, 7, 1, 9], [0, 2, 3, 4, 5, 6, 7, 8, 9, 1], [0, 2, 3, 4, 5, 6, 8, 9, 7, 1], [0, 2, 3, 4, 5, 7, 8, 6, 9, 1], [0, 2, 3, 4, 5, 7, 9, 6, 8, 1], [0, 2, 3, 4, 7, 8, 6, 9, 1, 5], [0, 2, 3, 4, 7, 8, 9, 5, 6, 1], [0, 2, 3, 5, 6, 7, 8, 4, 1, 9], [0, 2, 3, 5, 6, 7, 9, 4, 1, 8], [0, 2, 3, 5, 6, 9, 7, 4, 1, 8], [0, 2, 3, 5, 6, 8, 9, 4, 1, 7], [0, 2, 3, 5, 6, 7, 8, 9, 1, 4], [0, 2, 3, 5, 7, 9, 6, 8, 1, 4], [0, 2, 4, 6, 3, 5, 7, 1, 8, 9], [0, 2, 4, 6, 3, 5, 8, 1, 7, 9], [0, 2, 4, 6, 3, 5, 8, 1, 9, 7], [0, 2, 4, 6, 3, 7, 5, 1, 8, 9], [0, 2, 4, 5, 3, 6, 7, 8, 1, 9], [0, 2, 4, 5, 3, 6, 7, 9, 1, 8], [0, 2, 4, 5, 3, 6, 9, 7, 1, 8], [0, 2, 4, 5, 3, 7, 8, 6, 1, 9], [0, 2, 4, 5, 3, 7, 9, 6, 1, 8], [0, 2, 4, 5, 3, 7, 8, 9, 1, 6], [0, 2, 4, 5, 6, 7, 1, 8, 3, 9], [0, 2, 4, 5, 6, 7, 1, 9, 3, 8], [0, 2, 4, 5, 6, 8, 1, 7, 3, 9], [0, 2, 4, 5, 3, 6, 7, 8, 9, 1], [0, 2, 4, 5, 3, 6, 8, 9, 7, 1], [0, 2, 4, 5, 3, 7, 8, 6, 9, 1], [0, 2, 4, 5, 3, 7, 9, 6, 8, 1], [0, 2, 4, 5, 7, 8, 1, 9, 6, 3], [0, 2, 4, 6, 8, 5, 1, 7, 3, 9], [0, 2, 4, 6, 3, 7, 5, 8, 9, 1], [0, 2, 4, 6, 3, 8, 5, 7, 9, 1], [0, 2, 4, 6, 3, 8, 5, 9, 7, 1], [0, 2, 4, 6, 3, 7, 8, 9, 5, 1], [0, 2, 4, 6, 7, 9, 1, 8, 5, 3], [0, 2, 4, 5, 7, 8, 6, 3, 1, 9], [0, 2, 4, 5, 7, 9, 6, 3, 1, 8], [0, 2, 4, 5, 8, 6, 3, 9, 7, 1], [0, 2, 4, 5, 7, 8, 3, 9, 6, 1], [0, 2, 4, 5, 6, 8, 9, 7, 1, 3], [0, 2, 5, 6, 7, 8, 4, 1, 9, 3], [0, 2, 5, 6, 4, 7, 8, 9, 3, 1], [0, 2, 5, 6, 4, 8, 9, 7, 3, 1]]
    (by decide +kernel)

theorem surj10_1_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 6 6,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1, 5] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [1, 5] _ [[0, 3, 4, 5, 1, 2, 6, 7, 8, 9], [0, 3, 4, 5, 1, 2, 6, 8, 9, 7], [0, 3, 4, 5, 1, 2, 7, 8, 6, 9], [0, 3, 4, 5, 1, 2, 7, 9, 6, 8], [0, 3, 4, 2, 5, 6, 1, 7, 8, 9], [0, 3, 4, 2, 5, 6, 1, 8, 9, 7], [0, 3, 4, 2, 5, 7, 1, 6, 8, 9], [0, 3, 4, 2, 5, 7, 1, 8, 6, 9], [0, 3, 4, 2, 5, 7, 1, 9, 6, 8], [0, 3, 4, 2, 5, 8, 1, 7, 9, 6], [0, 3, 4, 2, 7, 5, 1, 6, 8, 9], [0, 3, 4, 2, 7, 5, 1, 8, 6, 9], [0, 3, 4, 2, 7, 5, 1, 9, 6, 8], [0, 3, 4, 2, 6, 7, 1, 8, 5, 9], [0, 3, 4, 2, 6, 7, 1, 9, 5, 8], [0, 3, 4, 2, 6, 7, 1, 8, 9, 5], [0, 3, 4, 2, 6, 8, 1, 9, 7, 5], [0, 3, 4, 2, 7, 8, 1, 5, 6, 9], [0, 3, 4, 2, 7, 8, 1, 5, 9, 6], [0, 3, 4, 2, 7, 9, 1, 5, 8, 6], [0, 3, 4, 6, 1, 5, 2, 7, 8, 9], [0, 3, 4, 6, 1, 5, 2, 8, 9, 7], [0, 3, 4, 2, 5, 6, 7, 1, 8, 9], [0, 3, 4, 2, 5, 6, 8, 1, 7, 9], [0, 3, 4, 2, 5, 6, 8, 1, 9, 7], [0, 3, 4, 2, 5, 8, 6, 1, 7, 9], [0, 3, 4, 2, 5, 8, 6, 1, 9, 7], [0, 3, 4, 2, 5, 7, 8, 1, 9, 6], [0, 3, 4, 2, 5, 8, 9, 1, 6, 7], [0, 3, 4, 2, 6, 7, 5, 1, 8, 9], [0, 3, 4, 2, 6, 8, 5, 1, 7, 9], [0, 3, 4, 2, 6, 8, 5, 1, 9, 7], [0, 3, 4, 2, 6, 9, 5, 1, 7, 8], [0, 3, 4, 2, 6, 7, 8, 1, 5, 9], [0, 3, 4, 2, 6, 7, 9, 1, 5, 8], [0, 3, 4, 2, 6, 7, 9, 1, 8, 5], [0, 3, 4, 2, 7, 8, 6, 1, 9, 5], [0, 3, 4, 2, 8, 6, 9, 1, 5, 7], [0, 3, 4, 2, 6, 7, 5, 8, 1, 9], [0, 3, 4, 2, 6, 7, 5, 9, 1, 8], [0, 3, 4, 2, 6, 8, 5, 7, 1, 9], [0, 3, 4, 2, 5, 6, 7, 8, 9, 1], [0, 3, 4, 2, 5, 6, 8, 9, 7, 1], [0, 3, 4, 2, 5, 7, 8, 6, 9, 1], [0, 3, 4, 2, 5, 7, 9, 6, 8, 1], [0, 3, 4, 2, 7, 8, 6, 9, 1, 5], [0, 3, 4, 2, 7, 8, 9, 5, 6, 1], [0, 3, 5, 2, 6, 4, 7, 1, 8, 9], [0, 3, 5, 2, 6, 4, 8, 1, 7, 9], [0, 3, 5, 2, 6, 4, 8, 1, 9, 7], [0, 3, 5, 2, 7, 4, 6, 1, 8, 9], [0, 3, 5, 2, 4, 6, 7, 8, 1, 9], [0, 3, 5, 2, 4, 6, 7, 9, 1, 8], [0, 3, 5, 2, 4, 6, 9, 7, 1, 8], [0, 3, 5, 2, 4, 7, 8, 6, 1, 9], [0, 3, 5, 2, 4, 7, 9, 6, 1, 8], [0, 3, 5, 2, 4, 7, 8, 9, 1, 6], [0, 3, 5, 2, 8, 6, 4, 1, 7, 9], [0, 3, 5, 2, 8, 6, 4, 1, 9, 7], [0, 3, 5, 2, 7, 8, 4, 1, 6, 9], [0, 3, 5, 2, 4, 6, 7, 8, 9, 1], [0, 3, 5, 2, 4, 6, 8, 9, 7, 1], [0, 3, 5, 2, 4, 7, 8, 6, 9, 1], [0, 3, 5, 2, 4, 7, 9, 6, 8, 1], [0, 3, 5, 2, 7, 9, 6, 1, 8, 4], [0, 3, 5, 2, 6, 7, 8, 4, 1, 9], [0, 3, 5, 2, 6, 7, 9, 4, 1, 8], [0, 3, 5, 2, 6, 9, 7, 4, 1, 8], [0, 3, 5, 2, 6, 8, 9, 4, 1, 7], [0, 3, 5, 2, 6, 7, 8, 9, 1, 4], [0, 3, 5, 2, 7, 9, 6, 8, 1, 4], [0, 3, 6, 2, 7, 8, 4, 5, 1, 9], [0, 3, 6, 2, 5, 7, 8, 4, 9, 1], [0, 3, 6, 2, 5, 7, 9, 4, 8, 1], [0, 3, 6, 2, 5, 9, 7, 4, 8, 1], [0, 3, 6, 2, 5, 8, 9, 7, 4, 1], [0, 3, 4, 5, 6, 7, 1, 2, 8, 9], [0, 3, 4, 5, 6, 2, 7, 8, 1, 9], [0, 3, 4, 5, 6, 2, 7, 9, 1, 8], [0, 3, 4, 5, 6, 2, 9, 7, 1, 8], [0, 3, 4, 5, 7, 2, 6, 8, 1, 9], [0, 3, 4, 5, 7, 2, 6, 9, 1, 8], [0, 3, 4, 5, 7, 2, 8, 6, 1, 9], [0, 3, 4, 5, 7, 2, 9, 6, 1, 8], [0, 3, 4, 5, 7, 2, 8, 9, 1, 6], [0, 3, 4, 5, 9, 2, 6, 7, 1, 8], [0, 3, 4, 5, 8, 2, 7, 9, 1, 6], [0, 3, 4, 5, 8, 6, 1, 7, 2, 9], [0, 3, 4, 5, 6, 7, 1, 8, 9, 2], [0, 3, 4, 5, 6, 8, 1, 7, 9, 2], [0, 3, 4, 5, 6, 8, 1, 9, 7, 2], [0, 3, 4, 5, 8, 2, 7, 9, 6, 1], [0, 3, 4, 5, 8, 9, 1, 6, 7, 2], [0, 3, 4, 6, 7, 8, 1, 5, 2, 9], [0, 3, 4, 6, 7, 2, 8, 5, 9, 1], [0, 3, 4, 6, 7, 2, 9, 5, 8, 1], [0, 3, 4, 6, 7, 2, 8, 9, 5, 1], [0, 3, 4, 6, 8, 2, 9, 7, 5, 1], [0, 3, 4, 5, 7, 8, 6, 2, 9, 1], [0, 3, 4, 5, 6, 7, 8, 9, 1, 2], [0, 3, 4, 5, 6, 8, 9, 7, 1, 2], [0, 3, 5, 6, 7, 8, 2, 9, 4, 1], [0, 3, 5, 6, 7, 9, 2, 8, 4, 1]]
    (by decide +kernel)

theorem surj10_1_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 7 7,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1, 6] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [1, 6] _ [[0, 4, 5, 6, 7, 1, 2, 3, 8, 9], [0, 4, 5, 3, 6, 7, 2, 8, 1, 9], [0, 4, 5, 3, 6, 7, 2, 9, 1, 8], [0, 4, 5, 3, 6, 8, 2, 7, 1, 9], [0, 4, 5, 6, 2, 3, 7, 8, 9, 1], [0, 4, 5, 3, 6, 9, 2, 8, 1, 7], [0, 4, 5, 3, 8, 6, 2, 7, 1, 9], [0, 4, 5, 6, 2, 7, 9, 1, 3, 8], [0, 4, 5, 3, 7, 9, 2, 6, 1, 8], [0, 4, 5, 3, 7, 8, 2, 9, 1, 6], [0, 4, 5, 3, 8, 9, 2, 6, 1, 7], [0, 4, 5, 3, 7, 8, 6, 1, 2, 9], [0, 4, 5, 3, 6, 7, 8, 1, 9, 2], [0, 4, 5, 3, 6, 7, 9, 1, 8, 2], [0, 4, 5, 3, 6, 9, 7, 1, 8, 2], [0, 4, 5, 3, 8, 9, 2, 6, 7, 1], [0, 4, 5, 3, 7, 8, 6, 2, 9, 1], [0, 4, 5, 3, 6, 7, 8, 9, 1, 2], [0, 4, 5, 3, 6, 8, 9, 7, 1, 2], [0, 4, 6, 3, 8, 5, 7, 9, 1, 2], [0, 4, 6, 3, 8, 5, 9, 7, 1, 2], [0, 4, 5, 6, 7, 8, 9, 1, 2, 3]]
    (by decide +kernel)

theorem surj10_1_7 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 8 8,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1, 7] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [1, 7] _ [[0, 5, 6, 4, 8, 9, 7, 2, 3, 1]]
    (by decide +kernel)

theorem surj10_2_3 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 5 4,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([2, 3] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [2, 3] _ [[1, 2, 0, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 8, 9, 7], [1, 2, 0, 3, 4, 5, 7, 8, 6, 9], [1, 2, 0, 3, 4, 5, 7, 9, 6, 8], [1, 2, 0, 3, 4, 6, 7, 5, 8, 9], [1, 2, 0, 3, 4, 6, 8, 5, 7, 9], [1, 2, 0, 3, 4, 6, 8, 5, 9, 7], [1, 2, 0, 3, 4, 6, 7, 8, 9, 5], [1, 2, 0, 3, 4, 7, 8, 9, 5, 6], [1, 2, 0, 3, 5, 6, 4, 7, 8, 9], [1, 2, 0, 3, 5, 6, 4, 8, 9, 7], [1, 2, 0, 3, 5, 7, 4, 6, 8, 9], [1, 2, 0, 3, 5, 7, 4, 8, 6, 9], [1, 2, 0, 3, 5, 7, 4, 9, 6, 8], [1, 2, 0, 3, 5, 8, 4, 7, 9, 6], [1, 2, 0, 3, 5, 6, 7, 8, 4, 9], [1, 2, 0, 3, 5, 6, 7, 9, 4, 8], [1, 2, 0, 3, 5, 6, 9, 7, 4, 8], [1, 2, 0, 3, 5, 6, 8, 9, 7, 4], [1, 2, 0, 3, 6, 7, 8, 4, 5, 9], [1, 2, 0, 3, 6, 7, 5, 8, 9, 4], [1, 2, 0, 3, 6, 7, 9, 4, 8, 5], [1, 2, 0, 4, 5, 3, 6, 7, 8, 9], [1, 2, 0, 4, 5, 3, 6, 8, 9, 7], [1, 2, 0, 4, 5, 3, 7, 8, 6, 9], [1, 2, 0, 4, 5, 3, 7, 9, 6, 8], [1, 2, 0, 4, 6, 3, 5, 7, 8, 9], [1, 2, 0, 4, 6, 3, 5, 8, 9, 7], [1, 2, 0, 4, 6, 3, 7, 5, 8, 9], [1, 2, 0, 4, 6, 3, 8, 5, 7, 9], [1, 2, 0, 4, 6, 3, 8, 5, 9, 7], [1, 2, 0, 4, 6, 3, 7, 8, 9, 5], [1, 2, 0, 4, 7, 3, 6, 8, 5, 9], [1, 2, 0, 4, 7, 3, 6, 9, 5, 8], [1, 2, 0, 4, 7, 3, 6, 8, 9, 5], [1, 2, 0, 4, 7, 3, 8, 9, 5, 6], [1, 2, 0, 4, 5, 6, 7, 3, 8, 9], [1, 2, 0, 4, 5, 6, 8, 3, 7, 9], [1, 2, 0, 4, 5, 6, 8, 3, 9, 7], [1, 2, 0, 4, 5, 8, 6, 3, 7, 9], [1, 2, 0, 4, 5, 8, 6, 3, 9, 7], [1, 2, 0, 4, 5, 7, 8, 3, 9, 6], [1, 2, 0, 4, 5, 8, 9, 3, 6, 7], [1, 2, 0, 4, 5, 7, 8, 6, 3, 9], [1, 2, 0, 4, 5, 6, 7, 8, 9, 3], [1, 2, 0, 4, 5, 6, 8, 9, 7, 3], [1, 2, 0, 4, 6, 8, 5, 7, 9, 3], [1, 2, 0, 4, 6, 8, 5, 9, 7, 3], [1, 2, 0, 5, 6, 7, 3, 4, 8, 9], [1, 2, 0, 5, 6, 4, 7, 8, 3, 9], [1, 2, 0, 5, 6, 4, 7, 9, 3, 8], [1, 2, 0, 5, 6, 4, 9, 7, 3, 8], [1, 2, 0, 5, 6, 8, 3, 7, 4, 9], [1, 2, 0, 5, 6, 4, 7, 8, 9, 3], [1, 2, 0, 5, 6, 4, 8, 9, 7, 3], [1, 2, 0, 5, 7, 4, 8, 6, 9, 3], [1, 2, 0, 5, 7, 4, 9, 6, 8, 3], [1, 2, 0, 5, 6, 7, 8, 9, 3, 4], [1, 2, 0, 6, 7, 8, 9, 3, 4, 5], [1, 3, 0, 2, 4, 5, 6, 7, 8, 9], [1, 3, 0, 2, 4, 5, 6, 8, 9, 7], [1, 3, 0, 2, 4, 5, 7, 8, 6, 9], [1, 3, 0, 2, 4, 5, 7, 9, 6, 8], [1, 3, 0, 2, 4, 6, 7, 5, 8, 9], [1, 3, 0, 2, 4, 6, 8, 5, 7, 9], [1, 3, 0, 2, 4, 6, 8, 5, 9, 7], [1, 3, 0, 2, 4, 6, 7, 8, 9, 5], [1, 3, 0, 2, 4, 7, 8, 9, 5, 6], [1, 3, 0, 2, 5, 6, 4, 7, 8, 9], [1, 3, 0, 2, 5, 6, 4, 8, 9, 7], [1, 3, 0, 2, 5, 7, 4, 6, 8, 9], [1, 3, 0, 2, 5, 7, 4, 8, 6, 9], [1, 3, 0, 2, 5, 7, 4, 9, 6, 8], [1, 3, 0, 2, 5, 8, 4, 7, 9, 6], [1, 3, 0, 2, 5, 6, 7, 8, 4, 9], [1, 3, 0, 2, 5, 6, 7, 9, 4, 8], [1, 3, 0, 2, 5, 6, 9, 7, 4, 8], [1, 3, 0, 2, 5, 6, 8, 9, 7, 4], [1, 3, 0, 2, 6, 7, 8, 4, 5, 9], [1, 3, 0, 2, 6, 7, 5, 8, 9, 4], [1, 3, 0, 2, 6, 7, 9, 4, 8, 5], [1, 3, 0, 4, 2, 5, 6, 7, 8, 9], [1, 3, 0, 4, 2, 5, 6, 8, 9, 7], [1, 3, 0, 4, 2, 5, 7, 8, 6, 9], [1, 3, 0, 4, 2, 5, 7, 9, 6, 8], [1, 3, 0, 4, 2, 6, 7, 5, 8, 9], [1, 3, 0, 4, 2, 6, 8, 5, 7, 9], [1, 3, 0, 4, 2, 6, 8, 5, 9, 7], [1, 3, 0, 4, 2, 6, 7, 8, 9, 5], [1, 3, 0, 4, 2, 7, 8, 9, 5, 6], [1, 3, 0, 5, 2, 4, 6, 7, 8, 9], [1, 3, 0, 5, 2, 4, 6, 8, 9, 7], [1, 3, 0, 5, 2, 4, 7, 8, 6, 9], [1, 3, 0, 5, 2, 4, 7, 9, 6, 8], [1, 3, 0, 5, 2, 6, 4, 7, 8, 9], [1, 3, 0, 5, 2, 6, 4, 8, 9, 7], [1, 3, 0, 5, 2, 7, 4, 6, 8, 9], [1, 3, 0, 5, 2, 7, 4, 8, 6, 9], [1, 3, 0, 5, 2, 7, 4, 9, 6, 8], [1, 3, 0, 5, 2, 8, 4, 7, 9, 6], [1, 3, 0, 5, 2, 6, 7, 8, 4, 9], [1, 3, 0, 5, 2, 6, 7, 9, 4, 8], [1, 3, 0, 5, 2, 6, 9, 7, 4, 8], [1, 3, 0, 5, 2, 6, 8, 9, 7, 4], [1, 3, 0, 6, 2, 5, 7, 4, 8, 9], [1, 3, 0, 6, 2, 5, 8, 4, 7, 9], [1, 3, 0, 6, 2, 5, 8, 4, 9, 7], [1, 3, 0, 6, 2, 5, 7, 8, 4, 9], [1, 3, 0, 6, 2, 5, 7, 9, 4, 8], [1, 3, 0, 6, 2, 5, 9, 7, 4, 8], [1, 3, 0, 6, 2, 5, 8, 9, 7, 4], [1, 3, 0, 6, 2, 7, 8, 4, 5, 9], [1, 3, 0, 6, 2, 7, 5, 8, 9, 4], [1, 3, 0, 6, 2, 7, 9, 4, 8, 5], [1, 3, 0, 7, 2, 6, 8, 5, 9, 4], [1, 3, 0, 7, 2, 6, 9, 5, 8, 4], [1, 3, 0, 4, 5, 6, 2, 7, 8, 9], [1, 3, 0, 4, 5, 6, 2, 8, 9, 7], [1, 3, 0, 4, 5, 7, 2, 6, 8, 9], [1, 3, 0, 4, 5, 7, 2, 8, 6, 9], [1, 3, 0, 4, 5, 7, 2, 9, 6, 8], [1, 3, 0, 4, 5, 8, 2, 7, 9, 6], [1, 3, 0, 4, 7, 5, 2, 6, 8, 9], [1, 3, 0, 4, 7, 5, 2, 8, 6, 9], [1, 3, 0, 4, 7, 5, 2, 9, 6, 8], [1, 3, 0, 4, 6, 7, 2, 8, 5, 9], [1, 3, 0, 4, 6, 7, 2, 9, 5, 8], [1, 3, 0, 4, 6, 7, 2, 8, 9, 5], [1, 3, 0, 4, 6, 8, 2, 9, 7, 5], [1, 3, 0, 4, 7, 8, 2, 5, 6, 9], [1, 3, 0, 4, 7, 8, 2, 5, 9, 6], [1, 3, 0, 4, 7, 9, 2, 5, 8, 6], [1, 3, 0, 4, 6, 7, 5, 2, 8, 9], [1, 3, 0, 4, 5, 6, 7, 8, 2, 9], [1, 3, 0, 4, 5, 6, 7, 9, 2, 8], [1, 3, 0, 4, 5, 6, 9, 7, 2, 8], [1, 3, 0, 4, 5, 7, 8, 6, 2, 9], [1, 3, 0, 4, 5, 7, 9, 6, 2, 8], [1, 3, 0, 4, 5, 7, 8, 9, 2, 6], [1, 3, 0, 4, 5, 7, 8, 6, 9, 2], [1, 3, 0, 4, 5, 7, 9, 6, 8, 2], [1, 3, 0, 4, 6, 7, 8, 9, 5, 2], [1, 3, 0, 5, 7, 4, 6, 8, 2, 9], [1, 3, 0, 5, 7, 4, 6, 9, 2, 8], [1, 3, 0, 5, 7, 4, 8, 6, 2, 9], [1, 3, 0, 5, 6, 4, 7, 8, 9, 2], [1, 3, 0, 5, 6, 4, 8, 9, 7, 2], [1, 3, 0, 5, 6, 7, 8, 2, 9, 4], [1, 3, 0, 5, 6, 7, 9, 2, 8, 4], [1, 3, 0, 5, 7, 9, 6, 2, 8, 4], [1, 3, 0, 5, 6, 8, 9, 7, 4, 2], [1, 4, 0, 3, 5, 2, 6, 7, 8, 9], [1, 4, 0, 3, 5, 2, 6, 8, 9, 7], [1, 4, 0, 3, 5, 2, 7, 8, 6, 9], [1, 4, 0, 3, 5, 2, 7, 9, 6, 8], [1, 4, 0, 3, 6, 2, 5, 7, 8, 9], [1, 4, 0, 3, 6, 2, 5, 8, 9, 7], [1, 4, 0, 3, 6, 2, 7, 5, 8, 9], [1, 4, 0, 3, 6, 2, 8, 5, 7, 9], [1, 4, 0, 3, 6, 2, 8, 5, 9, 7], [1, 4, 0, 3, 6, 2, 7, 8, 9, 5], [1, 4, 0, 3, 7, 2, 6, 8, 5, 9], [1, 4, 0, 3, 7, 2, 6, 9, 5, 8], [1, 4, 0, 3, 7, 2, 6, 8, 9, 5], [1, 4, 0, 3, 7, 2, 8, 9, 5, 6], [1, 4, 0, 3, 5, 6, 2, 7, 8, 9], [1, 4, 0, 3, 5, 6, 2, 8, 9, 7], [1, 4, 0, 3, 5, 7, 2, 6, 8, 9], [1, 4, 0, 3, 5, 7, 2, 8, 6, 9], [1, 4, 0, 3, 5, 7, 2, 9, 6, 8], [1, 4, 0, 3, 5, 8, 2, 7, 9, 6], [1, 4, 0, 3, 7, 5, 2, 6, 8, 9], [1, 4, 0, 3, 7, 5, 2, 8, 6, 9], [1, 4, 0, 3, 7, 5, 2, 9, 6, 8], [1, 4, 0, 3, 6, 7, 2, 8, 5, 9], [1, 4, 0, 3, 6, 7, 2, 9, 5, 8], [1, 4, 0, 3, 6, 7, 2, 8, 9, 5], [1, 4, 0, 3, 6, 8, 2, 9, 7, 5], [1, 4, 0, 3, 7, 8, 2, 5, 6, 9], [1, 4, 0, 3, 7, 8, 2, 5, 9, 6], [1, 4, 0, 3, 7, 9, 2, 5, 8, 6], [1, 4, 0, 3, 6, 7, 5, 2, 8, 9], [1, 4, 0, 3, 5, 6, 7, 8, 2, 9], [1, 4, 0, 3, 5, 6, 7, 9, 2, 8], [1, 4, 0, 3, 5, 6, 9, 7, 2, 8], [1, 4, 0, 3, 5, 7, 8, 6, 2, 9], [1, 4, 0, 3, 5, 7, 9, 6, 2, 8], [1, 4, 0, 3, 5, 7, 8, 9, 2, 6], [1, 4, 0, 3, 5, 7, 8, 6, 9, 2], [1, 4, 0, 3, 5, 7, 9, 6, 8, 2], [1, 4, 0, 3, 6, 7, 8, 9, 5, 2], [1, 4, 0, 5, 6, 2, 3, 7, 8, 9], [1, 4, 0, 5, 6, 2, 3, 8, 9, 7], [1, 4, 0, 5, 3, 6, 7, 2, 8, 9], [1, 4, 0, 5, 3, 6, 8, 2, 7, 9], [1, 4, 0, 5, 3, 6, 8, 2, 9, 7], [1, 4, 0, 5, 3, 8, 6, 2, 7, 9], [1, 4, 0, 5, 3, 8, 6, 2, 9, 7], [1, 4, 0, 5, 3, 7, 8, 2, 9, 6], [1, 4, 0, 5, 3, 8, 9, 2, 6, 7], [1, 4, 0, 5, 7, 2, 6, 3, 8, 9], [1, 4, 0, 5, 3, 6, 7, 8, 2, 9], [1, 4, 0, 5, 3, 6, 7, 9, 2, 8], [1, 4, 0, 5, 3, 6, 9, 7, 2, 8], [1, 4, 0, 5, 3, 7, 8, 6, 2, 9], [1, 4, 0, 5, 3, 7, 9, 6, 2, 8], [1, 4, 0, 5, 3, 7, 8, 9, 2, 6], [1, 4, 0, 5, 3, 7, 8, 6, 9, 2], [1, 4, 0, 5, 3, 7, 9, 6, 8, 2], [1, 4, 0, 6, 3, 7, 5, 8, 2, 9], [1, 4, 0, 6, 3, 7, 5, 9, 2, 8], [1, 4, 0, 6, 3, 8, 5, 7, 2, 9], [1, 4, 0, 6, 3, 5, 7, 8, 9, 2], [1, 4, 0, 6, 3, 5, 8, 9, 7, 2], [1, 4, 0, 6, 3, 9, 7, 5, 2, 8], [1, 4, 0, 6, 3, 8, 9, 5, 2, 7], [1, 4, 0, 6, 3, 7, 8, 9, 5, 2], [1, 4, 0, 7, 3, 8, 9, 5, 6, 2], [1, 4, 0, 5, 6, 7, 8, 2, 3, 9], [1, 4, 0, 5, 6, 7, 3, 8, 9, 2], [1, 4, 0, 5, 6, 8, 3, 7, 9, 2], [1, 4, 0, 5, 6, 8, 3, 9, 7, 2], [1, 4, 0, 5, 6, 9, 7, 2, 8, 3], [1, 4, 0, 5, 7, 8, 9, 2, 6, 3], [1, 5, 0, 4, 6, 3, 7, 2, 8, 9], [1, 5, 0, 4, 6, 3, 8, 2, 7, 9], [1, 5, 0, 4, 6, 3, 8, 2, 9, 7], [1, 5, 0, 4, 7, 3, 6, 2, 8, 9], [1, 5, 0, 6, 3, 8, 2, 4, 7, 9], [1, 5, 0, 6, 3, 8, 2, 4, 9, 7], [1, 5, 0, 4, 7, 3, 8, 2, 9, 6], [1, 5, 0, 4, 8, 3, 7, 2, 6, 9], [1, 5, 0, 4, 8, 3, 7, 2, 9, 6], [1, 5, 0, 4, 8, 3, 9, 2, 6, 7], [1, 5, 0, 4, 6, 7, 2, 8, 3, 9], [1, 5, 0, 4, 6, 7, 2, 9, 3, 8], [1, 5, 0, 4, 6, 8, 2, 7, 3, 9], [1, 5, 0, 4, 6, 3, 7, 8, 9, 2], [1, 5, 0, 4, 6, 3, 8, 9, 7, 2], [1, 5, 0, 4, 6, 8, 2, 7, 9, 3], [1, 5, 0, 4, 6, 8, 2, 9, 7, 3], [1, 5, 0, 4, 7, 8, 2, 9, 6, 3], [1, 5, 0, 4, 6, 7, 8, 2, 3, 9], [1, 5, 0, 4, 6, 7, 3, 8, 9, 2], [1, 5, 0, 4, 6, 8, 3, 7, 9, 2], [1, 5, 0, 4, 6, 8, 3, 9, 7, 2], [1, 5, 0, 4, 6, 9, 7, 2, 8, 3], [1, 5, 0, 4, 7, 8, 9, 2, 6, 3], [1, 5, 0, 6, 7, 8, 2, 3, 4, 9], [1, 5, 0, 6, 4, 7, 8, 3, 9, 2], [1, 5, 0, 6, 4, 7, 9, 3, 8, 2], [1, 5, 0, 6, 4, 9, 7, 3, 8, 2], [1, 5, 0, 6, 4, 8, 9, 7, 2, 3], [1, 6, 0, 5, 7, 8, 4, 2, 9, 3], [1, 6, 0, 5, 7, 4, 8, 9, 2, 3], [1, 6, 0, 5, 7, 9, 3, 8, 2, 4]]
    (by decide +kernel)

theorem surj10_2_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 6 5,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([2, 4] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [2, 4] _ [[1, 2, 3, 4, 0, 5, 6, 7, 8, 9], [1, 2, 3, 4, 0, 5, 6, 8, 9, 7], [1, 2, 3, 4, 0, 5, 7, 8, 6, 9], [1, 2, 3, 4, 0, 5, 7, 9, 6, 8], [1, 2, 3, 4, 0, 6, 7, 5, 8, 9], [1, 2, 3, 4, 0, 6, 8, 5, 7, 9], [1, 2, 3, 4, 0, 6, 8, 5, 9, 7], [1, 2, 3, 4, 0, 6, 7, 8, 9, 5], [1, 2, 3, 4, 0, 7, 8, 9, 5, 6], [1, 2, 3, 5, 0, 4, 6, 7, 8, 9], [1, 2, 3, 5, 0, 4, 6, 8, 9, 7], [1, 2, 3, 5, 0, 4, 7, 8, 6, 9], [1, 2, 3, 5, 0, 4, 7, 9, 6, 8], [1, 2, 3, 5, 0, 6, 4, 7, 8, 9], [1, 2, 3, 5, 0, 6, 4, 8, 9, 7], [1, 2, 3, 5, 0, 7, 4, 6, 8, 9], [1, 2, 3, 5, 0, 7, 4, 8, 6, 9], [1, 2, 3, 5, 0, 7, 4, 9, 6, 8], [1, 2, 3, 5, 0, 8, 4, 7, 9, 6], [1, 2, 3, 5, 0, 6, 7, 8, 4, 9], [1, 2, 3, 5, 0, 6, 7, 9, 4, 8], [1, 2, 3, 5, 0, 6, 9, 7, 4, 8], [1, 2, 3, 5, 0, 6, 8, 9, 7, 4], [1, 2, 3, 6, 0, 5, 7, 4, 8, 9], [1, 2, 3, 6, 0, 5, 8, 4, 7, 9], [1, 2, 3, 6, 0, 5, 8, 4, 9, 7], [1, 2, 3, 6, 0, 5, 7, 8, 4, 9], [1, 2, 3, 6, 0, 5, 7, 9, 4, 8], [1, 2, 3, 6, 0, 5, 9, 7, 4, 8], [1, 2, 3, 6, 0, 5, 8, 9, 7, 4], [1, 2, 3, 6, 0, 7, 8, 4, 5, 9], [1, 2, 3, 6, 0, 7, 5, 8, 9, 4], [1, 2, 3, 6, 0, 7, 9, 4, 8, 5], [1, 2, 3, 7, 0, 6, 8, 5, 9, 4], [1, 2, 3, 7, 0, 6, 9, 5, 8, 4], [1, 2, 5, 3, 0, 4, 6, 7, 8, 9], [1, 2, 5, 3, 0, 4, 6, 8, 9, 7], [1, 2, 5, 3, 0, 4, 7, 8, 6, 9], [1, 2, 5, 3, 0, 4, 7, 9, 6, 8], [1, 2, 5, 3, 0, 6, 4, 7, 8, 9], [1, 2, 5, 3, 0, 6, 4, 8, 9, 7], [1, 2, 5, 3, 0, 7, 4, 6, 8, 9], [1, 2, 5, 3, 0, 7, 4, 8, 6, 9], [1, 2, 5, 3, 0, 7, 4, 9, 6, 8], [1, 2, 5, 3, 0, 8, 4, 7, 9, 6], [1, 2, 5, 3, 0, 6, 7, 8, 4, 9], [1, 2, 5, 3, 0, 6, 7, 9, 4, 8], [1, 2, 5, 3, 0, 6, 9, 7, 4, 8], [1, 2, 5, 3, 0, 6, 8, 9, 7, 4], [1, 2, 4, 5, 0, 6, 3, 7, 8, 9], [1, 2, 4, 5, 0, 6, 3, 8, 9, 7], [1, 2, 4, 5, 0, 7, 3, 6, 8, 9], [1, 2, 4, 5, 0, 7, 3, 8, 6, 9], [1, 2, 4, 5, 0, 7, 3, 9, 6, 8], [1, 2, 4, 5, 0, 8, 3, 7, 9, 6], [1, 2, 4, 5, 0, 6, 7, 3, 8, 9], [1, 2, 4, 5, 0, 6, 8, 3, 7, 9], [1, 2, 4, 5, 0, 6, 8, 3, 9, 7], [1, 2, 4, 5, 0, 8, 6, 3, 7, 9], [1, 2, 4, 5, 0, 8, 6, 3, 9, 7], [1, 2, 4, 5, 0, 7, 8, 3, 9, 6], [1, 2, 4, 5, 0, 8, 9, 3, 6, 7], [1, 2, 4, 5, 0, 7, 8, 6, 3, 9], [1, 2, 4, 5, 0, 6, 7, 8, 9, 3], [1, 2, 4, 5, 0, 6, 8, 9, 7, 3], [1, 2, 4, 6, 0, 7, 5, 3, 8, 9], [1, 2, 4, 6, 0, 5, 7, 8, 3, 9], [1, 2, 4, 6, 0, 5, 7, 9, 3, 8], [1, 2, 4, 6, 0, 5, 9, 7, 3, 8], [1, 2, 4, 6, 0, 7, 8, 3, 5, 9], [1, 2, 4, 6, 0, 5, 7, 8, 9, 3], [1, 2, 4, 6, 0, 5, 8, 9, 7, 3], [1, 2, 4, 6, 0, 8, 5, 7, 9, 3], [1, 2, 4, 6, 0, 8, 5, 9, 7, 3], [1, 2, 4, 7, 0, 6, 8, 9, 5, 3], [1, 2, 5, 6, 0, 3, 4, 7, 8, 9], [1, 2, 5, 6, 0, 3, 4, 8, 9, 7], [1, 2, 5, 6, 0, 3, 7, 4, 8, 9], [1, 2, 5, 6, 0, 3, 8, 4, 7, 9], [1, 2, 5, 6, 0, 3, 8, 4, 9, 7], [1, 2, 5, 6, 0, 3, 7, 8, 4, 9], [1, 2, 5, 6, 0, 3, 7, 9, 4, 8], [1, 2, 5, 6, 0, 3, 9, 7, 4, 8], [1, 2, 5, 6, 0, 3, 8, 9, 7, 4], [1, 2, 5, 7, 0, 3, 6, 4, 8, 9], [1, 2, 5, 8, 0, 3, 4, 6, 7, 9], [1, 2, 5, 8, 0, 3, 4, 6, 9, 7], [1, 2, 5, 7, 0, 3, 8, 4, 9, 6], [1, 2, 5, 7, 0, 3, 8, 6, 4, 9], [1, 2, 5, 7, 0, 3, 6, 8, 9, 4], [1, 2, 5, 7, 0, 3, 8, 9, 4, 6], [1, 2, 5, 8, 0, 3, 6, 7, 9, 4], [1, 2, 5, 8, 0, 3, 6, 9, 7, 4], [1, 2, 5, 6, 0, 7, 4, 8, 3, 9], [1, 2, 5, 6, 0, 7, 4, 9, 3, 8], [1, 2, 5, 6, 0, 8, 4, 7, 3, 9], [1, 2, 5, 7, 0, 4, 9, 6, 3, 8], [1, 2, 5, 6, 0, 9, 4, 8, 3, 7], [1, 2, 5, 6, 0, 7, 8, 3, 9, 4], [1, 2, 5, 6, 0, 7, 9, 3, 8, 4], [1, 2, 5, 6, 0, 7, 8, 9, 3, 4], [1, 2, 5, 7, 0, 8, 9, 4, 6, 3], [1, 2, 6, 7, 0, 4, 8, 5, 3, 9], [1, 2, 6, 7, 0, 4, 5, 8, 9, 3], [1, 2, 6, 7, 0, 8, 3, 4, 9, 5], [1, 2, 6, 8, 0, 4, 9, 3, 5, 7], [1, 2, 6, 7, 0, 4, 8, 9, 5, 3], [1, 2, 6, 8, 0, 4, 9, 7, 5, 3], [1, 2, 4, 5, 3, 0, 6, 7, 8, 9], [1, 2, 4, 5, 3, 0, 6, 8, 9, 7], [1, 2, 4, 5, 3, 0, 7, 8, 6, 9], [1, 2, 4, 5, 3, 0, 7, 9, 6, 8], [1, 2, 3, 4, 5, 6, 0, 7, 8, 9], [1, 2, 3, 4, 5, 6, 0, 8, 9, 7], [1, 2, 3, 4, 5, 7, 0, 6, 8, 9], [1, 2, 3, 4, 5, 7, 0, 8, 6, 9], [1, 2, 3, 4, 5, 7, 0, 9, 6, 8], [1, 2, 3, 4, 5, 8, 0, 7, 9, 6], [1, 2, 3, 4, 7, 5, 0, 6, 8, 9], [1, 2, 3, 4, 7, 5, 0, 8, 6, 9], [1, 2, 3, 4, 7, 5, 0, 9, 6, 8], [1, 2, 3, 4, 6, 7, 0, 8, 5, 9], [1, 2, 3, 4, 6, 7, 0, 9, 5, 8], [1, 2, 3, 4, 6, 7, 0, 8, 9, 5], [1, 2, 3, 4, 6, 8, 0, 9, 7, 5], [1, 2, 3, 4, 7, 8, 0, 5, 6, 9], [1, 2, 3, 4, 7, 8, 0, 5, 9, 6], [1, 2, 3, 4, 7, 9, 0, 5, 8, 6], [1, 2, 3, 5, 6, 4, 0, 7, 8, 9], [1, 2, 3, 5, 6, 4, 0, 8, 9, 7], [1, 2, 3, 5, 7, 4, 0, 6, 8, 9], [1, 2, 3, 5, 7, 4, 0, 8, 6, 9], [1, 2, 3, 5, 7, 4, 0, 9, 6, 8], [1, 2, 3, 5, 8, 4, 0, 6, 7, 9], [1, 2, 3, 5, 8, 4, 0, 6, 9, 7], [1, 2, 3, 5, 8, 4, 0, 7, 9, 6], [1, 2, 3, 5, 9, 4, 0, 7, 8, 6], [1, 2, 3, 5, 6, 7, 0, 4, 8, 9], [1, 2, 3, 5, 6, 8, 0, 4, 7, 9], [1, 2, 3, 5, 6, 8, 0, 4, 9, 7], [1, 2, 3, 5, 6, 9, 0, 4, 7, 8], [1, 2, 3, 5, 6, 8, 0, 7, 4, 9], [1, 2, 3, 5, 6, 7, 0, 8, 9, 4], [1, 2, 3, 5, 6, 9, 0, 8, 4, 7], [1, 2, 3, 5, 7, 9, 0, 6, 4, 8], [1, 2, 3, 5, 7, 8, 0, 9, 4, 6], [1, 2, 3, 6, 7, 5, 0, 8, 4, 9], [1, 2, 3, 6, 7, 5, 0, 9, 4, 8], [1, 2, 3, 7, 5, 8, 0, 4, 6, 9], [1, 2, 3, 6, 7, 5, 0, 8, 9, 4], [1, 2, 3, 7, 5, 9, 0, 4, 8, 6], [1, 2, 3, 6, 8, 5, 0, 7, 9, 4], [1, 2, 3, 6, 8, 5, 0, 9, 7, 4], [1, 2, 3, 6, 7, 8, 0, 9, 4, 5], [1, 2, 3, 7, 8, 9, 0, 4, 5, 6], [1, 2, 3, 5, 6, 4, 7, 0, 8, 9], [1, 2, 3, 5, 6, 4, 8, 0, 7, 9], [1, 2, 3, 5, 6, 4, 8, 0, 9, 7], [1, 2, 3, 5, 7, 4, 6, 0, 8, 9], [1, 2, 3, 4, 5, 6, 7, 8, 0, 9], [1, 2, 3, 4, 5, 6, 7, 9, 0, 8], [1, 2, 3, 4, 5, 6, 9, 7, 0, 8], [1, 2, 3, 4, 5, 7, 8, 6, 0, 9], [1, 2, 3, 4, 5, 7, 9, 6, 0, 8], [1, 2, 3, 4, 5, 7, 8, 9, 0, 6], [1, 2, 3, 4, 6, 7, 5, 8, 0, 9], [1, 2, 3, 4, 6, 7, 5, 9, 0, 8], [1, 2, 3, 4, 6, 8, 5, 7, 0, 9], [1, 2, 3, 4, 7, 5, 9, 6, 0, 8], [1, 2, 3, 4, 6, 9, 5, 8, 0, 7], [1, 2, 3, 4, 6, 9, 7, 5, 0, 8], [1, 2, 3, 4, 6, 8, 9, 5, 0, 7], [1, 2, 3, 4, 7, 8, 6, 9, 0, 5], [1, 2, 3, 6, 7, 5, 8, 0, 4, 9], [1, 2, 3, 4, 6, 7, 5, 8, 9, 0], [1, 2, 3, 4, 6, 8, 5, 7, 9, 0], [1, 2, 3, 4, 6, 8, 5, 9, 7, 0], [1, 2, 3, 4, 6, 7, 8, 9, 5, 0], [1, 2, 3, 4, 7, 8, 9, 5, 6, 0], [1, 2, 3, 6, 7, 8, 4, 5, 0, 9], [1, 2, 3, 5, 6, 7, 8, 4, 9, 0], [1, 2, 3, 5, 6, 7, 9, 4, 8, 0], [1, 2, 3, 5, 6, 9, 7, 4, 8, 0], [1, 2, 3, 5, 6, 8, 9, 7, 4, 0], [1, 2, 4, 5, 6, 7, 3, 0, 8, 9], [1, 2, 4, 5, 6, 8, 3, 0, 7, 9], [1, 2, 4, 5, 6, 8, 3, 0, 9, 7], [1, 2, 4, 5, 6, 9, 3, 0, 7, 8], [1, 2, 4, 5, 8, 6, 3, 0, 7, 9], [1, 2, 4, 5, 8, 6, 3, 0, 9, 7], [1, 2, 4, 5, 7, 8, 3, 0, 6, 9], [1, 2, 4, 5, 3, 6, 7, 8, 9, 0], [1, 2, 4, 5, 3, 6, 8, 9, 7, 0], [1, 2, 4, 5, 3, 7, 8, 6, 9, 0], [1, 2, 4, 5, 3, 7, 9, 6, 8, 0], [1, 2, 4, 5, 6, 7, 8, 0, 3, 9], [1, 2, 4, 5, 6, 7, 9, 0, 3, 8], [1, 2, 4, 5, 6, 9, 7, 0, 3, 8], [1, 2, 4, 5, 6, 8, 9, 0, 3, 7], [1, 2, 4, 5, 6, 9, 7, 0, 8, 3], [1, 2, 4, 5, 7, 8, 9, 0, 6, 3], [1, 2, 4, 6, 8, 5, 7, 0, 3, 9], [1, 2, 4, 6, 7, 5, 8, 0, 9, 3], [1, 2, 4, 6, 7, 5, 9, 0, 8, 3], [1, 2, 4, 6, 9, 5, 8, 0, 3, 7], [1, 2, 4, 6, 9, 5, 8, 0, 7, 3], [1, 2, 4, 5, 7, 8, 6, 3, 9, 0], [1, 2, 4, 5, 6, 7, 8, 9, 3, 0], [1, 2, 4, 5, 6, 8, 9, 7, 3, 0], [1, 2, 5, 6, 7, 8, 4, 9, 0, 3], [1, 2, 5, 6, 7, 9, 4, 8, 0, 3]]
    (by decide +kernel)

theorem surj10_2_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 7 6,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([2, 5] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [2, 5] _ [[1, 3, 5, 2, 4, 6, 0, 7, 8, 9], [1, 3, 5, 2, 4, 6, 0, 8, 9, 7], [1, 3, 5, 2, 4, 7, 0, 6, 8, 9], [1, 3, 5, 2, 4, 7, 0, 8, 6, 9], [1, 3, 5, 2, 4, 7, 0, 9, 6, 8], [1, 3, 5, 2, 4, 8, 0, 7, 9, 6], [1, 3, 5, 2, 6, 4, 0, 7, 8, 9], [1, 3, 5, 2, 6, 4, 0, 8, 9, 7], [1, 3, 4, 2, 5, 6, 7, 0, 8, 9], [1, 3, 4, 2, 5, 6, 8, 0, 7, 9], [1, 3, 4, 2, 5, 6, 8, 0, 9, 7], [1, 3, 4, 2, 5, 8, 6, 0, 7, 9], [1, 3, 4, 2, 5, 8, 6, 0, 9, 7], [1, 3, 4, 2, 5, 7, 8, 0, 9, 6], [1, 3, 4, 2, 5, 8, 9, 0, 6, 7], [1, 3, 4, 2, 6, 7, 5, 0, 8, 9], [1, 3, 4, 2, 6, 8, 5, 0, 7, 9], [1, 3, 4, 2, 6, 8, 5, 0, 9, 7], [1, 3, 4, 2, 6, 9, 5, 0, 7, 8], [1, 3, 4, 2, 6, 7, 8, 0, 5, 9], [1, 3, 4, 2, 6, 7, 9, 0, 5, 8], [1, 3, 4, 2, 6, 7, 9, 0, 8, 5], [1, 3, 4, 2, 7, 8, 6, 0, 9, 5], [1, 3, 4, 2, 8, 6, 9, 0, 5, 7], [1, 3, 4, 5, 6, 0, 7, 2, 8, 9], [1, 3, 4, 5, 6, 0, 8, 2, 7, 9], [1, 3, 4, 5, 6, 0, 8, 2, 9, 7], [1, 3, 4, 5, 7, 0, 6, 2, 8, 9], [1, 3, 4, 2, 5, 6, 7, 8, 0, 9], [1, 3, 4, 2, 5, 6, 7, 9, 0, 8], [1, 3, 4, 2, 5, 6, 9, 7, 0, 8], [1, 3, 4, 2, 5, 7, 8, 6, 0, 9], [1, 3, 4, 2, 5, 7, 9, 6, 0, 8], [1, 3, 4, 2, 5, 7, 8, 9, 0, 6], [1, 3, 4, 2, 6, 7, 5, 8, 0, 9], [1, 3, 4, 2, 6, 7, 5, 9, 0, 8], [1, 3, 4, 2, 6, 8, 5, 7, 0, 9], [1, 3, 4, 2, 7, 5, 9, 6, 0, 8], [1, 3, 4, 2, 6, 9, 5, 8, 0, 7], [1, 3, 4, 2, 6, 9, 7, 5, 0, 8], [1, 3, 4, 2, 6, 8, 9, 5, 0, 7], [1, 3, 4, 2, 7, 8, 6, 9, 0, 5], [1, 3, 4, 6, 7, 0, 8, 5, 2, 9], [1, 3, 4, 2, 6, 7, 5, 8, 9, 0], [1, 3, 4, 2, 6, 8, 5, 7, 9, 0], [1, 3, 4, 2, 6, 8, 5, 9, 7, 0], [1, 3, 4, 2, 6, 7, 8, 9, 5, 0], [1, 3, 4, 2, 7, 8, 9, 5, 6, 0], [1, 3, 5, 7, 4, 0, 6, 2, 8, 9], [1, 3, 5, 2, 6, 4, 7, 8, 0, 9], [1, 3, 5, 2, 6, 4, 7, 9, 0, 8], [1, 3, 5, 2, 6, 4, 9, 7, 0, 8], [1, 3, 5, 2, 7, 4, 6, 8, 0, 9], [1, 3, 5, 2, 7, 4, 6, 9, 0, 8], [1, 3, 5, 2, 7, 4, 8, 6, 0, 9], [1, 3, 5, 2, 4, 6, 7, 8, 9, 0], [1, 3, 5, 2, 4, 6, 8, 9, 7, 0], [1, 3, 5, 2, 4, 7, 8, 6, 9, 0], [1, 3, 5, 2, 4, 7, 9, 6, 8, 0], [1, 3, 5, 2, 6, 7, 8, 4, 0, 9], [1, 3, 5, 2, 6, 7, 9, 4, 0, 8], [1, 3, 5, 2, 6, 9, 7, 4, 0, 8], [1, 3, 5, 2, 6, 8, 9, 4, 0, 7], [1, 3, 5, 2, 6, 7, 8, 9, 0, 4], [1, 3, 5, 2, 7, 9, 6, 8, 0, 4], [1, 3, 5, 6, 8, 0, 7, 4, 2, 9], [1, 3, 5, 2, 6, 7, 8, 4, 9, 0], [1, 3, 5, 2, 6, 7, 9, 4, 8, 0], [1, 3, 5, 2, 6, 9, 7, 4, 8, 0], [1, 3, 5, 2, 6, 8, 9, 7, 4, 0], [1, 3, 6, 2, 7, 8, 4, 5, 9, 0], [1, 3, 6, 2, 7, 5, 8, 9, 4, 0], [1, 3, 6, 2, 7, 9, 4, 8, 5, 0], [1, 3, 4, 6, 7, 5, 2, 0, 8, 9], [1, 3, 4, 6, 8, 5, 2, 0, 7, 9], [1, 3, 4, 6, 8, 5, 2, 0, 9, 7], [1, 3, 4, 7, 5, 2, 8, 6, 0, 9], [1, 3, 4, 5, 6, 2, 7, 8, 9, 0], [1, 3, 4, 5, 6, 2, 8, 9, 7, 0], [1, 3, 4, 6, 7, 2, 8, 5, 0, 9], [1, 3, 4, 5, 7, 2, 6, 8, 9, 0], [1, 3, 4, 5, 7, 2, 8, 6, 9, 0], [1, 3, 4, 5, 7, 2, 9, 6, 8, 0], [1, 3, 4, 5, 8, 2, 7, 9, 6, 0], [1, 3, 4, 5, 7, 8, 6, 0, 2, 9], [1, 3, 4, 5, 6, 7, 8, 0, 9, 2], [1, 3, 4, 5, 6, 7, 9, 0, 8, 2], [1, 3, 4, 5, 6, 9, 7, 0, 8, 2], [1, 3, 4, 5, 8, 9, 7, 0, 2, 6], [1, 3, 4, 6, 8, 5, 7, 0, 9, 2], [1, 3, 4, 6, 8, 9, 5, 0, 2, 7], [1, 3, 4, 6, 7, 8, 9, 0, 2, 5], [1, 3, 4, 5, 7, 8, 6, 9, 2, 0], [1, 3, 4, 5, 7, 9, 6, 8, 2, 0], [1, 3, 5, 6, 9, 7, 4, 8, 0, 2]]
    (by decide +kernel)

theorem surj10_2_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 8 7,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([2, 6] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [2, 6] _ [[1, 4, 5, 6, 7, 3, 0, 8, 2, 9], [1, 4, 5, 6, 7, 3, 0, 9, 2, 8], [1, 4, 5, 3, 6, 7, 8, 2, 0, 9], [1, 4, 5, 3, 6, 7, 2, 8, 9, 0], [1, 4, 5, 3, 6, 8, 2, 7, 9, 0], [1, 4, 5, 3, 6, 8, 2, 9, 7, 0], [1, 4, 5, 3, 7, 8, 6, 2, 0, 9], [1, 4, 5, 3, 7, 9, 6, 2, 0, 8], [1, 4, 5, 3, 8, 6, 2, 9, 7, 0], [1, 4, 5, 3, 7, 8, 2, 9, 6, 0], [1, 4, 5, 3, 8, 9, 2, 6, 7, 0], [1, 4, 5, 7, 8, 3, 0, 6, 9, 2], [1, 4, 5, 3, 6, 7, 8, 9, 0, 2], [1, 4, 5, 3, 6, 8, 9, 7, 0, 2], [1, 4, 5, 3, 7, 8, 6, 9, 2, 0], [1, 4, 5, 3, 7, 9, 6, 8, 2, 0], [1, 4, 6, 3, 7, 8, 9, 5, 2, 0], [1, 4, 5, 6, 8, 9, 7, 3, 0, 2]]
    (by decide +kernel)

theorem surj10_3_4 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 7 5,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([3, 4] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [3, 4] _ [[2, 3, 4, 0, 1, 5, 6, 7, 8, 9], [2, 3, 4, 0, 1, 5, 6, 8, 9, 7], [2, 3, 4, 0, 1, 5, 7, 8, 6, 9], [2, 3, 4, 0, 1, 5, 7, 9, 6, 8], [2, 3, 4, 0, 1, 6, 7, 5, 8, 9], [2, 3, 4, 0, 1, 6, 8, 5, 7, 9], [2, 3, 4, 0, 1, 6, 8, 5, 9, 7], [2, 3, 4, 0, 1, 6, 7, 8, 9, 5], [2, 3, 4, 0, 1, 7, 8, 9, 5, 6], [2, 3, 1, 4, 5, 0, 6, 7, 8, 9], [2, 3, 1, 4, 5, 0, 6, 8, 9, 7], [2, 3, 1, 4, 5, 0, 7, 8, 6, 9], [2, 3, 1, 4, 5, 0, 7, 9, 6, 8], [2, 3, 1, 4, 6, 0, 5, 7, 8, 9], [2, 3, 1, 4, 6, 0, 5, 8, 9, 7], [2, 3, 1, 4, 6, 0, 7, 5, 8, 9], [2, 3, 1, 4, 6, 0, 8, 5, 7, 9], [2, 3, 1, 4, 6, 0, 8, 5, 9, 7], [2, 3, 1, 4, 6, 0, 7, 8, 9, 5], [2, 3, 1, 4, 7, 0, 6, 8, 5, 9], [2, 3, 1, 4, 7, 0, 6, 9, 5, 8], [2, 3, 1, 4, 7, 0, 6, 8, 9, 5], [2, 3, 1, 4, 7, 0, 8, 9, 5, 6], [2, 3, 1, 6, 4, 0, 5, 7, 8, 9], [2, 3, 1, 6, 4, 0, 5, 8, 9, 7], [2, 3, 1, 6, 4, 0, 7, 5, 8, 9], [2, 3, 1, 6, 4, 0, 8, 5, 7, 9], [2, 3, 1, 6, 4, 0, 8, 5, 9, 7], [2, 3, 1, 6, 4, 0, 7, 8, 9, 5], [2, 3, 1, 5, 6, 0, 7, 4, 8, 9], [2, 3, 1, 5, 6, 0, 8, 4, 7, 9], [2, 3, 1, 5, 6, 0, 8, 4, 9, 7], [2, 3, 1, 5, 6, 0, 7, 8, 4, 9], [2, 3, 1, 5, 6, 0, 7, 9, 4, 8], [2, 3, 1, 5, 6, 0, 9, 7, 4, 8], [2, 3, 1, 5, 6, 0, 8, 9, 7, 4], [2, 3, 1, 5, 7, 0, 8, 6, 4, 9], [2, 3, 1, 5, 7, 0, 6, 8, 9, 4], [2, 3, 1, 5, 7, 0, 8, 9, 4, 6], [2, 3, 1, 6, 7, 0, 4, 5, 8, 9], [2, 3, 1, 6, 7, 0, 4, 8, 5, 9], [2, 3, 1, 6, 7, 0, 4, 9, 5, 8], [2, 3, 1, 6, 7, 0, 4, 8, 9, 5], [2, 3, 1, 6, 8, 0, 4, 7, 5, 9], [2, 3, 1, 6, 9, 0, 4, 5, 7, 8], [2, 3, 1, 6, 8, 0, 4, 9, 7, 5], [2, 3, 1, 6, 7, 0, 8, 5, 9, 4], [2, 3, 1, 6, 7, 0, 9, 5, 8, 4], [2, 3, 1, 7, 8, 0, 5, 9, 6, 4], [2, 3, 5, 0, 4, 1, 6, 7, 8, 9], [2, 3, 5, 0, 4, 1, 6, 8, 9, 7], [2, 3, 5, 0, 4, 1, 7, 8, 6, 9], [2, 3, 5, 0, 4, 1, 7, 9, 6, 8], [2, 3, 1, 4, 5, 6, 0, 7, 8, 9], [2, 3, 1, 4, 5, 6, 0, 8, 9, 7], [2, 3, 1, 4, 5, 7, 0, 6, 8, 9], [2, 3, 1, 4, 5, 7, 0, 8, 6, 9], [2, 3, 1, 4, 5, 7, 0, 9, 6, 8], [2, 3, 1, 4, 5, 8, 0, 7, 9, 6], [2, 3, 1, 4, 7, 5, 0, 6, 8, 9], [2, 3, 1, 4, 7, 5, 0, 8, 6, 9], [2, 3, 1, 4, 7, 5, 0, 9, 6, 8], [2, 3, 1, 4, 6, 7, 0, 8, 5, 9], [2, 3, 1, 4, 6, 7, 0, 9, 5, 8], [2, 3, 1, 4, 6, 7, 0, 8, 9, 5], [2, 3, 1, 4, 6, 8, 0, 9, 7, 5], [2, 3, 1, 4, 7, 8, 0, 5, 6, 9], [2, 3, 1, 4, 7, 8, 0, 5, 9, 6], [2, 3, 1, 4, 7, 9, 0, 5, 8, 6], [2, 3, 1, 5, 6, 4, 0, 7, 8, 9], [2, 3, 1, 5, 6, 4, 0, 8, 9, 7], [2, 3, 1, 5, 7, 4, 0, 6, 8, 9], [2, 3, 1, 5, 7, 4, 0, 8, 6, 9], [2, 3, 1, 5, 7, 4, 0, 9, 6, 8], [2, 3, 1, 5, 8, 4, 0, 6, 7, 9], [2, 3, 1, 5, 8, 4, 0, 6, 9, 7], [2, 3, 1, 5, 8, 4, 0, 7, 9, 6], [2, 3, 1, 5, 9, 4, 0, 7, 8, 6], [2, 3, 1, 5, 6, 7, 0, 4, 8, 9], [2, 3, 1, 5, 6, 8, 0, 4, 7, 9], [2, 3, 1, 5, 6, 8, 0, 4, 9, 7], [2, 3, 1, 5, 6, 9, 0, 4, 7, 8], [2, 3, 1, 5, 6, 8, 0, 7, 4, 9], [2, 3, 1, 5, 6, 7, 0, 8, 9, 4], [2, 3, 1, 5, 6, 9, 0, 8, 4, 7], [2, 3, 1, 5, 7, 9, 0, 6, 4, 8], [2, 3, 1, 5, 7, 8, 0, 9, 4, 6], [2, 3, 1, 6, 7, 5, 0, 8, 4, 9], [2, 3, 1, 6, 7, 5, 0, 9, 4, 8], [2, 3, 1, 7, 5, 8, 0, 4, 6, 9], [2, 3, 1, 6, 7, 5, 0, 8, 9, 4], [2, 3, 1, 7, 5, 9, 0, 4, 8, 6], [2, 3, 1, 6, 8, 5, 0, 7, 9, 4], [2, 3, 1, 6, 8, 5, 0, 9, 7, 4], [2, 3, 1, 6, 7, 8, 0, 9, 4, 5], [2, 3, 1, 7, 8, 9, 0, 4, 5, 6], [2, 3, 1, 5, 6, 4, 7, 0, 8, 9], [2, 3, 1, 5, 6, 4, 8, 0, 7, 9], [2, 3, 1, 5, 6, 4, 8, 0, 9, 7], [2, 3, 1, 5, 7, 4, 6, 0, 8, 9], [2, 3, 1, 4, 5, 6, 7, 8, 0, 9], [2, 3, 1, 4, 5, 6, 7, 9, 0, 8], [2, 3, 1, 4, 5, 6, 9, 7, 0, 8], [2, 3, 1, 4, 5, 7, 8, 6, 0, 9], [2, 3, 1, 4, 5, 7, 9, 6, 0, 8], [2, 3, 1, 4, 5, 7, 8, 9, 0, 6], [2, 3, 1, 4, 6, 7, 5, 8, 0, 9], [2, 3, 1, 4, 6, 7, 5, 9, 0, 8], [2, 3, 1, 4, 6, 8, 5, 7, 0, 9], [2, 3, 1, 4, 7, 5, 9, 6, 0, 8], [2, 3, 1, 4, 6, 9, 5, 8, 0, 7], [2, 3, 1, 4, 6, 9, 7, 5, 0, 8], [2, 3, 1, 4, 6, 8, 9, 5, 0, 7], [2, 3, 1, 4, 7, 8, 6, 9, 0, 5], [2, 3, 1, 6, 7, 5, 8, 0, 4, 9], [2, 3, 1, 4, 6, 7, 5, 8, 9, 0], [2, 3, 1, 4, 6, 8, 5, 7, 9, 0], [2, 3, 1, 4, 6, 8, 5, 9, 7, 0], [2, 3, 1, 4, 6, 7, 8, 9, 5, 0], [2, 3, 1, 4, 7, 8, 9, 5, 6, 0], [2, 3, 1, 6, 7, 8, 4, 5, 0, 9], [2, 3, 1, 5, 6, 7, 8, 4, 9, 0], [2, 3, 1, 5, 6, 7, 9, 4, 8, 0], [2, 3, 1, 5, 6, 9, 7, 4, 8, 0], [2, 3, 1, 5, 6, 8, 9, 7, 4, 0], [2, 4, 1, 5, 3, 6, 0, 7, 8, 9], [2, 4, 1, 5, 3, 6, 0, 8, 9, 7], [2, 4, 1, 5, 3, 7, 0, 6, 8, 9], [2, 4, 1, 5, 3, 7, 0, 8, 6, 9], [2, 4, 1, 5, 3, 7, 0, 9, 6, 8], [2, 4, 1, 5, 3, 8, 0, 7, 9, 6], [2, 4, 1, 6, 3, 5, 0, 7, 8, 9], [2, 4, 1, 6, 3, 5, 0, 8, 9, 7], [2, 4, 1, 3, 5, 6, 7, 0, 8, 9], [2, 4, 1, 3, 5, 6, 8, 0, 7, 9], [2, 4, 1, 3, 5, 6, 8, 0, 9, 7], [2, 4, 1, 3, 5, 8, 6, 0, 7, 9], [2, 4, 1, 3, 5, 8, 6, 0, 9, 7], [2, 4, 1, 3, 5, 7, 8, 0, 9, 6], [2, 4, 1, 3, 5, 8, 9, 0, 6, 7], [2, 4, 1, 3, 6, 7, 5, 0, 8, 9], [2, 4, 1, 3, 6, 8, 5, 0, 7, 9], [2, 4, 1, 3, 6, 8, 5, 0, 9, 7], [2, 4, 1, 3, 6, 9, 5, 0, 7, 8], [2, 4, 1, 3, 6, 7, 8, 0, 5, 9], [2, 4, 1, 3, 6, 7, 9, 0, 5, 8], [2, 4, 1, 3, 6, 7, 9, 0, 8, 5], [2, 4, 1, 3, 7, 8, 6, 0, 9, 5], [2, 4, 1, 3, 8, 6, 9, 0, 5, 7], [2, 4, 1, 7, 5, 3, 0, 6, 8, 9], [2, 4, 1, 7, 5, 3, 0, 8, 6, 9], [2, 4, 1, 7, 5, 3, 0, 9, 6, 8], [2, 4, 1, 6, 7, 3, 0, 5, 8, 9], [2, 4, 1, 3, 5, 6, 7, 8, 0, 9], [2, 4, 1, 3, 5, 6, 7, 9, 0, 8], [2, 4, 1, 3, 5, 6, 9, 7, 0, 8], [2, 4, 1, 3, 5, 7, 8, 6, 0, 9], [2, 4, 1, 3, 5, 7, 9, 6, 0, 8], [2, 4, 1, 3, 5, 7, 8, 9, 0, 6], [2, 4, 1, 3, 6, 7, 5, 8, 0, 9], [2, 4, 1, 3, 6, 7, 5, 9, 0, 8], [2, 4, 1, 3, 6, 8, 5, 7, 0, 9], [2, 4, 1, 3, 7, 5, 9, 6, 0, 8], [2, 4, 1, 3, 6, 9, 5, 8, 0, 7], [2, 4, 1, 3, 6, 9, 7, 5, 0, 8], [2, 4, 1, 3, 6, 8, 9, 5, 0, 7], [2, 4, 1, 3, 7, 8, 6, 9, 0, 5], [2, 4, 1, 6, 8, 5, 0, 7, 3, 9], [2, 4, 1, 3, 6, 7, 5, 8, 9, 0], [2, 4, 1, 3, 6, 8, 5, 7, 9, 0], [2, 4, 1, 3, 6, 8, 5, 9, 7, 0], [2, 4, 1, 3, 6, 7, 8, 9, 5, 0], [2, 4, 1, 3, 7, 8, 9, 5, 6, 0], [2, 4, 1, 5, 6, 7, 3, 0, 8, 9], [2, 4, 1, 5, 6, 8, 3, 0, 7, 9], [2, 4, 1, 5, 6, 8, 3, 0, 9, 7], [2, 4, 1, 5, 6, 9, 3, 0, 7, 8], [2, 4, 1, 5, 8, 6, 3, 0, 7, 9], [2, 4, 1, 5, 8, 6, 3, 0, 9, 7], [2, 4, 1, 5, 7, 8, 3, 0, 6, 9], [2, 4, 1, 5, 3, 6, 7, 8, 9, 0], [2, 4, 1, 5, 3, 6, 8, 9, 7, 0], [2, 4, 1, 5, 3, 7, 8, 6, 9, 0], [2, 4, 1, 5, 3, 7, 9, 6, 8, 0], [2, 4, 1, 5, 6, 7, 8, 0, 3, 9], [2, 4, 1, 5, 6, 7, 9, 0, 3, 8], [2, 4, 1, 5, 6, 9, 7, 0, 3, 8], [2, 4, 1, 5, 6, 8, 9, 0, 3, 7], [2, 4, 1, 5, 6, 9, 7, 0, 8, 3], [2, 4, 1, 5, 7, 8, 9, 0, 6, 3], [2, 4, 1, 6, 8, 5, 7, 0, 3, 9], [2, 4, 1, 6, 7, 5, 8, 0, 9, 3], [2, 4, 1, 6, 7, 5, 9, 0, 8, 3], [2, 4, 1, 6, 9, 5, 8, 0, 3, 7], [2, 4, 1, 6, 9, 5, 8, 0, 7, 3], [2, 4, 1, 5, 7, 8, 6, 3, 9, 0], [2, 4, 1, 5, 6, 7, 8, 9, 3, 0], [2, 4, 1, 5, 6, 8, 9, 7, 3, 0], [2, 5, 1, 6, 7, 3, 4, 0, 8, 9], [2, 5, 1, 4, 6, 7, 3, 8, 0, 9], [2, 5, 1, 4, 6, 7, 3, 9, 0, 8], [2, 5, 1, 4, 6, 8, 3, 7, 0, 9], [2, 5, 1, 4, 6, 3, 7, 8, 9, 0], [2, 5, 1, 4, 6, 3, 8, 9, 7, 0], [2, 5, 1, 4, 8, 6, 3, 7, 0, 9], [2, 5, 1, 4, 7, 3, 6, 8, 9, 0], [2, 5, 1, 4, 7, 3, 8, 6, 9, 0], [2, 5, 1, 4, 7, 3, 9, 6, 8, 0], [2, 5, 1, 4, 8, 3, 7, 9, 6, 0], [2, 5, 1, 4, 7, 8, 6, 3, 0, 9], [2, 5, 1, 4, 7, 9, 6, 3, 0, 8], [2, 5, 1, 4, 8, 6, 9, 3, 0, 7], [2, 5, 1, 4, 9, 6, 8, 3, 0, 7], [2, 5, 1, 4, 6, 8, 9, 7, 0, 3], [2, 5, 1, 4, 7, 8, 6, 3, 9, 0], [2, 5, 1, 4, 6, 7, 8, 9, 3, 0], [2, 5, 1, 4, 6, 8, 9, 7, 3, 0], [2, 5, 1, 6, 7, 8, 4, 9, 0, 3], [2, 5, 1, 6, 7, 9, 4, 8, 0, 3], [2, 6, 1, 5, 7, 8, 9, 3, 4, 0]]
    (by decide +kernel)

theorem surj10_3_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 8 6,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([3, 5] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [3, 5] _ [[2, 3, 4, 5, 6, 0, 1, 7, 8, 9], [2, 3, 4, 5, 6, 0, 1, 8, 9, 7], [2, 3, 4, 5, 1, 6, 7, 0, 8, 9], [2, 3, 4, 5, 1, 6, 8, 0, 7, 9], [2, 3, 4, 5, 1, 6, 8, 0, 9, 7], [2, 3, 4, 5, 1, 8, 6, 0, 7, 9], [2, 3, 4, 5, 1, 8, 6, 0, 9, 7], [2, 3, 4, 5, 1, 7, 8, 0, 9, 6], [2, 3, 4, 5, 1, 8, 9, 0, 6, 7], [2, 3, 4, 6, 1, 5, 7, 0, 8, 9], [2, 3, 4, 6, 1, 5, 8, 0, 7, 9], [2, 3, 4, 6, 1, 5, 8, 0, 9, 7], [2, 3, 4, 6, 1, 7, 5, 0, 8, 9], [2, 3, 4, 6, 1, 8, 5, 0, 7, 9], [2, 3, 4, 6, 1, 8, 5, 0, 9, 7], [2, 3, 4, 6, 1, 9, 5, 0, 7, 8], [2, 3, 4, 6, 1, 7, 8, 0, 5, 9], [2, 3, 4, 6, 1, 7, 9, 0, 5, 8], [2, 3, 4, 6, 1, 7, 9, 0, 8, 5], [2, 3, 4, 8, 1, 5, 6, 0, 7, 9], [2, 3, 4, 8, 1, 5, 6, 0, 9, 7], [2, 3, 4, 7, 1, 6, 8, 0, 5, 9], [2, 3, 4, 7, 1, 6, 9, 0, 5, 8], [2, 3, 4, 7, 1, 6, 9, 0, 8, 5], [2, 3, 4, 7, 1, 8, 6, 0, 9, 5], [2, 3, 4, 7, 8, 0, 1, 9, 5, 6], [2, 3, 4, 8, 1, 9, 6, 0, 5, 7], [2, 3, 4, 7, 5, 0, 6, 1, 8, 9], [2, 3, 4, 5, 6, 0, 7, 8, 1, 9], [2, 3, 4, 5, 6, 0, 7, 9, 1, 8], [2, 3, 4, 5, 6, 0, 9, 7, 1, 8], [2, 3, 4, 5, 7, 0, 6, 8, 1, 9], [2, 3, 4, 5, 7, 0, 6, 9, 1, 8], [2, 3, 4, 5, 7, 0, 8, 6, 1, 9], [2, 3, 4, 5, 1, 6, 7, 8, 9, 0], [2, 3, 4, 5, 1, 6, 8, 9, 7, 0], [2, 3, 4, 5, 1, 7, 8, 6, 9, 0], [2, 3, 4, 5, 1, 7, 9, 6, 8, 0], [2, 3, 4, 7, 1, 6, 8, 5, 0, 9], [2, 3, 4, 5, 7, 0, 6, 8, 9, 1], [2, 3, 4, 5, 7, 0, 8, 6, 9, 1], [2, 3, 4, 5, 7, 0, 9, 6, 8, 1], [2, 3, 4, 5, 8, 0, 7, 9, 6, 1], [2, 3, 4, 8, 1, 7, 9, 6, 0, 5], [2, 3, 4, 7, 8, 0, 5, 6, 1, 9], [2, 3, 4, 6, 7, 0, 8, 5, 9, 1], [2, 3, 4, 6, 7, 0, 9, 5, 8, 1], [2, 3, 4, 6, 7, 0, 8, 9, 5, 1], [2, 3, 4, 6, 8, 0, 9, 7, 5, 1], [2, 3, 5, 6, 7, 0, 4, 1, 8, 9], [2, 3, 5, 6, 1, 7, 4, 8, 0, 9], [2, 3, 5, 6, 1, 7, 4, 9, 0, 8], [2, 3, 5, 6, 1, 8, 4, 7, 0, 9], [2, 3, 5, 6, 4, 0, 7, 8, 9, 1], [2, 3, 5, 6, 1, 9, 4, 8, 0, 7], [2, 3, 5, 6, 1, 7, 8, 4, 0, 9], [2, 3, 5, 6, 1, 7, 9, 4, 0, 8], [2, 3, 5, 6, 1, 9, 7, 4, 0, 8], [2, 3, 5, 6, 1, 8, 9, 4, 0, 7], [2, 3, 5, 6, 1, 7, 8, 9, 0, 4], [2, 3, 5, 7, 1, 8, 6, 4, 0, 9], [2, 3, 5, 7, 1, 9, 6, 4, 0, 8], [2, 3, 5, 8, 1, 7, 4, 9, 0, 6], [2, 3, 5, 7, 1, 6, 8, 9, 0, 4], [2, 3, 5, 7, 1, 9, 6, 8, 0, 4], [2, 3, 5, 6, 8, 0, 7, 4, 9, 1], [2, 3, 5, 6, 7, 0, 8, 9, 4, 1], [2, 3, 5, 6, 9, 0, 8, 4, 7, 1], [2, 3, 6, 7, 1, 8, 5, 9, 4, 0], [2, 3, 6, 7, 1, 9, 5, 8, 4, 0], [2, 3, 4, 6, 7, 5, 1, 8, 0, 9], [2, 3, 4, 6, 7, 5, 1, 9, 0, 8], [2, 3, 4, 5, 6, 7, 8, 0, 1, 9], [2, 3, 4, 5, 6, 7, 1, 8, 9, 0], [2, 3, 4, 5, 6, 8, 1, 7, 9, 0], [2, 3, 4, 5, 6, 8, 1, 9, 7, 0], [2, 3, 4, 5, 7, 8, 6, 0, 1, 9], [2, 3, 4, 5, 7, 9, 6, 0, 1, 8], [2, 3, 4, 5, 8, 6, 1, 9, 7, 0], [2, 3, 4, 5, 7, 8, 1, 9, 6, 0], [2, 3, 4, 5, 8, 9, 1, 6, 7, 0], [2, 3, 4, 5, 7, 8, 6, 0, 9, 1], [2, 3, 4, 5, 7, 9, 6, 0, 8, 1], [2, 3, 4, 5, 7, 8, 9, 0, 6, 1], [2, 3, 4, 6, 9, 7, 5, 0, 8, 1], [2, 3, 4, 6, 8, 9, 5, 0, 7, 1], [2, 3, 4, 6, 7, 8, 9, 5, 0, 1], [2, 3, 5, 6, 8, 9, 7, 4, 0, 1]]
    (by decide +kernel)

theorem surj10_3_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 9 7,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([3, 6] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [3, 6] _ [[2, 4, 5, 6, 7, 1, 8, 3, 0, 9], [2, 4, 5, 6, 7, 1, 9, 3, 0, 8], [2, 4, 5, 6, 8, 1, 7, 3, 0, 9], [2, 4, 5, 3, 6, 7, 8, 1, 9, 0], [2, 4, 5, 3, 6, 7, 9, 1, 8, 0], [2, 4, 5, 3, 6, 9, 7, 1, 8, 0], [2, 4, 5, 3, 7, 8, 6, 1, 9, 0], [2, 4, 5, 3, 7, 9, 6, 1, 8, 0], [2, 4, 5, 3, 7, 8, 9, 1, 6, 0], [2, 4, 5, 3, 7, 8, 6, 9, 0, 1], [2, 4, 5, 3, 7, 9, 6, 8, 0, 1], [2, 4, 5, 6, 9, 7, 0, 8, 3, 1], [2, 4, 6, 7, 9, 1, 8, 5, 3, 0]]
    (by decide +kernel)

theorem surj10_4_5 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 9 6,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([4, 5] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [4, 5] _ [[3, 4, 5, 6, 0, 1, 2, 7, 8, 9], [3, 4, 5, 6, 0, 1, 2, 8, 9, 7], [3, 4, 2, 5, 6, 1, 7, 0, 8, 9], [3, 4, 2, 5, 6, 1, 8, 0, 7, 9], [3, 4, 2, 5, 6, 1, 8, 0, 9, 7], [3, 4, 2, 5, 7, 1, 6, 0, 8, 9], [3, 4, 5, 1, 2, 6, 7, 8, 0, 9], [3, 4, 5, 1, 2, 6, 7, 9, 0, 8], [3, 4, 2, 5, 7, 1, 8, 0, 9, 6], [3, 4, 2, 5, 8, 1, 7, 0, 6, 9], [3, 4, 2, 5, 8, 1, 7, 0, 9, 6], [3, 4, 2, 5, 8, 1, 9, 0, 6, 7], [3, 4, 2, 7, 5, 1, 6, 0, 8, 9], [3, 4, 5, 1, 6, 8, 0, 2, 7, 9], [3, 4, 5, 1, 6, 8, 0, 2, 9, 7], [3, 4, 2, 7, 5, 1, 8, 0, 9, 6], [3, 4, 2, 6, 8, 1, 5, 0, 7, 9], [3, 4, 2, 6, 8, 1, 5, 0, 9, 7], [3, 4, 2, 6, 7, 1, 8, 0, 5, 9], [3, 4, 2, 6, 7, 1, 9, 0, 5, 8], [3, 4, 2, 6, 7, 1, 9, 0, 8, 5], [3, 4, 2, 6, 8, 1, 7, 0, 9, 5], [3, 4, 2, 6, 8, 1, 9, 0, 5, 7], [3, 4, 2, 7, 8, 1, 5, 0, 6, 9], [3, 4, 2, 7, 8, 1, 5, 0, 9, 6], [3, 4, 2, 7, 9, 1, 5, 0, 6, 8], [3, 4, 2, 7, 9, 1, 5, 0, 8, 6], [3, 4, 2, 7, 9, 1, 6, 0, 8, 5], [3, 4, 2, 8, 9, 1, 6, 0, 7, 5], [3, 4, 2, 6, 7, 5, 0, 1, 8, 9], [3, 4, 2, 5, 6, 7, 0, 8, 1, 9], [3, 4, 2, 5, 6, 7, 0, 9, 1, 8], [3, 4, 2, 5, 6, 8, 0, 7, 1, 9], [3, 4, 2, 5, 6, 1, 7, 8, 9, 0], [3, 4, 2, 5, 6, 1, 8, 9, 7, 0], [3, 4, 2, 5, 8, 6, 0, 7, 1, 9], [3, 4, 2, 5, 7, 1, 6, 8, 9, 0], [3, 4, 2, 5, 7, 1, 8, 6, 9, 0], [3, 4, 2, 5, 7, 1, 9, 6, 8, 0], [3, 4, 2, 5, 8, 1, 7, 9, 6, 0], [3, 4, 2, 7, 8, 1, 5, 6, 0, 9], [3, 4, 2, 5, 8, 6, 0, 7, 9, 1], [3, 4, 2, 5, 8, 6, 0, 9, 7, 1], [3, 4, 2, 5, 7, 8, 0, 9, 6, 1], [3, 4, 2, 5, 8, 9, 0, 6, 7, 1], [3, 4, 2, 6, 7, 8, 0, 5, 9, 1], [3, 4, 2, 6, 7, 9, 0, 5, 8, 1], [3, 4, 2, 6, 7, 9, 0, 8, 5, 1], [3, 4, 2, 6, 7, 5, 1, 8, 0, 9], [3, 4, 2, 6, 7, 5, 1, 9, 0, 8], [3, 4, 2, 5, 6, 7, 8, 0, 1, 9], [3, 4, 2, 5, 6, 7, 1, 8, 9, 0], [3, 4, 2, 5, 6, 8, 1, 7, 9, 0], [3, 4, 2, 5, 6, 8, 1, 9, 7, 0], [3, 4, 2, 5, 7, 8, 6, 0, 1, 9], [3, 4, 2, 5, 7, 9, 6, 0, 1, 8], [3, 4, 2, 5, 8, 6, 1, 9, 7, 0], [3, 4, 2, 5, 7, 8, 1, 9, 6, 0], [3, 4, 2, 5, 8, 9, 1, 6, 7, 0], [3, 4, 2, 5, 7, 8, 6, 0, 9, 1], [3, 4, 2, 5, 7, 9, 6, 0, 8, 1], [3, 4, 2, 5, 7, 8, 9, 0, 6, 1], [3, 4, 2, 6, 9, 7, 5, 0, 8, 1], [3, 4, 2, 6, 8, 9, 5, 0, 7, 1], [3, 4, 2, 6, 7, 8, 9, 5, 0, 1], [3, 5, 2, 7, 4, 6, 8, 0, 1, 9], [3, 5, 2, 7, 4, 6, 1, 8, 9, 0], [3, 5, 2, 7, 4, 8, 6, 0, 1, 9], [3, 5, 2, 4, 6, 7, 8, 1, 9, 0], [3, 5, 2, 4, 6, 7, 9, 1, 8, 0], [3, 5, 2, 4, 6, 9, 7, 1, 8, 0], [3, 5, 2, 4, 7, 8, 6, 1, 9, 0], [3, 5, 2, 4, 7, 9, 6, 1, 8, 0], [3, 5, 2, 4, 7, 8, 9, 1, 6, 0], [3, 5, 2, 4, 7, 8, 6, 9, 0, 1], [3, 5, 2, 4, 7, 9, 6, 8, 0, 1], [3, 5, 2, 6, 7, 8, 9, 0, 4, 1], [3, 5, 2, 6, 8, 9, 7, 4, 0, 1]]
    (by decide +kernel)

theorem surj10_4_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 10 7,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([4, 6] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [4, 6] _ [[3, 4, 5, 6, 7, 8, 0, 1, 2, 9], [3, 4, 5, 6, 7, 9, 0, 1, 2, 8], [3, 4, 5, 7, 2, 6, 9, 1, 8, 0], [3, 4, 5, 6, 9, 7, 0, 1, 2, 8], [3, 4, 5, 6, 2, 7, 8, 9, 0, 1], [3, 4, 5, 6, 2, 8, 9, 7, 0, 1], [3, 4, 5, 6, 8, 1, 7, 9, 0, 2], [3, 4, 5, 6, 8, 1, 9, 7, 0, 2], [3, 4, 5, 7, 8, 1, 9, 6, 0, 2], [3, 4, 5, 7, 8, 9, 0, 6, 1, 2]]
    (by decide +kernel)

theorem surj10_5_6 : ∀ T ∈ (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) 8 2 11 7,
    ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([5, 6] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup) :=
  chunk 10 [5, 6] _ [[4, 5, 3, 7, 8, 6, 1, 2, 0, 9], [4, 5, 3, 6, 7, 8, 2, 0, 9, 1], [4, 5, 3, 6, 7, 2, 8, 9, 0, 1], [4, 5, 3, 6, 8, 2, 7, 9, 0, 1], [4, 5, 3, 6, 8, 2, 9, 7, 0, 1], [4, 5, 3, 6, 9, 7, 1, 8, 0, 2], [4, 5, 3, 7, 8, 9, 1, 6, 0, 2]]
    (by decide +kernel)

theorem surj10 : ∀ x ∈ OMA.S_binary_xrays_of_permutations_score_sequences.latticePoints 10, ∃ w : Equiv.Perm (Fin 10),
    OMA.S_binary_xrays_of_permutations_score_sequences.IsBinaryXray w ∧ OMA.S_binary_xrays_of_permutations_score_sequences.IsIncreasingRearrangement x (OMA.S_binary_xrays_of_permutations_score_sequences.shiftedSeq w) :=
  surj_of_check 10 (by norm_num) (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 9 0 0 0 (by
      intro v hv hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by simp only [List.mem_range'_1] at hv; omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([1] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 8 1 1 2 (by
          intro v hv hc
          have hv' : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hc (by decide)
          · exact surj10_1_3
          · exact surj10_1_4
          · exact surj10_1_5
          · exact surj10_1_6
          · exact surj10_1_7)
      · exact descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([2] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 8 1 2 3 (by
          intro v hv hc
          have hv' : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl | rfl
          · exact surj10_2_3
          · exact surj10_2_4
          · exact surj10_2_5
          · exact surj10_2_6)
      · exact descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([3] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 8 1 3 4 (by
          intro v hv hc
          have hv' : v = 4 ∨ v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl | rfl
          · exact surj10_3_4
          · exact surj10_3_5
          · exact surj10_3_6)
      · exact descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([4] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 8 1 4 5 (by
          intro v hv hc
          have hv' : v = 5 ∨ v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl | rfl
          · exact surj10_4_5
          · exact surj10_4_6)
      · exact descend 10 (fun r => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ)) (fun _ s _ => if s = 10 * 10 then [[]] else []) (fun r ih k s lo => (List.range' lo ((2 * (10 * 10 - s) - r * (r + 1)) / (2 * (r + 1)) + 1 - lo)).flatMap (fun v => if (k + 1) * (k + 1) ≤ s + v then (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r) (fun _ _ _ _ => rfl) (fun T => ∃ w : List ℕ, (w.length = 10 ∧ (∀ a ∈ w, a < 10) ∧ w.Nodup ∧ (∀ j : Fin 10, w.getD j 0 + 1 + j ∈ ([5] ++ T)) ∧ (List.ofFn fun j : Fin 10 => w.getD j 0 + 1 + j).Nodup)) 8 1 5 6 (by
          intro v hv hc
          have hv' : v = 6 := by simp only [List.mem_range'_1] at hv; omega
          rcases hv' with rfl
          · exact surj10_5_6)))

theorem main : H1 → H2 → OMA.R_binary_xrays_of_permutations_score_sequences_R1.H1 := by
  intro h1 h2 n h5 h12 x hx
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact surj5 x hx
  · exact surj6 x hx
  · exact surj7 x hx
  · exact surj8 x hx
  · exact surj9 x hx
  · exact surj10 x hx
  · exact h1 x hx
  · exact h2 x hx

end OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1
