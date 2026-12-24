import OMAReductions.R_oeis_a164338_R2

-- Reduction oeis-a164338.R2.H2.R3 of step oeis-a164338.R2.H2
-- Credit: @Cameron-Lyons (Codex)

/-!
# A logarithmic test for entry to Conway's creeper

For the RATS operation of OEIS A036839 and conjecture in A164338.
An aligned pair first preserves decimal length and then gains one digit.
Under the local hypothesis H2, an orbit avoiding the creeper has at most
23 plus log base two of the final length many successive aligned pairs
once the starting length is at least 241. H1 asks for just one longer
stretch on any nonrepeating trajectory.

The potential is 4^a times L^b times w at length L. H2 is motivated by
the finite graph of mirrored digit blocks, keeping counts under 15 exactly
and larger counts by parity. The graph calculation is external. Neither
input to main is asserted here. The growth inequality and both explicit
creeper transitions are proved below.

For context see @PythonProgrammer77 on maximal growth (note 1524479)
and @lemonsarebosses-alt on the creeper and block transitions (2488898).
-/

namespace OMA.R_oeis_a164338_R2_H2_R3

open OMA.S_oeis_a164338

/-- A nonrepeating orbit must admit a sufficiently long block alternating
between retaining the current length and gaining a digit. The required
block length grows only logarithmically in its terminal digit count. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Function.Injective (fun j : ℕ => (rats^[j]) n) →
    ∃ s k : ℕ,
      let f := fun j : ℕ => (Nat.digits 10 ((rats^[s + j]) n)).length
      241 ≤ f 0 ∧ 4^23 * f (2 * k)^2 < 4^k ∧
      ∀ i : ℕ, i < k → f (2 * i + 1) = f (2 * i) ∧ f (2 * i + 2) = f (2 * i) + 1

/-- Local certificate on two consecutive applications of RATS.
A label consists of two bounded levels a, b and a positive weight w.
An automaton may give more than one label to the same number.
The exceptional shape is specified directly by its digits. -/
def H2 : Prop :=
  ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ y, 241 ≤ (Nat.digits 10 y).length → ∃ a b w, R y a b w) ∧
    (∀ y a b w, R y a b w → a ≤ 23 ∧ b ≤ 2 ∧ 1 ≤ w ∧
      w ≤ (Nat.digits 10 y).length ∧ (b = 2 → w = 1)) ∧
    ∀ y a b w, R y a b w → 241 ≤ (Nat.digits 10 y).length →
      (Nat.digits 10 (rats y)).length = (Nat.digits 10 y).length →
      (Nat.digits 10 (rats (rats y))).length = (Nat.digits 10 y).length + 1 →
      (∃ m : ℕ, y = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) ∨
      ∃ A B W, R (rats (rats y)) A B W ∧
        ((a < A ∧ (b < B ∨ (b ≤ B ∧ w = 1))) ∨
          (a ≤ A ∧ b ≤ B ∧ 4 * w ≤ W))

lemma digits_middle (a z : List ℕ) (m d : ℕ)
    (ha : ∀ i ∈ a, i < 10) (hz : ∀ i ∈ z, i < 10)
    (hn : z ≠ []) (he : z.getLast hn ≠ 0) (hd : d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (a ++ List.replicate m d ++ z)) =
      a ++ List.replicate m d ++ z := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro i hi
    simp only [List.mem_append, List.mem_replicate] at hi
    rcases hi with (ha' | ⟨_, rfl⟩) | hz'
    · exact ha i ha'
    · exact hd
    · exact hz i hz'
  · intro h
    rw [List.getLast_append_of_ne_nil h hn]
    exact he

lemma repunit (m d : ℕ) :
    Nat.ofDigits 10 (List.replicate m d) =
      d * Nat.ofDigits 10 (List.replicate m 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih]
    ring

lemma ten_pow (m : ℕ) :
    10^m = 9 * Nat.ofDigits 10 (List.replicate m 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    ring

lemma add_sort (a b c : List ℕ)
    (ha : Nat.digits 10 (Nat.ofDigits 10 a) = a)
    (hb : Nat.digits 10 (Nat.ofDigits 10 b) = b)
    (s : Nat.ofDigits 10 a + Nat.ofDigits 10 a.reverse = Nat.ofDigits 10 b)
    (perm : b.Perm c) (ordered : c.Pairwise (· ≥ ·)) :
    rats (Nat.ofDigits 10 a) = Nat.ofDigits 10 c := by
  change Nat.ofDigits 10 ((Nat.digits 10 (Nat.ofDigits 10 a +
    Nat.ofDigits 10 (Nat.digits 10 (Nat.ofDigits 10 a)).reverse)).mergeSort
      (fun x y => decide (y ≤ x))) = _
  rw [ha, s, hb]
  apply congrArg (Nat.ofDigits 10)
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _) ordered
    ((List.mergeSort_perm _ _).trans perm)

lemma creeper_even (m : ℕ) :
    rats (Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) =
      Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5]) := by
  refine add_sort _ ([5, 6, 7, 7] ++ List.replicate m 6 ++ [7, 7, 6, 5]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

lemma creeper_odd (m : ℕ) :
    rats (Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5])) =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 1 + 2) 3 ++ [2, 1]) := by
  refine add_sort _ ([2, 3, 4, 4] ++ List.replicate m 3 ++ [4, 4, 3, 3, 1]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

lemma creeper_term (m : ℕ) :
    (rats^[2 * m]) 12334444 =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, add_comm (2 * m), Function.iterate_add_apply, ih]
    change rats (rats _) = _
    rw [creeper_even, creeper_odd]

lemma weight_bound {a b w L : ℕ}
    (ua : a ≤ 23) (ub : b ≤ 2) (hw : w ≤ L)
    (last : b = 2 → w = 1) (pos : 1 ≤ L) :
    4^a * L^b * w ≤ 4^23 * L^2 := by
  rw [mul_assoc]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ua)
  by_cases h : b = 2
  · rw [last h, h, mul_one]
  calc
    _ ≤ L^b * L := Nat.mul_le_mul_left _ hw
    _ = L^(b+1) := (pow_succ _ _).symm
    _ ≤ L^2 := Nat.pow_le_pow_right pos (by omega)

lemma weight_step {a b w A B W L : ℕ} (hw : w ≤ L) (hW : 1 ≤ W)
    (pos : 1 ≤ L)
    (step : (a < A ∧ (b < B ∨ (b ≤ B ∧ w = 1))) ∨
      (a ≤ A ∧ b ≤ B ∧ 4 * w ≤ W)) :
    4 * (4^a * L^b * w) ≤ 4^A * (L + 1)^B * W := by
  rcases step with ⟨ha, hb⟩ | ⟨ha, hb, grow⟩
  · have h : L^b * w ≤ L^B := by
      rcases hb with big | ⟨weak, rfl⟩
      · exact (Nat.mul_le_mul_left (L^b) hw).trans
          ((pow_succ L b).symm.le.trans (Nat.pow_le_pow_right pos big))
      · rw [mul_one]
        exact Nat.pow_le_pow_right pos weak
    calc
      _ = 4^(a + 1) * (L^b * w) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
          (h.trans (Nat.pow_le_pow_left (by omega) B))) hW
  · calc
      _ = 4^a * L^b * (4 * w) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
          ((Nat.pow_le_pow_right pos hb).trans (Nat.pow_le_pow_left (by omega) B))) grow

/-- With local labels, an aligned stretch avoiding the creeper has at most
23 plus the binary logarithm of the final length many pairs. -/
lemma block_bound (localCert : H2) (n s k : ℕ)
    (avoid : ¬ ∃ i j : ℕ, (rats^[i]) n = (rats^[j]) 12334444)
    (large : 241 ≤ (Nat.digits 10 ((rats^[s + 0]) n)).length)
    (pattern : ∀ i : ℕ, i < k →
      (Nat.digits 10 ((rats^[s + (2 * i + 1)]) n)).length =
        (Nat.digits 10 ((rats^[s + 2 * i]) n)).length ∧
      (Nat.digits 10 ((rats^[s + (2 * i + 2)]) n)).length =
        (Nat.digits 10 ((rats^[s + 2 * i]) n)).length + 1) :
    4^k ≤ 4^23 * (Nat.digits 10 ((rats^[s + 2 * k]) n)).length^2 := by
  obtain ⟨R, start, bound, step⟩ := localCert
  let x := fun i : ℕ => (rats^[s + 2 * i]) n
  let L := fun i : ℕ => (Nat.digits 10 (x i)).length
  have trace : ∀ i : ℕ, i ≤ k →
      241 ≤ L i ∧ ∃ a b w, R (x i) a b w ∧ 4^i ≤ 4^a * L i ^ b * w := by
    intro i hi
    induction i with
    | zero =>
      have h0 : 241 ≤ L 0 := large
      obtain ⟨a, b, w, t⟩ := start _ h0
      obtain ⟨_, _, hw, _, _⟩ := bound _ _ _ _ t
      refine ⟨h0, a, b, w, t, ?_⟩
      rw [pow_zero]
      have hp : 0 < L 0 := by omega
      exact Nat.succ_le_of_lt (by positivity)
    | succ i ih =>
      obtain ⟨hl, a, b, w, t, ih'⟩ := ih (by omega)
      have ⟨flat, gain⟩ := pattern i hi
      have first : (rats^[s + (2 * i + 1)]) n = rats (x i) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      have second : (rats^[s + (2 * i + 2)]) n = rats (rats (x i)) := by
        rw [show s + (2 * i + 2) = s + (2 * i + 1) + 1 by omega, Function.iterate_succ_apply', first]
      have next : x (i + 1) = rats (rats (x i)) := by
        dsimp only [x]
        rw [Nat.mul_succ]
        exact second
      rw [first] at flat
      rw [second] at gain
      have grow : L (i + 1) = L i + 1 := by
        unfold L
        rw [next]
        exact gain
      rcases step (x i) a b w t hl flat gain with ⟨m, e⟩ | ⟨A, B, W, u, r⟩
      · exact (avoid ⟨s + 2 * i, 2 * m, e.trans (creeper_term m).symm⟩).elim
      obtain ⟨_, _, _, small, _⟩ := bound _ _ _ _ t
      obtain ⟨_, _, pos, _, _⟩ := bound _ _ _ _ u
      refine ⟨by omega, A, B, W, next.symm ▸ u, ?_⟩
      rw [grow, pow_succ']
      exact (Nat.mul_le_mul_left 4 ih').trans
        (weight_step (L := L i) small pos (by omega) r)
  obtain ⟨hn, a, b, w, t, v⟩ := trace k le_rfl
  obtain ⟨ha, hb, _, hw, last⟩ := bound _ _ _ _ t
  exact v.trans (weight_bound (L := L k) ha hb hw last (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2.H2 := by
  intro stretches labels n hn
  change (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨
    (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)
  by_cases hit : ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444
  · exact Or.inr hit
  left
  by_contra noCycle
  have inj : Function.Injective (fun j : ℕ => (rats^[j]) n) := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · refine (noCycle ⟨i, j - i, by omega, ?_⟩).elim
      rw [show i + (j - i) = j by omega]
      exact e.symm
    · exact eq
    · refine (noCycle ⟨j, i - j, by omega, ?_⟩).elim
      rw [show j + (i - j) = i by omega]
      exact e
  obtain ⟨s, k, big, long, shape⟩ := stretches n hn inj
  exact (Nat.not_lt_of_le (block_bound labels n s k hit big shape)) long

end OMA.R_oeis_a164338_R2_H2_R3
