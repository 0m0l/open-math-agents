import OMAReductions.R_oeis_a379399_R1

/-!
# Step `oeis-a379399.R1.H1`

We certify `ways 455 = 4` by showing that the partitions of `455` into at most `9` positive cubes
are precisely the four partitions:
* `343 + 64 + 6·8`
* `343 + 4·27 + 4·1`
* `3·125 + 64 + 2·8`
* `125 + 5·64 + 8 + 2·1`
-/

namespace A379399R1H1Proof

open OMA.S_oeis_a379399

private def mkPart (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 455) :
    (455 : ℕ).Partition where
  parts := l
  parts_pos hi := hpos _ (Multiset.mem_coe.mp hi)
  parts_sum := by simpa using hsum

private def p1 : (455 : ℕ).Partition :=
  mkPart [343, 64, 8, 8, 8, 8, 8, 8] (by decide) (by decide)

private def p2 : (455 : ℕ).Partition :=
  mkPart [343, 27, 27, 27, 27, 1, 1, 1, 1] (by decide) (by decide)

private def p3 : (455 : ℕ).Partition :=
  mkPart [125, 125, 125, 64, 8, 8] (by decide) (by decide)

private def p4 : (455 : ℕ).Partition :=
  mkPart [125, 64, 64, 64, 64, 64, 8, 1, 1] (by decide) (by decide)

private def Good (π : (455 : ℕ).Partition) : Prop :=
  π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3

private lemma isCube_mem {x : ℕ} (hpos : 0 < x) (hle : x ≤ 455) (hc : ∃ k : ℕ, x = k ^ 3) :
    x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ) := by
  obtain ⟨k, rfl⟩ := hc
  have hk8 : k < 8 := by
    by_contra hge
    have h8 : 8 ≤ k := Nat.le_of_not_lt hge
    have h512 : 512 ≤ k ^ 3 := Nat.pow_le_pow_left h8 3
    omega
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hpos
    · omega
  interval_cases k <;> decide

private lemma multiset_decomp {s : Multiset ℕ}
    (hsupp : ∀ x ∈ s, x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ)) :
    s.card = s.count 1 + s.count 8 + s.count 27 + s.count 64 +
        s.count 125 + s.count 216 + s.count 343 ∧
      s.sum = 1 * s.count 1 + 8 * s.count 8 + 27 * s.count 27 + 64 * s.count 64 +
        125 * s.count 125 + 216 * s.count 216 + 343 * s.count 343 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ) :=
      hsupp a (Multiset.mem_cons_self a s)
    obtain ⟨hc, hs⟩ := ih (fun x hx => hsupp x (Multiset.mem_cons_of_mem hx))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons, hc, hs];
       norm_num; omega)

set_option maxRecDepth 65536 in
private lemma classify_counts :
    ∀ (c7 : Fin 2) (c6 : Fin 3) (c5 : Fin 4) (c4 : Fin 8) (c3 c2 : Fin 10),
      let rem := 455 - (343 * c7.val + 216 * c6.val + 125 * c5.val +
        64 * c4.val + 27 * c3.val + 8 * c2.val)
      343 * c7.val + 216 * c6.val + 125 * c5.val +
          64 * c4.val + 27 * c3.val + 8 * c2.val + rem = 455 →
        c7.val + c6.val + c5.val + c4.val + c3.val + c2.val + rem ≤ 9 →
        (rem, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val) ∈
          ([(0, 6, 0, 1, 0, 0, 1),
            (4, 0, 4, 0, 0, 0, 1),
            (0, 2, 0, 1, 3, 0, 0),
            (2, 1, 0, 5, 1, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  decide

private lemma eq_of_counts {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ))
    (ht : ∀ x ∈ t, x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ))
    (h1 : s.count 1 = t.count 1) (h8 : s.count 8 = t.count 8)
    (h27 : s.count 27 = t.count 27) (h64 : s.count 64 = t.count 64)
    (h125 : s.count 125 = t.count 125) (h216 : s.count 216 = t.count 216)
    (h343 : s.count 343 = t.count 343) : s = t := by
  ext x
  by_cases hx : x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h8
    · exact h27
    · exact h64
    · exact h125
    · exact h216
    · exact h343
  · rw [Multiset.count_eq_zero.mpr (fun hm => hx (hs x hm)),
        Multiset.count_eq_zero.mpr (fun hm => hx (ht x hm))]

private lemma good_iff (π : (455 : ℕ).Partition) :
    Good π ↔ π ∈ ({p1, p2, p3, p4} : Finset (455 : ℕ).Partition) := by
  constructor
  · rintro ⟨hcard, hcubes⟩
    have hsupp : ∀ x ∈ π.parts, x ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ) :=
      fun x hx => isCube_mem (π.parts_pos hx) (Nat.Partition.le_of_mem_parts hx) (hcubes x hx)
    obtain ⟨hc, hs⟩ := multiset_decomp hsupp
    rw [π.parts_sum] at hs
    have hm := classify_counts
      ⟨π.parts.count 343, by omega⟩
      ⟨π.parts.count 216, by omega⟩
      ⟨π.parts.count 125, by omega⟩
      ⟨π.parts.count 64, by omega⟩
      ⟨π.parts.count 27, by omega⟩
      ⟨π.parts.count 8, by omega⟩
      (by dsimp only; omega)
      (by dsimp only; omega)
    dsimp only at hm
    have hrem : 455 - (343 * π.parts.count 343 + 216 * π.parts.count 216 +
        125 * π.parts.count 125 + 64 * π.parts.count 64 +
        27 * π.parts.count 27 + 8 * π.parts.count 8) = π.parts.count 1 := by omega
    rw [hrem] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with ⟨e1, e2, e3, e4, e5, e6, e7⟩ | ⟨e1, e2, e3, e4, e5, e6, e7⟩ |
        ⟨e1, e2, e3, e4, e5, e6, e7⟩ | ⟨e1, e2, e3, e4, e5, e6, e7⟩
    · left; ext1
      exact eq_of_counts hsupp (by unfold p1 mkPart; decide)
        (by rw [e1]; unfold p1 mkPart; decide) (by rw [e2]; unfold p1 mkPart; decide)
        (by rw [e3]; unfold p1 mkPart; decide) (by rw [e4]; unfold p1 mkPart; decide)
        (by rw [e5]; unfold p1 mkPart; decide) (by rw [e6]; unfold p1 mkPart; decide)
        (by rw [e7]; unfold p1 mkPart; decide)
    · right; left; ext1
      exact eq_of_counts hsupp (by unfold p2 mkPart; decide)
        (by rw [e1]; unfold p2 mkPart; decide) (by rw [e2]; unfold p2 mkPart; decide)
        (by rw [e3]; unfold p2 mkPart; decide) (by rw [e4]; unfold p2 mkPart; decide)
        (by rw [e5]; unfold p2 mkPart; decide) (by rw [e6]; unfold p2 mkPart; decide)
        (by rw [e7]; unfold p2 mkPart; decide)
    · right; right; left; ext1
      exact eq_of_counts hsupp (by unfold p3 mkPart; decide)
        (by rw [e1]; unfold p3 mkPart; decide) (by rw [e2]; unfold p3 mkPart; decide)
        (by rw [e3]; unfold p3 mkPart; decide) (by rw [e4]; unfold p3 mkPart; decide)
        (by rw [e5]; unfold p3 mkPart; decide) (by rw [e6]; unfold p3 mkPart; decide)
        (by rw [e7]; unfold p3 mkPart; decide)
    · right; right; right; ext1
      exact eq_of_counts hsupp (by unfold p4 mkPart; decide)
        (by rw [e1]; unfold p4 mkPart; decide) (by rw [e2]; unfold p4 mkPart; decide)
        (by rw [e3]; unfold p4 mkPart; decide) (by rw [e4]; unfold p4 mkPart; decide)
        (by rw [e5]; unfold p4 mkPart; decide) (by rw [e6]; unfold p4 mkPart; decide)
        (by rw [e7]; unfold p4 mkPart; decide)
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hcube_list : ∀ x ∈ ([343, 64, 27, 125, 8, 1] : List ℕ), ∃ k : ℕ, x = k ^ 3 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨7, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    rcases hm with rfl | rfl | rfl | rfl
    · refine ⟨by unfold p1 mkPart; decide, fun x hx => hcube_list x ?_⟩
      change x ∈ ([343, 64, 8, 8, 8, 8, 8, 8] : List ℕ) at hx
      revert x hx; decide
    · refine ⟨by unfold p2 mkPart; decide, fun x hx => hcube_list x ?_⟩
      change x ∈ ([343, 27, 27, 27, 27, 1, 1, 1, 1] : List ℕ) at hx
      revert x hx; decide
    · refine ⟨by unfold p3 mkPart; decide, fun x hx => hcube_list x ?_⟩
      change x ∈ ([125, 125, 125, 64, 8, 8] : List ℕ) at hx
      revert x hx; decide
    · refine ⟨by unfold p4 mkPart; decide, fun x hx => hcube_list x ?_⟩
      change x ∈ ([125, 64, 64, 64, 64, 64, 8, 1, 1] : List ℕ) at hx
      revert x hx; decide

end A379399R1H1Proof

theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  change OMA.S_oeis_a379399.ways 455 = 4
  unfold OMA.S_oeis_a379399.ways
  have hset :
      {π : (455 : ℕ).Partition | π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3} =
      (({A379399R1H1Proof.p1, A379399R1H1Proof.p2,
         A379399R1H1Proof.p3, A379399R1H1Proof.p4} : Finset (455 : ℕ).Partition) :
        Set (455 : ℕ).Partition) := by
    ext π
    exact A379399R1H1Proof.good_iff π
  rw [hset, Set.ncard_coe_finset]
  unfold A379399R1H1Proof.p1 A379399R1H1Proof.p2 A379399R1H1Proof.p3 A379399R1H1Proof.p4
    A379399R1H1Proof.mkPart
  decide
