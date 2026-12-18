import OMAReductions.R_oeis_a296523_R1
import Mathlib

-- Reduction oeis-a296523.R1.H1.R1 of step oeis-a296523.R1.H1
-- Credit: @MBimrose

/-!
Split the residual step `R1.H1` at the threshold `768`.  The finite range
`n ≤ 768` is proved outright in this file by a self-contained certificate
(389 rows, kernel-checked); the remaining hypothesis `H2` is the open tail
`768 < n`, strictly weaker than `R1.H1`.
-/

namespace OMA.R_oeis_a296523_R1_H1_R1

open OMA.S_oeis_a296523

/-- Finite range: `R1.H1` for `n ≤ 768`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 ≠ 7 →
    n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
    (∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n) → n ≤ 768 → 2 ≤ a n

/-- Open range: `R1.H1` for `768 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 ≠ 7 →
    n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
    (∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n) → 768 < n → 2 ≤ a n

/-- The representation set for a fixed `n` is finite: all coordinates are bounded by `n`. -/
lemma repSet_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have hA : (Set.Iic n : Set ℕ).Finite := Set.finite_Iic n
  have hbox : ((Set.Iic n : Set ℕ) ×ˢ (Set.Iic n : Set ℕ) ×ˢ
      (Set.Iic n : Set ℕ) ×ˢ (Set.Iic n : Set ℕ)).Finite := by
    exact hA.prod (hA.prod (hA.prod hA))
  refine hbox.subset ?_
  intro t ht
  rcases t with ⟨x,y,z,w⟩
  simp only [Set.mem_ofPred_eq, P] at ht
  obtain ⟨hsum, hx, hzw, hq⟩ := ht
  have hxle : x ≤ n := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hyle : y ≤ n := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hzle : z ≤ n := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hwle : w ≤ n := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hxle, hyle, hzle, hwle⟩

/-- Two distinct representations force `2 ≤ a n`. -/
lemma two_representations_le (n : ℕ) {u v : ℕ × ℕ × ℕ × ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne : u ≠ v) : 2 ≤ a n := by
  let S : Set (ℕ × ℕ × ℕ × ℕ) := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hpairs : ({u, v} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆ S := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hu
    · exact hv
  have hcard : ({u, v} : Set (ℕ × ℕ × ℕ × ℕ)).ncard = 2 := Set.ncard_pair hne
  change 2 ≤ S.ncard
  rw [← hcard]
  exact Set.ncard_le_ncard hpairs (repSet_finite n)


/-- Boolean chain checker for a covering divisor list (read right-to-left). -/
private def coverOK : List ℕ → Bool
  | [] => true
  | d :: ds => coverOK ds && decide (d ≤ ds.sum + 1) && decide (d ∉ ds)

lemma covers_nil_top : ∀ k ≤ 0, ∃ s : Finset ℕ, s ⊆ ([] : List ℕ).toFinset ∧ (∑ x ∈ s, x) = k := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact ⟨∅, by simp, by simp⟩

lemma covers_cons_top {L : List ℕ} {d : ℕ}
    (hcov : ∀ k ≤ L.sum, ∃ s : Finset ℕ, s ⊆ L.toFinset ∧ (∑ x ∈ s, x) = k)
    (hd : d ≤ L.sum + 1) (hnd : d ∉ L) :
    ∀ k ≤ L.sum + d, ∃ s : Finset ℕ, s ⊆ (d :: L).toFinset ∧ (∑ x ∈ s, x) = k := by
  intro k hk
  by_cases hkc : k ≤ L.sum
  · obtain ⟨s, hs, hsum⟩ := hcov k hkc
    refine ⟨s, ?_, hsum⟩
    intro a ha
    have haL : a ∈ L := by simpa using hs ha
    simp [haL]
  · have hkd : k - d ≤ L.sum := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (k - d) hkd
    have hdnot : d ∉ s := by
      intro hds
      have hdL : d ∈ L := by simpa using hs hds
      exact hnd hdL
    refine ⟨insert d s, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · simp
      · have haL : a ∈ L := by simpa using hs ha
        simp [haL]
    · rw [Finset.sum_insert hdnot]; omega

lemma covers_of_ok : ∀ (L : List ℕ), coverOK L = true →
    ∀ k ≤ L.sum, ∃ s : Finset ℕ, s ⊆ L.toFinset ∧ (∑ x ∈ s, x) = k
  | [], _ => covers_nil_top
  | d :: ds, h => by
      dsimp only [coverOK] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hds, hle⟩, hnd⟩ := h
      have hcov := covers_of_ok ds hds
      have hstep := covers_cons_top hcov hle hnd
      simpa [List.sum_cons, Nat.add_comm] using hstep

lemma practical_of_covers_top {m c : ℕ} (hm : 0 < m)
    (hsigma : (∑ d ∈ Nat.divisors m, d) = c)
    (L : List ℕ)
    (hcov : ∀ k ≤ c, ∃ s : Finset ℕ, s ⊆ L.toFinset ∧ (∑ x ∈ s, x) = k)
    (hsub : ∀ a ∈ L, a ∈ Nat.divisors m) : Practical m := by
  refine ⟨hm, ?_⟩
  intro k hk
  rw [hsigma] at hk
  obtain ⟨s, hs, hsum⟩ := hcov k hk
  refine ⟨s, ?_, hsum⟩
  intro a ha
  have haL : a ∈ L := by simpa using hs ha
  exact hsub a haL

lemma practical_8 : Practical 8 := by
  refine practical_of_covers_top (m := 8) (c := 15) (by norm_num) (by decide)
    [8,4,2,1] ?_ ?_
  · exact covers_of_ok [8,4,2,1] (by decide)
  · decide

lemma practical_16 : Practical 16 := by
  refine practical_of_covers_top (m := 16) (c := 31) (by norm_num) (by decide)
    [16,8,4,2,1] ?_ ?_
  · exact covers_of_ok [16,8,4,2,1] (by decide)
  · decide

lemma practical_24 : Practical 24 := by
  refine practical_of_covers_top (m := 24) (c := 60) (by norm_num) (by decide)
    [24,12,8,6,4,3,2,1] ?_ ?_
  · exact covers_of_ok [24,12,8,6,4,3,2,1] (by decide)
  · decide

lemma practical_32 : Practical 32 := by
  refine practical_of_covers_top (m := 32) (c := 63) (by norm_num) (by decide)
    [32,16,8,4,2,1] ?_ ?_
  · exact covers_of_ok [32,16,8,4,2,1] (by decide)
  · decide

lemma practical_40 : Practical 40 := by
  refine practical_of_covers_top (m := 40) (c := 90) (by norm_num) (by decide)
    [40,20,10,8,5,4,2,1] ?_ ?_
  · exact covers_of_ok [40,20,10,8,5,4,2,1] (by decide)
  · decide

lemma practical_48 : Practical 48 := by
  refine practical_of_covers_top (m := 48) (c := 124) (by norm_num) (by decide)
    [48,24,16,12,8,6,4,3,2,1] ?_ ?_
  · exact covers_of_ok [48,24,16,12,8,6,4,3,2,1] (by decide)
  · decide

lemma practical_56 : Practical 56 := by
  refine practical_of_covers_top (m := 56) (c := 120) (by norm_num) (by decide)
    [56,28,14,8,7,4,2,1] ?_ ?_
  · exact covers_of_ok [56,28,14,8,7,4,2,1] (by decide)
  · decide

lemma practical_64 : Practical 64 := by
  refine practical_of_covers_top (m := 64) (c := 127) (by norm_num) (by decide)
    [64,32,16,8,4,2,1] ?_ ?_
  · exact covers_of_ok [64,32,16,8,4,2,1] (by decide)
  · decide

lemma practical_72 : Practical 72 := by
  refine practical_of_covers_top (m := 72) (c := 195) (by norm_num) (by decide)
    [72,36,24,18,12,9,8,6,4,3,2,1] ?_ ?_
  · exact covers_of_ok [72,36,24,18,12,9,8,6,4,3,2,1] (by decide)
  · decide

lemma practical_80 : Practical 80 := by
  refine practical_of_covers_top (m := 80) (c := 186) (by norm_num) (by decide)
    [80,40,20,16,10,8,5,4,2,1] ?_ ?_
  · exact covers_of_ok [80,40,20,16,10,8,5,4,2,1] (by decide)
  · decide

lemma practical_88 : Practical 88 := by
  refine practical_of_covers_top (m := 88) (c := 180) (by norm_num) (by decide)
    [88,44,22,11,8,4,2,1] ?_ ?_
  · exact covers_of_ok [88,44,22,11,8,4,2,1] (by decide)
  · decide

lemma practical_104 : Practical 104 := by
  refine practical_of_covers_top (m := 104) (c := 210) (by norm_num) (by decide)
    [104,52,26,13,8,4,2,1] ?_ ?_
  · exact covers_of_ok [104,52,26,13,8,4,2,1] (by decide)
  · decide

theorem H1_proof : H1 := by
  let baseFinset : Finset ℕ := {1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311}
  let sqOK : ℕ → Bool := fun n => (List.range 15).all (fun i => decide (¬ (i+2)^2 ∣ n))
  let domHead : ℕ → Bool := fun n => decide (0 < n ∧ ¬ 4 ∣ n ∧ n % 8 ≠ 7 ∧ n ∉ baseFinset)
  let domOK : ℕ → Bool := fun n => domHead n && sqOK n
  have sqOK_eq_true : ∀ n : ℕ, sqOK n = true ↔ ∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n := by
    intro n
    dsimp only [sqOK]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h s h2 h16
      have := h (s-2) (by omega)
      rwa [show s - 2 + 2 = s by omega] at this
    · intro h i hi
      exact h (i+2) (by omega) (by omega)
  have domOK_eq_true : ∀ n : ℕ, domOK n = true ↔ 0 < n ∧ ¬ 4 ∣ n ∧ n % 8 ≠ 7 ∧
      n ∉ baseFinset ∧ (∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n) := by
    intro n
    dsimp only [domOK, domHead]
    rw [Bool.and_eq_true, decide_eq_true_eq, sqOK_eq_true n]
    constructor
    · intro h; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
  let goodX : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,13]
  have mem_goodX_practical : ∀ x : ℕ, x ∈ goodX → Practical (8*x) := by
    intro x hx
    simp only [goodX, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact practical_8
    · exact practical_16
    · exact practical_24
    · exact practical_32
    · exact practical_40
    · exact practical_48
    · exact practical_56
    · exact practical_64
    · exact practical_72
    · exact practical_80
    · exact practical_88
    · exact practical_104
  let rowOK : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool := fun r =>
    match r with
    | (n,x1,z1,w1,x2,z2,w2) =>
        decide (x1 ∈ goodX ∧ x2 ∈ goodX ∧ 0 < x1 ∧ 0 < x2 ∧
          z1 ≤ w1 ∧ z2 ≤ w2 ∧
          x1^2 + z1^2 + w1^2 = n ∧ x2^2 + z2^2 + w2^2 = n ∧
          ((x1,0,z1,w1) : ℕ × ℕ × ℕ × ℕ) ≠ (x2,0,z2,w2))
  have rowProp_of_rowOK : ∀ {n x1 z1 w1 x2 z2 w2 : ℕ},
      rowOK (n,x1,z1,w1,x2,z2,w2) = true →
      x1 ∈ goodX ∧ x2 ∈ goodX ∧ 0 < x1 ∧ 0 < x2 ∧
      z1 ≤ w1 ∧ z2 ≤ w2 ∧
      x1^2 + z1^2 + w1^2 = n ∧ x2^2 + z2^2 + w2^2 = n ∧
      ((x1,0,z1,w1) : ℕ × ℕ × ℕ × ℕ) ≠ (x2,0,z2,w2) := by
    intro n x1 z1 w1 x2 z2 w2 h
    have h' : decide (x1 ∈ goodX ∧ x2 ∈ goodX ∧ 0 < x1 ∧ 0 < x2 ∧
        z1 ≤ w1 ∧ z2 ≤ w2 ∧
        x1^2 + z1^2 + w1^2 = n ∧ x2^2 + z2^2 + w2^2 = n ∧
        ((x1,0,z1,w1) : ℕ × ℕ × ℕ × ℕ) ≠ (x2,0,z2,w2)) = true := h
    exact of_decide_eq_true h'
  let mkP : ∀ {n x z w : ℕ}, x ∈ goodX → 0 < x → z ≤ w →
      x^2 + z^2 + w^2 = n → P n x 0 z w := by
    intro n x z w hxmem hx hzw hsum
    refine ⟨?_, hx, hzw, 8*x, mem_goodX_practical x hxmem, ?_⟩
    · rw [← hsum]; ring
    · ring
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (5,1,0,2,2,0,1),
    (6,1,1,2,2,1,1),
    (10,1,0,3,3,0,1),
    (11,1,1,3,3,1,1),
    (13,2,0,3,3,0,2),
    (14,1,2,3,2,1,3),
    (17,1,0,4,2,2,3),
    (19,1,3,3,3,1,3),
    (21,1,2,4,2,1,4),
    (22,2,3,3,3,2,3),
    (26,1,0,5,1,3,4),
    (29,2,0,5,2,3,4),
    (30,1,2,5,2,1,5),
    (33,1,4,4,2,2,5),
    (34,3,0,5,3,3,4),
    (35,1,3,5,3,1,5),
    (37,1,0,6,6,0,1),
    (38,1,1,6,2,3,5),
    (41,1,2,6,2,1,6),
    (42,1,4,5,4,1,5),
    (43,3,3,5,5,3,3),
    (46,1,3,6,3,1,6),
    (51,1,1,7,1,5,5),
    (53,1,4,6,2,0,7),
    (57,2,2,7,4,4,5),
    (58,3,0,7,7,0,3),
    (59,1,3,7,3,1,7),
    (61,3,4,6,4,3,6),
    (62,1,5,6,2,3,7),
    (65,1,0,8,2,5,6),
    (66,1,1,8,1,4,7),
    (67,3,3,7,7,3,3),
    (69,1,2,8,2,1,8),
    (70,3,5,6,5,3,6),
    (73,1,6,6,3,0,8),
    (74,1,3,8,3,1,8),
    (77,2,3,8,3,2,8),
    (78,2,5,7,5,2,7),
    (82,1,0,9,3,3,8),
    (83,1,1,9,3,5,7),
    (85,2,0,9,6,0,7),
    (86,1,2,9,1,6,7),
    (89,2,2,9,2,6,7),
    (91,1,3,9,3,1,9),
    (93,2,5,8,5,2,8),
    (94,2,3,9,3,2,9),
    (97,4,0,9,5,6,6),
    (101,1,0,10,1,6,8),
    (102,1,1,10,2,7,7),
    (105,1,2,10,2,1,10),
    (106,3,4,9,4,3,9),
    (107,1,5,9,3,7,7),
    (109,3,0,10,3,6,8),
    (110,1,3,10,2,5,9),
    (113,2,3,10,3,2,10),
    (114,1,7,8,4,7,7),
    (115,3,5,9,5,3,9),
    (118,1,6,9,3,3,10),
    (122,1,0,11,3,7,8),
    (123,1,1,11,5,7,7),
    (129,1,8,8,2,2,11),
    (130,3,0,11,7,0,9),
    (131,1,3,11,1,7,9),
    (133,4,6,9,6,4,9),
    (134,2,3,11,2,7,9),
    (137,1,6,10,3,8,8),
    (138,1,4,11,4,1,11),
    (139,3,3,11,3,7,9),
    (141,2,4,11,4,2,11),
    (142,5,6,9,6,5,9),
    (145,1,0,12,3,6,10),
    (146,1,1,12,1,8,9),
    (149,1,2,12,2,1,12),
    (154,1,3,12,3,1,12),
    (155,3,5,11,5,3,11),
    (157,2,3,12,3,2,12),
    (158,1,6,11,3,7,10),
    (161,1,4,12,2,6,11),
    (163,1,9,9,9,1,9),
    (165,1,8,10,4,7,10),
    (166,2,9,9,3,6,11),
    (170,1,0,13,1,5,12),
    (173,2,0,13,2,5,12),
    (174,1,2,13,2,1,13),
    (177,2,2,13,7,8,8),
    (178,3,0,13,3,5,12),
    (179,1,3,13,3,1,13),
    (181,1,6,12,6,1,12),
    (182,1,9,10,2,3,13),
    (185,2,9,10,4,0,13),
    (186,1,4,13,1,8,11),
    (187,3,3,13,5,9,9),
    (190,3,9,10,9,3,10),
    (193,6,6,11,7,0,12),
    (194,1,7,12,3,4,13),
    (195,1,5,13,5,1,13),
    (197,1,0,14,2,7,12),
    (201,1,2,14,1,10,10),
    (202,3,7,12,7,3,12),
    (203,1,9,11,3,5,13),
    (205,3,0,14,5,6,12),
    (206,1,3,14,1,6,13),
    (209,1,8,12,2,3,14),
    (210,4,5,13,5,4,13),
    (211,3,9,11,7,9,9),
    (213,1,4,14,4,1,14),
    (214,3,3,14,3,6,13),
    (217,3,8,12,6,9,10),
    (218,4,9,11,5,7,12),
    (219,1,7,13,5,5,13),
    (221,3,4,14,4,3,14),
    (222,1,5,14,1,10,11),
    (226,1,0,15,1,9,12),
    (227,1,1,15,3,7,13),
    (229,2,0,15,2,9,12),
    (230,1,2,15,2,1,15),
    (233,1,6,14,2,2,15),
    (235,1,3,15,3,1,15),
    (237,2,8,13,4,5,14),
    (238,2,3,15,3,2,15),
    (241,3,6,14,4,0,15),
    (246,1,7,14,2,11,11),
    (249,2,7,14,4,8,13),
    (251,1,5,15,1,9,13),
    (253,3,10,12,10,3,12),
    (254,2,5,15,2,9,13),
    (257,1,0,16,4,4,15),
    (258,1,1,16,4,11,11),
    (259,3,5,15,3,9,13),
    (262,1,6,15,6,1,15),
    (265,2,6,15,3,0,16),
    (266,1,3,16,1,11,12),
    (267,5,11,11,7,7,13),
    (269,2,3,16,2,11,12),
    (273,1,4,16,2,10,13),
    (274,3,3,16,3,11,12),
    (277,4,6,15,6,4,15),
    (278,1,9,14,2,7,15),
    (281,2,9,14,3,4,16),
    (282,1,5,16,5,1,16),
    (283,3,7,15,7,3,15),
    (285,2,5,16,4,10,13),
    (286,3,9,14,5,6,15),
    (289,1,12,12,8,0,15),
    (290,1,0,17,1,8,15),
    (291,1,1,17,1,11,13),
    (293,1,6,16,2,0,17),
    (298,3,0,17,3,8,15),
    (299,1,3,17,3,1,17),
    (301,3,6,16,6,3,16),
    (302,2,3,17,3,2,17),
    (305,3,10,14,4,0,17),
    (307,1,9,15,3,3,17),
    (309,2,4,17,2,7,16),
    (310,2,9,15,6,7,15),
    (313,5,12,12,6,9,14),
    (314,1,12,13,3,4,17),
    (317,2,12,13,5,6,16),
    (318,1,11,14,2,5,17),
    (321,1,8,16,2,11,14),
    (322,3,12,13,4,9,15),
    (323,3,5,17,5,3,17),
    (326,1,1,18,1,6,17),
    (329,1,2,18,2,1,18),
    (330,4,5,17,5,4,17),
    (331,5,9,15,9,5,15),
    (334,1,3,18,3,1,18),
    (337,2,3,18,3,2,18),
    (339,1,7,17,1,13,13),
    (341,1,4,18,1,12,14),
    (345,5,8,16,7,10,14),
    (346,3,9,16,9,3,16),
    (347,1,11,15,3,7,17),
    (349,3,4,18,3,12,14),
    (353,2,5,18,4,9,16),
    (354,1,8,17,4,7,17),
    (355,3,11,15,7,9,15),
    (357,1,10,16,2,8,17),
    (358,3,5,18,5,3,18),
    (361,1,6,18,6,1,18),
    (362,1,0,19,3,8,17),
    (365,2,0,19,3,10,16),
    (366,1,2,19,1,13,14),
    (370,1,12,15,3,0,19),
    (371,1,3,19,1,9,17),
    (373,2,12,15,6,9,16),
    (374,1,7,18,2,3,19),
    (377,2,7,18,4,0,19),
    (379,3,3,19,3,9,17),
    (381,2,4,19,2,11,16),
    (382,3,7,18,6,11,15),
    (385,4,12,15,5,6,18),
    (386,3,4,19,3,11,16),
    (389,1,8,18,4,7,18),
    (390,1,10,17,2,5,19),
    (393,1,14,14,2,10,17),
    (394,5,12,15,9,12,13),
    (395,1,13,15,3,5,19),
    (397,3,8,18,6,0,19),
    (398,1,6,19,2,13,15),
    (401,1,0,20,1,12,16),
    (402,1,1,20,4,5,19),
    (403,3,13,15,13,3,15),
    (406,1,9,18,3,6,19),
    (409,2,9,18,3,0,20),
    (410,1,3,20,3,1,20),
    (411,1,7,19,1,11,17),
    (413,2,3,20,3,2,20),
    (417,1,4,20,4,1,20),
    (418,3,3,20,7,12,15),
    (419,3,7,19,3,11,17),
    (421,4,9,18,9,4,18),
    (422,1,14,15,5,6,19),
    (426,1,5,20,1,8,19),
    (427,9,11,15,11,9,15),
    (429,2,5,20,2,8,19),
    (430,3,14,15,5,9,18),
    (433,3,10,18,6,6,19),
    (434,1,12,17,3,5,20),
    (435,5,7,19,5,11,17),
    (437,1,6,20,2,12,17),
    (438,7,10,17,10,7,17),
    (442,1,0,21,3,12,17),
    (443,1,1,21,1,9,19),
    (445,2,0,21,3,6,20),
    (446,1,2,21,1,11,18),
    (449,2,2,21,2,11,18),
    (451,1,3,21,1,15,15),
    (453,1,14,16,2,7,20),
    (454,2,3,21,2,15,15),
    (457,4,0,21,6,14,15),
    (458,1,4,21,3,7,20),
    (461,2,4,21,3,14,16),
    (462,1,10,19,2,13,17),
    (465,1,8,20,2,10,19),
    (466,3,4,21,4,3,21),
    (467,1,5,21,3,13,17),
    (469,1,12,18,6,12,17),
    (470,2,5,21,3,10,19),
    (473,3,8,20,4,4,21),
    (474,4,13,17,5,7,20),
    (478,1,6,21,6,1,21),
    (481,2,6,21,6,2,21),
    (482,1,9,20,1,15,16),
    (483,1,11,19,5,13,17),
    (485,1,0,22,2,9,20),
    (489,1,2,22,2,1,22),
    (491,1,7,21,3,11,19),
    (493,3,0,22,4,6,21),
    (494,1,3,22,1,13,18),
    (497,2,3,22,2,13,18),
    (498,4,11,19,7,7,20),
    (499,3,7,21,7,3,21),
    (501,1,4,22,1,10,20),
    (502,3,3,22,3,13,18),
    (505,8,0,21,9,10,18),
    (506,1,8,21,1,12,19),
    (509,2,8,21,2,12,19),
    (510,1,5,22,5,1,22),
    (514,3,8,21,3,12,19),
    (515,1,15,17,5,7,21),
    (517,6,9,20,6,15,16),
    (518,2,15,17,3,5,22),
    (521,1,6,22,1,14,18),
    (523,1,9,21,3,15,17),
    (526,2,9,21,6,7,21),
    (529,3,6,22,3,14,18),
    (530,1,0,23,3,11,20),
    (533,2,0,23,7,0,22),
    (534,1,2,23,1,7,22),
    (537,2,2,23,2,7,22),
    (538,3,0,23,4,9,21),
    (541,6,8,21,6,12,19),
    (542,1,10,21,2,3,23),
    (545,1,12,20,2,10,21),
    (546,1,4,23,1,16,17),
    (547,3,3,23,5,9,21),
    (553,2,15,18,3,12,20),
    (554,3,4,23,3,16,17),
    (555,1,5,23,5,1,23),
    (557,3,8,22,4,10,21),
    (561,2,14,19,4,4,23),
    (562,9,9,20,9,15,16),
    (563,1,11,21,3,5,23),
    (565,4,15,18,6,0,23),
    (566,1,6,23,1,9,22),
    (569,2,6,23,2,9,22),
    (570,1,13,20,4,5,23),
    (571,3,11,21,7,9,21),
    (573,2,13,20,4,14,19),
    (574,3,6,23,3,9,22),
    (577,1,0,24,6,10,21),
    (578,1,1,24,3,13,20),
    (579,1,7,23,1,17,17),
    (581,1,2,24,1,16,18),
    (582,2,7,23,2,17,17),
    (586,1,3,24,1,12,21),
    (587,1,15,19,3,7,23),
    (589,2,3,24,2,12,21),
    (590,2,15,19,5,6,23),
    (593,1,4,24,3,10,22),
    (595,3,15,19,9,15,17),
    (597,1,14,20,2,8,23),
    (598,6,11,21,7,15,18),
    (601,3,4,24,4,3,24),
    (602,1,5,24,3,8,23),
    (606,1,11,22,7,14,19),
    (609,2,11,22,4,8,23),
    (610,3,5,24,5,3,24),
    (611,1,9,23,1,13,21),
    (613,1,6,24,6,1,24),
    (614,1,17,18,2,9,23),
    (617,2,17,18,4,5,24),
    (618,1,16,19,5,8,23),
    (619,3,9,23,3,13,21),
    (622,3,17,18,6,15,19),
    (626,1,0,25,1,7,24),
    (627,1,1,25,7,7,23),
    (629,1,12,22,2,0,25),
    (633,2,2,25,2,10,23),
    (634,3,0,25,3,7,24),
    (635,1,3,25,3,1,25),
    (638,1,14,21,2,3,25),
    (641,1,8,24,2,14,21),
    (642,1,4,25,4,1,25),
    (643,3,3,25,9,11,21),
    (645,2,4,25,4,2,25),
    (646,3,14,21,6,9,23),
    (649,1,18,18,3,8,24),
    (651,1,5,25,1,11,23),
    (653,4,14,21,5,12,22),
    (654,1,13,22,2,5,25),
    (658,1,9,24,9,1,24),
    (659,3,5,25,3,11,23),
    (661,2,9,24,6,0,25),
    (662,1,6,25,3,13,22),
    (665,2,6,25,3,16,20),
    (667,1,15,21,9,15,19),
    (669,4,13,22,8,11,22),
    (670,2,15,21,3,6,25),
    (673,4,9,24,5,18,18),
    (674,1,12,23,7,0,25),
    (677,1,0,26,1,10,24),
    (678,1,1,26,2,7,25),
    (681,1,2,26,1,14,22),
    (682,3,12,23,4,15,21),
    (683,3,7,25,7,3,25),
    (685,3,0,26,3,10,24),
    (689,2,3,26,2,18,19),
    (690,1,8,25,1,17,20),
    (691,5,15,21,9,9,23),
    (694,3,3,26,3,18,19),
    (697,6,6,25,7,18,18),
    (698,1,11,24,1,16,21),
    (699,1,13,23,5,7,25),
    (701,2,11,24,2,16,21),
    (705,2,5,26,4,8,25),
    (706,3,11,24,3,16,21),
    (707,1,9,25,3,13,23),
    (709,6,12,23,9,12,22),
    (710,1,15,22,2,9,25),
    (713,1,6,26,2,15,22),
    (714,4,13,23,5,8,25),
    (715,3,9,25,7,15,21),
    (717,4,5,26,5,4,26),
    (718,3,15,22,9,14,21),
    (721,1,12,24,3,6,26),
    (722,4,9,25,5,11,24),
    (723,1,19,19,5,13,23),
    (730,1,0,27,8,15,21),
    (731,1,1,27,1,17,21),
    (733,2,0,27,3,18,20),
    (734,1,2,27,2,1,27),
    (737,2,2,27,5,6,26),
    (739,1,3,27,3,1,27),
    (741,1,8,26,1,16,22),
    (742,2,3,27,3,2,27),
    (745,4,0,27,5,12,24),
    (746,1,4,27,1,13,24),
    (749,2,4,27,2,13,24),
    (753,8,8,25,8,17,20),
    (754,3,4,27,3,13,24),
    (755,1,5,27,1,15,23),
    (757,9,0,26,9,10,24),
    (758,1,9,26,2,5,27),
    (761,2,9,26,4,4,27),
    (762,1,19,20,4,11,25),
    (763,3,5,27,3,15,23),
    (766,1,6,27,1,18,21),
  ]
  have rows_ok : rows.all rowOK = true := by decide +kernel
  have rows_cover : rows.map (fun r => r.1) = (List.range 769).filter domOK := by decide +kernel
  intro n hn h4 h7 hbase hsq hle
  have hd : domOK n = true := (domOK_eq_true n).mpr ⟨hn, h4, h7, hbase, hsq⟩
  have hmem : n ∈ (List.range 769).filter domOK := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, by simpa using hd⟩
  rw [← rows_cover] at hmem
  rcases List.mem_map.mp hmem with ⟨r, hr, hrn⟩
  have hrok : rowOK r = true := (List.all_eq_true.mp rows_ok) r hr
  rcases r with ⟨n', x1, z1, w1, x2, z2, w2⟩
  simp only at hrn
  subst n'
  have hrp := rowProp_of_rowOK hrok
  obtain ⟨hm1, hm2, hx1pos, hx2pos, hzw1, hzw2, hsum1, hsum2, hne⟩ := hrp
  exact two_representations_le n
    (mkP hm1 hx1pos hzw1 hsum1) (mkP hm2 hx2pos hzw2 hsum2) hne

/-- `R1.H1` is obtained from the proved finite range and the open tail. -/
theorem main : H1 → H2 → OMA.R_oeis_a296523_R1.H1 := by
  intro h1 h2 n hn h4 h7 hbase hsq
  by_cases hle : n ≤ 768
  · exact h1 n hn h4 h7 hbase hsq hle
  · exact h2 n hn h4 h7 hbase hsq (by omega)

end OMA.R_oeis_a296523_R1_H1_R1
