import OMAReductions.R_oeis_a282192_R1

-- Step oeis-a282192.R1.H1
-- Credit: @walterreade

open OMA.S_oeis_a282192

namespace OeisA282192H1

private def isPrime620 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 29, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel

private lemma isPrime620_sound (n : ℕ) (hn : n ≤ 620) (h : isPrime620 n = true) : n.Prime := by
  simp only [isPrime620, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt29 : n.minFac < 29 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt29 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private lemma isSqfSemi_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hlt : q < r) :
    IsSquarefreeSemiprime (q * r) := by
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hq hr).mpr (by omega), hq.prime.squarefree, hr.prime.squarefree⟩, ?_⟩
  have hperm : ([q, r] : List ℕ).Perm (q * r).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
  rw [← hperm.length_eq]
  rfl

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(17, 2, 7), (17, 3, 5), (23, 2, 5), (19, 3, 5), (29, 2, 3), (2, 2, 17), (31, 2, 3), (23, 3, 5), (29, 2, 5), (2, 2, 19), (31, 2, 5), (3, 3, 13), (37, 2, 3), (29, 3, 5), (31, 2, 7), (31, 3, 5), (41, 2, 3), (2, 2, 23), (43, 2, 3), (29, 3, 7), (41, 2, 5), (37, 3, 5), (47, 2, 3), (3, 3, 17), (41, 2, 7), (41, 3, 5), (47, 2, 5), (43, 3, 5), (53, 2, 3), (2, 2, 29), (47, 2, 7), (47, 3, 5), (53, 2, 5), (2, 2, 31), (59, 2, 3), (31, 5, 7), (61, 2, 3), (53, 3, 5), (59, 2, 5), (37, 3, 11), (61, 2, 5), (3, 3, 23), (67, 2, 3), (59, 3, 5), (61, 2, 7), (2, 2, 37), (71, 2, 3), (43, 5, 7), (73, 2, 3), (59, 3, 7), (71, 2, 5), (67, 3, 5), (73, 2, 5), (2, 2, 41), (79, 2, 3), (71, 3, 5), (73, 2, 7), (2, 2, 43), (83, 2, 3), (3, 3, 29), (53, 2, 19), (71, 3, 7), (83, 2, 5), (79, 3, 5), (89, 2, 3), (2, 2, 47), (83, 2, 7), (83, 3, 5), (89, 2, 5), (79, 3, 7), (79, 2, 11), (67, 5, 7), (97, 2, 3), (89, 3, 5), (83, 2, 11), (73, 3, 11), (101, 2, 3), (2, 2, 53), (103, 2, 3), (89, 3, 7), (101, 2, 5), (97, 3, 5), (107, 2, 3), (3, 3, 37), (109, 2, 3), (101, 3, 5), (107, 2, 5), (103, 3, 5), (113, 2, 3), (2, 2, 59), (107, 2, 7), (107, 3, 5), (113, 2, 5), (2, 2, 61), (103, 2, 11), (3, 3, 41), (113, 2, 7), (113, 3, 5), (107, 2, 11), (109, 3, 7), (109, 2, 11), (3, 3, 43), (127, 2, 3), (113, 3, 7), (113, 2, 11), (2, 2, 67), (131, 2, 3), (103, 5, 7), (113, 2, 13), (107, 3, 11), (131, 2, 5), (127, 3, 5), (137, 2, 3), (2, 2, 71), (139, 2, 3), (131, 3, 5), (137, 2, 5), (2, 2, 73), (139, 2, 5), (5, 5, 29), (137, 2, 7), (137, 3, 5), (139, 2, 7), (139, 3, 5), (149, 2, 3), (101, 5, 11), (151, 2, 3), (137, 3, 7), (149, 2, 5), (2, 2, 79), (151, 2, 5), (3, 3, 53), (157, 2, 3), (149, 3, 5), (151, 2, 7), (151, 3, 5), (157, 2, 5), (2, 2, 83), (163, 2, 3), (149, 3, 7), (157, 2, 7), (157, 3, 5), (167, 2, 3), (139, 5, 7), (149, 2, 13), (137, 3, 13), (167, 2, 5), (163, 3, 5), (173, 2, 3), (2, 2, 89), (167, 2, 7), (167, 3, 5), (173, 2, 5), (163, 3, 7), (179, 2, 3), (3, 3, 61), (181, 2, 3), (173, 3, 5), (179, 2, 5), (157, 3, 11), (181, 2, 5), (157, 5, 7), (179, 2, 7), (179, 3, 5), (181, 2, 7), (2, 2, 97), (191, 2, 3), (163, 5, 7), (193, 2, 3), (179, 3, 7), (191, 2, 5), (181, 3, 7), (197, 2, 3), (2, 2, 101), (199, 2, 3), (191, 3, 5), (197, 2, 5), (2, 2, 103), (199, 2, 5), (5, 5, 41), (197, 2, 7), (197, 3, 5), (199, 2, 7), (199, 3, 5), (193, 2, 11), (2, 2, 107), (211, 2, 3), (197, 3, 7), (197, 2, 11), (2, 2, 109), (211, 2, 5), (3, 3, 73), (197, 2, 13), (191, 3, 11), (211, 2, 7), (211, 3, 5), (193, 2, 17), (2, 2, 113), (223, 2, 3), (197, 3, 11), (197, 2, 17), (211, 3, 7), (227, 2, 3), (199, 5, 7), (229, 2, 3), (197, 3, 13), (227, 2, 5), (223, 3, 5), (233, 2, 3), (3, 3, 79), (227, 2, 7), (227, 3, 5), (233, 2, 5), (229, 3, 5), (239, 2, 3), (211, 5, 7), (241, 2, 3), (233, 3, 5), (239, 2, 5), (229, 3, 7), (241, 2, 5), (3, 3, 83), (239, 2, 7), (239, 3, 5), (241, 2, 7), (2, 2, 127), (251, 2, 3), (223, 5, 7), (233, 2, 13), (239, 3, 7), (251, 2, 5), (241, 3, 7), (257, 2, 3), (2, 2, 131), (251, 2, 7), (251, 3, 5), (257, 2, 5), (229, 3, 13), (263, 2, 3), (3, 3, 89), (257, 2, 7), (257, 3, 5), (263, 2, 5), (241, 3, 11), (269, 2, 3), (2, 2, 137), (271, 2, 3), (263, 3, 5), (269, 2, 5), (2, 2, 139), (271, 2, 5), (227, 5, 11), (277, 2, 3), (269, 3, 5), (271, 2, 7), (271, 3, 5), (281, 2, 3), (233, 5, 11), (283, 2, 3), (269, 3, 7), (281, 2, 5), (277, 3, 5), (283, 2, 5), (3, 3, 97), (281, 2, 7), (281, 3, 5), (283, 2, 7), (283, 3, 5), (293, 2, 3), (2, 2, 149)]

private def checkAll : Bool :=
  (List.range 270).all (fun i =>
    let n := i + 31
    let w := witnesses.getD i (0, 0, 0)
    w.1 ≤ 620 && w.2.1 ≤ 620 && w.2.2 ≤ 620 &&
    isPrime620 w.1 && isPrime620 w.2.1 && isPrime620 w.2.2 &&
    w.2.1 < w.2.2 && n == w.1 + w.2.1 * w.2.2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA282192H1

theorem OMA.solution : OMA.R_oeis_a282192_R1.H1 := by
  intro n hle h30
  have h := List.all_eq_true.mp OeisA282192H1.checkAll_ok (n - 31) (List.mem_range.mpr (by omega))
  have hneq : n - 31 + 31 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hp1⟩, hp2⟩, hp3⟩, hlt⟩, heq⟩
  set w := OeisA282192H1.witnesses.getD (n - 31) (0, 0, 0)
  exact ⟨w.1, w.2.1 * w.2.2,
    OeisA282192H1.isPrime620_sound _ hb1 hp1,
    OeisA282192H1.isSqfSemi_mul (OeisA282192H1.isPrime620_sound _ hb2 hp2)
      (OeisA282192H1.isPrime620_sound _ hb3 hp3) hlt, heq⟩
