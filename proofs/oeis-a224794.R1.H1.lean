import OMAReductions.R_oeis_a224794_R1

private lemma all_prime_cons {a : ℕ} {l : List ℕ} (ha : a.Prime) (hl : ∀ x ∈ l, x.Prime) :
    ∀ x ∈ a :: l, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ha
  · exact hl x hmem

private def certPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 277, 281, 283, 293, 311,
  313, 317, 331, 677, 701, 709, 739, 743, 769, 773, 797, 1117, 1123, 1129, 1151,
  1153, 1171, 1181, 1201, 1213, 1223, 1231, 1237, 2459, 2549, 2579, 3461, 3467, 3511, 3557,
  3559, 6133, 6199, 6203, 6217, 12227, 12251, 12253, 12301, 25339, 25349, 25411, 25423, 25439, 25447,
  25453, 25469, 25471, 34607, 39901, 74453, 74509, 102761, 113497, 113539, 113557, 179057, 194569, 456427, 515231,
  647551, 647557, 647593, 721547, 1124087, 3594557, 6324809, 6998869, 18132409
]

private lemma certPrimes_prime : ∀ p ∈ certPrimes, p.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx
  cases hx

private def witnesses : List (ℕ × ℕ) := [
  (0, 0), (173, 7), (2459, 17), (17, 3), (67, 5), (19, 3), (113497, 61), (179, 7), (71, 5), (23, 3),
  (73, 5), (677, 11), (25339, 37), (0, 0), (74453, 53), (29, 3), (79, 5), (31, 3), (1117, 13), (191, 7),
  (83, 5), (193, 7), (25349, 37), (37, 3), (1123, 13), (197, 7), (89, 5), (41, 3), (3594557, 193), (43, 3),
  (1129, 13), (3461, 19), (12227, 29), (47, 3), (97, 5), (701, 11), (647551, 109), (3467, 19), (101, 5), (53, 3),
  (103, 5), (1124087, 131), (647557, 109), (709, 11), (107, 5), (59, 3), (109, 5), (61, 3), (113539, 61), (6133, 23),
  (113, 5), (223, 7), (1151, 13), (67, 3), (1153, 13), (227, 7), (12251, 29), (71, 3), (12253, 29), (73, 3),
  (194569, 73), (233, 7), (0, 0), (18132409, 331), (127, 5), (79, 3), (113557, 61), (239, 7), (131, 5), (83, 3),
  (74509, 53), (102761, 59), (1171, 13), (739, 11), (137, 5), (89, 3), (139, 5), (743, 11), (647593, 109), (251, 7),
  (515231, 101), (3511, 19), (1181, 13), (97, 3), (25411, 37), (257, 7), (149, 5), (101, 3), (151, 5), (103, 3),
  (456427, 97), (263, 7), (2549, 17), (107, 3), (157, 5), (109, 3), (25423, 37), (269, 7), (721547, 113), (113, 3),
  (163, 5), (179057, 71), (1201, 13), (769, 11), (167, 5), (277, 7), (12301, 29), (773, 11), (6998869, 241), (281, 7),
  (173, 5), (283, 7), (25439, 37), (127, 3), (1213, 13), (6199, 23), (179, 5), (131, 3), (181, 5), (6203, 23),
  (25447, 37), (293, 7), (2579, 17), (137, 3), (1223, 13), (139, 3), (25453, 37), (3557, 19), (191, 5), (3559, 19),
  (193, 5), (797, 11), (1231, 13), (6217, 23), (197, 5), (149, 3), (199, 5), (151, 3), (1237, 13), (311, 7),
  (6324809, 233), (313, 7), (25469, 37), (157, 3), (25471, 37), (317, 7), (34607, 41), (39901, 43), (211, 5), (163, 3)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | _, [], _ => true
  | m, (p, q) :: rest, C =>
    (decide (m = 1 ∨ m = 27 ∨ m = 125) ||
      (decide (2 * p = m + q ^ 3) && C.contains p && C.contains q)) &&
      checkFrom (m + 2) rest C

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ)) (C : List ℕ),
    (∀ x ∈ C, x.Prime) →
    checkFrom k L C = true →
    ∀ m : ℕ, k ≤ m → m < k + 2 * L.length → m % 2 = k % 2 → (¬ ∃ c : ℕ, m = c ^ 3) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * p = m + q ^ 3 := by
  intro k L C hC
  induction L generalizing k with
  | nil => intro _ m h1 h2 _ _; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨p, q⟩
    intro h m h1 h2 hpar hnc
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_eq_mem] at h
    rcases h with ⟨hnow, hrest⟩
    by_cases hmk : m = k
    · subst hmk
      rcases hnow with hcube | ⟨⟨heq, hp⟩, hq⟩
      · exfalso
        rcases hcube with rfl | rfl | rfl
        · exact hnc ⟨1, by norm_num⟩
        · exact hnc ⟨3, by norm_num⟩
        · exact hnc ⟨5, by norm_num⟩
      · exact ⟨p, q, hC p hp, hC q hq, heq⟩
    · simp only [List.length_cons] at h2
      exact ih (k + 2) hrest m (by omega) (by omega) (by omega) hnc

private lemma witnesses_ok : checkFrom 1 witnesses certPrimes = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 150 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a224794_R1.H1 := by
  intro m hle hodd hnc
  rcases hodd with ⟨r, hr⟩
  have h := checkFrom_sound 1 witnesses certPrimes certPrimes_prime witnesses_ok m (by omega)
  rw [witnesses_len] at h
  exact h (by omega) (by omega) hnc
