import OMAReductions.R_arxiv_2511_03668_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Borsuk's conjecture on two-distance sets (`arxiv-2511.03668.R1.H1`)

We prove Kelly's 1947 theorem: every two-distance set in `ℝ²` has at most `5`
points (no `6`-point two-distance set exists in `EuclideanSpace ℝ (Fin 2)`).

Proof outline:
1. By `equidistant_card_le` at `d = 2`, any `6`-point two-distance set must
   realize two distinct positive distances `a ≠ b`.
2. By Ramsey's theorem `R(3, 3) = 6`, the set contains an equilateral triangle
   `{p₁, p₂, p₃}` of side `s ∈ {a, b}`. Let `t` be the other distance and
   `R = (t / s) ^ 2` (`R > 0`, `R ≠ 1`).
3. Map `ℝ²` by an explicit similarity sending `p₁, p₂, p₃` to
   `(0, 0), (1, 0), (1 / 2, √3 / 2)` and scaling squared distances by `1 / s ^ 2`.
4. Every additional point `q` outside the triangle has squared distances to the
   three vertices in `{1, R}`, forcing `(R, q)` into one of four pairwise
   incompatible families (`R ∈ {1 / 3, 3, 2 + √3, 2 - √3}`), and in each family
   no two distinct points can have squared distance in `{1, R}`.
5. Since `6 ≤ X.card`, there are at least two additional points outside the
   triangle, yielding a contradiction.
-/

namespace OMA.Proof_arxiv_2511_03668_R1_H1

private def d2 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma dist_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma exists_equilateral_triangle
    (X : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 6 ≤ X.card)
    (a b : ℝ) (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s ≠ t ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = s ∨ dist x y = t) ∧
      ∃ p₁ ∈ X, ∃ p₂ ∈ X, ∃ p₃ ∈ X,
        dist p₁ p₂ = s ∧ dist p₂ p₃ = s ∧ dist p₁ p₃ = s := by
  classical
  have ha_pos : 0 < a := by
    by_contra hna
    have hb_all : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = b := by
      intro x hx y hy hxy
      rcases h2 x hx y hy hxy with hda | hdb
      · have hpos : 0 < dist x y := dist_pos.mpr hxy
        linarith
      · exact hdb
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have hb_pos : 0 < b := by
      rw [← hb_all x₀ hx₀ y₀ hy₀ hne]
      exact dist_pos.mpr hne
    have hle := OMA.R_arxiv_2511_03668_R1.equidistant_card_le X b hb_pos hb_all
    omega
  have hb_pos : 0 < b := by
    by_contra hnb
    have ha_all : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a := by
      intro x hx y hy hxy
      rcases h2 x hx y hy hxy with hda | hdb
      · exact hda
      · have hpos : 0 < dist x y := dist_pos.mpr hxy
        linarith
    have hle := OMA.R_arxiv_2511_03668_R1.equidistant_card_le X a ha_pos ha_all
    omega
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have hle := OMA.R_arxiv_2511_03668_R1.equidistant_card_le X a ha_pos fun x hx y hy hxy => by
      rcases h2 x hx y hy hxy with h | h <;> exact h
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  let Xv : Finset (EuclideanSpace ℝ (Fin 2)) := X.erase v
  have hXv_card : 5 ≤ Xv.card := by
    have : Xv.card = X.card - 1 := Finset.card_erase_of_mem hv
    omega
  have hstep : ∀ c c' : ℝ, 0 < c → 0 < c' → c ≠ c' →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = c ∨ dist x y = c') →
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ Xv → 3 ≤ S.card →
        (∀ w ∈ S, dist v w = c) →
        ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s ≠ t ∧
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = s ∨ dist x y = t) ∧
          ∃ p₁ ∈ X, ∃ p₂ ∈ X, ∃ p₃ ∈ X,
            dist p₁ p₂ = s ∧ dist p₂ p₃ = s ∧ dist p₁ p₃ = s := by
    intro c c' hc hc' hcc' h2c S hSXv hScard hSv
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1_card : 2 ≤ (S.erase w₁).card := by
      have := Finset.card_erase_of_mem hw₁
      omega
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase w₁).card)
    have hS2_card : 1 ≤ ((S.erase w₁).erase w₂).card := by
      have := Finset.card_erase_of_mem hw₂
      omega
    obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase w₁).erase w₂).card)
    have hw₂S : w₂ ∈ S := Finset.mem_of_mem_erase hw₂
    have hw₂₁ : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂
    have hw₃1 : w₃ ∈ S.erase w₁ := Finset.mem_of_mem_erase hw₃
    have hw₃S : w₃ ∈ S := Finset.mem_of_mem_erase hw₃1
    have hw₃₂ : w₃ ≠ w₂ := Finset.ne_of_mem_erase hw₃
    have hw₃₁ : w₃ ≠ w₁ := Finset.ne_of_mem_erase hw₃1
    have hw₁X : w₁ ∈ X := Finset.mem_of_mem_erase (hSXv hw₁)
    have hw₂X : w₂ ∈ X := Finset.mem_of_mem_erase (hSXv hw₂S)
    have hw₃X : w₃ ∈ X := Finset.mem_of_mem_erase (hSXv hw₃S)
    have hvw₁ : dist v w₁ = c := hSv w₁ hw₁
    have hvw₂ : dist v w₂ = c := hSv w₂ hw₂S
    have hvw₃ : dist v w₃ = c := hSv w₃ hw₃S
    by_cases h12 : dist w₁ w₂ = c
    · exact ⟨c, c', hc, hc', hcc', h2c, v, hv, w₁, hw₁X, w₂, hw₂X, hvw₁, h12, hvw₂⟩
    · by_cases h13 : dist w₁ w₃ = c
      · exact ⟨c, c', hc, hc', hcc', h2c, v, hv, w₁, hw₁X, w₃, hw₃X, hvw₁, h13, hvw₃⟩
      · by_cases h23 : dist w₂ w₃ = c
        · exact ⟨c, c', hc, hc', hcc', h2c, v, hv, w₂, hw₂X, w₃, hw₃X, hvw₂, h23, hvw₃⟩
        · have h12' : dist w₁ w₂ = c' := by
            rcases h2c w₁ hw₁X w₂ hw₂X hw₂₁.symm with h | h
            · exact (h12 h).elim
            · exact h
          have h13' : dist w₁ w₃ = c' := by
            rcases h2c w₁ hw₁X w₃ hw₃X hw₃₁.symm with h | h
            · exact (h13 h).elim
            · exact h
          have h23' : dist w₂ w₃ = c' := by
            rcases h2c w₂ hw₂X w₃ hw₃X hw₃₂.symm with h | h
            · exact (h23 h).elim
            · exact h
          exact ⟨c', c, hc', hc, hcc'.symm,
            fun x hx y hy hxy => (h2c x hx y hy hxy).symm,
            w₁, hw₁X, w₂, hw₂X, w₃, hw₃X, h12', h23', h13'⟩
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := Xv.filter (fun w => dist v w = a)
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := Xv.filter (fun w => dist v w = b)
  have hsub : Xv ⊆ A ∪ B := by
    intro w hw
    rw [Finset.mem_union]
    have hwX : w ∈ X := Finset.mem_of_mem_erase hw
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    rcases h2 v hv w hwX hwv.symm with hda | hdb
    · exact Or.inl (Finset.mem_filter.mpr ⟨hw, hda⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hw, hdb⟩)
  have hAB : 5 ≤ A.card + B.card :=
    hXv_card.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le A B))
  rcases (by omega : 3 ≤ A.card ∨ 3 ≤ B.card) with hA | hB
  · exact hstep a b ha_pos hb_pos hab_ne h2 A (Finset.filter_subset _ _) hA
      (fun w hw => (Finset.mem_filter.mp hw).2)
  · exact hstep b a hb_pos ha_pos hab_ne.symm (fun x hx y hy hxy => (h2 x hx y hy hxy).symm)
      B (Finset.filter_subset _ _) hB (fun w hw => (Finset.mem_filter.mp hw).2)

private lemma classify_point {R : ℝ} {q : ℝ × ℝ}
    (hq1 : q ≠ (0, 0)) (hq2 : q ≠ (1, 0)) (hq3 : q ≠ (1 / 2, Real.sqrt 3 / 2))
    (hd1 : d2 q (0, 0) = 1 ∨ d2 q (0, 0) = R)
    (hd2 : d2 q (1, 0) = 1 ∨ d2 q (1, 0) = R)
    (hd3 : d2 q (1 / 2, Real.sqrt 3 / 2) = 1 ∨ d2 q (1 / 2, Real.sqrt 3 / 2) = R) :
    (R = 1 / 3 ∧ q = (1 / 2, Real.sqrt 3 / 6)) ∨
    (R = 3 ∧ (q = (3 / 2, Real.sqrt 3 / 2) ∨
              q = (-1 / 2, Real.sqrt 3 / 2) ∨
              q = (1 / 2, -Real.sqrt 3 / 2))) ∨
    (R = 2 + Real.sqrt 3 ∧ (q = (-Real.sqrt 3 / 2, -1 / 2) ∨
                            q = (1 + Real.sqrt 3 / 2, -1 / 2) ∨
                            q = (1 / 2, Real.sqrt 3 / 2 + 1))) ∨
    (R = 2 - Real.sqrt 3 ∧ (q = (Real.sqrt 3 / 2, 1 / 2) ∨
                            q = (1 - Real.sqrt 3 / 2, 1 / 2) ∨
                            q = (1 / 2, Real.sqrt 3 / 2 - 1))) := by
  rcases q with ⟨x, y⟩
  set s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [d2] at hd1 hd2 hd3
  rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3
  · -- (1, 1, 1)
    have hx : x = 1 / 2 := by linear_combination (h1 - h2) / 2
    rw [hx] at h1 h3
    have hy_fac : (y - s3 / 2) * (y + s3 / 2) = 0 := by linear_combination h1 - hs3_sq / 4
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · exfalso
      apply hq3
      ext <;> linarith
    · exfalso
      have hy' : y = -s3 / 2 := by linarith
      rw [hy'] at h3
      have hbad : s3 ^ 2 = 1 := by linear_combination h3
      linarith
  · -- (1, 1, R)
    have hx : x = 1 / 2 := by linear_combination (h1 - h2) / 2
    rw [hx] at h1 h3
    have hy_fac : (y - s3 / 2) * (y + s3 / 2) = 0 := by linear_combination h1 - hs3_sq / 4
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · exfalso
      apply hq3
      ext <;> linarith
    · have hy' : y = -s3 / 2 := by linarith
      rw [hy'] at h3
      refine Or.inr (Or.inl ⟨by linear_combination -h3 + hs3_sq, Or.inr (Or.inr ?_)⟩)
      ext <;> linarith
  · -- (1, R, 1)
    have hx : x = 1 - s3 * y := by linear_combination h1 - h3 + hs3_sq / 4
    rw [hx] at h1
    have hy_fac : y * (2 * y - s3) = 0 := by linear_combination (h1 - y ^ 2 * hs3_sq) / 2
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · exfalso
      apply hq2
      ext
      · rw [hx, hy]; ring
      · exact hy
    · have hy' : y = s3 / 2 := by linarith
      have hx' : x = -1 / 2 := by rw [hx, hy']; linear_combination -hs3_sq / 2
      rw [hx', hy'] at h2
      refine Or.inr (Or.inl ⟨by linear_combination -h2 + hs3_sq / 4, Or.inr (Or.inl ?_)⟩)
      ext <;> linarith
  · -- (1, R, R)
    have hx : x = s3 * y := by linear_combination h3 - h2 - hs3_sq / 4
    rw [hx] at h1
    have hy_fac : (2 * y - 1) * (2 * y + 1) = 0 := by linear_combination h1 - y ^ 2 * hs3_sq
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · have hy' : y = 1 / 2 := by linarith
      have hx' : x = s3 / 2 := by rw [hx, hy']; ring
      rw [hx', hy'] at h2
      refine Or.inr (Or.inr (Or.inr ⟨by linear_combination -h2 + hs3_sq / 4, Or.inl ?_⟩))
      ext <;> linarith
    · have hy' : y = -1 / 2 := by linarith
      have hx' : x = -s3 / 2 := by rw [hx, hy']; ring
      rw [hx', hy'] at h2
      refine Or.inr (Or.inr (Or.inl ⟨by linear_combination -h2 + hs3_sq / 4, Or.inl ?_⟩))
      ext <;> linarith
  · -- (R, 1, 1)
    have hx : x = s3 * y := by linear_combination h3 - h2 - hs3_sq / 4
    rw [hx] at h2
    have hy_fac : y * (2 * y - s3) = 0 := by linear_combination (h2 - y ^ 2 * hs3_sq) / 2
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · exfalso
      apply hq1
      ext
      · rw [hx, hy]; ring
      · exact hy
    · have hy' : y = s3 / 2 := by linarith
      have hx' : x = 3 / 2 := by rw [hx, hy']; linear_combination hs3_sq / 2
      rw [hx', hy'] at h1
      refine Or.inr (Or.inl ⟨by linear_combination -h1 + hs3_sq / 4, Or.inl ?_⟩)
      ext <;> linarith
  · -- (R, 1, R)
    have hx : x = 1 - s3 * y := by linear_combination h1 - h3 + hs3_sq / 4
    rw [hx] at h2
    have hy_fac : (2 * y - 1) * (2 * y + 1) = 0 := by linear_combination h2 - y ^ 2 * hs3_sq
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · have hy' : y = 1 / 2 := by linarith
      have hx' : x = 1 - s3 / 2 := by rw [hx, hy']; ring
      rw [hx', hy'] at h1
      refine Or.inr (Or.inr (Or.inr ⟨by linear_combination -h1 + hs3_sq / 4, Or.inr (Or.inl ?_)⟩))
      ext <;> linarith
    · have hy' : y = -1 / 2 := by linarith
      have hx' : x = 1 + s3 / 2 := by rw [hx, hy']; ring
      rw [hx', hy'] at h1
      refine Or.inr (Or.inr (Or.inl ⟨by linear_combination -h1 + hs3_sq / 4, Or.inr (Or.inl ?_)⟩))
      ext <;> linarith
  · -- (R, R, 1)
    have hx : x = 1 / 2 := by linear_combination (h1 - h2) / 2
    rw [hx] at h1 h3
    have hy_fac : (y - s3 / 2 - 1) * (y - s3 / 2 + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp hy_fac with hy | hy
    · have hy' : y = s3 / 2 + 1 := by linarith
      rw [hy'] at h1
      refine Or.inr (Or.inr (Or.inl ⟨by linear_combination -h1 + hs3_sq / 4, Or.inr (Or.inr ?_)⟩))
      ext <;> linarith
    · have hy' : y = s3 / 2 - 1 := by linarith
      rw [hy'] at h1
      refine Or.inr (Or.inr (Or.inr ⟨by linear_combination -h1 + hs3_sq / 4, Or.inr (Or.inr ?_)⟩))
      ext <;> linarith
  · -- (R, R, R)
    have hx : x = 1 / 2 := by linear_combination (h1 - h2) / 2
    rw [hx] at h1 h3
    have hs3y : s3 * y = 1 / 2 := by linear_combination h1 - h3 + hs3_sq / 4
    have hmul : s3 * (6 * y - s3) = 0 := by linear_combination 6 * hs3y - hs3_sq
    have hy : y = s3 / 6 := by
      have h0 : 6 * y - s3 = 0 := (mul_eq_zero.mp hmul).resolve_left hs3_pos.ne'
      linarith
    rw [hy] at h1
    refine Or.inl ⟨by linear_combination -h1 + hs3_sq / 36, ?_⟩
    ext <;> linarith

private lemma no_two_extra_points {R : ℝ} {q₁ q₂ : ℝ × ℝ}
    (hne : q₁ ≠ q₂)
    (hq1_1 : q₁ ≠ (0, 0)) (hq1_2 : q₁ ≠ (1, 0)) (hq1_3 : q₁ ≠ (1 / 2, Real.sqrt 3 / 2))
    (hq2_1 : q₂ ≠ (0, 0)) (hq2_2 : q₂ ≠ (1, 0)) (hq2_3 : q₂ ≠ (1 / 2, Real.sqrt 3 / 2))
    (h11 : d2 q₁ (0, 0) = 1 ∨ d2 q₁ (0, 0) = R)
    (h12 : d2 q₁ (1, 0) = 1 ∨ d2 q₁ (1, 0) = R)
    (h13 : d2 q₁ (1 / 2, Real.sqrt 3 / 2) = 1 ∨ d2 q₁ (1 / 2, Real.sqrt 3 / 2) = R)
    (h21 : d2 q₂ (0, 0) = 1 ∨ d2 q₂ (0, 0) = R)
    (h22 : d2 q₂ (1, 0) = 1 ∨ d2 q₂ (1, 0) = R)
    (h23 : d2 q₂ (1 / 2, Real.sqrt 3 / 2) = 1 ∨ d2 q₂ (1 / 2, Real.sqrt 3 / 2) = R)
    (h12_pair : d2 q₁ q₂ = 1 ∨ d2 q₁ q₂ = R) :
    False := by
  set s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hc1 := classify_point hq1_1 hq1_2 hq1_3 h11 h12 h13
  have hc2 := classify_point hq2_1 hq2_2 hq2_3 h21 h22 h23
  rcases hc1 with ⟨hR1, hq1⟩ | ⟨hR1, hq1⟩ | ⟨hR1, hq1⟩ | ⟨hR1, hq1⟩ <;>
  rcases hc2 with ⟨hR2, hq2⟩ | ⟨hR2, hq2⟩ | ⟨hR2, hq2⟩ | ⟨hR2, hq2⟩
  · -- both R = 1/3
    exact hne (hq1.trans hq2.symm)
  · linarith
  · linarith
  · nlinarith [hs3_sq]
  · linarith
  · -- both R = 3
    rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · exact hne rfl
  · nlinarith [hs3_sq]
  · linarith
  · linarith
  · nlinarith [hs3_sq]
  · -- both R = 2 + √3
    rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq, hs3_pos]
    · exact hne rfl
  · linarith
  · nlinarith [hs3_sq]
  · linarith
  · linarith
  · -- both R = 2 - √3
    rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · exact hne rfl
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · simp only [d2] at h12_pair; rcases h12_pair with h | h <;> nlinarith [hs3_sq]
    · exact hne rfl

private lemma kelly_two_distance_plane
    (X : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 6 ≤ X.card)
    (a b : ℝ) (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    False := by
  classical
  obtain ⟨s, t, hs, ht, hst, h2st, p₁, hp₁, p₂, hp₂, p₃, hp₃, hd12, hd23, hd13⟩ :=
    exists_equilateral_triangle X hcard a b h2
  have hs_ne : s ≠ 0 := hs.ne'
  have hp12 : p₁ ≠ p₂ := by
    intro h
    rw [h, dist_self] at hd12
    linarith
  have hp23 : p₂ ≠ p₃ := by
    intro h
    rw [h, dist_self] at hd23
    linarith
  have hp13 : p₁ ≠ p₃ := by
    intro h
    rw [h, dist_self] at hd13
    linarith
  let X' : Finset (EuclideanSpace ℝ (Fin 2)) := ((X.erase p₁).erase p₂).erase p₃
  have hp₂_1 : p₂ ∈ X.erase p₁ := Finset.mem_erase.mpr ⟨hp12.symm, hp₂⟩
  have hp₃_2 : p₃ ∈ (X.erase p₁).erase p₂ :=
    Finset.mem_erase.mpr ⟨hp23.symm, Finset.mem_erase.mpr ⟨hp13.symm, hp₃⟩⟩
  have hX'_card : 3 ≤ X'.card := by
    have h1 := Finset.card_erase_of_mem hp₁
    have h2' := Finset.card_erase_of_mem hp₂_1
    have h3 : X'.card = ((X.erase p₁).erase p₂).card - 1 := Finset.card_erase_of_mem hp₃_2
    omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < X'.card)
  have hX'1_card : 2 ≤ (X'.erase x₁).card := by
    have := Finset.card_erase_of_mem hx₁
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < (X'.erase x₁).card)
  have hx₂X' : x₂ ∈ X' := Finset.mem_of_mem_erase hx₂
  have hx21 : x₂ ≠ x₁ := Finset.ne_of_mem_erase hx₂
  have hmem_X' : ∀ z ∈ X', z ∈ X ∧ z ≠ p₁ ∧ z ≠ p₂ ∧ z ≠ p₃ := by
    intro z hz
    have h3 := Finset.mem_erase.mp hz
    have h2' := Finset.mem_erase.mp h3.2
    have h1 := Finset.mem_erase.mp h2'.2
    exact ⟨h1.2, h1.1, h2'.1, h3.1⟩
  obtain ⟨hx₁X, hx₁p₁, hx₁p₂, hx₁p₃⟩ := hmem_X' x₁ hx₁
  obtain ⟨hx₂X, hx₂p₁, hx₂p₂, hx₂p₃⟩ := hmem_X' x₂ hx₂X'
  -- Similarity sending p₁ ↦ (0, 0), p₂ ↦ (1, 0), p₃ ↦ (1/2, √3/2)
  let a₁ : ℝ := (p₂ 0 - p₁ 0) / s
  let a₂ : ℝ := (p₂ 1 - p₁ 1) / s
  have ha_unit : a₁ ^ 2 + a₂ ^ 2 = 1 := by
    have hsq := dist_sq_fin2 p₁ p₂
    rw [hd12] at hsq
    have h12 : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 = s ^ 2 := by linarith
    dsimp only [a₁, a₂]
    field_simp [hs_ne]
    linarith
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun q =>
    (a₁ * ((q 0 - p₁ 0) / s) + a₂ * ((q 1 - p₁ 1) / s),
     -a₂ * ((q 0 - p₁ 0) / s) + a₁ * ((q 1 - p₁ 1) / s))
  have hφ₀_d2 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      d2 (φ₀ u) (φ₀ v) = (dist u v / s) ^ 2 := by
    intro u v
    have hsq := dist_sq_fin2 u v
    dsimp only [d2, φ₀]
    have hring :
        (a₁ * ((u 0 - p₁ 0) / s) + a₂ * ((u 1 - p₁ 1) / s) -
          (a₁ * ((v 0 - p₁ 0) / s) + a₂ * ((v 1 - p₁ 1) / s))) ^ 2 +
        (-a₂ * ((u 0 - p₁ 0) / s) + a₁ * ((u 1 - p₁ 1) / s) -
          (-a₂ * ((v 0 - p₁ 0) / s) + a₁ * ((v 1 - p₁ 1) / s))) ^ 2 =
        (a₁ ^ 2 + a₂ ^ 2) * (((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) / s ^ 2) := by
      field_simp [hs_ne]
      ring
    rw [hring, ha_unit, one_mul, ← hsq, div_pow]
  have hφ₀_p1 : φ₀ p₁ = (0, 0) := by
    ext <;> simp [φ₀]
  have hφ₀_p2 : φ₀ p₂ = (1, 0) := by
    ext
    · change a₁ * a₁ + a₂ * a₂ = 1
      linarith
    · change -a₂ * a₁ + a₁ * a₂ = 0
      ring
  have hφ₀_p3_1 : (φ₀ p₃).1 = 1 / 2 := by
    have hd1 : d2 (φ₀ p₃) (φ₀ p₁) = 1 := by
      rw [hφ₀_d2, dist_comm, hd13, div_self hs_ne, one_pow]
    have hd2 : d2 (φ₀ p₃) (φ₀ p₂) = 1 := by
      rw [hφ₀_d2, dist_comm, hd23, div_self hs_ne, one_pow]
    rw [hφ₀_p1] at hd1
    rw [hφ₀_p2] at hd2
    simp only [d2] at hd1 hd2
    linarith
  have hφ₀_p3_2_sq : (φ₀ p₃).2 ^ 2 = 3 / 4 := by
    have hd1 : d2 (φ₀ p₃) (φ₀ p₁) = 1 := by
      rw [hφ₀_d2, dist_comm, hd13, div_self hs_ne, one_pow]
    rw [hφ₀_p1] at hd1
    simp only [d2, hφ₀_p3_1] at hd1
    linarith
  let σ : ℝ := if 0 ≤ (φ₀ p₃).2 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun q => ((φ₀ q).1, σ * (φ₀ q).2)
  have hφ_d2 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      d2 (φ u) (φ v) = (dist u v / s) ^ 2 := by
    intro u v
    rw [← hφ₀_d2 u v]
    dsimp only [d2, φ]
    have hmul : (σ * (φ₀ u).2 - σ * (φ₀ v).2) ^ 2 = σ ^ 2 * ((φ₀ u).2 - (φ₀ v).2) ^ 2 := by ring
    rw [hmul, hσ_sq, one_mul]
  have hφ_inj : ∀ u v : EuclideanSpace ℝ (Fin 2), φ u = φ v → u = v := by
    intro u v hEq
    have hd0 : d2 (φ u) (φ v) = 0 := by rw [hEq]; simp [d2]
    rw [hφ_d2] at hd0
    have hdiv : dist u v / s = 0 := sq_eq_zero_iff.mp hd0
    have hdist0 : dist u v = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hs_ne
    exact dist_eq_zero.mp hdist0
  have hφ_p1 : φ p₁ = (0, 0) := by
    ext <;> simp [φ, hφ₀_p1]
  have hφ_p2 : φ p₂ = (1, 0) := by
    ext <;> simp [φ, hφ₀_p2]
  have hφ_p3 : φ p₃ = (1 / 2, Real.sqrt 3 / 2) := by
    ext
    · exact hφ₀_p3_1
    · change σ * (φ₀ p₃).2 = Real.sqrt 3 / 2
      have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_nonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
      have hprod_nonneg : 0 ≤ σ * (φ₀ p₃).2 := by
        dsimp only [σ]
        split_ifs with h
        · linarith
        · linarith
      have hprod_sq : (σ * (φ₀ p₃).2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        calc (σ * (φ₀ p₃).2) ^ 2 = σ ^ 2 * (φ₀ p₃).2 ^ 2 := by ring
          _ = 1 * (3 / 4) := by rw [hσ_sq, hφ₀_p3_2_sq]
          _ = (Real.sqrt 3 / 2) ^ 2 := by nlinarith [hs3_sq]
      nlinarith
  set R : ℝ := (t / s) ^ 2
  have hpair : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → d2 (φ u) (φ v) = 1 ∨ d2 (φ u) (φ v) = R := by
    intro u hu v hv huv
    rw [hφ_d2]
    rcases h2st u hu v hv huv with hds | hdt
    · left
      rw [hds, div_self hs_ne, one_pow]
    · right
      rw [hdt]
  refine no_two_extra_points (R := R) (q₁ := φ x₁) (q₂ := φ x₂)
    (fun h => hx21 (hφ_inj x₂ x₁ h.symm))
    (by rw [← hφ_p1]; exact fun h => hx₁p₁ (hφ_inj x₁ p₁ h))
    (by rw [← hφ_p2]; exact fun h => hx₁p₂ (hφ_inj x₁ p₂ h))
    (by rw [← hφ_p3]; exact fun h => hx₁p₃ (hφ_inj x₁ p₃ h))
    (by rw [← hφ_p1]; exact fun h => hx₂p₁ (hφ_inj x₂ p₁ h))
    (by rw [← hφ_p2]; exact fun h => hx₂p₂ (hφ_inj x₂ p₂ h))
    (by rw [← hφ_p3]; exact fun h => hx₂p₃ (hφ_inj x₂ p₃ h))
    (by rw [← hφ_p1]; exact hpair x₁ hx₁X p₁ hp₁ hx₁p₁)
    (by rw [← hφ_p2]; exact hpair x₁ hx₁X p₂ hp₂ hx₁p₂)
    (by rw [← hφ_p3]; exact hpair x₁ hx₁X p₃ hp₃ hx₁p₃)
    (by rw [← hφ_p1]; exact hpair x₂ hx₂X p₁ hp₁ hx₂p₁)
    (by rw [← hφ_p2]; exact hpair x₂ hx₂X p₂ hp₂ hx₂p₂)
    (by rw [← hφ_p3]; exact hpair x₂ hx₂X p₃ hp₃ hx₂p₃)
    (hpair x₁ hx₁X x₂ hx₂X hx21.symm)

end OMA.Proof_arxiv_2511_03668_R1_H1

theorem OMA.solution : OMA.R_arxiv_2511_03668_R1.H1 := by
  intro X hcard ⟨a, b, h2⟩
  exact OMA.Proof_arxiv_2511_03668_R1_H1.kelly_two_distance_plane X hcard a b h2
