import OMAReductions.R_arxiv_2303_15610_R1

-- Credit: @dynamicwebpaige

/-!
# Crossing-Free Hamiltonian Cycles and Paths in Straight-Line Simple Drawings

Proof of `OMA.R_arxiv_2303_15610_R1.H1`.

For every straight-line simple drawing `D` on `n ≥ 4` vertices:
1. Define the explicit Euclidean distance `euclDist` on `Plane = ℝ × ℝ` and prove the
   strict uncrossing inequality (`strict_uncross_ineq`): if two segments `AB` and `CD` meet
   in a single point `q` lying in both open segments, then
   `euclDist A C + euclDist B D < euclDist A B + euclDist C D`.
2. Define the 2-opt segment-reversal involution `revSeg n i j` reversing indices `[i + 1, j]`
   and establish exact length-change identities for both `cycleLen` and `pathLen`.
3. A permutation minimizing `cycleLen D` over `Equiv.Perm (Fin n)` yields a crossing-free
   Hamiltonian cycle; a permutation minimizing `pathLen D` among permutations mapping
   `0 ↦ a` and `n - 1 ↦ b` yields a crossing-free Hamiltonian path between `a` and `b`.
-/

open OMA.S_arxiv_2303_15610 OMA.R_arxiv_2303_15610_R1

private noncomputable def euclDist (x y : Plane) : ℝ :=
  Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

private lemma euclDist_nonneg (x y : Plane) : 0 ≤ euclDist x y :=
  Real.sqrt_nonneg _

private lemma euclDist_symm (x y : Plane) : euclDist x y = euclDist y x := by
  unfold euclDist
  congr 1
  ring

private lemma euclDist_sq (x y : Plane) :
    euclDist x y ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  unfold euclDist
  exact Real.sq_sqrt (by positivity)

private lemma euclDist_triangle (x y z : Plane) :
    euclDist x z ≤ euclDist x y + euclDist y z := by
  have h1 : 0 ≤ euclDist x y := euclDist_nonneg x y
  have h2 : 0 ≤ euclDist y z := euclDist_nonneg y z
  have h3 : 0 ≤ euclDist x z := euclDist_nonneg x z
  have hsq1 : euclDist x y ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := euclDist_sq x y
  have hsq2 : euclDist y z ^ 2 = (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 := euclDist_sq y z
  have hsq3 : euclDist x z ^ 2 = (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 := euclDist_sq x z
  have hcs_sq :
      ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 ≤
        (euclDist x y * euclDist y z) ^ 2 := by
    have hlag :
        ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 +
          ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1)) ^ 2 =
        ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) := by
      ring
    have hmul : (euclDist x y * euclDist y z) ^ 2 = euclDist x y ^ 2 * euclDist y z ^ 2 := by
      ring
    rw [hmul, hsq1, hsq2]
    nlinarith [sq_nonneg ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1))]
  have hcs :
      (x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2) ≤ euclDist x y * euclDist y z := by
    nlinarith [mul_nonneg h1 h2]
  have hsq_le : euclDist x z ^ 2 ≤ (euclDist x y + euclDist y z) ^ 2 := by
    have hsum :
        (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 =
          ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) + ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) +
            2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) := by
      ring
    nlinarith
  nlinarith

private lemma euclDist_triangle_strict (x y z : Plane)
    (hnc : (x.1 - y.1) * (y.2 - z.2) ≠ (x.2 - y.2) * (y.1 - z.1)) :
    euclDist x z < euclDist x y + euclDist y z := by
  have h1 : 0 ≤ euclDist x y := euclDist_nonneg x y
  have h2 : 0 ≤ euclDist y z := euclDist_nonneg y z
  have h3 : 0 ≤ euclDist x z := euclDist_nonneg x z
  have hsq1 : euclDist x y ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := euclDist_sq x y
  have hsq2 : euclDist y z ^ 2 = (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 := euclDist_sq y z
  have hsq3 : euclDist x z ^ 2 = (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 := euclDist_sq x z
  have hcross_pos : 0 < ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hnc)
  have hcs_sq :
      ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 <
        (euclDist x y * euclDist y z) ^ 2 := by
    have hlag :
        ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 +
          ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1)) ^ 2 =
        ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) := by
      ring
    have hmul : (euclDist x y * euclDist y z) ^ 2 = euclDist x y ^ 2 * euclDist y z ^ 2 := by
      ring
    rw [hmul, hsq1, hsq2]
    nlinarith
  have hcs :
      (x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2) < euclDist x y * euclDist y z := by
    nlinarith [mul_nonneg h1 h2]
  have hsq_lt : euclDist x z ^ 2 < (euclDist x y + euclDist y z) ^ 2 := by
    have hsum :
        (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 =
          ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) + ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) +
            2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) := by
      ring
    nlinarith
  nlinarith

private lemma euclDist_add_of_mem_openSegment {A B q : Plane}
    (hq : q ∈ openSegment ℝ A B) :
    euclDist A q + euclDist q B = euclDist A B := by
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  have ha1 : a = 1 - b := by linarith
  have hb1 : b = 1 - a := by linarith
  have h1 : euclDist A (a • A + b • B) = b * euclDist A B := by
    unfold euclDist
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (A.1 - (a * A.1 + b * B.1)) ^ 2 + (A.2 - (a * A.2 + b * B.2)) ^ 2 =
        b ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by rw [ha1]; ring]
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have h2 : euclDist (a • A + b • B) B = a * euclDist A B := by
    unfold euclDist
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (a * A.1 + b * B.1 - B.1) ^ 2 + (a * A.2 + b * B.2 - B.2) ^ 2 =
        a ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by rw [hb1]; ring]
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [h1, h2, ← add_mul, show b + a = 1 by linarith, one_mul]

private lemma noncollinear_of_subsingleton_inter {A B C D' q : Plane}
    (hAB : A ≠ B) (hCD : C ≠ D')
    (hqAB : q ∈ openSegment ℝ A B) (hqCD : q ∈ openSegment ℝ C D')
    (hsub : (segment ℝ A B ∩ segment ℝ C D').Subsingleton) :
    (A.1 - q.1) * (q.2 - C.2) ≠ (A.2 - q.2) * (q.1 - C.1) := by
  rcases hqAB with ⟨a, b, ha, hb, hab, hq1⟩
  rcases hqCD with ⟨c, d, hc, hd, hcd, hq2⟩
  intro hcol
  have hq1_1 : a * A.1 + b * B.1 = q.1 := by simpa using congrArg Prod.fst hq1
  have hq1_2 : a * A.2 + b * B.2 = q.2 := by simpa using congrArg Prod.snd hq1
  have hq2_1 : c * C.1 + d * D'.1 = q.1 := by simpa using congrArg Prod.fst hq2
  have hq2_2 : c * C.2 + d * D'.2 = q.2 := by simpa using congrArg Prod.snd hq2
  have ha1 : a = 1 - b := by linarith
  have hc1 : c = 1 - d := by linarith
  have hAq1 : A.1 - q.1 = b * (A.1 - B.1) := by rw [← hq1_1, ha1]; ring
  have hAq2 : A.2 - q.2 = b * (A.2 - B.2) := by rw [← hq1_2, ha1]; ring
  have hqC1 : q.1 - C.1 = d * (D'.1 - C.1) := by rw [← hq2_1, hc1]; ring
  have hqC2 : q.2 - C.2 = d * (D'.2 - C.2) := by rw [← hq2_2, hc1]; ring
  have hdet : (A.1 - B.1) * (D'.2 - C.2) = (A.2 - B.2) * (D'.1 - C.1) := by
    have hbd : 0 < b * d := mul_pos hb hd
    have hprod : b * d * ((A.1 - B.1) * (D'.2 - C.2) - (A.2 - B.2) * (D'.1 - C.1)) = 0 := by
      rw [hAq1, hAq2, hqC1, hqC2] at hcol
      linarith
    have hzero : (A.1 - B.1) * (D'.2 - C.2) - (A.2 - B.2) * (D'.1 - C.1) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hbd.ne'
    linarith
  have hscale : ∃ r : ℝ, D'.1 - C.1 = r * (A.1 - B.1) ∧ D'.2 - C.2 = r * (A.2 - B.2) := by
    by_cases hx : A.1 - B.1 = 0
    · have hy : A.2 - B.2 ≠ 0 := by
        intro hy0
        apply hAB
        exact Prod.ext (by linarith) (by linarith)
      have hDC1 : D'.1 - C.1 = 0 := by
        have hzero : (A.2 - B.2) * (D'.1 - C.1) = 0 := by
          rw [hx, zero_mul] at hdet
          exact hdet.symm
        exact (mul_eq_zero.mp hzero).resolve_left hy
      refine ⟨(D'.2 - C.2) / (A.2 - B.2), ?_, ?_⟩
      · rw [hx, mul_zero, hDC1]
      · exact (div_mul_cancel₀ _ hy).symm
    · refine ⟨(D'.1 - C.1) / (A.1 - B.1), ?_, ?_⟩
      · exact (div_mul_cancel₀ _ hx).symm
      · field_simp [hx]
        linarith [hdet]
  obtain ⟨r, hr1, hr2⟩ := hscale
  have hr0 : r ≠ 0 := by
    intro hr
    apply hCD
    rw [hr, zero_mul] at hr1 hr2
    exact Prod.ext (by linarith) (by linarith)
  let ε : ℝ := min b (|r| * min c d)
  have hε_pos : 0 < ε := lt_min hb (mul_pos (abs_pos.mpr hr0) (lt_min hc hd))
  have hε_le_b : ε ≤ b := min_le_left _ _
  have hε_le_r : ε ≤ |r| * min c d := min_le_right _ _
  have hdiv_abs : |ε / r| ≤ min c d := by
    rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ (abs_pos.mpr hr0)]
    linarith
  have hdiv_ge : -(min c d) ≤ ε / r := (abs_le.mp hdiv_abs).1
  have hdiv_le : ε / r ≤ min c d := (abs_le.mp hdiv_abs).2
  let q' : Plane := (q.1 + ε * (A.1 - B.1), q.2 + ε * (A.2 - B.2))
  have hq'_AB : q' ∈ segment ℝ A B := by
    refine ⟨a + ε, b - ε, by linarith, by linarith, by linarith, ?_⟩
    apply Prod.ext <;>
      simp only [q', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      linarith
  have hq'_CD : q' ∈ segment ℝ C D' := by
    have hmc : min c d ≤ c := min_le_left c d
    have hmd : min c d ≤ d := min_le_right c d
    refine ⟨c - ε / r, d + ε / r, by linarith, by linarith, by linarith, ?_⟩
    apply Prod.ext
    · simp only [q', Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hterm : (ε / r) * (D'.1 - C.1) = ε * (A.1 - B.1) := by
        rw [hr1]
        field_simp [hr0]
      linarith
    · simp only [q', Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hterm : (ε / r) * (D'.2 - C.2) = ε * (A.2 - B.2) := by
        rw [hr2]
        field_simp [hr0]
      linarith
  have hq_mem : q ∈ segment ℝ A B ∩ segment ℝ C D' :=
    ⟨⟨a, b, ha.le, hb.le, hab, hq1⟩, ⟨c, d, hc.le, hd.le, hcd, hq2⟩⟩
  have hqq' : q' = q := hsub ⟨hq'_AB, hq'_CD⟩ hq_mem
  have h1 : ε * (A.1 - B.1) = 0 := by
    have := congrArg Prod.fst hqq'
    dsimp [q'] at this
    linarith
  have h2 : ε * (A.2 - B.2) = 0 := by
    have := congrArg Prod.snd hqq'
    dsimp [q'] at this
    linarith
  have hA1 : A.1 - B.1 = 0 := (mul_eq_zero.mp h1).resolve_left hε_pos.ne'
  have hA2 : A.2 - B.2 = 0 := (mul_eq_zero.mp h2).resolve_left hε_pos.ne'
  exact hAB (Prod.ext (by linarith) (by linarith))

private lemma strict_uncross_ineq {A B C D' q : Plane}
    (hAB : A ≠ B) (hCD : C ≠ D')
    (hqAB : q ∈ openSegment ℝ A B) (hqCD : q ∈ openSegment ℝ C D')
    (hsub : (segment ℝ A B ∩ segment ℝ C D').Subsingleton) :
    euclDist A C + euclDist B D' < euclDist A B + euclDist C D' := by
  have hnc := noncollinear_of_subsingleton_inter hAB hCD hqAB hqCD hsub
  have hAC : euclDist A C < euclDist A q + euclDist q C := euclDist_triangle_strict A q C hnc
  have hBD : euclDist B D' ≤ euclDist B q + euclDist q D' := euclDist_triangle B q D'
  have hAB_eq : euclDist A q + euclDist q B = euclDist A B := euclDist_add_of_mem_openSegment hqAB
  have hCD_eq : euclDist C q + euclDist q D' = euclDist C D' := euclDist_add_of_mem_openSegment hqCD
  have hBq : euclDist B q = euclDist q B := euclDist_symm B q
  have hqC : euclDist q C = euclDist C q := euclDist_symm q C
  linarith

private lemma mem_openSegment_of_mem_segment_of_ne {A B q : Plane}
    (hq : q ∈ segment ℝ A B) (hA : q ≠ A) (hB : q ≠ B) : q ∈ openSegment ℝ A B := by
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a, b, ?_, ?_, hab, rfl⟩
  · refine lt_of_le_of_ne ha ?_
    intro ha0
    apply hB
    have hb1 : b = 1 := by linarith
    simp [← ha0, hb1]
  · refine lt_of_le_of_ne hb ?_
    intro hb0
    apply hA
    have ha1 : a = 1 := by linarith
    simp [← hb0, ha1]

private lemma crossing_uncross_ineq {n : ℕ} (D : Drawing n)
    (hstr : ∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v))
    {e f : Edge n} (hef : e ≠ f) {u₁ u₂ v₁ v₂ : Fin n}
    (he : e.val = s(u₁, u₂)) (hf : f.val = s(v₁, v₂))
    {t u : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) (hu : (u : ℝ) ∈ Set.Ioo 0 1)
    (hcross : D.edge e t = D.edge f u) :
    euclDist (D.vertex u₁) (D.vertex v₁) + euclDist (D.vertex u₂) (D.vertex v₂) <
      euclDist (D.vertex u₁) (D.vertex u₂) + euclDist (D.vertex v₁) (D.vertex v₂) := by
  have hre : Set.range (D.edge e) = segment ℝ (D.vertex u₁) (D.vertex u₂) := hstr e u₁ u₂ he
  have hrf : Set.range (D.edge f) = segment ℝ (D.vertex v₁) (D.vertex v₂) := hstr f v₁ v₂ hf
  have hu12 : u₁ ≠ u₂ := by
    intro h
    apply e.property
    rw [he, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have hv12 : v₁ ≠ v₂ := by
    intro h
    apply f.property
    rw [hf, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have hAB : D.vertex u₁ ≠ D.vertex u₂ := fun h => hu12 (D.distinctVertices h)
  have hCD : D.vertex v₁ ≠ D.vertex v₂ := fun h => hv12 (D.distinctVertices h)
  have hqAB_seg : D.edge e t ∈ segment ℝ (D.vertex u₁) (D.vertex u₂) := hre ▸ ⟨t, rfl⟩
  have hqCD_seg : D.edge e t ∈ segment ℝ (D.vertex v₁) (D.vertex v₂) := hrf ▸ ⟨u, hcross.symm⟩
  have hqAB : D.edge e t ∈ openSegment ℝ (D.vertex u₁) (D.vertex u₂) :=
    mem_openSegment_of_mem_segment_of_ne hqAB_seg
      (D.avoidsVertices e t ht u₁) (D.avoidsVertices e t ht u₂)
  have hqCD : D.edge e t ∈ openSegment ℝ (D.vertex v₁) (D.vertex v₂) :=
    mem_openSegment_of_mem_segment_of_ne hqCD_seg
      (by rw [hcross]; exact D.avoidsVertices f u hu v₁)
      (by rw [hcross]; exact D.avoidsVertices f u hu v₂)
  have hsub :
      (segment ℝ (D.vertex u₁) (D.vertex u₂) ∩
        segment ℝ (D.vertex v₁) (D.vertex v₂)).Subsingleton := by
    rw [← hre, ← hrf]
    exact D.atMostOneMeeting e f hef
  exact strict_uncross_ineq hAB hCD hqAB hqCD hsub

private def revSegFun (n i j : ℕ) (hjn : j < n) (k : Fin n) : Fin n :=
  if h : i + 1 ≤ k.val ∧ k.val ≤ j then
    ⟨i + 1 + j - k.val, by omega⟩
  else
    k

private lemma revSegFun_involutive (n i j : ℕ) (hjn : j < n) (k : Fin n) :
    revSegFun n i j hjn (revSegFun n i j hjn k) = k := by
  unfold revSegFun
  split_ifs with h1 h2
  · apply Fin.ext
    dsimp
    omega
  · exfalso
    dsimp at h2
    omega
  · rfl

private def revSeg (n i j : ℕ) (hjn : j < n) : Equiv.Perm (Fin n) where
  toFun := revSegFun n i j hjn
  invFun := revSegFun n i j hjn
  left_inv := revSegFun_involutive n i j hjn
  right_inv := revSegFun_involutive n i j hjn

private def edgeRevFun (m i j : ℕ) (hjm : j ≤ m) (k : Fin m) : Fin m :=
  if h : i + 1 ≤ k.val ∧ k.val < j then
    ⟨i + j - k.val, by omega⟩
  else
    k

private lemma edgeRevFun_involutive (m i j : ℕ) (hjm : j ≤ m) (k : Fin m) :
    edgeRevFun m i j hjm (edgeRevFun m i j hjm k) = k := by
  unfold edgeRevFun
  split_ifs with h1 h2
  · apply Fin.ext
    dsimp
    omega
  · exfalso
    dsimp at h2
    omega
  · rfl

private def edgeRevPerm (m i j : ℕ) (hjm : j ≤ m) : Equiv.Perm (Fin m) where
  toFun := edgeRevFun m i j hjm
  invFun := edgeRevFun m i j hjm
  left_inv := edgeRevFun_involutive m i j hjm
  right_inv := edgeRevFun_involutive m i j hjm

private lemma sum_add_eq_of_perm_match {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℝ) (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (hσa : σ a = a) (hσb : σ b = b)
    (hmatch : ∀ k, k ≠ a → k ≠ b → f k = g (σ k)) :
    (∑ k, f k) + (g a + g b) = (∑ k, g k) + (f a + f b) := by
  have hsum_g : ∑ k, g k = ∑ k, g (σ k) := (Equiv.sum_comp σ g).symm
  rw [hsum_g]
  have h1 := Finset.add_sum_erase Finset.univ (fun k => f k - g (σ k)) (Finset.mem_univ a)
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun k => f k - g (σ k)) hb
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b, (f k - g (σ k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    rw [hmatch k hk.2.1 hk.1, sub_self]
  rw [hzero, add_zero] at h2
  rw [← h2, hσa, hσb] at h1
  rw [Finset.sum_sub_distrib] at h1
  linarith

private noncomputable def cycleLen {n : ℕ} (D : Drawing n) (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n,
    euclDist (D.vertex (p k))
      (D.vertex (p ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩))

private noncomputable def pathLen {n : ℕ} (D : Drawing n) (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin (n - 1),
    euclDist (D.vertex (p ⟨k.val, by omega⟩)) (D.vertex (p ⟨k.val + 1, by omega⟩))

private lemma cycleLen_revSeg {n : ℕ} (D : Drawing n) (p : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) :
    cycleLen D ((revSeg n i j hjn).trans p) +
      (euclDist (D.vertex (p ⟨i, by omega⟩))
          (D.vertex (p ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩)) +
       euclDist (D.vertex (p ⟨j, hjn⟩))
          (D.vertex (p ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩))) =
    cycleLen D p +
      (euclDist (D.vertex (p ⟨i, by omega⟩)) (D.vertex (p ⟨j, hjn⟩)) +
       euclDist (D.vertex (p ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩))
          (D.vertex (p ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩))) := by
  let r : Equiv.Perm (Fin n) := revSeg n i j hjn
  let σ : Equiv.Perm (Fin n) := edgeRevPerm n i j (le_of_lt hjn)
  let fi : Fin n := ⟨i, by omega⟩
  let fj : Fin n := ⟨j, hjn⟩
  let f : Fin n → ℝ := fun k =>
    euclDist (D.vertex (p (r k)))
      (D.vertex (p (r ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)))
  let g : Fin n → ℝ := fun k =>
    euclDist (D.vertex (p k))
      (D.vertex (p ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩))
  have hne : fi ≠ fj := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [fi, fj] at hv
    omega
  have hσi : σ fi = fi := by
    apply Fin.ext
    simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun, fi]
    split_ifs with h
    · omega
    · rfl
  have hσj : σ fj = fj := by
    apply Fin.ext
    simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun, fj]
    split_ifs with h
    · omega
    · rfl
  have hri : r fi = fi := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun, fi]
    split_ifs with h
    · omega
    · rfl
  have hri1 : r ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ = fj := by
    apply Fin.ext
    have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun, fj, hmod]
    split_ifs with h
    · dsimp; omega
    · omega
  have hrj : r fj = ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun, fj, hmod]
    split_ifs with h
    · dsimp; omega
    · omega
  have hrj1 :
      r ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · exfalso
      have hle : j + 1 ≤ n := hjn
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · rw [heq, Nat.mod_self] at h; omega
    · rfl
  have hmatch : ∀ k : Fin n, k ≠ fi → k ≠ fj → f k = g (σ k) := by
    intro k hki hkj
    have hki' : k.val ≠ i := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j := fun h => hkj (Fin.ext h)
    by_cases hmid : i + 1 ≤ k.val ∧ k.val < j
    · have hσk : σ k = ⟨i + j - k.val, by omega⟩ := by
        apply Fin.ext
        simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun]
        rw [dif_pos hmid]
      have hrk : r k = ⟨((σ k).val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (σ k).isLt)⟩ := by
        apply Fin.ext
        dsimp only
        have hlt1 : (σ k).val + 1 < n := by rw [hσk]; dsimp; omega
        rw [Nat.mod_eq_of_lt hlt1, hσk]
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_pos ⟨hmid.1, le_of_lt hmid.2⟩]
        dsimp
        omega
      have hrk1 :
          r ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = σ k := by
        apply Fin.ext
        have hmod : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hσk]
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun, hmod]
        rw [dif_pos ⟨by omega, by omega⟩]
        dsimp
        omega
      dsimp only [f, g]
      rw [hrk, hrk1, euclDist_symm]
    · have hσk : σ k = k := by
        apply Fin.ext
        simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun]
        rw [dif_neg hmid]
      have hrk : r k = k := by
        apply Fin.ext
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_neg (by omega)]
      have hrk1 :
          r ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ =
            ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
        apply Fin.ext
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        split_ifs with h
        · exfalso
          have hle : k.val + 1 ≤ n := k.isLt
          rcases lt_or_eq_of_le hle with hlt | heq
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · rw [heq, Nat.mod_self] at h; omega
        · rfl
      dsimp only [f, g]
      rw [hσk, hrk, hrk1]
  have hsum := sum_add_eq_of_perm_match f g σ hne hσi hσj hmatch
  have hfi : f fi = euclDist (D.vertex (p fi)) (D.vertex (p fj)) := by
    dsimp only [f]
    rw [hri, hri1]
  have hfj :
      f fj = euclDist (D.vertex (p ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩))
        (D.vertex (p ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
    dsimp only [f]
    rw [hrj, hrj1]
  simpa only [cycleLen, f, g, r, fi, fj, hfi, hfj, Equiv.trans_apply] using hsum

private lemma pathLen_revSeg {n : ℕ} (D : Drawing n) (p : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j + 1 < n) :
    pathLen D ((revSeg n i j (by omega)).trans p) +
      (euclDist (D.vertex (p ⟨i, by omega⟩)) (D.vertex (p ⟨i + 1, by omega⟩)) +
       euclDist (D.vertex (p ⟨j, by omega⟩)) (D.vertex (p ⟨j + 1, hjn⟩))) =
    pathLen D p +
      (euclDist (D.vertex (p ⟨i, by omega⟩)) (D.vertex (p ⟨j, by omega⟩)) +
       euclDist (D.vertex (p ⟨i + 1, by omega⟩)) (D.vertex (p ⟨j + 1, hjn⟩))) := by
  let r : Equiv.Perm (Fin n) := revSeg n i j (by omega)
  let σ : Equiv.Perm (Fin (n - 1)) := edgeRevPerm (n - 1) i j (by omega)
  let fi : Fin (n - 1) := ⟨i, by omega⟩
  let fj : Fin (n - 1) := ⟨j, by omega⟩
  let f : Fin (n - 1) → ℝ := fun k =>
    euclDist (D.vertex (p (r ⟨k.val, by omega⟩))) (D.vertex (p (r ⟨k.val + 1, by omega⟩)))
  let g : Fin (n - 1) → ℝ := fun k =>
    euclDist (D.vertex (p ⟨k.val, by omega⟩)) (D.vertex (p ⟨k.val + 1, by omega⟩))
  have hne : fi ≠ fj := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [fi, fj] at hv
    omega
  have hσi : σ fi = fi := by
    apply Fin.ext
    simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun, fi]
    split_ifs with h
    · omega
    · rfl
  have hσj : σ fj = fj := by
    apply Fin.ext
    simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun, fj]
    split_ifs with h
    · omega
    · rfl
  have hri : r ⟨i, by omega⟩ = ⟨i, by omega⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · omega
    · rfl
  have hri1 : r ⟨i + 1, by omega⟩ = ⟨j, by omega⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · dsimp; omega
    · omega
  have hrj : r ⟨j, by omega⟩ = ⟨i + 1, by omega⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · dsimp; omega
    · omega
  have hrj1 : r ⟨j + 1, hjn⟩ = ⟨j + 1, hjn⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · omega
    · rfl
  have hmatch : ∀ k : Fin (n - 1), k ≠ fi → k ≠ fj → f k = g (σ k) := by
    intro k hki hkj
    have hki' : k.val ≠ i := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j := fun h => hkj (Fin.ext h)
    by_cases hmid : i + 1 ≤ k.val ∧ k.val < j
    · have hσk : σ k = ⟨i + j - k.val, by omega⟩ := by
        apply Fin.ext
        simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun]
        rw [dif_pos hmid]
      have hrk : r ⟨k.val, by omega⟩ = ⟨(σ k).val + 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [hσk]
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_pos ⟨hmid.1, le_of_lt hmid.2⟩]
        dsimp
        omega
      have hrk1 : r ⟨k.val + 1, by omega⟩ = ⟨(σ k).val, by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [hσk]
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_pos ⟨by omega, by omega⟩]
        dsimp
        omega
      dsimp only [f, g]
      rw [hrk, hrk1, euclDist_symm]
    · have hσk : σ k = k := by
        apply Fin.ext
        simp only [σ, edgeRevPerm, Equiv.coe_fn_mk, edgeRevFun]
        rw [dif_neg hmid]
      have hrk : r ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := by
        apply Fin.ext
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_neg (by omega)]
      have hrk1 : r ⟨k.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext
        simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
        rw [dif_neg (by omega)]
      dsimp only [f, g]
      rw [hσk, hrk, hrk1]
  have hsum := sum_add_eq_of_perm_match f g σ hne hσi hσj hmatch
  have hfi : f fi = euclDist (D.vertex (p ⟨i, by omega⟩)) (D.vertex (p ⟨j, by omega⟩)) := by
    dsimp only [f, fi]
    rw [hri, hri1]
  have hfj : f fj = euclDist (D.vertex (p ⟨i + 1, by omega⟩)) (D.vertex (p ⟨j + 1, hjn⟩)) := by
    dsimp only [f, fj]
    rw [hrj, hrj1]
  simpa only [pathLen, f, g, r, fi, fj, hfi, hfj, Equiv.trans_apply] using hsum

private lemma cycle_crossing_lt_false {n : ℕ} (D : Drawing n)
    (hstr : ∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v))
    {p : Equiv.Perm (Fin n)} (hp_min : ∀ q : Equiv.Perm (Fin n), cycleLen D p ≤ cycleLen D q)
    {e f : Edge n} (hef : e ≠ f) {i₀ j₀ : Fin n} (hlt : i₀.val < j₀.val)
    (hi₀ : e.val = s(p i₀, p ⟨(i₀.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩))
    (hj₀ : f.val = s(p j₀, p ⟨(j₀.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j₀.isLt)⟩))
    {t u : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) (hu : (u : ℝ) ∈ Set.Ioo 0 1)
    (hcross : D.edge e t = D.edge f u) : False := by
  have hij : i₀.val + 1 < j₀.val := by
    by_contra hnot
    have heq : j₀.val = i₀.val + 1 := by omega
    have hnext : (⟨(i₀.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩ : Fin n) = j₀ := by
      apply Fin.ext
      dsimp
      rw [← heq, Nat.mod_eq_of_lt j₀.isLt]
    have hve : p j₀ ∈ e.val := by
      rw [hi₀, hnext]
      simp
    have hvf : p j₀ ∈ f.val := by
      rw [hj₀]
      simp
    exact adjacent_edges_no_interior_crossing D hef hve hvf t u ht hcross
  let p' : Equiv.Perm (Fin n) := (revSeg n i₀.val j₀.val j₀.isLt).trans p
  have hlen := cycleLen_revSeg D p hij j₀.isLt
  have huncross := crossing_uncross_ineq D hstr hef hi₀ hj₀ ht hu hcross
  have hle : cycleLen D p ≤ cycleLen D p' := hp_min p'
  linarith

private lemma path_crossing_lt_false {n : ℕ} (hn : 4 ≤ n) (D : Drawing n)
    (hstr : ∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v))
    {a b : Fin n} {p : Equiv.Perm (Fin n)}
    (hp0 : p ⟨0, by omega⟩ = a) (hp1 : p ⟨n - 1, by omega⟩ = b)
    (hp_min : ∀ q : Equiv.Perm (Fin n),
      q ⟨0, by omega⟩ = a → q ⟨n - 1, by omega⟩ = b → pathLen D p ≤ pathLen D q)
    {e f : Edge n} (hef : e ≠ f) {i₀ j₀ : ℕ} (hi₀_lt : i₀ + 1 < n) (hj₀_lt : j₀ + 1 < n)
    (hlt : i₀ < j₀)
    (hi₀ : e.val = s(p ⟨i₀, by omega⟩, p ⟨i₀ + 1, hi₀_lt⟩))
    (hj₀ : f.val = s(p ⟨j₀, by omega⟩, p ⟨j₀ + 1, hj₀_lt⟩))
    {t u : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) (hu : (u : ℝ) ∈ Set.Ioo 0 1)
    (hcross : D.edge e t = D.edge f u) : False := by
  have hij : i₀ + 1 < j₀ := by
    by_contra hnot
    have heq : j₀ = i₀ + 1 := by omega
    have hve : p ⟨j₀, by omega⟩ ∈ e.val := by
      rw [hi₀]
      have hfin : (⟨i₀ + 1, hi₀_lt⟩ : Fin n) = ⟨j₀, by omega⟩ := Fin.ext heq.symm
      rw [hfin]
      simp
    have hvf : p ⟨j₀, by omega⟩ ∈ f.val := by
      rw [hj₀]
      simp
    exact adjacent_edges_no_interior_crossing D hef hve hvf t u ht hcross
  let r : Equiv.Perm (Fin n) := revSeg n i₀ j₀ (by omega)
  let p' : Equiv.Perm (Fin n) := r.trans p
  have hr0 : r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · omega
    · rfl
  have hr1 : r ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp only [r, revSeg, Equiv.coe_fn_mk, revSegFun]
    split_ifs with h
    · omega
    · rfl
  have hp'0 : p' ⟨0, by omega⟩ = a := by
    change p (r ⟨0, by omega⟩) = a
    rw [hr0, hp0]
  have hp'1 : p' ⟨n - 1, by omega⟩ = b := by
    change p (r ⟨n - 1, by omega⟩) = b
    rw [hr1, hp1]
  have hlen := pathLen_revSeg D p hij hj₀_lt
  have huncross := crossing_uncross_ineq D hstr hef hi₀ hj₀ ht hu hcross
  have hle : pathLen D p ≤ pathLen D p' := hp_min p' hp'0 hp'1
  linarith

theorem OMA.solution : OMA.R_arxiv_2303_15610_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n _ D hstr
    obtain ⟨p, -, hp_min⟩ := Finset.exists_min_image Finset.univ (cycleLen D) Finset.univ_nonempty
    refine ⟨p, ?_⟩
    intro e he f hf hef t u ht hu hcross
    rcases he with ⟨i₀, hi₀⟩
    rcases hf with ⟨j₀, hj₀⟩
    have hij_ne : i₀ ≠ j₀ := by
      intro h
      apply hef
      exact Subtype.ext (by rw [hi₀, hj₀, h])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact cycle_crossing_lt_false D hstr (fun q => hp_min q (Finset.mem_univ q))
        hef hlt hi₀ hj₀ ht hu hcross
    · exact cycle_crossing_lt_false D hstr (fun q => hp_min q (Finset.mem_univ q))
        hef.symm hgt hj₀ hi₀ hu ht hcross.symm
  · intro n hn D hstr a b hab
    let S : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun q => q ⟨0, by omega⟩ = a ∧ q ⟨n - 1, by omega⟩ = b)
    have hS : S.Nonempty := by
      obtain ⟨p₀, hp₀0, hp₀1⟩ := exists_perm_endpoints (by omega) a b hab
      exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀0, hp₀1⟩⟩
    obtain ⟨p, hpS, hp_min⟩ := Finset.exists_min_image S (pathLen D) hS
    obtain ⟨-, hp0, hp1⟩ := Finset.mem_filter.mp hpS
    refine ⟨p, hp0, hp1, ?_⟩
    intro e he f hf hef t u ht hu hcross
    rcases he with ⟨i₀, hi₀_lt, hi₀⟩
    rcases hf with ⟨j₀, hj₀_lt, hj₀⟩
    have hij_ne : i₀ ≠ j₀ := by
      intro h
      apply hef
      subst h
      exact Subtype.ext (hi₀.trans hj₀.symm)
    have hmin : ∀ q : Equiv.Perm (Fin n),
        q ⟨0, by omega⟩ = a → q ⟨n - 1, by omega⟩ = b → pathLen D p ≤ pathLen D q := by
      intro q hq0 hq1
      exact hp_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0, hq1⟩)
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact path_crossing_lt_false hn D hstr hp0 hp1 hmin hef hi₀_lt hj₀_lt hlt hi₀ hj₀ ht hu hcross
    · exact path_crossing_lt_false hn D hstr hp0 hp1 hmin hef.symm hj₀_lt hi₀_lt hgt hj₀ hi₀ hu ht
        hcross.symm
