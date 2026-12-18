import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Hadamard.HadamardConjecture.R2.H2.R1.H1`

We prove the **Goethals–Seidel (1970) Construction Theorem**:
1. For any `n ≠ 0` and `x : ZMod n → ℝ`, define the circulant matrix `circ x i j := x (j - i)`
   and the back-circulant involution `revMat n i j := if i + j = 0 then 1 else 0` on `ZMod n`.
2. Establish the algebraic identities:
   - Circulant matrices commute (`circ x * circ y = circ y * circ x`) and satisfy
     `(circ x).transpose = circ (fun t => x (-t))`.
   - `(revMat n).transpose = revMat n`, `revMat n * revMat n = 1`, and
     `revMat n * circ x * revMat n = (circ x).transpose`, giving symmetry of `circ x * revMat n`,
     `(circ x * revMat n) * (circ y * revMat n) = circ x * (circ y).transpose`, and
     `(circ x * revMat n) * (circ y).transpose = circ y * (circ x * revMat n)`.
   - `(circ x * (circ x).transpose) i j = ∑ t : ZMod n, x t * x (t + (i - j))`.
3. Form the `4 × 4` Goethals–Seidel block matrix `G` on `Fin 4 × ZMod n` from `A = circ a`,
   `B = circ b`, `C = circ c`, `D = circ d` and verify `G * G.transpose = (4 * n) • 1` on all
   16 blocks.
4. Reindex `G.transpose` via `Fin (4 * n) ≃ Fin 4 × ZMod n` to obtain
   `M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ` satisfying `Hadamard.IsHadamard' M`.
-/

private def circ {n : ℕ} (x : ZMod n → ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j => x (j - i)

private def revMat (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j => if i + j = 0 then 1 else 0

private lemma neg_mem_pm_one {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) :
    -x ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · right; rfl
  · left; norm_num

private lemma circ_transpose {n : ℕ} (x : ZMod n → ℝ) :
    (circ x).transpose = circ (fun t => x (-t)) := by
  ext i j
  simp only [Matrix.transpose_apply, circ, Matrix.of_apply, neg_sub]

private lemma circ_neg_transpose {n : ℕ} (x : ZMod n → ℝ) :
    (circ (fun t => x (-t))).transpose = circ x := by
  rw [← circ_transpose x, Matrix.transpose_transpose]

private lemma circ_mul_comm {n : ℕ} [NeZero n] (x y : ZMod n → ℝ) :
    circ x * circ y = circ y * circ x := by
  ext i j
  simp only [Matrix.mul_apply, circ, Matrix.of_apply]
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun k => i + j - k
      invFun := fun k => i + j - k
      left_inv := fun k => by dsimp only; ring
      right_inv := fun k => by dsimp only; ring }
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; ring
  have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; ring
  rw [h1, h2, mul_comm]

private lemma circ_transpose_mul_self {n : ℕ} [NeZero n] (x : ZMod n → ℝ) :
    circ (fun t => x (-t)) * circ x = circ x * (circ x).transpose := by
  rw [circ_mul_comm, ← circ_transpose x]

private lemma revMat_transpose (n : ℕ) : (revMat n).transpose = revMat n := by
  ext i j
  simp only [Matrix.transpose_apply, revMat, Matrix.of_apply, add_comm]

private lemma mul_revMat_apply {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (i j : ZMod n) : (M * revMat n) i j = M i (-j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
  · simp only [revMat, Matrix.of_apply, neg_add_cancel, ↓reduceIte, mul_one]
  · intro k _ hk
    have hne : k + j ≠ 0 := fun h => hk (by
      calc k = (k + j) - j := by abel
        _ = 0 - j := by rw [h]
        _ = -j := zero_sub j)
    simp only [revMat, Matrix.of_apply, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (-j)) h

private lemma revMat_mul_apply {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (i j : ZMod n) : (revMat n * M) i j = M (-i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
  · simp only [revMat, Matrix.of_apply, add_neg_cancel, ↓reduceIte, one_mul]
  · intro k _ hk
    have hne : i + k ≠ 0 := fun h => hk (by
      calc k = (i + k) - i := by abel
        _ = 0 - i := by rw [h]
        _ = -i := zero_sub i)
    simp only [revMat, Matrix.of_apply, if_neg hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (-i)) h

private lemma revMat_mul_revMat (n : ℕ) [NeZero n] : revMat n * revMat n = 1 := by
  ext i j
  rw [revMat_mul_apply, revMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [neg_add_cancel, if_pos rfl, if_pos rfl]
  · have hne : -i + j ≠ 0 := fun h => hij (by
      calc i = i + (-i + j) := by rw [h, add_zero]
        _ = j := by abel)
    rw [if_neg hne, if_neg hij]

private lemma revMat_mul_circ_mul_revMat {n : ℕ} [NeZero n] (x : ZMod n → ℝ) :
    revMat n * circ x * revMat n = (circ x).transpose := by
  ext i j
  rw [mul_revMat_apply, revMat_mul_apply]
  simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
  congr 1
  abel

private lemma circ_mul_revMat_transpose {n : ℕ} [NeZero n] (x : ZMod n → ℝ) :
    (circ x * revMat n).transpose = circ x * revMat n := by
  rw [Matrix.transpose_mul, revMat_transpose, ← revMat_mul_circ_mul_revMat x,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, revMat_mul_revMat, Matrix.one_mul]

private lemma circ_mul_revMat_mul {n : ℕ} [NeZero n] (x y : ZMod n → ℝ) :
    (circ x * revMat n) * (circ y * revMat n) = circ x * (circ y).transpose := by
  calc (circ x * revMat n) * (circ y * revMat n)
      = circ x * (revMat n * circ y * revMat n) := by simp only [Matrix.mul_assoc]
    _ = circ x * (circ y).transpose := by rw [revMat_mul_circ_mul_revMat]

private lemma circ_mul_revMat_mul_transpose {n : ℕ} [NeZero n] (x y : ZMod n → ℝ) :
    (circ x * revMat n) * (circ y).transpose = circ y * (circ x * revMat n) := by
  calc (circ x * revMat n) * (circ y).transpose
      = (circ x * revMat n) * (revMat n * circ y * revMat n) := by
          rw [revMat_mul_circ_mul_revMat]
    _ = circ x * (revMat n * revMat n) * circ y * revMat n := by
          simp only [Matrix.mul_assoc]
    _ = (circ x * circ y) * revMat n := by rw [revMat_mul_revMat, Matrix.mul_one]
    _ = (circ y * circ x) * revMat n := by rw [circ_mul_comm]
    _ = circ y * (circ x * revMat n) := by rw [Matrix.mul_assoc]

private lemma circ_mul_transpose_apply {n : ℕ} [NeZero n] (x : ZMod n → ℝ)
    (i j : ZMod n) :
    (circ x * (circ x).transpose) i j = ∑ t : ZMod n, x t * x (t + (i - j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun k => k - i
      invFun := fun t => t + i
      left_inv := fun k => by dsimp only; ring
      right_inv := fun t => by dsimp only; ring }
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; ring
  rw [h1]
  rfl

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R2_H2_R1.H1 := by
  intro n _ a b c d ha hb hc hd hauto
  let R := revMat n
  let block : Fin 4 → Fin 4 → Matrix (ZMod n) (ZMod n) ℝ := fun r s =>
    match r, s with
    | 0, 0 => circ a
    | 0, 1 => circ b * R
    | 0, 2 => circ c * R
    | 0, 3 => circ d * R
    | 1, 0 => -(circ b * R)
    | 1, 1 => circ a
    | 1, 2 => -(circ (fun t => d (-t)) * R)
    | 1, 3 => circ (fun t => c (-t)) * R
    | 2, 0 => -(circ c * R)
    | 2, 1 => circ (fun t => d (-t)) * R
    | 2, 2 => circ a
    | 2, 3 => -(circ (fun t => b (-t)) * R)
    | 3, 0 => -(circ d * R)
    | 3, 1 => -(circ (fun t => c (-t)) * R)
    | 3, 2 => circ (fun t => b (-t)) * R
    | 3, 3 => circ a
  let G : Matrix (Fin 4 × ZMod n) (Fin 4 × ZMod n) ℝ :=
    Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hG_ent : ∀ p q : Fin 4 × ZMod n, G p q ∈ ({1, -1} : Finset ℝ) := by
    rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [G, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, mul_revMat_apply, R, circ, Matrix.of_apply]
    · exact ha _
    · exact hb _
    · exact hc _
    · exact hd _
    · exact neg_mem_pm_one (hb _)
    · exact ha _
    · exact neg_mem_pm_one (hd _)
    · exact hc _
    · exact neg_mem_pm_one (hc _)
    · exact hd _
    · exact ha _
    · exact neg_mem_pm_one (hb _)
    · exact neg_mem_pm_one (hd _)
    · exact neg_mem_pm_one (hc _)
    · exact hb _
    · exact ha _
  have hsum_block : ∀ r s : Fin 4,
      block r 0 * (block s 0).transpose + block r 1 * (block s 1).transpose +
      block r 2 * (block s 2).transpose + block r 3 * (block s 3).transpose =
        if r = s then
          circ a * (circ a).transpose + circ b * (circ b).transpose +
          circ c * (circ c).transpose + circ d * (circ d).transpose
        else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, R,
        circ_mul_revMat_transpose, circ_mul_revMat_mul, circ_mul_revMat_mul_transpose,
        circ_neg_transpose, circ_transpose_mul_self]
    · rfl
    · rw [if_neg (by decide), circ_mul_comm c d]; abel
    · rw [if_neg (by decide), circ_mul_comm b d]; abel
    · rw [if_neg (by decide), circ_mul_comm b c]; abel
    · rw [if_neg (by decide), circ_transpose c, circ_transpose d,
        circ_mul_comm (fun t => d (-t)) (fun t => c (-t))]
      abel
    · rw [if_pos trivial]; abel
    · rw [if_neg (by decide), circ_transpose c, circ_mul_comm b (fun t => c (-t))]; abel
    · rw [if_neg (by decide), circ_transpose d, circ_mul_comm b (fun t => d (-t))]; abel
    · rw [if_neg (by decide), circ_transpose b, circ_transpose d,
        circ_mul_comm (fun t => d (-t)) (fun t => b (-t))]
      abel
    · rw [if_neg (by decide), circ_transpose b, circ_mul_comm c (fun t => b (-t))]; abel
    · rw [if_pos trivial]; abel
    · rw [if_neg (by decide), circ_transpose d, circ_mul_comm c (fun t => d (-t))]; abel
    · rw [if_neg (by decide), circ_transpose b, circ_transpose c,
        circ_mul_comm (fun t => c (-t)) (fun t => b (-t))]
      abel
    · rw [if_neg (by decide), circ_transpose b, circ_mul_comm d (fun t => b (-t))]; abel
    · rw [if_neg (by decide), circ_transpose c, circ_mul_comm d (fun t => c (-t))]; abel
    · rw [if_pos trivial]; abel
  have hGG : ∀ u v : Fin 4 × ZMod n,
      (G * G.transpose) u v = if u = v then (4 * (n : ℝ)) else 0 := by
    rintro ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (G * G.transpose) (r, i) (s, j) =
        (block r 0 * (block s 0).transpose + block r 1 * (block s 1).transpose +
         block r 2 * (block s 2).transpose + block r 3 * (block s 3).transpose) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, circ_mul_transpose_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        hauto (i - j)]
      by_cases hij : i = j
      · subst hij
        rw [sub_self, if_pos rfl, if_pos rfl]
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply]
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let e : Fin (4 * n) ≃ Fin 4 × ZMod n := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ := G.transpose.submatrix e e
  refine ⟨M, ?_, ?_⟩
  · intro p q
    exact hG_ent (e q) (e p)
  · ext p q
    simp only [M]
    rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_apply, hGG (e p) (e q), Matrix.natCast_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl, if_pos rfl]
      push_cast
      rfl
    · rw [if_neg (fun h => hpq (e.injective h)), if_neg hpq]
      ring
