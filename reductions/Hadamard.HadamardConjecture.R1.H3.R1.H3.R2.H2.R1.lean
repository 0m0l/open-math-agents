import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2
-- The abelian Goethals–Seidel array and the row-orthogonality bridge in Section 1 are copied
-- verbatim from the merged sibling reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1
-- (author MatthewTomas); Sections 2 and 3 are new.

/-!
# The residual balanced-block step reduces back to Hadamard matrices

The step `OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2.H2` asks, at every remaining odd
`k`, for one of two balanced-block configurations on `4 * k` points. We prove:

1. **Hadamard ⇒ 9-row configuration** (`design9_of_hadamard`). From any Hadamard matrix of
   order `4 * k` with `k ≥ 4`, normalise against a fixed column `a₀`: the block of a column
   `a ≠ a₀` is the set of rows where columns `a` and `a₀` agree. Column orthogonality gives
   blocks of size `2 * k` meeting pairwise in `k` points. Row orthogonality of rows `x ≠ y`
   shows that exactly `2 * k` columns separate `x` from `y` (an even number, since `k` is odd).
   Deleting `a₀`, one separating column and seven non-separating columns leaves exactly
   `4 * k - 9` blocks that separate `x, y` an odd number (`2 * k - 1`) of times.
2. **Goethals–Seidel** (`gs_abelian`). Four `±1` sequences on `Fin k` whose periodic
   autocorrelations sum to `4 * k · δ` give a Hadamard matrix of order `4 * k`.
3. Every residual `k` satisfies `k ≥ 5`, because `k = 3` would make `4 * k - 1 = 11` prime.

So the residual step follows from two hypotheses:
* `H1`: Hadamard matrices of order `4 * k` for odd `k < 167` with `4k - 1` and `2k - 1` not
  prime powers (all such orders are classically known, being below `668`).
* `H2`: Goethals–Seidel sequences of length `k` at every residual `k ≥ 167`.
-/

open scoped BigOperators Matrix

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1

/-- Hadamard matrices at the small residual orders `4 * k` with odd `k < 167`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k → k < 167 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M

/-- Goethals–Seidel sequences: four `±1` sequences on `Fin k` with periodic autocorrelations
summing to `4 * k` at shift `0` and to `0` at every other shift, at each residual `k ≥ 167`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 167 ≤ k → k ≠ 643 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    ¬ ((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0) ∨
      (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1))) →
    (¬ ∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)) →
    ∃ seq : Fin 4 → Fin k → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin k, (∑ j : Fin 4, ∑ x : Fin k, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (k : ℝ) else 0

section GoethalsSeidel

/- ## Section 1: Goethals–Seidel array (copied from the merged sibling reduction) -/

private theorem isHadamard'_of_real_row_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℝ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin n) (Fin n) ℝ := (H.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, h]
  · change (H.submatrix e e) * (H.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hgram]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private theorem gs_abelian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hcardG : Fintype.card G = n) (seq : Fin 4 → G → ℝ)
    (hpm : ∀ j : Fin 4, ∀ g : G, seq j g = 1 ∨ seq j g = -1)
    (hauto : ∀ d : G, (∑ j : Fin 4, ∑ g : G, seq j g * seq j (g + d)) =
      if d = 0 then (4 * (n : ℝ)) else 0) :
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, Hadamard.IsHadamard' M := by
  let circ : (G → ℝ) → Matrix G G ℝ := fun x => Matrix.of fun i j => x (j - i)
  let R : Matrix G G ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hneg_pm : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> [right; left] <;> norm_num
  have hcirc_T : ∀ x : G → ℝ, (circ x)ᵀ = circ (fun t => x (-t)) := by
    intro x; ext i j; simp [circ, neg_sub]
  have hcirc_neg_T : ∀ x : G → ℝ, (circ (fun t => x (-t)))ᵀ = circ x := by
    intro x; rw [← hcirc_T x, Matrix.transpose_transpose]
  have hcirc_comm : ∀ x y : G → ℝ, circ x * circ y = circ y * circ x := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by dsimp; abel
        right_inv := fun k => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; abel
    have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; abel
    rw [h1, h2, mul_comm]
  have hcirc_T_mul : ∀ x : G → ℝ, circ (fun t => x (-t)) * circ x = circ x * (circ x)ᵀ := by
    intro x; rw [hcirc_comm (fun t => x (-t)) x, ← hcirc_T x]
  have hRT : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hmul_R : ∀ (M : Matrix G G ℝ) (i j : G), (M * R) i j = M i (-j) := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
    · simp [R]
    · intro k _ hk
      have hne : k + j ≠ 0 := fun h => hk (by
        calc k = (k + j) - j := by abel
          _ = 0 - j := by rw [h]
          _ = -j := zero_sub j)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-j)) h
  have hR_mul : ∀ (M : Matrix G G ℝ) (i j : G), (R * M) i j = M (-i) j := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
    · simp [R]
    · intro k _ hk
      have hne : i + k ≠ 0 := fun h => hk (by
        calc k = (i + k) - i := by abel
          _ = 0 - i := by rw [h]
          _ = -i := zero_sub i)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-i)) h
  have hRR : R * R = 1 := by
    ext i j
    rw [hR_mul, Matrix.one_apply]
    simp only [R, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : -i + j ≠ 0 := fun h => hij (by
        calc i = i + (-i + j) := by rw [h, add_zero]
          _ = j := by abel)
      rw [if_neg hne, if_neg hij]
  have hR_circ_R : ∀ x : G → ℝ, R * circ x * R = (circ x)ᵀ := by
    intro x; ext i j
    rw [hmul_R, hR_mul]
    simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
    congr 1; abel
  have hcirc_R_T : ∀ x : G → ℝ, (circ x * R)ᵀ = circ x * R := by
    intro x
    rw [Matrix.transpose_mul, hRT, ← hR_circ_R x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hRR, Matrix.one_mul]
  have hcirc_R_mul : ∀ x y : G → ℝ, (circ x * R) * (circ y * R) = circ x * (circ y)ᵀ := by
    intro x y
    calc (circ x * R) * (circ y * R)
        = circ x * (R * circ y * R) := by simp only [Matrix.mul_assoc]
      _ = circ x * (circ y)ᵀ := by rw [hR_circ_R]
  have hcirc_R_mul_T : ∀ x y : G → ℝ, (circ x * R) * (circ y)ᵀ = circ y * (circ x * R) := by
    intro x y
    calc (circ x * R) * (circ y)ᵀ
        = (circ x * R) * (R * circ y * R) := by rw [hR_circ_R]
      _ = circ x * (R * R) * circ y * R := by simp only [Matrix.mul_assoc]
      _ = (circ x * circ y) * R := by rw [hRR, Matrix.mul_one]
      _ = (circ y * circ x) * R := by rw [hcirc_comm]
      _ = circ y * (circ x * R) := by rw [Matrix.mul_assoc]
  have hcirc_mul_T_apply : ∀ (x : G → ℝ) (i j : G),
      (circ x * (circ x)ᵀ) i j = ∑ t : G, x t * x (t + (i - j)) := by
    intro x i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => k - i
        invFun := fun t => t + i
        left_inv := fun k => by dsimp; abel
        right_inv := fun t => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; abel
    rw [h1]; rfl
  let a := seq 0
  let b := seq 1
  let c := seq 2
  let d := seq 3
  let block : Fin 4 → Fin 4 → Matrix G G ℝ := fun r s =>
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
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hcard : Fintype.card (Fin 4 × G) = 4 * n := by
    simp [Fintype.card_prod, hcardG]
  refine isHadamard'_of_real_row_orth hcard H ?_ ?_
  · rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [H, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, hmul_R, circ, Matrix.of_apply]
    · exact hpm 0 _
    · exact hpm 1 _
    · exact hpm 2 _
    · exact hpm 3 _
    · exact hneg_pm (hpm 1 _)
    · exact hpm 0 _
    · exact hneg_pm (hpm 3 _)
    · exact hpm 2 _
    · exact hneg_pm (hpm 2 _)
    · exact hpm 3 _
    · exact hpm 0 _
    · exact hneg_pm (hpm 1 _)
    · exact hneg_pm (hpm 3 _)
    · exact hneg_pm (hpm 2 _)
    · exact hpm 1 _
    · exact hpm 0 _
  · have hsum_block : ∀ r s : Fin 4,
        block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
        block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ =
          if r = s then
            circ a * (circ a)ᵀ + circ b * (circ b)ᵀ +
            circ c * (circ c)ᵀ + circ d * (circ d)ᵀ
          else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg,
          hcirc_R_T, hcirc_R_mul, hcirc_R_mul_T, hcirc_neg_T, hcirc_T_mul]
      · rfl
      · rw [if_neg (by decide), hcirc_comm c d]; abel
      · rw [if_neg (by decide), hcirc_comm b d]; abel
      · rw [if_neg (by decide), hcirc_comm b c]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm b (fun t => c (-t))]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm b (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm c (fun t => b (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm c (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T c,
          hcirc_comm (fun t => c (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm d (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm d (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
    ext ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (H * Hᵀ) (r, i) (s, j) =
        (block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
         block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, hcirc_mul_T_apply]
      have htot := hauto (i - j)
      rw [Fin.sum_univ_four] at htot
      change (∑ t : G, seq 0 t * seq 0 (t + (i - j))) +
        (∑ t : G, seq 1 t * seq 1 (t + (i - j))) +
        (∑ t : G, seq 2 t * seq 2 (t + (i - j))) +
        (∑ t : G, seq 3 t * seq 3 (t + (i - j))) = _
      rw [htot]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair, mul_zero]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply, mul_zero]

end GoethalsSeidel

section DesignOfHadamard

/- ## Section 2: Hadamard matrices give the 9-row configuration -/

private theorem ind_pm {x : ℝ} (hx : x = 1 ∨ x = -1) :
    (if x = 1 then (1 : ℝ) else 0) = (1 + x) / 2 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Counting the `+1` entries of a `±1` vector with zero sum. -/
private theorem card_pos_of_balanced {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hsum : ∑ i, f i = 0) :
    ((Finset.univ.filter (fun i => f i = 1)).card : ℝ) * 2 = Fintype.card ι := by
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ => by rw [ind_pm (hf i)])]
  have : ∑ i : ι, (1 + f i) / 2 * 2 = ∑ i : ι, (1 + f i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, Finset.sum_add_distrib, hsum]
  simp

/-- Counting common `+1` entries of two orthogonal balanced `±1` vectors. -/
private theorem card_pos_pos {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (hfs : ∑ i, f i = 0) (hgs : ∑ i, g i = 0) (hfg : ∑ i, f i * g i = 0) :
    ((Finset.univ.filter (fun i => f i = 1 ∧ g i = 1)).card : ℝ) * 4 = Fintype.card ι := by
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  have hpt : ∀ i, (if f i = 1 ∧ g i = 1 then (1 : ℝ) else 0) * 4 =
      1 + f i + g i + f i * g i := by
    intro i
    rcases hf i with h1 | h1 <;> rcases hg i with h2 | h2 <;> simp [h1, h2] <;> norm_num
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  simp only [Finset.sum_add_distrib, hfs, hgs, hfg]
  simp

/-- Column orthogonality of a Hadamard matrix. -/
private theorem col_orth {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Hadamard.IsHadamard' M)
    (a b : Fin n) : ∑ r, M r a * M r b = if a = b then (n : ℝ) else 0 := by
  have h := congrFun (congrFun hM.2 a) b
  simpa [Matrix.mul_apply, Matrix.natCast_apply] using h

/-- Row orthogonality of a Hadamard matrix of positive order. -/
private theorem row_orth {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Hadamard.IsHadamard' M) (x y : Fin n) :
    ∑ a, M x a * M y a = if x = y then (n : ℝ) else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ((n : ℝ)⁻¹ • M.transpose) * M = 1 := by
    rw [Matrix.smul_mul, hM.2]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.natCast_apply, Matrix.one_apply, hij, hn']
  have h2 := mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 x) y
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.one_apply] at h3
  have h4 : ∑ a, M x a * M y a = (n : ℝ) * ∑ a, M x a * ((n : ℝ)⁻¹ * M y a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    field_simp
  rw [h4, h3]
  split_ifs <;> simp

private theorem entry_pm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Hadamard.IsHadamard' M)
    (i j : Fin n) : M i j = 1 ∨ M i j = -1 := by
  have h := hM.1 i j
  simpa using h

/-- A Hadamard matrix of order `4 * k` with `k ≥ 4` yields `4 * k - 9` blocks of size `2 * k`
meeting pairwise in `k` points, together with an oddly separated pair of points. -/
theorem design9_of_hadamard {k : ℕ} (hk : 4 ≤ k)
    (M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ) (hM : Hadamard.IsHadamard' M) :
    ∃ B : Fin (4*k-9) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
      ∃ x y, x ≠ y ∧ Odd ((Finset.univ.filter (fun i =>
        (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card) := by
  classical
  have hn : 0 < 4 * k := by omega
  have hpm := entry_pm hM
  let a0 : Fin (4 * k) := ⟨0, hn⟩
  let x : Fin (4 * k) := ⟨0, hn⟩
  let y : Fin (4 * k) := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
  -- `g a = ±1` records whether rows `x, y` agree at column `a` as they do at column `a0`
  let g : Fin (4 * k) → ℝ := fun a => (M x a * M y a) * (M x a0 * M y a0)
  have hg : ∀ a, g a = 1 ∨ g a = -1 := by
    intro a
    rcases hpm x a with h1 | h1 <;> rcases hpm y a with h2 | h2 <;>
      rcases hpm x a0 with h3 | h3 <;> rcases hpm y a0 with h4 | h4 <;>
      simp [g, h1, h2, h3, h4]
  have hgs : ∑ a, g a = 0 := by
    simp only [g, ← Finset.sum_mul, row_orth hn hM x y, if_neg hxy, zero_mul]
  have hg0 : g a0 = 1 := by
    rcases hpm x a0 with h3 | h3 <;> rcases hpm y a0 with h4 | h4 <;> simp [g, h3, h4]
  let Agree := Finset.univ.filter (fun a => g a = 1)
  let Dif := Finset.univ.filter (fun a => ¬ g a = 1)
  have hAgree : Agree.card = 2 * k := by
    have h := card_pos_of_balanced g hg hgs
    simp only [Fintype.card_fin] at h
    have : (Agree.card : ℝ) = 2 * k := by
      simp only [Agree]; push_cast at h ⊢; linarith
    exact_mod_cast this
  have hDif : Dif.card = 2 * k := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (4 * k)))) (fun a => g a = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change Agree.card + Dif.card = 4 * k at this
    omega
  have ha0 : a0 ∈ Agree := by simp [Agree, hg0]
  let Agr := Agree.erase a0
  have hAgr : Agr.card = 2 * k - 1 := by
    simp [Agr, Finset.card_erase_of_mem ha0, hAgree]
  obtain ⟨a1, ha1⟩ : Dif.Nonempty := by
    rw [← Finset.card_pos, hDif]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := Agr) (n := 7)
    (by rw [hAgr]; omega)
  let S := ((Finset.univ.erase a0) \ insert a1 T)
  have ha1T : a1 ∉ T := by
    intro h
    have h' := hTsub h
    simp only [Agr, Agree, Dif, Finset.mem_erase, Finset.mem_filter] at h' ha1
    exact ha1.2 h'.2.2
  have ha0' : a0 ∉ insert a1 T := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · subst h; simp [Dif, hg0] at ha1
    · have h' := hTsub h; simp [Agr] at h'
  have hScard : S.card = 4 * k - 9 := by
    have hsub : insert a1 T ⊆ Finset.univ.erase a0 := by
      intro a ha; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact ha0' ha
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem ha1T, hTcard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let σ := S.orderEmbOfFin hScard
  have hσS : ∀ i, σ i ∈ S := fun i => S.orderEmbOfFin_mem hScard i
  have hσa0 : ∀ i, σ i ≠ a0 := by
    intro i h; have := hσS i; rw [h] at this; simp [S] at this
  let blk : Fin (4 * k) → Finset (Fin (4 * k)) :=
    fun a => Finset.univ.filter (fun r => M r a * M r a0 = 1)
  -- block sizes
  have hsize : ∀ a, a ≠ a0 → (blk a).card = 2 * k := by
    intro a ha
    have h := card_pos_of_balanced (fun r => M r a * M r a0)
      (by intro r; rcases hpm r a with h1 | h1 <;> rcases hpm r a0 with h2 | h2 <;> simp [h1, h2])
      (by rw [col_orth hM a a0, if_neg ha])
    simp only [Fintype.card_fin] at h
    have : ((blk a).card : ℝ) = 2 * k := by simp only [blk]; push_cast at h ⊢; linarith
    exact_mod_cast this
  have hinter : ∀ a b, a ≠ a0 → b ≠ a0 → a ≠ b → (blk a ∩ blk b).card = k := by
    intro a b ha hb hab
    have hsq : ∀ r, M r a0 * M r a0 = 1 := by
      intro r; rcases hpm r a0 with h | h <;> simp [h]
    have h := card_pos_pos (fun r => M r a * M r a0) (fun r => M r b * M r a0)
      (by intro r; rcases hpm r a with h1 | h1 <;> rcases hpm r a0 with h2 | h2 <;> simp [h1, h2])
      (by intro r; rcases hpm r b with h1 | h1 <;> rcases hpm r a0 with h2 | h2 <;> simp [h1, h2])
      (by rw [col_orth hM a a0, if_neg ha]) (by rw [col_orth hM b a0, if_neg hb])
      (by
        have : ∀ r, M r a * M r a0 * (M r b * M r a0) = M r a * M r b := by
          intro r; have := hsq r; linear_combination (M r a * M r b) * this
        simp only [this, col_orth hM a b, if_neg hab])
    simp only [Fintype.card_fin] at h
    have hfil : blk a ∩ blk b =
        Finset.univ.filter (fun r => M r a * M r a0 = 1 ∧ M r b * M r a0 = 1) := by
      ext r; simp [blk]
    rw [hfil]
    have : ((Finset.univ.filter (fun r => M r a * M r a0 = 1 ∧ M r b * M r a0 = 1)).card : ℝ)
        = k := by push_cast at h ⊢; linarith
    exact_mod_cast this
  refine ⟨fun i => blk (σ i), fun i => hsize _ (hσa0 i), ?_, x, y, hxy, ?_⟩
  · intro i j hij
    exact hinter _ _ (hσa0 i) (hσa0 j) (fun h => hij (σ.injective h))
  · -- separation of `x, y` by the block at column `a` iff `g a ≠ 1`
    have hsep : ∀ a, ((x ∈ blk a ∧ y ∉ blk a) ∨ (x ∉ blk a ∧ y ∈ blk a)) ↔ ¬ g a = 1 := by
      intro a
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, g]
      rcases hpm x a with h1 | h1 <;> rcases hpm y a with h2 | h2 <;>
        rcases hpm x a0 with h3 | h3 <;> rcases hpm y a0 with h4 | h4 <;>
        simp [h1, h2, h3, h4]
    have hcount : (Finset.univ.filter (fun i =>
        (x ∈ blk (σ i) ∧ y ∉ blk (σ i)) ∨ (x ∉ blk (σ i) ∧ y ∈ blk (σ i)))).card =
        (Dif.erase a1).card := by
      rw [← Finset.card_map σ.toEmbedding]
      congr 1
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, Finset.mem_erase, Dif]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨?_, (hsep _).mp hi⟩
        intro h; have := hσS i; rw [h] at this; simp [S] at this
      · rintro ⟨hne, hd⟩
        have haS : a ∈ S := by
          simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, not_or]
          refine ⟨?_, hne, ?_⟩
          · rintro rfl; exact hd hg0
          · intro hT; have h' := hTsub hT
            simp only [Agr, Agree, Finset.mem_erase, Finset.mem_filter] at h'
            exact hd h'.2.2
        have hr : a ∈ Set.range σ := by rw [Finset.range_orderEmbOfFin]; exact haS
        obtain ⟨i, rfl⟩ := hr
        exact ⟨i, (hsep _).mpr hd, rfl⟩
    rw [hcount, Finset.card_erase_of_mem ha1, hDif]
    exact ⟨k - 1, by omega⟩

end DesignOfHadamard

/- ## Section 3: Assembly -/

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2.H2 := by
  intro base gs k odd hk2 h23 h29 h4 h2 hfam hD6 h643
  right
  have hk3 : k ≠ 3 := by
    rintro rfl
    exact h4 (Nat.Prime.isPrimePow (by norm_num))
  have hk4 : 4 ≤ k := by
    obtain ⟨m, rfl⟩ := odd
    omega
  obtain ⟨M, hM⟩ : ∃ M, Hadamard.IsHadamard' (n := 4*k) M := by
    by_cases hlt : k < 167
    · exact base k odd hk2 hlt h4 h2
    · obtain ⟨seq, hpm, hauto⟩ := gs k odd (by omega) h643 h4 h2 hfam hD6
      have : NeZero k := ⟨by omega⟩
      refine gs_abelian (G := Fin k) (Fintype.card_fin k) seq hpm (fun d => ?_)
      rw [hauto d]
      simp only [Fin.val_eq_zero_iff]
  exact design9_of_hadamard hk4 M hM

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1
