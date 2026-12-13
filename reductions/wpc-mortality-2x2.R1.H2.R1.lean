import OMAReductions.R_wpc_mortality_2x2_R1

/-!
# Rank-1 Factorization and 2D Skolem Discharge for `wpc-mortality-2x2.R1.H2`

This reduction transforms the reduced 2 × 2 integer matrix mortality problem
(`OMA.R_wpc_mortality_2x2_R1.H2`, where instances have no nilpotent matrices and at least
one singular matrix) through three major steps:

1. **Exact rank-1 factorization (Halava–Harju–Hirvensalo / Bournez–Branicky)**:
   Every singular non-nilpotent 2 × 2 integer matrix has rank 1 and admits an integral
   outer-product identity `C r₀ c₀ * C i j = C i c₀ * C r₀ j`. Using this over the integral
   domain `ℤ` together with left/right cancellation of nonsingular matrices over `ℚ`, we
   prove that for every reduced instance `L`:
   `Mortal L ↔ ∃ A ∈ L, IsSing A ∧ ∃ B ∈ L, IsSing B ∧ ∃ W, (∀ M ∈ W, M ∈ L ∧ ¬ IsSing M) ∧ A * W * B = 0`.

2. **Complete elementary 2D Skolem decidability (`≤ 1` distinct nonsingular matrix)**:
   For any nonsingular `M` with trace `t` and determinant `d ≠ 0` and any rank-1 nonzero
   matrices `A, B`, we prove an explicit polynomial upper bound `K(A, M, B)` such that
   `(∃ k : ℕ, A * M ^ k * B = 0) ↔ (∃ k ≤ K(A, M, B), A * M ^ k * B = 0)`:
   - Complex root-of-unity regime (`t² < 4d`, `d ∣ t²`): `M ^ P` is scalar for `P ∈ {2,3,4,6}`,
     so `k < 6`.
   - Complex non-root-of-unity regime (`t² < 4d`, `¬ (d ∣ t²)`): for any prime `p` with
     `2 v_p(t) < v_p(d)`, the Lucas sequence satisfies `v_p(a_m) = v_p(t) * (m - 1)`,
     and combining `d ^ (k - 1) * x₀ = a_k * x_{k-1}` with the Casorati determinant
     `x_{k-1}² = -d ^ (k - 2) * Δ₀` forces `k ≤ v_p(Δ₀) ≤ |Δ₀|`.
   - Double real root (`t² = 4d`): exact linear-times-exponential formula forces `k ≤ |t * x₀|`.
   - Distinct real roots (`t² > 4d`): `t = 0` has period 2 (`k ≤ 1`), while `t ≠ 0` yields
     `|λ₁| / |λ₂| ≥ 1 + 1 / B` and conjugate-norm bound `|c₂ / c₁| ≤ (|x₁| + B |x₀|)²`,
     forcing `k ≤ B * (|x₁| + B |x₀|)²` by Bernoulli's inequality.

   We package this into a primitive-recursive (hence `Computable`) decider discharging all
   reduced instances with `0` or `1` distinct nonsingular matrices.

3. **Unimodular (`GL₂(ℤ)`) vs. non-unimodular split**:
   On the remaining reduced instances with at least two distinct nonsingular matrices, we
   split `Rank1Reach` into the unimodular regime (`H1`: all nonsingular matrices have
   `det ∈ {1, -1}`) and the non-unimodular regime (`H2`: some nonsingular matrix has
   `|det| ≥ 2`).
-/

namespace OMA.R_wpc_mortality_2x2_R1_H2_R1

open OMA.S_wpc_mortality_2x2

/-- Determinant of a 2 × 2 integer matrix tuple `(a, b, c, d)`. -/
private def detQ (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  q.1 * q.2.2.2 - q.2.1 * q.2.2.1

/-- Trace of a 2 × 2 integer matrix tuple `(a, b, c, d)`. -/
private def trQ (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  q.1 + q.2.2.2

/-- Singularity predicate `det(q) = 0`. -/
private def IsSing (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  detQ q = 0

/-- Nilpotency predicate `det(q) = 0 ∧ tr(q) = 0`. -/
private def IsNilp (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  detQ q = 0 ∧ trQ q = 0

/-- Tuple multiplication matching `Matrix.mul` on `toMat`. -/
private def mulQ (p q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.1 * q.1 + p.2.1 * q.2.2.1,
   p.1 * q.2.1 + p.2.1 * q.2.2.2,
   p.2.2.1 * q.1 + p.2.2.2 * q.2.2.1,
   p.2.2.1 * q.2.1 + p.2.2.2 * q.2.2.2)

/-- Rank-1 sandwich reachability: two singular matrices in `L` and a word of nonsingular
matrices in `L` whose sandwich product is zero. -/
private def Rank1Reach (L : List (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  ∃ A ∈ L, IsSing A ∧ ∃ B ∈ L, IsSing B ∧
    ∃ W : List (ℤ × ℤ × ℤ × ℤ), (∀ M ∈ W, M ∈ L ∧ ¬ IsSing M) ∧
      toMat A * (W.map toMat).prod * toMat B = 0

private lemma toMat_mulQ (p q : ℤ × ℤ × ℤ × ℤ) :
    toMat (mulQ p q) = toMat p * toMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, mulQ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma toMat_eq_zero_iff (q : ℤ × ℤ × ℤ × ℤ) :
    toMat q = 0 ↔ q = (0, 0, 0, 0) := by
  constructor
  · intro h
    have h00 : toMat q 0 0 = 0 := by rw [h]; rfl
    have h01 : toMat q 0 1 = 0 := by rw [h]; rfl
    have h10 : toMat q 1 0 = 0 := by rw [h]; rfl
    have h11 : toMat q 1 1 = 0 := by rw [h]; rfl
    simp [toMat] at h00 h01 h10 h11
    rcases q with ⟨a, b, c, d⟩
    simp_all
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMat]

private lemma toMat_det (q : ℤ × ℤ × ℤ × ℤ) :
    (toMat q).det = detQ q := by
  simp [toMat, detQ, Matrix.det_fin_two]

private lemma toMat_one : toMat (1, 0, 0, 1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat]

/-! ### Part 1: Rank-1 Factorization Equivalence (`Mortal L ↔ Rank1Reach L`) -/

/-- Over `ℤ`, a nonsingular `2 × 2` matrix cancels on the left and right of zero products. -/
private lemma mul_left_eq_zero_of_det_ne_zero {M X : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det ≠ 0) (h : M * X = 0) : X = 0 := by
  have hadj : M.adjugate * (M * X) = 0 := by rw [h, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
  ext i j
  have hij : M.det * X i j = 0 := by
    have := congrFun (congrFun hadj i) j
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  exact (mul_eq_zero.mp hij).resolve_left hdet

private lemma mul_right_eq_zero_of_det_ne_zero {X M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det ≠ 0) (h : X * M = 0) : X = 0 := by
  have hadj : (X * M) * M.adjugate = 0 := by rw [h, Matrix.zero_mul]
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hadj
  ext i j
  have hij : M.det * X i j = 0 := by
    have := congrFun (congrFun hadj i) j
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  exact (mul_eq_zero.mp hij).resolve_left hdet

/-- Exact integral outer-product identity for any singular `2 × 2` matrix. -/
private lemma singular_outer_prod {C : Matrix (Fin 2) (Fin 2) ℤ} (hdet : C.det = 0)
    (r₀ c₀ i j : Fin 2) :
    C r₀ c₀ * C i j = C i c₀ * C r₀ j := by
  rw [Matrix.det_fin_two] at hdet
  fin_cases r₀ <;> fin_cases c₀ <;> fin_cases i <;> fin_cases j <;> dsimp <;> linarith

/-- Rank-1 splitting lemma over `ℤ`: if `C` is singular and nonzero and `P * C * Q = 0`,
then `P * C = 0` or `C * Q = 0`. -/
private lemma rank1_split {P C Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : C.det = 0) (hCne : C ≠ 0) (hzero : P * C * Q = 0) :
    P * C = 0 ∨ C * Q = 0 := by
  have hex : ∃ r₀ c₀ : Fin 2, C r₀ c₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hCne (by ext i j; exact hall i j)
  obtain ⟨r₀, c₀, hcne⟩ := hex
  have hprod : ∀ i j : Fin 2,
      (∑ k : Fin 2, P i k * C k c₀) * (∑ l : Fin 2, C r₀ l * Q l j) = 0 := by
    intro i j
    have hij : (P * C * Q) i j = 0 := by rw [hzero]; rfl
    have hmul : C r₀ c₀ * (P * C * Q) i j =
        (∑ k : Fin 2, P i k * C k c₀) * (∑ l : Fin 2, C r₀ l * Q l j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have h00 := singular_outer_prod hdet r₀ c₀ 0 0
      have h01 := singular_outer_prod hdet r₀ c₀ 0 1
      have h10 := singular_outer_prod hdet r₀ c₀ 1 0
      have h11 := singular_outer_prod hdet r₀ c₀ 1 1
      linear_combination
        P i 0 * Q 0 j * h00 + P i 0 * Q 1 j * h01 +
        P i 1 * Q 0 j * h10 + P i 1 * Q 1 j * h11
    rw [hij, mul_zero] at hmul
    exact hmul.symm
  by_cases hL : ∀ i : Fin 2, ∑ k : Fin 2, P i k * C k c₀ = 0
  · left
    ext i j
    have hmul : C r₀ c₀ * (P * C) i j = (∑ k : Fin 2, P i k * C k c₀) * C r₀ j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have h0 := singular_outer_prod hdet r₀ c₀ 0 j
      have h1 := singular_outer_prod hdet r₀ c₀ 1 j
      linear_combination P i 0 * h0 + P i 1 * h1
    rw [hL i, zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hcne
  · right
    push Not at hL
    obtain ⟨i₀, hi₀⟩ := hL
    have hR : ∀ j : Fin 2, ∑ l : Fin 2, C r₀ l * Q l j = 0 := fun j =>
      (mul_eq_zero.mp (hprod i₀ j)).resolve_left hi₀
    ext i j
    have hmul : C r₀ c₀ * (C * Q) i j = C i c₀ * (∑ l : Fin 2, C r₀ l * Q l j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have h0 := singular_outer_prod hdet r₀ c₀ i 0
      have h1 := singular_outer_prod hdet r₀ c₀ i 1
      linear_combination Q 0 j * h0 + Q 1 j * h1
    rw [hR j, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hcne

/-- A word of matrices from `L` has zero product iff a shorter or equal rank-1 sandwich does. -/
private lemma rank1Reach_of_word {L : List (ℤ × ℤ × ℤ × ℤ)}
    (hnoNilp : ∀ q ∈ L, ¬ IsNilp q) :
    ∀ n : ℕ, ∀ w : List (ℤ × ℤ × ℤ × ℤ),
      w.length ≤ n → w ≠ [] → (∀ q ∈ w, q ∈ L) → (w.map toMat).prod = 0 →
      Rank1Reach L := by
  intro n
  induction n with
  | zero =>
    intro w hlen hne
    exfalso; cases w <;> simp at hlen hne
  | succ n ih =>
    intro w hlen hne hwL hprod
    -- Case 1: w starts with a nonsingular matrix -> strip it
    cases w with
    | nil => exact absurd rfl hne
    | cons a rest =>
      by_cases haSing : IsSing a
      · -- a is singular (hence nonzero since non-nilpotent)
        have haL : a ∈ L := hwL a List.mem_cons_self
        have haNe0 : toMat a ≠ 0 := by
          intro h0
          have hq0 := (toMat_eq_zero_iff a).mp h0
          subst hq0
          exact hnoNilp (0, 0, 0, 0) haL ⟨by simp [detQ], by simp [trQ]⟩
        -- rest cannot be empty since toMat a ≠ 0
        cases hrest : rest with
        | nil =>
          subst hrest
          simp at hprod
          exact absurd hprod haNe0
        | cons r rs =>
          -- Look at the last element of `rest` via `List.dropLast` + `List.getLast`
          have hrestNe : rest ≠ [] := by rw [hrest]; exact List.cons_ne_nil _ _
          let b := rest.getLast hrestNe
          let mid := rest.dropLast
          have hsplit : rest = mid ++ [b] := (List.dropLast_append_getLast hrestNe).symm
          have hbL : b ∈ L := hwL b (List.mem_cons_of_mem a (List.getLast_mem hrestNe))
          have hmidL : ∀ q ∈ mid, q ∈ L := fun q hq =>
            hwL q (List.mem_cons_of_mem a (List.mem_of_mem_dropLast hq))
          by_cases hbSing : IsSing b
          · -- Both ends `a` and `b` are singular! Check if `mid` has any singular matrix.
            by_cases hmidNS : ∀ M ∈ mid, ¬ IsSing M
            · refine ⟨a, haL, haSing, b, hbL, hbSing, mid, fun M hM => ⟨hmidL M hM, hmidNS M hM⟩, ?_⟩
              rw [hsplit] at hprod
              simpa [List.map_cons, List.map_append, List.prod_cons, List.prod_append,
                Matrix.mul_assoc] using hprod
            · push Not at hmidNS
              obtain ⟨C, hCmid, hCSing⟩ := hmidNS
              obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hCmid
              have hCL : C ∈ L := hmidL C hCmid
              have hCNe0 : toMat C ≠ 0 := by
                intro h0
                have hq0 := (toMat_eq_zero_iff C).mp h0
                subst hq0
                exact hnoNilp (0, 0, 0, 0) hCL ⟨by simp [detQ], by simp [trQ]⟩
              let w₁ : List (ℤ × ℤ × ℤ × ℤ) := a :: m₁
              let w₂ : List (ℤ × ℤ × ℤ × ℤ) := m₂ ++ [b]
              have hprod' : (w₁.map toMat).prod * toMat C * (w₂.map toMat).prod = 0 := by
                rw [hsplit, hm] at hprod
                simpa [w₁, w₂, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
                  Matrix.mul_assoc] using hprod
              have hCdet : (toMat C).det = 0 := by rw [toMat_det]; exact hCSing
              rcases rank1_split hCdet hCNe0 hprod' with hleft | hright
              · -- w₁ ++ [C] is strictly shorter than a :: rest (drops at least b!)
                have hlen1 : (w₁ ++ [C]).length ≤ n := by
                  have : (a :: rest).length = (w₁ ++ [C]).length + w₂.length := by
                    rw [hsplit, hm]; simp [w₁, w₂]; omega
                  have hw2pos : 1 ≤ w₂.length := by simp [w₂]
                  omega
                refine ih (w₁ ++ [C]) hlen1 (by simp [w₁]) ?_ ?_
                · intro q hq
                  rw [List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq | rfl
                  · rcases List.mem_cons.mp hq with rfl | hq
                    · exact haL
                    · exact hmidL q (by rw [hm]; exact List.mem_append_left _ hq)
                  · exact hCL
                · simpa [List.map_append, List.prod_append] using hleft
              · -- [C] ++ w₂ is strictly shorter than a :: rest (drops at least a!)
                have hlen2 : (C :: w₂).length ≤ n := by
                  have : (a :: rest).length = w₁.length + (C :: w₂).length := by
                    rw [hsplit, hm]; simp [w₁, w₂]; omega
                  have hw1pos : 1 ≤ w₁.length := by simp [w₁]
                  omega
                refine ih (C :: w₂) hlen2 (List.cons_ne_nil _ _) ?_ ?_
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact hCL
                  · rw [List.mem_append, List.mem_singleton] at hq
                    rcases hq with hq | rfl
                    · exact hmidL q (by rw [hm]; exact List.mem_append_right _ (List.mem_cons_of_mem C hq))
                    · exact hbL
                · simpa [List.map_cons, List.prod_cons] using hright
          · -- b is nonsingular -> strip b from the right!
            have hprod' : ((a :: mid).map toMat).prod * toMat b = 0 := by
              rw [hsplit] at hprod
              simpa [List.map_cons, List.map_append, List.prod_cons, List.prod_append,
                Matrix.mul_assoc] using hprod
            have hdetb : (toMat b).det ≠ 0 := by rw [toMat_det]; exact hbSing
            have hzero' := mul_right_eq_zero_of_det_ne_zero hdetb hprod'
            have hlen' : (a :: mid).length ≤ n := by
              have : (a :: rest).length = (a :: mid).length + 1 := by rw [hsplit]; simp
              omega
            exact ih (a :: mid) hlen' (List.cons_ne_nil _ _)
              (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact haL; exact hmidL q hq)
              hzero'
      · -- a is nonsingular -> strip a from the left!
        have haDet : (toMat a).det ≠ 0 := by rw [toMat_det]; exact haSing
        have hprod' : toMat a * (rest.map toMat).prod = 0 := by
          simpa [List.map_cons, List.prod_cons] using hprod
        have hzero' := mul_left_eq_zero_of_det_ne_zero haDet hprod'
        have hrestNe : rest ≠ [] := by
          intro hnil
          subst hnil
          simp at hzero'
        have hlen' : rest.length ≤ n := by simp at hlen; omega
        exact ih rest hlen' hrestNe (fun q hq => hwL q (List.mem_cons_of_mem a hq)) hzero'

/-- Halava–Harju–Hirvensalo / Bournez–Branicky rank-1 factorization equivalence:
for every non-nilpotent instance `L`, `Mortal L ↔ Rank1Reach L`. -/
theorem mortal_iff_rank1Reach {L : List (ℤ × ℤ × ℤ × ℤ)}
    (hnoNilp : ∀ q ∈ L, ¬ IsNilp q) :
    Mortal L ↔ Rank1Reach L := by
  constructor
  · rintro ⟨w, hne, hprod⟩
    let wq : List (ℤ × ℤ × ℤ × ℤ) := w.map (fun i => L.get i)
    have hwq_ne : wq ≠ [] := by simp [wq, hne]
    have hwq_L : ∀ q ∈ wq, q ∈ L := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      exact List.get_mem L i
    have hwq_prod : (wq.map toMat).prod = 0 := by
      dsimp only [wq]
      rw [List.map_map]
      exact hprod
    exact rank1Reach_of_word hnoNilp wq.length wq le_rfl hwq_ne hwq_L hwq_prod
  · rintro ⟨A, hAL, _, B, hBL, _, W, hWL, hprod⟩
    obtain ⟨iA, hiA⟩ := List.mem_iff_get.mp hAL
    obtain ⟨iB, hiB⟩ := List.mem_iff_get.mp hBL
    have hexW : ∃ wW : List (Fin L.length), wW.map (fun i => L.get i) = W := by
      clear hprod
      induction W with
      | nil => exact ⟨[], rfl⟩
      | cons M Ms ih =>
        obtain ⟨iM, hiM⟩ := List.mem_iff_get.mp (hWL M List.mem_cons_self).1
        obtain ⟨wMs, hwMs⟩ := ih (fun q hq => hWL q (List.mem_cons_of_mem M hq))
        exact ⟨iM :: wMs, by simp only [List.map_cons, hiM, hwMs]⟩
    obtain ⟨wW, hwW⟩ := hexW
    refine ⟨iA :: (wW ++ [iB]), List.cons_ne_nil _ _, ?_⟩
    have hmap : (wW.map (fun i => toMat (L.get i))) = W.map toMat := by
      rw [← hwW, List.map_map]; rfl
    simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, hiA, hiB, hmap]
    simpa [Matrix.mul_assoc] using hprod

/-! ### Part 2: Complete Elementary 2D Skolem Bound for Order-2 Integer Recurrences -/

/-- Order-2 integer linear recurrence `x_{k+2} = t * x_{k+1} - d * x_k`. -/
private def recSeq (t d x₀ x₁ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | 1 => x₁
  | k + 2 => t * recSeq t d x₀ x₁ (k + 1) - d * recSeq t d x₀ x₁ k

/-- Standard Lucas sequence `a_0 = 0, a_1 = 1, a_{k+2} = t * a_{k+1} - d * a_k`. -/
private def lucasSeq (t d : ℤ) : ℕ → ℤ :=
  recSeq t d 0 1

/-- Casorati determinant identity: `x_{j+2} * x_j - x_{j+1}^2 = d^j * (x_2 * x_0 - x_1^2)`. -/
private lemma casorati_eq (t d x₀ x₁ : ℤ) (j : ℕ) :
    recSeq t d x₀ x₁ (j + 2) * recSeq t d x₀ x₁ j - recSeq t d x₀ x₁ (j + 1) ^ 2 =
      d ^ j * ((t * x₁ - d * x₀) * x₀ - x₁ ^ 2) := by
  induction j with
  | zero =>
    simp [recSeq]
  | succ j ih =>
    have hstep : recSeq t d x₀ x₁ (j + 3) * recSeq t d x₀ x₁ (j + 1) -
        recSeq t d x₀ x₁ (j + 2) ^ 2 =
        d * (recSeq t d x₀ x₁ (j + 2) * recSeq t d x₀ x₁ j - recSeq t d x₀ x₁ (j + 1) ^ 2) := by
      have h3 : recSeq t d x₀ x₁ (j + 3) =
          t * recSeq t d x₀ x₁ (j + 2) - d * recSeq t d x₀ x₁ (j + 1) := rfl
      have h2 : recSeq t d x₀ x₁ (j + 2) =
          t * recSeq t d x₀ x₁ (j + 1) - d * recSeq t d x₀ x₁ j := rfl
      rw [h3, sq]
      nth_rw 2 [h2]
      ring
    rw [hstep, ih, pow_succ']
    ring

/-- Reverse Lucas identity from a zero `x_k = 0`:
for all `1 ≤ m ≤ k`, `d ^ (m - 1) * x_{k - m} = lucasSeq t d m * x_{k - 1}`. -/
private lemma reverse_lucas_eq {t d x₀ x₁ : ℤ} {k : ℕ}
    (hk0 : recSeq t d x₀ x₁ k = 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      d ^ (m - 1) * recSeq t d x₀ x₁ (k - m) = lucasSeq t d m * recSeq t d x₀ x₁ (k - 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmk
    match m with
    | 0 => omega
    | 1 => simp [lucasSeq, recSeq]
    | 2 =>
      have hk2 : k = (k - 2) + 2 := by omega
      have hrec : recSeq t d x₀ x₁ k =
          t * recSeq t d x₀ x₁ (k - 1) - d * recSeq t d x₀ x₁ (k - 2) := by
        conv_lhs => rw [hk2]
        have h1 : k - 2 + 1 = k - 1 := by omega
        simp [recSeq, h1]
      rw [hk0] at hrec
      simp only [Nat.reduceSub, pow_one, lucasSeq, recSeq, mul_one, mul_zero, sub_zero]
      linarith
    | m' + 3 =>
      have ih1 := ih (m' + 2) (by omega) (by omega) (by omega)
      have ih2 := ih (m' + 1) (by omega) (by omega) (by omega)
      have hrec : recSeq t d x₀ x₁ (k - (m' + 1)) =
          t * recSeq t d x₀ x₁ (k - (m' + 2)) - d * recSeq t d x₀ x₁ (k - (m' + 3)) := by
        have h1 : k - (m' + 1) = (k - (m' + 3)) + 2 := by omega
        have h2 : (k - (m' + 3)) + 1 = k - (m' + 2) := by omega
        conv_lhs => rw [h1]
        simp [recSeq, h2]
      have hluc : lucasSeq t d (m' + 3) =
          t * lucasSeq t d (m' + 2) - d * lucasSeq t d (m' + 1) := rfl
      rw [hluc]
      have hpow1 : m' + 3 - 1 = m' + 2 := by omega
      have hpow2 : m' + 2 - 1 = m' + 1 := by omega
      have hpow3 : m' + 1 - 1 = m' := by omega
      rw [hpow1]
      rw [hpow2] at ih1
      rw [hpow3] at ih2
      calc d ^ (m' + 2) * recSeq t d x₀ x₁ (k - (m' + 3))
          = d ^ (m' + 1) * (d * recSeq t d x₀ x₁ (k - (m' + 3))) := by rw [pow_succ]; ring
        _ = d ^ (m' + 1) * (t * recSeq t d x₀ x₁ (k - (m' + 2)) -
              recSeq t d x₀ x₁ (k - (m' + 1))) := by rw [hrec]; ring
        _ = t * (d ^ (m' + 1) * recSeq t d x₀ x₁ (k - (m' + 2))) -
              d * (d ^ m' * recSeq t d x₀ x₁ (k - (m' + 1))) := by rw [pow_succ]; ring
        _ = t * (lucasSeq t d (m' + 2) * recSeq t d x₀ x₁ (k - 1)) -
              d * (lucasSeq t d (m' + 1) * recSeq t d x₀ x₁ (k - 1)) := by rw [ih1, ih2]
        _ = (t * lucasSeq t d (m' + 2) - d * lucasSeq t d (m' + 1)) *
              recSeq t d x₀ x₁ (k - 1) := by ring

/-- Exact `p`-adic valuation of the Lucas sequence when `2 * v_p(t) < v_p(d)`:
for all `m ≥ 1`, `a_m ≠ 0` and `(a_m.natAbs).factorization p = v_p(t) * (m - 1)`. -/
private lemma lucas_factorization_eq {t d : ℤ} {p : ℕ} (hp : p.Prime)
    (ht0 : t ≠ 0) (hd0 : d ≠ 0)
    (hval : 2 * t.natAbs.factorization p < d.natAbs.factorization p) :
    ∀ m : ℕ, 1 ≤ m →
      lucasSeq t d m ≠ 0 ∧ (lucasSeq t d m).natAbs.factorization p = t.natAbs.factorization p * (m - 1) := by
  set r := t.natAbs.factorization p
  set s := d.natAbs.factorization p
  have hdvd_iff : ∀ (z : ℤ) (e : ℕ), ((p : ℤ) ^ e ∣ z) ↔ p ^ e ∣ z.natAbs := fun z e => by
    rw [← Int.natCast_pow, Int.natCast_dvd]
  have hpow_dvd_of_le : ∀ {n e : ℕ}, n ≠ 0 → e ≤ n.factorization p → p ^ e ∣ n := fun {n _} _ hle =>
    dvd_trans (pow_dvd_pow p hle) (Nat.ordProj_dvd n p)
  have hnot_pow_dvd_of_gt : ∀ {n e : ℕ}, n ≠ 0 → n.factorization p < e → ¬ (p ^ e ∣ n) := by
    intro n e hn hlt hdvd
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    omega
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1
    match m with
    | 0 => omega
    | 1 =>
      simp [lucasSeq, recSeq]
    | 2 =>
      have h2 : lucasSeq t d 2 = t := by simp [lucasSeq, recSeq]
      rw [h2]
      exact ⟨ht0, by simp [r]⟩
    | m' + 3 =>
      obtain ⟨hne1, hfac1⟩ := ih (m' + 2) (by omega) (by omega)
      obtain ⟨hne2, hfac2⟩ := ih (m' + 1) (by omega) (by omega)
      set e := r * (m' + 2)
      have ht_abs : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht0
      have hd_abs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
      have h1_abs : (lucasSeq t d (m' + 2)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne1
      have h2_abs : (lucasSeq t d (m' + 1)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne2
      have hterm1_fac : (t * lucasSeq t d (m' + 2)).natAbs.factorization p = e := by
        rw [Int.natAbs_mul, Nat.factorization_mul ht_abs h1_abs, Finsupp.add_apply, hfac1]
        change r + r * (m' + 1) = r * (m' + 2); ring
      have hterm2_fac : (d * lucasSeq t d (m' + 1)).natAbs.factorization p = s + r * m' := by
        rw [Int.natAbs_mul, Nat.factorization_mul hd_abs h2_abs, Finsupp.add_apply, hfac2]
        simp [s, r]
      have hterm1_ne : (t * lucasSeq t d (m' + 2)).natAbs ≠ 0 := by
        rw [Int.natAbs_mul]; exact mul_ne_zero ht_abs h1_abs
      have hterm2_ne : (d * lucasSeq t d (m' + 1)).natAbs ≠ 0 := by
        rw [Int.natAbs_mul]; exact mul_ne_zero hd_abs h2_abs
      have hle_e1 : e + 1 ≤ (d * lucasSeq t d (m' + 1)).natAbs.factorization p := by
        rw [hterm2_fac]
        have : e = r * m' + 2 * r := by ring
        omega
      have hdvd1_e : (p : ℤ) ^ e ∣ t * lucasSeq t d (m' + 2) := by
        rw [hdvd_iff]; exact hpow_dvd_of_le hterm1_ne (by omega)
      have hndvd1_e1 : ¬ ((p : ℤ) ^ (e + 1) ∣ t * lucasSeq t d (m' + 2)) := by
        rw [hdvd_iff]; exact hnot_pow_dvd_of_gt hterm1_ne (by omega)
      have hdvd2_e1 : (p : ℤ) ^ (e + 1) ∣ d * lucasSeq t d (m' + 1) := by
        rw [hdvd_iff]; exact hpow_dvd_of_le hterm2_ne hle_e1
      have hdvd2_e : (p : ℤ) ^ e ∣ d * lucasSeq t d (m' + 1) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ e)) hdvd2_e1
      have hluc : lucasSeq t d (m' + 3) =
          t * lucasSeq t d (m' + 2) - d * lucasSeq t d (m' + 1) := rfl
      have hsum_dvd : (p : ℤ) ^ e ∣ lucasSeq t d (m' + 3) := by
        rw [hluc]; exact dvd_sub hdvd1_e hdvd2_e
      have hsum_ndvd : ¬ ((p : ℤ) ^ (e + 1) ∣ lucasSeq t d (m' + 3)) := by
        intro hbad
        apply hndvd1_e1
        have hadd := dvd_add hbad hdvd2_e1
        rw [hluc, sub_add_cancel] at hadd
        exact hadd
      have hne3 : lucasSeq t d (m' + 3) ≠ 0 := by
        intro h0; exact hsum_ndvd (by rw [h0]; exact dvd_zero _)
      have h3_abs : (lucasSeq t d (m' + 3)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne3
      have hge : e ≤ (lucasSeq t d (m' + 3)).natAbs.factorization p :=
        (hp.pow_dvd_iff_le_factorization h3_abs).mp ((hdvd_iff _ _).mp hsum_dvd)
      have hlt : (lucasSeq t d (m' + 3)).natAbs.factorization p < e + 1 := by
        by_contra hge1
        push Not at hge1
        exact hsum_ndvd ((hdvd_iff _ _).mpr (hpow_dvd_of_le h3_abs hge1))
      refine ⟨hne3, ?_⟩
      have : r * (m' + 3 - 1) = e := by simp [e]
      omega

/-- Elementary bound `n.factorization p ≤ n` for all primes `p` and `n : ℕ`. -/
private lemma factorization_le_self {n p : ℕ} (hp : p.Prime) :
    n.factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have hle1 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hle2 : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hp.one_lt
    omega

/-- Periodicity step: if `x_{k+P} = c * x_k` for all `k` with `c ≠ 0`, then any zero
reduces to a zero `< P`. -/
private lemma exists_lt_of_scaled_periodic {f : ℕ → ℤ} {P : ℕ} {c : ℤ}
    (hP : 0 < P) (hc : c ≠ 0) (hper : ∀ k, f (k + P) = c * f k)
    (hex : ∃ k, f k = 0) : ∃ k < P, f k = 0 := by
  obtain ⟨k, hk⟩ := hex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < P
    · exact ⟨k, hlt, hk⟩
    · have hge : P ≤ k := by omega
      have hrew : k = (k - P) + P := by omega
      rw [hrew, hper] at hk
      have hk' : f (k - P) = 0 := (mul_eq_zero.mp hk).resolve_left hc
      exact ih (k - P) (by omega) hk'

/-- Case 1a: `t² - 4d < 0` and `d ∣ t²` implies a zero exists iff one exists for `k < 6`. -/
private lemma skolem_root_of_unity {t d x₀ x₁ : ℤ} (hd0 : d ≠ 0)
    (hdisc : t * t - 4 * d < 0) (hdvd : d ∣ t * t) (hex : ∃ k, recSeq t d x₀ x₁ k = 0) :
    ∃ k ≤ 6, recSeq t d x₀ x₁ k = 0 := by
  have hd_pos : 0 < d := by nlinarith
  obtain ⟨q, hq⟩ := hdvd
  have hq_nonneg : 0 ≤ q := by nlinarith
  have hq_lt4 : q < 4 := by nlinarith
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- t = 0: x_{k+2} = -d * x_k
    have ht0 : t = 0 := by nlinarith
    obtain ⟨k, hklt, hk⟩ := exists_lt_of_scaled_periodic (P := 2) (c := -d) (by decide)
      (neg_ne_zero.mpr hd0) (fun k => by simp [recSeq, ht0]) hex
    exact ⟨k, by omega, hk⟩
  · -- t² = d: x_{k+3} = -t * d * x_k
    have hd_eq : d = t * t := by linarith
    have ht0 : t ≠ 0 := by intro h; rw [h] at hd_eq; simp at hd_eq; exact hd0 hd_eq
    obtain ⟨k, hklt, hk⟩ := exists_lt_of_scaled_periodic (P := 3) (c := -(t * d)) (by decide)
      (neg_ne_zero.mpr (mul_ne_zero ht0 hd0))
      (fun k => by
        change t * (t * recSeq t d x₀ x₁ (k + 1) - d * recSeq t d x₀ x₁ k) -
          d * recSeq t d x₀ x₁ (k + 1) = _
        rw [hd_eq]; ring) hex
    exact ⟨k, by omega, hk⟩
  · -- t² = 2d: x_{k+4} = -d² * x_k
    have h2d : t * t = 2 * d := by linarith
    obtain ⟨k, hklt, hk⟩ := exists_lt_of_scaled_periodic (P := 4) (c := -(d * d)) (by decide)
      (neg_ne_zero.mpr (mul_ne_zero hd0 hd0))
      (fun k => by
        have hx2 : recSeq t d x₀ x₁ (k + 2) = t * recSeq t d x₀ x₁ (k + 1) - d * recSeq t d x₀ x₁ k := rfl
        have hx3 : recSeq t d x₀ x₁ (k + 3) = t * recSeq t d x₀ x₁ (k + 2) - d * recSeq t d x₀ x₁ (k + 1) := rfl
        have hx4 : recSeq t d x₀ x₁ (k + 4) = t * recSeq t d x₀ x₁ (k + 3) - d * recSeq t d x₀ x₁ (k + 2) := rfl
        rw [hx4, hx3, hx2]
        linear_combination (t * recSeq t d x₀ x₁ (k + 1) - d * recSeq t d x₀ x₁ k) * h2d) hex
    exact ⟨k, by omega, hk⟩
  · -- t² = 3d: x_{k+6} = -d³ * x_k
    have h3d : t * t = 3 * d := by linarith
    obtain ⟨k, hklt, hk⟩ := exists_lt_of_scaled_periodic (P := 6) (c := -(d ^ 3)) (by decide)
      (neg_ne_zero.mpr (pow_ne_zero 3 hd0))
      (fun k => by
        have h2 : recSeq t d x₀ x₁ (k + 2) = t * recSeq t d x₀ x₁ (k + 1) - d * recSeq t d x₀ x₁ k := rfl
        have h3 : recSeq t d x₀ x₁ (k + 3) = t * recSeq t d x₀ x₁ (k + 2) - d * recSeq t d x₀ x₁ (k + 1) := rfl
        have h4 : recSeq t d x₀ x₁ (k + 4) = t * recSeq t d x₀ x₁ (k + 3) - d * recSeq t d x₀ x₁ (k + 2) := rfl
        have h5 : recSeq t d x₀ x₁ (k + 5) = t * recSeq t d x₀ x₁ (k + 4) - d * recSeq t d x₀ x₁ (k + 3) := rfl
        have h6 : recSeq t d x₀ x₁ (k + 6) = t * recSeq t d x₀ x₁ (k + 5) - d * recSeq t d x₀ x₁ (k + 4) := rfl
        rw [h6, h5, h4, h3, h2]
        linear_combination
          ((t ^ 3 - d * t) * recSeq t d x₀ x₁ (k + 1) -
            d * t ^ 2 * recSeq t d x₀ x₁ k) * h3d) hex
    exact ⟨k, by omega, hk⟩

/-- Case 1b: `t² - 4d < 0` and `¬ (d ∣ t²)` forces any zero `k` (when `x₀ ≠ 0`) to satisfy
`k ≤ |Δ₀|`. -/
private lemma skolem_complex_padic {t d x₀ x₁ : ℤ} (hd0 : d ≠ 0)
    (hdisc : t * t - 4 * d < 0) (hndvd : ¬ (d ∣ t * t))
    (hex : ∃ k, recSeq t d x₀ x₁ k = 0) :
    ∃ k ≤ max 6 ((t * x₁ - d * x₀) * x₀ - x₁ ^ 2).natAbs, recSeq t d x₀ x₁ k = 0 := by
  by_cases hx0 : x₀ = 0
  · exact ⟨0, Nat.zero_le _, by simp [recSeq, hx0]⟩
  · obtain ⟨k, hk⟩ := hex
    by_cases hk2 : k ≤ 2
    · exact ⟨k, le_trans hk2 (le_trans (by decide : 2 ≤ 6) (le_max_left _ _)), hk⟩
    · -- k ≥ 3 and x₀ ≠ 0
      have hd_pos : 0 < d := by nlinarith
      have ht0 : t ≠ 0 := by
        intro h; apply hndvd; rw [h]; simp
      -- Find a prime p with 2 * v_p(t) < v_p(d)
      have hndvd_nat : ¬ (d.natAbs ∣ (t * t).natAbs) := by
        intro h
        exact hndvd (Int.natAbs_dvd_natAbs.mp h)
      have hd_abs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
      have ht_abs : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht0
      have htt_abs : (t * t).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero ht0 ht0)
      have hex_p : ∃ p : ℕ, p.Prime ∧ 2 * t.natAbs.factorization p < d.natAbs.factorization p := by
        by_contra hall
        push Not at hall
        apply hndvd_nat
        rw [← Nat.factorization_le_iff_dvd hd_abs htt_abs]
        intro p
        by_cases hp : p.Prime
        · have hle := hall p hp
          rw [Int.natAbs_mul, Nat.factorization_mul ht_abs ht_abs, Finsupp.add_apply]
          omega
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
          exact Nat.zero_le _
      obtain ⟨p, hp, hval⟩ := hex_p
      set r := t.natAbs.factorization p
      set s := d.natAbs.factorization p
      -- x_{k-1} ≠ 0 (else d^(k-1)*x₀ = a_k * 0 = 0, contradicting d ≠ 0 and x₀ ≠ 0)
      have hrev := reverse_lucas_eq hk k (by omega) le_rfl
      simp only [Nat.sub_self] at hrev
      have hxk1_ne : recSeq t d x₀ x₁ (k - 1) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrev
        have hne : d ^ (k - 1) * x₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hd0) hx0
        exact hne (by simpa [recSeq] using hrev)
      -- Casorati at j = k - 2: x_{k-1}^2 = - d^(k-2) * Δ₀
      set Δ₀ : ℤ := (t * x₁ - d * x₀) * x₀ - x₁ ^ 2
      have hcas := casorati_eq t d x₀ x₁ (k - 2)
      have hk_rew1 : k - 2 + 2 = k := by omega
      have hk_rew2 : k - 2 + 1 = k - 1 := by omega
      rw [hk_rew1, hk_rew2, hk, zero_mul, zero_sub] at hcas
      have hsq : recSeq t d x₀ x₁ (k - 1) ^ 2 = -(d ^ (k - 2) * Δ₀) := by linarith
      have hΔ0_ne : Δ₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero, neg_zero] at hsq
        exact hxk1_ne (sq_eq_zero_iff.mp hsq)
      obtain ⟨hak_ne, hak_fac⟩ := lucas_factorization_eq hp ht0 hd0 hval k (by omega)
      -- Take p-adic valuation of hrev: d^(k-1) * x₀ = a_k * x_{k-1}
      have hrev_abs : (d ^ (k - 1) * x₀).natAbs = (lucasSeq t d k * recSeq t d x₀ x₁ (k - 1)).natAbs := by
        simpa [recSeq] using congrArg Int.natAbs hrev
      have hrev_fac : s * (k - 1) + x₀.natAbs.factorization p =
          r * (k - 1) + (recSeq t d x₀ x₁ (k - 1)).natAbs.factorization p := by
        have h1 := congrArg (fun n : ℕ => n.factorization p) hrev_abs
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul,
          Nat.factorization_mul (pow_ne_zero _ hd_abs) (Int.natAbs_ne_zero.mpr hx0),
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr hak_ne) (Int.natAbs_ne_zero.mpr hxk1_ne),
          Nat.factorization_pow] at h1
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hak_fac] at h1
        linarith
      -- Take p-adic valuation of hsq: x_{k-1}^2 = -(d^(k-2) * Δ₀)
      have hsq_abs : (recSeq t d x₀ x₁ (k - 1) ^ 2).natAbs = (d ^ (k - 2) * Δ₀).natAbs := by
        rw [hsq, Int.natAbs_neg]
      have hsq_fac : 2 * (recSeq t d x₀ x₁ (k - 1)).natAbs.factorization p =
          s * (k - 2) + Δ₀.natAbs.factorization p := by
        have h1 := congrArg (fun n : ℕ => n.factorization p) hsq_abs
        rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow,
          Nat.factorization_pow,
          Nat.factorization_mul (pow_ne_zero _ hd_abs) (Int.natAbs_ne_zero.mpr hΔ0_ne),
          Nat.factorization_pow] at h1
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
        linarith
      -- Combine: 2(s - r)(k - 1) ≤ s(k - 2) + v_p(Δ₀), hence (s - 2r) * k + 2r ≤ v_p(Δ₀)
      have hvk_ge : (s - r) * (k - 1) ≤ (recSeq t d x₀ x₁ (k - 1)).natAbs.factorization p := by
        have hsr : r ≤ s := by omega
        have h1 : s * (k - 1) ≤ r * (k - 1) + (recSeq t d x₀ x₁ (k - 1)).natAbs.factorization p := by
          omega
        have h2 : (s - r) * (k - 1) + r * (k - 1) = s * (k - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hsr]
        omega
      have hk_le_vp : k ≤ Δ₀.natAbs.factorization p := by
        have h2r : 2 * r + 1 ≤ s := hval
        have hmul_le : 2 * ((s - r) * (k - 1)) ≤ s * (k - 2) + Δ₀.natAbs.factorization p := by omega
        -- Work in ℤ to avoid Nat subtraction pain!
        have hZ : (2 : ℤ) * ((s : ℤ) - (r : ℤ)) * ((k : ℤ) - 1) ≤
            (s : ℤ) * ((k : ℤ) - 2) + (Δ₀.natAbs.factorization p : ℤ) := by
          have hsr : r ≤ s := by omega
          have hk1 : 1 ≤ k := by omega
          have hk2' : 2 ≤ k := by omega
          have hsub1 : ((s - r : ℕ) : ℤ) = (s : ℤ) - (r : ℤ) := Nat.cast_sub hsr
          have hsub2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
          have hsub3 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Nat.cast_sub hk2'
          have hcast : ((2 * ((s - r) * (k - 1)) : ℕ) : ℤ) ≤
              ((s * (k - 2) + Δ₀.natAbs.factorization p : ℕ) : ℤ) := by exact_mod_cast hmul_le
          push_cast [hsub1, hsub2, hsub3] at hcast
          linarith
        have hdiff : (2 : ℤ) * ((s : ℤ) - (r : ℤ)) * ((k : ℤ) - 1) - (s : ℤ) * ((k : ℤ) - 2) =
            ((s : ℤ) - 2 * (r : ℤ)) * (k : ℤ) + 2 * (r : ℤ) := by ring
        have hge1 : (1 : ℤ) ≤ (s : ℤ) - 2 * (r : ℤ) := by omega
        have hkpos : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
        have hrpos : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
        have hkZ : (k : ℤ) ≤ (Δ₀.natAbs.factorization p : ℤ) := by nlinarith
        exact_mod_cast hkZ
      have hvp_le : Δ₀.natAbs.factorization p ≤ Δ₀.natAbs := factorization_le_self hp
      exact ⟨k, le_trans (le_trans hk_le_vp hvp_le) (le_max_right _ _), hk⟩

/-- Case 2: Double real root `t² = 4d` (`d ≠ 0`) forces `k ≤ B * (|x₁| + B * |x₀|)²`. -/
private lemma skolem_double_root {t d x₀ x₁ : ℤ} (hd0 : d ≠ 0)
    (hdisc : t * t - 4 * d = 0) (hex : ∃ k, recSeq t d x₀ x₁ k = 0) :
    let B := t.natAbs + d.natAbs + 1
    ∃ k ≤ max 6 (B * (x₁.natAbs + B * x₀.natAbs) ^ 2), recSeq t d x₀ x₁ k = 0 := by
  intro B
  by_cases hx0 : x₀ = 0
  · exact ⟨0, Nat.zero_le _, by simp [recSeq, hx0]⟩
  · have ht_even : 2 ∣ t := by
      have h4 : 2 ∣ t * t := ⟨2 * d, by linarith⟩
      exact Int.prime_two.dvd_or_dvd h4 |>.elim id id
    obtain ⟨lam, hlam⟩ := ht_even
    have hd_eq : d = lam * lam := by rw [hlam] at hdisc; linarith
    have hlam0 : lam ≠ 0 := by intro h; rw [h] at hd_eq; simp at hd_eq; exact hd0 hd_eq
    have hform : ∀ k : ℕ, lam * recSeq t d x₀ x₁ k =
        lam ^ k * (lam * x₀ + (k : ℤ) * (x₁ - lam * x₀)) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 => simp [recSeq]
        | 1 => simp [recSeq]
        | k' + 2 =>
          have ih1 := ih (k' + 1) (by omega)
          have ih0 := ih k' (by omega)
          change lam * (t * recSeq t d x₀ x₁ (k' + 1) - d * recSeq t d x₀ x₁ k') = _
          have hrew : lam * (t * recSeq t d x₀ x₁ (k' + 1) - d * recSeq t d x₀ x₁ k') =
              t * (lam * recSeq t d x₀ x₁ (k' + 1)) - d * (lam * recSeq t d x₀ x₁ k') := by ring
          rw [hrew, ih1, ih0, hlam, hd_eq]
          push_cast
          ring
    obtain ⟨k, hk⟩ := hex
    have hzero := hform k
    rw [hk, mul_zero] at hzero
    have hlin : lam * x₀ + (k : ℤ) * (x₁ - lam * x₀) = 0 :=
      (mul_eq_zero.mp hzero.symm).resolve_left (pow_ne_zero k hlam0)
    have hprod_eq : (k : ℤ) * (x₁ - lam * x₀) = -(lam * x₀) := by linarith
    have hne : x₁ - lam * x₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod_eq
      exact mul_ne_zero hlam0 hx0 (neg_eq_zero.mp hprod_eq.symm)
    have habs_eq : k * (x₁ - lam * x₀).natAbs = (lam * x₀).natAbs := by
      have h := congrArg Int.natAbs hprod_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at h
      exact h
    have hpos : 1 ≤ (x₁ - lam * x₀).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hk_le1 : k ≤ lam.natAbs * x₀.natAbs := by
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * (x₁ - lam * x₀).natAbs := Nat.mul_le_mul_left k hpos
        _ = (lam * x₀).natAbs := habs_eq
        _ = lam.natAbs * x₀.natAbs := Int.natAbs_mul lam x₀
    have hlam_le : lam.natAbs ≤ t.natAbs := by
      have : t.natAbs = 2 * lam.natAbs := by rw [hlam, Int.natAbs_mul]; simp
      omega
    have hx0_pos : 1 ≤ x₀.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx0)
    have hB_ge : t.natAbs ≤ B := by omega
    have hk_le2 : k ≤ B * (x₁.natAbs + B * x₀.natAbs) ^ 2 := by
      have h1 : lam.natAbs * x₀.natAbs ≤ B * x₀.natAbs := Nat.mul_le_mul_right _ (le_trans hlam_le hB_ge)
      have h2 : x₀.natAbs ≤ (x₁.natAbs + B * x₀.natAbs) ^ 2 := by
        have ha : x₀.natAbs ≤ B * x₀.natAbs := Nat.le_mul_of_pos_left _ (by omega)
        have hb : x₀.natAbs ≤ x₁.natAbs + B * x₀.natAbs := le_trans ha (Nat.le_add_left _ _)
        nlinarith
      exact le_trans hk_le1 (le_trans h1 (Nat.mul_le_mul_left B h2))
    exact ⟨k, le_trans hk_le2 (le_max_right _ _), hk⟩

/-- Case 3: Distinct real roots `t² - 4d > 0` (`d ≠ 0`) forces `k ≤ max 6 (B * (|x₁| + B * |x₀|)²)`. -/
private lemma skolem_distinct_real {t d x₀ x₁ : ℤ} (hd0 : d ≠ 0)
    (hdisc : 0 < t * t - 4 * d) (hex : ∃ k, recSeq t d x₀ x₁ k = 0) :
    let B := t.natAbs + d.natAbs + 1
    ∃ k ≤ max 6 (B * (x₁.natAbs + B * x₀.natAbs) ^ 2), recSeq t d x₀ x₁ k = 0 := by
  intro B
  by_cases hx0 : x₀ = 0
  · exact ⟨0, Nat.zero_le _, by simp [recSeq, hx0]⟩
  · by_cases ht0 : t = 0
    · obtain ⟨k, hklt, hk⟩ := exists_lt_of_scaled_periodic (P := 2) (c := -d) (by decide)
        (neg_ne_zero.mpr hd0) (fun k => by simp [recSeq, ht0]) hex
      exact ⟨k, le_trans (by omega : k ≤ 6) (le_max_left _ _), hk⟩
    · -- t ≠ 0, d ≠ 0, t² - 4d ≥ 1
      let D : ℝ := ((t * t - 4 * d : ℤ) : ℝ)
      have hD_ge1 : (1 : ℝ) ≤ D := by
        have h1 : (1 : ℤ) ≤ t * t - 4 * d := by omega
        change (1 : ℝ) ≤ ((t * t - 4 * d : ℤ) : ℝ)
        exact_mod_cast h1
      let s : ℝ := Real.sqrt D
      have hs_ge1 : 1 ≤ s := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hD_ge1
      have hs_sq : s ^ 2 = D := Real.sq_sqrt (by linarith)
      let lam1 : ℝ := if 0 < t then ((t : ℝ) + s) / 2 else ((t : ℝ) - s) / 2
      let lam2 : ℝ := if 0 < t then ((t : ℝ) - s) / 2 else ((t : ℝ) + s) / 2
      have hsum : lam1 + lam2 = (t : ℝ) := by
        dsimp only [lam1, lam2]; split_ifs <;> ring
      have hprod : lam1 * lam2 = (d : ℝ) := by
        have hD_eq : D = (t : ℝ) ^ 2 - 4 * (d : ℝ) := by simp [D]; ring
        dsimp only [lam1, lam2]; split_ifs <;> nlinarith [hs_sq, hD_eq]
      have hne_lam : lam1 ≠ lam2 := by
        dsimp only [lam1, lam2]; split_ifs <;> intro heq <;> linarith
      have hlam1_ne0 : lam1 ≠ 0 := by
        intro h; rw [h, zero_mul] at hprod; exact hd0 (by exact_mod_cast hprod.symm)
      have hlam2_ne0 : lam2 ≠ 0 := by
        intro h; rw [h, mul_zero] at hprod; exact hd0 (by exact_mod_cast hprod.symm)
      -- Binet formula: (lam1 - lam2) * x_k = (x1 - lam2 * x0) * lam1^k - (x1 - lam1 * x0) * lam2^k
      have hbinet : ∀ k : ℕ, (lam1 - lam2) * (recSeq t d x₀ x₁ k : ℝ) =
          ((x₁ : ℝ) - lam2 * (x₀ : ℝ)) * lam1 ^ k - ((x₁ : ℝ) - lam1 * (x₀ : ℝ)) * lam2 ^ k := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          match k with
          | 0 => simp [recSeq]; ring
          | 1 => simp [recSeq]; ring
          | k' + 2 =>
            have ih1 := ih (k' + 1) (by omega)
            have ih0 := ih k' (by omega)
            have hrec : (recSeq t d x₀ x₁ (k' + 2) : ℝ) =
                (t : ℝ) * (recSeq t d x₀ x₁ (k' + 1) : ℝ) - (d : ℝ) * (recSeq t d x₀ x₁ k' : ℝ) := by
              change ((t * recSeq t d x₀ x₁ (k' + 1) - d * recSeq t d x₀ x₁ k' : ℤ) : ℝ) = _
              push_cast; rfl
            rw [hrec]
            have h1 : lam1 ^ (k' + 2) = (t : ℝ) * lam1 ^ (k' + 1) - (d : ℝ) * lam1 ^ k' := by
              have hq : lam1 ^ 2 = (t : ℝ) * lam1 - (d : ℝ) := by
                rw [← hsum, ← hprod]; ring
              calc lam1 ^ (k' + 2) = lam1 ^ 2 * lam1 ^ k' := by ring
                _ = ((t : ℝ) * lam1 - (d : ℝ)) * lam1 ^ k' := by rw [hq]
                _ = (t : ℝ) * lam1 ^ (k' + 1) - (d : ℝ) * lam1 ^ k' := by ring
            have h2 : lam2 ^ (k' + 2) = (t : ℝ) * lam2 ^ (k' + 1) - (d : ℝ) * lam2 ^ k' := by
              have hq : lam2 ^ 2 = (t : ℝ) * lam2 - (d : ℝ) := by
                rw [← hsum, ← hprod]; ring
              calc lam2 ^ (k' + 2) = lam2 ^ 2 * lam2 ^ k' := by ring
                _ = ((t : ℝ) * lam2 - (d : ℝ)) * lam2 ^ k' := by rw [hq]
                _ = (t : ℝ) * lam2 ^ (k' + 1) - (d : ℝ) * lam2 ^ k' := by ring
            rw [h1, h2]
            linear_combination (t : ℝ) * ih1 - (d : ℝ) * ih0
      have hint_abs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      -- Magnitude bounds: |lam1| - |lam2| ≥ 1 and |lam1| ≤ B
      have habs_t_ge1 : (1 : ℝ) ≤ |(t : ℝ)| := by
        rw [hint_abs]
        have h1 : (1 : ℕ) ≤ t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht0)
        exact_mod_cast h1
      have hlam1_abs : |lam1| = (|(t : ℝ)| + s) / 2 := by
        by_cases h : 0 < t
        · have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h
          simp only [lam1, if_pos h, abs_of_pos htR]
          exact abs_of_pos (by linarith)
        · have htR : (t : ℝ) < 0 := by
            have : t < 0 := lt_of_le_of_ne (not_lt.mp h) ht0
            exact_mod_cast this
          simp only [lam1, if_neg h, abs_of_neg htR]
          rw [abs_of_neg (by linarith)]; ring
      have hlam2_abs : |lam2| = |(|(t : ℝ)| - s)| / 2 := by
        by_cases h : 0 < t
        · have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h
          simp only [lam2, if_pos h, abs_of_pos htR, abs_div, abs_two]
        · have htR : (t : ℝ) < 0 := by
            have : t < 0 := lt_of_le_of_ne (not_lt.mp h) ht0
            exact_mod_cast this
          simp only [lam2, if_neg h, abs_of_neg htR, abs_div, abs_two]
          congr 1
          rw [show (t : ℝ) + s = -(-(t : ℝ) - s) by ring, abs_neg]
      have hgap : 1 ≤ |lam1| - |lam2| := by
        rw [hlam1_abs, hlam2_abs]
        rcases le_or_gt s |(t : ℝ)| with hle | hgt
        · have hab : |(|(t : ℝ)| - s)| = |(t : ℝ)| - s := abs_of_nonneg (by linarith)
          rw [hab]; linarith
        · have hab : |(|(t : ℝ)| - s)| = s - |(t : ℝ)| := by
            rw [abs_of_neg (by linarith)]; ring
          rw [hab]; linarith
      have hB_eq : (B : ℝ) = |(t : ℝ)| + |(d : ℝ)| + 1 := by
        simp only [B, Nat.cast_add, Nat.cast_one, hint_abs]
      have hlam1_le_B : |lam1| ≤ (B : ℝ) := by
        have hD_le : D ≤ (|(t : ℝ)| + 2 * |(d : ℝ)| + 1) ^ 2 := by
          have hD_eq : D = (t : ℝ) ^ 2 - 4 * (d : ℝ) := by simp [D]; ring
          have ht2 : (t : ℝ) ^ 2 = |(t : ℝ)| ^ 2 := (sq_abs _).symm
          have hd_le : -(d : ℝ) ≤ |(d : ℝ)| := neg_le_abs _
          have ha : 0 ≤ |(t : ℝ)| := abs_nonneg _
          have hb : 0 ≤ |(d : ℝ)| := abs_nonneg _
          nlinarith
        have hs_le : s ≤ |(t : ℝ)| + 2 * |(d : ℝ)| + 1 := by
          have hnn : 0 ≤ |(t : ℝ)| + 2 * |(d : ℝ)| + 1 := by positivity
          calc s = Real.sqrt D := rfl
            _ ≤ Real.sqrt ((|(t : ℝ)| + 2 * |(d : ℝ)| + 1) ^ 2) := Real.sqrt_le_sqrt hD_le
            _ = |(t : ℝ)| + 2 * |(d : ℝ)| + 1 := Real.sqrt_sq hnn
        rw [hlam1_abs, hB_eq]; linarith
      have hlam2_pos : 0 < |lam2| := abs_pos.mpr hlam2_ne0
      have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
      have hratio : 1 + 1 / (B : ℝ) ≤ |lam1| / |lam2| := by
        have h1 : |lam2| ≤ (B : ℝ) := by linarith
        have h2 : 1 / (B : ℝ) ≤ (|lam1| - |lam2|) / |lam2| := by
          rw [div_le_div_iff₀ hB_pos hlam2_pos]
          nlinarith
        have h3 : |lam1| / |lam2| = 1 + (|lam1| - |lam2|) / |lam2| := by
          field_simp [ne_of_gt hlam2_pos]; ring
        linarith
      -- Now analyze the zero `x_k = 0`
      obtain ⟨k, hk⟩ := hex
      have hzk := hbinet k
      rw [hk, Int.cast_zero, mul_zero] at hzk
      set c1 : ℝ := (x₁ : ℝ) - lam2 * (x₀ : ℝ)
      set c2 : ℝ := (x₁ : ℝ) - lam1 * (x₀ : ℝ)
      have heq : c1 * lam1 ^ k = c2 * lam2 ^ k := by linarith
      have hc1_ne : c1 ≠ 0 := by
        intro hc1
        rw [hc1, zero_mul] at heq
        have hc2 : c2 = 0 := (mul_eq_zero.mp heq.symm).resolve_right (pow_ne_zero k hlam2_ne0)
        have : (lam1 - lam2) * (x₀ : ℝ) = c1 - c2 := by simp [c1, c2]; ring
        rw [hc1, hc2, sub_self] at this
        have hx0R : (x₀ : ℝ) = 0 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne_lam)
        exact hx0 (by exact_mod_cast hx0R)
      have hc2_ne : c2 ≠ 0 := by
        intro hc2
        rw [hc2, zero_mul] at heq
        exact hc1_ne ((mul_eq_zero.mp heq).resolve_right (pow_ne_zero k hlam1_ne0))
      -- Conjugate product: c1 * c2 = x1^2 - t*x1*x0 + d*x0^2 is a nonzero integer!
      have hcprod : c1 * c2 = ((x₁ * x₁ - t * x₁ * x₀ + d * x₀ * x₀ : ℤ) : ℝ) := by
        simp only [c1, c2]
        push_cast
        rw [← hprod, ← hsum]
        ring
      have hnorm_ge1 : (1 : ℝ) ≤ |c1| * |c2| := by
        have hneZ : x₁ * x₁ - t * x₁ * x₀ + d * x₀ * x₀ ≠ 0 := by
          intro h0
          have h0R : c1 * c2 = 0 := by rw [hcprod, h0, Int.cast_zero]
          exact mul_ne_zero hc1_ne hc2_ne h0R
        have h1 : (1 : ℕ) ≤ (x₁ * x₁ - t * x₁ * x₀ + d * x₀ * x₀).natAbs :=
          Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hneZ)
        have h2 : (1 : ℝ) ≤ |(c1 * c2)| := by
          rw [hcprod, hint_abs]
          exact_mod_cast h1
        rwa [abs_mul] at h2
      have hpow_eq : (|lam1| / |lam2|) ^ k = |c2| / |c1| := by
        have habs := congrArg abs heq
        simp only [abs_mul, abs_pow] at habs
        rw [div_pow, div_eq_div_iff (pow_ne_zero k (ne_of_gt hlam2_pos)) (abs_ne_zero.mpr hc1_ne)]
        linarith
      have hratio_le : |c2| / |c1| ≤ |c2| ^ 2 := by
        have hc1_pos : 0 < |c1| := abs_pos.mpr hc1_ne
        rw [div_le_iff₀ hc1_pos]
        nlinarith [abs_nonneg c2]
      have hc2_le : |c2| ≤ (x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ) := by
        calc |c2| = |(x₁ : ℝ) - lam1 * (x₀ : ℝ)| := rfl
          _ ≤ |(x₁ : ℝ)| + |lam1 * (x₀ : ℝ)| := abs_sub _ _
          _ = (x₁.natAbs : ℝ) + |lam1| * (x₀.natAbs : ℝ) := by rw [abs_mul, hint_abs, hint_abs]
          _ ≤ (x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ) := by
              have : 0 ≤ (x₀.natAbs : ℝ) := Nat.cast_nonneg _
              nlinarith
      -- Bernoulli's inequality: 1 + m / B ≤ (1 + 1 / B) ^ m
      have hbern_all : ∀ m : ℕ, 1 + (m : ℝ) / (B : ℝ) ≤ (1 + 1 / (B : ℝ)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have hm : 0 ≤ (m : ℝ) / (B : ℝ) := by positivity
          have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
          have hcast : ((m + 1 : ℕ) : ℝ) / (B : ℝ) = (m : ℝ) / (B : ℝ) + 1 / (B : ℝ) := by
            push_cast; ring
          rw [hcast]
          nlinarith
      have hbern : 1 + (k : ℝ) / (B : ℝ) ≤ (1 + 1 / (B : ℝ)) ^ k := hbern_all k
      have hpow_ge : (1 + 1 / (B : ℝ)) ^ k ≤ (|lam1| / |lam2|) ^ k :=
        pow_le_pow_left₀ (by positivity) hratio k
      have hboundR : (k : ℝ) ≤ (B : ℝ) * ((x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ)) ^ 2 := by
        have h1 : 1 + (k : ℝ) / (B : ℝ) ≤ ((x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ)) ^ 2 := by
          calc 1 + (k : ℝ) / (B : ℝ) ≤ (|lam1| / |lam2|) ^ k := le_trans hbern hpow_ge
            _ = |c2| / |c1| := hpow_eq
            _ ≤ |c2| ^ 2 := hratio_le
            _ ≤ ((x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg c2) hc2_le 2
        have h2 : (k : ℝ) / (B : ℝ) ≤ ((x₁.natAbs : ℝ) + (B : ℝ) * (x₀.natAbs : ℝ)) ^ 2 := by linarith
        exact (div_le_iff₀ hB_pos).mp h2 |>.trans_eq (mul_comm _ _)
      have hk_le : k ≤ B * (x₁.natAbs + B * x₀.natAbs) ^ 2 := by
        have hcast : (k : ℝ) ≤ ((B * (x₁.natAbs + B * x₀.natAbs) ^ 2 : ℕ) : ℝ) := by
          push_cast; exact hboundR
        exact_mod_cast hcast
      exact ⟨k, le_trans hk_le (le_max_right _ _), hk⟩

/-- Unified polynomial bound for all order-2 integer linear recurrences with `d ≠ 0`. -/
theorem skolem_order2_bound {t d x₀ x₁ : ℤ} (hd0 : d ≠ 0)
    (hex : ∃ k : ℕ, recSeq t d x₀ x₁ k = 0) :
    let B := t.natAbs + d.natAbs + 1
    let K := 6 + (t.natAbs * x₁.natAbs * x₀.natAbs + d.natAbs * x₀.natAbs ^ 2 + x₁.natAbs ^ 2) +
      B * (x₁.natAbs + B * x₀.natAbs) ^ 2
    ∃ k ≤ K, recSeq t d x₀ x₁ k = 0 := by
  intro B K
  have hΔ_le : ((t * x₁ - d * x₀) * x₀ - x₁ ^ 2).natAbs ≤
      t.natAbs * x₁.natAbs * x₀.natAbs + d.natAbs * x₀.natAbs ^ 2 + x₁.natAbs ^ 2 := by
    have hrew : (t * x₁ - d * x₀) * x₀ - x₁ ^ 2 = (t * x₁ * x₀ - d * (x₀ * x₀)) - x₁ * x₁ := by ring
    rw [hrew]
    calc ((t * x₁ * x₀ - d * (x₀ * x₀)) - x₁ * x₁).natAbs
        ≤ (t * x₁ * x₀ - d * (x₀ * x₀)).natAbs + (x₁ * x₁).natAbs := Int.natAbs_sub_le _ _
      _ ≤ ((t * x₁ * x₀).natAbs + (d * (x₀ * x₀)).natAbs) + (x₁ * x₁).natAbs :=
          Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
      _ = t.natAbs * x₁.natAbs * x₀.natAbs + d.natAbs * x₀.natAbs ^ 2 + x₁.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, sq]
  rcases lt_trichotomy (t * t - 4 * d) 0 with hneg | hzero | hpos
  · by_cases hdvd : d ∣ t * t
    · obtain ⟨k, hk, h0⟩ := skolem_root_of_unity hd0 hneg hdvd hex
      exact ⟨k, by dsimp only [K]; omega, h0⟩
    · obtain ⟨k, hk, h0⟩ := skolem_complex_padic hd0 hneg hdvd hex
      exact ⟨k, by dsimp only [K]; omega, h0⟩
  · obtain ⟨k, hk, h0⟩ := skolem_double_root hd0 hzero hex
    exact ⟨k, by dsimp only [B, K] at hk ⊢; omega, h0⟩
  · obtain ⟨k, hk, h0⟩ := skolem_distinct_real hd0 hpos hex
    exact ⟨k, by dsimp only [B, K] at hk ⊢; omega, h0⟩

/-! ### Part 3: Linking Matrix Powers `A * M ^ k * B = 0` to `recSeq` -/

/-- `L¹` norm of a matrix tuple. -/
private def norm1Q (q : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  q.1.natAbs + q.2.1.natAbs + q.2.2.1.natAbs + q.2.2.2.natAbs

/-- Entry-independent polynomial Skolem bound for `A * M ^ k * B = 0`. -/
private def pairBound (A M B : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  let t := (trQ M).natAbs
  let d := (detQ M).natAbs
  let bm := t + d + 1
  let s0 := norm1Q (mulQ A B)
  let s1 := norm1Q (mulQ (mulQ A M) B)
  6 + (t * s1 * s0 + d * s0 * s0 + s1 * s1) + bm * (s1 + bm * s0) * (s1 + bm * s0)

/-- 2 × 2 Cayley–Hamilton identity `M ^ 2 = tr(M) • M - det(M) • 1`. -/
private lemma cayley_hamilton_2x2 (M : ℤ × ℤ × ℤ × ℤ) :
    toMat M * toMat M = trQ M • toMat M - detQ M • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toMat, trQ, detQ, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero] <;> ring

/-- Every entry `(A * M ^ k * B) i j` obeys the order-2 recurrence of `M`. -/
private lemma entry_pow_eq_recSeq (A M B : ℤ × ℤ × ℤ × ℤ) (i j : Fin 2) (k : ℕ) :
    (toMat A * (toMat M) ^ k * toMat B) i j =
      recSeq (trQ M) (detQ M) ((toMat A * toMat B) i j) ((toMat A * toMat M * toMat B) i j) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [recSeq]
    | 1 => simp [recSeq]
    | k' + 2 =>
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hpow : (toMat M) ^ (k' + 2) =
          trQ M • (toMat M) ^ (k' + 1) - detQ M • (toMat M) ^ k' := by
        calc (toMat M) ^ (k' + 2)
            = (toMat M * toMat M) * (toMat M) ^ k' := by rw [pow_succ', pow_succ', Matrix.mul_assoc]
          _ = (trQ M • toMat M - detQ M • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * (toMat M) ^ k' := by
              rw [cayley_hamilton_2x2]
          _ = trQ M • (toMat M * (toMat M) ^ k') - detQ M • (toMat M) ^ k' := by
              rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
          _ = trQ M • (toMat M) ^ (k' + 1) - detQ M • (toMat M) ^ k' := by
              rw [pow_succ']
      have hmat : toMat A * (toMat M) ^ (k' + 2) * toMat B =
          trQ M • (toMat A * (toMat M) ^ (k' + 1) * toMat B) -
            detQ M • (toMat A * (toMat M) ^ k' * toMat B) := by
        rw [hpow, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hmat]
      change trQ M * (toMat A * (toMat M) ^ (k' + 1) * toMat B) i j -
          detQ M * (toMat A * (toMat M) ^ k' * toMat B) i j =
        trQ M * recSeq (trQ M) (detQ M) _ _ (k' + 1) -
          detQ M * recSeq (trQ M) (detQ M) _ _ k'
      rw [ih1, ih0]

/-- For rank-1 nonzero `A, B`, there is a single pivot entry `(r₀, c₁)` whose vanishing
is equivalent to `A * X * B = 0` for every matrix `X`. -/
private lemma rank1_sandwich_pivot {A B : ℤ × ℤ × ℤ × ℤ}
    (hAsing : IsSing A) (hAne0 : toMat A ≠ 0)
    (hBsing : IsSing B) (hBne0 : toMat B ≠ 0) :
    ∃ r₀ c₁ : Fin 2, ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
      toMat A * X * toMat B = 0 ↔ (toMat A * X * toMat B) r₀ c₁ = 0 := by
  have hexA : ∃ r₀ c₀ : Fin 2, toMat A r₀ c₀ ≠ 0 := by
    by_contra h; push Not at h; exact hAne0 (by ext i j; exact h i j)
  have hexB : ∃ r₁ c₁ : Fin 2, toMat B r₁ c₁ ≠ 0 := by
    by_contra h; push Not at h; exact hBne0 (by ext i j; exact h i j)
  obtain ⟨r₀, c₀, hA0⟩ := hexA
  obtain ⟨r₁, c₁, hB0⟩ := hexB
  have hAdet : (toMat A).det = 0 := by rw [toMat_det]; exact hAsing
  have hBdet : (toMat B).det = 0 := by rw [toMat_det]; exact hBsing
  refine ⟨r₀, c₁, fun X => ⟨fun h => by rw [h]; rfl, fun hrc => ?_⟩⟩
  -- For every i j: A r₀ c₀ * B r₁ c₁ * (A * X * B) i j = A i c₀ * (A * X * B) r₀ c₁ * B r₁ j?
  -- Wait: A r₀ c₀ * B r₁ c₁ * (A * X * B) i j = A i c₀ * B r₁ j * S, where
  -- A r₀ c₀ * B r₁ c₁ * (A * X * B) r₀ c₁ = A r₀ c₀ * B r₁ c₁ * S!
  let S : ℤ := ∑ k : Fin 2, ∑ l : Fin 2, toMat A r₀ k * X k l * toMat B l c₁
  have hfactor : ∀ i j : Fin 2,
      toMat A r₀ c₀ * toMat B r₁ c₁ * (toMat A * X * toMat B) i j =
        toMat A i c₀ * toMat B r₁ j * S := by
    intro i j
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two]
    have ha0 := singular_outer_prod hAdet r₀ c₀ i 0
    have ha1 := singular_outer_prod hAdet r₀ c₀ i 1
    have hb0 := singular_outer_prod hBdet r₁ c₁ 0 j
    have hb1 := singular_outer_prod hBdet r₁ c₁ 1 j
    linear_combination
      (toMat B r₁ c₁ * X 0 0 * toMat B 0 j + toMat B r₁ c₁ * X 0 1 * toMat B 1 j) * ha0 +
      (toMat B r₁ c₁ * X 1 0 * toMat B 0 j + toMat B r₁ c₁ * X 1 1 * toMat B 1 j) * ha1 +
      (toMat A i c₀ * toMat A r₀ 0 * X 0 0 + toMat A i c₀ * toMat A r₀ 1 * X 1 0) * hb0 +
      (toMat A i c₀ * toMat A r₀ 0 * X 0 1 + toMat A i c₀ * toMat A r₀ 1 * X 1 1) * hb1
  have hS0 : S = 0 := by
    have h0 := hfactor r₀ c₁
    rw [hrc, mul_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hA0 hB0)
  ext i j
  have hij := hfactor i j
  rw [hS0, mul_zero] at hij
  exact (mul_eq_zero.mp hij).resolve_left (mul_ne_zero hA0 hB0)

private lemma entry_natAbs_le_norm1Q (q : ℤ × ℤ × ℤ × ℤ) (i j : Fin 2) :
    (toMat q i j).natAbs ≤ norm1Q q := by
  fin_cases i <;> fin_cases j <;> simp [toMat, norm1Q] <;> omega

/-- Complete 2D Skolem bound for `A * M ^ k * B = 0` with `A, B` rank-1 nonzero and `det M ≠ 0`. -/
theorem pair_skolem_iff {A M B : ℤ × ℤ × ℤ × ℤ}
    (hAsing : IsSing A) (hAne0 : toMat A ≠ 0)
    (hBsing : IsSing B) (hBne0 : toMat B ≠ 0)
    (hMns : ¬ IsSing M) :
    (∃ k : ℕ, toMat A * (toMat M) ^ k * toMat B = 0) ↔
    (∃ k ≤ pairBound A M B, toMat A * (toMat M) ^ k * toMat B = 0) := by
  constructor
  · intro hex
    obtain ⟨r₀, c₁, hpiv⟩ := rank1_sandwich_pivot hAsing hAne0 hBsing hBne0
    have hex_rec : ∃ k : ℕ,
        recSeq (trQ M) (detQ M) ((toMat A * toMat B) r₀ c₁)
          ((toMat A * toMat M * toMat B) r₀ c₁) k = 0 := by
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      rw [← entry_pow_eq_recSeq A M B r₀ c₁ k]
      exact (hpiv _).mp hk
    obtain ⟨k, hkle, hk0⟩ := skolem_order2_bound hMns hex_rec
    refine ⟨k, ?_, (hpiv _).mpr (by rw [entry_pow_eq_recSeq]; exact hk0)⟩
    have hx0_le : ((toMat A * toMat B) r₀ c₁).natAbs ≤ norm1Q (mulQ A B) := by
      rw [← toMat_mulQ]; exact entry_natAbs_le_norm1Q _ r₀ c₁
    have hx1_le : ((toMat A * toMat M * toMat B) r₀ c₁).natAbs ≤ norm1Q (mulQ (mulQ A M) B) := by
      rw [← toMat_mulQ, ← toMat_mulQ]; exact entry_natAbs_le_norm1Q _ r₀ c₁
    refine le_trans hkle ?_
    dsimp only [pairBound]
    set t := (trQ M).natAbs
    set d := (detQ M).natAbs
    set bm := t + d + 1
    set s0 := norm1Q (mulQ A B)
    set s1 := norm1Q (mulQ (mulQ A M) B)
    set x0 := ((toMat A * toMat B) r₀ c₁).natAbs
    set x1 := ((toMat A * toMat M * toMat B) r₀ c₁).natAbs
    have h1 : t * x1 * x0 ≤ t * s1 * s0 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left t hx1_le) hx0_le
    have h2 : d * x0 ^ 2 ≤ d * s0 * s0 := by
      rw [sq, Nat.mul_assoc]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul hx0_le hx0_le)
    have h3 : x1 ^ 2 ≤ s1 * s1 := by rw [sq]; exact Nat.mul_le_mul hx1_le hx1_le
    have h4 : x1 + bm * x0 ≤ s1 + bm * s0 :=
      Nat.add_le_add hx1_le (Nat.mul_le_mul_left bm hx0_le)
    have h5 : bm * (x1 + bm * x0) ^ 2 ≤ bm * (s1 + bm * s0) * (s1 + bm * s0) := by
      rw [sq, Nat.mul_assoc]; exact Nat.mul_le_mul_left bm (Nat.mul_le_mul h4 h4)
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-! ### Part 4: Primitive-Recursive Arithmetic on `ℤ` and `List (ℤ × ℤ × ℤ × ℤ)` -/

private def isNegZ (z : ℤ) : Bool := (Encodable.encode z).bodd

private def magZ (z : ℤ) : ℕ :=
  cond (isNegZ z) ((Encodable.encode z).div2 + 1) (Encodable.encode z).div2

private def encodeMkZ (neg : Bool) (m : ℕ) : ℕ :=
  cond (neg && !decide (m = 0)) (2 * m - 1) (2 * m)

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rw [Equiv.intEquivNat, Equiv.trans_apply]
  change Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rw [Equiv.intEquivNat, Equiv.trans_apply]
  change Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  simp

private lemma isNegZ_eq (z : ℤ) : isNegZ z = decide (z < 0) := by
  cases z with
  | ofNat n => simp [isNegZ, encode_int_ofNat, Nat.bodd_mul]
  | negSucc n => simp [isNegZ, encode_int_negSucc, Nat.bodd_succ, Nat.bodd_mul]

private lemma magZ_eq (z : ℤ) : magZ z = z.natAbs := by
  cases z with
  | ofNat n => simp [magZ, isNegZ, encode_int_ofNat, Nat.bodd_mul, Nat.div2_val]
  | negSucc n => simp [magZ, isNegZ, encode_int_negSucc, Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]

private lemma encode_eq_encodeMkZ (z : ℤ) :
    Encodable.encode z = encodeMkZ (decide (z < 0)) z.natAbs := by
  cases z with
  | ofNat n =>
    have hnn : ¬ ((n : ℤ) < 0) := by omega
    simp [encode_int_ofNat, encodeMkZ, hnn]
  | negSucc n =>
    simp only [encode_int_negSucc, encodeMkZ, Int.negSucc_lt_zero, decide_true,
      Int.natAbs_negSucc, Nat.succ_ne_zero, decide_false, Bool.not_false, Bool.and_self, cond_true]
    omega

private lemma primrec_isNegZ : Primrec isNegZ :=
  Primrec.nat_bodd.comp Primrec.encode

private lemma primrec_natAbs : Primrec Int.natAbs :=
  (Primrec.cond primrec_isNegZ
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.nat_div2.comp Primrec.encode)).of_eq magZ_eq

private lemma primrec_encodeMkZ : Primrec₂ encodeMkZ := by
  have hcond : Primrec (fun p : Bool × ℕ => p.1 && !decide (p.2 = 0)) :=
    Primrec.and.comp Primrec.fst
      (Primrec.not.comp ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide))
  exact (Primrec.cond hcond
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun p => by
      cases p.1 <;> simp [encodeMkZ]

private lemma primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  rw [← Primrec.encode_iff]
  refine (primrec_encodeMkZ.comp (Primrec.not.comp primrec_isNegZ) primrec_natAbs).of_eq fun z => ?_
  rw [encode_eq_encodeMkZ (-z), Int.natAbs_neg, isNegZ_eq]
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [encodeMkZ]
    | succ n =>
      have h1 : ¬ ((Nat.succ n : ℤ) < 0) := by omega
      have h2 : -(Nat.succ n : ℤ) < 0 := by omega
      simp only [Int.ofNat_eq_natCast, h1, h2, decide_false, decide_true, Bool.not_false]
  | negSucc n =>
    have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have h2 : ¬ (-(Int.negSucc n) < 0) := by omega
    simp only [h1, h2, decide_true, decide_false, Bool.not_true]

private lemma primrec_int_mul : Primrec₂ (fun x y : ℤ => x * y) := by
  rw [← Primrec₂.encode_iff]
  have hxor : Primrec₂ (fun a b : Bool => xor a b) :=
    (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq fun p => by
      cases p.1 <;> cases p.2 <;> rfl
  refine (primrec_encodeMkZ.comp
    (hxor.comp (primrec_isNegZ.comp Primrec.fst) (primrec_isNegZ.comp Primrec.snd))
    (Primrec.nat_mul.comp (primrec_natAbs.comp Primrec.fst) (primrec_natAbs.comp Primrec.snd))).of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  dsimp only
  rw [encode_eq_encodeMkZ (x * y), Int.natAbs_mul, isNegZ_eq, isNegZ_eq]
  by_cases hx : x = 0
  · subst hx; simp [encodeMkZ]
  · by_cases hy : y = 0
    · subst hy; simp [encodeMkZ]
    · rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
      · have hpos : 0 < x * y := mul_pos_of_neg_of_neg hx' hy'
        simp [hx', hy', not_lt.mpr hpos.le, encodeMkZ]
      · have hneg : x * y < 0 := mul_neg_of_neg_of_pos hx' hy'
        simp [hx', not_lt.mpr hy'.le, hneg, encodeMkZ]
      · have hneg : x * y < 0 := mul_neg_of_pos_of_neg hx' hy'
        simp [not_lt.mpr hx'.le, hy', hneg, encodeMkZ]
      · have hpos : 0 < x * y := mul_pos hx' hy'
        simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le, not_lt.mpr hpos.le, encodeMkZ]

private lemma primrec_int_add : Primrec₂ (fun x y : ℤ => x + y) := by
  rw [← Primrec₂.encode_iff]
  let nx : ℤ × ℤ → Bool := fun p => isNegZ p.1
  let ny : ℤ × ℤ → Bool := fun p => isNegZ p.2
  let mx : ℤ × ℤ → ℕ := fun p => p.1.natAbs
  let my : ℤ × ℤ → ℕ := fun p => p.2.natAbs
  have hnx : Primrec nx := primrec_isNegZ.comp Primrec.fst
  have hny : Primrec ny := primrec_isNegZ.comp Primrec.snd
  have hmx : Primrec mx := primrec_natAbs.comp Primrec.fst
  have hmy : Primrec my := primrec_natAbs.comp Primrec.snd
  have hsame : Primrec (fun p : ℤ × ℤ => decide (nx p = ny p)) := (Primrec.eq.comp hnx hny).decide
  have hle : Primrec (fun p : ℤ × ℤ => decide (my p ≤ mx p)) := (Primrec.nat_le.comp hmy hmx).decide
  have hresNeg : Primrec (fun p : ℤ × ℤ => cond (decide (nx p = ny p)) (nx p) (cond (decide (my p ≤ mx p)) (nx p) (ny p))) :=
    Primrec.cond hsame hnx (Primrec.cond hle hnx hny)
  have hresMag : Primrec (fun p : ℤ × ℤ => cond (decide (nx p = ny p)) (mx p + my p)
      (cond (decide (my p ≤ mx p)) (mx p - my p) (my p - mx p))) :=
    Primrec.cond hsame (Primrec.nat_add.comp hmx hmy)
      (Primrec.cond hle (Primrec.nat_sub.comp hmx hmy) (Primrec.nat_sub.comp hmy hmx))
  refine (primrec_encodeMkZ.comp hresNeg hresMag).of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  dsimp only
  rw [encode_eq_encodeMkZ (x + y)]
  simp only [nx, ny, mx, my, isNegZ_eq]
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, not_lt.mpr, decide_false, decide_true,
        cond_true, Int.natAbs_natCast, ← Nat.cast_add, encodeMkZ, Bool.false_and, cond_false]
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, not_lt.mpr, Int.negSucc_lt_zero,
        decide_false, decide_true, Bool.false_eq_true, cond_false, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      by_cases h : b + 1 ≤ a
      · have hge : (0 : ℤ) ≤ (a : ℤ) + Int.negSucc b := by omega
        have habs : ((a : ℤ) + Int.negSucc b).natAbs = a - (b + 1) := by omega
        simp [h, not_lt.mpr hge, habs, encodeMkZ]
      · have hlt : (a : ℤ) + Int.negSucc b < 0 := by omega
        have habs : ((a : ℤ) + Int.negSucc b).natAbs = b + 1 - a := by omega
        simp [h, hlt, habs, encodeMkZ]
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, not_lt.mpr, Int.negSucc_lt_zero,
        decide_false, decide_true, Bool.true_eq_false, cond_false, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      by_cases h : b ≤ a + 1
      · by_cases heq : b = a + 1
        · subst heq
          have hz : Int.negSucc a + ((a + 1 : ℕ) : ℤ) = 0 := by omega
          simp only [hz, lt_self_iff_false, decide_false, Int.natAbs_zero, encodeMkZ,
            Nat.succ_eq_add_one, le_refl, decide_true, cond_true, Nat.sub_self,
            Bool.not_true, Bool.and_false, cond_false]
        · have hlt : Int.negSucc a + (b : ℤ) < 0 := by omega
          have habs : (Int.negSucc a + (b : ℤ)).natAbs = a + 1 - b := by omega
          simp [h, hlt, habs, encodeMkZ]
      · have hge : (0 : ℤ) ≤ Int.negSucc a + (b : ℤ) := by omega
        have habs : (Int.negSucc a + (b : ℤ)).natAbs = b - (a + 1) := by omega
        simp [h, not_lt.mpr hge, habs, encodeMkZ]
    | negSucc b =>
      have hlt : Int.negSucc a + Int.negSucc b < 0 := by omega
      have habs : (Int.negSucc a + Int.negSucc b).natAbs = (a + 1) + (b + 1) := by omega
      simp [Int.negSucc_lt_zero, hlt, habs, encodeMkZ]

private lemma primrec_int_sub : Primrec₂ (fun x y : ℤ => x - y) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p =>
    (sub_eq_add_neg p.1 p.2).symm

private lemma primrec_q1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.1) := Primrec.fst
private lemma primrec_q2 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.1) := Primrec.fst.comp Primrec.snd
private lemma primrec_q3 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private lemma primrec_q4 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

private lemma primrec_detQ : Primrec detQ :=
  primrec_int_sub.comp
    (primrec_int_mul.comp primrec_q1 primrec_q4)
    (primrec_int_mul.comp primrec_q2 primrec_q3)

private lemma primrec_trQ : Primrec trQ :=
  primrec_int_add.comp primrec_q1 primrec_q4

private lemma primrec_mulQ : Primrec₂ mulQ := by
  have h1 := primrec_int_add.comp
    (primrec_int_mul.comp (primrec_q1.comp Primrec.fst) (primrec_q1.comp Primrec.snd))
    (primrec_int_mul.comp (primrec_q2.comp Primrec.fst) (primrec_q3.comp Primrec.snd))
  have h2 := primrec_int_add.comp
    (primrec_int_mul.comp (primrec_q1.comp Primrec.fst) (primrec_q2.comp Primrec.snd))
    (primrec_int_mul.comp (primrec_q2.comp Primrec.fst) (primrec_q4.comp Primrec.snd))
  have h3 := primrec_int_add.comp
    (primrec_int_mul.comp (primrec_q3.comp Primrec.fst) (primrec_q1.comp Primrec.snd))
    (primrec_int_mul.comp (primrec_q4.comp Primrec.fst) (primrec_q3.comp Primrec.snd))
  have h4 := primrec_int_add.comp
    (primrec_int_mul.comp (primrec_q3.comp Primrec.fst) (primrec_q2.comp Primrec.snd))
    (primrec_int_mul.comp (primrec_q4.comp Primrec.fst) (primrec_q4.comp Primrec.snd))
  exact h1.pair (h2.pair (h3.pair h4))

private lemma primrec_norm1Q : Primrec norm1Q :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (primrec_natAbs.comp primrec_q1) (primrec_natAbs.comp primrec_q2))
      (primrec_natAbs.comp primrec_q3))
    (primrec_natAbs.comp primrec_q4)

private lemma primrec_pairBound :
    Primrec (fun t : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) =>
      pairBound t.1 t.2.1 t.2.2) := by
  let T := (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)
  have hA : Primrec (fun t : T => t.1) := Primrec.fst
  have hM : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun t : T => t.2.2) := Primrec.snd.comp Primrec.snd
  have ht := primrec_natAbs.comp (primrec_trQ.comp hM)
  have hd := primrec_natAbs.comp (primrec_detQ.comp hM)
  have hbm := Primrec.nat_add.comp (Primrec.nat_add.comp ht hd) (Primrec.const 1)
  have hs0 := primrec_norm1Q.comp (primrec_mulQ.comp hA hB)
  have hs1 := primrec_norm1Q.comp (primrec_mulQ.comp (primrec_mulQ.comp hA hM) hB)
  have hΔ := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp ht hs1) hs0)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hd hs0) hs0))
    (Primrec.nat_mul.comp hs1 hs1)
  have hlin := Primrec.nat_add.comp hs1 (Primrec.nat_mul.comp hbm hs0)
  have hreal := Primrec.nat_mul.comp (Primrec.nat_mul.comp hbm hlin) hlin
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 6) hΔ) hreal

/-! ### Part 5: Primitive-Recursive Decider for `|L_ns| ≤ 1` -/

/-- Check whether `A * M ^ k * B = 0` for some `k ≤ N` via a simple `Nat.iterate` loop. -/
private def pairLoopStep (M B : ℤ × ℤ × ℤ × ℤ) (st : Bool × (ℤ × ℤ × ℤ × ℤ)) :
    Bool × (ℤ × ℤ × ℤ × ℤ) :=
  (st.1 || decide (mulQ st.2 B = (0, 0, 0, 0)), mulQ st.2 M)

private lemma pairLoopStep_iterate (A M B : ℤ × ℤ × ℤ × ℤ) (n : ℕ) :
    ((pairLoopStep M B)^[n] (false, A)).1 = true ↔
      ∃ k < n, toMat A * (toMat M) ^ k * toMat B = 0 := by
  have hgen : ∀ (n : ℕ) (b : Bool) (P : ℤ × ℤ × ℤ × ℤ),
      ((pairLoopStep M B)^[n] (b, P)).1 = true ↔
        b = true ∨ ∃ k < n, toMat P * (toMat M) ^ k * toMat B = 0 := by
    intro n
    induction n with
    | zero =>
      intro b P; simp
    | succ n ih =>
      intro b P
      rw [Function.iterate_succ_apply, ih]
      simp only [pairLoopStep, Bool.or_eq_true, decide_eq_true_eq, toMat_mulQ]
      constructor
      · rintro ((hb | h0) | ⟨k, hk, hmul⟩)
        · exact Or.inl hb
        · right; refine ⟨0, Nat.zero_lt_succ n, ?_⟩
          rw [pow_zero, Matrix.mul_one, ← toMat_mulQ, h0, toMat_eq_zero_iff]
        · right; refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
          simpa [pow_succ', Matrix.mul_assoc] using hmul
      · rintro (hb | ⟨k, hk, hmul⟩)
        · exact Or.inl (Or.inl hb)
        · cases k with
          | zero =>
            left; right
            rw [pow_zero, Matrix.mul_one, ← toMat_mulQ, toMat_eq_zero_iff] at hmul
            exact hmul
          | succ k =>
            right; refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
            simpa [pow_succ', Matrix.mul_assoc] using hmul
  simpa using hgen n false A

/-- Primitive-recursive decider for `∃ k ≤ pairBound A M B, A * M ^ k * B = 0`. -/
private def decSinglePair (A M B : ℤ × ℤ × ℤ × ℤ) : Bool :=
  ((pairLoopStep M B)^[pairBound A M B + 1] (false, A)).1

private lemma primrec_decSinglePair :
    Primrec (fun t : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) =>
      decSinglePair t.1 t.2.1 t.2.2) := by
  have hstep : Primrec₂ (fun (t : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
      (st : Bool × (ℤ × ℤ × ℤ × ℤ)) => pairLoopStep t.2.1 t.2.2 st) := by
    have hM : Primrec (fun x : ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) ×
        (Bool × (ℤ × ℤ × ℤ × ℤ)) => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hB : Primrec (fun x : ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) ×
        (Bool × (ℤ × ℤ × ℤ × ℤ)) => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hst1 : Primrec (fun x : ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) ×
        (Bool × (ℤ × ℤ × ℤ × ℤ)) => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hst2 : Primrec (fun x : ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) ×
        (Bool × (ℤ × ℤ × ℤ × ℤ)) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hzero := (Primrec.eq.comp (primrec_mulQ.comp hst2 hB)
      (Primrec.const (0, 0, 0, 0))).decide
    exact (Primrec.or.comp hst1 hzero).pair (primrec_mulQ.comp hst2 hM)
  have hiter := Primrec.nat_iterate
    (Primrec.succ.comp primrec_pairBound)
    ((Primrec.const false).pair Primrec.fst)
    hstep
  exact Primrec.fst.comp hiter

/-- Extract a nonsingular matrix from `L`, defaulting to the identity `(1, 0, 0, 1)`. -/
private def getFirstNS (L : List (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  L.foldl (fun acc q => cond (decide (detQ q = 0)) acc q) (1, 0, 0, 1)

private lemma primrec_getFirstNS : Primrec getFirstNS := by
  have hstep : Primrec₂ (fun (_ : List (ℤ × ℤ × ℤ × ℤ))
      (p : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) =>
      cond (decide (detQ p.2 = 0)) p.1 p.2) :=
    Primrec.cond
      ((Primrec.eq.comp (primrec_detQ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide)
      (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.id (Primrec.const (1, 0, 0, 1)) hstep

private lemma getFirstNS_spec_allSing {L : List (ℤ × ℤ × ℤ × ℤ)}
    (h : ∀ q ∈ L, IsSing q) : getFirstNS L = (1, 0, 0, 1) := by
  have hgen : ∀ (L : List (ℤ × ℤ × ℤ × ℤ)) (acc : ℤ × ℤ × ℤ × ℤ),
      (∀ q ∈ L, IsSing q) →
      L.foldl (fun acc q => cond (decide (detQ q = 0)) acc q) acc = acc := by
    intro L
    induction L with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hall
      have hx : detQ x = 0 := hall x List.mem_cons_self
      simp only [List.foldl_cons, hx, decide_true, cond_true]
      exact ih acc (fun q hq => hall q (List.mem_cons_of_mem x hq))
  exact hgen L (1, 0, 0, 1) h

private lemma getFirstNS_spec_unique {L : List (ℤ × ℤ × ℤ × ℤ)} {M₀ : ℤ × ℤ × ℤ × ℤ}
    (hM₀L : M₀ ∈ L) (hM₀ns : ¬ IsSing M₀)
    (huniq : ∀ q ∈ L, ¬ IsSing q → q = M₀) :
    getFirstNS L = M₀ := by
  have hgen : ∀ (L : List (ℤ × ℤ × ℤ × ℤ)) (acc : ℤ × ℤ × ℤ × ℤ),
      (∀ q ∈ L, ¬ IsSing q → q = M₀) →
      ((∃ q ∈ L, ¬ IsSing q) → L.foldl (fun acc q => cond (decide (detQ q = 0)) acc q) acc = M₀) ∧
      ((∀ q ∈ L, IsSing q) → L.foldl (fun acc q => cond (decide (detQ q = 0)) acc q) acc = acc) := by
    intro L
    induction L with
    | nil =>
      intro acc _
      exact ⟨fun ⟨_, h, _⟩ => by simp at h, fun _ => rfl⟩
    | cons x xs ih =>
      intro acc hun
      have hun' : ∀ q ∈ xs, ¬ IsSing q → q = M₀ := fun q hq => hun q (List.mem_cons_of_mem x hq)
      by_cases hx : detQ x = 0
      · simp only [List.foldl_cons, hx, decide_true, cond_true]
        refine ⟨fun hex => ?_, fun hall => (ih acc hun').2 (fun q hq => hall q (List.mem_cons_of_mem x hq))⟩
        obtain ⟨q, hq, hqns⟩ := hex
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hx hqns
        · exact (ih acc hun').1 ⟨q, hq', hqns⟩
      · have hxM : x = M₀ := hun x List.mem_cons_self hx
        subst hxM
        simp only [List.foldl_cons, hx, decide_false, cond_false]
        refine ⟨fun _ => ?_, fun hall => absurd (hall x List.mem_cons_self) hx⟩
        by_cases hxs : ∃ q ∈ xs, ¬ IsSing q
        · exact (ih x hun').1 hxs
        · push Not at hxs
          exact (ih x hun').2 hxs
  exact (hgen L (1, 0, 0, 1) huniq).1 ⟨M₀, hM₀L, hM₀ns⟩

/-- Predicate for `|L_ns| ≤ 1` decidability via `decSinglePair`. -/
private def LeOneNSMortal (L : List (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  ∃ A ∈ L, IsSing A ∧ ∃ B ∈ L, IsSing B ∧ decSinglePair A (getFirstNS L) B = true

private def leOneNSInner (p : List (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  p.1.foldl (fun acc B => acc || (decide (detQ B = 0) && decSinglePair p.2 (getFirstNS p.1) B)) false

private def leOneNSOuter (L : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  L.foldl (fun acc A => acc || (decide (detQ A = 0) && leOneNSInner (L, A))) false

private lemma primrec_leOneNSInner : Primrec leOneNSInner := by
  have hstep : Primrec₂ (fun (p : List (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
      (s : Bool × (ℤ × ℤ × ℤ × ℤ)) =>
      s.1 || (decide (detQ s.2 = 0) && decSinglePair p.2 (getFirstNS p.1) s.2)) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.and.comp
        ((Primrec.eq.comp (primrec_detQ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide)
        (primrec_decSinglePair.comp
          ((Primrec.snd.comp Primrec.fst).pair
            ((primrec_getFirstNS.comp (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_foldl Primrec.fst (Primrec.const false) hstep

private lemma primrec_leOneNSOuter : Primrec leOneNSOuter := by
  have hstepO : Primrec₂ (fun (L : List (ℤ × ℤ × ℤ × ℤ)) (s : Bool × (ℤ × ℤ × ℤ × ℤ)) =>
      s.1 || (decide (detQ s.2 = 0) && leOneNSInner (L, s.2))) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.and.comp
        ((Primrec.eq.comp (primrec_detQ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide)
        (primrec_leOneNSInner.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl Primrec.id (Primrec.const false) hstepO

private lemma primrecPred_leOneNSMortal : PrimrecPred LeOneNSMortal := by
  have hinner_iff : ∀ L A, leOneNSInner (L, A) = true ↔
      ∃ B ∈ L, IsSing B ∧ decSinglePair A (getFirstNS L) B = true := by
    intro L A
    unfold leOneNSInner
    have hgen : ∀ (xs : List (ℤ × ℤ × ℤ × ℤ)) (acc : Bool),
        xs.foldl (fun acc' B => acc' || (decide (detQ B = 0) && decSinglePair A (getFirstNS L) B)) acc = true ↔
        acc = true ∨ ∃ B ∈ xs, IsSing B ∧ decSinglePair A (getFirstNS L) B = true := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((hacc | hx) | ⟨B, hB, hBs⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
          · exact Or.inr ⟨B, List.mem_cons_of_mem x hB, hBs⟩
        · rintro (hacc | ⟨B, hB, hBs⟩)
          · exact Or.inl (Or.inl hacc)
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact Or.inl (Or.inr hBs)
            · exact Or.inr ⟨B, hB', hBs⟩
    simpa using hgen L false
  have hiffO : ∀ L : List (ℤ × ℤ × ℤ × ℤ), leOneNSOuter L = true ↔ LeOneNSMortal L := by
    intro L
    unfold leOneNSOuter
    have hgenO : ∀ (xs : List (ℤ × ℤ × ℤ × ℤ)) (acc : Bool),
        xs.foldl (fun acc A => acc || (decide (detQ A = 0) && leOneNSInner (L, A))) acc = true ↔
        acc = true ∨ ∃ A ∈ xs, IsSing A ∧ ∃ B ∈ L, IsSing B ∧ decSinglePair A (getFirstNS L) B = true := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          hinner_iff]
        constructor
        · rintro ((hacc | hx) | ⟨A, hA, hAs⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
          · exact Or.inr ⟨A, List.mem_cons_of_mem x hA, hAs⟩
        · rintro (hacc | ⟨A, hA, hAs⟩)
          · exact Or.inl (Or.inl hacc)
          · rcases List.mem_cons.mp hA with rfl | hA'
            · exact Or.inl (Or.inr hAs)
            · exact Or.inr ⟨A, hA', hAs⟩
    simpa [LeOneNSMortal] using hgenO L false
  exact (Primrec.eq.comp primrec_leOneNSOuter (Primrec.const true)).of_eq hiffO

/-- Soundness and completeness of `LeOneNSMortal` for every reduced instance with at most
one distinct nonsingular matrix. -/
private lemma leOneNSMortal_iff_rank1Reach {L : List (ℤ × ℤ × ℤ × ℤ)}
    (hnoNilp : ∀ q ∈ L, ¬ IsNilp q)
    (hle1 : ∀ M₁ ∈ L, ¬ IsSing M₁ → ∀ M₂ ∈ L, ¬ IsSing M₂ → M₁ = M₂) :
    LeOneNSMortal L ↔ Rank1Reach L := by
  by_cases hexNS : ∃ M₀ ∈ L, ¬ IsSing M₀
  · obtain ⟨M₀, hM₀L, hM₀ns⟩ := hexNS
    have hfirst : getFirstNS L = M₀ :=
      getFirstNS_spec_unique hM₀L hM₀ns (fun q hq hqns => hle1 q hq hqns M₀ hM₀L hM₀ns)
    unfold LeOneNSMortal Rank1Reach
    rw [hfirst]
    constructor
    · rintro ⟨A, hAL, hAsing, B, hBL, hBsing, hdec⟩
      rw [decSinglePair, pairLoopStep_iterate] at hdec
      obtain ⟨k, _, hk⟩ := hdec
      refine ⟨A, hAL, hAsing, B, hBL, hBsing, List.replicate k M₀, ?_, ?_⟩
      · intro M hM
        rw [List.mem_replicate] at hM
        rw [hM.2]; exact ⟨hM₀L, hM₀ns⟩
      · simpa [List.map_replicate, List.prod_replicate] using hk
    · rintro ⟨A, hAL, hAsing, B, hBL, hBsing, W, hWL, hprod⟩
      have hAne0 : toMat A ≠ 0 := by
        intro h0; have := (toMat_eq_zero_iff A).mp h0; subst this
        exact hnoNilp (0, 0, 0, 0) hAL ⟨by simp [detQ], by simp [trQ]⟩
      have hBne0 : toMat B ≠ 0 := by
        intro h0; have := (toMat_eq_zero_iff B).mp h0; subst this
        exact hnoNilp (0, 0, 0, 0) hBL ⟨by simp [detQ], by simp [trQ]⟩
      have hW_eq : (W.map toMat).prod = (toMat M₀) ^ W.length := by
        have hW_rep : W = List.replicate W.length M₀ := by
          apply List.eq_replicate_iff.mpr
          exact ⟨rfl, fun M hM => hle1 M (hWL M hM).1 (hWL M hM).2 M₀ hM₀L hM₀ns⟩
        conv_lhs => rw [hW_rep]
        simp [List.map_replicate, List.prod_replicate]
      rw [hW_eq] at hprod
      have hex_k : ∃ k ≤ pairBound A M₀ B, toMat A * (toMat M₀) ^ k * toMat B = 0 :=
        (pair_skolem_iff hAsing hAne0 hBsing hBne0 hM₀ns).mp ⟨W.length, hprod⟩
      obtain ⟨k, hkle, hk⟩ := hex_k
      refine ⟨A, hAL, hAsing, B, hBL, hBsing, ?_⟩
      rw [decSinglePair, pairLoopStep_iterate]
      exact ⟨k, Nat.lt_succ_of_le hkle, hk⟩
  · -- Zero nonsingular matrices in L: getFirstNS L = (1, 0, 0, 1)
    push Not at hexNS
    have hallSing : ∀ q ∈ L, IsSing q := hexNS
    have hfirst : getFirstNS L = (1, 0, 0, 1) := getFirstNS_spec_allSing hallSing
    unfold LeOneNSMortal Rank1Reach
    rw [hfirst]
    constructor
    · rintro ⟨A, hAL, hAsing, B, hBL, hBsing, hdec⟩
      rw [decSinglePair, pairLoopStep_iterate] at hdec
      obtain ⟨k, _, hk⟩ := hdec
      rw [toMat_one, one_pow, Matrix.mul_one] at hk
      exact ⟨A, hAL, hAsing, B, hBL, hBsing, [], fun _ h => by simp at h, by simpa using hk⟩
    · rintro ⟨A, hAL, hAsing, B, hBL, hBsing, W, hWL, hprod⟩
      have hWnil : W = [] := by
        cases W with
        | nil => rfl
        | cons M _ => exact absurd (hallSing M (hWL M List.mem_cons_self).1) (hWL M List.mem_cons_self).2
      subst hWnil
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one] at hprod
      refine ⟨A, hAL, hAsing, B, hBL, hBsing, ?_⟩
      rw [decSinglePair, pairLoopStep_iterate]
      exact ⟨0, Nat.zero_lt_succ _, by simpa using hprod⟩

/-! ### Part 6: Primitive-Recursive Structural Split Predicates -/

private def HasTwoNS (L : List (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  ∃ M₁ ∈ L, ∃ M₂ ∈ L, ¬ IsSing M₁ ∧ ¬ IsSing M₂ ∧ M₁ ≠ M₂

private def HasNonUnimodNS (L : List (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  ∃ q ∈ L, ¬ IsSing q ∧ detQ q ≠ 1 ∧ detQ q ≠ -1

private lemma primrecPred_hasTwoNS : PrimrecPred HasTwoNS := by
  have hfold : Primrec (fun L : List (ℤ × ℤ × ℤ × ℤ) =>
      L.foldl (fun acc M₁ => acc || (!decide (detQ M₁ = 0) &&
        L.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (M₁ = M₂))) false)) false) := by
    have hinner : Primrec (fun p : List (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) =>
        p.1.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (p.2 = M₂))) false) := by
      have hstep : Primrec₂ (fun (p : List (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
          (s : Bool × (ℤ × ℤ × ℤ × ℤ)) =>
          s.1 || (!decide (detQ s.2 = 0) && !decide (p.2 = s.2))) :=
        Primrec.or.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.and.comp
            (Primrec.not.comp ((Primrec.eq.comp (primrec_detQ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide))
            (Primrec.not.comp ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide)))
      exact Primrec.list_foldl Primrec.fst (Primrec.const false) hstep
    have hstepO : Primrec₂ (fun (L : List (ℤ × ℤ × ℤ × ℤ)) (s : Bool × (ℤ × ℤ × ℤ × ℤ)) =>
        s.1 || (!decide (detQ s.2 = 0) &&
          L.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (s.2 = M₂))) false)) :=
      Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.and.comp
          (Primrec.not.comp ((Primrec.eq.comp (primrec_detQ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide))
          (hinner.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
    exact Primrec.list_foldl Primrec.id (Primrec.const false) hstepO
  have hiff : ∀ L : List (ℤ × ℤ × ℤ × ℤ),
      (L.foldl (fun acc M₁ => acc || (!decide (detQ M₁ = 0) &&
        L.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (M₁ = M₂))) false)) false = true) ↔
      HasTwoNS L := by
    intro L
    have hin : ∀ M₁,
        (L.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (M₁ = M₂))) false = true) ↔
        (∃ M₂ ∈ L, ¬ IsSing M₂ ∧ M₁ ≠ M₂) := by
      intro M₁
      have hgen : ∀ (xs : List (ℤ × ℤ × ℤ × ℤ)) (acc : Bool),
          xs.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (M₁ = M₂))) acc = true ↔
          acc = true ∨ ∃ M₂ ∈ xs, ¬ IsSing M₂ ∧ M₁ ≠ M₂ := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          constructor
          · rintro ((hacc | hx) | ⟨M₂, hM₂, h⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
            · exact Or.inr ⟨M₂, List.mem_cons_of_mem x hM₂, h⟩
          · rintro (hacc | ⟨M₂, hM₂, h⟩)
            · exact Or.inl (Or.inl hacc)
            · rcases List.mem_cons.mp hM₂ with rfl | hM₂'
              · exact Or.inl (Or.inr h)
              · exact Or.inr ⟨M₂, hM₂', h⟩
      simpa using hgen L false
    have hgenO : ∀ (xs : List (ℤ × ℤ × ℤ × ℤ)) (acc : Bool),
        xs.foldl (fun acc M₁ => acc || (!decide (detQ M₁ = 0) &&
          L.foldl (fun acc' M₂ => acc' || (!decide (detQ M₂ = 0) && !decide (M₁ = M₂))) false)) acc = true ↔
        acc = true ∨ ∃ M₁ ∈ xs, ¬ IsSing M₁ ∧ ∃ M₂ ∈ L, ¬ IsSing M₂ ∧ M₁ ≠ M₂ := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, hin]
        constructor
        · rintro ((hacc | hx) | ⟨M₁, hM₁, h⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
          · exact Or.inr ⟨M₁, List.mem_cons_of_mem x hM₁, h⟩
        · rintro (hacc | ⟨M₁, hM₁, h⟩)
          · exact Or.inl (Or.inl hacc)
          · rcases List.mem_cons.mp hM₁ with rfl | hM₁'
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨M₁, hM₁', h⟩
    have h := hgenO L false
    simp only [Bool.false_eq_true, false_or] at h
    rw [h]
    unfold HasTwoNS
    constructor
    · rintro ⟨M₁, h1, hns1, M₂, h2, hns2, hne⟩; exact ⟨M₁, h1, M₂, h2, hns1, hns2, hne⟩
    · rintro ⟨M₁, h1, M₂, h2, hns1, hns2, hne⟩; exact ⟨M₁, h1, hns1, M₂, h2, hns2, hne⟩
  exact (Primrec.eq.comp hfold (Primrec.const true)).of_eq hiff

private lemma primrecPred_hasNonUnimodNS : PrimrecPred HasNonUnimodNS := by
  have hp : PrimrecPred (fun q : ℤ × ℤ × ℤ × ℤ => ¬ IsSing q ∧ detQ q ≠ 1 ∧ detQ q ≠ -1) :=
    (Primrec.eq.comp primrec_detQ (Primrec.const 0)).not.and
      ((Primrec.eq.comp primrec_detQ (Primrec.const 1)).not.and
        (Primrec.eq.comp primrec_detQ (Primrec.const (-1))).not)
  exact hp.exists_mem_list

/-- Unimodular (`GL₂(ℤ)`) rank-1 sandwich reachability with at least two distinct nonsingular
matrices. -/
def H1 : Prop :=
  ∃ f : List (ℤ × ℤ × ℤ × ℤ) → Bool, Computable f ∧
    ∀ L, (∀ q ∈ L, ¬ (q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) →
         (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) →
         (∃ M₁ ∈ L, ∃ M₂ ∈ L,
            M₁.1 * M₁.2.2.2 - M₁.2.1 * M₁.2.2.1 ≠ 0 ∧
            M₂.1 * M₂.2.2.2 - M₂.2.1 * M₂.2.2.1 ≠ 0 ∧ M₁ ≠ M₂) →
         (∀ q ∈ L,
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∨
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∨
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = -1) →
         (f L = true ↔ Rank1Reach L)

/-- Non-unimodular rank-1 sandwich reachability with at least two distinct nonsingular
matrices and at least one nonsingular matrix of determinant `∉ {1, -1}`. -/
def H2 : Prop :=
  ∃ f : List (ℤ × ℤ × ℤ × ℤ) → Bool, Computable f ∧
    ∀ L, (∀ q ∈ L, ¬ (q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) →
         (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) →
         (∃ M₁ ∈ L, ∃ M₂ ∈ L,
            M₁.1 * M₁.2.2.2 - M₁.2.1 * M₁.2.2.1 ≠ 0 ∧
            M₂.1 * M₂.2.2.2 - M₂.2.1 * M₂.2.2.1 ≠ 0 ∧ M₁ ≠ M₂) →
         (∃ q ∈ L,
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0 ∧
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 1 ∧
            q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ -1) →
         (f L = true ↔ Rank1Reach L)

theorem main : H1 → H2 → OMA.R_wpc_mortality_2x2_R1.H2 := by
  rintro ⟨f₁, hf₁_comp, hf₁_spec⟩ ⟨f₂, hf₂_comp, hf₂_spec⟩
  classical
  let hasTwoB : List (ℤ × ℤ × ℤ × ℤ) → Bool := fun L => decide (HasTwoNS L)
  let hasNonUniB : List (ℤ × ℤ × ℤ × ℤ) → Bool := fun L => decide (HasNonUnimodNS L)
  let decLeOneB : List (ℤ × ℤ × ℤ × ℤ) → Bool := fun L => decide (LeOneNSMortal L)
  have hTwo_comp : Computable hasTwoB := primrecPred_hasTwoNS.computablePred.decide
  have hNonUni_comp : Computable hasNonUniB := primrecPred_hasNonUnimodNS.computablePred.decide
  have hLeOne_comp : Computable decLeOneB := primrecPred_leOneNSMortal.computablePred.decide
  let f : List (ℤ × ℤ × ℤ × ℤ) → Bool :=
    fun L => cond (hasTwoB L) (cond (hasNonUniB L) (f₂ L) (f₁ L)) (decLeOneB L)
  refine ⟨f, hTwo_comp.cond (hNonUni_comp.cond hf₂_comp hf₁_comp) hLeOne_comp, ?_⟩
  intro L hnoNilp hhasSing
  rw [mortal_iff_rank1Reach hnoNilp]
  change cond (hasTwoB L) (cond (hasNonUniB L) (f₂ L) (f₁ L)) (decLeOneB L) = true ↔ Rank1Reach L
  cases h2 : hasTwoB L
  · simp only [Bool.cond_false]
    have hnot2 : ¬ HasTwoNS L := of_decide_eq_false h2
    have hle1 : ∀ M₁ ∈ L, ¬ IsSing M₁ → ∀ M₂ ∈ L, ¬ IsSing M₂ → M₁ = M₂ := by
      intro M₁ h1 hns1 M₂ h2' hns2
      by_contra hne
      exact hnot2 ⟨M₁, h1, M₂, h2', hns1, hns2, hne⟩
    calc decLeOneB L = true ↔ LeOneNSMortal L := decide_eq_true_iff
      _ ↔ Rank1Reach L := leOneNSMortal_iff_rank1Reach hnoNilp hle1
  · simp only [Bool.cond_true]
    have htwo : HasTwoNS L := of_decide_eq_true h2
    cases hnu : hasNonUniB L
    · simp only [Bool.cond_false]
      have hnotnu : ¬ HasNonUnimodNS L := of_decide_eq_false hnu
      have huni : ∀ q ∈ L,
          q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∨
          q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∨
          q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = -1 := by
        intro q hq
        by_contra hbad
        push Not at hbad
        exact hnotnu ⟨q, hq, hbad.1, hbad.2.1, hbad.2.2⟩
      exact hf₁_spec L hnoNilp hhasSing htwo huni
    · simp only [Bool.cond_true]
      have hnonuni : HasNonUnimodNS L := of_decide_eq_true hnu
      exact hf₂_spec L hnoNilp hhasSing htwo hnonuni

end OMA.R_wpc_mortality_2x2_R1_H2_R1
