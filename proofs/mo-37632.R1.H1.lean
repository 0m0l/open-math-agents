import OMAReductions.R_mo_37632_R1

namespace OMA.P_mo_37632_R1_H1

open OMA.S_mo_37632 MvPolynomial

private abbrev P2 (K : Type) [CommSemiring K] := MvPolynomial (Fin 2) K

section Aux

variable {K : Type} [Field K]

/- ### Part 1: Differential along curves and Lie algebra characterizations -/

private lemma eval_aeval_poly {σ : Type*} (γ : σ → Polynomial K) (t : K) (a : MvPolynomial σ K) :
    Polynomial.eval t (MvPolynomial.aeval γ a) =
      MvPolynomial.eval (fun i => Polynomial.eval t (γ i)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_derivative_aeval {σ : Type*} [Fintype σ] [DecidableEq σ]
    (γ : σ → Polynomial K) (a : MvPolynomial σ K) :
    Polynomial.eval 0 (Polynomial.derivative (MvPolynomial.aeval γ a)) =
      ∑ i : σ, MvPolynomial.eval (fun j => Polynomial.eval 0 (γ j)) (pderiv i a) *
        Polynomial.eval 0 (Polynomial.derivative (γ i)) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hp, eval_aeval_poly, pderiv_mul, pderiv_X, Pi.single_apply,
      map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk

private def upperSL (t : K) : SL K 2 :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lowerSL (t : K) : SL K 2 :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private def diagSL (t : K) (ht : t ≠ 0) : SL K 2 :=
  ⟨!![t, 0; 0, t⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ht]⟩

private lemma exists_diag_poly (a : MvPolynomial (Index 2) K) :
    ∃ (N : ℕ) (Q : Polynomial K),
      (∀ (t : K) (ht : t ≠ 0), t ^ N * eval (entries (diagSL t ht)) a = Polynomial.eval t Q) ∧
      Polynomial.eval 1 (Polynomial.derivative Q) =
        (N : K) * eval (entries (1 : SL K 2)) a +
          eval (entries (1 : SL K 2)) (pderiv (0, 0) a) -
          eval (entries (1 : SL K 2)) (pderiv (1, 1) a) := by
  have hdiag1 : diagSL (1 : K) one_ne_zero = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
  have h100 : entries (1 : SL K 2) (0, 0) = 1 := by simp [entries]
  have h101 : entries (1 : SL K 2) (0, 1) = 0 := by simp [entries]
  have h110 : entries (1 : SL K 2) (1, 0) = 0 := by simp [entries]
  have h111 : entries (1 : SL K 2) (1, 1) = 1 := by simp [entries]
  induction a using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, Polynomial.C c, fun t _ => by simp, by simp⟩
  | add p q hp hq =>
    rcases hp with ⟨N₁, Q₁, hQ₁, hD₁⟩
    rcases hq with ⟨N₂, Q₂, hQ₂, hD₂⟩
    refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * Q₁ + Polynomial.X ^ N₁ * Q₂, ?_, ?_⟩
    · intro t ht
      simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [← hQ₁ t ht, ← hQ₂ t ht]
      ring
    · have h1₁ : Polynomial.eval 1 Q₁ = eval (entries (1 : SL K 2)) p := by
        simpa [hdiag1] using (hQ₁ 1 one_ne_zero).symm
      have h1₂ : Polynomial.eval 1 Q₂ = eval (entries (1 : SL K 2)) q := by
        simpa [hdiag1] using (hQ₂ 1 one_ne_zero).symm
      simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, one_pow, mul_one, one_mul, h1₁, h1₂, hD₁, hD₂,
        Nat.cast_add]
      ring
  | mul_X p ij hp =>
    rcases hp with ⟨N, Q, hQ, hD⟩
    have h1 : Polynomial.eval 1 Q = eval (entries (1 : SL K 2)) p := by
      simpa [hdiag1] using (hQ 1 one_ne_zero).symm
    rcases ij with ⟨i, j⟩
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · refine ⟨N, Polynomial.X * Q, ?_, ?_⟩
      · intro t ht
        have hd00 : entries (diagSL t ht) (0, 0) = t := by simp [entries, diagSL]
        rw [map_mul, eval_X, hd00, Polynomial.eval_mul, Polynomial.eval_X, ← hQ t ht]
        ring
      · simp [pderiv_X, h100, h1, hD]
        ring
    · refine ⟨0, 0, ?_, ?_⟩
      · intro t ht
        have hd01 : entries (diagSL t ht) (0, 1) = 0 := by simp [entries, diagSL]
        rw [map_mul, eval_X, hd01, mul_zero, mul_zero, Polynomial.eval_zero]
      · simp [pderiv_X, h101]
    · refine ⟨0, 0, ?_, ?_⟩
      · intro t ht
        have hd10 : entries (diagSL t ht) (1, 0) = 0 := by simp [entries, diagSL]
        rw [map_mul, eval_X, hd10, mul_zero, mul_zero, Polynomial.eval_zero]
      · simp [pderiv_X, h110]
    · refine ⟨N + 1, Q, ?_, ?_⟩
      · intro t ht
        have hd11 : entries (diagSL t ht) (1, 1) = t⁻¹ := by simp [entries, diagSL]
        rw [map_mul, eval_X, hd11, pow_succ, ← hQ t ht]
        calc
          t ^ N * t * (eval (entries (diagSL t ht)) p * t⁻¹)
              = t ^ N * eval (entries (diagSL t ht)) p * (t * t⁻¹) := by ring
          _ = t ^ N * eval (entries (diagSL t ht)) p := by rw [mul_inv_cancel₀ ht, mul_one]
      · simp [pderiv_X, h111, hD]
        ring

private lemma poly_eq_zero_of_infinite_roots [Infinite K] (P : Polynomial K)
    (h : ∀ t : K, t ≠ 0 → Polynomial.eval t P = 0) : P = 0 := by
  classical
  by_contra hP
  have hfin : ({t : K | Polynomial.eval t P = 0} : Set K).Finite := by
    have hsub : {t : K | Polynomial.eval t P = 0} ⊆ (P.roots.toFinset : Set K) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
      exact ht
    exact (P.roots.toFinset.finite_toSet).subset hsub
  have huniv : (Set.univ : Set K) ⊆ {0} ∪ {t : K | Polynomial.eval t P = 0} := by
    intro t _
    by_cases ht : t = 0
    · exact Or.inl ht
    · exact Or.inr (h t ht)
  exact Set.infinite_univ (((Set.finite_singleton (0 : K)).union hfin).subset huniv)

private lemma lieSpace_top_iff [Infinite K] (X : Mat K 2) :
    LieSpace (⊤ : Subgroup (SL K 2)) X ↔ X 0 0 + X 1 1 = 0 := by
  constructor
  · intro hX
    let detP : MvPolynomial (Index 2) K :=
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1
    have hvan : Vanishes (⊤ : Subgroup (SL K 2)) detP := by
      intro h _
      have hdet := h.2
      rw [Matrix.det_fin_two] at hdet
      simp [detP, entries, hdet]
    have hsum := hX detP hvan
    have hexp : (∑ ij : Index 2, eval (entries (1 : SL K 2)) (pderiv ij detP) * X ij.1 ij.2) =
        X 0 0 + X 1 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [detP, entries, pderiv_X]
    rw [hexp] at hsum
    exact hsum
  · intro htr a hvan
    have hp01 : eval (entries (1 : SL K 2)) (pderiv (0, 1) a) = 0 := by
      let γ : Index 2 → Polynomial K := fun ij =>
        match ij with
        | (0, 0) => 1
        | (0, 1) => Polynomial.X
        | (1, 0) => 0
        | (1, 1) => 1
      have hQ0 : MvPolynomial.aeval γ a = 0 := by
        refine poly_eq_zero_of_infinite_roots _ fun t _ => ?_
        rw [eval_aeval_poly]
        have hγ : (fun i => Polynomial.eval t (γ i)) = entries (upperSL t) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries, upperSL]
        rw [hγ]
        exact hvan (upperSL t) trivial
      have hd := eval_derivative_aeval γ a
      rw [hQ0, map_zero, Polynomial.eval_zero] at hd
      have hγ0 : (fun j => Polynomial.eval 0 (γ j)) = entries (1 : SL K 2) := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries]
      rw [hγ0, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hd
      simp [γ] at hd
      exact hd.symm
    have hp10 : eval (entries (1 : SL K 2)) (pderiv (1, 0) a) = 0 := by
      let γ : Index 2 → Polynomial K := fun ij =>
        match ij with
        | (0, 0) => 1
        | (0, 1) => 0
        | (1, 0) => Polynomial.X
        | (1, 1) => 1
      have hQ0 : MvPolynomial.aeval γ a = 0 := by
        refine poly_eq_zero_of_infinite_roots _ fun t _ => ?_
        rw [eval_aeval_poly]
        have hγ : (fun i => Polynomial.eval t (γ i)) = entries (lowerSL t) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries, lowerSL]
        rw [hγ]
        exact hvan (lowerSL t) trivial
      have hd := eval_derivative_aeval γ a
      rw [hQ0, map_zero, Polynomial.eval_zero] at hd
      have hγ0 : (fun j => Polynomial.eval 0 (γ j)) = entries (1 : SL K 2) := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries]
      rw [hγ0, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hd
      simp [γ] at hd
      exact hd.symm
    have hpdiag : eval (entries (1 : SL K 2)) (pderiv (0, 0) a) =
        eval (entries (1 : SL K 2)) (pderiv (1, 1) a) := by
      obtain ⟨N, Q, hQ, hD⟩ := exists_diag_poly a
      have hQ0 : Q = 0 := by
        refine poly_eq_zero_of_infinite_roots Q fun t ht => ?_
        rw [← hQ t ht, hvan (diagSL t ht) trivial, mul_zero]
      rw [hQ0, map_zero, Polynomial.eval_zero, hvan 1 trivial, mul_zero, zero_add] at hD
      exact sub_eq_zero.mp hD.symm
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hp01, hp10, hpdiag]
    calc
      eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * X 0 0 + 0 * X 0 1 +
          (0 * X 1 0 + eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * X 1 1)
          = eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * (X 0 0 + X 1 1) := by ring
      _ = 0 := by rw [htr, mul_zero]

private lemma lieSpace_borel_iff [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0) (X : Mat K 2) :
    LieSpace B X ↔ X 0 0 + X 1 1 = 0 ∧ X 1 0 = 0 := by
  constructor
  · intro hX
    constructor
    · let detP : MvPolynomial (Index 2) K :=
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1
      have hvan : Vanishes B detP := by
        intro h _
        have hdet := h.2
        rw [Matrix.det_fin_two] at hdet
        simp [detP, entries, hdet]
      have hsum := hX detP hvan
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
      simp [detP, entries, pderiv_X] at hsum
      exact hsum
    · have hvan : Vanishes B (MvPolynomial.X (1, 0)) := by
        intro h hh
        simpa using (hB h).mp hh
      have hsum := hX (MvPolynomial.X (1, 0)) hvan
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
      simp [pderiv_X] at hsum
      exact hsum
  · rintro ⟨htr, h10⟩ a hvan
    have hp01 : eval (entries (1 : SL K 2)) (pderiv (0, 1) a) = 0 := by
      let γ : Index 2 → Polynomial K := fun ij =>
        match ij with
        | (0, 0) => 1
        | (0, 1) => Polynomial.X
        | (1, 0) => 0
        | (1, 1) => 1
      have hQ0 : MvPolynomial.aeval γ a = 0 := by
        refine poly_eq_zero_of_infinite_roots _ fun t _ => ?_
        rw [eval_aeval_poly]
        have hγ : (fun i => Polynomial.eval t (γ i)) = entries (upperSL t) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries, upperSL]
        rw [hγ]
        exact hvan (upperSL t) ((hB _).mpr (by simp [entries, upperSL]))
      have hd := eval_derivative_aeval γ a
      rw [hQ0, map_zero, Polynomial.eval_zero] at hd
      have hγ0 : (fun j => Polynomial.eval 0 (γ j)) = entries (1 : SL K 2) := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [γ, entries]
      rw [hγ0, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hd
      simp [γ] at hd
      exact hd.symm
    have hpdiag : eval (entries (1 : SL K 2)) (pderiv (0, 0) a) =
        eval (entries (1 : SL K 2)) (pderiv (1, 1) a) := by
      obtain ⟨N, Q, hQ, hD⟩ := exists_diag_poly a
      have hQ0 : Q = 0 := by
        refine poly_eq_zero_of_infinite_roots Q fun t ht => ?_
        rw [← hQ t ht, hvan (diagSL t ht) ((hB _).mpr (by simp [entries, diagSL])), mul_zero]
      rw [hQ0, map_zero, Polynomial.eval_zero, hvan 1 (B.one_mem), mul_zero, zero_add] at hD
      exact sub_eq_zero.mp hD.symm
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hp01, hpdiag, h10]
    calc
      eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * X 0 0 + 0 * X 0 1 +
          (eval (entries (1 : SL K 2)) (pderiv (1, 0) a) * 0 +
            eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * X 1 1)
          = eval (entries (1 : SL K 2)) (pderiv (1, 1) a) * (X 0 0 + X 1 1) := by ring
      _ = 0 := by rw [htr, mul_zero]

/- ### Part 2: Two charts, representatives, and `SameTangent` invariance -/

private def s1 (x y : K) : Pair K 2 :=
  (⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩, !![0, 0; y, 0])

private def s2 (u w : K) : Pair K 2 :=
  (⟨!![u, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, !![0, 0; -w, 0])

private def coord1 (z : Pair K 2) : Fin 2 → K :=
  ![(z.1 : Mat K 2) 1 0 / (z.1 : Mat K 2) 0 0,
    z.2 1 0 / ((z.1 : Mat K 2) 0 0) ^ 2]

private def coord2 (z : Pair K 2) : Fin 2 → K :=
  ![(z.1 : Mat K 2) 0 0 / (z.1 : Mat K 2) 1 0,
    -z.2 1 0 / ((z.1 : Mat K 2) 1 0) ^ 2]

private lemma sl2_first_col_ne_zero (g : SL K 2) :
    (g : Mat K 2) 0 0 ≠ 0 ∨ (g : Mat K 2) 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hdet := g.2
  rw [Matrix.det_fin_two, h.1, h.2] at hdet
  simp at hdet

private lemma lieSpace_top_s1 [Infinite K] (x y : K) :
    LieSpace (⊤ : Subgroup (SL K 2)) (s1 x y).2 := by
  rw [lieSpace_top_iff]
  simp [s1]

private lemma lieSpace_top_s2 [Infinite K] (u w : K) :
    LieSpace (⊤ : Subgroup (SL K 2)) (s2 u w).2 := by
  rw [lieSpace_top_iff]
  simp [s2]

private lemma sl2_inv_apply (b : SL K 2) :
    ((b⁻¹ : SL K 2) : Mat K 2) =
      !![(b : Mat K 2) 1 1, -(b : Mat K 2) 0 1; -(b : Mat K 2) 1 0, (b : Mat K 2) 0 0] := by
  have hmul : (b : Mat K 2) *
      !![(b : Mat K 2) 1 1, -(b : Mat K 2) 0 1; -(b : Mat K 2) 1 0, (b : Mat K 2) 0 0] = 1 := by
    have hdet := b.2
    rw [Matrix.det_fin_two] at hdet
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hleft : ((b⁻¹ : SL K 2) : Mat K 2) * (b : Mat K 2) = 1 := by
    change ((b⁻¹ * b : SL K 2) : Mat K 2) = 1
    simp
  calc
    ((b⁻¹ : SL K 2) : Mat K 2) = ((b⁻¹ : SL K 2) : Mat K 2) * 1 := by rw [Matrix.mul_one]
    _ = ((b⁻¹ : SL K 2) : Mat K 2) * ((b : Mat K 2) *
          !![(b : Mat K 2) 1 1, -(b : Mat K 2) 0 1; -(b : Mat K 2) 1 0, (b : Mat K 2) 0 0]) := by
        rw [hmul]
    _ = (((b⁻¹ : SL K 2) : Mat K 2) * (b : Mat K 2)) *
          !![(b : Mat K 2) 1 1, -(b : Mat K 2) 0 1; -(b : Mat K 2) 1 0, (b : Mat K 2) 0 0] := by
        rw [Matrix.mul_assoc]
    _ = !![(b : Mat K 2) 1 1, -(b : Mat K 2) 0 1; -(b : Mat K 2) 1 0, (b : Mat K 2) 0 0] := by
        rw [hleft, Matrix.one_mul]

private lemma sl2_mat_inv (b : SL K 2) :
    ((b : Mat K 2))⁻¹ = ((b⁻¹ : SL K 2) : Mat K 2) := by
  refine Matrix.inv_eq_left_inv ?_
  change ((b⁻¹ * b : SL K 2) : Mat K 2) = 1
  simp

private lemma conj_trace_zero (b : SL K 2) (X : Mat K 2) (hX : X 0 0 + X 1 1 = 0) :
    (((b : Mat K 2))⁻¹ * X * (b : Mat K 2)) 0 0 +
      (((b : Mat K 2))⁻¹ * X * (b : Mat K 2)) 1 1 = 0 := by
  have hdet := b.2
  rw [Matrix.det_fin_two] at hdet
  rw [sl2_mat_inv, sl2_inv_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (X 0 0 + X 1 1) * hdet + hX

private lemma borel_conj_10 (b : SL K 2) (hb10 : (b : Mat K 2) 1 0 = 0) (X : Mat K 2) :
    (((b : Mat K 2))⁻¹ * X * (b : Mat K 2)) 1 0 =
      ((b : Mat K 2) 0 0) ^ 2 * X 1 0 := by
  rw [sl2_mat_inv, sl2_inv_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hb10]
  ring

private lemma sameTangent_chart1 [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    (z : Pair K 2) (hz : LieSpace (⊤ : Subgroup (SL K 2)) z.2)
    (ha : (z.1 : Mat K 2) 0 0 ≠ 0) :
    SameTangent B z (s1 (coord1 z 0) (coord1 z 1)) := by
  set a := (z.1 : Mat K 2) 0 0
  set b' := (z.1 : Mat K 2) 0 1
  set c := (z.1 : Mat K 2) 1 0
  set d := (z.1 : Mat K 2) 1 1
  have hdet : a * d - b' * c = 1 := by
    have h := z.1.2
    rw [Matrix.det_fin_two] at h
    exact h
  let u : SL K 2 := z.1⁻¹ * (s1 (coord1 z 0) (coord1 z 1)).1
  have hu_mat : (u : Mat K 2) = !![a⁻¹, -b'; 0, a] := by
    have hmul : (u : Mat K 2) = ((z.1⁻¹ : SL K 2) : Mat K 2) * ((s1 (coord1 z 0) (coord1 z 1)).1 : Mat K 2) := rfl
    rw [hmul, sl2_inv_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s1, coord1, Matrix.mul_apply, Fin.sum_univ_two]
    · change d + -(b' * (c / a)) = a⁻¹
      field_simp [ha]
      linear_combination hdet
    · rfl
    · change -c + a * (c / a) = 0
      field_simp [ha]
      ring
    · rfl
  have huB : u ∈ B := by
    rw [hB]
    simp [entries, hu_mat]
  refine ⟨u, huB, ?_, ?_⟩
  · simp [u]
  · rw [lieSpace_borel_iff B hB]
    have htr_z : z.2 0 0 + z.2 1 1 = 0 := (lieSpace_top_iff z.2).mp hz
    have htr_conj := conj_trace_zero u z.2 htr_z
    have h10_conj := borel_conj_10 u (by simp [hu_mat]) z.2
    constructor
    · simp only [Matrix.sub_apply, s1, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -htr_conj
    · simp only [Matrix.sub_apply, s1, coord1, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h10_conj, hu_mat]
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      change z.2 1 0 / a ^ 2 - (a⁻¹) ^ 2 * z.2 1 0 = 0
      field_simp [ha]
      ring

private lemma sameTangent_chart2 [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    (z : Pair K 2) (hz : LieSpace (⊤ : Subgroup (SL K 2)) z.2)
    (hc : (z.1 : Mat K 2) 1 0 ≠ 0) :
    SameTangent B z (s2 (coord2 z 0) (coord2 z 1)) := by
  set a := (z.1 : Mat K 2) 0 0
  set b' := (z.1 : Mat K 2) 0 1
  set c := (z.1 : Mat K 2) 1 0
  set d := (z.1 : Mat K 2) 1 1
  have hdet : a * d - b' * c = 1 := by
    have h := z.1.2
    rw [Matrix.det_fin_two] at h
    exact h
  let u : SL K 2 := z.1⁻¹ * (s2 (coord2 z 0) (coord2 z 1)).1
  have hu_mat : (u : Mat K 2) = !![c⁻¹, -d; 0, c] := by
    have hmul : (u : Mat K 2) = ((z.1⁻¹ : SL K 2) : Mat K 2) * ((s2 (coord2 z 0) (coord2 z 1)).1 : Mat K 2) := rfl
    rw [hmul, sl2_inv_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s2, coord2, Matrix.mul_apply, Fin.sum_univ_two]
    · change d * (a / c) + -b' = c⁻¹
      field_simp [hc]
      linear_combination hdet
    · rfl
    · change -(c * (a / c)) + a = 0
      field_simp [hc]
      ring
    · rfl
  have huB : u ∈ B := by
    rw [hB]
    simp [entries, hu_mat]
  refine ⟨u, huB, ?_, ?_⟩
  · simp [u]
  · rw [lieSpace_borel_iff B hB]
    have htr_z : z.2 0 0 + z.2 1 1 = 0 := (lieSpace_top_iff z.2).mp hz
    have htr_conj := conj_trace_zero u z.2 htr_z
    have h10_conj := borel_conj_10 u (by simp [hu_mat]) z.2
    constructor
    · simp only [Matrix.sub_apply, s2, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -htr_conj
    · simp only [Matrix.sub_apply, s2, coord2, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h10_conj, hu_mat]
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      change -(-z.2 1 0 / c ^ 2) - (c⁻¹) ^ 2 * z.2 1 0 = 0
      field_simp [hc]
      ring

private lemma sameTangent_coord1_eq [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {x y : Pair K 2} (hxy : SameTangent B x y) (ha : (x.1 : Mat K 2) 0 0 ≠ 0) :
    (y.1 : Mat K 2) 0 0 ≠ 0 ∧ coord1 y = coord1 x := by
  rcases hxy with ⟨b, hbB, hgy, hXy⟩
  have hb10 : (b : Mat K 2) 1 0 = 0 := (hB b).mp hbB
  have hb00 : (b : Mat K 2) 0 0 ≠ 0 := by
    intro h0
    have hdet := b.2
    rw [Matrix.det_fin_two, h0, hb10] at hdet
    simp at hdet
  have hy00 : (y.1 : Mat K 2) 0 0 = (x.1 : Mat K 2) 0 0 * (b : Mat K 2) 0 0 := by
    rw [hgy]
    change ((x.1 : Mat K 2) * (b : Mat K 2)) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
  have hy10 : (y.1 : Mat K 2) 1 0 = (x.1 : Mat K 2) 1 0 * (b : Mat K 2) 0 0 := by
    rw [hgy]
    change ((x.1 : Mat K 2) * (b : Mat K 2)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
  have hX10 : y.2 1 0 = ((b : Mat K 2) 0 0) ^ 2 * x.2 1 0 := by
    have h := ((lieSpace_borel_iff B hB _).mp hXy).2
    simp only [Matrix.sub_apply] at h
    rw [borel_conj_10 b hb10 x.2] at h
    exact sub_eq_zero.mp h
  refine ⟨by rw [hy00]; exact mul_ne_zero ha hb00, ?_⟩
  ext i
  fin_cases i
  · change (y.1 : Mat K 2) 1 0 / (y.1 : Mat K 2) 0 0 = (x.1 : Mat K 2) 1 0 / (x.1 : Mat K 2) 0 0
    rw [hy00, hy10]
    field_simp [ha, hb00]
  · change y.2 1 0 / ((y.1 : Mat K 2) 0 0) ^ 2 = x.2 1 0 / ((x.1 : Mat K 2) 0 0) ^ 2
    rw [hy00, hX10]
    field_simp [ha, hb00]

private lemma sameTangent_coord2_eq [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {x y : Pair K 2} (hxy : SameTangent B x y) (hc : (x.1 : Mat K 2) 1 0 ≠ 0) :
    (y.1 : Mat K 2) 1 0 ≠ 0 ∧ coord2 y = coord2 x := by
  rcases hxy with ⟨b, hbB, hgy, hXy⟩
  have hb10 : (b : Mat K 2) 1 0 = 0 := (hB b).mp hbB
  have hb00 : (b : Mat K 2) 0 0 ≠ 0 := by
    intro h0
    have hdet := b.2
    rw [Matrix.det_fin_two, h0, hb10] at hdet
    simp at hdet
  have hy00 : (y.1 : Mat K 2) 0 0 = (x.1 : Mat K 2) 0 0 * (b : Mat K 2) 0 0 := by
    rw [hgy]
    change ((x.1 : Mat K 2) * (b : Mat K 2)) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
  have hy10 : (y.1 : Mat K 2) 1 0 = (x.1 : Mat K 2) 1 0 * (b : Mat K 2) 0 0 := by
    rw [hgy]
    change ((x.1 : Mat K 2) * (b : Mat K 2)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
  have hX10 : y.2 1 0 = ((b : Mat K 2) 0 0) ^ 2 * x.2 1 0 := by
    have h := ((lieSpace_borel_iff B hB _).mp hXy).2
    simp only [Matrix.sub_apply] at h
    rw [borel_conj_10 b hb10 x.2] at h
    exact sub_eq_zero.mp h
  refine ⟨by rw [hy10]; exact mul_ne_zero hc hb00, ?_⟩
  ext i
  fin_cases i
  · change (y.1 : Mat K 2) 0 0 / (y.1 : Mat K 2) 1 0 = (x.1 : Mat K 2) 0 0 / (x.1 : Mat K 2) 1 0
    rw [hy00, hy10]
    field_simp [hc, hb00]
  · change -y.2 1 0 / ((y.1 : Mat K 2) 1 0) ^ 2 = -x.2 1 0 / ((x.1 : Mat K 2) 1 0) ^ 2
    rw [hy10, hX10]
    field_simp [hc, hb00]

private lemma sameTangent_overlap [Infinite K] (B : Subgroup (SL K 2))
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    (x y : K) (hx : x ≠ 0) :
    SameTangent B (s1 x y) (s2 x⁻¹ (-x⁻¹ ^ 2 * y)) := by
  have h := sameTangent_chart2 B hB (s1 x y) (lieSpace_top_s1 x y) (by simpa [s1] using hx)
  have hc0 : coord2 (s1 x y) 0 = x⁻¹ := by
    simp [coord2, s1]
  have hc1 : coord2 (s1 x y) 1 = -x⁻¹ ^ 2 * y := by
    simp [coord2, s1]
    field_simp [hx]
  rwa [hc0, hc1] at h

/- ### Part 3: Polynomials in 2 variables, pullbacks, and lifts -/

private lemma eval_finSuccEquiv_C (F : P2 K) (x y : K) :
    eval ![y] (Polynomial.eval (C x) (MvPolynomial.finSuccEquiv K 1 F)) = eval ![x, y] F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.finSuccEquiv K 1 (C c) = Polynomial.C (C c) :=
      (MvPolynomial.finSuccEquiv K 1).commutes c
    rw [hc]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [MvPolynomial.finSuccEquiv_X_zero, hp]
    · rw [map_mul, show (1 : Fin 2) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [hp]

private lemma p2_eq_zero_of_forall_eval_zero [Infinite K] (F : P2 K)
    (hF : ∀ x y : K, eval ![x, y] F = 0) : F = 0 := by
  have heq : MvPolynomial.finSuccEquiv K 1 F = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    let e : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
      MvPolynomial.uniqueAlgEquiv K (Fin 1)
    apply e.injective
    rw [map_zero]
    refine poly_eq_zero_of_infinite_roots _ fun y _ => ?_
    have hmap0 : (MvPolynomial.finSuccEquiv K 1 F).map (eval ![y]) = 0 := by
      refine poly_eq_zero_of_infinite_roots _ fun x _ => ?_
      have h1 : Polynomial.eval x ((MvPolynomial.finSuccEquiv K 1 F).map (eval ![y])) =
          eval ![y] (Polynomial.eval (C x) (MvPolynomial.finSuccEquiv K 1 F)) := by
        induction (MvPolynomial.finSuccEquiv K 1 F) using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n a => simp
      rw [h1, eval_finSuccEquiv_C]
      exact hF x y
    have hk := congrArg (fun R => R.coeff k) hmap0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    have heval : ∀ r : MvPolynomial (Fin 1) K, Polynomial.eval y (e r) = eval ![y] r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [e]
      | add u v hu hv => simp [hu, hv]
      | mul_X u i hu =>
        fin_cases i
        rw [map_mul, Polynomial.eval_mul, hu, map_mul, eval_X]
        simp [e]
    rw [heval]
    exact hk
  exact (MvPolynomial.finSuccEquiv K 1).injective (by simpa using heq)

private lemma p2_eq_zero_of_eval_on_open [Infinite K] (F D : P2 K) (hD : D ≠ 0)
    (h : ∀ x y : K, eval ![x, y] D ≠ 0 → eval ![x, y] F = 0) : F = 0 := by
  have hmul : F * D = 0 := by
    refine p2_eq_zero_of_forall_eval_zero (F * D) fun x y => ?_
    rw [map_mul]
    by_cases hd : eval ![x, y] D = 0
    · simp [hd]
    · simp [h x y hd]
  exact (mul_eq_zero.mp hmul).resolve_right hD

private noncomputable def pull1 : CoordPoly K 2 →+* P2 K :=
  MvPolynomial.eval₂Hom C (Sum.elim
    (fun ij : Index 2 => match ij with
      | (0, 0) => 1
      | (0, 1) => 0
      | (1, 0) => MvPolynomial.X 0
      | (1, 1) => 1)
    (fun ij : Index 2 => match ij with
      | (1, 0) => MvPolynomial.X 1
      | _ => 0))

private noncomputable def pull2 : CoordPoly K 2 →+* P2 K :=
  MvPolynomial.eval₂Hom C (Sum.elim
    (fun ij : Index 2 => match ij with
      | (0, 0) => MvPolynomial.X 0
      | (0, 1) => -1
      | (1, 0) => 1
      | (1, 1) => 0)
    (fun ij : Index 2 => match ij with
      | (1, 0) => -MvPolynomial.X 1
      | _ => 0))

private lemma eval_pull1 (h : CoordPoly K 2) (x y : K) :
    eval ![x, y] (pull1 h) = atPair h (s1 x y) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [pull1, atPair]
  | add p q hp hq => simp [atPair, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, atPair]
    congr 1
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [pull1, entries, s1]

private lemma eval_pull2 (h : CoordPoly K 2) (u w : K) :
    eval ![u, w] (pull2 h) = atPair h (s2 u w) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [pull2, atPair]
  | add p q hp hq => simp [atPair, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, atPair]
    congr 1
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [pull2, entries, s2]

private lemma weight_le_two_totalDegree (P : P2 K) {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 + 2 * m 1 ≤ 2 * P.totalDegree := by
  have hsum : m 0 + m 1 ≤ P.totalDegree := by
    have hle : m.sum (fun _ e => e) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hm
    have heq : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    linarith
  omega

private noncomputable def lift1 (N : ℕ) (P : P2 K) : CoordPoly K 2 :=
  ∑ m ∈ P.support,
    C (P.coeff m) *
      MvPolynomial.X (Sum.inl (1, 0)) ^ (m 0) *
      MvPolynomial.X (Sum.inr (1, 0)) ^ (m 1) *
      MvPolynomial.X (Sum.inl (0, 0)) ^ (N - (m 0 + 2 * m 1))

private noncomputable def lift2 (N : ℕ) (P : P2 K) : CoordPoly K 2 :=
  ∑ m ∈ P.support,
    C (P.coeff m) *
      MvPolynomial.X (Sum.inl (0, 0)) ^ (m 0) *
      (-MvPolynomial.X (Sum.inr (1, 0))) ^ (m 1) *
      MvPolynomial.X (Sum.inl (1, 0)) ^ (N - (m 0 + 2 * m 1))

private lemma atPair_lift1 (N : ℕ) (P : P2 K) (hN : 2 * P.totalDegree ≤ N)
    (z : Pair K 2) (ha : (z.1 : Mat K 2) 0 0 ≠ 0) :
    atPair (lift1 N P) z = ((z.1 : Mat K 2) 0 0) ^ N * eval (coord1 z) P := by
  set a := (z.1 : Mat K 2) 0 0
  set c := (z.1 : Mat K 2) 1 0
  set v := z.2 1 0
  rw [lift1, atPair, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + 2 * m 1 ≤ N := (weight_le_two_totalDegree P hm).trans hN
  have hprod : (∏ i : Fin 2, coord1 z i ^ m i) = (c / a) ^ m 0 * (v / a ^ 2) ^ m 1 := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod]
  simp only [map_mul, map_pow, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, entries]
  change P.coeff m * c ^ m 0 * v ^ m 1 * a ^ (N - (m 0 + 2 * m 1)) =
    a ^ N * (P.coeff m * ((c / a) ^ m 0 * (v / a ^ 2) ^ m 1))
  have hpow : a ^ N = a ^ (N - (m 0 + 2 * m 1)) * a ^ (m 0) * (a ^ 2) ^ (m 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [div_pow, div_pow, hpow]
  field_simp [ha]

private lemma atPair_lift2 (N : ℕ) (P : P2 K) (hN : 2 * P.totalDegree ≤ N)
    (z : Pair K 2) (hc : (z.1 : Mat K 2) 1 0 ≠ 0) :
    atPair (lift2 N P) z = ((z.1 : Mat K 2) 1 0) ^ N * eval (coord2 z) P := by
  set a := (z.1 : Mat K 2) 0 0
  set c := (z.1 : Mat K 2) 1 0
  set v := z.2 1 0
  rw [lift2, atPair, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + 2 * m 1 ≤ N := (weight_le_two_totalDegree P hm).trans hN
  have hprod : (∏ i : Fin 2, coord2 z i ^ m i) = (a / c) ^ m 0 * (-v / c ^ 2) ^ m 1 := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod]
  simp only [map_mul, map_pow, map_neg, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, entries]
  change P.coeff m * a ^ m 0 * (-v) ^ m 1 * c ^ (N - (m 0 + 2 * m 1)) =
    c ^ N * (P.coeff m * ((a / c) ^ m 0 * (-v / c ^ 2) ^ m 1))
  have hpow : c ^ N = c ^ (N - (m 0 + 2 * m 1)) * c ^ (m 0) * (c ^ 2) ^ (m 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [div_pow, div_pow, hpow]
  field_simp [hc]

/- ### Part 4: The monomial Frobenius splitting operator `S` and overlap transform `trans` -/

private noncomputable def frobEquiv (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) : K ≃+* K :=
  haveI : ExpChar K p := ExpChar.prime hp
  RingEquiv.ofBijective (frobenius K p)
    ⟨frobenius_inj K p, fun c => by
      have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C hp.pos]
        exact_mod_cast hp.ne_zero
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
      refine ⟨r, ?_⟩
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
      simpa [frobenius_def] using hr⟩

private noncomputable def invFrob (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) : K ≃+* K :=
  (frobEquiv K p hp).symm

private lemma invFrob_apply_pow (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (c : K) :
    invFrob K p hp (c ^ p) = c := by
  have : ExpChar K p := ExpChar.prime hp
  have h : (frobEquiv K p hp) c = c ^ p := rfl
  rw [← h]
  exact (frobEquiv K p hp).symm_apply_apply c

private noncomputable def splitOp (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (f : P2 K) : P2 K :=
  ∑ m ∈ f.support,
    if ∀ i : Fin 2, p ∣ m i then
      monomial (m.mapRange (· / p) (Nat.zero_div p)) (invFrob K p hp (f.coeff m))
    else 0

private lemma coeff_splitOp (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (f : P2 K) (n : Fin 2 →₀ ℕ) :
    (splitOp K p hp f).coeff n = invFrob K p hp (f.coeff (p • n)) := by
  rw [splitOp, coeff_sum]
  by_cases hmem : p • n ∈ f.support
  · rw [Finset.sum_eq_single (p • n)]
    · have hdiv : ∀ i : Fin 2, p ∣ (p • n) i := fun i => ⟨n i, by simp⟩
      have hmap : (p • n).mapRange (· / p) (Nat.zero_div p) = n := by
        ext i
        simp [Nat.mul_div_cancel_left _ hp.pos]
      rw [if_pos hdiv, hmap, coeff_monomial, if_pos rfl]
    · intro m _ hm
      split_ifs with hdiv
      · rw [coeff_monomial, if_neg]
        intro heq
        apply hm
        ext i
        rw [← heq]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
        exact (Nat.mul_div_cancel' (hdiv i)).symm
      · simp
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff (p • n) = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hmem
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs with hdiv
    · rw [coeff_monomial, if_neg]
      intro heq
      apply hmem
      have : m = p • n := by
        ext i
        rw [← heq]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
        exact (Nat.mul_div_cancel' (hdiv i)).symm
      rwa [← this]
    · simp

private lemma splitOp_add (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (f g : P2 K) :
    splitOp K p hp (f + g) = splitOp K p hp f + splitOp K p hp g := by
  ext n
  simp [coeff_splitOp, map_add]

private lemma splitOp_zero (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) :
    splitOp K p hp 0 = 0 := by
  ext n
  simp [coeff_splitOp]

private lemma splitOp_one (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) :
    splitOp K p hp 1 = 1 := by
  ext n
  rw [coeff_splitOp, coeff_one, coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpn : p • n ≠ 0 := by
      intro h0
      apply hn
      ext i
      have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) h0
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hp.ne_zero
    simp [Ne.symm hn, Ne.symm hpn]

private lemma coeff_monomial_mul_p2 (a : Fin 2 →₀ ℕ) (r : K) (g : P2 K) (m : Fin 2 →₀ ℕ) :
    (monomial a r * g).coeff m = if a ≤ m then r * g.coeff (m - a) else 0 := by
  rw [coeff_monomial_mul']

private lemma splitOp_monomial_pow_mul (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (k : Fin 2 →₀ ℕ) (c : K) (g : P2 K) :
    splitOp K p hp (monomial (p • k) (c ^ p) * g) = monomial k c * splitOp K p hp g := by
  ext n
  rw [coeff_splitOp, coeff_monomial_mul_p2, coeff_monomial_mul_p2]
  have hle_iff : p • k ≤ p • n ↔ k ≤ n := by
    constructor
    · intro h i
      have hi : p * k i ≤ p * n i := h i
      exact Nat.le_of_mul_le_mul_left hi hp.pos
    · intro h i
      exact Nat.mul_le_mul_left p (h i)
  by_cases hkn : k ≤ n
  · rw [if_pos (hle_iff.mpr hkn), if_pos hkn, map_mul, invFrob_apply_pow, coeff_splitOp]
    have hsub : p • n - p • k = p • (n - k) := by
      ext i
      simp [Nat.mul_sub]
    rw [hsub]
  · rw [if_neg (mt hle_iff.mp hkn), if_neg hkn, map_zero]

private lemma splitOp_pow_mul (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (h g : P2 K) :
    splitOp K p hp (h ^ p * g) = h * splitOp K p hp g := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : h ^ p = ∑ k ∈ h.support, monomial (p • k) (h.coeff k ^ p) := by
    conv_lhs => rw [h.as_sum]
    have hfr : (∑ k ∈ h.support, monomial k (h.coeff k)) ^ p =
        frobenius (P2 K) p (∑ k ∈ h.support, monomial k (h.coeff k)) := rfl
    rw [hfr, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [frobenius_def, monomial_pow]
  rw [hpow, Finset.sum_mul]
  have hsum_split : ∀ (s : Finset (Fin 2 →₀ ℕ)) (F : (Fin 2 →₀ ℕ) → P2 K),
      splitOp K p hp (∑ k ∈ s, F k) = ∑ k ∈ s, splitOp K p hp (F k) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [splitOp_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, splitOp_add, ih]
  rw [hsum_split]
  conv_rhs => rw [h.as_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact splitOp_monomial_pow_mul K p hp k (h.coeff k) g

private lemma totalDegree_splitOp_le (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (f : P2 K) {M : ℕ}
    (hM : 2 * f.totalDegree ≤ p * M) :
    2 * (splitOp K p hp f).totalDegree ≤ M := by
  have hsup : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℕ),
      (∀ n ∈ s, 2 * g n ≤ M) → 2 * s.sup g ≤ M := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, ← Nat.mul_max_mul_left]
      exact max_le (hg a (Finset.mem_insert_self a s))
        (ih fun n hn => hg n (Finset.mem_insert_of_mem hn))
  rw [MvPolynomial.totalDegree]
  refine hsup _ _ fun n hn => ?_
  have hpn : p • n ∈ f.support := by
    rw [MvPolynomial.mem_support_iff] at hn ⊢
    rw [coeff_splitOp] at hn
    intro h0
    apply hn
    simp [h0]
  have hdeg : (p • n).sum (fun _ e => e) ≤ f.totalDegree :=
    MvPolynomial.le_totalDegree hpn
  have hsum_eq : (p • n).sum (fun _ e => e) = p * n.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum_eq] at hdeg
  have hmul : p * (2 * n.sum (fun _ e => e)) ≤ p * M := by linarith
  exact Nat.le_of_mul_le_mul_left hmul hp.pos

/- ### Part 5: Overlap transition `trans` and commutation with `splitOp` -/

private noncomputable def mkExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mkExp_zero (a b : ℕ) : mkExp a b 0 = a := by
  simp [mkExp]

private lemma mkExp_one (a b : ℕ) : mkExp a b 1 = b := by
  simp [mkExp]

private noncomputable def trans (N : ℕ) (F : P2 K) : P2 K :=
  ∑ m ∈ F.support,
    monomial (mkExp (N - (m 0 + 2 * m 1)) (m 1)) (F.coeff m * (-1 : K) ^ (m 1))

private lemma eval_trans (N : ℕ) (F : P2 K) (hN : 2 * F.totalDegree ≤ N)
    (x y : K) (hx : x ≠ 0) :
    eval ![x, y] (trans N F) = x ^ N * eval ![x⁻¹, -x⁻¹ ^ 2 * y] F := by
  rw [trans, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + 2 * m 1 ≤ N := (weight_le_two_totalDegree F hm).trans hN
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two, mkExp_zero, mkExp_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpow : x ^ N = x ^ (N - (m 0 + 2 * m 1)) * x ^ m 0 * (x ^ 2) ^ m 1 := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow]
  have hneg : (-x⁻¹ ^ 2 * y) ^ m 1 = (-1 : K) ^ m 1 * (x⁻¹ ^ 2) ^ m 1 * y ^ m 1 := by
    have : -x⁻¹ ^ 2 * y = (-1 : K) * (x⁻¹ ^ 2) * y := by ring
    rw [this, mul_pow, mul_pow]
  rw [hneg]
  simp only [inv_pow]
  field_simp [hx]

private lemma trans_mul [Infinite K] (N₁ N₂ : ℕ) (F G : P2 K)
    (h₁ : 2 * F.totalDegree ≤ N₁) (h₂ : 2 * G.totalDegree ≤ N₂) :
    trans (N₁ + N₂) (F * G) = trans N₁ F * trans N₂ G := by
  have hFG : 2 * (F * G).totalDegree ≤ N₁ + N₂ := by
    have := MvPolynomial.totalDegree_mul F G
    omega
  refine sub_eq_zero.mp (p2_eq_zero_of_eval_on_open _ (MvPolynomial.X 0)
    (MvPolynomial.X_ne_zero 0) fun x y hx => ?_)
  have hx' : x ≠ 0 := by simpa using hx
  rw [map_sub, map_mul, eval_trans (N₁ + N₂) (F * G) hFG x y hx',
    eval_trans N₁ F h₁ x y hx', eval_trans N₂ G h₂ x y hx', map_mul, pow_add]
  ring

private lemma trans_pow [Infinite K] (N k : ℕ) (F : P2 K) (hN : 2 * F.totalDegree ≤ N) :
    trans (k * N) (F ^ k) = (trans N F) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    rw [trans]
    have hsupp : (1 : P2 K).support = {0} := by
      ext m
      rw [Finset.mem_singleton, MvPolynomial.mem_support_iff, coeff_one]
      by_cases hm : m = 0
      · subst hm; simp
      · simp [Ne.symm hm, hm]
    rw [hsupp, Finset.sum_singleton]
    have hz : mkExp (0 - ((0 : Fin 2 →₀ ℕ) 0 + 2 * (0 : Fin 2 →₀ ℕ) 1))
        ((0 : Fin 2 →₀ ℕ) 1) = 0 := by
      ext i; fin_cases i <;> simp [mkExp]
    rw [hz]
    simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ, ← ih]
    exact trans_mul (k * N) N (F ^ k) F (by
      have := MvPolynomial.totalDegree_pow F k
      nlinarith) hN

private lemma coeff_trans (N : ℕ) (F : P2 K) (hN : 2 * F.totalDegree ≤ N) (k : Fin 2 →₀ ℕ) :
    (trans N F).coeff k =
      if k 0 + 2 * k 1 ≤ N then
        F.coeff (mkExp (N - (k 0 + 2 * k 1)) (k 1)) * (-1 : K) ^ (k 1)
      else 0 := by
  rw [trans, coeff_sum]
  split_ifs with hle
  · let m₀ : Fin 2 →₀ ℕ := mkExp (N - (k 0 + 2 * k 1)) (k 1)
    have hm₀_eq : mkExp (N - (m₀ 0 + 2 * m₀ 1)) (m₀ 1) = k := by
      ext i
      fin_cases i
      · change mkExp (N - (m₀ 0 + 2 * m₀ 1)) (m₀ 1) 0 = k 0
        rw [mkExp_zero]; simp only [m₀, mkExp_zero, mkExp_one]; omega
      · change mkExp (N - (m₀ 0 + 2 * m₀ 1)) (m₀ 1) 1 = k 1
        rw [mkExp_one]; simp only [m₀, mkExp_one]
    have huniq : ∀ m ∈ F.support, mkExp (N - (m 0 + 2 * m 1)) (m 1) = k → m = m₀ := by
      intro m hm heq
      have hwt : m 0 + 2 * m 1 ≤ N := (weight_le_two_totalDegree F hm).trans hN
      have h0 : N - (m 0 + 2 * m 1) = k 0 := by
        simpa [mkExp_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 : m 1 = k 1 := by
        simpa [mkExp_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      ext i
      fin_cases i
      · change m 0 = m₀ 0
        simp only [m₀, mkExp_zero]
        omega
      · change m 1 = m₀ 1
        simp only [m₀, mkExp_one, h1]
    by_cases hmem : m₀ ∈ F.support
    · rw [Finset.sum_eq_single m₀]
      · rw [hm₀_eq, coeff_monomial, if_pos rfl]
        have hm₀1 : m₀ 1 = k 1 := mkExp_one _ _
        rw [hm₀1]
      · intro m hm hne
        rw [coeff_monomial, if_neg (fun heq => hne (huniq m hm heq))]
      · intro hnot; exact absurd hmem hnot
    · have hz : F.coeff m₀ = 0 := by simpa [MvPolynomial.mem_support_iff] using hmem
      rw [hz, zero_mul]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [coeff_monomial, if_neg (fun heq => hmem (huniq m hm heq ▸ hm))]
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, if_neg]
    intro heq
    have h0 : N - (m 0 + 2 * m 1) = k 0 := by
      simpa [mkExp_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    have h1 : m 1 = k 1 := by
      simpa [mkExp_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    have hwt : m 0 + 2 * m 1 ≤ N := (weight_le_two_totalDegree F hm).trans hN
    omega

private lemma splitOp_trans (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (M : ℕ) (F : P2 K)
    (hM : 2 * F.totalDegree ≤ p * M) :
    splitOp K p hp (trans (p * M) F) = trans M (splitOp K p hp F) := by
  ext n
  rw [coeff_splitOp, coeff_trans (p * M) F hM (p • n),
    coeff_trans M (splitOp K p hp F) (totalDegree_splitOp_le K p hp F hM) n]
  have hle_iff : (p • n) 0 + 2 * (p • n) 1 ≤ p * M ↔ n 0 + 2 * n 1 ≤ M := by
    have hmul : (p • n) 0 + 2 * (p • n) 1 = p * (n 0 + 2 * n 1) := by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    exact Nat.mul_le_mul_left_iff hp.pos
  by_cases hle : n 0 + 2 * n 1 ≤ M
  · rw [if_pos (hle_iff.mpr hle), if_pos hle, map_mul, coeff_splitOp]
    have hexp : mkExp (p * M - ((p • n) 0 + 2 * (p • n) 1)) ((p • n) 1) =
        p • mkExp (M - (n 0 + 2 * n 1)) (n 1) := by
      ext i
      fin_cases i
      · change mkExp (p * M - ((p • n) 0 + 2 * (p • n) 1)) ((p • n) 1) 0 =
          (p • mkExp (M - (n 0 + 2 * n 1)) (n 1)) 0
        simp only [mkExp_zero, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : p * n 0 + 2 * (p * n 1) = p * (n 0 + 2 * n 1) := by ring
        rw [h1, ← Nat.mul_sub]
      · change mkExp (p * M - ((p • n) 0 + 2 * (p • n) 1)) ((p • n) 1) 1 =
          (p • mkExp (M - (n 0 + 2 * n 1)) (n 1)) 1
        simp only [mkExp_one, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hexp]
    congr 1
    have hpow : (-1 : K) ^ ((p • n) 1) = ((-1 : K) ^ n 1) ^ p := by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← pow_mul, mul_comm]
    rw [hpow, invFrob_apply_pow]
  · rw [if_neg (mt hle_iff.mp hle), if_neg hle, map_zero]

/- ### Part 6: Chart presentations, well-definedness, and overlap agreement -/

private structure Pres1 (U : Set (Pair K 2)) (f : U → K) (pt : Fin 2 → K) where
  A : P2 K
  B : P2 K
  D : P2 K
  hB_pt : eval pt B ≠ 0
  hD_pt : eval pt D ≠ 0
  hD_mem : ∀ x y : K, eval ![x, y] D ≠ 0 → s1 x y ∈ U
  h_eq : ∀ (x y : K) (h : s1 x y ∈ U), eval ![x, y] B ≠ 0 →
    f ⟨s1 x y, h⟩ * eval ![x, y] B = eval ![x, y] A

private structure Pres2 (U : Set (Pair K 2)) (f : U → K) (pt : Fin 2 → K) where
  A : P2 K
  B : P2 K
  D : P2 K
  hB_pt : eval pt B ≠ 0
  hD_pt : eval pt D ≠ 0
  hD_mem : ∀ x y : K, eval ![x, y] D ≠ 0 → s2 x y ∈ U
  h_eq : ∀ (x y : K) (h : s2 x y ∈ U), eval ![x, y] B ≠ 0 →
    f ⟨s2 x y, h⟩ * eval ![x, y] B = eval ![x, y] A

private lemma pres1_exists [Infinite K] {B : Subgroup (SL K 2)}
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f)
    (z : U) (ha : (z.val.1 : Mat K 2) 0 0 ≠ 0) :
    Nonempty (Pres1 U f (coord1 z.val)) := by
  have hz_lie : LieSpace (⊤ : Subgroup (SL K 2)) z.val.2 := (hU z.val z.prop).2.1
  have hsame : SameTangent B z.val (s1 (coord1 z.val 0) (coord1 z.val 1)) :=
    sameTangent_chart1 B hB z.val hz_lie ha
  have hr_mem : s1 (coord1 z.val 0) (coord1 z.val 1) ∈ U :=
    (hU z.val z.prop).2.2.1 _ trivial (lieSpace_top_s1 _ _) hsame
  obtain ⟨dU, hdU_ne, hdU_open⟩ := (hU _ hr_mem).2.2.2
  obtain ⟨af, bf, hbf_ne, hbf_eq⟩ := hf.2 ⟨_, hr_mem⟩
  have hpt : ![coord1 z.val 0, coord1 z.val 1] = coord1 z.val := by
    ext i; fin_cases i <;> rfl
  refine ⟨⟨pull1 af, pull1 bf, pull1 dU, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hpt, eval_pull1]; exact hbf_ne
  · rw [← hpt, eval_pull1]; exact hdU_ne
  · intro x y hD
    rw [eval_pull1] at hD
    exact hdU_open (s1 x y) trivial (lieSpace_top_s1 x y) hD
  · intro x y hmem hBxy
    rw [eval_pull1] at hBxy
    rw [eval_pull1, eval_pull1]
    exact hbf_eq ⟨s1 x y, hmem⟩ hBxy

private lemma pres2_exists [Infinite K] {B : Subgroup (SL K 2)}
    (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f)
    (z : U) (hc : (z.val.1 : Mat K 2) 1 0 ≠ 0) :
    Nonempty (Pres2 U f (coord2 z.val)) := by
  have hz_lie : LieSpace (⊤ : Subgroup (SL K 2)) z.val.2 := (hU z.val z.prop).2.1
  have hsame : SameTangent B z.val (s2 (coord2 z.val 0) (coord2 z.val 1)) :=
    sameTangent_chart2 B hB z.val hz_lie hc
  have hr_mem : s2 (coord2 z.val 0) (coord2 z.val 1) ∈ U :=
    (hU z.val z.prop).2.2.1 _ trivial (lieSpace_top_s2 _ _) hsame
  obtain ⟨dU, hdU_ne, hdU_open⟩ := (hU _ hr_mem).2.2.2
  obtain ⟨af, bf, hbf_ne, hbf_eq⟩ := hf.2 ⟨_, hr_mem⟩
  have hpt : ![coord2 z.val 0, coord2 z.val 1] = coord2 z.val := by
    ext i; fin_cases i <;> rfl
  refine ⟨⟨pull2 af, pull2 bf, pull2 dU, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hpt, eval_pull2]; exact hbf_ne
  · rw [← hpt, eval_pull2]; exact hdU_ne
  · intro x y hD
    rw [eval_pull2] at hD
    exact hdU_open (s2 x y) trivial (lieSpace_top_s2 x y) hD
  · intro x y hmem hBxy
    rw [eval_pull2] at hBxy
    rw [eval_pull2, eval_pull2]
    exact hbf_eq ⟨s2 x y, hmem⟩ hBxy

private lemma split_frac_indep (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {A₁ B₁ A₂ B₂ : P2 K} {pt : Fin 2 → K}
    (hB₁ : eval pt B₁ ≠ 0) (hB₂ : eval pt B₂ ≠ 0)
    (heq : A₁ * B₂ = A₂ * B₁) :
    eval pt (splitOp K p hp (A₁ * B₁ ^ (p - 1))) / eval pt B₁ =
      eval pt (splitOp K p hp (A₂ * B₂ ^ (p - 1))) / eval pt B₂ := by
  have hrel : splitOp K p hp (A₁ * B₁ ^ (p - 1)) * B₂ =
      B₁ * splitOp K p hp (A₂ * B₂ ^ (p - 1)) := by
    rw [mul_comm _ B₂, ← splitOp_pow_mul K p hp B₂, ← splitOp_pow_mul K p hp B₁]
    congr 1
    have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.one_le
    calc
      B₂ ^ p * (A₁ * B₁ ^ (p - 1))
          = (A₁ * B₂) * B₁ ^ (p - 1) * B₂ ^ (p - 1) := by
            have : B₂ ^ p = B₂ * B₂ ^ (p - 1) := by
              conv_lhs => rw [← hp1, pow_add, pow_one]
            rw [this]; ring
      _ = (A₂ * B₁) * B₁ ^ (p - 1) * B₂ ^ (p - 1) := by rw [heq]
      _ = B₁ ^ p * (A₂ * B₂ ^ (p - 1)) := by
            have : B₁ ^ p = B₁ * B₁ ^ (p - 1) := by
              conv_lhs => rw [← hp1, pow_add, pow_one]
            rw [this]; ring
  have hval := congrArg (eval pt) hrel
  simp only [map_mul] at hval
  rw [div_eq_div_iff hB₁ hB₂]
  linear_combination hval

private lemma pres1_indep (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {U : Set (Pair K 2)} {f : U → K} {pt : Fin 2 → K}
    (P Q : Pres1 U f pt) :
    eval pt (splitOp K p hp (P.A * P.B ^ (p - 1))) / eval pt P.B =
      eval pt (splitOp K p hp (Q.A * Q.B ^ (p - 1))) / eval pt Q.B := by
  have hD_ne : P.B * Q.B * P.D * Q.D ≠ 0 := by
    intro h0
    have := congrArg (eval pt) h0
    simp only [map_mul, map_zero, mul_eq_zero] at this
    rcases this with (((h | h) | h) | h)
    · exact P.hB_pt h
    · exact Q.hB_pt h
    · exact P.hD_pt h
    · exact Q.hD_pt h
  have hAB : P.A * Q.B = Q.A * P.B := by
    refine sub_eq_zero.mp (p2_eq_zero_of_eval_on_open _ _ hD_ne fun x y hD => ?_)
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hD
    rcases hD with ⟨⟨⟨hPB, hQB⟩, hPD⟩, _⟩
    have hmem : s1 x y ∈ U := P.hD_mem x y hPD
    have h1 := P.h_eq x y hmem hPB
    have h2 := Q.h_eq x y hmem hQB
    rw [map_sub, map_mul, map_mul, ← h1, ← h2]
    ring
  exact split_frac_indep K p hp P.hB_pt Q.hB_pt hAB

private lemma pres2_indep (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {U : Set (Pair K 2)} {f : U → K} {pt : Fin 2 → K}
    (P Q : Pres2 U f pt) :
    eval pt (splitOp K p hp (P.A * P.B ^ (p - 1))) / eval pt P.B =
      eval pt (splitOp K p hp (Q.A * Q.B ^ (p - 1))) / eval pt Q.B := by
  have hD_ne : P.B * Q.B * P.D * Q.D ≠ 0 := by
    intro h0
    have := congrArg (eval pt) h0
    simp only [map_mul, map_zero, mul_eq_zero] at this
    rcases this with (((h | h) | h) | h)
    · exact P.hB_pt h
    · exact Q.hB_pt h
    · exact P.hD_pt h
    · exact Q.hD_pt h
  have hAB : P.A * Q.B = Q.A * P.B := by
    refine sub_eq_zero.mp (p2_eq_zero_of_eval_on_open _ _ hD_ne fun x y hD => ?_)
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hD
    rcases hD with ⟨⟨⟨hPB, hQB⟩, hPD⟩, _⟩
    have hmem : s2 x y ∈ U := P.hD_mem x y hPD
    have h1 := P.h_eq x y hmem hPB
    have h2 := Q.h_eq x y hmem hQB
    rw [map_sub, map_mul, map_mul, ← h1, ← h2]
    ring
  exact split_frac_indep K p hp P.hB_pt Q.hB_pt hAB

private lemma pres_overlap (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} {f : U → K} (hf : SectionOn B U f)
    (z : U) (ha : (z.val.1 : Mat K 2) 0 0 ≠ 0) (hc : (z.val.1 : Mat K 2) 1 0 ≠ 0)
    (P₁ : Pres1 U f (coord1 z.val)) (P₂ : Pres2 U f (coord2 z.val)) :
    eval (coord1 z.val) (splitOp K p hp (P₁.A * P₁.B ^ (p - 1))) / eval (coord1 z.val) P₁.B =
      eval (coord2 z.val) (splitOp K p hp (P₂.A * P₂.B ^ (p - 1))) / eval (coord2 z.val) P₂.B := by
  set x₀ := coord1 z.val 0
  set y₀ := coord1 z.val 1
  have hx₀ : x₀ ≠ 0 := by
    simp only [x₀, coord1, Matrix.cons_val_zero]
    exact div_ne_zero hc ha
  have hpt1 : ![x₀, y₀] = coord1 z.val := by ext i; fin_cases i <;> rfl
  have hpt2 : ![x₀⁻¹, -x₀⁻¹ ^ 2 * y₀] = coord2 z.val := by
    ext i
    fin_cases i
    · change ((z.val.1 : Mat K 2) 1 0 / (z.val.1 : Mat K 2) 0 0)⁻¹ =
        (z.val.1 : Mat K 2) 0 0 / (z.val.1 : Mat K 2) 1 0
      field_simp [ha, hc]
    · change -(((z.val.1 : Mat K 2) 1 0 / (z.val.1 : Mat K 2) 0 0)⁻¹) ^ 2 *
          (z.val.2 1 0 / ((z.val.1 : Mat K 2) 0 0) ^ 2) =
        -z.val.2 1 0 / ((z.val.1 : Mat K 2) 1 0) ^ 2
      field_simp [ha, hc]
  let M : ℕ := max (2 * P₂.A.totalDegree) (2 * P₂.B.totalDegree)
  have hMA : 2 * P₂.A.totalDegree ≤ M := le_max_left _ _
  have hMB : 2 * P₂.B.totalDegree ≤ M := le_max_right _ _
  let A₂' : P2 K := trans M P₂.A
  let B₂' : P2 K := trans M P₂.B
  let ND : ℕ := 2 * P₂.D.totalDegree
  let D₂' : P2 K := trans ND P₂.D
  have hB₂'_pt : eval (coord1 z.val) B₂' ≠ 0 := by
    rw [← hpt1, eval_trans M P₂.B hMB x₀ y₀ hx₀, hpt2]
    exact mul_ne_zero (pow_ne_zero M hx₀) P₂.hB_pt
  have hD₂'_pt : eval (coord1 z.val) D₂' ≠ 0 := by
    rw [← hpt1, eval_trans ND P₂.D le_rfl x₀ y₀ hx₀, hpt2]
    exact mul_ne_zero (pow_ne_zero ND hx₀) P₂.hD_pt
  have hopen_ne : MvPolynomial.X 0 * P₁.B * B₂' * P₁.D * D₂' ≠ 0 := by
    intro h0
    have := congrArg (eval (coord1 z.val)) h0
    simp only [map_mul, map_zero, eval_X, mul_eq_zero] at this
    rcases this with ((((h | h) | h) | h) | h)
    · exact hx₀ h
    · exact P₁.hB_pt h
    · exact hB₂'_pt h
    · exact P₁.hD_pt h
    · exact hD₂'_pt h
  have hAB : P₁.A * B₂' = A₂' * P₁.B := by
    refine sub_eq_zero.mp (p2_eq_zero_of_eval_on_open _ _ hopen_ne fun x y hD => ?_)
    simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hD
    rcases hD with ⟨⟨⟨⟨hx, hB₁⟩, hB₂'⟩, hD₁⟩, hD₂'⟩
    have hx' : x ≠ 0 := hx
    rw [eval_trans M P₂.B hMB x y hx'] at hB₂'
    rw [eval_trans ND P₂.D le_rfl x y hx'] at hD₂'
    have hB₂ : eval ![x⁻¹, -x⁻¹ ^ 2 * y] P₂.B ≠ 0 := right_ne_zero_of_mul hB₂'
    have hD₂ : eval ![x⁻¹, -x⁻¹ ^ 2 * y] P₂.D ≠ 0 := right_ne_zero_of_mul hD₂'
    have hm1 : s1 x y ∈ U := P₁.hD_mem x y hD₁
    have hm2 : s2 x⁻¹ (-x⁻¹ ^ 2 * y) ∈ U := P₂.hD_mem _ _ hD₂
    have hf_eq : f ⟨s1 x y, hm1⟩ = f ⟨s2 x⁻¹ (-x⁻¹ ^ 2 * y), hm2⟩ :=
      hf.1 ⟨s1 x y, hm1⟩ ⟨s2 x⁻¹ (-x⁻¹ ^ 2 * y), hm2⟩ (sameTangent_overlap B hB x y hx')
    have h1 := P₁.h_eq x y hm1 hB₁
    have h2 := P₂.h_eq _ _ hm2 hB₂
    rw [map_sub, map_mul, map_mul, eval_trans M P₂.A hMA x y hx',
      eval_trans M P₂.B hMB x y hx', ← h1, ← h2, hf_eq]
    ring
  rw [split_frac_indep K p hp P₁.hB_pt hB₂'_pt hAB]
  have hprod_trans : A₂' * B₂' ^ (p - 1) = trans (p * M) (P₂.A * P₂.B ^ (p - 1)) := by
    have hpow : B₂' ^ (p - 1) = trans ((p - 1) * M) (P₂.B ^ (p - 1)) :=
      (trans_pow M (p - 1) P₂.B hMB).symm
    rw [hpow, ← trans_mul M ((p - 1) * M) P₂.A (P₂.B ^ (p - 1)) hMA (by
      have := MvPolynomial.totalDegree_pow P₂.B (p - 1)
      nlinarith)]
    congr 1
    have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.one_le
    calc
      M + (p - 1) * M = (1 + (p - 1)) * M := by ring
      _ = p * M := by rw [hp1]
  have hdeg_prod : 2 * (P₂.A * P₂.B ^ (p - 1)).totalDegree ≤ p * M := by
    have h1 := MvPolynomial.totalDegree_mul P₂.A (P₂.B ^ (p - 1))
    have h2 := MvPolynomial.totalDegree_pow P₂.B (p - 1)
    have h2' : 2 * (P₂.B ^ (p - 1)).totalDegree ≤ (p - 1) * (2 * P₂.B.totalDegree) := by nlinarith
    have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.one_le
    calc
      2 * (P₂.A * P₂.B ^ (p - 1)).totalDegree
          ≤ 2 * P₂.A.totalDegree + (p - 1) * (2 * P₂.B.totalDegree) := by omega
      _ ≤ M + (p - 1) * M := by
            have := Nat.mul_le_mul_left (p - 1) hMB
            omega
      _ = (1 + (p - 1)) * M := by ring
      _ = p * M := by rw [hp1]
  rw [hprod_trans, splitOp_trans K p hp M (P₂.A * P₂.B ^ (p - 1)) hdeg_prod]
  have hdeg_split : 2 * (splitOp K p hp (P₂.A * P₂.B ^ (p - 1))).totalDegree ≤ M :=
    totalDegree_splitOp_le K p hp _ hdeg_prod
  rw [← hpt1, eval_trans M _ hdeg_split x₀ y₀ hx₀,
    eval_trans M P₂.B hMB x₀ y₀ hx₀, hpt2]
  exact mul_div_mul_left _ _ (pow_ne_zero M hx₀)

/- ### Part 7: The splitting operator `σ` and verification of all axioms -/

open Classical in
private noncomputable def sigmaOp (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    (B : Subgroup (SL K 2)) (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    (U : Set (Pair K 2)) (f : U → K) : U → K :=
  fun z =>
    if h : TangentOpen ⊤ B U ∧ SectionOn B U f then
      if ha : (z.val.1 : Mat K 2) 0 0 ≠ 0 then
        let P := Classical.choice (pres1_exists hB h.1 h.2 z ha)
        eval (coord1 z.val) (splitOp K p hp (P.A * P.B ^ (p - 1))) /
          eval (coord1 z.val) P.B
      else
        have hc : (z.val.1 : Mat K 2) 1 0 ≠ 0 :=
          (sl2_first_col_ne_zero z.val.1).resolve_left ha
        let P := Classical.choice (pres2_exists hB h.1 h.2 z hc)
        eval (coord2 z.val) (splitOp K p hp (P.A * P.B ^ (p - 1))) /
          eval (coord2 z.val) P.B
    else 0

private lemma sigmaOp_eq_pres1 (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f)
    (z : U) (ha : (z.val.1 : Mat K 2) 0 0 ≠ 0) (P : Pres1 U f (coord1 z.val)) :
    sigmaOp K p hp B hB U f z =
      eval (coord1 z.val) (splitOp K p hp (P.A * P.B ^ (p - 1))) /
        eval (coord1 z.val) P.B := by
  dsimp only [sigmaOp]
  rw [dif_pos ⟨hU, hf⟩, dif_pos ha]
  exact pres1_indep K p hp _ P

private lemma sigmaOp_eq_pres2 (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f)
    (z : U) (hc : (z.val.1 : Mat K 2) 1 0 ≠ 0) (P : Pres2 U f (coord2 z.val)) :
    sigmaOp K p hp B hB U f z =
      eval (coord2 z.val) (splitOp K p hp (P.A * P.B ^ (p - 1))) /
        eval (coord2 z.val) P.B := by
  dsimp only [sigmaOp]
  rw [dif_pos ⟨hU, hf⟩]
  by_cases ha : (z.val.1 : Mat K 2) 0 0 ≠ 0
  · rw [dif_pos ha]
    exact pres_overlap K p hp hB hf z ha hc _ P
  · rw [dif_neg ha]
    exact pres2_indep K p hp _ P

private def pres1_at_other {U : Set (Pair K 2)} {f : U → K} {pt₁ pt₂ : Fin 2 → K}
    (P : Pres1 U f pt₁) (hB₂ : eval pt₂ P.B ≠ 0) (hD₂ : eval pt₂ P.D ≠ 0) :
    Pres1 U f pt₂ :=
  ⟨P.A, P.B, P.D, hB₂, hD₂, P.hD_mem, P.h_eq⟩

private def pres2_at_other {U : Set (Pair K 2)} {f : U → K} {pt₁ pt₂ : Fin 2 → K}
    (P : Pres2 U f pt₁) (hB₂ : eval pt₂ P.B ≠ 0) (hD₂ : eval pt₂ P.D ≠ 0) :
    Pres2 U f pt₂ :=
  ⟨P.A, P.B, P.D, hB₂, hD₂, P.hD_mem, P.h_eq⟩

private lemma sigmaOp_sectionOn (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f) :
    SectionOn B U (sigmaOp K p hp B hB U f) := by
  constructor
  · intro x y hxy
    rcases sl2_first_col_ne_zero x.val.1 with ha | hc
    · obtain ⟨hy_a, hcoord⟩ := sameTangent_coord1_eq B hB hxy ha
      obtain ⟨P⟩ := pres1_exists hB hU hf x ha
      let Py : Pres1 U f (coord1 y.val) :=
        pres1_at_other P (by rw [hcoord]; exact P.hB_pt) (by rw [hcoord]; exact P.hD_pt)
      rw [sigmaOp_eq_pres1 K p hp hB hU hf x ha P,
        sigmaOp_eq_pres1 K p hp hB hU hf y hy_a Py]
      simp only [Py, pres1_at_other, hcoord]
    · obtain ⟨hy_c, hcoord⟩ := sameTangent_coord2_eq B hB hxy hc
      obtain ⟨P⟩ := pres2_exists hB hU hf x hc
      let Py : Pres2 U f (coord2 y.val) :=
        pres2_at_other P (by rw [hcoord]; exact P.hB_pt) (by rw [hcoord]; exact P.hD_pt)
      rw [sigmaOp_eq_pres2 K p hp hB hU hf x hc P,
        sigmaOp_eq_pres2 K p hp hB hU hf y hy_c Py]
      simp only [Py, pres2_at_other, hcoord]
  · intro z
    rcases sl2_first_col_ne_zero z.val.1 with ha | hc
    · obtain ⟨P⟩ := pres1_exists hB hU hf z ha
      let Q : P2 K := splitOp K p hp (P.A * P.B ^ (p - 1))
      let N : ℕ := max (2 * Q.totalDegree) (2 * P.B.totalDegree)
      let M : ℕ := 2 * P.D.totalDegree
      let a_out : CoordPoly K 2 :=
        MvPolynomial.X (Sum.inl (0, 0)) * lift1 M P.D * lift1 N Q
      let b_out : CoordPoly K 2 :=
        MvPolynomial.X (Sum.inl (0, 0)) * lift1 M P.D * lift1 N P.B
      refine ⟨a_out, b_out, ?_, ?_⟩
      · simp only [b_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
        rw [show eval (Sum.elim (entries z.val.1) fun ij => z.val.2 ij.1 ij.2) (lift1 M P.D) =
              atPair (lift1 M P.D) z.val from rfl,
            show eval (Sum.elim (entries z.val.1) fun ij => z.val.2 ij.1 ij.2) (lift1 N P.B) =
              atPair (lift1 N P.B) z.val from rfl,
            atPair_lift1 M P.D le_rfl z.val ha,
            atPair_lift1 N P.B (le_max_right _ _) z.val ha]
        exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (pow_ne_zero M ha) P.hD_pt))
          (mul_ne_zero (pow_ne_zero N ha) P.hB_pt)
      · intro y hb_y
        have hba : (y.val.1 : Mat K 2) 0 0 ≠ 0 := by
          intro h0
          apply hb_y
          simp [b_out, atPair, entries, h0]
        have hb_exp : atPair b_out y.val =
            (y.val.1 : Mat K 2) 0 0 *
              (((y.val.1 : Mat K 2) 0 0) ^ M * eval (coord1 y.val) P.D) *
              (((y.val.1 : Mat K 2) 0 0) ^ N * eval (coord1 y.val) P.B) := by
          simp only [b_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
          rw [show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift1 M P.D) =
                atPair (lift1 M P.D) y.val from rfl,
              show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift1 N P.B) =
                atPair (lift1 N P.B) y.val from rfl,
              atPair_lift1 M P.D le_rfl y.val hba,
              atPair_lift1 N P.B (le_max_right _ _) y.val hba]
        have ha_exp : atPair a_out y.val =
            (y.val.1 : Mat K 2) 0 0 *
              (((y.val.1 : Mat K 2) 0 0) ^ M * eval (coord1 y.val) P.D) *
              (((y.val.1 : Mat K 2) 0 0) ^ N * eval (coord1 y.val) Q) := by
          simp only [a_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
          rw [show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift1 M P.D) =
                atPair (lift1 M P.D) y.val from rfl,
              show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift1 N Q) =
                atPair (lift1 N Q) y.val from rfl,
              atPair_lift1 M P.D le_rfl y.val hba,
              atPair_lift1 N Q (le_max_left _ _) y.val hba]
        rw [hb_exp] at hb_y
        have hDy : eval (coord1 y.val) P.D ≠ 0 := by
          intro h0; apply hb_y; simp [h0]
        have hBy : eval (coord1 y.val) P.B ≠ 0 := by
          intro h0; apply hb_y; simp [h0]
        let Py : Pres1 U f (coord1 y.val) := pres1_at_other P hBy hDy
        rw [sigmaOp_eq_pres1 K p hp hB hU hf y hba Py, hb_exp, ha_exp]
        change (eval (coord1 y.val) Q / eval (coord1 y.val) P.B) * _ = _
        field_simp [hBy]
    · obtain ⟨P⟩ := pres2_exists hB hU hf z hc
      let Q : P2 K := splitOp K p hp (P.A * P.B ^ (p - 1))
      let N : ℕ := max (2 * Q.totalDegree) (2 * P.B.totalDegree)
      let M : ℕ := 2 * P.D.totalDegree
      let a_out : CoordPoly K 2 :=
        MvPolynomial.X (Sum.inl (1, 0)) * lift2 M P.D * lift2 N Q
      let b_out : CoordPoly K 2 :=
        MvPolynomial.X (Sum.inl (1, 0)) * lift2 M P.D * lift2 N P.B
      refine ⟨a_out, b_out, ?_, ?_⟩
      · simp only [b_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
        rw [show eval (Sum.elim (entries z.val.1) fun ij => z.val.2 ij.1 ij.2) (lift2 M P.D) =
              atPair (lift2 M P.D) z.val from rfl,
            show eval (Sum.elim (entries z.val.1) fun ij => z.val.2 ij.1 ij.2) (lift2 N P.B) =
              atPair (lift2 N P.B) z.val from rfl,
            atPair_lift2 M P.D le_rfl z.val hc,
            atPair_lift2 N P.B (le_max_right _ _) z.val hc]
        exact mul_ne_zero (mul_ne_zero hc (mul_ne_zero (pow_ne_zero M hc) P.hD_pt))
          (mul_ne_zero (pow_ne_zero N hc) P.hB_pt)
      · intro y hb_y
        have hbc : (y.val.1 : Mat K 2) 1 0 ≠ 0 := by
          intro h0
          apply hb_y
          simp [b_out, atPair, entries, h0]
        have hb_exp : atPair b_out y.val =
            (y.val.1 : Mat K 2) 1 0 *
              (((y.val.1 : Mat K 2) 1 0) ^ M * eval (coord2 y.val) P.D) *
              (((y.val.1 : Mat K 2) 1 0) ^ N * eval (coord2 y.val) P.B) := by
          simp only [b_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
          rw [show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift2 M P.D) =
                atPair (lift2 M P.D) y.val from rfl,
              show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift2 N P.B) =
                atPair (lift2 N P.B) y.val from rfl,
              atPair_lift2 M P.D le_rfl y.val hbc,
              atPair_lift2 N P.B (le_max_right _ _) y.val hbc]
        have ha_exp : atPair a_out y.val =
            (y.val.1 : Mat K 2) 1 0 *
              (((y.val.1 : Mat K 2) 1 0) ^ M * eval (coord2 y.val) P.D) *
              (((y.val.1 : Mat K 2) 1 0) ^ N * eval (coord2 y.val) Q) := by
          simp only [a_out, atPair, map_mul, eval_X, Sum.elim_inl, entries]
          rw [show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift2 M P.D) =
                atPair (lift2 M P.D) y.val from rfl,
              show eval (Sum.elim (entries y.val.1) fun ij => y.val.2 ij.1 ij.2) (lift2 N Q) =
                atPair (lift2 N Q) y.val from rfl,
              atPair_lift2 M P.D le_rfl y.val hbc,
              atPair_lift2 N Q (le_max_left _ _) y.val hbc]
        rw [hb_exp] at hb_y
        have hDy : eval (coord2 y.val) P.D ≠ 0 := by
          intro h0; apply hb_y; simp [h0]
        have hBy : eval (coord2 y.val) P.B ≠ 0 := by
          intro h0; apply hb_y; simp [h0]
        let Py : Pres2 U f (coord2 y.val) := pres2_at_other P hBy hDy
        rw [sigmaOp_eq_pres2 K p hp hB hU hf y hbc Py, hb_exp, ha_exp]
        change (eval (coord2 y.val) Q / eval (coord2 y.val) P.B) * _ = _
        field_simp [hBy]

private lemma sectionOn_add {B : Subgroup (SL K 2)} {U : Set (Pair K 2)}
    {f g : U → K} (hf : SectionOn B U f) (hg : SectionOn B U g) :
    SectionOn B U (f + g) := by
  refine ⟨fun x y hxy => by simp [hf.1 x y hxy, hg.1 x y hxy], fun x => ?_⟩
  obtain ⟨af, bf, hbf, hfeq⟩ := hf.2 x
  obtain ⟨ag, bg, hbg, hgeq⟩ := hg.2 x
  have hmul : ∀ (p q : CoordPoly K 2) (z : Pair K 2),
      atPair (p * q) z = atPair p z * atPair q z := fun _ _ _ => map_mul _ _ _
  have hadd : ∀ (p q : CoordPoly K 2) (z : Pair K 2),
      atPair (p + q) z = atPair p z + atPair q z := fun _ _ _ => map_add _ _ _
  refine ⟨af * bg + ag * bf, bf * bg, by rw [hmul]; exact mul_ne_zero hbf hbg, fun y hy => ?_⟩
  rw [hmul, ne_eq, mul_eq_zero, not_or] at hy
  have h1 := hfeq y hy.1
  have h2 := hgeq y hy.2
  rw [hmul, hadd, hmul, hmul]
  simp only [Pi.add_apply]
  linear_combination h1 * atPair bg y.val + h2 * atPair bf y.val

private lemma sectionOn_mul {B : Subgroup (SL K 2)} {U : Set (Pair K 2)}
    {f g : U → K} (hf : SectionOn B U f) (hg : SectionOn B U g) :
    SectionOn B U (f * g) := by
  refine ⟨fun x y hxy => by simp [hf.1 x y hxy, hg.1 x y hxy], fun x => ?_⟩
  obtain ⟨af, bf, hbf, hfeq⟩ := hf.2 x
  obtain ⟨ag, bg, hbg, hgeq⟩ := hg.2 x
  have hmul : ∀ (p q : CoordPoly K 2) (z : Pair K 2),
      atPair (p * q) z = atPair p z * atPair q z := fun _ _ _ => map_mul _ _ _
  refine ⟨af * ag, bf * bg, by rw [hmul]; exact mul_ne_zero hbf hbg, fun y hy => ?_⟩
  rw [hmul, ne_eq, mul_eq_zero, not_or] at hy
  have h1 := hfeq y hy.1
  have h2 := hgeq y hy.2
  rw [hmul, hmul]
  simp only [Pi.mul_apply]
  calc
    f y * g y * (atPair bf y.val * atPair bg y.val)
        = (f y * atPair bf y.val) * (g y * atPair bg y.val) := by ring
    _ = atPair af y.val * atPair ag y.val := by rw [h1, h2]

private lemma sectionOn_one {B : Subgroup (SL K 2)} {U : Set (Pair K 2)} :
    SectionOn B U (1 : U → K) := by
  refine ⟨fun _ _ _ => rfl, fun _ => ⟨1, 1, by simp [atPair], fun _ _ => by simp [atPair]⟩⟩

private lemma sectionOn_pow {B : Subgroup (SL K 2)} {U : Set (Pair K 2)}
    {f : U → K} (hf : SectionOn B U f) (k : ℕ) :
    SectionOn B U (f ^ k) := by
  induction k with
  | zero => simpa using sectionOn_one
  | succ k ih => simpa [pow_succ] using sectionOn_mul ih hf

private lemma sectionOn_comp_inclusion {B : Subgroup (SL K 2)} {U V : Set (Pair K 2)}
    (i : V ⊆ U) {f : U → K} (hf : SectionOn B U f) :
    SectionOn B V (f ∘ Set.inclusion i) := by
  refine ⟨fun x y hxy => hf.1 ⟨x.val, i x.prop⟩ ⟨y.val, i y.prop⟩ hxy, fun x => ?_⟩
  obtain ⟨a, b, hb, heq⟩ := hf.2 ⟨x.val, i x.prop⟩
  exact ⟨a, b, hb, fun y hy => heq ⟨y.val, i y.prop⟩ hy⟩

private lemma split_add_frac (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {A₁ B₁ A₂ B₂ : P2 K} {pt : Fin 2 → K}
    (hB₁ : eval pt B₁ ≠ 0) (hB₂ : eval pt B₂ ≠ 0) :
    eval pt (splitOp K p hp ((A₁ * B₂ + A₂ * B₁) * (B₁ * B₂) ^ (p - 1))) /
        eval pt (B₁ * B₂) =
      eval pt (splitOp K p hp (A₁ * B₁ ^ (p - 1))) / eval pt B₁ +
        eval pt (splitOp K p hp (A₂ * B₂ ^ (p - 1))) / eval pt B₂ := by
  have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.one_le
  have halg : (A₁ * B₂ + A₂ * B₁) * (B₁ * B₂) ^ (p - 1) =
      B₂ ^ p * (A₁ * B₁ ^ (p - 1)) + B₁ ^ p * (A₂ * B₂ ^ (p - 1)) := by
    have hB₁p : B₁ ^ p = B₁ * B₁ ^ (p - 1) := by
      conv_lhs => rw [← hp1, pow_add, pow_one]
    have hB₂p : B₂ ^ p = B₂ * B₂ ^ (p - 1) := by
      conv_lhs => rw [← hp1, pow_add, pow_one]
    rw [mul_pow, hB₁p, hB₂p]
    ring
  rw [halg, splitOp_add, splitOp_pow_mul, splitOp_pow_mul, map_add, map_mul, map_mul, map_mul]
  field_simp [hB₁, hB₂]

private lemma split_pow_mul_frac (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {A₁ B₁ A₂ B₂ : P2 K} {pt : Fin 2 → K}
    (hB₁ : eval pt B₁ ≠ 0) (hB₂ : eval pt B₂ ≠ 0) :
    eval pt (splitOp K p hp ((A₁ ^ p * A₂) * (B₁ ^ p * B₂) ^ (p - 1))) /
        eval pt (B₁ ^ p * B₂) =
      (eval pt A₁ / eval pt B₁) *
        (eval pt (splitOp K p hp (A₂ * B₂ ^ (p - 1))) / eval pt B₂) := by
  have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.one_le
  have halg : (A₁ ^ p * A₂) * (B₁ ^ p * B₂) ^ (p - 1) =
      (A₁ * B₁ ^ (p - 1)) ^ p * (A₂ * B₂ ^ (p - 1)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p (p - 1)]
    ring
  rw [halg, splitOp_pow_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
  have hB₁p : (eval pt B₁) ^ p = eval pt B₁ * (eval pt B₁) ^ (p - 1) := by
    conv_lhs => rw [← hp1, pow_add, pow_one]
  rw [hB₁p]
  field_simp [hB₁, hB₂, pow_ne_zero (p - 1) hB₁]

private lemma sigmaOp_add (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f g : U → K}
    (hf : SectionOn B U f) (hg : SectionOn B U g) :
    sigmaOp K p hp B hB U (f + g) = sigmaOp K p hp B hB U f + sigmaOp K p hp B hB U g := by
  funext z
  simp only [Pi.add_apply]
  rcases sl2_first_col_ne_zero z.val.1 with ha | hc
  · obtain ⟨Pf⟩ := pres1_exists hB hU hf z ha
    obtain ⟨Pg⟩ := pres1_exists hB hU hg z ha
    let Pfg : Pres1 U (f + g) (coord1 z.val) :=
      ⟨Pf.A * Pg.B + Pg.A * Pf.B, Pf.B * Pg.B, Pf.D * Pg.D,
        by simp [Pf.hB_pt, Pg.hB_pt], by simp [Pf.hD_pt, Pg.hD_pt],
        fun x y hD => Pf.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => by
          simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hBxy
          have h1 := Pf.h_eq x y hmem hBxy.1
          have h2 := Pg.h_eq x y hmem hBxy.2
          simp only [Pi.add_apply, map_add, map_mul]
          linear_combination h1 * eval ![x, y] Pg.B + h2 * eval ![x, y] Pf.B⟩
    rw [sigmaOp_eq_pres1 K p hp hB hU (sectionOn_add hf hg) z ha Pfg,
      sigmaOp_eq_pres1 K p hp hB hU hf z ha Pf,
      sigmaOp_eq_pres1 K p hp hB hU hg z ha Pg]
    exact split_add_frac K p hp Pf.hB_pt Pg.hB_pt
  · obtain ⟨Pf⟩ := pres2_exists hB hU hf z hc
    obtain ⟨Pg⟩ := pres2_exists hB hU hg z hc
    let Pfg : Pres2 U (f + g) (coord2 z.val) :=
      ⟨Pf.A * Pg.B + Pg.A * Pf.B, Pf.B * Pg.B, Pf.D * Pg.D,
        by simp [Pf.hB_pt, Pg.hB_pt], by simp [Pf.hD_pt, Pg.hD_pt],
        fun x y hD => Pf.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => by
          simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hBxy
          have h1 := Pf.h_eq x y hmem hBxy.1
          have h2 := Pg.h_eq x y hmem hBxy.2
          simp only [Pi.add_apply, map_add, map_mul]
          linear_combination h1 * eval ![x, y] Pg.B + h2 * eval ![x, y] Pf.B⟩
    rw [sigmaOp_eq_pres2 K p hp hB hU (sectionOn_add hf hg) z hc Pfg,
      sigmaOp_eq_pres2 K p hp hB hU hf z hc Pf,
      sigmaOp_eq_pres2 K p hp hB hU hg z hc Pg]
    exact split_add_frac K p hp Pf.hB_pt Pg.hB_pt

private lemma sigmaOp_pow_mul (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f g : U → K}
    (hf : SectionOn B U f) (hg : SectionOn B U g) :
    sigmaOp K p hp B hB U (f ^ p * g) = f * sigmaOp K p hp B hB U g := by
  funext z
  simp only [Pi.mul_apply]
  rcases sl2_first_col_ne_zero z.val.1 with ha | hc
  · obtain ⟨Pf⟩ := pres1_exists hB hU hf z ha
    obtain ⟨Pg⟩ := pres1_exists hB hU hg z ha
    let Pfg : Pres1 U (f ^ p * g) (coord1 z.val) :=
      ⟨Pf.A ^ p * Pg.A, Pf.B ^ p * Pg.B, Pf.D * Pg.D,
        by simp [pow_ne_zero p Pf.hB_pt, Pg.hB_pt], by simp [Pf.hD_pt, Pg.hD_pt],
        fun x y hD => Pf.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => by
          simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or] at hBxy
          have hB1 : eval ![x, y] Pf.B ≠ 0 := fun h0 => hBxy.1 (by simp [h0, hp.ne_zero])
          have h1 := Pf.h_eq x y hmem hB1
          have h2 := Pg.h_eq x y hmem hBxy.2
          simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
          calc
            f ⟨s1 x y, hmem⟩ ^ p * g ⟨s1 x y, hmem⟩ *
                (eval ![x, y] Pf.B ^ p * eval ![x, y] Pg.B)
                = (f ⟨s1 x y, hmem⟩ * eval ![x, y] Pf.B) ^ p *
                    (g ⟨s1 x y, hmem⟩ * eval ![x, y] Pg.B) := by
                  rw [mul_pow]; ring
            _ = eval ![x, y] Pf.A ^ p * eval ![x, y] Pg.A := by rw [h1, h2]⟩
    rw [sigmaOp_eq_pres1 K p hp hB hU (sectionOn_mul (sectionOn_pow hf p) hg) z ha Pfg,
      sigmaOp_eq_pres1 K p hp hB hU hg z ha Pg,
      split_pow_mul_frac K p hp Pf.hB_pt Pg.hB_pt]
    congr 1
    have hpt : ![coord1 z.val 0, coord1 z.val 1] = coord1 z.val := by ext i; fin_cases i <;> rfl
    have hmem : s1 (coord1 z.val 0) (coord1 z.val 1) ∈ U :=
      Pf.hD_mem _ _ (by rw [hpt]; exact Pf.hD_pt)
    have hfz : f z = f ⟨s1 (coord1 z.val 0) (coord1 z.val 1), hmem⟩ :=
      hf.1 z ⟨_, hmem⟩ (sameTangent_chart1 B hB z.val (hU z.val z.prop).2.1 ha)
    have hfeq := Pf.h_eq _ _ hmem (by rw [hpt]; exact Pf.hB_pt)
    rw [hpt] at hfeq
    rw [hfz, div_eq_iff Pf.hB_pt]
    exact hfeq.symm
  · obtain ⟨Pf⟩ := pres2_exists hB hU hf z hc
    obtain ⟨Pg⟩ := pres2_exists hB hU hg z hc
    let Pfg : Pres2 U (f ^ p * g) (coord2 z.val) :=
      ⟨Pf.A ^ p * Pg.A, Pf.B ^ p * Pg.B, Pf.D * Pg.D,
        by simp [pow_ne_zero p Pf.hB_pt, Pg.hB_pt], by simp [Pf.hD_pt, Pg.hD_pt],
        fun x y hD => Pf.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => by
          simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or] at hBxy
          have hB1 : eval ![x, y] Pf.B ≠ 0 := fun h0 => hBxy.1 (by simp [h0, hp.ne_zero])
          have h1 := Pf.h_eq x y hmem hB1
          have h2 := Pg.h_eq x y hmem hBxy.2
          simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
          calc
            f ⟨s2 x y, hmem⟩ ^ p * g ⟨s2 x y, hmem⟩ *
                (eval ![x, y] Pf.B ^ p * eval ![x, y] Pg.B)
                = (f ⟨s2 x y, hmem⟩ * eval ![x, y] Pf.B) ^ p *
                    (g ⟨s2 x y, hmem⟩ * eval ![x, y] Pg.B) := by
                  rw [mul_pow]; ring
            _ = eval ![x, y] Pf.A ^ p * eval ![x, y] Pg.A := by rw [h1, h2]⟩
    rw [sigmaOp_eq_pres2 K p hp hB hU (sectionOn_mul (sectionOn_pow hf p) hg) z hc Pfg,
      sigmaOp_eq_pres2 K p hp hB hU hg z hc Pg,
      split_pow_mul_frac K p hp Pf.hB_pt Pg.hB_pt]
    congr 1
    have hpt : ![coord2 z.val 0, coord2 z.val 1] = coord2 z.val := by ext i; fin_cases i <;> rfl
    have hmem : s2 (coord2 z.val 0) (coord2 z.val 1) ∈ U :=
      Pf.hD_mem _ _ (by rw [hpt]; exact Pf.hD_pt)
    have hfz : f z = f ⟨s2 (coord2 z.val 0) (coord2 z.val 1), hmem⟩ :=
      hf.1 z ⟨_, hmem⟩ (sameTangent_chart2 B hB z.val (hU z.val z.prop).2.1 hc)
    have hfeq := Pf.h_eq _ _ hmem (by rw [hpt]; exact Pf.hB_pt)
    rw [hpt] at hfeq
    rw [hfz, div_eq_iff Pf.hB_pt]
    exact hfeq.symm

private lemma sigmaOp_one (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) :
    sigmaOp K p hp B hB U 1 = 1 := by
  funext z
  rcases sl2_first_col_ne_zero z.val.1 with ha | hc
  · obtain ⟨P0⟩ := pres1_exists hB hU sectionOn_one z ha
    let P1 : Pres1 U 1 (coord1 z.val) :=
      ⟨1, 1, P0.D, by simp, P0.hD_pt, P0.hD_mem, fun _ _ _ _ => by simp⟩
    rw [sigmaOp_eq_pres1 K p hp hB hU sectionOn_one z ha P1]
    simp [P1, splitOp_one]
  · obtain ⟨P0⟩ := pres2_exists hB hU sectionOn_one z hc
    let P1 : Pres2 U 1 (coord2 z.val) :=
      ⟨1, 1, P0.D, by simp, P0.hD_pt, P0.hD_mem, fun _ _ _ _ => by simp⟩
    rw [sigmaOp_eq_pres2 K p hp hB hU sectionOn_one z hc P1]
    simp [P1, splitOp_one]

private lemma sigmaOp_pow (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) {f : U → K} (hf : SectionOn B U f) :
    sigmaOp K p hp B hB U (f ^ p) = f := by
  have h := sigmaOp_pow_mul K p hp hB hU hf sectionOn_one
  rw [mul_one, sigmaOp_one K p hp hB hU, mul_one] at h
  exact h

private lemma sigmaOp_restrict (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p] (hp : p.Prime)
    {B : Subgroup (SL K 2)} (hB : ∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0)
    {U V : Set (Pair K 2)} (hU : TangentOpen ⊤ B U) (hV : TangentOpen ⊤ B V)
    (i : V ⊆ U) {f : U → K} (hf : SectionOn B U f) :
    sigmaOp K p hp B hB V (f ∘ Set.inclusion i) =
      (sigmaOp K p hp B hB U f) ∘ Set.inclusion i := by
  funext z
  simp only [Function.comp_apply, Set.inclusion]
  rcases sl2_first_col_ne_zero z.val.1 with ha | hc
  · obtain ⟨PU⟩ := pres1_exists hB hU hf ⟨z.val, i z.prop⟩ ha
    obtain ⟨PV⟩ := pres1_exists hB hV (sectionOn_comp_inclusion i hf) z ha
    let P_U_joint : Pres1 U f (coord1 z.val) :=
      ⟨PU.A, PU.B, PU.D * PV.D, PU.hB_pt, by simp [PU.hD_pt, PV.hD_pt],
        fun x y hD => PU.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)), PU.h_eq⟩
    let P_V_joint : Pres1 V (f ∘ Set.inclusion i) (coord1 z.val) :=
      ⟨PU.A, PU.B, PU.D * PV.D, PU.hB_pt, by simp [PU.hD_pt, PV.hD_pt],
        fun x y hD => PV.hD_mem x y (right_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => PU.h_eq x y (i hmem) hBxy⟩
    rw [sigmaOp_eq_pres1 K p hp hB hV (sectionOn_comp_inclusion i hf) z ha P_V_joint,
      sigmaOp_eq_pres1 K p hp hB hU hf ⟨z.val, i z.prop⟩ ha P_U_joint]
  · obtain ⟨PU⟩ := pres2_exists hB hU hf ⟨z.val, i z.prop⟩ hc
    obtain ⟨PV⟩ := pres2_exists hB hV (sectionOn_comp_inclusion i hf) z hc
    let P_U_joint : Pres2 U f (coord2 z.val) :=
      ⟨PU.A, PU.B, PU.D * PV.D, PU.hB_pt, by simp [PU.hD_pt, PV.hD_pt],
        fun x y hD => PU.hD_mem x y (left_ne_zero_of_mul (by simpa using hD)), PU.h_eq⟩
    let P_V_joint : Pres2 V (f ∘ Set.inclusion i) (coord2 z.val) :=
      ⟨PU.A, PU.B, PU.D * PV.D, PU.hB_pt, by simp [PU.hD_pt, PV.hD_pt],
        fun x y hD => PV.hD_mem x y (right_ne_zero_of_mul (by simpa using hD)),
        fun x y hmem hBxy => PU.h_eq x y (i hmem) hBxy⟩
    rw [sigmaOp_eq_pres2 K p hp hB hV (sectionOn_comp_inclusion i hf) z hc P_V_joint,
      sigmaOp_eq_pres2 K p hp hB hU hf ⟨z.val, i z.prop⟩ hc P_U_joint]

end Aux

end OMA.P_mo_37632_R1_H1

theorem OMA.solution : OMA.R_mo_37632_R1.H1 := by
  intro K _ _ p _ hp B hB
  refine ⟨OMA.P_mo_37632_R1_H1.sigmaOp K p hp B hB, fun U hU f hf => ?_⟩
  refine ⟨OMA.P_mo_37632_R1_H1.sigmaOp_sectionOn K p hp hB hU hf,
    OMA.P_mo_37632_R1_H1.sigmaOp_pow K p hp hB hU hf, ?_, ?_⟩
  · intro g hg
    exact ⟨OMA.P_mo_37632_R1_H1.sigmaOp_add K p hp hB hU hf hg,
      OMA.P_mo_37632_R1_H1.sigmaOp_pow_mul K p hp hB hU hf hg⟩
  · intro V hV i
    exact OMA.P_mo_37632_R1_H1.sigmaOp_restrict K p hp hB hU hV i hf
