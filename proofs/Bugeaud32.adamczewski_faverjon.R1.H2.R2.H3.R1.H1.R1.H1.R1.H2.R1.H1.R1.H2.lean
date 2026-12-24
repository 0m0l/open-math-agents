import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Polynomial Filter
open scoped BigOperators Topology Kronecker

private def Idx (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => Idx n d × (Unit ⊕ Fin n)

private instance instFintypeIdx (n : ℕ) : ∀ d, Fintype (Idx n d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => @instFintypeProd (Idx n d) (Unit ⊕ Fin n) (instFintypeIdx n d) inferInstance

private instance instDecidableEqIdx (n : ℕ) : ∀ d, DecidableEq (Idx n d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 => @instDecidableEqProd (Idx n d) (Unit ⊕ Fin n) (instDecidableEqIdx n d) inferInstance

private def augCoeff {n : ℕ} (c : Fin n → ℕ → ℕ) : Unit ⊕ Fin n → ℕ → ℕ
  | .inl (), 0 => 1
  | .inl (), _ + 1 => 0
  | .inr t, l => c t l

private noncomputable def varPoly {n : ℕ} : Unit ⊕ Fin n → MvPolynomial (Fin n) ℤ
  | .inl () => 1
  | .inr t => MvPolynomial.X t

private noncomputable def monoPow {n : ℕ} : ∀ d : ℕ, Idx n d → MvPolynomial (Fin n) ℤ
  | 0, () => 1
  | d + 1, (w, s) => monoPow d w * varPoly s

private def coeffPow {n : ℕ} (c : Fin n → ℕ → ℕ) : ∀ d : ℕ, Idx n d → ℕ → ℕ
  | 0, (), 0 => 1
  | 0, (), _ + 1 => 0
  | d + 1, (w, s), l => ∑ k ∈ Finset.range (l + 1), coeffPow c d w k * augCoeff c s (l - k)

private noncomputable def matPow {n : ℕ} (A' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (Polynomial ℚ)) :
    ∀ d : ℕ, Matrix (Idx n d) (Idx n d) (Polynomial ℚ)
  | 0 => 1
  | d + 1 => matPow A' d ⊗ₖ A'

private lemma summable_norm_poly_pow {a : ℕ → ℕ} {B d : ℕ}
    (hbd : ∀ l, a l ≤ B * (l + 1) ^ d) {z : ℝ} (hz : |z| < 1) :
    Summable (fun l : ℕ => ‖(a l : ℝ) * z ^ l‖) := by
  let r : ℝ := (1 + |z|) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz_le_r : |z| ≤ r := by dsimp [r]; linarith
  have hbase : Summable (fun m : ℕ => (m : ℝ) ^ d * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  have hshift : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ d * r ^ (l + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
    (hshift.mul_left ((B : ℝ) * r⁻¹))
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  have h1 : (a l : ℝ) ≤ (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hbd l
  have h2 : |z| ^ l ≤ r ^ l := pow_le_pow_left₀ (abs_nonneg z) hz_le_r l
  calc (a l : ℝ) * |z| ^ l
      ≤ ((B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) * r ^ l :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg z) l) (by positivity)
    _ = ((B : ℝ) * r⁻¹) * (((l + 1 : ℕ) : ℝ) ^ d * r ^ (l + 1)) := by
        rw [pow_succ]
        field_simp [hr_pos.ne']

private lemma exists_idx_of_monomial {n : ℕ} :
    ∀ (d : ℕ) (e : Fin n →₀ ℕ), (e.sum fun _ k => k) ≤ d →
      ∃ w : Idx n d, monoPow d w = MvPolynomial.monomial e 1
  | 0, e, he => by
    have he0 : e = 0 := by
      ext t
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      have hsum0 : (e.sum fun _ k => k) = 0 := Nat.eq_zero_of_le_zero he
      by_contra hne
      have hmem : t ∈ e.support := Finsupp.mem_support_iff.mpr hne
      have hle : e t ≤ ∑ x ∈ e.support, e x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      change e t ≤ e.sum fun _ k => k at hle
      omega
    subst he0
    exact ⟨(), rfl⟩
  | d + 1, e, he => by
    classical
    by_cases h0 : e = 0
    · subst h0
      obtain ⟨w, hw⟩ := exists_idx_of_monomial d 0 (by simp)
      refine ⟨(w, .inl ()), ?_⟩
      change monoPow d w * 1 = MvPolynomial.monomial 0 1
      rw [mul_one, hw]
    · have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
      obtain ⟨t, ht⟩ := hne
      have het : 1 ≤ e t := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
      let e' : Fin n →₀ ℕ := e - Finsupp.single t 1
      have he_eq : e' + Finsupp.single t 1 = e := by
        ext u
        by_cases hut : u = t
        · subst hut; simp [e']; omega
        · simp [e', hut]
      have hsum_eq : (e'.sum fun _ k => k) + 1 = (e.sum fun _ k => k) := by
        rw [← he_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      obtain ⟨w', hw'⟩ := exists_idx_of_monomial d e' (by omega)
      refine ⟨(w', .inr t), ?_⟩
      change monoPow d w' * MvPolynomial.X t = MvPolynomial.monomial e 1
      rw [hw', MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, he_eq]

theorem OMA.solution :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro q hq n B' β c Q A hβ0 hβ1 hbd hmah hreg m P
  let A' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (Polynomial ℚ) :=
    Matrix.fromBlocks (Matrix.diagonal fun _ : Unit => Q) 0 0 A
  have hA'_det : A'.det = Q * A.det := by
    dsimp [A']
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
    simp
  have haug_bd : ∀ (s : Unit ⊕ Fin n) (l : ℕ), augCoeff c s l ≤ B' + 1 := by
    rintro (_ | t) (_ | l) <;> simp [augCoeff]
    · exact (hbd t 0).trans (Nat.le_succ _)
    · exact (hbd t (l + 1)).trans (Nat.le_succ _)
  have haug_inl : ∀ z : ℝ, (∑' l : ℕ, (augCoeff c (.inl ()) l : ℝ) * z ^ l) = 1 := by
    intro z
    rw [tsum_eq_single 0]
    · simp [augCoeff]
    · intro l hl
      cases l with
      | zero => exact (hl rfl).elim
      | succ _ => simp [augCoeff]
  have hzq_lt : ∀ {z : ℝ}, |z| < 1 → |z ^ q| < 1 := by
    intro z hz
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg z) hz (by omega)
  have haug_mah : ∀ (s : Unit ⊕ Fin n) (z : ℝ), |z| < 1 →
      (Polynomial.aeval z Q) * (∑' l : ℕ, (augCoeff c s l : ℝ) * z ^ l) =
        ∑ u : Unit ⊕ Fin n, (Polynomial.aeval z (A' s u)) *
          (∑' l : ℕ, (augCoeff c u l : ℝ) * (z ^ q) ^ l) := by
    intro s z hz
    cases s with
    | inl u0 =>
      cases u0
      rw [haug_inl z, mul_one, Fintype.sum_sum_type]
      simp [A', Matrix.fromBlocks, haug_inl (z ^ q)]
    | inr t =>
      rw [Fintype.sum_sum_type]
      simp [A', Matrix.fromBlocks, augCoeff, hmah t z hz]
  have hpow_bd : ∀ (d : ℕ) (w : Idx n d) (l : ℕ),
      coeffPow c d w l ≤ (B' + 1) ^ d * (l + 1) ^ d := by
    intro d
    induction d with
    | zero =>
      rintro ⟨⟩ (_ | l) <;> simp [coeffPow]
    | succ d ih =>
      rintro ⟨w, s⟩ l
      dsimp [coeffPow]
      calc ∑ k ∈ Finset.range (l + 1), coeffPow c d w k * augCoeff c s (l - k)
          ≤ ∑ _k ∈ Finset.range (l + 1), ((B' + 1) ^ d * (l + 1) ^ d) * (B' + 1) := by
            refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul ?_ (haug_bd s _)
            exact (ih w k).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by have := Finset.mem_range.mp hk; omega) d))
        _ = (B' + 1) ^ (d + 1) * (l + 1) ^ (d + 1) := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
            ring
  have hpow_eval : ∀ (d : ℕ) (w : Idx n d) (z : ℝ), |z| < 1 →
      MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * z ^ l) (monoPow d w) =
        ∑' l : ℕ, (coeffPow c d w l : ℝ) * z ^ l := by
    intro d
    induction d with
    | zero =>
      rintro ⟨⟩ z _
      dsimp [monoPow]
      rw [map_one, eq_comm, tsum_eq_single 0]
      · simp [coeffPow]
      · intro l hl
        cases l with
        | zero => exact (hl rfl).elim
        | succ _ => simp [coeffPow]
    | succ d ih =>
      rintro ⟨w, s⟩ z hz
      dsimp [monoPow]
      rw [map_mul, ih w z hz]
      have hvar : MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * z ^ l) (varPoly s) =
          ∑' l : ℕ, (augCoeff c s l : ℝ) * z ^ l := by
        cases s with
        | inl u0 => cases u0; simp [varPoly, haug_inl z]
        | inr t => simp [varPoly, augCoeff]
      rw [hvar]
      have hsum1 : Summable (fun l : ℕ => ‖(coeffPow c d w l : ℝ) * z ^ l‖) :=
        summable_norm_poly_pow (hpow_bd d w) hz
      have hsum2 : Summable (fun l : ℕ => ‖(augCoeff c s l : ℝ) * z ^ l‖) :=
        summable_norm_poly_pow (B := B' + 1) (d := 0) (fun l => by simpa using haug_bd s l) hz
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum1 hsum2]
      refine tsum_congr fun l => ?_
      dsimp [coeffPow]
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hzpow : z ^ k * z ^ (l - k) = z ^ l := by
        rw [← pow_add, Nat.add_sub_of_le hkl]
      push_cast
      calc ((coeffPow c d w k : ℝ) * z ^ k) * ((augCoeff c s (l - k) : ℝ) * z ^ (l - k))
          = (coeffPow c d w k : ℝ) * (augCoeff c s (l - k) : ℝ) * (z ^ k * z ^ (l - k)) := by ring
        _ = (coeffPow c d w k : ℝ) * (augCoeff c s (l - k) : ℝ) * z ^ l := by rw [hzpow]
  have hpow_mah : ∀ (d : ℕ) (w : Idx n d) (z : ℝ), |z| < 1 →
      (Polynomial.aeval z (Q ^ d)) * (∑' l : ℕ, (coeffPow c d w l : ℝ) * z ^ l) =
        ∑ w' : Idx n d, (Polynomial.aeval z (matPow A' d w w')) *
          (∑' l : ℕ, (coeffPow c d w' l : ℝ) * (z ^ q) ^ l) := by
    intro d
    induction d with
    | zero =>
      intro w z hz
      have hw : ∀ w' : Idx n 0, w' = w := by intro w'; cases w; cases w'; rfl
      have huniv : (Finset.univ : Finset (Idx n 0)) = {w} := by
        ext w'; simp [hw w']
      have hmat0 : matPow A' 0 w w = 1 := by cases w; rfl
      have hmono0 : monoPow 0 w = 1 := by cases w; rfl
      rw [pow_zero, map_one, one_mul, huniv, Finset.sum_singleton,
        hmat0, map_one, one_mul,
        ← hpow_eval 0 w z hz, ← hpow_eval 0 w (z ^ q) (hzq_lt hz),
        hmono0, map_one, map_one]
    | succ d ih =>
      rintro ⟨w, s⟩ z hz
      have hzq : |z ^ q| < 1 := hzq_lt hz
      rw [← hpow_eval (d + 1) (w, s) z hz]
      dsimp [monoPow]
      have hvar_z : MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * z ^ l) (varPoly s) =
          ∑' l : ℕ, (augCoeff c s l : ℝ) * z ^ l := by
        cases s with
        | inl u0 => cases u0; simp [varPoly, haug_inl z]
        | inr t => simp [varPoly, augCoeff]
      rw [pow_succ, map_mul, map_mul, hpow_eval d w z hz, hvar_z]
      calc ((Polynomial.aeval z (Q ^ d)) * (Polynomial.aeval z Q)) *
            ((∑' l : ℕ, (coeffPow c d w l : ℝ) * z ^ l) * (∑' l : ℕ, (augCoeff c s l : ℝ) * z ^ l))
          = ((Polynomial.aeval z (Q ^ d)) * (∑' l : ℕ, (coeffPow c d w l : ℝ) * z ^ l)) *
              ((Polynomial.aeval z Q) * (∑' l : ℕ, (augCoeff c s l : ℝ) * z ^ l)) := by ring
        _ = (∑ w' : Idx n d, (Polynomial.aeval z (matPow A' d w w')) *
              (∑' l : ℕ, (coeffPow c d w' l : ℝ) * (z ^ q) ^ l)) *
            (∑ s' : Unit ⊕ Fin n, (Polynomial.aeval z (A' s s')) *
              (∑' l : ℕ, (augCoeff c s' l : ℝ) * (z ^ q) ^ l)) := by
              rw [ih w z hz, haug_mah s z hz]
        _ = ∑ p : Idx n (d + 1), (Polynomial.aeval z (matPow A' (d + 1) (w, s) p)) *
              (∑' l : ℕ, (coeffPow c (d + 1) p l : ℝ) * (z ^ q) ^ l) := by
              change _ = ∑ p : Idx n d × (Unit ⊕ Fin n), _
              rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun s' _ => ?_
              have hvar_zq : MvPolynomial.aeval
                  (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * (z ^ q) ^ l) (varPoly s') =
                  ∑' l : ℕ, (augCoeff c s' l : ℝ) * (z ^ q) ^ l := by
                cases s' with
                | inl u0 => cases u0; simp [varPoly, haug_inl (z ^ q)]
                | inr t => simp [varPoly, augCoeff]
              have hmono_step : monoPow (d + 1) (w', s') = monoPow d w' * varPoly s' := rfl
              have hmat_step : matPow A' (d + 1) (w, s) (w', s') = matPow A' d w w' * A' s s' := rfl
              rw [← hpow_eval (d + 1) (w', s') (z ^ q) hzq, hmono_step, hmat_step,
                map_mul, map_mul, hpow_eval d w' (z ^ q) hzq, hvar_zq]
              exact mul_mul_mul_comm _ _ _ _
  have hpow_det : ∀ (d : ℕ) (l : ℕ),
      Polynomial.eval (β ^ (q ^ l)) (matPow A' d).det ≠ 0 := by
    intro d
    induction d with
    | zero =>
      intro l
      simp [matPow]
    | succ d ih =>
      intro l
      change Polynomial.eval (β ^ (q ^ l)) (matPow A' d ⊗ₖ A').det ≠ 0
      rw [Matrix.det_kronecker, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
        hA'_det, Polynomial.eval_mul]
      exact mul_ne_zero (pow_ne_zero _ (ih l))
        (pow_ne_zero _ (mul_ne_zero (hreg l).1 (hreg l).2))
  let d : ℕ := Finset.univ.sup fun k : Fin m => (P k).totalDegree
  let N : ℕ := Fintype.card (Idx n d)
  let eqv : Idx n d ≃ Fin N := Fintype.equivFin (Idx n d)
  have hw_ex : ∀ (k : Fin m), ∀ e ∈ (P k).support,
      ∃ w : Idx n d, monoPow d w = MvPolynomial.monomial e 1 := by
    intro k e he
    refine exists_idx_of_monomial d e ((MvPolynomial.le_totalDegree he).trans ?_)
    exact Finset.le_sup (f := fun i : Fin m => (P i).totalDegree) (Finset.mem_univ k)
  choose wOf hwOf using hw_ex
  let lam : Fin m → Fin N → ℤ := fun k j =>
    ∑ e ∈ (P k).support.attach.filter (fun e => eqv (wOf k e.1 e.2) = j),
      MvPolynomial.coeff e.1 (P k)
  let mono : Fin N → MvPolynomial (Fin n) ℤ := fun j => monoPow d (eqv.symm j)
  let a : Fin N → ℕ → ℕ := fun j l => coeffPow c d (eqv.symm j) l
  let D : Polynomial ℚ := Q ^ d
  let M : Matrix (Fin N) (Fin N) (Polynomial ℚ) := Matrix.reindex eqv eqv (matPow A' d)
  refine ⟨N, (B' + 1) ^ d, d, a, D, M, lam, ?_, ?_, ?_, ?_⟩
  · intro j l
    exact hpow_bd d (eqv.symm j) l
  · intro j z hz
    dsimp [D, a, M]
    rw [hpow_mah d (eqv.symm j) z hz]
    exact (eqv.symm.sum_comp (fun w' : Idx n d =>
      (Polynomial.aeval z (matPow A' d (eqv.symm j) w')) *
        (∑' l : ℕ, (coeffPow c d w' l : ℝ) * (z ^ q) ^ l))).symm
  · intro l
    refine ⟨?_, ?_⟩
    · dsimp [D]
      rw [Polynomial.eval_pow]
      exact pow_ne_zero d (hreg l).1
    · change Polynomial.eval (β ^ (q ^ l)) (Matrix.reindex eqv eqv (matPow A' d)).det ≠ 0
      rw [Matrix.det_reindex_self]
      exact hpow_det d l
  · intro k z hz
    have hPk : P k = ∑ j : Fin N, MvPolynomial.C (lam k j) * mono j := by
      dsimp [lam, mono]
      simp_rw [map_sum, Finset.sum_mul]
      have hinner :
          (∑ j : Fin N, ∑ e ∈ (P k).support.attach.filter (fun e => eqv (wOf k e.1 e.2) = j),
              MvPolynomial.C (MvPolynomial.coeff e.1 (P k)) * monoPow d (eqv.symm j)) =
          ∑ j : Fin N, ∑ e ∈ (P k).support.attach.filter (fun e => eqv (wOf k e.1 e.2) = j),
              MvPolynomial.C (MvPolynomial.coeff e.1 (P k)) * monoPow d (wOf k e.1 e.2) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => by
          rw [← (Finset.mem_filter.mp he).2, Equiv.symm_apply_apply]
      rw [hinner, ← Finset.sum_biUnion]
      · have hbi : (Finset.univ.biUnion fun j : Fin N =>
            (P k).support.attach.filter fun e => eqv (wOf k e.1 e.2) = j) = (P k).support.attach := by
          ext e; simp
        rw [hbi]
        conv_lhs => rw [MvPolynomial.as_sum (P k), ← Finset.sum_attach (P k).support]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hwOf k e.1 e.2, MvPolynomial.C_mul_monomial, mul_one]
      · intro j₁ _ j₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_filter]
        intro e _ h1 h2
        exact hne (h1.symm.trans h2)
    conv_lhs => rw [hPk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one,
      hpow_eval d (eqv.symm j) z hz]
