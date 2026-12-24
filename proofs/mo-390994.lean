import OMAStatements.S_mo_390994
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open OMA.S_mo_390994

namespace OMA.P_mo_390994

open MvPolynomial

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

section Monoms

def monomTriples : Fin 15 → Fin 3 → ℕ
  | ⟨0, _⟩ => ![0, 0, 4]
  | ⟨1, _⟩ => ![0, 1, 3]
  | ⟨2, _⟩ => ![0, 2, 2]
  | ⟨3, _⟩ => ![0, 3, 1]
  | ⟨4, _⟩ => ![0, 4, 0]
  | ⟨5, _⟩ => ![1, 0, 3]
  | ⟨6, _⟩ => ![1, 1, 2]
  | ⟨7, _⟩ => ![1, 2, 1]
  | ⟨8, _⟩ => ![1, 3, 0]
  | ⟨9, _⟩ => ![2, 0, 2]
  | ⟨10, _⟩ => ![2, 1, 1]
  | ⟨11, _⟩ => ![2, 2, 0]
  | ⟨12, _⟩ => ![3, 0, 1]
  | ⟨13, _⟩ => ![3, 1, 0]
  | ⟨14, _⟩ => ![4, 0, 0]

noncomputable def monomExp (m : Fin 15) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (monomTriples m)

@[simp]
lemma monomExp_apply (m : Fin 15) (i : Fin 3) :
    monomExp m i = monomTriples m i := rfl

lemma monomExp_sum (m : Fin 15) : (monomExp m).sum (fun _ e => e) = 4 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  fin_cases m <;> decide

noncomputable def coeffsOf {R : Type*} [CommRing R] (f : MvPolynomial (Fin 3) R) : Fin 15 → R :=
  fun m => coeff (monomExp m) f

lemma coeffsOf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 3) R) (m : Fin 15) :
    coeffsOf (MvPolynomial.map φ f) m = φ (coeffsOf f m) := by
  simp [coeffsOf, coeff_map]

lemma map_pencilDetPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) R) :
    MvPolynomial.map φ (pencilDetPoly M) =
      pencilDetPoly (fun j => (M j).map φ) := by
  unfold pencilDetPoly
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp [Matrix.of_apply, Matrix.map_apply, map_sum, map_mul, map_C, map_X]

lemma isHomogeneous_sum {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous n) :
    (∑ i ∈ s, f i).IsHomogeneous n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_zero σ R n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isHomogeneous_prod {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous (d i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one σ R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isHomogeneous_coeffsOf_pencilDetPoly {R σ : Type*} [CommRing R]
    (M : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial σ R))
    (hM : ∀ j p q, (M j p q).IsHomogeneous 1) (m : Fin 15) :
    (coeffsOf (pencilDetPoly M) m).IsHomogeneous 4 := by
  have hcoeff : ∀ (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) (MvPolynomial σ R))),
      (∀ p q e, (coeff e (P p q)).IsHomogeneous 1) →
      ∀ e : Fin 3 →₀ ℕ, (coeff e P.det).IsHomogeneous 4 := by
    intro P hP e
    rw [Matrix.det_apply, coeff_sum]
    refine isHomogeneous_sum _ _ _ fun τ _ => ?_
    have hprod : ∀ (s : Finset (Fin 4)) (e' : Fin 3 →₀ ℕ),
        (coeff e' (∏ i ∈ s, P (τ i) i)).IsHomogeneous s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro e'
        simp only [Finset.prod_empty, Finset.card_empty, coeff_one]
        split_ifs
        · exact isHomogeneous_one σ R
        · exact isHomogeneous_zero σ R 0
      | @insert a s ha ih =>
        intro e'
        rw [Finset.prod_insert ha, coeff_mul, Finset.card_insert_of_notMem ha]
        refine isHomogeneous_sum _ _ _ fun x _ => ?_
        have h1 := hP (τ a) a x.1
        have h2 := ih x.2
        rw [add_comm]
        exact h1.mul h2
    have h4 : (coeff e (∏ i : Fin 4, P (τ i) i)).IsHomogeneous 4 := by
      simpa using hprod Finset.univ e
    rw [show Equiv.Perm.sign τ • ∏ i : Fin 4, P (τ i) i =
        ((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin 3) (MvPolynomial σ R)) *
          ∏ i : Fin 4, P (τ i) i from zsmul_eq_mul _ _]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsign | hsign
    · rw [hsign]; simpa using h4
    · rw [hsign]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      intro d hd
      have hneg : coeff e (-1 * ∏ i : Fin 4, P (τ i) i) = -(coeff e (∏ i : Fin 4, P (τ i) i)) := by
        rw [show (-1 : MvPolynomial (Fin 3) (MvPolynomial σ R)) * ∏ i : Fin 4, P (τ i) i =
          -(∏ i : Fin 4, P (τ i) i) by ring, coeff_neg]
      rw [hneg, coeff_neg, neg_ne_zero] at hd
      exact h4 hd
  refine hcoeff _ (fun p q e => ?_) (monomExp m)
  simp only [Matrix.of_apply, coeff_sum, coeff_C_mul, coeff_X]
  refine isHomogeneous_sum _ _ _ fun j _ => ?_
  split_ifs
  · simpa using hM j p q
  · simpa using isHomogeneous_zero σ R 1

lemma eval_homog_smul {σ : Type*} {Q : MvPolynomial σ K} {s : ℕ}
    (hQ : Q.IsHomogeneous s) (c : K) (x : σ → K) :
    eval (c • x) Q = c ^ s * eval x Q := by
  rw [Q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [eval_monomial, eval_monomial]
  have hs : e.sum (fun _ k => k) = s := by
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using
      hQ (mem_support_iff.mp he)
  have hprod : e.prod (fun i k => (c * x i) ^ k) = c ^ s * e.prod (fun i k => x i ^ k) := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    rw [← hs, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

end Monoms

section DimensionBound

lemma exists_box_params : ∃ (t s : ℕ), 0 < t ∧ s = 14 * t ∧ (4 * s + 1) ^ 11 < t ^ 14 := by
  refine ⟨57 ^ 4, 14 * 57 ^ 4, by norm_num, rfl, ?_⟩
  have h1 : 4 * (14 * 57 ^ 4) + 1 ≤ 57 * 57 ^ 4 := by norm_num
  have h2 : (4 * (14 * 57 ^ 4) + 1) ^ 11 ≤ (57 * 57 ^ 4) ^ 11 := Nat.pow_le_pow_left h1 11
  have h3 : (57 * 57 ^ 4) ^ 11 < (57 ^ 4) ^ 14 := by
    rw [mul_pow, show (57 ^ 4) ^ 14 = (57 ^ 4) ^ 3 * (57 ^ 4) ^ 11 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h2 h3

lemma eq_zero_of_homog_of_extExp_zero {s : ℕ} (p : MvPolynomial (Fin 12) K)
    (hp : p.IsHomogeneous (4 * s))
    (h : ∀ α : Fin 11 → Fin (4 * s + 1),
      coeff (Finsupp.equivFunOnFinite.symm fun i : Fin 12 =>
        if hi : i.val < 11 then (α ⟨i.val, hi⟩).val
        else 4 * s - ∑ j : Fin 11, (α j).val) p = 0) :
    p = 0 := by
  ext d
  rw [coeff_zero]
  by_contra hne
  have hdeg : d.sum (fun _ k => k) = 4 * s := by
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using hp hne
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc] at hdeg
  have hlt : ∀ j : Fin 11, d j.castSucc < 4 * s + 1 := by
    intro j
    have : d j.castSucc ≤ ∑ i : Fin 11, d i.castSucc :=
      Finset.single_le_sum (f := fun i : Fin 11 => d i.castSucc)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let α : Fin 11 → Fin (4 * s + 1) := fun j => ⟨d j.castSucc, hlt j⟩
  have heq : Finsupp.equivFunOnFinite.symm (fun i : Fin 12 =>
      if hi : i.val < 11 then (α ⟨i.val, hi⟩).val
      else 4 * s - ∑ j : Fin 11, (α j).val) = d := by
    ext i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with hi
    · rfl
    · have hi11 : i = Fin.last 11 := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hi11]
      have hsum : ∑ j : Fin 11, (α j).val = ∑ j : Fin 11, d j.castSucc := rfl
      rw [hsum]
      exact (Nat.eq_sub_of_add_eq' hdeg).symm
  rw [← heq] at hne
  exact hne (h α)

lemma isHomogeneous_aeval_of_homog {R σ τ : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R)
    {d : ℕ} (hg : ∀ i, (g i).IsHomogeneous d)
    {Q : MvPolynomial σ R} {s : ℕ} (hQ : Q.IsHomogeneous s) :
    (aeval g Q).IsHomogeneous (d * s) := by
  rw [Q.as_sum, map_sum]
  refine isHomogeneous_sum _ _ _ fun e he => ?_
  have hs : e.sum (fun _ k => k) = s := by
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using
      hQ (mem_support_iff.mp he)
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (∏ i ∈ e.support, g i ^ e i).IsHomogeneous (∑ i ∈ e.support, e i * d) := by
    refine isHomogeneous_prod _ _ _ fun i _ => ?_
    simpa [mul_comm] using (hg i).pow (e i)
  have hsum : ∑ i ∈ e.support, e i * d = d * s := by
    rw [← Finset.sum_mul, mul_comm]
    congr 1
  rw [hsum] at hprod
  have hc := (isHomogeneous_C τ (coeff e Q)).mul hprod
  rwa [zero_add] at hc

lemma exists_homog_vanishing_on_g (g : Fin 15 → MvPolynomial (Fin 4 × Fin 3) K)
    (hg : ∀ m, (g m).IsHomogeneous 4) :
    ∃ (s : ℕ) (Q : MvPolynomial (Fin 15) K),
      Q ≠ 0 ∧ Q.IsHomogeneous s ∧ aeval g Q = 0 := by
  have hren_hom : ∀ {n : ℕ} (q : MvPolynomial (Fin 4 × Fin 3) K),
      q.IsHomogeneous n → (rename finProdFinEquiv q).IsHomogeneous n := fun _ hq =>
    MvPolynomial.IsHomogeneous.rename_isHomogeneous hq
  rcases exists_box_params with ⟨t, s, _ht, hs_eq, hcard_gt⟩
  let boxExp : (Fin 14 → Fin t) → (Fin 15 →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm fun i : Fin 15 =>
      if h : i.val < 14 then (e ⟨i.val, h⟩).val
      else s - ∑ j : Fin 14, (e j).val
  have hbox_inj : Function.Injective boxExp := by
    intro e1 e2 h
    funext j
    have := congr_arg (fun f : Fin 15 →₀ ℕ => f ⟨j.val, by omega⟩) h
    simp only [boxExp, Finsupp.equivFunOnFinite_symm_apply_apply, j.isLt, ↓reduceDIte] at this
    exact Fin.ext this
  have hbox_deg : ∀ e, (boxExp e).degree = s := by
    intro e
    have hle : ∑ j : Fin 14, (e j).val ≤ s := by
      calc ∑ j : Fin 14, (e j).val
          ≤ ∑ _j : Fin 14, t := Finset.sum_le_sum fun j _ => (e j).isLt.le
        _ = s := by simp [hs_eq]
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin 14, boxExp e i.castSucc = ∑ j : Fin 14, (e j).val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [boxExp, j.isLt]
    have h2 : boxExp e (Fin.last 14) = s - ∑ j : Fin 14, (e j).val := by
      simp [boxExp]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [h1, h2]
    exact Nat.add_sub_of_le hle
  let extExp : (Fin 11 → Fin (4 * s + 1)) → (Fin 12 →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm fun i : Fin 12 =>
      if hi : i.val < 11 then (α ⟨i.val, hi⟩).val
      else 4 * s - ∑ j : Fin 11, (α j).val
  let p : (Fin 14 → Fin t) → MvPolynomial (Fin 12) K :=
    fun e => rename finProdFinEquiv (aeval (R := K) g (monomial (boxExp e) (1 : K)))
  let v : (Fin 14 → Fin t) → ((Fin 11 → Fin (4 * s + 1)) → K) :=
    fun e α => coeff (extExp α) (p e)
  have hnotli : ¬ LinearIndependent K v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
    exact not_lt_of_ge hcard hcard_gt
  rw [Fintype.not_linearIndependent_iff] at hnotli
  rcases hnotli with ⟨c, hsum, ⟨e0, he0⟩⟩
  let Q : MvPolynomial (Fin 15) K := ∑ e, C (c e) * monomial (boxExp e) 1
  refine ⟨s, Q, ?_, ?_, ?_⟩
  · intro hQ0
    have hc := congr_arg (coeff (boxExp e0)) hQ0
    rw [coeff_zero, coeff_sum] at hc
    have hsingle : ∑ e, coeff (boxExp e0) (C (c e) * monomial (boxExp e) 1) = c e0 := by
      rw [Finset.sum_eq_single e0]
      · simp [coeff_C_mul, coeff_monomial]
      · intro e _ hne
        simp only [coeff_C_mul, coeff_monomial]
        have : boxExp e ≠ boxExp e0 := fun h => hne (hbox_inj h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ e0) h
    rw [hsingle] at hc
    exact he0 hc
  · refine isHomogeneous_sum _ _ _ fun e _ => ?_
    have hc := (isHomogeneous_C (Fin 15) (c e)).mul
      (isHomogeneous_monomial (1 : K) (hbox_deg e))
    rwa [zero_add] at hc
  · apply (renameEquiv K finProdFinEquiv).injective
    rw [map_zero]
    have hpe : ∀ e, (p e).IsHomogeneous (4 * s) := by
      intro e
      have h0 : (monomial (boxExp e) (1 : K)).IsHomogeneous s :=
        isHomogeneous_monomial (1 : K) (hbox_deg e)
      have h1 : (aeval (R := K) g (monomial (boxExp e) (1 : K))).IsHomogeneous (4 * s) :=
        isHomogeneous_aeval_of_homog (R := K) g hg h0
      exact hren_hom _ h1
    have hcomb : (renameEquiv K finProdFinEquiv) (aeval g Q) = ∑ e, C (c e) * p e := by
      have hrw : ∀ q : MvPolynomial (Fin 4 × Fin 3) K,
          (renameEquiv K finProdFinEquiv) q = rename finProdFinEquiv q := fun _ => rfl
      rw [hrw]
      have hQdef : aeval g Q = ∑ e, C (c e) * aeval (R := K) g (monomial (boxExp e) (1 : K)) := by
        dsimp only [Q]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, aeval_C, algebraMap_eq]
      rw [hQdef, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, rename_C]
    rw [hcomb]
    refine eq_zero_of_homog_of_extExp_zero (s := s) (∑ e, C (c e) * p e) ?_ fun α => ?_
    · refine isHomogeneous_sum _ _ _ fun e _ => ?_
      have hc := (isHomogeneous_C (Fin 12) (c e)).mul (hpe e)
      rwa [zero_add] at hc
    · have hα := congr_fun hsum α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hα
      simpa [coeff_sum, coeff_C_mul] using hα

end DimensionBound

section JacobianCriterion

lemma pderiv_aeval {M : ℕ} (f : Fin M → MvPolynomial (Fin M) K)
    (Q : MvPolynomial (Fin M) K) (k : Fin M) :
    pderiv k (aeval f Q) = ∑ m : Fin M, aeval f (pderiv m Q) * pderiv k (f m) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [algebraMap_eq]
  | add P Q hP hQ =>
    simp [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    rw [map_mul, aeval_X, pderiv_mul, hP, Finset.sum_mul]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X,
      add_mul, Finset.sum_add_distrib]
    have hrhs1 : ∑ x : Fin M, (aeval f) ((pderiv x) P) * f i * (pderiv k) (f x) =
        ∑ x : Fin M, (aeval f) ((pderiv x) P) * (pderiv k) (f x) * f i :=
      Finset.sum_congr rfl fun m _ => by ring
    have hrhs2 : ∑ x : Fin M, (aeval f) (if i = x then P else 0) * (pderiv k) (f x) =
        aeval f P * pderiv k (f i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrhs2' : ∑ x : Fin M,
        (aeval f) P * (aeval f) (if i = x then (1 : MvPolynomial (Fin M) K) else 0) * (pderiv k) (f x) =
        aeval f P * pderiv k (f i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hrhs1, hrhs2']

lemma exists_pderiv_ne_zero_of_totalDegree_pos {M : ℕ} {Q : MvPolynomial (Fin M) K}
    (hQ : Q ≠ 0) (hd : 0 < Q.totalDegree) :
    ∃ m : Fin M, pderiv m Q ≠ 0 ∧ (pderiv m Q).totalDegree < Q.totalDegree := by
  have hmem : ∃ d ∈ Q.support, d.sum (fun _ k => k) = Q.totalDegree := by
    have hne : Q.support.Nonempty := support_nonempty.mpr hQ
    obtain ⟨d, hdmem, hdmax⟩ := Finset.exists_max_image Q.support (fun d => d.sum fun _ k => k) hne
    refine ⟨d, hdmem, le_antisymm ?_ ?_⟩
    · exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hdmem
    · exact Finset.sup_le hdmax
  rcases hmem with ⟨d, hdmem, hdeq⟩
  have hdm : ∃ m : Fin M, 0 < d m := by
    by_contra hall
    push Not at hall
    have : d.sum (fun _ k => k) = 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.sum_eq_zero fun m _ => Nat.eq_zero_of_le_zero (hall m)
    omega
  rcases hdm with ⟨m, hm⟩
  refine ⟨m, ?_, ?_⟩
  · intro hp0
    have hc := congr_arg (coeff (d - Finsupp.single m 1)) hp0
    rw [coeff_zero, coeff_pderiv] at hc
    have hsub : d - Finsupp.single m 1 + Finsupp.single m 1 = d :=
      Finsupp.sub_add_single_one_cancel hm.ne'
    rw [hsub] at hc
    have hcoeff_ne : coeff d Q ≠ 0 := mem_support_iff.mp hdmem
    have hnat_ne : ((((d - Finsupp.single m (1 : ℕ) : Fin M →₀ ℕ) m : ℕ) : K) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((d - Finsupp.single m (1 : ℕ) : Fin M →₀ ℕ) m)
    exact (mul_ne_zero hcoeff_ne hnat_ne) hc
  · have hle : (pderiv m Q).totalDegree + 1 ≤ Q.totalDegree := by
      by_cases hp0 : pderiv m Q = 0
      · simp [hp0]; omega
      · have hne : (pderiv m Q).support.Nonempty := support_nonempty.mpr hp0
        obtain ⟨e, hemem, hemax⟩ :=
          Finset.exists_max_image (pderiv m Q).support (fun s => s.sum fun _ k => k) hne
        have heq : (pderiv m Q).totalDegree = e.sum (fun _ k => k) :=
          le_antisymm (Finset.sup_le hemax) (Finset.le_sup (f := fun s => s.sum fun _ k => k) hemem)
        have hce : coeff e (pderiv m Q) ≠ 0 := mem_support_iff.mp hemem
        rw [coeff_pderiv] at hce
        have hmem' : e + Finsupp.single m 1 ∈ Q.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hce)
        have hsum_add : (e + Finsupp.single m 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have : ∑ i : Fin M, (e + Finsupp.single m 1 : Fin M →₀ ℕ) i =
              (∑ i : Fin M, e i) + ∑ i : Fin M, (Finsupp.single m 1 : Fin M →₀ ℕ) i := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [this]
          simp [Finsupp.single_apply]
        rw [heq, ← hsum_add]
        exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem'
    omega

lemma aeval_eq_zero_imp_eq_zero_of_det_jac_ne_zero {M : ℕ}
    (f : Fin M → MvPolynomial (Fin M) K)
    (hdet : (Matrix.of fun m k : Fin M => eval 0 (pderiv k (f m))).det ≠ 0)
    (Q : MvPolynomial (Fin M) K) (hQ : aeval f Q = 0) :
    Q = 0 := by
  let J : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) K) :=
    Matrix.of fun m k => pderiv k (f m)
  have hJdet : J.det ≠ 0 := by
    intro h0
    have he := congr_arg (eval 0) h0
    rw [map_zero, RingHom.map_det] at he
    have hmap : (eval 0).mapMatrix J = Matrix.of fun m k => eval 0 (pderiv k (f m)) := by
      ext m k; rfl
    rw [hmap] at he
    exact hdet he
  have hmain : ∀ d : ℕ, ∀ P : MvPolynomial (Fin M) K,
      P.totalDegree ≤ d → aeval f P = 0 → P = 0 := by
    intro d
    induction d with
    | zero =>
      intro P hdeg hP
      have hC : P = C (constantCoeff P) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
      rw [hC, aeval_C, algebraMap_eq] at hP
      have : constantCoeff P = 0 := MvPolynomial.C_injective (Fin M) K (by simpa using hP)
      rw [hC, this, map_zero]
    | succ d ih =>
      intro P hdeg hP
      by_contra hPne
      have hdpos : 0 < P.totalDegree := by
        by_contra h0
        have hC : P = C (constantCoeff P) :=
          totalDegree_eq_zero_iff_eq_C.mp (by omega)
        rw [hC, aeval_C, algebraMap_eq] at hP
        have : constantCoeff P = 0 := MvPolynomial.C_injective (Fin M) K (by simpa using hP)
        rw [hC, this, map_zero] at hPne
        exact hPne rfl
      rcases exists_pderiv_ne_zero_of_totalDegree_pos hPne hdpos with ⟨m0, hm0ne, hm0deg⟩
      have hvec : Matrix.vecMul (fun m => aeval f (pderiv m P)) J = 0 := by
        funext k
        simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
        have hk := congr_arg (pderiv k) hP
        rw [map_zero, pderiv_aeval] at hk
        exact hk
      have hadj : J.det • (fun m => aeval f (pderiv m P)) = 0 := by
        have h1 := congr_arg (fun w => Matrix.vecMul w J.adjugate) hvec
        rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at h1
        simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using h1
      have hpm0 : aeval f (pderiv m0 P) = 0 := by
        have hm := congr_fun hadj m0
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
        exact (mul_eq_zero.mp hm).resolve_left hJdet
      exact hm0ne (ih (pderiv m0 P) (by omega) hpm0)
  exact hmain Q.totalDegree Q le_rfl hQ

end JacobianCriterion

section ConcreteWitness

def B0Int : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ => ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | ⟨1, _⟩ => ![![0, 0, 0, -1], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]
  | ⟨2, _⟩ => ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, -1, 0, 0]]

def chosen : Fin 15 → Fin 3 × Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 2, 3)
  | ⟨1, _⟩ => (0, 3, 3)
  | ⟨2, _⟩ => (1, 0, 0)
  | ⟨3, _⟩ => (1, 0, 1)
  | ⟨4, _⟩ => (1, 1, 0)
  | ⟨5, _⟩ => (1, 2, 0)
  | ⟨6, _⟩ => (1, 2, 1)
  | ⟨7, _⟩ => (1, 2, 3)
  | ⟨8, _⟩ => (1, 3, 1)
  | ⟨9, _⟩ => (2, 0, 0)
  | ⟨10, _⟩ => (2, 1, 1)
  | ⟨11, _⟩ => (2, 1, 2)
  | ⟨12, _⟩ => (2, 1, 3)
  | ⟨13, _⟩ => (2, 2, 3)
  | ⟨14, _⟩ => (2, 3, 0)

lemma chosen_injective : Function.Injective chosen := by
  decide

def J0Int : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    ![-1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def invJ0Int : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1],
    ![-1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]]

lemma J0Int_mul_inv : J0Int * invJ0Int = 1 := by
  decide +kernel

lemma J0_det_ne_zero : (J0Int.map (Int.castRingHom K)).det ≠ 0 := by
  have h1 : (J0Int.map (Int.castRingHom K)) * (invJ0Int.map (Int.castRingHom K)) = 1 := by
    rw [← Matrix.map_mul, J0Int_mul_inv,
      Matrix.map_one (Int.castRingHom K) (map_zero _) (map_one _)]
  intro h0
  have hd := congr_arg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

lemma pderiv_prod {R σ ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (k : σ) :
    pderiv k (∏ i ∈ s, g i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * pderiv k (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
      ring

lemma pderiv_det_eq_sum_cofactor {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n.succ) (Fin n.succ) (MvPolynomial σ R)) (k : σ) :
    pderiv k M.det =
      ∑ q : Fin n.succ, ∑ p : Fin n.succ,
        (-1 : MvPolynomial σ R) ^ (p.val + q.val) *
          (M.submatrix p.succAbove q.succAbove).det *
          pderiv k (M p q) := by
  have hcol : pderiv k M.det =
      ∑ q : Fin n.succ, (M.updateCol q (fun p => pderiv k (M p q))).det := by
    rw [Matrix.det_apply, map_sum]
    conv_rhs =>
      arg 2; ext q
      rw [Matrix.det_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [show Equiv.Perm.sign τ • ∏ i, M (τ i) i =
        ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) * ∏ i, M (τ i) i from zsmul_eq_mul _ _]
    simp_rw [show ∀ q, Equiv.Perm.sign τ • ∏ i, (M.updateCol q (fun p => pderiv k (M p q))) (τ i) i =
        ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) *
          ∏ i, (M.updateCol q (fun p => pderiv k (M p q))) (τ i) i from fun _ => zsmul_eq_mul _ _]
    rw [← Finset.mul_sum, show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) =
        C ((Equiv.Perm.sign τ : ℤ) : R) by simp, pderiv_C_mul, pderiv_prod]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r => (M.updateCol q (fun p => pderiv k (M p q))) (τ r) r)
      (Finset.mem_univ q)]
    rw [Matrix.updateCol_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hr)]
  rw [hcol]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.det_succ_column _ q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.updateCol_self]
  have hsub : (M.updateCol q (fun r => pderiv k (M r q))).submatrix p.succAbove q.succAbove =
      M.submatrix p.succAbove q.succAbove := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne q j)]
  rw [hsub]
  ring

noncomputable def BSliceInt : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) ℤ) :=
  fun j => Matrix.of fun p q =>
    C (B0Int j p q) + ∑ k : Fin 15, if chosen k = (j, p, q) then X k else 0

noncomputable def fSliceInt : Fin 15 → MvPolynomial (Fin 15) ℤ :=
  coeffsOf (pencilDetPoly BSliceInt)

noncomputable def fSlice : Fin 15 → MvPolynomial (Fin 15) K :=
  fun m => MvPolynomial.map (Int.castRingHom K) (fSliceInt m)

noncomputable def BSlice : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) K) :=
  fun j => (BSliceInt j).map (MvPolynomial.map (Int.castRingHom K))

lemma fSlice_eq_coeffsOf :
    (fSlice (K := K)) = coeffsOf (pencilDetPoly (BSlice (K := K))) := by
  funext m
  show MvPolynomial.map (Int.castRingHom K) (coeffsOf (pencilDetPoly BSliceInt) m) =
    coeffsOf (pencilDetPoly (BSlice (K := K))) m
  rw [← coeffsOf_map (MvPolynomial.map (Int.castRingHom K)), map_pencilDetPoly]
  rfl

noncomputable def M0Int : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) ℤ) :=
  Matrix.of fun p q => ∑ j : Fin 3, C (B0Int j p q) * X j

noncomputable def MSliceInt : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 ⊕ Fin 15) ℤ) :=
  Matrix.of fun p q =>
    ∑ j : Fin 3,
      (C (B0Int j p q) + ∑ k : Fin 15, if chosen k = (j, p, q) then X (Sum.inr k) else 0) *
        X (Sum.inl j)

lemma eval_pderiv_coeff_sumAlgEquiv (P : MvPolynomial (Fin 3 ⊕ Fin 15) ℤ)
    (d : Fin 3 →₀ ℕ) (k : Fin 15) :
    eval 0 (pderiv k (coeff d (sumAlgEquiv ℤ (Fin 3) (Fin 15) P))) =
      coeff d (aeval (Sum.elim X (fun _ => (0 : MvPolynomial (Fin 3) ℤ)))
        (pderiv (Sum.inr k) P)) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, map_add, map_add, hp, hq, map_add, map_add, coeff_add]
  | monomial s a =>
    let sl : Fin 3 →₀ ℕ := s.comapDomain Sum.inl Sum.inl_injective.injOn
    let sr : Fin 15 →₀ ℕ := s.comapDomain Sum.inr Sum.inr_injective.injOn
    have hs : s = sl.mapDomain Sum.inl + sr.mapDomain Sum.inr := by
      ext x
      cases x with
      | inl i =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
        simp [sl]
      | inr j =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          Finsupp.mapDomain_apply Sum.inr_injective]
        simp [sr]
    have hsplit : sumAlgEquiv ℤ (Fin 3) (Fin 15) (monomial s a) =
        monomial sl (monomial sr a) := by
      rw [hs, monomial_eq, map_mul, Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add]),
        map_mul]
      have h1 : sumAlgEquiv ℤ (Fin 3) (Fin 15)
          ((sl.mapDomain Sum.inl).prod fun i n => X i ^ n) =
          sl.prod fun i n => X i ^ n := by
        rw [Finsupp.prod_mapDomain_index (by simp) (by intros; simp [pow_add]),
          map_finsuppProd]
        exact Finsupp.prod_congr fun i _ => by rw [map_pow, sumAlgEquiv_X_inl]
      have h2 : sumAlgEquiv ℤ (Fin 3) (Fin 15)
          ((sr.mapDomain Sum.inr).prod fun i n => X i ^ n) =
          C (sr.prod fun i n => X i ^ n) := by
        rw [Finsupp.prod_mapDomain_index (by simp) (by intros; simp [pow_add]),
          map_finsuppProd, map_finsuppProd]
        exact Finsupp.prod_congr fun i _ => by rw [map_pow, sumAlgEquiv_X_inr, map_pow]
      have hc : sumAlgEquiv ℤ (Fin 3) (Fin 15) (C a) = C (C a) := by
        simp [sumAlgEquiv]
      rw [hc, h1, h2]
      rw [← mul_assoc, mul_comm (C (C a)), mul_assoc, ← map_mul]
      rw [monomial_eq, monomial_eq, mul_comm (C (C a * _))]
    have hprod_eval : (s - Finsupp.single (Sum.inr k) 1 : Fin 3 ⊕ Fin 15 →₀ ℕ).prod
        (fun x n => (Sum.elim X (fun _ => (0 : MvPolynomial (Fin 3) ℤ)) x) ^ n) =
        if (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ) = 0 then
          sl.prod fun i n => X i ^ n
        else 0 := by
      by_cases hzero : (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ) = 0
      · rw [if_pos hzero]
        have hsub : s - Finsupp.single (Sum.inr k) 1 = sl.mapDomain Sum.inl := by
          ext x
          cases x with
          | inl i =>
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by simp), Nat.sub_zero,
              Finsupp.mapDomain_apply Sum.inl_injective]
            rfl
          | inr j =>
            have hj := congr_arg (fun f : Fin 15 →₀ ℕ => f j) hzero
            simp only [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply, sr,
              Finsupp.comapDomain_apply] at hj
            rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
            by_cases hjk : j = k
            · subst hjk; simpa [Finsupp.single_apply] using hj
            · simpa [Finsupp.single_apply, hjk] using hj
        rw [hsub, Finsupp.prod_mapDomain_index (by simp) (by intros; simp [pow_add])]
        simp
      · rw [if_neg hzero]
        have hex : ∃ j : Fin 15, (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ) j ≠ 0 := by
          by_contra h; push Not at h; exact hzero (Finsupp.ext h)
        rcases hex with ⟨j, hj⟩
        have hne_s : (s - Finsupp.single (Sum.inr k) 1 : Fin 3 ⊕ Fin 15 →₀ ℕ) (Sum.inr j) ≠ 0 := by
          simpa [sr, Finsupp.comapDomain_apply, Finsupp.single_apply] using hj
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hne_s) ?_
        have hne_s' : ¬s (Sum.inr j) - (Finsupp.single (Sum.inr k) 1 : Fin 3 ⊕ Fin 15 →₀ ℕ) (Sum.inr j) = 0 :=
          by simpa [Finsupp.tsub_apply] using hne_s
        simp [hne_s']
    have hmon_sl : (sl.prod fun i n => (X i : MvPolynomial (Fin 3) ℤ) ^ n) = monomial sl 1 := by
      simp [monomial_eq]
    rw [hsplit, coeff_monomial, pderiv_monomial, aeval_monomial, algebraMap_eq, hprod_eval]
    have hsrk : s (Sum.inr k) = sr k := rfl
    rw [hsrk]
    by_cases hld : sl = d
    · rw [if_pos hld, pderiv_monomial, eval_monomial]
      split_ifs with hsub0
      · have hlhs : (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ).prod
            (fun n e => (0 : Fin 15 → ℤ) n ^ e) = 1 := by
          rw [hsub0]; simp
        rw [hlhs, mul_one, hmon_sl, ← smul_eq_C_mul, coeff_smul, coeff_monomial,
          if_pos hld, smul_eq_mul, mul_one]
      · rw [mul_zero, coeff_zero]
        have hex : ∃ j : Fin 15, (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ) j ≠ 0 := by
          by_contra h; push Not at h; exact hsub0 (Finsupp.ext h)
        rcases hex with ⟨j, hj⟩
        have hj' : ¬sr j - (Finsupp.single k 1 : Fin 15 →₀ ℕ) j = 0 := by
          simpa [Finsupp.tsub_apply] using hj
        have hz : (sr - Finsupp.single k 1 : Fin 15 →₀ ℕ).prod
            (fun n e => (0 : Fin 15 → ℤ) n ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (by simp [hj'])
        rw [hz, mul_zero]
    · rw [if_neg hld, map_zero, map_zero]
      split_ifs
      · rw [hmon_sl, coeff_C_mul, coeff_monomial, if_neg hld, mul_zero]
      · simp

noncomputable def cofPolyInt : Fin 15 → MvPolynomial (Fin 3) ℤ
  | ⟨0, _⟩ => X 0 * X 2 ^ 3 - X 0 * X 1 * X 2 ^ 2 - X 0 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 1 * X 2
  | ⟨1, _⟩ => X 0 ^ 4 - X 0 ^ 3 * X 2
  | ⟨2, _⟩ => X 0 ^ 3 * X 1
  | ⟨3, _⟩ => X 0 * X 1 ^ 2 * X 2 - X 0 * X 1 ^ 3
  | ⟨4, _⟩ => X 0 * X 1 ^ 2 * X 2
  | ⟨5, _⟩ => X 1 ^ 3 * X 2 - X 1 ^ 2 * X 2 ^ 2
  | ⟨6, _⟩ => X 0 * X 1 * X 2 ^ 2 - X 0 * X 1 ^ 2 * X 2 - X 0 ^ 2 * X 1 * X 2 + X 0 ^ 2 * X 1 ^ 2
  | ⟨7, _⟩ => X 1 * X 2 ^ 3 - X 1 ^ 2 * X 2 ^ 2 - X 0 * X 1 * X 2 ^ 2 + X 0 * X 1 ^ 2 * X 2
  | ⟨8, _⟩ => X 1 ^ 3 * X 2 - X 1 ^ 4
  | ⟨9, _⟩ => X 0 ^ 3 * X 2
  | ⟨10, _⟩ => X 0 ^ 3 * X 2 - X 0 ^ 2 * X 2 ^ 2
  | ⟨11, _⟩ => -X 1 ^ 2 * X 2 ^ 2
  | ⟨12, _⟩ => X 0 ^ 2 * X 2 ^ 2 - X 0 * X 2 ^ 3
  | ⟨13, _⟩ => X 2 ^ 4 - X 1 * X 2 ^ 3 - X 0 * X 2 ^ 3 + X 0 * X 1 * X 2 ^ 2
  | ⟨14, _⟩ => X 0 ^ 2 * X 1 * X 2

lemma M0Int_entries (p q : Fin 4) :
    M0Int p q =
      (match p.val, q.val with
      | 0, 0 => X 0 - X 2
      | 0, 3 => -X 1
      | 1, 1 => X 0
      | 1, 2 => -X 1 + X 2
      | 2, 0 => X 1
      | 2, 2 => X 0
      | 3, 1 => -X 2
      | 3, 3 => X 0
      | _, _ => 0) := by
  fin_cases p <;> fin_cases q <;>
    (simp [M0Int, B0Int, Fin.sum_univ_three]; try ring)

lemma succAbove4_0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by
  funext i; fin_cases i <;> decide
lemma succAbove4_1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by
  funext i; fin_cases i <;> decide
lemma succAbove4_2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by
  funext i; fin_cases i <;> decide
lemma succAbove4_3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by
  funext i; fin_cases i <;> decide

lemma single_cof_eq_cofPolyInt (k : Fin 15) :
    (-1 : MvPolynomial (Fin 3) ℤ) ^ ((chosen k).2.1.val + (chosen k).2.2.val) *
      (M0Int.submatrix (chosen k).2.1.succAbove (chosen k).2.2.succAbove).det *
      X (chosen k).1 = cofPolyInt k := by
  fin_cases k <;>
    dsimp only [chosen, cofPolyInt] <;>
    rw [Matrix.det_fin_three] <;>
    simp only [Matrix.submatrix_apply, succAbove4_0, succAbove4_1, succAbove4_2, succAbove4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      M0Int_entries] <;>
    norm_num <;>
    ring

lemma coeff_cofPolyInt (m k : Fin 15) :
    coeff (monomExp m) (cofPolyInt k) = J0Int m k := by
  have hmon : ∀ (a b c : ℕ),
      (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℤ) =
        monomial (Finsupp.equivFunOnFinite.symm ![a, b, c]) 1 := by
    intro a b c
    rw [monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
    simp
  have hc : ∀ (a b c : ℕ),
      coeff (monomExp m) (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℤ) =
        if monomTriples m 0 = a ∧ monomTriples m 1 = b ∧ monomTriples m 2 = c then 1 else 0 := by
    intro a b c
    rw [hmon, coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm ![a, b, c] = monomExp m ↔
        monomTriples m 0 = a ∧ monomTriples m 1 = b ∧ monomTriples m 2 = c := by
      constructor
      · intro h
        exact ⟨congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h.symm,
          congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h.symm,
          congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h.symm⟩
      · rintro ⟨h0, h1, h2⟩
        exact Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
    exact if_congr hiff rfl rfl
  fin_cases k <;>
    dsimp only [cofPolyInt] <;>
    try simp only [coeff_add, coeff_sub]
  · rw [show (X 0 * X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 3 by ring,
        show (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 2 by ring,
        show (X 0 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 2 by ring,
        show (X 0 ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 1 by ring,
        hc, hc, hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 4 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 4 * X 1 ^ 0 * X 2 ^ 0 by ring,
        show (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 1 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 3 * X 1 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 3 * X 1 ^ 1 * X 2 ^ 0 by ring,
        hc]; fin_cases m <;> decide
  · rw [show (X 0 * X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1 by ring,
        show (X 0 * X 1 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 3 * X 2 ^ 0 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 * X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1 by ring,
        hc]; fin_cases m <;> decide
  · rw [show (X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1 by ring,
        show (X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 2 by ring,
        show (X 0 * X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1 by ring,
        show (X 0 ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 1 by ring,
        show (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 0 by ring,
        hc, hc, hc, hc]; fin_cases m <;> decide
  · rw [show (X 1 * X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 3 by ring,
        show (X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2 by ring,
        show (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 2 by ring,
        show (X 0 * X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1 by ring,
        hc, hc, hc, hc]; fin_cases m <;> decide
  · rw [show (X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1 by ring,
        show (X 1 ^ 4 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 1 by ring,
        hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 1 by ring,
        show (X 0 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 2 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (-X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = -(X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2) by ring,
        coeff_neg, hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 2 by ring,
        show (X 0 * X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 3 by ring,
        hc, hc]; fin_cases m <;> decide
  · rw [show (X 2 ^ 4 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 4 by ring,
        show (X 1 * X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 3 by ring,
        show (X 0 * X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 3 by ring,
        show (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 2 by ring,
        hc, hc, hc, hc]; fin_cases m <;> decide
  · rw [show (X 0 ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) = X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 1 by ring,
        hc]; fin_cases m <;> decide

lemma eval_pderiv_fSliceInt (m k : Fin 15) :
    eval 0 (pderiv k (fSliceInt m)) = J0Int m k := by
  have heq_det : sumAlgEquiv ℤ (Fin 3) (Fin 15) MSliceInt.det = pencilDetPoly BSliceInt := by
    unfold pencilDetPoly MSliceInt
    have hdet := RingHom.map_det (sumAlgEquiv ℤ (Fin 3) (Fin 15)).toRingHom
      (Matrix.of fun p q : Fin 4 =>
        ∑ j : Fin 3,
          (C (B0Int j p q) + ∑ k : Fin 15, if chosen k = (j, p, q) then X (Sum.inr k) else 0) *
            X (Sum.inl j))
    rw [show (sumAlgEquiv ℤ (Fin 3) (Fin 15)) _ = (sumAlgEquiv ℤ (Fin 3) (Fin 15)).toRingHom _ from rfl,
      hdet]
    refine congr_arg Matrix.det (Matrix.ext fun p q => ?_)
    have hS_eq : ∀ (j : Fin 3),
        sumAlgEquiv ℤ (Fin 3) (Fin 15)
          (C (B0Int j p q) + ∑ k' : Fin 15, if chosen k' = (j, p, q) then X (Sum.inr k') else 0) =
        C (BSliceInt j p q) := by
      intro j
      rw [map_add, map_sum]
      have hB : BSliceInt j p q =
          C (B0Int j p q) + ∑ k' : Fin 15, if chosen k' = (j, p, q) then X k' else 0 := rfl
      rw [hB, map_add, map_sum]
      refine congr_arg₂ (· + ·) ?_ ?_
      · exact sumAlgEquiv_C_inl ℤ (Fin 3) (Fin 15) (B0Int j p q)
      · refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hc : chosen k' = (j, p, q)
        · rw [if_pos hc, if_pos hc, sumAlgEquiv_X_inr]
        · rw [if_neg hc, if_neg hc, map_zero, map_zero]
    change (sumAlgEquiv ℤ (Fin 3) (Fin 15)) (MSliceInt p q) =
      ∑ j : Fin 3, C (BSliceInt j p q) * X j
    dsimp only [MSliceInt, Matrix.of_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hS_eq j, sumAlgEquiv_X_inl]
  rw [fSliceInt, coeffsOf, ← heq_det, eval_pderiv_coeff_sumAlgEquiv]
  let ψ : MvPolynomial (Fin 3 ⊕ Fin 15) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
    aeval (Sum.elim X (fun _ => 0))
  have hmap_M : ∀ p q : Fin 4, ψ (MSliceInt p q) = M0Int p q := by
    intro p q
    simp only [MSliceInt, M0Int, Matrix.of_apply, map_sum, map_mul, map_add, ψ, aeval_X, aeval_C,
      Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : ∑ k' : Fin 15, (if chosen k' = (j, p, q) then (0 : MvPolynomial (Fin 3) ℤ) else 0) = 0 := by
      simp
    have hsum0 : ∑ k' : Fin 15,
        aeval (Sum.elim X (fun _ => (0 : MvPolynomial (Fin 3) ℤ)))
          (if chosen k' = (j, p, q) then (X (Sum.inr k') : MvPolynomial (Fin 3 ⊕ Fin 15) ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k' _ => by split_ifs <;> simp
    simp [hsum0, algebraMap_eq]
  have hpd_entry : ∀ p q : Fin 4,
      ψ (pderiv (Sum.inr k) (MSliceInt p q)) =
        if (p, q) = ((chosen k).2.1, (chosen k).2.2) then X (chosen k).1 else 0 := by
    intro p q
    simp only [MSliceInt, Matrix.of_apply, map_sum, pderiv_mul, pderiv_C,
      pderiv_X_of_ne (by simp : (Sum.inl _ : Fin 3 ⊕ Fin 15) ≠ Sum.inr k), mul_zero, add_zero,
      apply_ite, pderiv_X, Pi.single_apply, map_add, map_mul, ψ, aeval_X]
    have hsum : ∑ j : Fin 3, (∑ k' : Fin 15,
        if chosen k' = (j, p, q) then (if k' = k then (1 : MvPolynomial (Fin 3) ℤ) else 0) else 0) *
        X j = if (p, q) = ((chosen k).2.1, (chosen k).2.2) then X (chosen k).1 else 0 := by
      have hinner : ∀ j : Fin 3,
          (∑ k' : Fin 15, if chosen k' = (j, p, q) then
            (if k' = k then (1 : MvPolynomial (Fin 3) ℤ) else 0) else 0) =
          if chosen k = (j, p, q) then 1 else 0 := by
        intro j
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [hinner]
      rw [Finset.sum_eq_single (chosen k).1]
      · simp only [Prod.ext_iff, true_and]
        by_cases h1 : (chosen k).2.1 = p ∧ (chosen k).2.2 = q
        · rw [if_pos h1, if_pos ⟨h1.1.symm, h1.2.symm⟩, one_mul]
        · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩), zero_mul]
      · intro j _ hne
        have : chosen k ≠ (j, p, q) := fun h => hne (congr_arg Prod.fst h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [map_sum, map_mul, apply_ite] using hsum
  have hval : ψ (pderiv (Sum.inr k) MSliceInt.det) = cofPolyInt k := by
    rw [pderiv_det_eq_sum_cofactor, map_sum]
    have hcollapse :
        ∑ q : Fin 4, ψ (∑ p : Fin 4,
          (-1 : MvPolynomial (Fin 3 ⊕ Fin 15) ℤ) ^ (p.val + q.val) *
            (MSliceInt.submatrix p.succAbove q.succAbove).det *
            pderiv (Sum.inr k) (MSliceInt p q)) =
        (-1 : MvPolynomial (Fin 3) ℤ) ^ ((chosen k).2.1.val + (chosen k).2.2.val) *
          (M0Int.submatrix (chosen k).2.1.succAbove (chosen k).2.2.succAbove).det *
          X (chosen k).1 := by
      rw [Finset.sum_eq_single (chosen k).2.2]
      · rw [map_sum, Finset.sum_eq_single (chosen k).2.1]
        · simp only [map_mul, map_pow, map_neg, map_one, hpd_entry, ↓reduceIte]
          congr 2
          have hdet := RingHom.map_det ψ.toRingHom
            (MSliceInt.submatrix (chosen k).2.1.succAbove (chosen k).2.2.succAbove)
          rw [show ψ _ = ψ.toRingHom _ from rfl, hdet]
          refine congr_arg Matrix.det (Matrix.ext fun i j => ?_)
          exact hmap_M ((chosen k).2.1.succAbove i) ((chosen k).2.2.succAbove j)
        · intro p _ hne
          simp only [map_mul, hpd_entry, Prod.mk.injEq, hne, false_and, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hne
        rw [map_sum]
        refine Finset.sum_eq_zero fun p _ => ?_
        simp only [map_mul, hpd_entry, Prod.mk.injEq, hne, and_false, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse, single_cof_eq_cofPolyInt]
  rw [hval, coeff_cofPolyInt]

lemma eval_pderiv_fSlice (m k : Fin 15) :
    eval 0 (pderiv k (fSlice m)) = (J0Int.map (Int.castRingHom K)) m k := by
  have hev : ∀ p : MvPolynomial (Fin 15) ℤ,
      eval (0 : Fin 15 → K) (map (Int.castRingHom K) p) =
        (Int.castRingHom K) (eval (0 : Fin 15 → ℤ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  rw [fSlice, pderiv_map, hev, eval_pderiv_fSliceInt m k]
  rfl

lemma aeval_coeffsGen_ne_zero (Q : MvPolynomial (Fin 15) K) (hQ : Q ≠ 0) :
    let BGen : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4 × Fin 4) K) :=
      fun j => Matrix.of fun p q => X (j, p, q)
    aeval (coeffsOf (pencilDetPoly BGen)) Q ≠ 0 := by
  intro BGen hzero
  have hcomp : aeval (fun t : Fin 3 × Fin 4 × Fin 4 => (BSlice (K := K)) t.1 t.2.1 t.2.2)
      (aeval (coeffsOf (pencilDetPoly BGen)) Q) = aeval (fSlice (K := K)) Q := by
    rw [fSlice_eq_coeffsOf]
    let φ : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K →+* MvPolynomial (Fin 15) K :=
      (aeval (fun t : Fin 3 × Fin 4 × Fin 4 => (BSlice (K := K)) t.1 t.2.1 t.2.2)).toRingHom
    have hcoeff : ∀ m : Fin 15, φ (coeffsOf (pencilDetPoly BGen) m) =
        coeffsOf (pencilDetPoly (BSlice (K := K))) m := by
      intro m
      rw [← coeffsOf_map φ, map_pencilDetPoly]
      congr 2
      ext j p q
      simp [φ, BGen, Matrix.map_apply, Matrix.of_apply]
    have hQeq : ∀ R : MvPolynomial (Fin 15) K,
        aeval (fun t : Fin 3 × Fin 4 × Fin 4 => (BSlice (K := K)) t.1 t.2.1 t.2.2)
          (aeval (coeffsOf (pencilDetPoly BGen)) R) =
          aeval (fun m => φ (coeffsOf (pencilDetPoly BGen) m)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp [algebraMap_eq]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp, φ]
    rw [hQeq Q]
    have hf : (fun m => φ (coeffsOf (pencilDetPoly BGen) m)) =
        coeffsOf (pencilDetPoly (BSlice (K := K))) :=
      funext hcoeff
    rw [hf]
  rw [hzero, map_zero] at hcomp
  have hdet : (Matrix.of fun m k : Fin 15 => eval 0 (pderiv k ((fSlice (K := K)) m))).det ≠ 0 := by
    have hmat : (Matrix.of fun m k : Fin 15 => eval 0 (pderiv k ((fSlice (K := K)) m))) =
        J0Int.map (Int.castRingHom K) := by
      ext m k
      exact eval_pderiv_fSlice m k
    rw [hmat]
    exact J0_det_ne_zero
  exact hQ (aeval_eq_zero_imp_eq_zero_of_det_jac_ne_zero (fSlice (K := K)) hdet Q hcomp.symm)

end ConcreteWitness

section ResultantAndProportional

noncomputable def res4 {R : Type*} [CommRing R] (p : Polynomial R) : R :=
  Polynomial.resultant p p.derivative 4 3

lemma res4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : Polynomial R) :
    res4 (p.map φ) = φ (res4 p) := by
  unfold res4
  rw [Polynomial.derivative_map, Polynomial.resultant_map_map]

noncomputable def pencilUniv {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) R) (x1 x2 : R) : Polynomial R :=
  (Matrix.of fun p q : Fin 4 =>
    Polynomial.C (B 0 p q) * Polynomial.X +
      Polynomial.C (x1 * B 1 p q + x2 * B 2 p q)).det

lemma pencilUniv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) R) (x1 x2 : R) :
    (pencilUniv B x1 x2).map φ =
      pencilUniv (fun j => (B j).map φ) (φ x1) (φ x2) := by
  unfold pencilUniv
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext p q
  simp [Matrix.of_apply, Matrix.map_apply, map_add, map_mul, Polynomial.map_C, Polynomial.map_X]

lemma eval_pencilUniv {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) R) (t x1 x2 : R) :
    (pencilUniv B x1 x2).eval t = eval ![t, x1, x2] (pencilDetPoly B) := by
  unfold pencilUniv pencilDetPoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det]
  congr 1
  ext p q
  simp [Matrix.of_apply, Fin.sum_univ_three]
  ring

lemma coeff_four_and_gt_pencilUniv {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) R) (x1 x2 : R) :
    (pencilUniv B x1 x2).coeff 4 = (B 0).det ∧
    ∀ i : ℕ, 4 < i → (pencilUniv B x1 x2).coeff i = 0 := by
  have hlin : ∀ (a b : R), (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a ∧
      ∀ i : ℕ, 1 < i → (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff i = 0 := by
    intro a b
    constructor
    · simp [Polynomial.coeff_add, Polynomial.coeff_C]
    · intro i hi
      simp [Polynomial.coeff_add, Polynomial.coeff_C, show i ≠ 0 by omega]
      rw [Polynomial.coeff_X, if_neg (by omega), mul_zero]
  have hprod : ∀ (s : Finset (Fin 4)) (g : Fin 4 → Polynomial R) (a : Fin 4 → R),
      (∀ i ∈ s, (g i).coeff 1 = a i ∧ ∀ k > 1, (g i).coeff k = 0) →
      (∏ i ∈ s, g i).coeff s.card = ∏ i ∈ s, a i ∧
      ∀ k > s.card, (∏ i ∈ s, g i).coeff k = 0 := by
    intro s g a hg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one, ↓reduceIte, true_and]
      intro k hk
      simp [Nat.ne_of_gt hk]
    | @insert x s hx ih =>
      have hgx := hg x (Finset.mem_insert_self x s)
      have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      constructor
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
        · rw [hgx.1, ih'.1]
        · rintro ⟨i, j⟩ hij hne
          rw [Finset.mem_antidiagonal] at hij
          have : 1 < i ∨ s.card < j := by
            by_contra h; push Not at h
            apply hne; ext <;> omega
          rcases this with hi | hj
          · rw [hgx.2 i hi, zero_mul]
          · rw [ih'.2 j hj, mul_zero]
        · intro h
          simp [Finset.mem_antidiagonal, add_comm] at h
      · intro k hk
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        have : 1 < ij.1 ∨ s.card < ij.2 := by omega
        rcases this with hi | hj
        · rw [hgx.2 ij.1 hi, zero_mul]
        · rw [ih'.2 ij.2 hj, mul_zero]
  unfold pencilUniv
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  constructor
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Polynomial.coeff_smul]
    congr 1
    have hp := hprod Finset.univ
      (fun i => Polynomial.C (B 0 (τ i) i) * Polynomial.X +
        Polynomial.C (x1 * B 1 (τ i) i + x2 * B 2 (τ i) i))
      (fun i => B 0 (τ i) i)
      (fun i _ => hlin _ _)
    simpa using hp.1
  · intro i hi
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [Polynomial.coeff_smul]
    have hp := hprod Finset.univ
      (fun j => Polynomial.C (B 0 (τ j) j) * Polynomial.X +
        Polynomial.C (x1 * B 1 (τ j) j + x2 * B 2 (τ j) j))
      (fun j => B 0 (τ j) j)
      (fun j _ => hlin _ _)
    have hcoeff0 : (∏ j : Fin 4, (Polynomial.C (B 0 (τ j) j) * Polynomial.X +
        Polynomial.C (x1 * B 1 (τ j) j + x2 * B 2 (τ j) j))).coeff i = 0 :=
      hp.2 i (by rwa [Finset.card_fin])
    exact by simpa [Matrix.of_apply] using congr_arg (Equiv.Perm.sign τ • ·) hcoeff0

lemma natDegree_and_deriv_of_coeff_four {p : Polynomial K}
    (hc4 : p.coeff 4 ≠ 0) (hgt : ∀ i, 4 < i → p.coeff i = 0) :
    p.natDegree = 4 ∧ p.derivative.natDegree = 3 := by
  have hpdeg : p.natDegree = 4 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hc4)
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hgt i hi
  have hdc3 : p.derivative.coeff 3 ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have h4 : (((3 : ℕ) : K) + 1) ≠ 0 := by norm_num
    exact mul_ne_zero hc4 h4
  have hddeg : p.derivative.natDegree = 3 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hdc3)
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [Polynomial.coeff_derivative, hgt (i + 1) (by omega), zero_mul]
  exact ⟨hpdeg, hddeg⟩

noncomputable def BGen : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4 × Fin 4) K) :=
  fun j => Matrix.of fun p q => X (j, p, q)

noncomputable def DRes : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K :=
  res4 (pencilUniv (BGen (K := K)) 1 0)

noncomputable def DPoly : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K :=
  (BGen (K := K) 0).det * (DRes (K := K))

lemma DPoly_ne_zero : (DPoly (K := K)) ≠ 0 := by
  let Bwit : Fin 3 → Matrix (Fin 4) (Fin 4) K
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Matrix.diagonal ![0, 1, 2, 3]
    | ⟨2, _⟩ => 0
  let ev : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K →+* K :=
    eval (fun t => Bwit t.1 t.2.1 t.2.2)
  intro h0
  have he := congr_arg ev h0
  rw [map_zero, DPoly, map_mul] at he
  have hdet1 : ev (BGen 0).det = 1 := by
    rw [RingHom.map_det]
    have : ev.mapMatrix (BGen 0) = (1 : Matrix (Fin 4) (Fin 4) K) := by
      ext p q; simp [BGen, ev, Bwit]
    rw [this, Matrix.det_one]
  have hres : ev DRes = res4 (pencilUniv Bwit 1 0) := by
    rw [DRes, ← res4_map, pencilUniv_map]
    congr 2
    · ext j p q; simp [BGen, ev]
    · simp
  have hpoly : pencilUniv Bwit 1 0 =
      Polynomial.X * (Polynomial.X + Polynomial.C 1) *
        (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3) := by
    unfold pencilUniv
    have hdiag : (Matrix.of fun p q : Fin 4 =>
        Polynomial.C (Bwit 0 p q) * Polynomial.X +
          Polynomial.C (1 * Bwit 1 p q + 0 * Bwit 2 p q)) =
        Matrix.diagonal ![Polynomial.X, Polynomial.X + Polynomial.C 1,
          Polynomial.X + Polynomial.C 2, Polynomial.X + Polynomial.C 3] := by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [Bwit, Matrix.diagonal]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [mul_assoc]
  have hsep : (pencilUniv Bwit 1 0).Separable := by
    rw [hpoly]
    have hcop : ∀ a b : K, a ≠ b →
        IsCoprime (Polynomial.X + Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
      intro a b hab
      refine ⟨Polynomial.C (a - b)⁻¹, -Polynomial.C (a - b)⁻¹, ?_⟩
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      calc Polynomial.C (a - b)⁻¹ * (Polynomial.X + Polynomial.C a) +
            -Polynomial.C (a - b)⁻¹ * (Polynomial.X + Polynomial.C b)
          = Polynomial.C (a - b)⁻¹ * Polynomial.C (a - b) := by
              simp only [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have hs : ∀ a : ℕ, (Polynomial.X + Polynomial.C (a : K)).Separable := fun a => by
      simpa [sub_eq_add_neg] using Polynomial.separable_X_sub_C (x := -(a : K))
    have hcop_nat : ∀ a b : ℕ, a ≠ b →
        IsCoprime (Polynomial.X + Polynomial.C (a : K)) (Polynomial.X + Polynomial.C (b : K)) :=
      fun a b hab => hcop (a : K) (b : K) (Nat.cast_injective.ne hab)
    have hrew : Polynomial.X * (Polynomial.X + Polynomial.C (1 : K)) *
        (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3) =
        (Polynomial.X + Polynomial.C ((0 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((1 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((2 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((3 : ℕ) : K)) := by simp
    rw [hrew]
    have h01 : ((Polynomial.X + Polynomial.C ((0 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((1 : ℕ) : K))).Separable :=
      (hs 0).mul (hs 1) (hcop_nat 0 1 (by decide))
    have h012 : ((Polynomial.X + Polynomial.C ((0 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((1 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((2 : ℕ) : K))).Separable :=
      h01.mul (hs 2) ((hcop_nat 0 2 (by decide)).mul_left (hcop_nat 1 2 (by decide)))
    have hcop012_3 : IsCoprime ((Polynomial.X + Polynomial.C ((0 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((1 : ℕ) : K)) *
        (Polynomial.X + Polynomial.C ((2 : ℕ) : K)))
        (Polynomial.X + Polynomial.C ((3 : ℕ) : K)) :=
      ((hcop_nat 0 3 (by decide)).mul_left (hcop_nat 1 3 (by decide))).mul_left
        (hcop_nat 2 3 (by decide))
    exact h012.mul (hs 3) hcop012_3
  have hcg := coeff_four_and_gt_pencilUniv Bwit 1 0
  have hc4 : (pencilUniv Bwit 1 0).coeff 4 ≠ 0 := by
    rw [hcg.1]; show (1 : Matrix (Fin 4) (Fin 4) K).det ≠ 0; simp
  have ⟨hd4, hd3⟩ := natDegree_and_deriv_of_coeff_four hc4 hcg.2
  have hres_ne : res4 (pencilUniv Bwit 1 0) ≠ 0 := by
    intro hres0
    have hres_eq : res4 (pencilUniv Bwit 1 0) =
        Polynomial.resultant (pencilUniv Bwit 1 0) (pencilUniv Bwit 1 0).derivative
          (pencilUniv Bwit 1 0).natDegree (pencilUniv Bwit 1 0).derivative.natDegree := by
      unfold res4; rw [hd4, hd3]
    rw [hres_eq, Polynomial.resultant_eq_zero_iff] at hres0
    exact hres0.2 hsep
  rw [hdet1, one_mul, hres] at he
  exact hres_ne he

lemma eval_coeffs_eq_zero_of_sameProjVanishingSet
    (A : Fin 4 → Matrix (Fin 4) (Fin 4) K)
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) K)
    (G : Matrix (Fin 4) (Fin 3) K)
    (s : ℕ) (Q : MvPolynomial (Fin 15) K)
    (hQhom : Q.IsHomogeneous s)
    (hQvan : ∀ G' : Matrix (Fin 4) (Fin 3) K,
      eval (coeffsOf (pencilDetPoly (restrictPencil A G'))) Q = 0)
    (hD : eval (fun t => B t.1 t.2.1 t.2.2) (DPoly (K := K)) ≠ 0)
    (hsame : SameProjVanishingSet (pencilDetPoly B) (pencilDetPoly (restrictPencil A G))) :
    eval (coeffsOf (pencilDetPoly B)) Q = 0 := by
  classical
  let GB := restrictPencil A G
  let f := pencilDetPoly B
  let g := pencilDetPoly GB
  let cf : K := (B 0).det
  let cg : K := (GB 0).det
  let evB : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K →+* K :=
    eval (fun t => B t.1 t.2.1 t.2.2)
  rw [DPoly, map_mul] at hD
  have hcf_ne : cf ≠ 0 := by
    have h1 : evB (BGen 0).det ≠ 0 := left_ne_zero_of_mul hD
    rw [RingHom.map_det] at h1
    have hmap : evB.mapMatrix (BGen 0) = B 0 := by ext p q; simp [BGen, evB]
    rwa [hmap] at h1
  have hdres_ne : res4 (pencilUniv B 1 0) ≠ 0 := by
    have h1 : evB DRes ≠ 0 := right_ne_zero_of_mul hD
    rw [DRes, ← res4_map, pencilUniv_map] at h1
    have hmap : (fun j => (BGen j).map evB) = B := by funext j; ext p q; simp [BGen, evB]
    simpa [hmap] using h1
  let qB : MvPolynomial (Fin 2) K :=
    res4 (pencilUniv (fun j => (B j).map C) (X 0) (X 1))
  let rB : MvPolynomial (Fin 3) K := rename ![1, 2] qB
  have hrB_ne : rB ≠ 0 := by
    intro h0
    have he := congr_arg (eval ![0, 1, 0]) h0
    rw [map_zero, eval_rename] at he
    have hcomp : (![0, 1, 0] : Fin 3 → K) ∘ ![1, 2] = ![1, 0] := by
      funext i; fin_cases i <;> simp
    rw [hcomp] at he
    have h1 : eval ![1, 0] (res4 (pencilUniv (fun j => (B j).map C) (X 0) (X 1))) = 0 := he
    rw [← res4_map, pencilUniv_map] at h1
    have hmap : (fun j => ((B j).map C).map (eval ![1, 0])) = B := by
      funext j; ext p q; simp
    rw [hmap] at h1
    exact hdres_ne (by simpa using h1)
  have hmul_zero : (C cf * g - C cg * f) * X 1 * rB = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_sub, eval_C, eval_X, map_zero]
    by_cases hx1 : x 1 = 0
    · simp [hx1]
    by_cases hqr : eval x rB = 0
    · simp [hqr]
    suffices hdiff : cf * eval x g - cg * eval x f = 0 by simp [hdiff]
    have hres_x : res4 (pencilUniv B (x 1) (x 2)) ≠ 0 := by
      have hcomp : x ∘ ![1, 2] = ![x 1, x 2] := by funext i; fin_cases i <;> simp
      change eval x (rename ![1, 2] qB) ≠ 0 at hqr
      rw [eval_rename, hcomp] at hqr
      change eval ![x 1, x 2] (res4 (pencilUniv (fun j => (B j).map C) (X 0) (X 1))) ≠ 0 at hqr
      rw [← res4_map, pencilUniv_map] at hqr
      have hmap : (fun j => ((B j).map C).map (eval ![x 1, x 2])) = B := by
        funext j; ext p q; simp
      rw [hmap] at hqr
      simpa using hqr
    let p : Polynomial K := pencilUniv B (x 1) (x 2)
    let q : Polynomial K := pencilUniv GB (x 1) (x 2)
    have hpcg := coeff_four_and_gt_pencilUniv B (x 1) (x 2)
    have hqcg := coeff_four_and_gt_pencilUniv GB (x 1) (x 2)
    have hpc4 : p.coeff 4 ≠ 0 := by rwa [hpcg.1]
    have ⟨hp4, hpd3⟩ := natDegree_and_deriv_of_coeff_four hpc4 hpcg.2
    have hsep : p.Separable := by
      by_contra hnot
      have hres_eq : res4 p = Polynomial.resultant p p.derivative p.natDegree p.derivative.natDegree := by
        unfold res4; rw [hp4, hpd3]
      exact hres_x (hres_eq.trans (Polynomial.resultant_eq_zero_iff.mpr
        ⟨Or.inl (by intro h0; simp [h0] at hp4), hnot⟩))
    have hsplits : p.Splits := IsAlgClosed.splits p
    have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
    have hcard : p.roots.card = 4 := by
      rw [← hsplits.natDegree_eq_card_roots, hp4]
    let h : Polynomial K := Polynomial.C cf * q - Polynomial.C cg * p
    have hh_zero : h = 0 := by
      by_contra hne
      have hh_deg : h.natDegree < 4 := by
        have hle : h.natDegree ≤ 3 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
          simp only [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hi4 : i = 4
          · subst hi4; rw [hpcg.1, hqcg.1]; ring
          · rw [hpcg.2 i (by omega), hqcg.2 i (by omega)]; ring
        omega
      have hsub : p.roots ≤ h.roots := by
        rw [Multiset.le_iff_subset hnodup]
        intro r hr
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        have hr0 : p.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
        have hf0 : eval ![r, x 1, x 2] f = 0 := by rwa [← eval_pencilUniv]
        have hne_vec : (![r, x 1, x 2] : Fin 3 → K) ≠ 0 := by
          intro hv; exact hx1 (by simpa using congr_fun hv 1)
        have hg0 : q.eval r = 0 := by rw [eval_pencilUniv]; exact (hsame _ hne_vec).mp hf0
        simp [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hr0, hg0]
      have hle_card : 4 ≤ h.roots.card := by
        calc 4 = p.roots.card := hcard.symm
          _ ≤ h.roots.card := Multiset.card_le_card hsub
      exact not_lt_of_ge (hle_card.trans (Polynomial.card_roots' h)) hh_deg
    have hvec_x : (![x 0, x 1, x 2] : Fin 3 → K) = x := by
      funext i; fin_cases i <;> simp
    have hev := congr_arg (Polynomial.eval (x 0)) hh_zero
    simp only [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, p, q, eval_pencilUniv, hvec_x] at hev
    exact hev
  have hX1_ne : (X 1 : MvPolynomial (Fin 3) K) ≠ 0 := by
    intro h0; have := congr_arg (eval (fun _ => (1 : K))) h0; simp at this
  have hprop : C cf * g = C cg * f := by
    have h1 := (mul_eq_zero.mp hmul_zero).resolve_right hrB_ne
    have h2 := (mul_eq_zero.mp h1).resolve_right hX1_ne
    exact sub_eq_zero.mp h2
  have hcg_ne : cg ≠ 0 := by
    intro hcg0
    rw [hcg0, map_zero, zero_mul] at hprop
    have hg0 : g = 0 := (mul_eq_zero.mp hprop).resolve_left (by simpa [C_eq_zero] using hcf_ne)
    have hf1 : eval ![1, 0, 0] f = cf := by
      rw [← eval_pencilUniv]
      have hp0 : pencilUniv B 0 0 = Polynomial.C cf * Polynomial.X ^ 4 := by
        unfold pencilUniv
        have hm : (Matrix.of fun p q : Fin 4 =>
            Polynomial.C (B 0 p q) * Polynomial.X + Polynomial.C (0 * B 1 p q + 0 * B 2 p q)) =
            (B 0).map (fun r => Polynomial.C r * Polynomial.X) := by
          ext p q; simp
        rw [hm, Matrix.det_apply, show cf = (B 0).det from rfl, Matrix.det_apply,
          map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [show (Equiv.Perm.sign τ) • ∏ i : Fin 4, (B 0).map (fun r => Polynomial.C r * Polynomial.X) (τ i) i =
            ((Equiv.Perm.sign τ : ℤ) : Polynomial K) *
              ∏ i : Fin 4, (Polynomial.C (B 0 (τ i) i) * Polynomial.X) from zsmul_eq_mul _ _]
        rw [show (Equiv.Perm.sign τ) • ∏ i : Fin 4, B 0 (τ i) i =
            ((Equiv.Perm.sign τ : ℤ) : K) * ∏ i : Fin 4, B 0 (τ i) i from zsmul_eq_mul _ _]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          map_mul, map_intCast, map_prod]
        ring
      rw [hp0]; simp
    have hne1 : (![1, 0, 0] : Fin 3 → K) ≠ 0 := by
      intro hv; exact one_ne_zero (α := K) (by simpa using congr_fun hv 0)
    have hg1 : eval ![1, 0, 0] g = 0 := by simp [hg0]
    exact hcf_ne (hf1 ▸ (hsame _ hne1).mpr hg1)
  have hcoeffs : cg • coeffsOf f = cf • coeffsOf g := by
    funext m
    have hc := congr_arg (coeff (monomExp m)) hprop
    simpa [coeff_C_mul, coeffsOf, Pi.smul_apply, smul_eq_mul] using hc.symm
  have hscale : cg ^ s * eval (coeffsOf f) Q = cf ^ s * eval (coeffsOf g) Q := by
    rw [← eval_homog_smul hQhom, ← eval_homog_smul hQhom, hcoeffs]
  rw [hQvan G, mul_zero] at hscale
  exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero s hcg_ne)

end ResultantAndProportional

lemma disproof_for
    (h : ∃ A : Fin 4 → Matrix (Fin 4) (Fin 4) K,
      (∀ i : Fin 4, IsUnit (A i).det) ∧
      ∃ P : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K,
        P ≠ 0 ∧
        ∀ B : Fin 3 → Matrix (Fin 4) (Fin 4) K,
          eval (fun t => B t.1 t.2.1 t.2.2) P ≠ 0 →
          pencilDetPoly B ≠ 0 →
          IsDetLinearSection A B) : False := by
  rcases h with ⟨A, _hA, P, hPne, hP⟩
  let GGen : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4 × Fin 3) K) :=
    Matrix.of fun i j => X (i, j)
  let gGen : Fin 15 → MvPolynomial (Fin 4 × Fin 3) K :=
    coeffsOf (pencilDetPoly (restrictPencil (fun i => (A i).map C) GGen))
  have hgHom : ∀ m : Fin 15, (gGen m).IsHomogeneous 4 := by
    refine isHomogeneous_coeffsOf_pencilDetPoly _ fun j p q => ?_
    simp only [restrictPencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, GGen, Matrix.of_apply]
    refine isHomogeneous_sum _ _ _ fun i _ => ?_
    have hc := (isHomogeneous_C (Fin 4 × Fin 3) (A i p q)).mul
      (isHomogeneous_X K (i, j))
    rw [zero_add, mul_comm] at hc
    exact hc
  rcases exists_homog_vanishing_on_g gGen hgHom with ⟨s, Q, hQne, hQhom, hQvan_gen⟩
  have hQvan : ∀ G : Matrix (Fin 4) (Fin 3) K,
      eval (coeffsOf (pencilDetPoly (restrictPencil A G))) Q = 0 := by
    intro G
    let evG : MvPolynomial (Fin 4 × Fin 3) K →+* K := eval (fun t => G t.1 t.2)
    have h0 := congr_arg evG hQvan_gen
    rw [map_zero] at h0
    have hcomp : ∀ R : MvPolynomial (Fin 15) K,
        evG (aeval gGen R) = eval (fun m => evG (gGen m)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp [evG, algebraMap_eq]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    rw [hcomp] at h0
    have hg_eq : (fun m => evG (gGen m)) =
        coeffsOf (pencilDetPoly (restrictPencil A G)) := by
      funext m
      rw [← coeffsOf_map evG, map_pencilDetPoly]
      congr 2
      ext j p q
      simp [evG, restrictPencil, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        GGen, map_sum, map_mul]
    rwa [hg_eq] at h0
  let QComp : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K :=
    aeval (coeffsOf (pencilDetPoly (BGen (K := K)))) Q
  have hQComp_ne : QComp ≠ 0 := aeval_coeffsGen_ne_zero Q hQne
  have hprod_ne : P * (DPoly (K := K)) * QComp ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPne (DPoly_ne_zero (K := K))) hQComp_ne
  have hex : ∃ b : Fin 3 × Fin 4 × Fin 4 → K,
      eval b (P * (DPoly (K := K)) * QComp) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod_ne (MvPolynomial.funext fun b => by rw [hall b, map_zero])
  rcases hex with ⟨b, hb⟩
  let B : Fin 3 → Matrix (Fin 4) (Fin 4) K := fun j => Matrix.of fun p q => b (j, p, q)
  have hbeq : (fun t : Fin 3 × Fin 4 × Fin 4 => B t.1 t.2.1 t.2.2) = b := rfl
  simp only [map_mul] at hb
  have hPB : eval b P ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hb)
  have hDB : eval b (DPoly (K := K)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
  have hQB : eval b QComp ≠ 0 := right_ne_zero_of_mul hb
  have hdet0_ne : (B 0).det ≠ 0 := by
    have h1 : eval b (BGen (K := K) 0).det ≠ 0 :=
      left_ne_zero_of_mul (by simpa [DPoly, map_mul] using hDB)
    rw [RingHom.map_det] at h1
    have hmap : (eval b).mapMatrix (BGen (K := K) 0) = B 0 := by
      ext p q; simp [BGen, B]
    rwa [hmap] at h1
  have hBpoly_ne : pencilDetPoly B ≠ 0 := by
    intro h0
    have he := congr_arg (eval ![1, 0, 0]) h0
    rw [map_zero, ← eval_pencilUniv] at he
    have hp0 : pencilUniv B 0 0 = Polynomial.C (B 0).det * Polynomial.X ^ 4 := by
      unfold pencilUniv
      have hm : (Matrix.of fun p q : Fin 4 =>
          Polynomial.C (B 0 p q) * Polynomial.X + Polynomial.C (0 * B 1 p q + 0 * B 2 p q)) =
          (B 0).map (fun r => Polynomial.C r * Polynomial.X) := by
        ext p q; simp
      rw [hm, Matrix.det_apply, Matrix.det_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [show (Equiv.Perm.sign τ) • ∏ i : Fin 4, (B 0).map (fun r => Polynomial.C r * Polynomial.X) (τ i) i =
          ((Equiv.Perm.sign τ : ℤ) : Polynomial K) *
            ∏ i : Fin 4, (Polynomial.C (B 0 (τ i) i) * Polynomial.X) from zsmul_eq_mul _ _]
      rw [show (Equiv.Perm.sign τ) • ∏ i : Fin 4, B 0 (τ i) i =
          ((Equiv.Perm.sign τ : ℤ) : K) * ∏ i : Fin 4, B 0 (τ i) i from zsmul_eq_mul _ _]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        map_mul, map_intCast, map_prod]
      ring
    rw [hp0] at he
    simp at he
    exact hdet0_ne he
  rcases hP B (by rwa [hbeq]) hBpoly_ne with ⟨G, _hrank, hsame⟩
  have hzero := eval_coeffs_eq_zero_of_sameProjVanishingSet A B G s Q hQhom hQvan (by rwa [hbeq]) hsame
  have hQB_eq : eval b QComp = eval (coeffsOf (pencilDetPoly B)) Q := by
    let evB : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K →+* K := eval b
    have hcomp : ∀ R : MvPolynomial (Fin 15) K,
        evB (aeval (coeffsOf (pencilDetPoly (BGen (K := K)))) R) =
          eval (fun m => evB (coeffsOf (pencilDetPoly (BGen (K := K))) m)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp [evB, algebraMap_eq]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    rw [show eval b QComp = evB QComp from rfl, hcomp]
    have hfun : (fun m => evB (coeffsOf (pencilDetPoly (BGen (K := K))) m)) =
        coeffsOf (pencilDetPoly B) := by
      funext m
      rw [← coeffsOf_map evB, map_pencilDetPoly]
      congr 2
      ext j p q
      simp [evB, BGen, B]
    rw [hfun]
  rw [hQB_eq] at hQB
  exact hQB hzero

end OMA.P_mo_390994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390994.main) := by
  intro hmain
  exact OMA.P_mo_390994.disproof_for (hmain (AlgebraicClosure ℚ) 4 3 (by decide) (by decide))
