import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib
/-! Uses: the affine Bézout bound by @ubuwaits, reused in the verified private files for #81080.H2 and #85687.H2. Target reduction #81951 by @bennybuoy. -/
noncomputable section

namespace Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ := not_forall.1 (mt PiLp.ext hne)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j)
      (factors j).choose_spec.2

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree), fun n hn f => ?_⟩
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

end Erdos101CurveIntersections
end

open Erdos101CurveIntersections MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro F G hF hdiv S hz
  obtain ⟨k,hk⟩ := interpolation S
  generalize hd : F.totalDegree = d
  generalize he : G.totalDegree = e
  have hG : G ≠ 0 := fun h => hdiv (h ▸ dvd_zero F)
  let f := multiples F (e+k) (d+e+k) (by omega)
  let g := multiples G (d+k) (d+e+k) (by omega)
  let j := multiples (F*G) k (d+e+k) (by rw [totalDegree_mul_of_isDomain hF.ne_zero hG]; omega)
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro _ ⟨⟨A,hA⟩,⟨B,rfl⟩⟩
    obtain ⟨R,hR⟩ := (hF.prime.dvd_mul.mp (Dvd.intro _ (congrArg Subtype.val hA) : F ∣ G * B.val)).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      omega
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change F*G*R = G*B.val
    rw [hR]; ring
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S (d+e+k)) := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨Q,rfl⟩ <;> refine LinearMap.mem_ker.mpr (funext fun p => ?_) <;>
      simp [f, g, multiples, evaluation, hz p p.2]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  rw [LinearMap.finrank_range_of_inj (f := f) fun A B he => Subtype.ext (mul_left_cancel₀ hF.ne_zero (congrArg Subtype.val he)),
    LinearMap.finrank_range_of_inj (f := g) fun A B he => Subtype.ext (mul_left_cancel₀ hG (congrArg Subtype.val he))] at hsum
  have heval := (evaluation S (d+e+k)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk _ (by omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  linarith [(Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j), Submodule.finrank_mono hker, twice_dimension (e+k), twice_dimension (d+k), twice_dimension (d+e+k), twice_dimension k]
