import OMAReductions.R_arxiv_2611_22414_R2

/-! Integrating an independent rectangular Gaussian matrix on either end of a
fixed chain gives the same determinant average. Rotating the dimensions
therefore leaves the transform invariant. Put the least width at the input
and integrate that factor out. The remaining analytic task has one fewer
random matrix and a determinant raised to a power set by the least width.
Credit: @sknowledge1
-/

namespace OMA.R_arxiv_2611_22414_R2_H1_R1
open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators
open OMA.S_arxiv_2611_22414

/-- Gaussian endpoint integration. Both placements give the same Gram determinant. -/
def H1 : Prop :=
  ∀ (K : ℕ) (w : Fin (K+1) → ℕ) (b : ℕ) (t : ℝ) (_ht : 0 ≤ t),
    let L (D : Fin (K+2) → ℕ) := ∫ v, Real.exp (-t * squaredFrobenius (d := D) v) ∂(Measure.pi (fun _ : MatrixEntry D => gaussianReal 0 1))
    let J := ∫ v, (let A := prefixProduct (d := w) v K le_rfl
      ((Real.sqrt (1 + (2*t) • (A * A.transpose)).det)⁻¹)^b) ∂(Measure.pi (fun _ : MatrixEntry w => gaussianReal 0 1))
    L (Fin.cons b w) = J ∧ L (Fin.snoc (α := fun _ => ℕ) w b) = J

/-- Barnes evaluation of the shorter determinant average when the external
degree parameter is bounded by every remaining width. -/
def H2 : Prop :=
  ∀ (K : ℕ) (_hK : 1 ≤ K) (w : Fin (K+1) → ℕ) (b : ℕ) (_hb : 0 < b)
    (_hw : ∀ i, b ≤ w i) (t : ℝ) (_ht : 0 < t),
    let n := b
    let ν : Fin (K+1) → ℕ := fun j => w j - n
    (∫ v, (let A := prefixProduct (d := w) v K le_rfl
      ((Real.sqrt (1 + (2*t) • (A * A.transpose)).det)⁻¹)^b) ∂(Measure.pi (fun _ : MatrixEntry w => gaussianReal 0 1))) =
    let x := (2 : ℝ)^(K+1) * t
    let z (w : Fin n → ℝ) (i : Fin n) : ℂ := 1/8 + Complex.I * (w i : ℂ)
    let integrand (w : Fin n → ℝ) : ℂ :=
      (∏ i, (x : ℂ) ^ z w i * Complex.Gamma (1/2-z w i) *
        ∏ j, Complex.Gamma ((ν j : ℂ)/2 + z w i)) *
      ∏ i, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
        (Complex.Gamma ((z w i - z w k) + 1/2) / Complex.Gamma (z w i - z w k)) *
        (Complex.Gamma (-(z w i - z w k) + 1/2) / Complex.Gamma (-(z w i - z w k)))
    Real.Gamma (1/2)^n / ((n.factorial : ℝ) * gammaSuperfactorial n) *
      x ^ (-((n : ℝ) * (n+1) / 4)) /
      ((∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j : ℝ) + v) / 2)) * (2*Real.pi)^n) *
      (∫ w, integrand w).re

/-- Reindex both products over the complement of a distinguished width.
Replacing its factor by one also works when one of the other factors vanishes. -/
private lemma prod_complement {N : ℕ} {M : Type*} [CommMonoid M]
    (e : Equiv.Perm (Fin (N+1))) (m : Fin (N+1)) (h : e 0 = m) (f : Fin (N+1) → M) :
    (∏ i : Fin N, f (e i.succ)) = ∏ i : Fin N, f (m.succAbove i) := by
  let g (i : Fin (N+1)) := if i = m then 1 else f i
  have he (i : Fin N) : e i.succ ≠ m := by
    rw [← h]
    exact fun h0 => Fin.succ_ne_zero _ (e.injective h0)
  have P := Equiv.prod_comp e g
  rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove g m] at P
  simpa only [g,h,if_pos rfl,if_neg (he _),if_neg (Fin.succAbove_ne _ _),one_mul] using P

theorem main : H1 → H2 → OMA.R_arxiv_2611_22414_R2.H1 := by
  intro ends barnes N hN d hd m hm t ht
  cases N with
  | zero => omega
  | succ K =>
    let L (D : Fin (K+2) → ℕ) := ∫ v, Real.exp (-t * squaredFrobenius (d := D) v) ∂(Measure.pi (fun _ : MatrixEntry D => gaussianReal 0 1))
    let J (w : Fin (K+1) → ℕ) (b : ℕ) := ∫ v, (let A := prefixProduct (d := w) v K le_rfl
      ((Real.sqrt (1 + (2*t) • (A * A.transpose)).det)⁻¹)^b) ∂(Measure.pi (fun _ : MatrixEntry w => gaussianReal 0 1))
    have first (D : Fin (K+2) → ℕ) :
        L D = J (fun i => D i.succ) (D 0) := by
      have E := (ends K (fun i => D i.succ) (D 0) t ht.le).1
      change L (Fin.cons (D 0) (fun i => D i.succ)) = _ at E
      have en : Fin.cons (D 0) (fun i : Fin (K+1) => D i.succ) = D := by
        funext i
        induction i using Fin.cases <;> rfl
      rwa [en] at E
    have last (D : Fin (K+2) → ℕ) :
        L D = J (fun i => D i.castSucc) (D (Fin.last _)) := by
      have E := (ends K (fun i => D i.castSucc) (D (Fin.last _)) t ht.le).2
      have en : Fin.snoc (α:=fun _ => ℕ) (fun i => D i.castSucc) (D (Fin.last _)) = D := by
        funext i
        induction i using Fin.lastCases <;> simp
      change L _ = J _ _ at E
      rwa [en] at E
    have rotate (D : Fin (K+2) → ℕ) : L D = L (D ∘ finRotate (K+2)) := by
      rw [first D,last]
      have e : (fun i : Fin (K+1) => D (finRotate (K+2) i.castSucc)) = fun i => D i.succ :=
        funext fun i => congrArg D (finRotate_of_lt i.isLt)
      simp only [Function.comp_apply,finRotate_last,e]
    have many (k : ℕ) (D : Fin (K+2) → ℕ) : L D = L (D ∘ (finRotate (K+2))^[k]) := by
      induction k generalizing D with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ']
        exact (rotate D).trans (ih (D ∘ finRotate (K+2)))
    let e := finCycle m
    have he : e 0 = m := by simp [e]
    have cyclic : L d = L (d ∘ e) := by
      simpa only [e,finCycle_eq_finRotate_iterate] using many m.val d
    let w (i : Fin (K+1)) := d (e i.succ)
    have rotation : L d = J w (d m) := cyclic.trans (by simpa only [Function.comp_apply,he] using first (d ∘ e))
    have B := barnes K (by omega) w (d m) (hd m) (fun i => hm _) t ht
    dsimp only at B ⊢
    change L d = _
    rw [rotation]
    have pC (z : ℂ) :
        (∏ i, Complex.Gamma (((w i - d m : ℕ):ℂ)/2 + z)) =
        ∏ i, Complex.Gamma (((d (m.succAbove i) - d m : ℕ):ℂ)/2 + z) :=
      prod_complement e m he (fun k => Complex.Gamma (((d k - d m : ℕ):ℂ)/2 + z))
    have pR :
        (∏ i, ∏ v ∈ Finset.Icc 1 (d m), Real.Gamma ((((w i - d m : ℕ):ℝ) + v)/2)) =
        ∏ i, ∏ v ∈ Finset.Icc 1 (d m), Real.Gamma ((((d (m.succAbove i) - d m : ℕ):ℝ) + v)/2) :=
      prod_complement e m he (fun k => ∏ v ∈ Finset.Icc 1 (d m),
        Real.Gamma ((((d k - d m : ℕ):ℝ) + v)/2))
    simp_rw [pC,pR] at B
    exact B

end OMA.R_arxiv_2611_22414_R2_H1_R1
