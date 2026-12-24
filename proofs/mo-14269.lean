import OMAStatements.S_mo_14269
import Mathlib

open OMA.S_mo_14269
open Complex

namespace OMA.P_mo_14269

lemma symbol_square (x : Fin 3 → ℝ) :
    diracSymbol x * diracSymbol x =
      ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (conv => simp [diracSymbol, pauli, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]) <;> (try trivial) <;>
    push_cast <;> ring_nf <;> (conv => simp [Complex.I_sq]) <;> (try trivial) <;> ring

lemma spectrum (x : Fin 3 → ℝ) :
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    (∀ (c : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      Matrix.mulVec (diracSymbol x) v = c • v → c = (r : ℂ) ∨ c = -(r : ℂ)) ∧
    (∃ (vp vm : Fin 2 → ℂ), vp ≠ 0 ∧ vm ≠ 0 ∧
      star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
      Matrix.mulVec (diracSymbol x) vp = (r : ℂ) • vp ∧
      Matrix.mulVec (diracSymbol x) vm = -(r : ℂ) • vm) := by
  dsimp only
  set r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  have hr : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : (r : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 := by
    exact_mod_cast hr
  constructor
  · intro c v hv he
    have hh := congrArg (Matrix.mulVec (diracSymbol x)) he
    rw [Matrix.mulVec_mulVec, symbol_square, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, he, smul_smul] at hh
    have hn : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    obtain ⟨i, hi⟩ := hn
    have hh' := congrFun hh i
    simp only [Pi.smul_apply, smul_eq_mul] at hh'
    have h := mul_right_cancel₀ hi hh'
    have hp : (c - (r : ℂ)) * (c + (r : ℂ)) = 0 := by
      push_cast at h
      linear_combination -hc - h
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · by_cases hz : r + x 2 = 0
    · have hz' : x 2 = -r := by linarith
      have heq := hr
      rw [hz', neg_sq] at heq
      have hx : x 0 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [heq, sq_nonneg (x 0), sq_nonneg (x 1)])
      have hy : x 1 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [heq, sq_nonneg (x 0), sq_nonneg (x 1)])
      refine ⟨![0, 1], ![1, 0], ?_, ?_, by simp, ?_, ?_⟩
      · intro h
        simpa using congrFun h 1
      · intro h
        simpa using congrFun h 0
      all_goals
        funext i
        fin_cases i <;> (conv => simp [diracSymbol, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, hx, hy, hz']) <;> (try trivial)
    · have hn : (r : ℂ) + (x 2 : ℂ) ≠ 0 := by exact_mod_cast hz
      refine ⟨![(r : ℂ) + x 2, (x 0 : ℂ) + I * x 1],
        ![-((x 0 : ℂ) - I * x 1), (r : ℂ) + x 2], ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hn (by simpa using congrFun h 0)
      · intro h
        exact hn (by simpa using congrFun h 1)
      · (conv => simp [Complex.star_def]) <;> ring
      all_goals
        funext i
        fin_cases i <;> (conv => simp [diracSymbol, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]) <;> (try trivial) <;>
          ring_nf <;> first | linear_combination hc + (x 1 : ℂ)^2 * Complex.I_sq |
            linear_combination -hc - (x 1 : ℂ)^2 * Complex.I_sq

lemma fourier (a : Fin 3 → ℝ) (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    spinCDirac (fun _ => a) (fourierSpinor k v) x =
      fourierSpinor k (Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v) x := by
  have h (j : Fin 3) (i : Fin 2) : partialDeriv j (fourierSpinor k v) x i =
      (Complex.exp (I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) * (I * (k j : ℂ))) * v i := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (x j) := by
      simpa using (hasDerivAt_id (x j)).ofReal_comp
    have hd (l : Fin 3) : HasDerivAt
        (fun t : ℝ => ((k l : ℝ) * Function.update x j t l : ℂ))
        (if l = j then (k j : ℂ) else 0) (x j) := by
      by_cases hl : l = j
      · subst l
        simpa [Function.update_self] using ht.const_mul (k j : ℂ)
      · simpa [Function.update_of_ne hl, hl] using
          (hasDerivAt_const (x j) ((k l : ℝ) * x l : ℂ))
    have hs := (hd 0).add ((hd 1).add (hd 2))
    have hd' : HasDerivAt (fun t : ℝ =>
        I * ∑ l : Fin 3, ((k l : ℝ) * Function.update x j t l : ℂ))
        (I * (k j : ℂ)) (x j) := by
      fin_cases j <;> simpa [Fin.sum_univ_succ] using hs.const_mul I
    simpa [partialDeriv, fourierSpinor, Pi.smul_apply, smul_eq_mul, Function.update_eq_self]
      using (hd'.cexp.mul_const (v i)).deriv
  funext i
  fin_cases i <;>
    (conv => simp [spinCDirac, fourierSpinor, h, diracSymbol, pauli, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]) <;> (try trivial) <;>
    push_cast <;> ring_nf <;> (conv => simp [Complex.I_sq]) <;> (try trivial) <;> ring

lemma gauge (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ)
    (hφ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
    (hψ : ∀ (j : Fin 3) (a : Fin 2),
      DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
    spinCDirac (fun y j => α y j + dφ j)
      (fun y => Complex.exp (-I * (φ y : ℂ)) • ψ y) x =
      Complex.exp (-I * (φ x : ℂ)) • spinCDirac α ψ x := by
  have h (j : Fin 3) (i : Fin 2) :
      partialDeriv j (fun y => Complex.exp (-I * (φ y : ℂ)) • ψ y) x i =
        Complex.exp (-I * (φ x : ℂ)) * (-I * (dφ j : ℂ)) * ψ x i +
        Complex.exp (-I * (φ x : ℂ)) * partialDeriv j ψ x i := by
    simpa [partialDeriv, Pi.smul_apply, smul_eq_mul, Function.update_eq_self] using!
      (((hφ j).ofReal_comp.const_mul (-I)).cexp.mul (hψ j i).hasDerivAt).deriv
  have hv (j : Fin 3) :
      (-I) • partialDeriv j (fun y => Complex.exp (-I * (φ y : ℂ)) • ψ y) x +
          ((α x j + dφ j : ℝ) : ℂ) • (Complex.exp (-I * (φ x : ℂ)) • ψ x) =
      Complex.exp (-I * (φ x : ℂ)) •
        ((-I) • partialDeriv j ψ x + (α x j : ℂ) • ψ x) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, Complex.ofReal_add]
    ring_nf
    (conv => simp [Complex.I_sq]) <;> (first | trivial | ring)
  simp only [spinCDirac, hv, Matrix.mulVec_smul, Finset.smul_sum]

noncomputable def wave (k l : ℤ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (I * ((k : ℂ) * (x 1 : ℂ) + (l : ℂ) * (x 2 : ℂ)))

noncomputable def profile (k l : ℤ) (f g : ℝ → ℝ) (u v : ℝ → Fin 2 → ℂ) (t : ℝ) :
    Fin 2 → ℂ :=
  ![-I * v t 1 + (-I * ((k : ℂ) + f t)) * u t 1 + ((l : ℂ) + g t) * u t 0,
    -I * v t 0 + (I * ((k : ℂ) + f t)) * u t 0 - ((l : ℂ) + g t) * u t 1]

lemma action (k l : ℤ) (f g : ℝ → ℝ) (u v : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hu : ∀ i, HasDerivAt (fun t => u t i) (v (x 0) i) (x 0)) :
    spinCDirac (fun y => ![0, f (y 0), g (y 0)]) (fun y => wave k l y • u (y 0)) x =
      wave k l x • profile k l f g u v (x 0) := by
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h0 (i : Fin 2) : partialDeriv 0 (fun y => wave k l y • u (y 0)) x i =
      wave k l x * v (x 0) i := by
    simpa [partialDeriv, wave, Function.update_of_ne, Pi.smul_apply, smul_eq_mul] using
      ((hu i).const_mul (wave k l x)).deriv
  have h1 (i : Fin 2) : partialDeriv 1 (fun y => wave k l y • u (y 0)) x i =
      (wave k l x * (I * (k : ℂ))) * u (x 0) i := by
    simpa [partialDeriv, wave, Function.update_of_ne, Pi.smul_apply, smul_eq_mul] using
      (((((ht (x 1)).const_mul (k : ℂ)).add_const ((l : ℂ) * (x 2 : ℂ))).const_mul I).cexp.mul_const
        (u (x 0) i)).deriv
  have h2 (i : Fin 2) : partialDeriv 2 (fun y => wave k l y • u (y 0)) x i =
      (wave k l x * (I * (l : ℂ))) * u (x 0) i := by
    simpa [partialDeriv, wave, Function.update_of_ne, Pi.smul_apply, smul_eq_mul] using
      (((((ht (x 2)).const_mul (l : ℂ)).const_add ((k : ℂ) * (x 1 : ℂ))).const_mul I).cexp.mul_const
        (u (x 0) i)).deriv
  funext i
  fin_cases i <;>
    (conv => simp [spinCDirac, profile, pauli, Matrix.mulVec, dotProduct, h0, h1, h2,
      Fin.sum_univ_succ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]) <;> (try trivial) <;>
    ring_nf <;> (conv => simp [Complex.I_sq, Complex.I_pow_three]) <;> (try trivial) <;> ring

end OMA.P_mo_14269

open OMA.P_mo_14269

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_14269.main := by
  refine ⟨?_, ⟨fourier, spectrum⟩, gauge, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ⟨?_, symbol_square x⟩⟩
  · intro j
    fin_cases j <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      (conv => simp [pauli, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Fin.sum_univ_succ, Complex.I_mul_I]) <;> (try trivial)
  all_goals
    try
      ext a b
      fin_cases a <;> fin_cases b <;>
        (conv => simp [pauli, diracSymbol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul, Complex.star_def, Fin.sum_univ_succ, Complex.I_mul_I]) <;> (try trivial) <;> ring
  intro f g df dg k l u v w x hf hg hu hv
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (conv => simp [pauli, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.star_def]) <;> (try trivial) <;> ring
  · constructor
    · intro h
      have ha := congrFun (congrFun h 0) 0
      have hb := congrFun (congrFun h 0) 1
      simp [pauli, Matrix.sub_apply, smul_eq_mul, Complex.I_ne_zero] at ha hb
      exact ⟨ha, hb⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · change spinCDirac _ (spinCDirac _ (fun y => wave k l y • u (y 0))) x = _
    have hinner : spinCDirac (fun y => ![0, f (y 0), g (y 0)])
        (fun y => wave k l y • u (y 0)) =
        fun y => wave k l y • profile k l f g u v (y 0) :=
      funext fun y => action k l f g u v y (hu (y 0))
    rw [hinner]
    have da := (hf.ofReal_comp.const_add (k : ℂ))
    have db := (hg.ofReal_comp.const_add (l : ℂ))
    have h0 := (((hv 1).const_mul (-I)).add ((da.const_mul (-I)).mul (hu (x 0) 1))).add
      (db.mul (hu (x 0) 0))
    have h1 := (((hv 0).const_mul (-I)).add ((da.const_mul I).mul (hu (x 0) 0))).sub
      (db.mul (hu (x 0) 1))
    rw [action k l f g _ (fun _ => ![_, _]) x (fun i => by
      fin_cases i
      · exact h0
      · exact h1)]
    funext i
    fin_cases i <;>
      (conv => simp [profile, wave, pauli, Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_succ, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail]) <;> (try trivial) <;>
      ring_nf <;> (conv => simp [Complex.I_sq, Complex.I_pow_three]) <;> (try trivial) <;> ring
