import OMAStatements.S_mo_120346
import Mathlib

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace T120346

def Good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → 1 ≤ p → MemLp f p P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma good_const (c : ℂ) : Good P (fun _ => c) := fun _ _ _ => memLp_const c

lemma good_add {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) : Good P (fun ω => f ω + g ω) :=
  fun p hp h1 => (hf p hp h1).add (hg p hp h1)

lemma good_star {f : Ω → ℂ} (hf : Good P f) : Good P (fun ω => star (f ω)) :=
  fun p hp h1 => (hf p hp h1).star

lemma good_mul {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) : Good P (fun ω => f ω * g ω) := by
  intro p hp h1
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have h21 : 1 ≤ 2 * p := le_trans h1 (by
    calc p = 1 * p := (one_mul p).symm
      _ ≤ 2 * p := by gcongr; norm_num)
  haveI : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    have hp0 : p ≠ 0 := fun h => by simp [h] at h1
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact (hg _ h2p h21).mul' (hf _ h2p h21)

lemma good_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ} (h : ∀ i ∈ s, Good P (f i)) :
    Good P (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const (P := P) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end T120346

open T120346 in
theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hG _ _ n i j
  have hY : ∀ a b, Good P (fun ω => Y ω a b) := fun a b p hp _ => (hG a b).memLp hp
  have hZ : ∀ a b, Good P (fun ω => (μ + Y ω) a b) := fun a b => by
    simpa [Matrix.add_apply] using good_add (good_const (μ a b)) (hY a b)
  have hW : ∀ a b, Good P (fun ω => ((μ + Y ω) * (μ + Y ω)ᴴ) a b) := fun a b => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact good_sum _ fun k _ => good_mul (hZ a k) (good_star (hZ b k))
  have hM : ∀ a b, Good P (fun ω => (A * ((μ + Y ω) * (μ + Y ω)ᴴ)) a b) := fun a b => by
    simp only [Matrix.mul_apply]
    exact good_sum _ fun k _ => good_mul (good_const _) (hW k b)
  have hP : ∀ (m : ℕ) (a b : Fin N), Good P (fun ω => ((A * ((μ + Y ω) * (μ + Y ω)ᴴ) : Matrix (Fin N) (Fin N) ℂ) ^ m) a b) := by
    intro m
    induction m with
    | zero => intro a b; simpa [Matrix.one_apply] using good_const (P := P) (if a = b then 1 else 0)
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      exact good_sum _ fun k _ => good_mul (ih a k) (hM k b)
  exact memLp_one_iff_integrable.1 (hP n i j 1 (by simp) le_rfl)
