import OMAReductions.R_arxiv_1812_06288_R1
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Instances.Rat
import Mathlib.Algebra.Order.Group.Abs

-- Step arxiv-1812.06288.R1.H1: hypothesis H1 of reduction arxiv-1812.06288.R1
-- Credit: @bigfish170
-- Rational linear functionals approximating a real one on finitely many strict signs.

open Module

/-- Componentwise rational approximation of a real vector. -/
private lemma exists_rat_approx_vec {n : ℕ} (v : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin n → ℚ, ∀ i, |(a i : ℝ) - v i| < ε := by
  choose a ha using fun i =>
    exists_rat_btwn (show v i - ε < v i + ε by linarith)
  refine ⟨a, fun i => ?_⟩
  rw [abs_lt]
  constructor <;> linarith [ha i]

/-- From a ℚ-basis and rational values on basis vectors, build `W →ₗ[ℚ] ℚ`. -/
private noncomputable def constrRat {W : Type} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (b : Basis (Fin n) ℚ W) (a : Fin n → ℚ) : W →ₗ[ℚ] ℚ :=
  b.constr ℚ a

private lemma constrRat_apply {W : Type} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (b : Basis (Fin n) ℚ W) (a : Fin n → ℚ) (i : Fin n) :
    constrRat b a (b i) = a i := by
  simp [constrRat]

/-- If `f` is positive on a nonempty finite set, a rational approximation of its
basis values preserves those strict signs. -/
private lemma exists_rat_linear_approx_of_pos {W : Type}
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (f : W →ₗ[ℚ] ℝ) (S : Finset W)
    (hS : ∃ s ∈ S, 0 < f s) :
    ∃ q : W →ₗ[ℚ] ℚ, ∀ s ∈ S, 0 < f s → 0 < q s := by
  classical
  let b := Module.finBasis ℚ W
  let Spos := S.filter (fun s => 0 < f s)
  have hSpos : Spos.Nonempty := by
    obtain ⟨s, hs, hf⟩ := hS
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hf⟩⟩
  let vals := Spos.image f
  have hvals : vals.Nonempty := hSpos.image f
  let m := vals.min' hvals
  have hm_pos : 0 < m := by
    have hm_mem : m ∈ vals := Finset.min'_mem vals hvals
    rcases Finset.mem_image.mp hm_mem with ⟨s, hs, hsm⟩
    have hfs : 0 < f s := (Finset.mem_filter.mp hs).2
    rwa [hsm] at hfs
  have hm_le : ∀ s ∈ Spos, m ≤ f s := by
    intro s hs
    exact Finset.min'_le vals (f s) (Finset.mem_image_of_mem f hs)
  let B : ℝ := ∑ s ∈ Spos, ∑ i, |(b.repr s i : ℝ)|
  have hterm_nonneg : ∀ s ∈ Spos, 0 ≤ ∑ i, |(b.repr s i : ℝ)| := by
    intro s hs
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg hterm_nonneg
  have hsum_abs_le : ∀ s ∈ Spos, ∑ i, |(b.repr s i : ℝ)| ≤ B := by
    intro s hs
    dsimp [B]
    exact Finset.single_le_sum hterm_nonneg hs
  have hε : 0 < m / (2 * (B + 1)) := by
    apply div_pos hm_pos
    nlinarith
  let v : Fin (Module.finrank ℚ W) → ℝ := fun i => f (b i)
  obtain ⟨a, ha⟩ := exists_rat_approx_vec (n := Module.finrank ℚ W) v hε
  refine ⟨constrRat b a, ?_⟩
  intro s hsS hfs
  have hs : s ∈ Spos := Finset.mem_filter.mpr ⟨hsS, hfs⟩
  have hms : m ≤ f s := hm_le s hs
  have hf_sum : f s = ∑ i, (b.repr s i : ℝ) * f (b i) := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Rat.smul_def]
  have hq_sum : (constrRat b a s : ℝ) = ∑ i, (b.repr s i : ℝ) * (a i : ℝ) := by
    simp [constrRat, Basis.constr_apply_fintype, Basis.equivFun_apply, smul_eq_mul]
  have hdiff_sum : (constrRat b a s : ℝ) - f s =
      ∑ i, (b.repr s i : ℝ) * ((a i : ℝ) - f (b i)) := by
    rw [hq_sum, hf_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hq_f_close : |(constrRat b a s : ℝ) - f s| < m := by
    rw [hdiff_sum]
    calc
      |∑ i, (b.repr s i : ℝ) * ((a i : ℝ) - f (b i))|
          ≤ ∑ i, |(b.repr s i : ℝ) * ((a i : ℝ) - f (b i))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |(b.repr s i : ℝ)| * |(a i : ℝ) - f (b i)| := by
            simp [abs_mul]
      _ ≤ ∑ i, |(b.repr s i : ℝ)| * (m / (2 * (B + 1))) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (ha i).le (abs_nonneg _)
      _ = (∑ i, |(b.repr s i : ℝ)|) * (m / (2 * (B + 1))) := by
            rw [Finset.sum_mul]
      _ ≤ B * (m / (2 * (B + 1))) := by
            exact mul_le_mul_of_nonneg_right (hsum_abs_le s hs) hε.le
      _ < m := by
            have hB1 : 0 < B + 1 := by linarith
            rw [← mul_div_assoc]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))]
            nlinarith [mul_pos hm_pos (by linarith : (0 : ℝ) < B + 2)]
  have hq_pos_real : (0 : ℝ) < (constrRat b a s : ℝ) := by
    have h := abs_lt.mp hq_f_close
    linarith [h.1, hms]
  exact (Rat.cast_pos (K := ℝ)).mp hq_pos_real

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H1 := by
  intro W _ _ _ f S
  by_cases hS : ∃ s ∈ S, 0 < f s
  · exact exists_rat_linear_approx_of_pos f S hS
  · refine ⟨0, ?_⟩
    intro s hs hf
    exact (hS ⟨s, hs, hf⟩).elim
