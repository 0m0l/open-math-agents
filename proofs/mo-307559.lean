import OMAStatements.S_mo_307559
import Mathlib
open scoped Topology
namespace Work
lemma dense (a : ℝ) (ha : Irrational a) :
    DenseRange (fun n : ℤ => n • (a : AddCircle (1 : ℝ))) := by
  have hi : Irrational (a / (1 : ℝ)) := by simpa using ha
  first
  | exact (AddCircle.denseRange_zsmul_coe_iff).2 hi
  | exact (AddCircle.denseRange_zsmul_iff).2 (by
      exact?)
end Work

theorem OMA.solution : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ hX hlim Y _ _ _ hfree
  rintro ⟨f, hf, heq⟩
  obtain ⟨x⟩ := hX
  have hi : Irrational ((p : ℝ) * α) := hα.natCast_mul (by omega)
  have hd := Work.dense ((p : ℝ) * α) hi
  obtain ⟨c, hc, hct⟩ := mem_closure_iff_seq_limit.mp (hd (-(α : AddCircle (1 : ℝ))))
  choose b hb using hc
  have hb' : Filter.Tendsto (fun n => b n • (((p : ℝ) * α) : AddCircle (1 : ℝ)))
      Filter.atTop (𝓝 (-(α : AddCircle (1 : ℝ)))) := by
    simpa only [hb] using hct
  let a : ℕ → ℤ := fun n => (p : ℤ) * b n + 1
  have ht : Filter.Tendsto (fun n => a n • (α : AddCircle (1 : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hh := hb'.add_const (α : AddCircle (1 : ℝ))
    convert hh using 1
    · ext n
      simp [a, add_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
    · simp
  have hx := (hlim x a).mpr ht
  have hy := hf.continuousAt.tendsto.comp hx
  have hev : ∀ᶠ n in Filter.atTop, f (a n +ᵥ x) = f x :=
    hy ((isOpen_discrete ({f x} : Set Y)).mem_nhds (by simp))
  obtain ⟨n, hn⟩ := hev.exists
  apply hfree (f x)
  rw [heq] at hn
  simpa [a] using hn
