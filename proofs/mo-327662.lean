import OMAStatements.S_mo_327662
import Mathlib

open Filter MeasureTheory in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ hp a b X P hmesh h
  have key : ∀ t1 t2 : (n : ℕ) → (P n).Tags, ∀ I1 I2 : Lp ℝ p μ,
      Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P n) (t1 n)) atTop (𝓝 I1) →
      Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P n) (t2 n)) atTop (𝓝 I2) → I1 = I2 := by
    intro t1 t2 I1 I2 h1 h2
    classical
    obtain ⟨J, hJ⟩ := h (fun n => if Even n then t1 n else t2 n)
    have hm1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have hm2 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have f1 : Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P (2 * n)) (t1 (2 * n)))
        atTop (𝓝 J) := (hJ.comp hm1).congr (fun n => by simp [Function.comp_def])
    have f2 : Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P (2 * n + 1)) (t2 (2 * n + 1)))
        atTop (𝓝 J) := (hJ.comp hm2).congr (fun n => by
          simp [Function.comp_def, Nat.even_add_one])
    have g1 : Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P (2 * n)) (t1 (2 * n)))
        atTop (𝓝 I1) := h1.comp hm1
    have g2 : Tendsto (fun n => OMA.S_mo_327662.riemannSum X (P (2 * n + 1)) (t2 (2 * n + 1)))
        atTop (𝓝 I2) := h2.comp hm2
    exact (tendsto_nhds_unique g1 f1).trans (tendsto_nhds_unique f2 g2)
  let t0 : (n : ℕ) → (P n).Tags := fun n i =>
    ⟨(P n).endpoint i.castSucc,
      Set.left_mem_Icc.2 ((P n).increasing.monotone (Fin.castSucc_lt_succ (i := i)).le)⟩
  obtain ⟨I, hI⟩ := h t0
  refine ⟨I, fun tags => ?_⟩
  obtain ⟨I', hI'⟩ := h tags
  rwa [key t0 tags I I' hI hI']
