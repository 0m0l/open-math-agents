import OMAStatements.S_mo_446377
import Mathlib
open OMA.S_mo_446377 Finset
private noncomputable def avg {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (a : Law X) : E := ∑ i, a.w i • f (a.x i)

theorem OMA.solution : type_of% @OMA.S_mo_446377.main := by
  intro X E G _ _ _ _ _ _ f K L hK hL hf hg hc hi ht
  classical
  have inj : Function.Injective f := by
    intro x y h
    have hh := hg x y
    simp [h] at hh
    exact hh
  have mem (a : Law X) : avg f a ∈ Set.range f :=
    hc.sum_mem (fun i _ => a.pos i) a.mass (fun i _ => ⟨_, rfl⟩)
  choose B hB using mem
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    apply inj
    rw [hB]
    unfold avg point
    simp
  · intro a b c hp hr hs
    have row : avg f a = ∑ i, ∑ j, c i j • f (a.x i) := by
      simp only [avg, ← sum_smul, hr]
    have col : avg f b = ∑ i, ∑ j, c i j • f (b.x j) := by
      rw [sum_comm]
      simp only [avg, ← sum_smul, hs]
    have bound : dist (avg f a) (avg f b) ≤ ∑ i, ∑ j, c i j * dist (f (a.x i)) (f (b.x j)) := by
      rw [row, col, dist_eq_norm, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i j), dist_eq_norm]
    calc
      _ ≤ L * dist (f (B a)) (f (B b)) := hg _ _
      _ ≤ L * (∑ i, ∑ j, c i j * dist (f (a.x i)) (f (b.x j))) := by rw [hB, hB]; gcongr
      _ ≤ L * (∑ i, ∑ j, c i j * (K * dist (a.x i) (b.x j))) := by gcongr <;> first | apply hp | apply hf
      _ = _ := by
        simp only [mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
  · intro m a
    apply inj
    rw [hB, hB]
    change (∑ t : m.I × a.I, (m.w t.1 * a.w t.2) • f (m.x t.1 • a.x t.2)) = ∑ t : m.I × Fin 1, (m.w t.1 * 1) • f (m.x t.1 • B a)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, mul_one]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨T, v, hT⟩ := ht (m.x j)
    simp_rw [hT, mul_smul]
    rw [← smul_sum, hB]
    simp [avg, smul_add, sum_add_distrib, ← sum_smul, a.mass]
