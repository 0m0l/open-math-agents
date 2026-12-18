import OMAStatements.S_mo_312624
import Mathlib
open OMA.S_mo_312624
private theorem trconj {p n : ℕ} [Fact p.Prime] (u x : GLine p n) : (conjM u x).trace = (x : Mat p n).trace := by
  rw [conjM, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_312624.main := by
  intro p n hp hn r s cr cs ir is hne ⟨H, u, agree, spanH⟩ a b ha hb
  refine le_antisymm (ha.2 fun g => ?_) (hb.2 ⟨u, fun g i j => ?_⟩)
  · obtain ⟨w, hw⟩ := hb.1
    rw [cong, ← trconj w (s g), Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hw g i i
  have := (Submodule.span_le (p := Submodule.comap (Matrix.traceLinearMap (Fin n) (PadicInt p) (PadicInt p) ∘ₗ LinearMap.mulLeft (PadicInt p) ((r g : Mat p n) - conjM u (s g))) (Ideal.span {(p : PadicInt p) ^ a}))).2 ?_ (spanH.ge (Submodule.mem_top (x := Matrix.single j i 1)))
  · simpa [cong, Ideal.mem_span_singleton, Matrix.trace_mul_single] using this
  rintro _ ⟨h, hh, rfl⟩
  have ht := ha.1 (g * h)
  rw [cong, ← trconj u (s (g * h)), map_mul, map_mul, show conjM u (s g * s h) = conjM u (s g) * conjM u (s h) by simp [conjM, mul_assoc], ← agree h hh] at ht
  simpa [Ideal.mem_span_singleton, sub_mul] using ht
