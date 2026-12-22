import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1

/-!
# Proof of Mandelbrot.MLC_general_exponent.R1.H1

For `n ≤ 1`, the multibrot set is explicit:
- `n = 0`: `(fun z => z ^ 0 + c)^[k] 0 = 1 + c` for all `k ≥ 1`, so `multibrotSet 0 = Set.univ`,
  which is homeomorphic to `ℂ` and therefore locally connected.
- `n = 1`: `(fun z => z ^ 1 + c)^[k] 0 = k * c`, which tends to `cobounded ℂ` for every `c ≠ 0`,
  so `multibrotSet 1 = {0}`, a subsingleton and therefore locally connected.
-/

open Mandelbrot Topology Filter Bornology

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := by
  intro n hn
  have hn_cases : n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl
  · have huniv : multibrotSet 0 = Set.univ := by
      ext c
      simp only [multibrotSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro ht
      rw [← tendsto_norm_atTop_iff_cobounded] at ht
      have hev := (tendsto_atTop.mp ht) (‖(1 : ℂ) + c‖ + 1)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hval : (fun z : ℂ => z ^ 0 + c)^[N + 1] 0 = 1 + c := by
        rw [Function.iterate_succ_apply']
        simp
      have hge := hN (N + 1) (Nat.le_succ N)
      rw [hval] at hge
      linarith
    rw [huniv]
    exact isOpen_univ.locallyConnectedSpace
  · have hsing : multibrotSet 1 = {0} := by
      ext c
      simp only [multibrotSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
      have hiter : ∀ k : ℕ, (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          push_cast; ring
      constructor
      · intro hnot
        by_contra hc
        apply hnot
        rw [← tendsto_norm_atTop_iff_cobounded]
        have hnorm : (fun k : ℕ => ‖(fun z : ℂ => z ^ 1 + c)^[k] 0‖) =
            fun k : ℕ => (k : ℝ) * ‖c‖ := by
          funext k
          rw [hiter k, norm_mul, Complex.norm_natCast]
        rw [hnorm]
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        exact tendsto_natCast_atTop_atTop.atTop_mul_const hcpos
      · rintro rfl ht
        rw [← tendsto_norm_atTop_iff_cobounded] at ht
        have hev := (tendsto_atTop.mp ht) 1
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        have hge := hN N (le_refl N)
        rw [hiter N, mul_zero, norm_zero] at hge
        linarith
    rw [hsing]
    haveI : Subsingleton ({(0 : ℂ)} : Set ℂ) := Set.subsingleton_singleton.coe_sort
    exact inferInstance
