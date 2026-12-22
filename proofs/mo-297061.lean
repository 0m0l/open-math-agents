import OMAStatements.S_mo_297061
import Mathlib
theorem hq2aux_297061_c (f : ℕ → ℕ) :
    Computable f ↔ Computable (fun p : ℕ × ℕ => f p.1 == p.2) := by
  constructor
  · intro hf
    exact Primrec.beq.to_comp.comp (hf.comp Computable.fst) Computable.snd
  · intro hg
    have hp : Partrec₂ (fun (x : ℕ) (y : ℕ) => (Part.some (f x == y) : Part Bool)) := by
      have := hg.comp (Computable.pair Computable.fst Computable.snd)
      exact this.partrec
    have hr := Partrec.rfind hp
    refine Partrec.of_eq hr (fun x => ?_)
    show Nat.rfind (fun y => Part.some (f x == y)) = Part.some (f x)
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {m} hm => ?_⟩)
    simp [Nat.ne_of_gt hm]

theorem hq2aux_297061_p (c k : ℕ) : ∃ x : ℕ, c * x.size ^ k < (2 ^ x).size := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1:ℝ) < 2)
  have hpos : (0:ℝ) < 1 / (2 * c + 1) := by positivity
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop'.1 ht) (Set.Iio (1 / (2 * c + 1)))
    (Iio_mem_nhds hpos)
  set n := N + 1 with hn
  have h1 := hN n (by omega)
  simp only [Set.mem_Iio] at h1
  refine ⟨2 ^ N, ?_⟩
  rw [Nat.size_pow, Nat.size_pow]
  have h2p : (0:ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h2p (by positivity), one_mul] at h1
  have hreal : ((c * (N + 1) ^ k : ℕ) : ℝ) < ((2 ^ N + 1 : ℕ) : ℝ) := by
    push_cast
    have e : (n : ℝ) = (N : ℝ) + 1 := by rw [hn]; push_cast; ring
    rw [e, hn, pow_succ] at h1
    have hc : (0:ℝ) ≤ c := by positivity
    have hk : (0:ℝ) ≤ ((N:ℝ) + 1) ^ k := by positivity
    nlinarith
  exact_mod_cast hreal

theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨hq2aux_297061_c, fun x y => ?_, hq2aux_297061_p⟩
  unfold OMA.S_mo_297061.oneBitGraph
  constructor
  · intro h
    have h' : y.bitIndices = [x] := by simpa using h
    have := Nat.sum_map_two_pow_bitIndices y
    rw [h'] at this
    simpa using this
  · intro h
    subst h
    simp
