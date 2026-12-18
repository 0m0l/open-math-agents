import OMAStatements.S_oeis_a401355

open OMA.S_oeis_a401355

namespace OMA.P_oeis_a401355

theorem stream_sub (v : ℝ) (n : ℕ) :
    GenContFract.IntFractPair.stream (v - 3) (n + 1) = GenContFract.IntFractPair.stream v (n + 1) := by
  induction n with
  | zero =>
    have h1 : Int.fract (v - 3) = Int.fract v := by
      have := Int.fract_sub_intCast v 3
      simpa using this
    simp [GenContFract.IntFractPair.stream, GenContFract.IntFractPair.of, h1]
  | succ k ih =>
    rw [GenContFract.IntFractPair.stream, ih, ← GenContFract.IntFractPair.stream]

theorem s_sub (v : ℝ) : (GenContFract.of v).s = (GenContFract.of (v - 3)).s := by
  apply Stream'.Seq.ext
  intro n
  have e1 : ∀ w : ℝ, (GenContFract.of w).s.get? n =
      (GenContFract.IntFractPair.stream w (n + 1)).map (fun p => (⟨1, (p.b : ℝ)⟩ : GenContFract.Pair ℝ)) := by
    intro w
    rfl
  rw [e1, e1, stream_sub]

theorem contsAux_shift (g g' : GenContFract ℝ) (c : ℝ) (hs : g.s = g'.s) (hh : g.h = g'.h + c) :
    ∀ n, g.contsAux n = ⟨(g'.contsAux n).a + c * (g'.contsAux n).b, (g'.contsAux n).b⟩ := by
  have key : ∀ n, g.contsAux n = ⟨(g'.contsAux n).a + c * (g'.contsAux n).b, (g'.contsAux n).b⟩ ∧
      g.contsAux (n + 1) =
        ⟨(g'.contsAux (n + 1)).a + c * (g'.contsAux (n + 1)).b, (g'.contsAux (n + 1)).b⟩ := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [GenContFract.contsAux]
      · simp [GenContFract.contsAux, hh]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show g.contsAux (k + 2) = _
      rw [GenContFract.contsAux, GenContFract.contsAux, hs]
      rcases h : g'.s.get? k with _ | gp
      · simpa using ih.2
      · simp only
        rw [ih.1, ih.2]
        simp [GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen]
        ring
  exact fun n => (key n).1

end OMA.P_oeis_a401355

open OMA.P_oeis_a401355 in
theorem OMA.solution : type_of% @OMA.S_oeis_a401355.main := by
  have h1 : Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) := by
    rw [Real.logb_div (by norm_num) (by norm_num)]
    have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcf : cf98 = GenContFract.of (Real.logb 2 9 - 3) := by
    rw [cf98, h1]
  have hs : cf9.s = cf98.s := by
    rw [hcf, cf9]
    exact s_sub _
  have hh : cf9.h = cf98.h + 3 := by
    rw [hcf, cf9, GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor]
    have : ⌊Real.logb 2 9 - 3⌋ = ⌊Real.logb 2 9⌋ - 3 := by
      have := Int.floor_sub_intCast (Real.logb 2 9) 3
      simpa using this
    rw [this]
    push_cast
    ring
  have hc := contsAux_shift cf9 cf98 3 hs hh
  have hd : ∀ n : ℕ, cf98.dens n = a n := by
    intro n
    show (cf98.contsAux (n + 1)).b = (cf9.contsAux (n + 1)).b
    rw [hc]
  refine ⟨h1, ⟨hs, hh⟩, hd, ?_⟩
  intro n
  have hn : N n = cf98.nums n + 3 * a n := by
    show (cf9.contsAux (n + 1)).a = (cf98.contsAux (n + 1)).a + 3 * (cf9.contsAux (n + 1)).b
    rw [hc]
  rw [hn, ← hd n]
  show (cf98.nums n + 3 * cf98.dens n - 3 * cf98.dens n) / cf98.dens n = cf98.nums n / cf98.dens n
  ring_nf
