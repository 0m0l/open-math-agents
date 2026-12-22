import OMAStatements.S_mo_306151
import Mathlib

open OMA.S_mo_306151 RingHom IsIdempotentElem

theorem OMA.solution : type_of% @OMA.S_mo_306151.main := by
  refine ⟨fun R _ I K => ⟨fun ⟨h, hi, he, hk⟩ => ⟨Ideal.span {h}, Ideal.span {1 - h},
      Ideal.span_singleton_le_iff_mem _ |>.2 hi, Ideal.span_singleton_le_iff_mem _ |>.2 hk,
      Ideal.isCoprime_iff_exists.2 ⟨h, Ideal.mem_span_singleton_self _, 1 - h, Ideal.mem_span_singleton_self _, by ring⟩,
      by rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot, mul_sub, mul_one, he.eq, sub_self]⟩,
    fun ⟨U, V, hU, hV, hUV, h0⟩ => by
      obtain ⟨u, hu, v, hv, hs⟩ := hUV.exists
      have hz : u * v = 0 := Ideal.mem_bot.1 (h0 ▸ Ideal.mul_mem_mul hu hv)
      have hv' : 1 - u = v := by rw [← hs]; ring
      exact ⟨u, hU hu, by change u * u = u; rw [← hv', mul_sub, mul_one] at hz; exact (sub_eq_zero.1 hz).symm, hv' ▸ hV hv⟩⟩, ?_⟩
  let m (p : ℕ) : ℤ × ℤ →+* ZMod p := (Int.castRingHom _).comp (fst ℤ ℤ)
  let s : ℤ × ℤ →+* ℤ := snd ℤ ℤ
  have cm (p : ℕ) : IsCoprime (ker (m p)) (ker s) :=
    Ideal.isCoprime_iff_exists.2 ⟨(0, 1), by simp [m], (1, 0), rfl, by decide⟩
  have lf (p : ℕ) [Fact p.Prime] : Lifts (ker (m p)) (ker s) := fun x hx => by
    rw [mem_ker, map_sub, map_pow] at hx
    rcases iff_eq_zero_or_one.1 (show IsIdempotentElem (m p x) by
      change _ * _ = _; rw [← sq]; exact sub_eq_zero.1 hx) with h | h
    · exact ⟨0, (ker s).zero_mem, by simp [IsIdempotentElem], by simpa [mem_ker] using h⟩
    · exact ⟨(1, 0), rfl, rfl, by rw [mem_ker, map_sub, h]; simp [m]⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨ℤ × ℤ, inferInstance, ker (m 2), ker s, ker (m 3),
    ker_ne_top _, ker_ne_top _, ker_ne_top _, cm 2,
    Ideal.isCoprime_iff_exists.2 ⟨(-2, 1), by simp [m]; rfl,
      (3, 0), by simp [m]; rfl, by decide⟩,
    (cm 3).symm, lf 2, lf 3, fun ⟨h, hi, he, hk⟩ => ?_⟩
  rcases iff_eq_zero_or_one.1 (show IsIdempotentElem h.1 from congrArg Prod.fst he.eq) with hh | hh
  · change ((1 - h.1 : ℤ) : ZMod 3) = 0 at hk; simp [hh] at hk
  · change (h.1 : ZMod 2) = 0 at hi; simp [hh] at hi

