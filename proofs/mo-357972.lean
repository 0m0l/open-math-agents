import OMAStatements.S_mo_357972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357972.main := by
  refine ⟨fun A c => ⟨fun ⟨y, hy⟩ => ⟨‖y‖, norm_nonneg _, fun x => hy x ▸ y.le_opNorm (A x)⟩, fun ⟨M, _, hM⟩ => ?_⟩,
    by simpa using summable_geometric_two, fun x _ h => by simp [fun n => (mul_eq_zero.1 (h n)).resolve_left (by positivity)], fun ⟨y, ⟨M, hM⟩, hy⟩ => ?_⟩
  · let T := A.toLinearMap.rangeRestrict
    obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
    have hr (z) : A (s z) = z := congrArg Subtype.val (DFunLike.congr_fun hs z)
    obtain ⟨y, hy, _⟩ := exists_extension_norm_eq _ ((c.toLinearMap.comp s).mkContinuous M fun z => by simpa [hr] using hM (s z))
    refine ⟨y, fun x => ?_⟩
    have hb := hM (s (T x) - x)
    rw [map_sub, map_sub, hr, show (T x : _) = A x from rfl, sub_self, norm_zero, mul_zero] at hb
    exact (hy (T x)).trans (sub_eq_zero.1 (norm_le_zero_iff.1 hb))
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M one_lt_two
    have := hM n
    rw [mul_left_cancel₀ (by positivity : (1 / 4 : ℝ) ^ n ≠ 0) (by rw [hy, ← mul_pow]; norm_num : _ * y n = _ * (2 : ℝ) ^ n)] at this
    simp at this
    linarith
