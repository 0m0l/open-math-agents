import OMAStatements.S_mo_403540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hq2 : q * q = q := hq.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  constructor
  · rintro ⟨u, hu, huq⟩
    have h1 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
    have h2 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
    refine ⟨⟨u * p, ?_, ?_⟩, ⟨u * (1 - p), ?_, ?_⟩⟩
    · rw [star_mul, hps]
      calc p * star u * (u * p) = p * (star u * u) * p := by noncomm_ring
        _ = p := by rw [h1, mul_one, hp2]
    · rw [star_mul, hps]
      calc u * p * (p * star u) = u * (p * p) * star u := by noncomm_ring
        _ = q := by rw [hp2, huq]
    · rw [star_mul, star_sub, star_one, hps]
      calc (1 - p) * star u * (u * (1 - p)) = (1 - p) * (star u * u) * (1 - p) := by noncomm_ring
        _ = 1 - p := by rw [h1, mul_one, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hp2]; abel
    · rw [star_mul, star_sub, star_one, hps]
      calc u * (1 - p) * ((1 - p) * star u) = u * star u - u * p * star u
            - u * p * star u + u * (p * p) * star u := by noncomm_ring
        _ = 1 - q := by rw [hp2, h2, huq]; noncomm_ring
  · rintro ⟨⟨v, hvv, hvv'⟩, ⟨w, hww, hww'⟩⟩
    have hv1 : v * (1 - p) = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, star_sub, star_one, hps]
      calc (1 - p) * star v * (v * (1 - p)) = (1 - p) * (star v * v) * (1 - p) := by noncomm_ring
        _ = 0 := by rw [hvv]; simp only [sub_mul, mul_sub, one_mul, mul_one, hp2, sub_self, zero_mul, mul_zero, sub_zero]
    have hv2 : (1 - q) * v = 0 := by
      rw [← CStarRing.mul_star_self_eq_zero_iff, star_mul, star_sub, star_one, hqs]
      calc (1 - q) * v * (star v * (1 - q)) = (1 - q) * (v * star v) * (1 - q) := by noncomm_ring
        _ = 0 := by rw [hvv']; simp only [sub_mul, mul_sub, one_mul, mul_one, hq2, sub_self, zero_mul, mul_zero, sub_zero]
    have hw1 : w * p = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, hps]
      calc p * star w * (w * p) = p * (star w * w) * p := by noncomm_ring
        _ = 0 := by rw [hww]; simp only [sub_mul, mul_sub, one_mul, mul_one, hp2, sub_self, zero_mul, mul_zero, sub_zero]
    have hw2 : q * w = 0 := by
      rw [← CStarRing.mul_star_self_eq_zero_iff, star_mul, hqs]
      calc q * w * (star w * q) = q * (w * star w) * q := by noncomm_ring
        _ = 0 := by rw [hww']; simp only [sub_mul, mul_sub, one_mul, mul_one, hq2, sub_self, zero_mul, mul_zero, sub_zero]
    have hvp : v * p = v := by
      have := hv1; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
    have hqv : q * v = v := by
      have := hv2; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
    -- cross terms
    have c1 : star v * w = 0 := by
      calc star v * w = star (q * v) * w := by rw [hqv]
        _ = star v * (q * w) := by rw [star_mul, hqs, mul_assoc]
        _ = 0 := by rw [hw2, mul_zero]
    have c2 : star w * v = 0 := by
      calc star w * v = star w * (q * v) := by rw [hqv]
        _ = star (q * w) * v := by rw [star_mul, hqs, mul_assoc]
        _ = 0 := by rw [hw2, star_zero, zero_mul]
    have c3 : v * star w = 0 := by
      calc v * star w = (v * p) * star w := by rw [hvp]
        _ = v * star (w * p) := by rw [star_mul, hps, mul_assoc]
        _ = 0 := by rw [hw1, star_zero, mul_zero]
    have c4 : w * star v = 0 := by
      calc w * star v = w * star (v * p) := by rw [hvp]
        _ = (w * p) * star v := by rw [star_mul, hps, mul_assoc]
        _ = 0 := by rw [hw1, zero_mul]
    refine ⟨v + w, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      constructor
      · calc star (v + w) * (v + w) = star v * v + star v * w + star w * v + star w * w := by
              rw [star_add]; noncomm_ring
          _ = 1 := by rw [hvv, c1, c2, hww]; noncomm_ring
      · calc (v + w) * star (v + w) = v * star v + v * star w + w * star v + w * star w := by
              rw [star_add]; noncomm_ring
          _ = 1 := by rw [hvv', c3, c4, hww']; noncomm_ring
    · calc (v + w) * p * star (v + w)
          = (v * p) * star v + (v * p) * star w + (w * p) * star v + (w * p) * star w := by
            rw [star_add]; noncomm_ring
        _ = q := by rw [hvp, hw1, hvv', c3]; noncomm_ring
