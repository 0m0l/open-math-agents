import OMAStatements.S_mo_412335
import Mathlib.Tactic.Linarith

-- ID: mo-412335
-- UTC: 2026-12-23T16:45:47Z
-- SHA: ffac1d69f12fc959432ba8596a813abd27a6503f
-- Model: GPT-6

open OMA.S_mo_412335

theorem OMA.solution : type_of% @OMA.S_mo_412335.main := by
  intro n hn
  have classes : ∀ d e, cls n d = cls n e ↔ weight n d = weight n e := by
    intro d e
    change (d : Cl n) = (e : Cl n) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem, ← sub_eq_zero, ← map_sub]
    generalize d - e = x
    constructor
    · rintro ⟨m, rfl⟩
      simp [weight, principal]
      ring
    · intro h
      change x.1 + x.2.1 + n * x.2.2 = 0 at h
      refine ⟨(x.1, x.2.2), ?_⟩
      ext
      · rfl
      · change -x.1 - n * x.2.2 = x.2.1
        linarith
      · rfl
  have degree : ∀ d p q r, charts n d p q r → n * (r.2 - p.2) = weight n d := by
    intro d p q r h
    obtain ⟨hp, he, _, _, hr, _⟩ := h
    change _ = d.1 + d.2.1 + n * d.2.2
    rw [hr, ← he, hp]
    ring
  refine ⟨classes, ?_, degree, ?_⟩
  · intro d
    constructor
    · rintro ⟨p, q, r, h⟩
      exact ⟨_, (degree d p q r h).symm⟩
    · rintro ⟨k, hk⟩
      change d.1 + d.2.1 + n * d.2.2 = n * k at hk
      refine ⟨(d.1, d.2.2 - k), (-d.2.1 - n * d.2.2, d.2.2),
        (d.1, d.2.2), rfl, ?_, ?_, rfl, rfl, rfl⟩
      · dsimp
        linarith
      · dsimp
        ring
  · rintro ⟨pull, hpull⟩
    have h := hpull (0, 0, 1) (0, 0) (-n, 1) (0, 1) (by simp [charts])
    change pull (cls n (0, 0, 1)) = (1 : ℤ) - 0 at h
    have hc : cls n (0, 0, 1) = cls n (n • ((1, 0, 0) : Divisors)) := by
      apply (classes _ _).mpr
      rw [map_zsmul]
      simp [weight]
    rw [hc, map_zsmul, map_zsmul, zsmul_eq_mul, sub_zero] at h
    exact (not_le_of_gt hn) (Int.le_of_dvd (by decide : (0 : ℤ) < 1) ⟨_, h.symm⟩)
