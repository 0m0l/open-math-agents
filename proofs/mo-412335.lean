import OMAStatements.S_mo_412335

open OMA.S_mo_412335

private theorem same (n : ℤ) (d e : Divisors) :
    cls n d = cls n e ↔ weight n d = weight n e := by
  change (d : Divisors ⧸ (principal n).range) = e ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, ← sub_eq_zero, ← map_sub]
  constructor
  · rintro ⟨m, h⟩
    rw [← h]
    change m.1 + (-m.1 - n*m.2) + n*m.2 = 0
    ring
  · intro h
    let u := d - e
    change u.1 + u.2.1 + n*u.2.2 = 0 at h
    refine ⟨(u.1, u.2.2), Prod.ext rfl (Prod.ext ?_ rfl)⟩
    change -u.1 - n*u.2.2 = u.2.1
    calc
      _ = u.2.1 - (u.1 + u.2.1 + n*u.2.2) := by ring
      _ = _ := by rw [h, sub_zero]

private theorem degree (n : ℤ) (d : Divisors) (p q r : M) (h : charts n d p q r) :
    n * (r.2 - p.2) = weight n d := by
  change _ = d.1 + d.2.1 + n*d.2.2
  rw [← h.2.1, ← h.1, h.2.2.2.2.1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_412335.main := by
  intro n hn
  refine ⟨same n, ?_, degree n, ?_⟩
  · intro d
    constructor
    · rintro ⟨p, q, r, h⟩
      exact ⟨r.2 - p.2, (degree n d p q r h).symm⟩
    · rintro ⟨k, hk⟩
      change d.1 + d.2.1 + n*d.2.2 = n*k at hk
      refine ⟨(d.1, d.2.2 - k), (-d.2.1 - n*d.2.2, d.2.2), (d.1, d.2.2),
        rfl, ?_, ?_, rfl, rfl, rfl⟩
      · change -d.1 - n*(d.2.2 - k) = d.2.1
        rw [mul_sub, ← hk]
        ring
      · change -(-d.2.1 - n*d.2.2) - n*d.2.2 = d.2.1
        ring
  · rintro ⟨pull, hp⟩
    let H : Divisors := (0,0,1)
    let D : Divisors := (1,0,0)
    have h : charts n H (0,0) (-n,1) (0,1) := by simp [charts, H]
    have he : cls n H = n • cls n D := by
      rw [← map_zsmul, same, map_zsmul]
      simp [weight, H, D, zsmul_eq_mul]
    have one := hp _ _ _ _ h
    change pull (cls n H) = 1 - 0 at one
    rw [he, map_zsmul, zsmul_eq_mul, sub_zero] at one
    exact hn.not_ge (Int.le_of_dvd (by decide : (0 : ℤ) < 1) ⟨_, one.symm⟩)
