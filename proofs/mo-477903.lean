import OMAStatements.S_mo_477903

open OMA.S_mo_477903

private lemma ω_cube {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

private lemma inv_coords {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (u₀ u₁ u₂ : ℂ) :
    let p : ℂ × ℂ × ℂ :=
      ((u₀ + u₁ + u₂) / 3, (u₀ + ω ^ 2 * u₁ + ω * u₂) / 3, (u₀ + ω * u₁ + ω ^ 2 * u₂) / 3)
    p.1 + p.2.1 + p.2.2 = u₀ ∧
    p.1 + ω * p.2.1 + ω ^ 2 * p.2.2 = u₁ ∧
    p.1 + ω ^ 2 * p.2.1 + ω * p.2.2 = u₂ := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u₁ / 3 + u₂ / 3) * hω
  · linear_combination (u₀ + 2 * (ω - 1) * u₁ + (ω ^ 2 - ω + 1) * u₂) / 3 * hω
  · linear_combination (u₀ + (ω ^ 2 - ω + 1) * u₁ + 2 * (ω - 1) * u₂) / 3 * hω

private lemma eq_of_u_eq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (p q : ℂ × ℂ × ℂ)
    (h0 : p.1 + p.2.1 + p.2.2 = q.1 + q.2.1 + q.2.2)
    (h1 : p.1 + ω * p.2.1 + ω ^ 2 * p.2.2 = q.1 + ω * q.2.1 + ω ^ 2 * q.2.2)
    (h2 : p.1 + ω ^ 2 * p.2.1 + ω * p.2.2 = q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) :
    p = q := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a', b', c'⟩
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h0 + h1 + h2 - (b - b' + c - c') * hω) / 3
  · linear_combination (h0 + ω ^ 2 * h1 + ω * h2 -
      ((a - a') + 2 * (ω - 1) * (b - b') + (ω ^ 2 - ω + 1) * (c - c')) * hω) / 3
  · linear_combination (h0 + ω * h1 + ω ^ 2 * h2 -
      ((a - a') + (ω ^ 2 - ω + 1) * (b - b') + 2 * (ω - 1) * (c - c')) * hω) / 3

private lemma cube_eq_cases {ω a b : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (h : a ^ 3 = b ^ 3) :
    a = b ∨ a = ω * b ∨ a = ω ^ 2 * b := by
  have hfac : (a - b) * (a - ω * b) * (a - ω ^ 2 * b) = 0 := by
    linear_combination h - (a ^ 2 * b - a * b ^ 2 * ω + b ^ 3 * (ω - 1)) * hω
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

theorem OMA.solution : type_of% @OMA.S_mo_477903.main := by
  intro ω hω
  have hω3 : ω ^ 3 = 1 := ω_cube hω
  have hshift1 : ∀ r : ℂ × ℂ × ℂ,
      (cycShift r).1 + (cycShift r).2.1 + (cycShift r).2.2 = r.1 + r.2.1 + r.2.2 ∧
      (cycShift r).1 + ω * (cycShift r).2.1 + ω ^ 2 * (cycShift r).2.2 =
        ω ^ 2 * (r.1 + ω * r.2.1 + ω ^ 2 * r.2.2) ∧
      (cycShift r).1 + ω ^ 2 * (cycShift r).2.1 + ω * (cycShift r).2.2 =
        ω * (r.1 + ω ^ 2 * r.2.1 + ω * r.2.2) := by
    intro ⟨a, b, c⟩
    simp only [cycShift]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination -(b + ω * c) * (ω - 1) * hω
    · linear_combination -b * (ω - 1) * hω
  have hshift : ∀ p : ℂ × ℂ × ℂ, quotientMap ω (cycShift p) = quotientMap ω p := by
    intro p
    obtain ⟨h0, h1, h2⟩ := hshift1 p
    simp only [quotientMap, h0, h1, h2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, trivial⟩
    · rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]
    · rw [mul_pow, hω3, one_mul]
    · linear_combination (p.1 + ω * p.2.1 + ω ^ 2 * p.2.2) *
        (p.1 + ω ^ 2 * p.2.1 + ω * p.2.2) * (ω - 1) * hω
  refine ⟨hshift, ?_, ?_⟩
  · intro x y z w
    constructor
    · rintro ⟨p, hp⟩
      simp only [quotientMap, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      ring
    · intro hxy
      obtain ⟨u₁, u₂, hu1, hu2, hu12⟩ : ∃ u₁ u₂ : ℂ, u₁ ^ 3 = x ∧ u₂ ^ 3 = y ∧ u₁ * u₂ = z := by
        by_cases hx : x = 0
        · subst hx
          have hz : z = 0 := eq_zero_of_pow_eq_zero (by simpa using hxy.symm : z ^ 3 = 0)
          obtain ⟨u₂, hu2⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 3)
          exact ⟨0, u₂, by simp, hu2, by simp [hz]⟩
        · obtain ⟨u₁, hu1⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3)
          have hu1_ne : u₁ ≠ 0 := by
            intro h0; subst h0; exact hx (by simpa using hu1.symm)
          refine ⟨u₁, z / u₁, hu1, ?_, mul_div_cancel₀ z hu1_ne⟩
          rw [div_pow, hu1, ← hxy, mul_div_cancel_left₀ y hx]
      let p : ℂ × ℂ × ℂ :=
        ((w + u₁ + u₂) / 3, (w + ω ^ 2 * u₁ + ω * u₂) / 3, (w + ω * u₁ + ω ^ 2 * u₂) / 3)
      obtain ⟨h0, h1, h2⟩ := inv_coords hω w u₁ u₂
      refine ⟨p, ?_⟩
      simp only [quotientMap, p, h0, h1, h2, hu1, hu2, hu12]
  · intro p q
    constructor
    · intro hEq
      simp only [quotientMap, Prod.mk.injEq] at hEq
      rcases hEq with ⟨h1, h2, h12, h0⟩
      obtain ⟨hs0, hs1, hs2⟩ := hshift1 p
      obtain ⟨hss0, hss1, hss2⟩ := hshift1 (cycShift p)
      by_cases hp1 : p.1 + ω * p.2.1 + ω ^ 2 * p.2.2 = 0
      · have hq1 : q.1 + ω * q.2.1 + ω ^ 2 * q.2.2 = 0 :=
          eq_zero_of_pow_eq_zero (by rw [← h1, hp1]; ring : (q.1 + ω * q.2.1 + ω ^ 2 * q.2.2) ^ 3 = 0)
        rcases cube_eq_cases hω h2.symm with hc | hc | hc
        · left
          exact eq_of_u_eq hω q p h0.symm (by rw [hq1, hp1]) hc
        · right; left
          exact eq_of_u_eq hω q (cycShift p) (by rw [hs0, h0]) (by rw [hs1, hq1, hp1]; ring) (by rw [hs2, hc])
        · right; right
          exact eq_of_u_eq hω q (cycShift (cycShift p)) (by rw [hss0, hs0, h0])
            (by rw [hss1, hs1, hq1, hp1]; ring) (by rw [hss2, hs2, hc]; ring)
      · rcases cube_eq_cases hω h1.symm with hc | hc | hc
        · have hc2 : q.1 + ω ^ 2 * q.2.1 + ω * q.2.2 = p.1 + ω ^ 2 * p.2.1 + ω * p.2.2 :=
            mul_left_cancel₀ hp1 (by linear_combination -h12 - (q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) * hc)
          left
          exact eq_of_u_eq hω q p h0.symm hc hc2
        · have hc2 : q.1 + ω ^ 2 * q.2.1 + ω * q.2.2 = ω ^ 2 * (p.1 + ω ^ 2 * p.2.1 + ω * p.2.2) := by
            apply mul_left_cancel₀ hp1
            linear_combination -ω ^ 2 * h12 - ω ^ 2 * (q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) * hc -
              (p.1 + ω * p.2.1 + ω ^ 2 * p.2.2) * (q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) * (ω - 1) * hω
          right; right
          exact eq_of_u_eq hω q (cycShift (cycShift p)) (by rw [hss0, hs0, h0])
            (by rw [hss1, hs1, hc]; linear_combination -(p.1 + ω * p.2.1 + ω ^ 2 * p.2.2) * ω * (ω - 1) * hω)
            (by rw [hss2, hs2, hc2]; ring)
        · have hc2 : q.1 + ω ^ 2 * q.2.1 + ω * q.2.2 = ω * (p.1 + ω ^ 2 * p.2.1 + ω * p.2.2) := by
            apply mul_left_cancel₀ hp1
            linear_combination -ω * h12 - ω * (q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) * hc -
              (p.1 + ω * p.2.1 + ω ^ 2 * p.2.2) * (q.1 + ω ^ 2 * q.2.1 + ω * q.2.2) * (ω - 1) * hω
          right; left
          exact eq_of_u_eq hω q (cycShift p) (by rw [hs0, h0]) (by rw [hs1, hc]) (by rw [hs2, hc2])
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact (hshift p).symm
      · rw [hshift, hshift]
