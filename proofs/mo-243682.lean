import OMAStatements.S_mo_243682

open Set OMA.S_mo_243682

namespace OMA.Toric243682

def slope (u : Lattice) : ℚ := (u.2 : ℚ) / u.1
def det (u v : Lattice) : ℤ := u.1 * v.2 - u.2 * v.1

def sector (a b : ℚ) : Set Point := {p | 0 ≤ p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1}
theorem basis_of_det_one {u v : Lattice} (h : det u v = 1) : BasisPair u v := by
  intro p
  let q : Lattice := (det p v, det u p)
  have hx : p = q.1 • u + q.2 • v := by
    apply Prod.ext
    · change p.1 = det p v * u.1 + det u p * v.1
      calc
        p.1 = p.1 * det u v := by rw [h, mul_one]
        _ = _ := by unfold det; ring
    · change p.2 = det p v * u.2 + det u p * v.2
      calc
        p.2 = p.2 * det u v := by rw [h, mul_one]
        _ = _ := by unfold det; ring
  refine ⟨q, hx, ?_⟩
  intro z hz
  have h₁ : det (z.1 • u + z.2 • v) v = z.1 * det u v := by
    unfold det
    change (z.1 * u.1 + z.2 * v.1) * v.2 - (z.1 * u.2 + z.2 * v.2) * v.1 = _
    ring
  have h₂ : det u (z.1 • u + z.2 • v) = z.2 * det u v := by
    unfold det
    change u.1 * (z.1 * u.2 + z.2 * v.2) - u.2 * (z.1 * u.1 + z.2 * v.1) = _
    ring
  rw [← hz, h, mul_one] at h₁ h₂
  exact Prod.ext h₁.symm h₂.symm

theorem sector_eq_spanRay {u : Lattice} (hx : 0 < u.1) :
    sector (slope u) (slope u) = spanRay u := by
  have hx' : (0 : ℚ) < u.1 := by exact_mod_cast hx
  have hd : slope u * (u.1 : ℚ) = u.2 := by
    unfold slope
    exact div_mul_cancel₀ _ hx'.ne'
  ext p
  constructor
  · rintro ⟨hp, h₀, h₁⟩
    refine ⟨p.1 / (u.1 : ℚ), div_nonneg hp hx'.le, Prod.ext ?_ ?_⟩
    · change p.1 = p.1 / (u.1 : ℚ) * u.1
      exact (div_mul_cancel₀ _ hx'.ne').symm
    · change p.2 = p.1 / (u.1 : ℚ) * u.2
      rw [le_antisymm h₁ h₀, ← hd]
      field_simp
  · rintro ⟨s, hs, rfl⟩
    change 0 ≤ s * (u.1 : ℚ) ∧ slope u * (s * u.1) ≤ s * u.2 ∧ s * u.2 ≤ slope u * (s * u.1)
    have h : slope u * (s * (u.1 : ℚ)) = s * u.2 := by rw [← hd]; ring
    exact ⟨mul_nonneg hs hx'.le, h.le, h.ge⟩

theorem sector_eq_spanTwo {u v : Lattice} (hu : 0 < u.1) (hv : 0 < v.1)
    (hs : slope u < slope v) : sector (slope u) (slope v) = spanTwo u v := by
  have hu' : (0 : ℚ) < u.1 := by exact_mod_cast hu
  have hv' : (0 : ℚ) < v.1 := by exact_mod_cast hv
  have hd₁ : slope u * (u.1 : ℚ) = u.2 := by
    unfold slope
    exact div_mul_cancel₀ _ hu'.ne'
  have hd₂ : slope v * (v.1 : ℚ) = v.2 := by
    unfold slope
    exact div_mul_cancel₀ _ hv'.ne'
  let d := slope v - slope u
  have hd : 0 < d := sub_pos.mpr hs
  ext p
  constructor
  · rintro ⟨_, hp, hp'⟩
    let a := (slope v * p.1 - p.2) / d
    let b := (p.2 - slope u * p.1) / d
    have ha : a * d = slope v * p.1 - p.2 := div_mul_cancel₀ _ hd.ne'
    have hb : b * d = p.2 - slope u * p.1 := div_mul_cancel₀ _ hd.ne'
    have hsum : a + b = p.1 := by
      apply mul_right_cancel₀ hd.ne'
      rw [add_mul, ha, hb]
      dsimp [d]
      ring
    have hval : a * slope u + b * slope v = p.2 := by
      calc
        _ = (a + b) * slope u + b * d := by dsimp [d]; ring
        _ = p.2 := by rw [hsum, hb]; ring
    refine ⟨a / u.1, b / v.1, div_nonneg (div_nonneg (sub_nonneg.mpr hp') hd.le) hu'.le,
      div_nonneg (div_nonneg (sub_nonneg.mpr hp) hd.le) hv'.le, Prod.ext ?_ ?_⟩
    · change p.1 = a / u.1 * u.1 + b / v.1 * v.1
      rw [div_mul_cancel₀ _ hu'.ne', div_mul_cancel₀ _ hv'.ne', hsum]
    · change p.2 = a / u.1 * u.2 + b / v.1 * v.2
      rw [← hd₁, ← hd₂]
      calc
        _ = a * slope u + b * slope v := hval.symm
        _ = _ := by field_simp
  · rintro ⟨a, b, ha, hb, rfl⟩
    change 0 ≤ a * (u.1 : ℚ) + b * v.1 ∧
      slope u * (a * u.1 + b * v.1) ≤ a * u.2 + b * v.2 ∧
      a * u.2 + b * v.2 ≤ slope v * (a * u.1 + b * v.1)
    rw [← hd₁, ← hd₂]
    refine ⟨add_nonneg (mul_nonneg ha hu'.le) (mul_nonneg hb hv'.le), ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (mul_nonneg hb hv'.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (mul_nonneg ha hu'.le)]

theorem origin_mem_sector (a b : ℚ) : (0 : Point) ∈ sector a b := by simp [sector]

theorem self_face (C : Set Point) : ExposedFace C C := by
  refine ⟨0, 0, ?_, ?_⟩ <;> simp

theorem origin_face (a b : ℚ) : ExposedFace origin (sector a b) := by
  refine ⟨1, 0, fun p hp ↦ by simpa using hp.1, ?_⟩
  ext p
  change p = 0 ↔ p ∈ sector a b ∧ 1 * p.1 + 0 * p.2 = 0
  constructor
  · rintro rfl
    simp [origin_mem_sector]
  · rintro ⟨⟨_, ha, hb⟩, hx⟩
    have hx' : p.1 = 0 := by simpa using hx
    simp [hx'] at ha hb
    exact Prod.ext hx' (le_antisymm hb ha)

theorem lower_face {a b : ℚ} (h : a ≤ b) : ExposedFace (sector a a) (sector a b) := by
  refine ⟨-a, 1, ?_, ?_⟩
  · rintro p ⟨_, hp, _⟩
    linarith
  · ext p
    change (0 ≤ p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ a * p.1) ↔
      (0 ≤ p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1) ∧ (-a) * p.1 + 1 * p.2 = 0
    constructor
    · rintro ⟨hx, hp, hq⟩
      exact ⟨⟨hx, hp, hq.trans (mul_le_mul_of_nonneg_right h hx)⟩, by linarith⟩
    · rintro ⟨⟨hx, hp, _⟩, hz⟩
      exact ⟨hx, hp, by linarith⟩

theorem upper_face {a b : ℚ} (h : a ≤ b) : ExposedFace (sector b b) (sector a b) := by
  refine ⟨b, -1, ?_, ?_⟩
  · rintro p ⟨_, _, hp⟩
    linarith
  · ext p
    change (0 ≤ p.1 ∧ b * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1) ↔
      (0 ≤ p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1) ∧ b * p.1 + (-1) * p.2 = 0
    constructor
    · rintro ⟨hx, hp, hq⟩
      exact ⟨⟨hx, (mul_le_mul_of_nonneg_right h hx).trans hp, hq⟩, by linarith⟩
    · rintro ⟨⟨hx, _, hp⟩, hz⟩
      exact ⟨hx, by linarith, hp⟩

private theorem sector_zero_x {a b : ℚ} {p : Point} (hp : p ∈ sector a b) (hx : p.1 = 0) :
    p = 0 := by
  obtain ⟨_, h₁, h₂⟩ := hp
  simp [hx] at h₁ h₂
  exact Prod.ext hx (le_antisymm h₂ h₁)

theorem sector_faces {a b : ℚ} (hab : a ≤ b) {F : Set Point} (hF : ExposedFace F (sector a b)) :
    F = origin ∨ F = sector a a ∨ F = sector b b ∨ F = sector a b := by
  rcases hF with ⟨c, d, hpos, rfl⟩
  have h₁ : 0 ≤ c + d * a := by
    simpa using hpos (1, a) (by simpa [sector] using hab)
  have h₂ : 0 ≤ c + d * b := by
    simpa using hpos (1, b) (by simpa [sector] using hab)
  rcases lt_trichotomy d 0 with hn | hz | hp
  · by_cases hb : c + d * b = 0
    · right; right; left
      ext p
      change (p ∈ sector a b ∧ c * p.1 + d * p.2 = 0) ↔ p ∈ sector b b
      have calc₀ : c * p.1 + d * p.2 = (c + d * b) * p.1 + (-d) * (b * p.1 - p.2) := by ring
      rw [calc₀, hb, zero_mul, zero_add, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hn.ne)]
      constructor
      · rintro ⟨⟨hx, _, _⟩, hs⟩
        exact ⟨hx, (sub_eq_zero.mp hs).le, (sub_eq_zero.mp hs).ge⟩
      · rintro ⟨hx, hl, hu⟩
        exact ⟨⟨hx, (mul_le_mul_of_nonneg_right hab hx).trans hl, hu⟩, sub_eq_zero.mpr (le_antisymm hl hu)⟩
    · left
      ext p
      change (p ∈ sector a b ∧ c * p.1 + d * p.2 = 0) ↔ p = 0
      constructor
      · rintro ⟨hs, hz'⟩
        have ha := hs.1
        have hx : p.1 = 0 := by
          have hq := mul_nonneg (neg_nonneg.mpr hn.le) (sub_nonneg.mpr hs.2.2)
          exact le_antisymm (by
            by_contra! hx
            have hh := mul_pos (lt_of_le_of_ne h₂ (Ne.symm hb)) hx
            nlinarith) ha
        exact sector_zero_x hs hx
      · rintro rfl
        simp [origin_mem_sector]
  · subst d
    by_cases hc : c = 0
    · right; right; right
      ext p
      simp [hc]
    · left
      ext p
      change (p ∈ sector a b ∧ c * p.1 + 0 * p.2 = 0) ↔ p = 0
      simp only [zero_mul, add_zero, mul_eq_zero, or_iff_right hc]
      exact ⟨fun h ↦ sector_zero_x h.1 h.2, by rintro rfl; simp [origin_mem_sector]⟩
  · by_cases ha : c + d * a = 0
    · right; left
      ext p
      change (p ∈ sector a b ∧ c * p.1 + d * p.2 = 0) ↔ p ∈ sector a a
      have calc₀ : c * p.1 + d * p.2 = (c + d * a) * p.1 + d * (p.2 - a * p.1) := by ring
      rw [calc₀, ha, zero_mul, zero_add, mul_eq_zero, or_iff_right hp.ne']
      constructor
      · rintro ⟨⟨hx, _, _⟩, hs⟩
        exact ⟨hx, (sub_eq_zero.mp hs).ge, (sub_eq_zero.mp hs).le⟩
      · rintro ⟨hx, hl, hu⟩
        exact ⟨⟨hx, hl, hu.trans (mul_le_mul_of_nonneg_right hab hx)⟩,
          sub_eq_zero.mpr (le_antisymm hu hl)⟩
    · left
      ext p
      change (p ∈ sector a b ∧ c * p.1 + d * p.2 = 0) ↔ p = 0
      constructor
      · rintro ⟨hs, hz'⟩
        have hx : p.1 = 0 := by
          have hq := mul_nonneg hp.le (sub_nonneg.mpr hs.2.1)
          exact le_antisymm (by
            by_contra! hx
            have hh := mul_pos (lt_of_le_of_ne h₁ (Ne.symm ha)) hx
            nlinarith) hs.1
        exact sector_zero_x hs hx
      · rintro rfl
        simp [origin_mem_sector]

theorem ordered_inter_faces {a b c d : ℚ} (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≤ c) :
    ExposedFace (sector a b ∩ sector c d) (sector a b) ∧
    ExposedFace (sector a b ∩ sector c d) (sector c d) := by
  rcases lt_or_eq_of_le hbc with hlt | heq
  · have he : sector a b ∩ sector c d = origin := by
      ext p
      change (p ∈ sector a b ∧ p ∈ sector c d) ↔ p = 0
      constructor
      · rintro ⟨h₁, h₂⟩
        have hz : p.1 = 0 := by
          refine le_antisymm ?_ h₁.1
          by_contra! hx
          have hh := mul_lt_mul_of_pos_right hlt hx
          exact (not_lt_of_ge (h₂.2.1.trans h₁.2.2)) hh
        exact sector_zero_x h₁ hz
      · rintro rfl
        exact ⟨origin_mem_sector .., origin_mem_sector ..⟩
    rw [he]
    exact ⟨origin_face .., origin_face ..⟩
  · subst c
    have he : sector a b ∩ sector b d = sector b b := by
      ext p
      change (p ∈ sector a b ∧ p ∈ sector b d) ↔ p ∈ sector b b
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.1, h₂.2.1, h₁.2.2⟩
      · rintro ⟨hx, h₁, h₂⟩
        exact ⟨⟨hx, (mul_le_mul_of_nonneg_right hab hx).trans h₁, h₂⟩,
          ⟨hx, h₁, h₂.trans (mul_le_mul_of_nonneg_right hcd hx)⟩⟩
    rw [he]
    exact ⟨upper_face hab, lower_face hcd⟩

def ray (m i : ℕ) : Lattice :=
  if i = 0 then (1, 0) else if i ≤ m then ((m + 1 - i : ℕ), 1) else (1, 2)

theorem ray_first_pos (m i : ℕ) : 0 < (ray m i).1 := by
  unfold ray
  split_ifs with hzero hle
  · norm_num
  · change 0 < (↑(m + 1 - i) : ℤ)
    omega
  · norm_num

theorem ray_slope_zero (m : ℕ) : slope (ray m 0) = 0 := by norm_num [ray, slope]

theorem ray_slope_last {m i : ℕ} (hi : m < i) : slope (ray m i) = 2 := by
  have hn : i ≠ 0 := by omega
  norm_num [ray, slope, hn, not_le.mpr hi]

theorem ray_adjacent_det {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    det (ray m i) (ray m (i + 1)) = 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · have h₁ : 1 ≤ m := hm
    norm_num [ray, det, h₁]
  · have hn : i ≠ 0 := hi₀.ne'
    have hn' : i + 1 ≠ 0 := by omega
    by_cases hj : i + 1 ≤ m
    · simp only [ray, if_neg hn, if_neg hn', if_pos hi, if_pos hj, det, mul_one]
      omega
    · have hh : m + 1 - i = 1 := by omega
      norm_num [ray, hn, hn', hi, hj, hh, det]

theorem slope_lt_of_det_one {u v : Lattice} (hu : 0 < u.1) (hv : 0 < v.1)
    (h : det u v = 1) : slope u < slope v := by
  have hu' : (0 : ℚ) < u.1 := by exact_mod_cast hu
  have hv' : (0 : ℚ) < v.1 := by exact_mod_cast hv
  apply (div_lt_div_iff₀ hu' hv').2
  have hp : 0 < u.1 * v.2 - u.2 * v.1 := by simpa [det] using show 0 < det u v by rw [h]; decide
  have hp' : (0 : ℚ) < (u.1 : ℚ) * v.2 - (u.2 : ℚ) * v.1 := by exact_mod_cast hp
  linarith only [hp', show (v.2 : ℚ) * u.1 = (u.1 : ℚ) * v.2 by ring]

theorem ray_slope_adjacent {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    slope (ray m i) < slope (ray m (i + 1)) :=
  slope_lt_of_det_one (ray_first_pos ..) (ray_first_pos ..) (ray_adjacent_det hm hi)

theorem ray_slope_mono {m : ℕ} (hm : 0 < m) : Monotone fun i ↦ slope (ray m i) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i ≤ m
  · exact (ray_slope_adjacent hm h).le
  · rw [ray_slope_last (by omega : m < i), ray_slope_last (by omega : m < i + 1)]

theorem ray_slope_strict {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hj : j ≤ m + 1) :
    slope (ray m i) < slope (ray m j) :=
  (ray_slope_adjacent hm (by omega)).trans_le (ray_slope_mono hm (by omega))

theorem ray_basis_extend (m i : ℕ) : ∃ v, BasisPair (ray m i) v := by
  by_cases h₀ : i = 0
  · exact ⟨(0, 1), basis_of_det_one (by simp [ray, h₀, det])⟩
  · by_cases h : i ≤ m
    · exact ⟨(-1, 0), basis_of_det_one (by simp [ray, h₀, h, det])⟩
    · exact ⟨(0, 1), basis_of_det_one (by simp [ray, h₀, h, det])⟩

def fan (m : ℕ) : Set (Set Point) := insert origin
  {C | ∃ i j : ℕ, i ≤ m + 1 ∧ j ≤ m + 1 ∧ (j = i ∨ j = i + 1) ∧
    C = sector (slope (ray m i)) (slope (ray m j))}

theorem fan_cell_mem {m i j : ℕ} (hi : i ≤ m + 1) (hj : j ≤ m + 1) (hij : j = i ∨ j = i + 1) :
    sector (slope (ray m i)) (slope (ray m j)) ∈ fan m := Or.inr ⟨i, j, hi, hj, hij, rfl⟩

theorem fan_finite (m : ℕ) : (fan m).Finite := by
  let cell (ij : Fin (m + 2) × Fin (m + 2)) := sector (slope (ray m ij.1)) (slope (ray m ij.2))
  refine ((Set.finite_range cell).insert origin).subset ?_
  intro C hC
  rcases hC with rfl | ⟨i, j, hi, hj, _, rfl⟩
  · exact Set.mem_insert _ _
  · exact Or.inr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩

theorem fan_smooth {m : ℕ} (hm : 0 < m) {C : Set Point} (hC : C ∈ fan m) : SmoothCone C := by
  rcases hC with rfl | ⟨i, j, hi, hj, hij, rfl⟩
  · exact .inl rfl
  · rcases hij with he | he
    · subst j
      obtain ⟨v, hv⟩ := ray_basis_extend m i
      exact .inr (.inl ⟨ray m i, v, hv, sector_eq_spanRay (ray_first_pos ..)⟩)
    · subst j
      have hi' : i ≤ m := by omega
      exact .inr (.inr ⟨_, _, basis_of_det_one (ray_adjacent_det hm hi'),
        sector_eq_spanTwo (ray_first_pos ..) (ray_first_pos ..) (ray_slope_adjacent hm hi')⟩)

theorem fan_closed_faces {m : ℕ} (hm : 0 < m) {C E : Set Point} (hC : C ∈ fan m)
    (h : ExposedFace E C) : E ∈ fan m := by
  rcases hC with rfl | ⟨i, j, hi, hj, hij, rfl⟩
  · rcases h with ⟨a, b, _, rfl⟩
    left
    ext p
    change (p = 0 ∧ a * p.1 + b * p.2 = 0) ↔ p = 0
    constructor
    · exact And.left
    · rintro rfl
      simp
  · have hs := ray_slope_mono hm (by omega : i ≤ j)
    rcases sector_faces hs h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact fan_cell_mem hi hi (Or.inl rfl)
    · exact fan_cell_mem hj hj (Or.inl rfl)
    · exact fan_cell_mem hi hj hij

theorem fan_common_face {m : ℕ} (hm : 0 < m) {C D : Set Point} (hC : C ∈ fan m)
    (hD : D ∈ fan m) : ExposedFace (C ∩ D) C ∧ ExposedFace (C ∩ D) D := by
  have hzero (a b : ℚ) : origin ∩ sector a b = origin := by
    ext p
    change (p = 0 ∧ p ∈ sector a b) ↔ p = 0
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, origin_mem_sector ..⟩⟩
  rcases hC with rfl | ⟨i, j, _, _, hij, rfl⟩ <;>
    rcases hD with rfl | ⟨k, l, _, _, hkl, rfl⟩
  · simpa only [inter_self] using And.intro (self_face origin) (self_face origin)
  · rw [hzero]
    exact ⟨self_face _, origin_face ..⟩
  · rw [inter_comm, hzero]
    exact ⟨origin_face .., self_face _⟩
  · have h := ray_slope_mono hm
    have ha : i ≤ j := by omega
    have hb : k ≤ l := by omega
    by_cases hsame : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := hsame
      rw [inter_self]
      exact ⟨self_face _, self_face _⟩
    · have hor : j ≤ k ∨ l ≤ i := by omega
      rcases hor with hor | hor
      · exact ordered_inter_faces (h ha) (h hb) (h hor)
      · rw [inter_comm]
        exact (ordered_inter_faces (h hb) (h ha) (h hor)).symm

theorem singular_sector : singularCone = sector 0 2 := by
  have hs : slope (1, 0) < slope (1, 2) := by norm_num [slope]
  simpa [slope, singularCone] using (sector_eq_spanTwo (by decide) (by decide) hs).symm

private theorem basisPair_nonzero {u v : Lattice} (h : BasisPair u v) : u ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨q, _, hu⟩ := h 0
  have hz := hu 0 (by simp)
  constructor
  · intro he
    have ho := hu (1, 0) (by simp [he])
    have hp := congrArg Prod.fst (ho.trans hz.symm)
    norm_num at hp
  · intro he
    have ho := hu (0, 1) (by simp [he])
    have hp := congrArg Prod.snd (ho.trans hz.symm)
    norm_num at hp

theorem singular_cone_not_smooth : ¬ SmoothCone singularCone := by
  have he₀ : (1, 0) ∈ singularCone := by rw [singular_sector]; norm_num [sector]
  have he₂ : (1, 2) ∈ singularCone := by rw [singular_sector]; norm_num [sector]
  rintro (h | ⟨u, v, hb, he⟩ | ⟨u, v, hb, he⟩)
  · rw [h] at he₀
    have contra := congrArg Prod.fst (show ((1, 0) : Point) = 0 from he₀)
    norm_num at contra
  · rw [he] at he₀ he₂
    obtain ⟨a, _, ha⟩ := he₀
    obtain ⟨b, _, hbb⟩ := he₂
    have hax := congrArg Prod.fst ha
    have hay := congrArg Prod.snd ha
    have hby := congrArg Prod.snd hbb
    change (1 : ℚ) = a * u.1 at hax
    change (0 : ℚ) = a * u.2 at hay
    change (2 : ℚ) = b * u.2 at hby
    have ha₀ : a ≠ 0 := by intro he; simp [he] at hax
    have hey : (u.2 : ℚ) = 0 := (mul_eq_zero.mp hay.symm).resolve_left ha₀
    simp [hey] at hby
  · have hu : rationalPoint u ∈ singularCone := by
      rw [he]
      exact ⟨1, 0, by decide, by decide, by simp⟩
    have hv : rationalPoint v ∈ singularCone := by
      rw [he]
      exact ⟨0, 1, by decide, by decide, by simp⟩
    rw [singular_sector] at hu hv
    have hulo : 0 ≤ (u.2 : ℚ) := by simpa [rationalPoint] using hu.2.1
    have hvlo : 0 ≤ (v.2 : ℚ) := by simpa [rationalPoint] using hv.2.1
    have huhi : (u.2 : ℚ) ≤ 2 * u.1 := hu.2.2
    have hvhi : (v.2 : ℚ) ≤ 2 * v.1 := hv.2.2
    rw [he] at he₀ he₂
    have low : (u.2 : ℚ) = 0 ∨ (v.2 : ℚ) = 0 := by
      obtain ⟨a, b, ha, hbb, h⟩ := he₀
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change (1 : ℚ) = a * u.1 + b * v.1 at hx
      change (0 : ℚ) = a * u.2 + b * v.2 at hy
      by_contra! hpos
      have ca : a * (u.2 : ℚ) = 0 := by linarith [mul_nonneg hbb hvlo, mul_nonneg ha hulo]
      have cb : b * (v.2 : ℚ) = 0 := by linarith [mul_nonneg hbb hvlo, mul_nonneg ha hulo]
      rw [(mul_eq_zero.mp ca).resolve_right hpos.1, (mul_eq_zero.mp cb).resolve_right hpos.2] at hx
      norm_num at hx
    have high : (u.2 : ℚ) = 2 * u.1 ∨ (v.2 : ℚ) = 2 * v.1 := by
      obtain ⟨a, b, ha, hbb, h⟩ := he₂
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change (1 : ℚ) = a * u.1 + b * v.1 at hx
      change (2 : ℚ) = a * u.2 + b * v.2 at hy
      by_contra! hpos
      have hcu : a * (2 * u.1 - u.2 : ℚ) = 0 := by
        nlinarith [mul_nonneg hbb (sub_nonneg.mpr hvhi), mul_nonneg ha (sub_nonneg.mpr huhi)]
      have hcv : b * (2 * v.1 - v.2 : ℚ) = 0 := by
        nlinarith [mul_nonneg hbb (sub_nonneg.mpr hvhi), mul_nonneg ha (sub_nonneg.mpr huhi)]
      rw [(mul_eq_zero.mp hcu).resolve_right (sub_ne_zero.mpr hpos.1.symm),
        (mul_eq_zero.mp hcv).resolve_right (sub_ne_zero.mpr hpos.2.symm)] at hx
      norm_num at hx
    have pair := basisPair_nonzero hb
    have evenCoord (p : Lattice) (h₀ : (p.2 : ℚ) = 0 ∨ (p.2 : ℚ) = 2 * p.1) :
        ∃ a : ℤ, p.2 = 2 * a := by
      rcases h₀ with h₀ | h₀
      · have hp : p.2 = 0 := by exact_mod_cast h₀
        exact ⟨0, by simp [hp]⟩
      · exact ⟨p.1, by exact_mod_cast h₀⟩
    rcases low with hlu | hlv <;> rcases high with hhu | hhv
    · apply pair.1
      have hxq : (u.1 : ℚ) = 0 := by linarith
      exact Prod.ext (by exact_mod_cast hxq) (by exact_mod_cast hlu)
    · obtain ⟨a, ha⟩ := evenCoord u (Or.inl hlu)
      obtain ⟨b, hbb⟩ := evenCoord v (Or.inr hhv)
      obtain ⟨q, hq, _⟩ := hb (0, 1)
      have hc := congrArg Prod.snd hq
      change (1 : ℤ) = q.1 * u.2 + q.2 * v.2 at hc
      rw [ha, hbb] at hc
      have heven : (1 : ℤ) = 2 * (q.1 * a + q.2 * b) := by linear_combination hc
      omega
    · obtain ⟨a, ha⟩ := evenCoord u (Or.inr hhu)
      obtain ⟨b, hbb⟩ := evenCoord v (Or.inl hlv)
      obtain ⟨q, hq, _⟩ := hb (0, 1)
      have hc := congrArg Prod.snd hq
      change (1 : ℤ) = q.1 * u.2 + q.2 * v.2 at hc
      rw [ha, hbb] at hc
      have heven : (1 : ℤ) = 2 * (q.1 * a + q.2 * b) := by linear_combination hc
      omega
    · apply pair.2
      have hxq : (v.1 : ℚ) = 0 := by linarith
      exact Prod.ext (by exact_mod_cast hxq) (by exact_mod_cast hlv)

theorem fan_covers {m : ℕ} (hm : 0 < m) : ⋃₀ fan m = singularCone := by
  rw [singular_sector]
  have hmono := ray_slope_mono hm
  have h₀ := ray_slope_zero m
  have hlast := ray_slope_last (m := m) (i := m + 1) (by omega)
  ext p
  constructor
  · rintro ⟨C, hC, hp⟩
    rcases hC with rfl | ⟨i, j, _, hj, _, rfl⟩
    · have he : p = 0 := hp
      simpa [he] using origin_mem_sector 0 2
    · rcases hp with ⟨hx, hb₁, hb₂⟩
      have hl := mul_le_mul_of_nonneg_right (hmono (Nat.zero_le i)) hx
      have hr := mul_le_mul_of_nonneg_right (hmono hj) hx
      change slope (ray m 0) * p.1 ≤ slope (ray m i) * p.1 at hl
      change slope (ray m j) * p.1 ≤ slope (ray m (m + 1)) * p.1 at hr
      rw [h₀] at hl
      rw [hlast] at hr
      exact ⟨hx, hl.trans hb₁, hb₂.trans hr⟩
  · intro hp
    by_cases hx : p.1 = 0
    · exact ⟨origin, Or.inl rfl, sector_zero_x hp hx⟩
    have hx' : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm hx)
    let s := p.2 / p.1
    have hle : s ≤ 2 := (div_le_iff₀ hx').2 hp.2.2
    have hge : 0 ≤ s := div_nonneg (by simpa using hp.2.1) hx'.le
    have hEx : ∃ j, s ≤ slope (ray m j) := ⟨m + 1, by simpa [hlast] using hle⟩
    have hj := Nat.find_spec hEx
    have hbound : Nat.find hEx ≤ m + 1 := Nat.find_min' hEx (by simpa [hlast] using hle)
    rcases Nat.eq_zero_or_pos (Nat.find hEx) with hz | hz
    · rw [hz, h₀] at hj
      exact ⟨sector (slope (ray m 0)) (slope (ray m 0)), fan_cell_mem (by omega) (by omega) (Or.inl rfl),
        by rw [h₀]; exact ⟨hp.1, (le_div_iff₀ hx').1 hge, (div_le_iff₀ hx').1 hj⟩⟩
    · let i := Nat.find hEx - 1
      have he : i + 1 = Nat.find hEx := by dsimp [i]; omega
      have hlt : i < Nat.find hEx := by dsimp [i]; omega
      have hbelow : slope (ray m i) ≤ s := (lt_of_not_ge (Nat.find_min hEx hlt)).le
      exact ⟨sector (slope (ray m i)) (slope (ray m (i + 1))),
        fan_cell_mem (by omega) (by omega) (Or.inr rfl),
        ⟨hp.1, (le_div_iff₀ hx').1 hbelow, (div_le_iff₀ hx').1 (by rw [he]; exact hj)⟩⟩

theorem fan_is_subdivision {m : ℕ} (hm : 0 < m) : Subdivision (fan m) singularCone :=
  ⟨fan_finite m, fun _ hC ↦ fan_smooth hm hC, fun _ hC _ hE ↦ fan_closed_faces hm hC hE,
    fun _ hC _ hD ↦ fan_common_face hm hC hD, fan_covers hm⟩

theorem subdivision_identity_map {F : Set (Set Point)} {C : Set Point} (h : Subdivision F C)
    {K : Set Point} (hK : K ∈ F) : Set.MapsTo id K C := by
  intro p hp
  change p ∈ C
  rw [← h.2.2.2.2]
  exact Set.mem_sUnion.mpr ⟨K, hK, hp⟩

def fan_ray_embedding {m : ℕ} (hm : 0 < m) : Fin (m + 2) ↪ ↥(fan m) where
  toFun i := ⟨sector (slope (ray m i)) (slope (ray m i)), fan_cell_mem (by omega) (by omega) (Or.inl rfl)⟩
  inj' := by
    intro i j h
    have he := congrArg Subtype.val h
    change sector (slope (ray m i)) (slope (ray m i)) =
      sector (slope (ray m j)) (slope (ray m j)) at he
    have hmem : (1, slope (ray m i)) ∈ sector (slope (ray m i)) (slope (ray m i)) := by simp [sector]
    rw [he] at hmem
    have hsl : slope (ray m i) = slope (ray m j) := by
      have hlo := hmem.2.1
      have hhi := hmem.2.2
      exact le_antisymm (by simpa using hhi) (by simpa using hlo)
    apply Fin.ext
    rcases lt_trichotomy (i : ℕ) j with hlt | he | hlt
    · exact False.elim ((ray_slope_strict hm hlt (by omega)).ne hsl)
    · exact he
    · exact False.elim ((ray_slope_strict hm hlt (by omega)).ne hsl.symm)

private theorem basis_det_ne_zero {u v : Lattice} (hb : BasisPair u v) : det u v ≠ 0 := by
  obtain ⟨a, ha, _⟩ := hb (1, 0)
  obtain ⟨b, hb', _⟩ := hb (0, 1)
  have h : (1 : ℤ) = det (a.1 • u + a.2 • v) (b.1 • u + b.2 • v) := congrArg₂ det ha hb'
  have hmul : det (a.1 • u + a.2 • v) (b.1 • u + b.2 • v) = det a b * det u v := by
    unfold det
    change (a.1 * u.1 + a.2 * v.1) * (b.1 * u.2 + b.2 * v.2) -
      (a.1 * u.2 + a.2 * v.2) * (b.1 * u.1 + b.2 * v.1) = _
    ring
  intro hz
  rw [hmul, hz, mul_zero] at h
  exact one_ne_zero h

private theorem basis_rat_coords {u v p q : Lattice} (hb : BasisPair u v)
    (hq : p = q.1 • u + q.2 • v) {s t : ℚ}
    (h : rationalPoint p = s • rationalPoint u + t • rationalPoint v) :
    s = q.1 ∧ t = q.2 := by
  have hd : u.1 * v.2 - u.2 * v.1 ≠ 0 := basis_det_ne_zero hb
  have hd' : (u.1 : ℚ) * v.2 - (u.2 : ℚ) * v.1 ≠ 0 := by exact_mod_cast hd
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (p.1 : ℚ) = s * u.1 + t * v.1 at hx
  change (p.2 : ℚ) = s * u.2 + t * v.2 at hy
  have hqx : p.1 = q.1 * u.1 + q.2 * v.1 := congrArg Prod.fst hq
  have hqy : p.2 = q.1 * u.2 + q.2 * v.2 := congrArg Prod.snd hq
  have hqx' : (p.1 : ℚ) = (q.1 : ℚ) * u.1 + (q.2 : ℚ) * v.1 := by exact_mod_cast hqx
  have hqy' : (p.2 : ℚ) = (q.1 : ℚ) * u.2 + (q.2 : ℚ) * v.2 := by exact_mod_cast hqy
  constructor <;> apply mul_right_cancel₀ hd'
  · linear_combination (v.2 : ℚ) * (hqx' - hx) - (v.1 : ℚ) * (hqy' - hy)
  · linear_combination (u.1 : ℚ) * (hqy' - hy) - (u.2 : ℚ) * (hqx' - hx)

private theorem left_basis_ray_face {u v : Lattice} (hb : BasisPair u v) :
    ExposedFace (spanRay u) (spanTwo u v) := by
  let d : ℚ := (u.1 : ℚ) * v.2 - (u.2 : ℚ) * v.1
  have hd : u.1 * v.2 - u.2 * v.1 ≠ 0 := basis_det_ne_zero hb
  have hd' : d ≠ 0 := by dsimp [d]; exact_mod_cast hd
  have hform (s t : ℚ) :
      -(u.2 : ℚ) * d * (s * u.1 + t * v.1) + (u.1 : ℚ) * d * (s * u.2 + t * v.2) = t * d ^ 2 := by
    dsimp [d]
    ring
  refine ⟨-(u.2 : ℚ) * d, (u.1 : ℚ) * d, ?_, ?_⟩
  · rintro p ⟨s, t, hs, ht, rfl⟩
    change 0 ≤ -(u.2 : ℚ) * d * (s * u.1 + t * v.1) + (u.1 : ℚ) * d * (s * u.2 + t * v.2)
    rw [hform]
    exact mul_nonneg ht (sq_nonneg d)
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, 0, hs, le_rfl, by simp⟩, ?_⟩
      simpa [rationalPoint] using hform s 0
    · rintro ⟨⟨s, t, hs, _, rfl⟩, hz⟩
      change -(u.2 : ℚ) * d * (s * u.1 + t * v.1) + (u.1 : ℚ) * d * (s * u.2 + t * v.2) = 0 at hz
      rw [hform] at hz
      have ht : t = 0 := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hd')
      exact ⟨s, hs, by simp [ht]⟩

private theorem basis_pair_swap {u v : Lattice} (hb : BasisPair u v) : BasisPair v u := by
  intro p
  obtain ⟨q, hq, hu⟩ := hb p
  refine ⟨q.swap, by simpa [add_comm] using hq, ?_⟩
  intro r hr
  have h := hu r.swap (by simpa [add_comm] using hr)
  simpa using congrArg Prod.swap h

private theorem span_two_comm (u v : Lattice) : spanTwo u v = spanTwo v u := by
  ext p
  constructor <;> rintro ⟨s, t, hs, ht, h⟩ <;> exact ⟨t, s, ht, hs, by simpa [add_comm] using h⟩

private theorem first_pos_of_sector {a b : ℚ} {u : Lattice} (hu : u ≠ 0)
    (h : rationalPoint u ∈ sector a b) : 0 < u.1 := by
  have hnonneg : 0 ≤ u.1 := by exact_mod_cast (show (0 : ℚ) ≤ u.1 from h.1)
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  intro hx
  have hz := sector_zero_x h (show (u.1 : ℚ) = 0 by exact_mod_cast hx)
  have hy : u.2 = 0 := by exact_mod_cast (show (u.2 : ℚ) = 0 from congrArg Prod.snd hz)
  exact hu (Prod.ext hx hy)

private theorem unit_ray_face {a b : ℚ} {C : Set Point} (hC : SmoothCone C)
    (hsub : C ⊆ sector a b) {p : Lattice} (hunit : p.1 = 1) (hp : rationalPoint p ∈ C) :
    ExposedFace (spanRay p) C := by
  rcases hC with rfl | ⟨u, v, hb, rfl⟩ | ⟨u, v, hb, rfl⟩
  · have hz : rationalPoint p = 0 := hp
    have hx := congrArg Prod.fst hz
    change (p.1 : ℚ) = 0 at hx
    norm_num [hunit] at hx
  · obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨q, hq, _⟩ := hb p
    obtain ⟨hqs, hqzero⟩ := basis_rat_coords hb hq (show rationalPoint p =
      s • rationalPoint u + (0 : ℚ) • rationalPoint v by simpa using hps)
    have hq₂ : q.2 = 0 := by exact_mod_cast hqzero.symm
    have hu : rationalPoint u ∈ spanRay u := ⟨1, by norm_num, by simp⟩
    have hux := first_pos_of_sector (basisPair_nonzero hb).1 (hsub hu)
    have hqx : p.1 = q.1 * u.1 + q.2 * v.1 := congrArg Prod.fst hq
    rw [hunit, hq₂, zero_mul, add_zero] at hqx
    have hq₀ : 0 ≤ q.1 := by rw [hqs] at hs; exact_mod_cast hs
    have hqne : q.1 ≠ 0 := by intro hz; simp [hz] at hqx
    have hqle : q.1 ≤ 1 := by
      nlinarith only [hqx, mul_nonneg hq₀ (show 0 ≤ u.1 - 1 by omega)]
    have hq₁ : q.1 = 1 := by omega
    have he : p = u := by simpa [hq₁, hq₂] using hq
    rw [he]
    exact self_face _
  · obtain ⟨s, t, hs, ht, hps⟩ := hp
    obtain ⟨q, hq, _⟩ := hb p
    obtain ⟨hqs, hqt⟩ := basis_rat_coords hb hq hps
    have hu : rationalPoint u ∈ spanTwo u v := ⟨1, 0, by norm_num, by norm_num, by simp⟩
    have hv : rationalPoint v ∈ spanTwo u v := ⟨0, 1, by norm_num, by norm_num, by simp⟩
    have hux := first_pos_of_sector (basisPair_nonzero hb).1 (hsub hu)
    have hvx := first_pos_of_sector (basisPair_nonzero hb).2 (hsub hv)
    have hqx : p.1 = q.1 * u.1 + q.2 * v.1 := congrArg Prod.fst hq
    rw [hunit] at hqx
    have hq₁ : 0 ≤ q.1 := by rw [hqs] at hs; exact_mod_cast hs
    have hq₂ : 0 ≤ q.2 := by rw [hqt] at ht; exact_mod_cast ht
    have hqle : q.1 + q.2 ≤ 1 := by
      nlinarith only [hqx, mul_nonneg hq₁ (show 0 ≤ u.1 - 1 by omega),
        mul_nonneg hq₂ (show 0 ≤ v.1 - 1 by omega)]
    by_cases hqz : q.1 = 0
    · have hqne : q.2 ≠ 0 := by intro hz; simp [hqz, hz] at hqx
      have hqone : q.2 = 1 := by omega
      have he : p = v := by simpa [hqz, hqone] using hq
      rw [he, span_two_comm]
      exact left_basis_ray_face (basis_pair_swap hb)
    · have hqone : q.1 = 1 := by omega
      have hz : q.2 = 0 := by omega
      have he : p = u := by simpa [hqone, hz] using hq
      rw [he]
      exact left_basis_ray_face hb

private theorem wide_cone_sector {n : ℕ} (hn : 0 < n) : wideCone n = sector 0 n := by
  have hs : slope (1, 0) < slope (1, (n : ℤ)) := by
    simp [slope]
    exact_mod_cast hn
  simpa [slope, wideCone] using (sector_eq_spanTwo (by decide) (by norm_num) hs).symm

private theorem wide_cone_not_smooth {n : ℕ} (hn : 2 ≤ n) : ¬ SmoothCone (wideCone n) := by
  rw [wide_cone_sector (by omega : 0 < n)]
  intro h
  have hn' : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : rationalPoint (1, 1) ∈ sector 0 n := by simpa [rationalPoint, sector] using hn'.le
  have hf := unit_ray_face h (fun _ hmem ↦ hmem) (p := (1, 1)) rfl hp
  have hr : sector 1 1 = spanRay (1, 1) := by
    simpa [slope] using (sector_eq_spanRay (u := (1, 1)) (by decide))
  rw [← hr] at hf
  have h₁ : ((1, 1) : Point) ∈ sector 1 1 := by norm_num [sector]
  rcases sector_faces (by positivity : (0 : ℚ) ≤ n) hf with he | he | he | he
  · simp [he, origin] at h₁
  · rw [he] at h₁
    norm_num [sector] at h₁
  · rw [he] at h₁
    exact (not_le_of_gt hn') (by simpa using h₁.2.1)
  · have h₀ : ((1, 0) : Point) ∈ sector 0 n := by simp [sector]
    rw [← he] at h₀
    norm_num [sector] at h₀

private def wide_cone_ray_embedding {n : ℕ} (hn : 0 < n) {F : Set (Set Point)}
    (hF : Subdivision F (wideCone n)) : Fin (n + 1) ↪ ↥F where
  toFun i := ⟨spanRay (1, (i.val : ℤ)), by
    have hi : i.val ≤ n := by omega
    have hp : rationalPoint (1, (i.val : ℤ)) ∈ sector 0 n := by
      simpa [sector, rationalPoint] using hi
    have hp' : rationalPoint (1, (i.val : ℤ)) ∈ ⋃₀ F := by rw [hF.2.2.2.2, wide_cone_sector hn]; exact hp
    obtain ⟨K, hK, hmem⟩ := Set.mem_sUnion.mp hp'
    have hsub : K ⊆ sector 0 n := by
      rw [← wide_cone_sector hn]
      exact subdivision_identity_map hF hK
    exact hF.2.2.1 K hK _ (unit_ray_face (hF.2.1 K hK) hsub rfl hmem)⟩
  inj' := by
    intro i j h
    have he : spanRay (1, (i.val : ℤ)) = spanRay (1, (j.val : ℤ)) := congrArg Subtype.val h
    have hi : sector i.val i.val = spanRay (1, (i.val : ℤ)) := by
      simpa [slope] using (sector_eq_spanRay (u := (1, (i.val : ℤ))) (by norm_num))
    have hj : sector j.val j.val = spanRay (1, (j.val : ℤ)) := by
      simpa [slope] using (sector_eq_spanRay (u := (1, (j.val : ℤ))) (by norm_num))
    rw [← hi, ← hj] at he
    have hp : ((1, (i.val : ℚ)) : Point) ∈ sector i.val i.val := by simp [sector]
    rw [he] at hp
    have hle : (j.val : ℚ) ≤ i.val := by simpa using hp.2.1
    have hge : (i.val : ℚ) ≤ j.val := by simpa using hp.2.2
    apply Fin.ext
    exact_mod_cast le_antisymm hge hle

open FirstOrder FirstOrder.Language Cardinal

universe u v

private theorem count_compactness {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) (count : ℕ → L.Sentence)
    (hfinite : ∀ M : Theory.ModelType.{u, v, max u v} T, ∃ n, ¬ (M ⊨ count n))
    (hlarge : ∀ n, ∃ M : Theory.ModelType.{u, v, max u v} T, ∀ k ≤ n, M ⊨ count k) : False := by
  let U : ℕ → L.Theory := fun n ↦ T ∪ {φ | ∃ k ≤ n, φ = count k}
  have hmono : Monotone U := by
    intro n m hnm φ hφ
    rcases hφ with ht | ⟨k, hk, he⟩
    · exact Or.inl ht
    · exact Or.inr ⟨k, hk.trans hnm, he⟩
  have hU (n : ℕ) : (U n).IsSatisfiable := by
    obtain ⟨M, hMcount⟩ := hlarge n
    have hM : M ⊨ U n := by
      constructor
      intro φ hφ
      rcases hφ with ht | ⟨k, hk, rfl⟩
      · exact Theory.realize_sentence_of_mem T ht
      · exact hMcount k hk
    exact Theory.Model.isSatisfiable M
  obtain ⟨B⟩ := (Theory.isSatisfiable_directed_union_iff hmono.directed_le).2 hU
  have hT : T ⊆ ⋃ n, U n := fun φ hφ ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hφ⟩
  let M : Theory.ModelType.{u, v, max u v} T := (B.is_model.mono hT).bundled
  obtain ⟨n, hfail⟩ := hfinite M
  apply hfail
  show B ⊨ count n
  exact Theory.realize_sentence_of_mem (⋃ j, U j)
    (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨n, le_rfl, rfl⟩⟩)

theorem no_finite_resolution_theory {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) (count : ℕ → L.Sentence) : ¬ FiniteResolutionTheory T count := by
  intro h
  apply count_compactness T count h.1
  intro n
  obtain ⟨M, hM⟩ := h.2 (fan (n + 1)) (fan_is_subdivision (by omega))
  refine ⟨M, fun k hk ↦ hM k ?_⟩
  exact ⟨(Fin.castLEEmb (by omega : k ≤ (n + 1) + 2)).trans
    (fan_ray_embedding (m := n + 1) (by omega))⟩

theorem no_resolves_wide_cone_family {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) (count : ℕ → L.Sentence) : ¬ ResolvesWideConeFamily T count := by
  intro h
  apply count_compactness T count h.1
  intro n
  obtain ⟨F, hF, M, hM⟩ := h.2 (n + 2) (by omega)
  refine ⟨M, fun k hk ↦ hM k ?_⟩
  exact ⟨(Fin.castLEEmb (by omega : k ≤ n + 2 + 1)).trans
    (wide_cone_ray_embedding (by omega) hF)⟩

theorem no_cone_universe_resolution_theory {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) : ¬ ConeUniverseResolutionTheory T := by
  intro h
  apply no_finite_resolution_theory T (Sentence.cardGe L)
  constructor
  · intro M
    by_contra! hcount
    have hM : M ⊨ L.infiniteTheory := by
      constructor
      rintro φ ⟨n, rfl⟩
      exact hcount n
    have hinf : Infinite M := (L.model_infiniteTheory_iff (M := M)).1 hM
    exact (not_finite_iff_infinite.mpr hinf) (h.1 M)
  · intro F hF
    obtain ⟨M, ⟨e⟩⟩ := h.2 F hF
    refine ⟨M, ?_⟩
    rintro n ⟨f⟩
    rw [Sentence.realize_cardGe]
    have g := f.trans e.symm.toEmbedding
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective g.injective

end OMA.Toric243682


theorem OMA.solution : type_of% @OMA.S_mo_243682.main := by
  refine ⟨OMA.Toric243682.singular_cone_not_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hm : 0 < n + 1 := by omega
    exact ⟨OMA.Toric243682.fan (n + 1), OMA.Toric243682.fan_is_subdivision hm,
      ⟨(Fin.castLEEmb (by omega : n ≤ n + 1 + 2)).trans (OMA.Toric243682.fan_ray_embedding hm)⟩⟩
  · intro n hn
    exact ⟨OMA.Toric243682.wide_cone_not_smooth hn,
      fun F hF ↦ ⟨OMA.Toric243682.wide_cone_ray_embedding (by omega) hF⟩⟩
  · intro L T count
    exact OMA.Toric243682.no_finite_resolution_theory T count
  · intro L T count
    exact OMA.Toric243682.no_resolves_wide_cone_family T count
  · intro L T
    exact OMA.Toric243682.no_cone_universe_resolution_theory T
