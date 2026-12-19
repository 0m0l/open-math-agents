import OMAStatements.S_mo_103413
import Mathlib

namespace R103413

open OMA.S_mo_103413

lemma nz (x y z t : ℚ) (h : Solutions x y z t) (ht : t ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x - y ≠ 0 ∧ y - z ≠ 0 ∧ z - x ≠ 0 := by
  have hprod : x * (y - z) * y * (z - x) * z * (x - y) ≠ 0 := by
    unfold Solutions at h
    rw [h]
    exact pow_ne_zero 2 ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> apply hprod <;> simp [h0]

lemma part3 (u : ℚ) (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) : ∃ p : Point, p.u = u := by
  have h1 : u ^ 2 - 1 ≠ 0 := by
    intro h
    have h2 : (u - 1) * (u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hu1 (by linarith)
    · exact hum1 (by linarith)
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have hxyz : (-1 : ℚ) * ((u ^ 2 - 1) / 2) * (-(u ^ 2 + 1) / 2) ≠ 0 := by
    have e : (-1 : ℚ) * ((u ^ 2 - 1) / 2) * (-(u ^ 2 + 1) / 2) = (u ^ 2 - 1) * (u ^ 2 + 1) / 4 := by
      ring
    rw [e]
    exact div_ne_zero (mul_ne_zero h1 h2) (by norm_num)
  refine ⟨⟨-1, (u ^ 2 - 1) / 2, -(u ^ 2 + 1) / 2,
    u * ((-1 : ℚ) * ((u ^ 2 - 1) / 2) * (-(u ^ 2 + 1) / 2)), ?_, ?_⟩, ?_⟩
  · unfold Solutions
    ring
  · exact mul_ne_zero hxyz (mul_ne_zero hu0 hxyz)
  · show u * ((-1 : ℚ) * ((u ^ 2 - 1) / 2) * (-(u ^ 2 + 1) / 2)) /
      ((-1 : ℚ) * ((u ^ 2 - 1) / 2) * (-(u ^ 2 + 1) / 2)) = u
    exact mul_div_cancel_right₀ u hxyz

lemma part1 (x y z t : ℚ) : Solutions x y z t ↔
    ((x*y*z*(y-z)*(z-x)*(x-y) = 0) ∧ t = 0) ∨
    (∃ s a u d : ℚ, s ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ u ≠ 0 ∧
      d^2 = B a u ^ 2 - 4*a ∧
      x = s*a ∧ y = s ∧ z = s*((B a u + d)/2) ∧ t = x*y*z*u) := by
  constructor
  · intro h
    by_cases ht : t = 0
    · left
      refine ⟨?_, ht⟩
      unfold Solutions at h
      rw [ht] at h
      linear_combination h
    · right
      obtain ⟨hx, hy, hz, hxy, hyz, hzx⟩ := nz x y z t h ht
      have hxyz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
      have ha1 : x / y - 1 ≠ 0 := by
        rw [div_sub_one hy]
        exact div_ne_zero hxy hy
      have key : (z / y) ^ 2 - B (x / y) (t / (x * y * z)) * (z / y) + x / y = 0 := by
        have e : (z / y) ^ 2 - B (x / y) (t / (x * y * z)) * (z / y) + x / y =
            (t ^ 2 - x * (y - z) * y * (z - x) * z * (x - y)) / (x * y ^ 3 * z * (x - y)) := by
          unfold B
          rw [div_sub_one hy]
          field_simp
          try ring
        rw [e]
        unfold Solutions at h
        rw [← h, sub_self, zero_div]
      refine ⟨y, x / y, t / (x * y * z), 2 * (z / y) - B (x / y) (t / (x * y * z)), hy,
        div_ne_zero hx hy, ?_, div_ne_zero ht hxyz, ?_, ?_, rfl, ?_, ?_⟩
      · intro h1
        apply ha1
        rw [h1, sub_self]
      · linear_combination 4 * key
      · field_simp
      · rw [show (B (x / y) (t / (x * y * z)) + (2 * (z / y) - B (x / y) (t / (x * y * z)))) / 2
          = z / y by ring]
        field_simp
      · field_simp
  · rintro (⟨h0, rfl⟩ | ⟨s, a, u, d, hs, ha, ha1, hu, hd, rfl, rfl, rfl, rfl⟩)
    · unfold Solutions
      linear_combination h0
    · unfold Solutions
      set w := (B a u + d) / 2 with hw
      have key : w ^ 2 - B a u * w + a = 0 := by
        rw [hw]
        linear_combination (1 / 4) * hd
      have ha1' : a - 1 ≠ 0 := sub_ne_zero.2 ha1
      have hB : B a u * (a - 1) = (1 + a) * (a - 1) - u ^ 2 * a := by
        unfold B
        field_simp
        try ring
      linear_combination (-y ^ 6 * a * w * (a - 1)) * key + (-y ^ 6 * a * w ^ 2) * hB

lemma part2 (u x y z : ℚ) (h : Level u x y z) (hxyz : x * y * z ≠ 0) :
    Level u (y*z/x) y z ∧ Level u x (z*x/y) z ∧ Level u x y (x*y/z) := by
  have hx : x ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hy : y ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hz : z ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  unfold Level at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · have e : (y - z) * (z - y * z / x) * (y * z / x - y) - u ^ 2 * (y * z / x) * y * z =
        (y * z / x ^ 2) * ((y - z) * (z - x) * (x - y) - u ^ 2 * x * y * z) := by
      field_simp
      try ring
    linear_combination e + (y * z / x ^ 2) * h
  · have e : (z * x / y - z) * (z - x) * (x - z * x / y) - u ^ 2 * x * (z * x / y) * z =
        (z * x / y ^ 2) * ((y - z) * (z - x) * (x - y) - u ^ 2 * x * y * z) := by
      field_simp
      try ring
    linear_combination e + (z * x / y ^ 2) * h
  · have e : (y - x * y / z) * (x * y / z - x) * (x - y) - u ^ 2 * x * y * (x * y / z) =
        (x * y / z ^ 2) * ((y - z) * (z - x) * (x - y) - u ^ 2 * x * y * z) := by
      field_simp
      try ring
    linear_combination e + (x * y / z ^ 2) * h

lemma part4 : Countable Lattices ∧ Infinite Lattices := by
  have hinj : Function.Injective (fun p : Point => (p.x, p.y, p.z, p.t)) := by
    intro p q hpq
    cases p
    cases q
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpq
    rfl
  have : Countable Point := hinj.countable
  refine ⟨Function.Surjective.countable (f := Quot.mk _) (fun q => Quot.exists_rep q), ?_⟩
  let f : Lattices → ℚ := Quot.lift Point.u (fun p q h => by
    induction h with
    | rel _ _ hs => exact hs.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hfr : (Set.range f).Finite := Set.finite_range f
  have hsub : Set.range (fun n : ℕ => (n : ℚ) + 2) ⊆ Set.range f := by
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    obtain ⟨p, hp⟩ := part3 ((n : ℚ) + 2) (by intro h; linarith) (by intro h; linarith)
      (by intro h; linarith)
    exact ⟨Quot.mk _ p, hp⟩
  have hinf : (Set.range (fun n : ℕ => (n : ℚ) + 2)).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  exact hinf (hfr.subset hsub)

lemma part5 (x y z t : ℚ) (h : Solutions x y z t) (ht : t ≠ 0) :
    let v := t/(x*(y-z))
    let z' := -y*(z-x)/(y-z)
    let t' := x*(y-z')*v
    x*y*z'*t' ≠ 0 ∧ Solutions x y z' t' ∧
      t'/(x*y*z') = (t/(x*y*z)) * ((x-y)*z/((y-z)*(z-x))) := by
  obtain ⟨hx, hy, hz, hxy, hyz, hzx⟩ := nz x y z t h ht
  have hyx : y - x ≠ 0 := fun h0 => hxy (by linarith)
  intro v z' t'
  have hz' : z' = -y * (z - x) / (y - z) := rfl
  have ht' : t' = y * (y - x) * t / (y - z) ^ 2 := by
    simp only [t', v, z']
    field_simp
    try ring
  have hyz' : y - z' = y * (y - x) / (y - z) := by
    rw [hz']
    field_simp
    try ring
  have hz'x : z' - x = z * (x - y) / (y - z) := by
    rw [hz']
    field_simp
    try ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ht', hz']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.2 hy) hzx) hyz))
      (div_ne_zero (mul_ne_zero (mul_ne_zero hy hyx) ht) (pow_ne_zero 2 hyz))
  · unfold Solutions at h ⊢
    rw [hyz', hz'x, ht', hz']
    rw [div_pow, mul_pow, ← h]
    field_simp
    try ring
  · rw [ht', hz']
    field_simp
    try ring

end R103413

theorem OMA.solution : type_of% @OMA.S_mo_103413.main := by
  refine ⟨R103413.part1, fun u x y z h hxyz => R103413.part2 u x y z h hxyz,
    R103413.part3, R103413.part4, fun x y z t h ht => R103413.part5 x y z t h ht⟩
