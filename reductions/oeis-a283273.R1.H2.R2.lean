import OMAReductions.R_oeis_a283273_R1

-- Credit: @Falcury
-- At fixed s the plane x + 2y + 3z = s gives the form [3,2,5]
-- of discriminant -56. Negating both variables can fix the residue
-- modulo seven. The cone test controls whether this costs the sign of z.
namespace OMA.R_oeis_a283273_R1_H2_R2

lemma invert {n s a b : ℤ}
    (h : 14*n = s^2 + 3*a^2 + 2*a*b + 5*b^2)
    (hc : 7 ∣ 3*a+b-2*s) (hz : a+5*b ≤ 3*s) :
    ∃ (x y : ℤ) (z : ℕ), n = x^2 + y^2 + (z:ℤ)^2 ∧ x+2*y+3*z = s := by
  have hp : Prime (2 : ℤ) := by norm_num
  have h2 : (2 : ℤ) ∣ (3*s-a-5*b)^2 := by
    refine ⟨7*n + 4*s^2 - a^2 + 10*b^2 - 3*s*a - 15*s*b + 4*a*b, ?_⟩
    linear_combination -h
  have hd := hp.dvd_of_dvd_pow h2
  have h14 : 14 ∣ 3*s-a-5*b := by omega
  obtain ⟨z, he⟩ := h14
  refine ⟨2*b+5*z-s, s-b-4*z, z.toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  constructor
  · have ea : a = 3*s-5*b-14*z := by omega
    rw [ea] at h
    linarith only [h]
  · ring

lemma orient {n s a b : ℤ} (hs : 0 ≤ s)
    (h : 14*n = s^2 + 3*a^2 + 2*a*b + 5*b^2)
    (good : 5*n ≤ s^2+a^2 ∨ 7 ∣ s) :
    ∃ (x y : ℤ) (z : ℕ), n = x^2 + y^2 + (z:ℤ)^2 ∧ x+2*y+3*z = s := by
  have hp : Prime (7 : ℤ) := by norm_num
  have hd : (7 : ℤ) ∣ (3*a+b-2*s)*(3*a+b+2*s) := by
    refine ⟨6*n-2*b^2-s^2, ?_⟩
    linear_combination -3*h
  have hn : 14*n = s^2 + 3*(-a)^2 + 2*(-a)*(-b) + 5*(-b)^2 := by
    rw [h]
    ring
  have dis := hp.dvd_or_dvd hd
  rcases good with hc | hc
  · have band : (a+5*b)^2 ≤ (3*s)^2 := by linarith only [h,hc]
    rcases dis with hd | hd
    · exact invert h hd (by nlinarith only [band, hs])
    · apply invert hn (by omega)
      nlinarith only [band, hs]
  · by_cases ht : a+5*b ≤ 0
    · exact invert h (by omega) (by omega)
    · exact invert hn (by omega) (by omega)

/-- The forward map, including the orientation used to recover z. -/
lemma encode {n s x y z : ℤ} (h : n = x^2 + y^2 + z^2)
    (hs : x+2*y+3*z = s) :
    ∃ a b : ℤ, 14*n = s^2 + 3*a^2 + 2*a*b + 5*b^2 ∧
      7 ∣ 3*a+b-2*s ∧ a+5*b = 3*s-14*z := by
  refine ⟨y-2*x, x+y-z, ?_, ⟨-x-z, ?_⟩, ?_⟩ <;> rw [← hs] <;> try rw [h]
  all_goals ring

/-- Explicit witnesses for exceptions to the sufficient cone and residue test. -/
lemma recorded (n : ℕ)
    (hn : n ∈ [1593, 1761, 1857, 1873, 2386, 3441, 3529, 7387, 7406, 16921, 19090, 23313, 33961, 74841, 109153, 472882]) :
    ∃ (x y : ℤ) (z : ℕ), (n:ℤ) = x^2 + y^2 + (z:ℤ)^2 ∧
      ∃ t : ℤ, x+2*y+3*z = t^2 ∨ x+2*y+3*z = 2*t^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨13, -32, 20, by decide, 3, .inl (by decide)⟩
  · exact ⟨11, -34, 22, by decide, 3, .inl (by decide)⟩
  · exact ⟨-37, -2, 22, by decide, 5, .inl (by decide)⟩
  · exact ⟨1, -36, 24, by decide, 1, .inl (by decide)⟩
  · exact ⟨-44, 3, 21, by decide, 5, .inl (by decide)⟩
  · exact ⟨-4, -20, 55, by decide, 11, .inl (by decide)⟩
  · exact ⟨21, -48, 28, by decide, 3, .inl (by decide)⟩
  · exact ⟨69, -49, 15, by decide, 4, .inl (by decide)⟩
  · exact ⟨47, -66, 29, by decide, 1, .inr (by decide)⟩
  · exact ⟨-78, -54, 89, by decide, 9, .inl (by decide)⟩
  · exact ⟨-132, 35, 21, by decide, 1, .inl (by decide)⟩
  · exact ⟨-146, 34, 29, by decide, 3, .inl (by decide)⟩
  · exact ⟨111, -102, 106, by decide, 15, .inl (by decide)⟩
  · exact ⟨71, -230, 130, by decide, 1, .inl (by decide)⟩
  · exact ⟨201, -244, 96, by decide, 1, .inl (by decide)⟩
  · exact ⟨-585, -111, 344, by decide, 15, .inl (by decide)⟩

/-- No congruence, orientation or sign condition on the binary form. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

/-- The remaining sign problem only concerns represented n for which every
representation misses the cone and has nonzero s modulo seven. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    n ∉ [1593, 1761, 1857, 1873, 2386, 3441, 3529, 7387, 7406, 16921, 19090, 23313, 33961, 74841, 109153, 472882] →
    (∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2) →
    (∀ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) →
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 →
      s^2+a^2 < 5*(n:ℤ) ∧ ¬ 7 ∣ s) →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 ∧
      7 ∣ 3*a+b-2*s ∧ a+5*b ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1.H2 := by
  intro h1 h2 n hn h4 h8
  by_cases hr : n ∈ [1593, 1761, 1857, 1873, 2386, 3441, 3529, 7387, 7406, 16921, 19090, 23313, 33961, 74841, 109153, 472882]
  · exact recorded n hr
  have hex := h1 n hn h4 h8
  have aux : ∃ s t : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      ∃ (x y : ℤ) (z : ℕ), (n:ℤ) = x^2 + y^2 + (z:ℤ)^2 ∧ x+2*y+3*z = s := by
    by_cases h : ∀ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) →
        14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 →
        s^2+a^2 < 5*(n:ℤ) ∧ ¬ 7 ∣ s
    · obtain ⟨s,t,a,b,hs,eqn,r,c⟩ := h2 n hn h4 h8 hr hex h
      refine ⟨s,t,hs,invert eqn r ?_⟩
      rcases hs with rfl | rfl <;> nlinarith [sq_nonneg t]
    · push Not at h
      obtain ⟨s,t,a,b,hs,eqn,bad⟩ := h
      refine ⟨s,t,hs,orient ?_ eqn (by omega)⟩
      rcases hs with rfl | rfl <;> positivity
  obtain ⟨s,t,hs,x,y,z,eqn,lin⟩ := aux
  exact ⟨x,y,z,eqn,t,lin ▸ hs⟩

end OMA.R_oeis_a283273_R1_H2_R2
