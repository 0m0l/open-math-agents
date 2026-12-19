import OMAReductions.R_mse_4498168_R1

-- Reduction mse-4498168.R1.H2.R1 of step mse-4498168.R1.H2
-- Credit: @Sovexe

namespace OMA.R_mse_4498168_R1_H2_R1

/-- The two odd squares are 64m apart, with m odd. -/
def H1 : Prop :=
  ∀ x y v m : ℕ, 0 < y → y < x → Odd v → 0 < m → Odd m →
    IsSquare (v^2 + 64*m) →
    let s := v^2 + 32*m
    x^8 ≠ y^8 + m*s*(s^2 + (32*m)^2)

/-- In the remaining case the gap is a multiple of 1024. -/
def H2 : Prop :=
  ∀ x y v m : ℕ, 0 < y → y < x → Odd v → 0 < m → 16 ∣ m →
    IsSquare (v^2 + 64*m) →
    let s := v^2 + 32*m
    x^8 ≠ y^8 + m*s*(s^2 + (32*m)^2)

lemma odd_half {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    ∃ r : ℕ, Odd r ∧ u^2 + v^2 = 2*r := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact ⟨2*(a^2+a+b^2+b)+1, ⟨_, rfl⟩, by ring⟩

lemma square_gap {u v x y : ℕ} (hu : Odd u) (hv : Odd v) (vu : v < u)
    (yx : y < x) (h : v^8 + (2*x)^8 = u^8 + (2*y)^8) :
    64 ∣ u^2 - v^2 := by
  obtain ⟨r, hr, er⟩ := odd_half hu hv
  obtain ⟨s, hs, es⟩ := odd_half (hu.pow : Odd (u^2)) (hv.pow : Odd (v^2))
  have fac : (u^2-v^2)*(r*s) = 64*(x^8-y^8) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * ((u^2-v^2)*(r*s)) = (u^2-v^2) * (2*r) * (2*s) := by ring
      _ = (u^2-v^2) * (u^2+v^2) * ((u^2)^2+(v^2)^2) := by rw [er,es]
      _ = 4 * (64*(x^8-y^8)) := by
        zify [Nat.pow_le_pow_left vu.le 2, Nat.pow_le_pow_left yx.le 8] at h ⊢
        linear_combination -h
  have cop : Nat.Coprime 64 (r*s) := (hr.mul hs).coprime_two_left.pow_left 6
  exact cop.dvd_of_dvd_mul_right ⟨_,fac⟩

lemma eighth_residue (x : ℕ) : x^8 % 16 = 0 ∨ x^8 % 16 = 1 := by
  have test : ∀ a : Fin 16, a.val^8 % 16 = 0 ∨ a.val^8 % 16 = 1 := by decide
  rw [Nat.pow_mod]
  exact test ⟨x%16, Nat.mod_lt _ (by decide)⟩

lemma gap_class {x y m r : ℕ} (hr : Odd r) (e : x^8 = y^8 + m*r) :
    Odd m ∨ 16 ∣ m := by
  by_cases ho : Odd m
  · exact Or.inl ho
  right
  have cop : Nat.Coprime 16 r := hr.coprime_two_left.pow_left 4
  apply cop.dvd_of_dvd_mul_right
  have ev : Even (m*r) := (Nat.not_odd_iff_even.mp ho).mul_right r
  rw [Nat.even_iff] at ev
  have hx := eighth_residue x
  have hy := eighth_residue y
  omega

lemma normalized (a : H1) (b : H2) {v u E F : ℕ} (hv : Odd v) (hu : Odd u)
    (hE : Even E) (hF : Even F) (pos : 0 < F) (vu : v < u) (fe : F < E) :
    v^8 + E^8 ≠ u^8 + F^8 := by
  rw [even_iff_two_dvd] at hE hF
  obtain ⟨x,rfl⟩ := hE
  obtain ⟨y,rfl⟩ := hF
  intro h
  have yx : y < x := by omega
  obtain ⟨m, hm⟩ := square_gap hu hv vu yx h
  have hsq := Nat.pow_lt_pow_left vu (by decide : 2 ≠ 0)
  have mp : 0 < m := by omega
  have eq : u^2 = v^2 + 64*m := by omega
  have square : IsSquare (v^2+64*m) := ⟨u, by rw [← eq, pow_two]⟩
  let s := v^2 + 32*m
  have os : Odd s := (hv.pow : Odd (v^2)).add_even (by exact (show Even 32 by decide).mul_right m)
  have other : Odd (s^2 + (32*m)^2) :=
    (os.pow : Odd (s^2)).add_even (((show Even 32 by decide).mul_right m).pow_of_ne_zero (by decide))
  have ident : x^8 = y^8 + m*s*(s^2 + (32*m)^2) := by
    rw [show u^8 = (u^2)^4 by ring, eq] at h
    dsimp [s]
    linarith only [h]
  rcases gap_class (os.mul other) (by rw [← mul_assoc]; exact ident :
      x^8 = y^8 + m*(s*(s^2 + (32*m)^2))) with odd | dvd
  · exact a x y v m (by omega) yx hv mp odd square ident
  · exact b x y v m (by omega) yx hv mp dvd square ident

theorem main : H1 → H2 → OMA.R_mse_4498168_R1.H2 := by
  intro a b A B C D ha ac cd db _ _ ab cd' h
  rcases Nat.even_or_odd A with ea | oa
  · have ob := ab.mp ea
    rcases Nat.even_or_odd C with ec | oc
    · exact normalized a b (cd'.mp ec) ob ec ea ha db ac (by linarith only [h])
    · have ed := Nat.not_odd_iff_even.mp (fun od => Nat.not_even_iff_odd.mpr oc (cd'.mpr od))
      exact normalized a b oc ob ed ea ha (by omega) (by omega) (by linarith only [h])
  · have eb := Nat.not_odd_iff_even.mp (fun ob => Nat.not_even_iff_odd.mpr oa (ab.mpr ob))
    rcases Nat.even_or_odd C with ec | oc
    · exact normalized a b oa (cd'.mp ec) eb ec (by omega) (by omega) (by omega) (by linarith only [h])
    · have ed := Nat.not_odd_iff_even.mp (fun od => Nat.not_even_iff_odd.mpr oc (cd'.mpr od))
      exact normalized a b oa oc eb ed (by omega) ac db (by linarith only [h])

end OMA.R_mse_4498168_R1_H2_R1
