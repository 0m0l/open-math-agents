import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1

private theorem prime_ge_five {p d : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (h₂ : ¬ 2 ∣ d) (h₃ : ¬ 3 ∣ d) : 5 ≤ p := by
  have hp₂ := hp.two_le
  have hne₂ : p ≠ 2 := by rintro rfl; exact h₂ hd
  have hne₃ : p ≠ 3 := by rintro rfl; exact h₃ hd
  have hne₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  omega

private theorem split_two (n : ℕ) : 0 < n →
    ∃ a w : ℕ, n = 2 ^ a * w ∧ ¬ 2 ∣ w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : 2 ∣ n
    · obtain ⟨k, hk⟩ := he
      obtain ⟨a, w, hw, hodd⟩ := ih k (by omega) (by omega)
      refine ⟨a + 1, w, ?_, hodd⟩
      rw [hk, hw, pow_succ] <;> ac_rfl
    · exact ⟨0, n, by simp, he⟩

private theorem remove_three {x : ℕ} (hx : ¬ 9 ∣ x) :
    ∃ s A : ℕ, (s = 1 ∨ s = 3) ∧ (¬ 3 ∣ A) ∧ x = s * A := by
  by_cases h : 3 ∣ x
  · obtain ⟨A, hA⟩ := h
    refine ⟨3, A, Or.inr rfl, ?_, hA⟩
    rintro ⟨b, hb⟩
    exact hx ⟨b, by rw [hA, hb, ← Nat.mul_assoc]⟩
  · exact ⟨1, x, Or.inl rfl, h, by simp⟩

private theorem falling_two (n : ℕ) : n.descFactorial 2 = n * (n - 1) := by
  rw [Nat.descFactorial_succ n 1, Nat.descFactorial_one] <;> ac_rfl

private theorem falling_three (n : ℕ) :
    n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  rw [Nat.descFactorial_succ n 2, falling_two] <;> ac_rfl

private theorem choose_falling {n j k : ℕ} (hk : k ≤ j) :
    n.choose j * j.descFactorial k =
      n.descFactorial k * (n - k).choose (j - k) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = k.factorial * (n.choose j * j.choose k) := by ac_rfl
    _ = k.factorial * (n.choose k * (n - k).choose (j - k)) := by
      rw [Nat.choose_mul hk]
    _ = _ := by ac_rfl

private theorem cancel_factor {d x y : ℕ} (h : d.Coprime x) (hxy : d ∣ x * y) :
    d ∣ y := by
  first
  | exact h.dvd_mul_left.mp hxy
  | exact h.dvd_of_dvd_mul_left hxy
  | exact?

private theorem single_prime_roots {C p j : ℕ} (hC : C ≠ 0)
    (hF : C.primeFactors = {p}) (hp : 5 ≤ p) (hj : 4 ≤ j)
    (hd : C ∣ j * (j - 1) * (j - 2)) :
    C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2 := by
  have cop {x : ℕ} (hx : ¬ p ∣ x) : C.Coprime x := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra hg
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
    have hqF : q ∈ C.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqg.trans (Nat.gcd_dvd_left C x), hC⟩
    have hqp : q = p := by simpa only [hF, Finset.mem_singleton] using hqF
    subst q
    exact hx (hqg.trans (Nat.gcd_dvd_right C x))
  have apart {x y : ℕ} (hpos : 0 < x - y) (hgap : x - y < p)
      (hx : p ∣ x) (hy : p ∣ y) : False :=
    (not_lt_of_ge (Nat.le_of_dvd hpos (Nat.dvd_sub hx hy))) hgap
  by_cases h₀ : p ∣ j
  · have h₁ : ¬ p ∣ j - 1 := fun h => apart (by omega) (by omega) h₀ h
    have h₂ : ¬ p ∣ j - 2 := fun h => apart (by omega) (by omega) h₀ h
    have h01 : C ∣ j * (j - 1) := cancel_factor (cop h₂) (by
      simpa only [Nat.mul_comm (j - 2) (j * (j - 1))] using hd)
    exact Or.inl (cancel_factor (cop h₁) (by
      simpa only [Nat.mul_comm (j - 1) j] using h01))
  · have h12 : C ∣ (j - 1) * (j - 2) := cancel_factor (cop h₀) (by
      simpa only [Nat.mul_assoc] using hd)
    by_cases h₁ : p ∣ j - 1
    · have h₂ : ¬ p ∣ j - 2 := fun h => apart (by omega) (by omega) h₁ h
      exact Or.inr (Or.inl (cancel_factor (cop h₂) (by
        simpa only [Nat.mul_comm (j - 2) (j - 1)] using h12)))
    · exact Or.inr (Or.inr (cancel_factor (cop h₁) h12))

private theorem scaled_product {L C B j u r : ℕ}
    (hB : B ∣ L * C + 1) (hju : j = u * C + r) (hj : 1 ≤ j)
    (hd : B ∣ j * (j - 1)) :
    B ∣ (((L : ℤ) * r - u) * ((L : ℤ) * r - u - L)).natAbs := by
  have hB' : (B : ℤ) ∣ (L : ℤ) * C + 1 := by exact_mod_cast hB
  have hju' : (j : ℤ) = (u : ℤ) * C + r := by exact_mod_cast hju
  have hcast : (B : ℤ) ∣ ((j * (j - 1) : ℕ) : ℤ) := by exact_mod_cast hd
  have hd' : (B : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one] using hcast
  let x : ℤ := (L : ℤ) * j
  let y : ℤ := (L : ℤ) * r - u
  change B ∣ (y * (y - L)).natAbs
  have hxy : (B : ℤ) ∣ x - y := by
    rw [show x - y = ((L : ℤ) * C + 1) * u by
      dsimp [x, y]
      rw [hju']
      ring]
    exact dvd_mul_of_dvd_left hB' _
  have hx : (B : ℤ) ∣ x * (x - L) := by
    rw [show x * (x - L) = ((j : ℤ) * ((j : ℤ) - 1)) * (L : ℤ) ^ 2 by
      dsimp [x]
      ring]
    exact dvd_mul_of_dvd_left hd' _
  have hdiff : (B : ℤ) ∣ x * (x - L) - y * (y - L) := by
    rw [show x * (x - L) - y * (y - L) = (x - y) * (x + y - L) by ring]
    exact dvd_mul_of_dvd_left hxy _
  have hy := Int.dvd_sub hx hdiff
  rw [show x * (x - L) - (x * (x - L) - y * (y - L)) = y * (y - L) by ring] at hy
  obtain ⟨q, hq⟩ := hy
  exact ⟨q.natAbs, by rw [hq, Int.natAbs_mul] <;> simp⟩

set_option maxHeartbeats 3000000 in
private theorem exclude_whole_factor {f e C B j : ℕ}
    (hf : f = 1 ∨ f = 3) (he : e = 1 ∨ e = 3)
    (hC₂ : ¬ 2 ∣ C) (hC₃ : ¬ 3 ∣ C) (hC₅ : 5 ≤ C)
    (hB : e * B = 2 * (f * C) + 1) (hj : 4 ≤ j) (hjf : j ≤ f * C + 1)
    (hd : B ∣ j * (j - 1)) :
    ¬ (C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2) := by
  intro hroot
  obtain ⟨u, r, hr, hju⟩ : ∃ u r : ℕ, r ≤ 2 ∧ j = u * C + r := by
    rcases hroot with h | h | h
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, 0, by decide, by simpa only [Nat.mul_comm C u, Nat.add_zero] using hu⟩
    · obtain ⟨u, hu⟩ := h
      rw [Nat.mul_comm C u] at hu
      exact ⟨u, 1, by decide, by omega⟩
    · obtain ⟨u, hu⟩ := h
      rw [Nat.mul_comm C u] at hu
      exact ⟨u, 2, by decide, by omega⟩
  have hu₁ : 1 ≤ u := by
    by_contra h
    have hu₀ : u = 0 := by omega
    rw [hu₀, zero_mul, zero_add] at hju
    omega
  have huf : u ≤ f := by
    by_contra h
    have hh := Nat.mul_le_mul_right C (show f + 1 ≤ u by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  have hBmod : B ∣ (2 * f) * C + 1 := by
    exact ⟨e, by rw [Nat.mul_comm B e, hB, Nat.mul_assoc]⟩
  have hQ := scaled_product hBmod hju (show 1 ≤ j by omega) hd
  rcases hf with rfl | rfl
  · have hu : u = 1 := by omega
    subst u
    have hcases : r = 0 ∨ r = 1 := by omega
    have hB₄ : 4 ≤ B := by rcases he with rfl | rfl <;> omega
    rcases hcases with rfl | rfl
    · change B ∣ 3 at hQ
      have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hQ
      omega
    · change B ∣ 1 at hQ
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hQ
      omega
  · have he₁ : e = 1 := by rcases he with rfl | rfl <;> omega
    have hBeq : B = 6 * C + 1 := by rw [he₁] at hB; omega
    let z : ℤ := (6 * (r : ℤ) - u) * (6 * (r : ℤ) - u - 6)
    have hzdiv : 6 * C + 1 ∣ z.natAbs := by rw [← hBeq]; exact hQ
    have hz : 0 < z.natAbs ∧ z.natAbs ≤ 55 := by
      dsimp [z]
      interval_cases u <;> interval_cases r <;> decide
    have hC₉ : C ≤ 9 := by
      have := Nat.le_of_dvd hz.1 hzdiv
      omega
    have hnot : ¬ (6 * C + 1 ∣ z.natAbs) := by
      dsimp [z]
      interval_cases C
      all_goals
        first
        | exact False.elim (hC₂ (by decide))
        | exact False.elim (hC₃ (by decide))
        | interval_cases u <;> interval_cases r <;> decide
    exact hnot hzdiv

def H1 : Prop :=
  ∀ a A C t : ℕ,
    let D := 3 * 2 ^ a
    let j := A * t
    2 ≤ a → ¬ 2 ∣ A → ¬ 3 ∣ A → ¬ 2 ∣ C → ¬ 3 ∣ C →
    C.primeFactors.card = 2 → D * A = 2 * C + 2 →
    4 ≤ j → j < C → 2 ≤ t → 2 * t < D →
    4 * (D * A - 1) < D * D → D * A - 1 ∣ t * (D - t) →
    C ∣ j * (j - 1) * (j - 2) →
    ¬ (C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2) → False

def H2 : Prop :=
  ∀ a A B C t : ℕ,
    let D := 2 ^ a
    let j := A * t
    2 ≤ a → ¬ 2 ∣ A → ¬ 3 ∣ A → ¬ 2 ∣ B → ¬ 3 ∣ B →
    ¬ 2 ∣ C → ¬ 3 ∣ C → C.primeFactors.card = 2 →
    D * A = 2 * C + 2 → D * A = 3 * B + 1 →
    4 ≤ j → j < C → 2 ≤ t → 2 * t < D →
    4 * B < D * D → B ∣ t * (D - t) →
    C ∣ j * (j - 1) * (j - 2) →
    ¬ (C ∣ j ∨ C ∣ j - 1 ∨ C ∣ j - 2) → False

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2_H2_R1.H2 := by
  classical
  intro close₃ close₁
  unfold H1 at close₃
  unfold H2 at close₁
  unfold OMA.R_Erdos699_erdos_699_R2_H2_R1.H2
  intro n j hj hjn hc hThree
  by_contra hno
  have hn : 8 ≤ n := by omega
  have hfall : n.descFactorial 3 = 6 * n.choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose n 3
  have part {d : ℕ} (hd : d ∣ n ∨ d ∣ n - 1 ∨ d ∣ n - 2) :
      d ∣ n.descFactorial 3 := by
    rw [falling_three]
    rcases hd with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  have noNine {d : ℕ} (hd : d ∣ n.descFactorial 3) : ¬ 9 ∣ d := by
    intro h9
    have hh := h9.trans hd
    rw [hfall] at hh
    change 3 * 3 ∣ (3 * 2) * n.choose 3 at hh
    rw [Nat.mul_assoc] at hh
    have hh' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3 : ℕ)) hh
    exact hThree ((Nat.prime_three.dvd_mul.mp hh').resolve_left (by decide))
  have coprime_choose {d : ℕ} (hd₂ : ¬ 2 ∣ d) (hd₃ : ¬ 3 ∣ d)
      (hd : d ∣ n.descFactorial 3) : d.Coprime (n.choose j) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpd := hpg.trans (Nat.gcd_dvd_left d (n.choose j))
    have hpj := hpg.trans (Nat.gcd_dvd_right d (n.choose j))
    have hp₅ := prime_ge_five hp hpd hd₂ hd₃
    have hpfall := hpd.trans hd
    rw [hfall] at hpfall
    rcases hp.dvd_mul.mp hpfall with hp6 | hp3
    · have := Nat.le_of_dvd (by decide : 0 < (6 : ℕ)) hp6
      change p ∣ 2 * 3 at hp6
      rcases hp.dvd_mul.mp hp6 with h | h
      · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
        omega
      · have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) h
        omega
    · exact hno ⟨p, hp, by omega, Nat.dvd_gcd hp3 hpj⟩
  have transfer {d k : ℕ} (hd₂ : ¬ 2 ∣ d) (hd₃ : ¬ 3 ∣ d)
      (hd : d ∣ n.descFactorial 3) (hk : k ≤ j) (hk' : d ∣ n.descFactorial k) :
      d ∣ j.descFactorial k := by
    apply cancel_factor (coprime_choose hd₂ hd₃ hd)
    rw [choose_falling hk]
    exact dvd_mul_of_dvd_left hk' _

  obtain ⟨a, w, hnw, hw₂⟩ := split_two n (by omega)
  have hwn : w ∣ n := ⟨2 ^ a, hnw.trans (Nat.mul_comm _ _)⟩
  obtain ⟨s, A, hs, hA₃, hw⟩ := remove_three (noNine (part (Or.inl hwn)))
  have hAw : A ∣ w := ⟨s, hw.trans (Nat.mul_comm _ _)⟩
  have hA₂ : ¬ 2 ∣ A := fun h => hw₂ (h.trans hAw)
  have hApos : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; exact hA₂ (dvd_zero _))
  let D : ℕ := s * 2 ^ a
  have hnD : n = D * A := by rw [hnw, hw]; dsimp [D]; ac_rfl
  have hAn : A ∣ n := hAw.trans hwn
  have hAj : A ∣ j := by
    rw [← Nat.descFactorial_one j]
    exact transfer hA₂ hA₃ (part (Or.inl hAn)) (show 1 ≤ j by omega)
      (by simpa only [Nat.descFactorial_one] using hAn)
  obtain ⟨t, hjt⟩ := hAj
  have ht : 1 ≤ t := by
    by_contra h
    have ht₀ : t = 0 := by omega
    rw [ht₀, mul_zero] at hjt
    omega
  have htD : 2 * t ≤ D := by
    have hm : A * (2 * t) ≤ A * D := calc
      A * (2 * t) = 2 * j := by rw [hjt] <;> ac_rfl
      _ ≤ n := by omega
      _ = A * D := hnD.trans (Nat.mul_comm _ _)
    first
    | exact (Nat.mul_le_mul_left_iff hApos).mp hm
    | exact Nat.le_of_mul_le_mul_left hm hApos

  by_cases ha₀ : a = 0
  · have hDs : D = s := by simp [D, ha₀]
    have hs₃ : s = 3 := by rcases hs with h | h <;> omega
    have ht₁ : t = 1 := by omega
    have hn3j : n = 3 * j := by rw [hnD, hjt, hDs, hs₃, ht₁, Nat.mul_one]
    have hn₂' : ¬ 2 ∣ n - 2 := by
      have hnw' : n = w := by simpa [ha₀] using hnw
      rintro ⟨q, hq⟩
      exact hw₂ ⟨q + 1, by omega⟩
    have hn₃' : ¬ 3 ∣ n - 2 := by rintro ⟨q, hq⟩; omega
    have hprem : n - 2 ∣ n.descFactorial 3 :=
      part (Or.inr (Or.inr (dvd_refl _)))
    have hd := transfer hn₂' hn₃' hprem (show 3 ≤ j by omega) hprem
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n - 2 ≠ 1 by omega)
    have hp₅ := prime_ge_five hp hpd hn₂' hn₃'
    have hpj := hpd.trans hd
    rw [falling_three] at hpj
    rcases hp.dvd_mul.mp hpj with hp01 | hp2
    · rcases hp.dvd_mul.mp hp01 with hp0 | hp1
      · have hh := Nat.dvd_sub (dvd_mul_of_dvd_right hp0 3) hpd
        rw [show 3 * j - (n - 2) = 2 by omega] at hh
        have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hh
        omega
      · have hh := Nat.dvd_sub hpd (dvd_mul_of_dvd_right hp1 3)
        rw [show n - 2 - 3 * (j - 1) = 1 by omega] at hh
        have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hh
        omega
    · have hh := Nat.dvd_sub hpd (dvd_mul_of_dvd_right hp2 3)
      rw [show n - 2 - 3 * (j - 2) = 4 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < (4 : ℕ)) hh
      omega

  have hn₂ : 2 ∣ n := by
    rw [hnw, show a = 1 + (a - 1) by omega, pow_add, pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 2) _) _
  obtain ⟨e, B, he, hB₃, hne⟩ :=
    remove_three (noNine (part (Or.inr (Or.inl (dvd_refl (n - 1))))))
  have hBn : B ∣ n - 1 := ⟨e, hne.trans (Nat.mul_comm _ _)⟩
  have hB₂ : ¬ 2 ∣ B := by
    intro h
    obtain ⟨u, hu⟩ := hn₂
    obtain ⟨v, hv⟩ := h.trans hBn
    omega
  have hBjj : B ∣ j * (j - 1) := by
    rw [← falling_two]
    apply transfer hB₂ hB₃ (part (Or.inr (Or.inl hBn))) (show 2 ≤ j by omega)
    rw [falling_two]
    exact dvd_mul_of_dvd_right hBn _
  have hBjn : B ∣ j * (n - j) := by
    rw [show n - j = (n - 1) - (j - 1) by omega, Nat.mul_sub_left_distrib]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hBn _) hBjj
  have hBA : B.Coprime A := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hg := Nat.dvd_sub ((Nat.gcd_dvd_right B A).trans hAn)
      ((Nat.gcd_dvd_left B A).trans hBn)
    rw [show n - (n - 1) = 1 by omega] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hBprod : B ∣ t * (D - t) := by
    have hNj : n - j = A * (D - t) := by
      rw [hnD, hjt, Nat.mul_sub_left_distrib, Nat.mul_comm D A]
    rw [hNj, hjt] at hBjn
    have hh : B ∣ A * (A * (t * (D - t))) := by
      rw [show A * (A * (t * (D - t))) = (A * t) * (A * (D - t)) by ac_rfl]
      exact hBjn
    exact cancel_factor hBA (cancel_factor hBA hh)
  have hbounds : 4 * B ≤ D * D ∧ (2 * t < D → 4 * B < D * D) := by
    have hpos : 0 < t * (D - t) := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.mul_le_mul_left 4 (Nat.le_of_dvd hpos hBprod)
    let v := D - t - t
    have hv : D - t = t + v := by dsimp [v]; omega
    have hsum : D = t + (t + v) := by omega
    have hsq : D * D = 4 * (t * (D - t)) + v * v := by
      rw [hv, hsum]
      ring
    refine ⟨by omega, ?_⟩
    intro hlt
    have hvpos : 0 < v := by dsimp [v]; omega
    have := Nat.mul_pos hvpos hvpos
    omega
  have ha₂ : 2 ≤ a := by
    by_contra h
    have ha₁ : a = 1 := by omega
    have hDs : D = 2 * s := by simp [D, ha₁, Nat.mul_comm]
    have hbound := hbounds.1
    rcases hs with hs₁ | hs₃
    · have hD₂ : D = 2 := by omega
      rw [hD₂] at hbound
      rcases he with rfl | rfl <;> omega
    · have hD₆ : D = 6 := by omega
      rw [hD₆] at hbound hnD
      rcases he with rfl | rfl <;> omega
  have hn₄ : 4 ∣ n := by
    rw [hnw, show a = 2 + (a - 2) by omega, pow_add]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 4 ∣ (2 : ℕ) ^ 2) _) _

  let m := n / 2 - 1
  change m.primeFactors.card ≤ 2 at hc
  have hnm : n = 2 * m + 2 := by
    obtain ⟨q, hq⟩ := hn₂
    dsimp [m]
    omega
  have hm₀ : m ≠ 0 := by omega
  have hm₂ : ¬ 2 ∣ m := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hn₄
    omega
  have hmn : m ∣ n - 2 := ⟨2, by omega⟩
  obtain ⟨f, C, hf, hC₃, hmC⟩ := remove_three (noNine (part (Or.inr (Or.inr hmn))))
  have hCm : C ∣ m := ⟨f, hmC.trans (Nat.mul_comm _ _)⟩
  have hC₂ : ¬ 2 ∣ C := fun h => hm₂ (h.trans hCm)
  have hC₀ : C ≠ 0 := by rintro rfl; exact hC₂ (dvd_zero _)
  have hnC : n = 2 * (f * C) + 2 := by rw [← hmC, ← hnm]
  have hBall : e * B = 2 * (f * C) + 1 := by omega
  have hjf : j ≤ f * C + 1 := by omega
  have hCj : C ∣ j * (j - 1) * (j - 2) := by
    rw [← falling_three]
    have hprem := part (Or.inr (Or.inr (hCm.trans hmn)))
    exact transfer hC₂ hC₃ hprem (show 3 ≤ j by omega) hprem
  by_cases hC₁ : C = 1
  · have hn₈ : n = 8 := by
      rcases hf with h | h <;> rw [h, hC₁] at hnC <;> omega
    have hj₄ : j = 4 := by omega
    have hB₇ : B = 7 := by rcases he with rfl | rfl <;> omega
    rw [hB₇, hj₄] at hBjj
    exact (by decide : ¬ ((7 : ℕ) ∣ 4 * (4 - 1))) hBjj
  obtain ⟨p, hp, hpC⟩ := Nat.exists_prime_and_dvd hC₁
  have hpF : p ∈ C.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpC, hC₀⟩
  have hC₅ : 5 ≤ C :=
    (prime_ge_five hp hpC hC₂ hC₃).trans (Nat.le_of_dvd (by omega) hpC)
  have hwhole := exclude_whole_factor hf he hC₂ hC₃ hC₅ hBall hj hjf hBjj
  have hsub : C.primeFactors ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqprime, hqd.trans hCm, hm₀⟩
  have hcard_le := (Finset.card_le_card hsub).trans hc
  have hcard_pos : 0 < C.primeFactors.card := Finset.card_pos.mpr ⟨p, hpF⟩
  have hcard₁ : C.primeFactors.card ≠ 1 := by
    intro hz
    obtain ⟨q, hqF⟩ := Finset.card_eq_one.mp hz
    have hqMem : q ∈ C.primeFactors := by simp [hqF]
    obtain ⟨hq, hqC, _⟩ := Nat.mem_primeFactors.mp hqMem
    exact hwhole (single_prime_roots hC₀ hqF (prime_ge_five hq hqC hC₂ hC₃) hj hCj)
  have hcard : C.primeFactors.card = 2 := by omega
  have hf₁ : f = 1 := by
    rcases hf with rfl | rfl
    · rfl
    · have hnot : 3 ∉ C.primeFactors := fun h => hC₃ (Nat.mem_primeFactors.mp h).2.1
      have hsub' : insert 3 C.primeFactors ⊆ m.primeFactors := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨C, hmC⟩, hm₀⟩
        · exact hsub hq
      have hh := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem hnot, hcard] at hh
      omega
  have hnC' : n = 2 * C + 2 := by simpa [hf₁] using hnC

  have hjC : j < C := by
    by_contra h
    have hjC₁ : j ≤ C + 1 := by simpa [hf₁] using hjf
    have hcases : j = C ∨ j = C + 1 := by omega
    apply hwhole
    rcases hcases with heq | heq
    · exact Or.inl (by rw [heq])
    · exact Or.inr (Or.inl (by rw [show j - 1 = C by omega]))
  have ht₂ : 2 ≤ t := by
    by_contra h
    have ht₁ : t = 1 := by omega
    have hjA : 4 ≤ A := by simpa [hjt, ht₁] using hj
    have hdiv : B ∣ D - 1 := by simpa [ht₁] using hBprod
    have hle : B ≤ D - 1 := Nat.le_of_dvd (by omega) hdiv
    have h4D : D * 4 ≤ n := by rw [hnD]; exact Nat.mul_le_mul_left D hjA
    rcases he with rfl | rfl <;> omega
  have htlt : 2 * t < D := by
    by_contra h
    have htEq : 2 * t = D := by omega
    have heq : n = 2 * j := by rw [hnD, ← htEq, hjt] <;> ac_rfl
    omega
  have hbound := hbounds.2 htlt
  have hj₄' : 4 ≤ A * t := by simpa only [hjt] using hj
  have hjC' : A * t < C := by simpa only [hjt] using hjC
  have hCj' : C ∣ (A * t) * (A * t - 1) * (A * t - 2) := by
    simpa only [hjt] using hCj
  have hwhole' : ¬ (C ∣ A * t ∨ C ∣ A * t - 1 ∨ C ∣ A * t - 2) := by
    simpa only [hjt] using hwhole

  rcases hs with hs₁ | hs₃
  · have hD : D = 2 ^ a := by simp [D, hs₁]
    have hnot₃ : ¬ 3 ∣ n := by
      rw [hnD, hD]
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with hpow | hA
      · exact (by decide : ¬ ((3 : ℕ) ∣ 2)) (Nat.prime_three.dvd_of_dvd_pow hpow)
      · exact hA₃ hA
    have h₃n₁ : 3 ∣ n - 1 := by
      have hlt : C % 3 < 3 := Nat.mod_lt _ (by decide)
      have hdecomp := Nat.mod_add_div C 3
      have hne₀ : C % 3 ≠ 0 := fun h => hC₃ ⟨C / 3, by omega⟩
      have hres : C % 3 = 1 ∨ C % 3 = 2 := by omega
      rcases hres with h | h
      · exact ⟨2 * (C / 3) + 1, by omega⟩
      · exact False.elim (hnot₃ ⟨2 * (C / 3) + 2, by omega⟩)
    have he₃ : e = 3 := by
      rcases he with he₁ | he₃
      · have hBeq : n - 1 = B := by simpa [he₁] using hne
        rw [hBeq] at h₃n₁
        exact False.elim (hB₃ h₃n₁)
      · exact he₃
    have hnB : n = 3 * B + 1 := by rw [he₃] at hne; omega
    exact close₁ a A B C t ha₂ hA₂ hA₃ hB₂ hB₃ hC₂ hC₃ hcard
      (by simpa only [hD] using hnD.symm.trans hnC')
      (by simpa only [hD] using hnD.symm.trans hnB)
      hj₄' hjC' ht₂ (by simpa only [hD] using htlt)
      (by simpa only [hD] using hbound)
      (by simpa only [hD] using hBprod) hCj' hwhole'
  · have hD : D = 3 * 2 ^ a := by simp [D, hs₃]
    have hn₃ : n = 3 * (2 ^ a * A) := by rw [hnD, hD, Nat.mul_assoc]
    have he₁ : e = 1 := by rcases he with rfl | rfl <;> omega
    have hBd : (3 * 2 ^ a) * A - 1 = B := by
      rw [← hD, ← hnD]
      simpa [he₁] using hne
    exact close₃ a A C t ha₂ hA₂ hA₃ hC₂ hC₃ hcard
      (by simpa only [hD] using hnD.symm.trans hnC')
      hj₄' hjC' ht₂ (by simpa only [hD] using htlt)
      (by rw [hBd]; simpa only [hD] using hbound)
      (by rw [hBd]; simpa only [hD] using hBprod) hCj' hwhole'

end OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1
