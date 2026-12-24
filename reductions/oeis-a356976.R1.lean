import OMAStatements.S_oeis_a356976

-- Reduction oeis-a356976.R1 of A356976: Least positive integer m such that the numbers k^3 + 3*k (k = 1..n) are pairwise distinct modulo m.
-- Credit: @alecdibble
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sun's Conjecture 1 in OEIS A356976 (https://oeis.org/A356976).
For each power of three, we first determine exactly when it discriminates the
values on [1,n]. We then construct collisions for four classes of smaller moduli.
-/

namespace OMA.R_oeis_a356976_R1

private theorem threeDvdSquarePlusOne (x : ℕ) : ¬ 3 ∣ x ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases hx : x % 3 <;> decide

private theorem congruent_power (j x d : ℕ) :
    (x ^ 3 + 3 * x) ≡ ((x + d) ^ 3 + 3 * (x + d)) [MOD 3 ^ (j + 2)] ↔ 3 ^ (j + 1) ∣ d := by
  have hdif : ((x + d) ^ 3 + 3 * (x + d)) = (x ^ 3 + 3 * x) + d * (3*x^2 + 3*x*d + d^2 + 3) := by
    ring
  have hle : (x ^ 3 + 3 * x) ≤ ((x + d) ^ 3 + 3 * (x + d)) := by rw [hdif]; exact Nat.le_add_right _ _
  rw [Nat.modEq_iff_dvd' hle, hdif, Nat.add_sub_cancel_left]
  have hp : Nat.Prime 3 := Nat.prime_three
  by_cases hd : 3 ∣ d
  · obtain ⟨r, hr⟩ := hd
    have hid : 3*x^2 + 3*x*d + d^2 + 3 = 3*(x^2 + 3*x*r + 3*r^2 + 1) := by
      rw [hr]
      ring
    have hcop : Nat.Coprime (3 ^ (j + 1)) (x^2 + 3*x*r + 3*r^2 + 1) := by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro hh
      apply threeDvdSquarePlusOne x
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hh
      simp [Nat.add_mod, Nat.mul_mod] at hmod ⊢
      omega
    rw [hid, pow_succ]
    rw [show d * (3 * (x^2 + 3*x*r + 3*r^2 + 1)) =
      (d * (x^2 + 3*x*r + 3*r^2 + 1)) * 3 by ring]
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).trans
      ⟨hcop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  · have hleft : ¬ 3 ^ (j+2) ∣ d * (3*x^2 + 3*x*d + d^2 + 3) := by
      intro hh
      have hh' := hp.dvd_mul.mp ((dvd_pow_self 3 (by omega : j+2 ≠ 0)).trans hh)
      rcases hh' with hh' | hh'
      · exact hd hh'
      · apply hd
        have hmod := Nat.dvd_iff_mod_eq_zero.mp hh'
        rw [Nat.dvd_iff_mod_eq_zero]
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hmod
        have hx := Nat.mod_lt d (by decide : 0 < 3)
        interval_cases h : d % 3 <;> simp_all
    have hright : ¬ 3 ^ (j+1) ∣ d :=
      fun hh => hd <| (dvd_pow_self 3 (by omega : j+1 ≠ 0)).trans hh
    simp [hleft, hright]

private theorem power_mem_iff {n : ℕ} (hn : 15 ≤ n) (j : ℕ) :
    3 ^ j ∈ OMA.S_oeis_a356976.S n ↔ 3 * n ≤ 3 ^ j := by
  rcases j with _ | _ | j
  · constructor
    · rintro ⟨_, hi⟩
      have h := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 2 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show (1 ^ 3 + 3 * 1) % 3 ^ 0 = (2 ^ 3 + 3 * 2) % 3 ^ 0 by decide)
      contradiction
    · norm_num
      omega
  · constructor
    · rintro ⟨_, hi⟩
      have h := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 4 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show (1 ^ 3 + 3 * 1) % 3 ^ 1 = (4 ^ 3 + 3 * 4) % 3 ^ 1 by decide)
      contradiction
    · norm_num
      omega
  · change 3 ^ (j+2) ∈ OMA.S_oeis_a356976.S n ↔ 3 * n ≤ 3 ^ (j+2)
    have hpos : 0 < 3 ^ (j+1) := pow_pos (by decide) _
    have hpow : 3 ^ (j+2) = 3 * 3 ^ (j+1) := by rw [pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_le_mul_left_iff (by decide : 0 < 3), ← hpow]
    constructor
    · rintro ⟨_, hi⟩
      by_contra! h
      have hEq := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 1 + 3^(j+1) ∈ Set.Icc 1 n from ⟨by omega, by omega⟩)
        ((congruent_power j 1 (3 ^ (j+1))).mpr (dvd_refl _))
      omega
    · intro h
      refine ⟨pow_pos (by decide) _, ?_⟩
      intro x hx y hy he
      wlog hxy : x ≤ y generalizing x y
      · exact (this hy hx he.symm (by omega)).symm
      have hd : 3^(j+1) ∣ y-x := (congruent_power j x (y-x)).mp (by simpa only [Nat.add_sub_of_le hxy, Nat.ModEq] using he)
      have hx1 := hx.1
      have hyn := hy.2
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < y-x) hd
      omega

private theorem exists_least_power (n : ℕ) : ∃ q, IsLeast {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} q := by
  have hex : ∃ q, q ∈ {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (3*n) (by decide : 1 < (3 : ℕ))
    exact ⟨3^j, ⟨j, rfl⟩, hj.le⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hq => Nat.find_min' hex hq⟩

private theorem collision_one{n m d : ℕ} (hd : 0 < d) (hdn : d < n)
    (hm : m ∣ d * (d^2 + 3*d + 6)) : (∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m) := by
  have hdiff : ((1+d) ^ 3 + 3 * (1+d)) = (1 ^ 3 + 3 * 1) + d * (d^2 + 3*d + 6) := by
    ring
  have hle : (1 ^ 3 + 3 * 1) ≤ ((1+d) ^ 3 + 3 * (1+d)) := by rw [hdiff]; exact Nat.le_add_right _ _
  refine ⟨1, 1+d, le_rfl, by omega, by omega, (Nat.modEq_iff_dvd' hle).mpr ?_⟩
  rwa [hdiff, Nat.add_sub_cancel_left]

private theorem two_dvd_bracket (d : ℕ) : 2 ∣ d^2 + 3*d + 6 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod]
  have h := Nat.mod_lt d (by decide : 0 < 2)
  interval_cases hd : d % 2 <;> decide

private theorem three_dvd_bracket {d : ℕ} (hd : 3 ∣ d) : 3 ∣ d^2 + 3*d + 6 := by
  exact dvd_add (dvd_add (hd.trans (dvd_pow_self d (by decide))) (dvd_mul_right 3 d))
    (by decide)

private theorem even_collision {n m : ℕ} (hm : 0 < m) (hmn : m < 2*n) (h2 : 2 ∣ m) :
    (∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m) := by
  obtain ⟨d, rfl⟩ := h2
  have h := Nat.mul_dvd_mul_left d (two_dvd_bracket d)
  rw [Nat.mul_comm d 2] at h
  exact collision_one (by omega) (by omega) h

private theorem nine_dvd_collision {n m : ℕ} (hm : 0 < m) (hmn : m < 3*n) (h9 : 9 ∣ m) :
    (∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m) := by
  obtain ⟨r, rfl⟩ := h9
  apply collision_one (d := 3*r) (by omega) (by omega)
  have h := Nat.mul_dvd_mul_left (3*r) (three_dvd_bracket (dvd_mul_right 3 r))
  convert h using 1; ring

private theorem eighteen_dvd_collision {n m : ℕ} (hm : 0 < m) (hmn : m < 6*n) (h18 : 18 ∣ m) :
    (∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m) := by
  obtain ⟨r, rfl⟩ := h18
  apply collision_one (d := 3*r) (by omega) (by omega)
  have hc : Nat.Coprime 2 3 := by decide
  have h := Nat.mul_dvd_mul_left (3*r) <| hc.mul_dvd_of_dvd_of_dvd
    (two_dvd_bracket (3*r)) (three_dvd_bracket (dvd_mul_right 3 r))
  convert h using 1; ring

private theorem fourDvdBracket {d : ℕ} (hd : ¬ 4 ∣ d) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ 3 ∧ 4 ∣ (3*x^2 + 3*x*d + d^2 + 3) := by
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  have hb := Nat.mod_lt d (by decide : 0 < 4)
  interval_cases h : d % 4
  · omega
  · refine ⟨3, by decide, by decide, ?_⟩
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  · refine ⟨1, by decide, by decide, ?_⟩
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  · refine ⟨1, by decide, by decide, ?_⟩
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

private theorem mixed_collision {n m : ℕ} (hn : 15 ≤ n) (hm : 0 < m)
    (hmn : m < 9*n) (h36 : 36 ∣ m) (h144 : ¬ 144 ∣ m) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x^3 + 3*x) % m = (y^3 + 3*y) % m := by
  obtain ⟨r, rfl⟩ := h36
  have hd : ¬ 4 ∣ 3*r := by
    intro h
    have hc : Nat.Coprime 4 3 := by decide
    obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left h
    apply h144
    exact ⟨k, by omega⟩
  obtain ⟨x, hx1, hx3, hx4⟩ := fourDvdBracket hd
  have hb3 : 3 ∣ (3*x^2 + 3*x*(3*r) + (3*r)^2 + 3) := by
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) (dvd_refl 3)
    · exact dvd_mul_right 3 _
    · exact (dvd_mul_right 3 x).trans (dvd_mul_right _ _)
    · exact (dvd_mul_right 3 r).trans (dvd_pow_self _ (by decide))
  have hb12 : 12 ∣ (3*x^2 + 3*x*(3*r) + (3*r)^2 + 3) :=
    (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd hx4 hb3
  have hmul : 36*r ∣ (3*r) * (3*x^2 + 3*x*(3*r) + (3*r)^2 + 3) := by
    convert Nat.mul_dvd_mul_left (3*r) hb12 using 1; ring
  have hdiff : ((x + 3*r)^3 + 3*(x + 3*r)) = (x^3 + 3*x) + (3*r) * (3*x^2 + 3*x*(3*r) + (3*r)^2 + 3) := by
    ring
  have hle : (x^3 + 3*x) ≤ ((x + 3*r)^3 + 3*(x + 3*r)) := by rw [hdiff]; exact Nat.le_add_right _ _
  refine ⟨x, x+3*r, hx1, by omega, by omega, (Nat.modEq_iff_dvd' hle).mpr ?_⟩
  rwa [hdiff, Nat.add_sub_cancel_left]

private theorem least_power_lt {n q : ℕ} (hn : 0 < n)
    (hq : IsLeast {q : ℕ | (∃ j : ℕ, q = 3^j) ∧ 3*n ≤ q} q) :
    q < 9*n := by
  obtain ⟨⟨j, rfl⟩, hqn⟩ := hq.1
  rcases j with _ | j
  · norm_num at hqn
    omega
  · have hlt : 3^j < 3*n := by
      by_contra! h
      have hle := hq.2 ⟨⟨j, rfl⟩, h⟩
      have hpos : 0 < (3:ℕ)^j := pow_pos (by decide) _
      rw [pow_succ] at hle
      omega
    rw [pow_succ]
    omega

/-- Smaller moduli divisible by three after the explicit collision constructions. -/
def H1 : Prop :=
  ∀ n q m : ℕ, 15 ≤ n →
    IsLeast {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} q →
    0 < m → m < q → (¬ ∃ j : ℕ, m = 3 ^ j) → 3 ∣ m →
    (2 ∣ m → 2 * n ≤ m) → (9 ∣ m → 3 * n ≤ m) →
    (18 ∣ m → 6 * n ≤ m) → (36 ∣ m → 144 ∣ m) →
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m

/-- Smaller moduli coprime to three after the even-modulus collision construction. -/
def H2 : Prop :=
  ∀ n q m : ℕ, 15 ≤ n →
    IsLeast {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} q →
    0 < m → m < q → (¬ ∃ j : ℕ, m = 3 ^ j) → ¬ 3 ∣ m →
    (2 ∣ m → 2 * n ≤ m) →
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356976.main := by
  intro divisible coprime n m hn hm
  obtain ⟨q, hq⟩ := exists_least_power n
  obtain ⟨⟨j, hj⟩, hqn⟩ := hq.1
  have hqs : q ∈ OMA.S_oeis_a356976.S n := by
    rw [hj]
    exact (power_mem_iff hn j).mpr (hj ▸ hqn)
  obtain hlt | rfl := (hm.2 hqs).lt_or_eq
  · exfalso
    have hnp : ¬ ∃ k : ℕ, m = 3 ^ k := by
      rintro ⟨k, rfl⟩
      exact (not_lt_of_ge (hq.2 ⟨⟨k, rfl⟩, (power_mem_iff hn k).mp hm.1⟩)) hlt
    have hmpos := hm.1.1
    have hcol : ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
        (x ^ 3 + 3 * x) % m = (y ^ 3 + 3 * y) % m := by
      by_cases he : 2 ∣ m ∧ m < 2 * n
      · exact even_collision hmpos he.2 he.1
      have he' : 2 ∣ m → 2 * n ≤ m :=
        fun h2 => le_of_not_gt (fun hlt' => he ⟨h2, hlt'⟩)
      by_cases h3 : 3 ∣ m
      · by_cases h9 : 9 ∣ m ∧ m < 3 * n
        · exact nine_dvd_collision hmpos h9.2 h9.1
        by_cases h18 : 18 ∣ m ∧ m < 6 * n
        · exact eighteen_dvd_collision hmpos h18.2 h18.1
        by_cases h36 : 36 ∣ m ∧ ¬ 144 ∣ m
        · exact mixed_collision hn hmpos
            (hlt.trans (least_power_lt (by omega) hq)) h36.1 h36.2
        exact divisible n q m hn hq hmpos hlt hnp h3 he'
          (fun hd => le_of_not_gt (fun hlt' => h9 ⟨hd, hlt'⟩))
          (fun hd => le_of_not_gt (fun hlt' => h18 ⟨hd, hlt'⟩))
          (fun hd => by_contra (fun hnd => h36 ⟨hd, hnd⟩))
      · exact coprime n q m hn hq hmpos hlt hnp h3 he'
    obtain ⟨x, y, hx, hxy, hy, hEq⟩ := hcol
    exact hxy.ne (hm.1.2 ⟨hx, by omega⟩ ⟨by omega, hy⟩ hEq)
  · exact hq

end OMA.R_oeis_a356976_R1
