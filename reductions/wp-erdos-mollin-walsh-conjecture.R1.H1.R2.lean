import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1

-- Credit: @William7743
namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2

open OMA.S_wp_erdos_mollin_walsh_conjecture

theorem dvd_y_of_fundamental {d m : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) (hy : m ∣ a.y) (b : Pell.Solution₁ d) :
    m ∣ b.y := by
  have pow_dvd (n : ℕ) : m ∣ (a ^ n).y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left ih _)
  have zpow_dvd (n : ℤ) : m ∣ (a ^ n).y := by
    cases n with
    | ofNat n => simpa using pow_dvd n
    | negSucc n => simpa [zpow_negSucc, Pell.Solution₁.y_inv] using pow_dvd (n + 1)
  obtain ⟨n, hn | hn⟩ := ha.eq_zpow_or_neg_zpow b
  · rw [hn]
    exact zpow_dvd n
  · rw [hn, Pell.Solution₁.y_neg]
    exact dvd_neg.mpr (zpow_dvd n)

theorem dvd_coord_of_fundamental {d m : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) (hx : m ∣ a.x) (b : Pell.Solution₁ d) :
    m ∣ b.x ∨ m ∣ b.y := by
  have pow_dvd (n : ℕ) : m ∣ (a ^ n).x ∨ m ∣ (a ^ n).y := by
    induction n with
    | zero => exact Or.inr (by simp)
    | succ n ih =>
      rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
      rcases ih with ih | ih
      · exact Or.inr (dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hx _))
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_right hx _)
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ih _) _))
  have zpow_dvd (n : ℤ) : m ∣ (a ^ n).x ∨ m ∣ (a ^ n).y := by
    cases n with
    | ofNat n => simpa using pow_dvd n
    | negSucc n =>
      simpa [zpow_negSucc, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv] using pow_dvd (n+1)
  obtain ⟨n, hn | hn⟩ := ha.eq_zpow_or_neg_zpow b
  · rw [hn]
    exact zpow_dvd n
  · simpa [hn, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg] using zpow_dvd n

private theorem evenOdd {d : ℤ} (a : Pell.Solution₁ d) (h : (4:ℤ) ∣ a.x) (j : ℕ) :
    (8:ℤ) ∣ (a^(2*j)).y ∧ (4:ℤ) ∣ (a^(2*j+1)).x := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h8 : (8:ℤ) ∣ (a*a).y := by
      obtain ⟨t, ht⟩ := h
      exact ⟨t*a.y, by rw [Pell.Solution₁.y_mul, ht]; ring⟩
    rw [show 2*(j+1) = 2*j+2 by omega, show 2*j+2+1 = (2*j+1)+2 by omega,
      pow_add a (2*j) 2, pow_add a (2*j+1) 2, pow_two]
    constructor
    · rw [Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_of_dvd_right h8 _) (dvd_mul_of_dvd_left ih.1 _)
    · rw [Pell.Solution₁.x_mul]
      exact dvd_add (dvd_mul_of_dvd_left ih.2 _) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right ((by decide : (4:ℤ) ∣ 8).trans h8) _) _)

theorem four_or_eight {d : ℤ} {a b : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (h4 : (4:ℤ) ∣ a.x) (hx : 0 < b.x) (hy : 0 ≤ b.y) :
    (4:ℤ) ∣ b.x ∨ (8:ℤ) ∣ b.y := by
  obtain ⟨k, hk⟩ := ha.eq_pow_of_nonneg hx hy
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hk, show k = 2*j by omega]
    exact Or.inr (evenOdd a h4 j).1
  · rw [hk, show k = 2*j+1 by omega]
    exact Or.inl (evenOdd a h4 j).2

/-- Reinhart's tabulated radicand 209991 has a Pell point outside the two dyadic classes.
See section 3 of https://imsc.uni-graz.at/reinhart/mordell.pdf. -/
theorem exception209991 {a : Pell.Solution₁ (209991:ℤ)} (ha : Pell.IsFundamental a) :
    ¬ (4:ℤ) ∣ a.x := by
  let b := Pell.Solution₁.mk (d := 209991)
    73167625974593700828660386030578462174657822217219422323217185183246387699092375684144844032935
    159668271237134731555657000565211906210618646389214219046317967425298022015645831738895036692 (by decide)
  intro h
  exact (four_or_eight (b := b) ha h (by decide) (by decide)).elim (by decide) (by decide)

theorem exists_cubic_mul_sq {n : ℕ} (hn : n ≠ 0) (hp : Powerful n)
    (hns : ¬ IsSquare n) :
    ∃ h s : ℕ, Squarefree h ∧ 1 < h ∧ n = h ^ 3 * s ^ 2 := by
  obtain ⟨h, b, _, _, heq, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have hh : 1 < h := by
    have h0 := hs.ne_zero
    by_contra! hlo
    have h1 : h = 1 := by omega
    apply hns
    exact ⟨b, by simpa [h1, pow_two] using heq.symm⟩
  have hd : h ∣ n := ⟨b ^ 2, by rw [← heq, mul_comm]⟩
  have h2 : h ^ 2 ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hs.ne_zero) hn).mp
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : h.factorization p = 0
    · simp [h0]
    · have hmem : p ∈ h.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact h0
      have hdvd : p ∣ h := Nat.dvd_of_factorization_pos h0
      have pp := (Nat.mem_primeFactors.mp hmem).1
      have hnmem := Nat.mem_primeFactors.mpr ⟨pp, dvd_trans hdvd hd, hn⟩
      have hlarge := (pp.pow_dvd_iff_le_factorization hn).mp (hp p hnmem)
      have hsmall := hs.natFactorization_le_one p
      omega
  have hd2 : h * h ∣ h * b ^ 2 := by
    rw [← heq] at h2
    convert h2 using 1 <;> ring
  have hdb2 : h ∣ b ^ 2 := by
    obtain ⟨k, hk⟩ := hd2
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) ?_⟩
    simpa only [mul_assoc] using hk
  have hdb : h ∣ b :=
    (hs.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hdb2
  obtain ⟨s, rfl⟩ := hdb
  refine ⟨h, s, hs, hh, ?_⟩
  rw [← heq]
  ring

theorem powerful_cubic_mul_sq (h s : ℕ) : Powerful (h ^ 3 * s ^ 2) := by
  intro p hp
  obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp hd with hh | hs
  · have hbase : p ∣ h := pp.dvd_of_dvd_pow hh
    exact dvd_trans (pow_dvd_pow_of_dvd hbase 2)
      (dvd_trans (pow_dvd_pow h (by decide : 2 ≤ 3)) (dvd_mul_right _ _))
  · have hbase : p ∣ s := pp.dvd_of_dvd_pow hs
    exact dvd_trans (pow_dvd_pow_of_dvd hbase 2) (dvd_mul_left _ _)



/-- A near-square radicand gives an auxiliary unit without finding a fundamental solution. -/
theorem near_square {d : ℕ} {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a)
    (hd : (d:ℤ) ∣ a.y) (k t : ℤ) (h : (d-k^2)*t = 2*k) : (d:ℤ) ∣ t := by
  let b := Pell.Solution₁.mk (d := (d:ℤ)) (1 + k*t) t (by linear_combination -t*h)
  exact dvd_y_of_fundamental ha hd b

private theorem coords {d : ℕ} {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a)
    {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y) (he : X^2 = 1+d*Y^2) :
    a.x.toNat ∈ X.divisors ∪ Y.divisors ∧ a.y.toNat ∈ Y.divisors := by
  have he' : (X:ℤ)^2 = 1+(d:ℤ)*(Y:ℤ)^2 := by exact_mod_cast he
  let b := Pell.Solution₁.mk (d := (d:ℤ)) X Y (by linarith)
  have ax : (a.x.toNat:ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  have ay : (a.y.toNat:ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  have hxy := dvd_coord_of_fundamental ha (dvd_refl a.x) b
  have hyy := dvd_y_of_fundamental ha (dvd_refl a.y) b
  change a.x ∣ (X:ℤ) ∨ a.x ∣ (Y:ℤ) at hxy
  change a.y ∣ (Y:ℤ) at hyy
  rw [← ax] at hxy
  rw [← ay] at hyy
  refine ⟨?_, Nat.mem_divisors.mpr ⟨by exact_mod_cast hyy, hy.ne'⟩⟩
  rcases hxy with h | h
  · exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨by exact_mod_cast h, hx.ne'⟩)
  · exact Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨by exact_mod_cast h, hy.ne'⟩)

/-- Find a positive Pell point whose coordinate divisors rule out fourth powers. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ s z : ℕ, s^2 ∈ X.divisors ∪ Y.divisors → d*z ∈ Y.divisors →
        4 ∣ s^2 → s^4 ≠ 1+d^3*z^2

/-- A separate Pell point may certify the nonsquare powerful centers, written as h³s². -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ h s z : ℕ, Squarefree h → 1 < h → h^3*s^2 ∈ X.divisors ∪ Y.divisors →
        d*z ∈ Y.divisors → 4 ∣ h^3*s^2 → h^6*s^4 ≠ 1+d^3*z^2

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1.H1 := by
  intro h1 h2 d hsf h8 a ha hdy h4 hp
  have hne : d ≠ 209991 := by
    rintro rfl
    exact exception209991 ha h4
  have hn := fun (k : ℕ) (_ : k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ)) (t : ℤ) =>
    near_square ha hdy (k:ℤ) t
  have ax : (a.x.toNat:ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  have ay : (a.y.toNat:ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  have hf : 4 ∣ a.x.toNat := by exact_mod_cast (ax.symm ▸ h4 : (4:ℤ) ∣ (a.x.toNat:ℤ))
  have hd' : d ∣ a.y.toNat := by exact_mod_cast (ay.symm ▸ hdy : (d:ℤ) ∣ (a.y.toNat:ℤ))
  obtain ⟨z, hz⟩ := hd'
  have eqn : a.x.toNat^2 = 1+d*a.y.toNat^2 := by
    exact_mod_cast (show (a.x.toNat:ℤ)^2 = 1+(d:ℤ)*(a.y.toNat:ℤ)^2 by rw [ax, ay, a.prop_x])
  rw [hz] at eqn
  by_cases hs : IsSquare a.x.toNat
  · obtain ⟨s, hs⟩ := hs
    have hs' : a.x.toNat = s^2 := by simpa [sq] using hs
    obtain ⟨X, Y, hy, he, hc⟩ := h1 d hsf h8 hne hn
    obtain ⟨hm, hv⟩ := coords ha (by nlinarith [he] : 0 < X) hy he
    apply hc s z (hs' ▸ hm) (hz ▸ hv) (hs' ▸ hf)
    rw [hs'] at eqn
    linear_combination eqn
  · obtain ⟨h, s, hsf', hh, hs'⟩ := exists_cubic_mul_sq (n := a.x.toNat)
      (by have := ha.x_pos; omega) hp hs
    obtain ⟨X, Y, hy, he, hc⟩ := h2 d hsf h8 hne hn
    obtain ⟨hm, hv⟩ := coords ha (by nlinarith [he] : 0 < X) hy he
    apply hc h s z hsf' hh (hs' ▸ hm) (hz ▸ hv) (hs' ▸ hf)
    rw [hs'] at eqn
    linear_combination eqn

theorem exists_fundamental_of_mod_eight {d : ℕ} (hd : d % 8 = 7) :
    ∃ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a := by
  have hdpos : 0 < (d : ℤ) := by omega
  apply Pell.IsFundamental.exists_of_not_isSquare hdpos
  rintro ⟨t, ht⟩
  have hz := congrArg (fun x : ℤ => (x : ZMod 8)) ht
  push_cast at hz
  have hd' : (d : ZMod 8) = (7 : ℕ) := (ZMod.natCast_eq_natCast_iff' d 7 8).mpr hd
  rw [hd'] at hz
  exact (show ∀ t : ZMod 8, (7 : ZMod 8) ≠ t*t by decide) _ (by simpa using hz)

theorem no_solution_of_divisor {d m z : ℕ} {a : Pell.Solution₁ (d : ℤ)}
    (ha : Pell.IsFundamental a)
    (parent : (d : ℤ) ∣ a.y → (4 : ℤ) ∣ a.x → ¬ Powerful a.x.toNat)
    (hmem : d*z ∈ a.y.toNat.divisors) (h4 : 4 ∣ m) (hp : Powerful m) :
    m^2 ≠ 1+d^3*z^2 := by
  intro heq
  have hdiv := (Nat.mem_divisors.mp hmem).1
  have haY : 0 < a.y := ha.2.1
  have hn : 0 < a.y.toNat := by omega
  have hy : d*z ≤ a.y.toNat := Nat.le_of_dvd hn hdiv
  have hypos : 0 < d*z := by
    by_contra! hz
    have hzero : d*z = 0 := by omega
    rw [hzero, zero_dvd_iff] at hdiv
    omega
  have hz : 0 < z := by
    by_contra! h
    have : z = 0 := by omega
    simp [this] at hypos
  have hd : 0 < d := by exact_mod_cast ha.d_pos
  have hpos : 0 < d^3*z^2 := by positivity
  have hm : 1 < m := by
    by_contra! h
    have hm' : m^2 ≤ 1 := by simpa using Nat.pow_le_pow_left h 2
    omega
  have heq' : (m : ℤ)^2 = 1+(d : ℤ)^3*(z : ℤ)^2 := by exact_mod_cast heq
  let b : Pell.Solution₁ (d : ℤ) :=
    Pell.Solution₁.mk m ((d : ℤ)*(z : ℤ)) (by rw [heq']; ring)
  have hbx : 1 < b.x := by
    change (1 : ℤ) < (m : ℤ)
    exact_mod_cast hm
  have hby : 0 < b.y := by
    change (0 : ℤ) < (d : ℤ)*(z : ℤ)
    exact_mod_cast hypos
  have hya : b.y ≤ a.y := by
    have hcast : ((d*z : ℕ) : ℤ) ≤ (a.y.toNat : ℤ) := by exact_mod_cast hy
    simpa [b, Int.toNat_of_nonneg haY.le] using hcast
  have hyab : b.y = a.y := le_antisymm hya (ha.y_le_y hbx hby)
  have hxs : b.x^2 = a.x^2 := by rw [b.prop_x, a.prop_x, hyab]
  have hxp : 0 < b.x + a.x := by have := ha.x_pos; omega
  have hfactor : (b.x-a.x)*(b.x+a.x) = 0 := by nlinarith only [hxs]
  have hxab : b.x = a.x := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hxp.ne')
  have hdy : (d : ℤ) ∣ b.y := ⟨z, rfl⟩
  have h4b : (4 : ℤ) ∣ b.x := by
    change (4 : ℤ) ∣ (m : ℤ)
    exact_mod_cast h4
  have hpb : Powerful b.x.toNat := by simpa [b] using hp
  exact parent (hyab ▸ hdy) (hxab ▸ h4b) (hxab ▸ hpb)

/-- Taking the fundamental point as the witness shows the two certificate problems
are necessary as well as sufficient. Other positive Pell points can be easier to produce. -/
theorem residuals_of_parent (hp : OMA.R_wp_erdos_mollin_walsh_conjecture_R1.H1) :
    H1 ∧ H2 := by
  have witness (d : ℕ) (hsf : Squarefree d) (h8 : d % 8 = 7) :
      ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
        ∀ m z : ℕ, d*z ∈ Y.divisors → 4 ∣ m → Powerful m → m^2 ≠ 1+d^3*z^2 := by
    obtain ⟨a, ha⟩ := exists_fundamental_of_mod_eight h8
    have hx : (a.x.toNat:ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
    have hy : (a.y.toNat:ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
    refine ⟨a.x.toNat, a.y.toNat, by have := ha.2.1; omega, ?_, fun _ _ => no_solution_of_divisor ha (hp d hsf h8 a ha)⟩
    exact_mod_cast (show (a.x.toNat:ℤ)^2 = 1+(d:ℤ)*(a.y.toNat:ℤ)^2 by rw [hx, hy, a.prop_x])
  constructor
  · intro d hsf h8 _ _
    obtain ⟨X, Y, hy, he, hc⟩ := witness d hsf h8
    refine ⟨X, Y, hy, he, ?_⟩
    intro s z _ hv h4 heq
    apply hc (s^2) z hv h4 (by simpa using powerful_cubic_mul_sq 1 s)
    linear_combination heq
  · intro d hsf h8 _ _
    obtain ⟨X, Y, hy, he, hc⟩ := witness d hsf h8
    refine ⟨X, Y, hy, he, ?_⟩
    intro h s z _ _ _ hv h4 heq
    apply hc (h^3*s^2) z hv h4 (powerful_cubic_mul_sq h s)
    linear_combination heq

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2
