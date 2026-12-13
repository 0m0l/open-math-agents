import OMAStatements.S_oeis_a377224

-- Reduction oeis-a377224.R2 of A377224: Number of ways to write n as x*(5*x+1) + y*(5*y+1)/2 + z*(5*z+1)/2, where x,y,z are integers with y*(5*y+1) <= z*(5*z+1).
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a377224_R2

open OMA.S_oeis_a377224

/-- Gauss-Legendre three-square theorem in the required progression;
this is exactly the already-proved leaf oeis-a377224.R1.H1. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 2 → ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (m : ℤ)

/-- Known in the literature: Shilun Wang, arXiv:2611.14161v1, Theorem 7.4.
It handles every non-squarefree t ≡ 2 mod 20. Only the remaining classes
after the rational rotations and finite prefix are required here. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ¬ Squarefree (20*n+2) → n % 3 ≠ 0 → n % 9 ≠ 8 →
    n % 7 ≠ 3 → n % 7 ≠ 4 → n % 7 ≠ 6 →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

/-- The squarefree tail not covered by the 3- or 7-rotations or sum-of-two-squares
criterion. Wang's Theorem 7.6 proves eventual representability, but gives
no numerical threshold; a uniform proof for this residual tail is needed. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000 < n → Squarefree (20*n+2) → n % 3 ≠ 0 → n % 9 ≠ 8 →
    n % 7 ≠ 3 → n % 7 ≠ 4 → n % 7 ≠ 6 →
    (∃ q ∈ (20*n+2).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (20*n+2))) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

open Int

-- The following elementary completion/3-rotation lemmas are reused from
-- oeis-a377224.R1 by @jared-jasinski, with thanks.
private lemma even_mul_five_add_one (t : ℤ) : 2 * (t * (5 * t + 1) / 2) = t * (5 * t + 1) := by
  have h : (t * (5 * t + 1)) % 2 = 0 := by
    set q := t / 2
    have ht : t = 2 * q ∨ t = 2 * q + 1 := by omega
    rcases ht with h0 | h1
    · rw [h0]; ring_nf; omega
    · rw [h1]; ring_nf; omega
  omega

private lemma term_nonneg_or_ge_two (t : ℤ) :
    t * (5 * t + 1) / 2 = 0 ∨ 2 ≤ t * (5 * t + 1) / 2 := by
  have hev := even_mul_five_add_one t
  by_cases h0 : t = 0
  · left; subst h0; norm_num
  · right
    have h4 : 4 ≤ t * (5 * t + 1) := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · nlinarith
      · nlinarith
    omega

private lemma not_rep_one : ¬ OMA.S_oeis_a377224.IsRepresentable 1 := by
  rintro ⟨x, y, z, h⟩
  have hx := term_nonneg_or_ge_two x
  have hy := term_nonneg_or_ge_two y
  have hz := term_nonneg_or_ge_two z
  have hxe := even_mul_five_add_one x
  have h1 : (1 : ℕ) = (1 : ℤ) := rfl
  omega

private lemma sq_of_odd_mod5 (t : ℤ) (h2 : t % 2 = 1) (h5 : t % 5 = 1 ∨ t % 5 = 4) :
    ∃ r : ℤ, (10 * r + 1) ^ 2 = t ^ 2 := by
  rcases h5 with h5 | h5
  · refine ⟨(t - 1) / 10, ?_⟩
    have : 10 * ((t - 1) / 10) + 1 = t := by omega
    rw [this]
  · refine ⟨(-t - 1) / 10, ?_⟩
    have : 10 * ((-t - 1) / 10) + 1 = -t := by omega
    rw [this]; ring

private lemma rep_of_two_sq_sum (n : ℕ) (u v w : ℤ)
    (heq : 2 * u ^ 2 + v ^ 2 + w ^ 2 = 40 * (n : ℤ) + 4)
    (hu2 : u % 2 = 1) (hv2 : v % 2 = 1) (hw2 : w % 2 = 1)
    (hu5 : u % 5 = 1 ∨ u % 5 = 4)
    (hv5 : v % 5 = 1 ∨ v % 5 = 4)
    (hw5 : w % 5 = 1 ∨ w % 5 = 4) :
    OMA.S_oeis_a377224.IsRepresentable n := by
  obtain ⟨x, hx⟩ := sq_of_odd_mod5 u hu2 hu5
  obtain ⟨y, hy⟩ := sq_of_odd_mod5 v hv2 hv5
  obtain ⟨z, hz⟩ := sq_of_odd_mod5 w hw2 hw5
  refine ⟨x, y, z, ?_⟩
  have hy2 := even_mul_five_add_one y
  have hz2 := even_mul_five_add_one z
  have h40 : 2 * (10 * x + 1) ^ 2 + (10 * y + 1) ^ 2 + (10 * z + 1) ^ 2 = 40 * (n : ℤ) + 4 := by
    rw [hx, hy, hz, heq]
  linarith

private lemma sq_mod5_of_sum_eq_two (y z : ℤ) (h : (y ^ 2 + z ^ 2) % 5 = 2) :
    (y % 5 = 1 ∨ y % 5 = 4) ∧ (z % 5 = 1 ∨ z % 5 = 4) := by
  set qy := y / 5
  set qz := z / 5
  set ry := y % 5
  set rz := z % 5
  have hy : y = 5 * qy + ry := by omega
  have hz : z = 5 * qz + rz := by omega
  have hmod : (ry ^ 2 + rz ^ 2) % 5 = 2 := by
    have hdiff : y ^ 2 + z ^ 2 - (ry ^ 2 + rz ^ 2) =
        5 * (5 * qy ^ 2 + 2 * qy * ry + 5 * qz ^ 2 + 2 * qz * rz) := by
      rw [hy, hz]; ring
    omega
  have hy0 : 0 ≤ ry := by omega
  have hy5 : ry < 5 := by omega
  have hz0 : 0 ≤ rz := by omega
  have hz5 : rz < 5 := by omega
  interval_cases ry <;> interval_cases rz <;> omega

private lemma parity_sum_three_sq (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 2) :
    (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) := by
  set qa := a / 2
  set qb := b / 2
  set qc := c / 2
  set ra := a % 2
  set rb := b % 2
  set rc := c % 2
  have ha : a = 2 * qa + ra := by omega
  have hb : b = 2 * qb + rb := by omega
  have hc : c = 2 * qc + rc := by omega
  have hmod : (ra ^ 2 + rb ^ 2 + rc ^ 2) % 4 = 2 := by
    have hdiff : a ^ 2 + b ^ 2 + c ^ 2 - (ra ^ 2 + rb ^ 2 + rc ^ 2) =
        4 * (qa ^ 2 + qa * ra + qb ^ 2 + qb * rb + qc ^ 2 + qc * rc) := by
      rw [ha, hb, hc]; ring
    omega
  have ha0 : 0 ≤ ra := by omega
  have ha2 : ra < 2 := by omega
  have hb0 : 0 ≤ rb := by omega
  have hb2 : rb < 2 := by omega
  have hc0 : 0 ≤ rc := by omega
  have hc2 : rc < 2 := by omega
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

private lemma rep_of_form (n : ℕ) (k y z : ℤ)
    (heq : 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2) :
    OMA.S_oeis_a377224.IsRepresentable n := by
  have h5 : (y ^ 2 + z ^ 2) % 5 = 2 := by omega
  obtain ⟨hy5, hz5⟩ := sq_mod5_of_sum_eq_two y z h5
  have h4 : ((5 * k) ^ 2 + y ^ 2 + z ^ 2) % 4 = 2 := by
    have : (5 * k) ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by linarith
    omega
  rcases parity_sum_three_sq (5 * k) y z h4 with ⟨hk2, hy2, hz2⟩ | ⟨hk2, hy2, hz2⟩ | ⟨hk2, hy2, hz2⟩
  · exact rep_of_two_sq_sum n y (5 * k + z) (5 * k - z) (by linarith) hy2 (by omega) (by omega)
      hy5 (by omega) (by omega)
  · exact rep_of_two_sq_sum n z (5 * k + y) (5 * k - y) (by linarith) hz2 (by omega) (by omega)
      hz5 (by omega) (by omega)
  · exact rep_of_two_sq_sum n y (5 * k + z) (5 * k - z) (by linarith) hy2 (by omega) (by omega)
      hy5 (by omega) (by omega)

private lemma rotate_div3 (a b c m : ℤ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = m)
    (ha5 : a % 5 = 2) (hb5 : b % 5 = 2) (hc5 : c % 5 = 2)
    (h3 : (a + 2 * b + 2 * c) % 3 = 0) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = m := by
  let x1 := (a + 2 * b + 2 * c) / 3
  let x2 := (2 * a + b - 2 * c) / 3
  let x3 := (2 * a - 2 * b + c) / 3
  have hx1 : 3 * x1 = a + 2 * b + 2 * c := by dsimp [x1]; omega
  have hx2 : 3 * x2 = 2 * a + b - 2 * c := by dsimp [x2]; omega
  have hx3 : 3 * x3 = 2 * a - 2 * b + c := by dsimp [x3]; omega
  have hsq : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = m := by
    have h9 : (3 * x1) ^ 2 + (3 * x2) ^ 2 + (3 * x3) ^ 2 = 9 * m := by
      rw [hx1, hx2, hx3, ← hsum]; ring
    linarith
  have hx1_5 : x1 % 5 = 0 := by omega
  set k := x1 / 5
  refine ⟨k, x2, x3, ?_⟩
  have h5k : 5 * k = x1 := by omega
  have hsq5 : 25 * k ^ 2 = x1 ^ 2 := by rw [← h5k]; ring
  linarith

private lemma mod5_cases_of_sum_three_sq (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 2) :
    (a % 5 = 0 ∨ b % 5 = 0 ∨ c % 5 = 0) ∨
    ((a % 5 = 2 ∨ a % 5 = 3) ∧ (b % 5 = 2 ∨ b % 5 = 3) ∧ (c % 5 = 2 ∨ c % 5 = 3)) := by
  set qa := a / 5
  set qb := b / 5
  set qc := c / 5
  set ra := a % 5
  set rb := b % 5
  set rc := c % 5
  have ha : a = 5 * qa + ra := by omega
  have hb : b = 5 * qb + rb := by omega
  have hc : c = 5 * qc + rc := by omega
  have hmod : (ra ^ 2 + rb ^ 2 + rc ^ 2) % 5 = 2 := by
    have hdiff : a ^ 2 + b ^ 2 + c ^ 2 - (ra ^ 2 + rb ^ 2 + rc ^ 2) =
        5 * (5 * qa ^ 2 + 2 * qa * ra + 5 * qb ^ 2 + 2 * qb * rb +
             5 * qc ^ 2 + 2 * qc * rc) := by
      rw [ha, hb, hc]; ring
    omega
  have ha0 : 0 ≤ ra := by omega
  have ha5 : ra < 5 := by omega
  have hb0 : 0 ≤ rb := by omega
  have hb5 : rb < 5 := by omega
  have hc0 : 0 ≤ rc := by omega
  have hc5 : rc < 5 := by omega
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

private lemma align_mod5_two (t : ℤ) (h : t % 5 = 2 ∨ t % 5 = 3) :
    ∃ t' : ℤ, t' ^ 2 = t ^ 2 ∧ t' % 5 = 2 ∧ (3 ∣ t → 3 ∣ t') := by
  rcases h with h2 | h3
  · exact ⟨t, rfl, h2, id⟩
  · exact ⟨-t, by ring, by omega, fun h3t => dvd_neg.mpr h3t⟩

private lemma mod3_branch (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 3 = 2) :
    (a + 2 * b + 2 * c) % 3 = 0 ∨
    (b + 2 * a + 2 * c) % 3 = 0 ∨
    (c + 2 * a + 2 * b) % 3 = 0 := by
  set qa := a / 3
  set qb := b / 3
  set qc := c / 3
  set ra := a % 3
  set rb := b % 3
  set rc := c % 3
  have ha : a = 3 * qa + ra := by omega
  have hb : b = 3 * qb + rb := by omega
  have hc : c = 3 * qc + rc := by omega
  have hmod : (ra ^ 2 + rb ^ 2 + rc ^ 2) % 3 = 2 := by
    have hdiff : a ^ 2 + b ^ 2 + c ^ 2 - (ra ^ 2 + rb ^ 2 + rc ^ 2) =
        3 * (3 * qa ^ 2 + 2 * qa * ra + 3 * qb ^ 2 + 2 * qb * rb +
             3 * qc ^ 2 + 2 * qc * rc) := by
      rw [ha, hb, hc]; ring
    omega
  have ha0 : 0 ≤ ra := by omega
  have ha3 : ra < 3 := by omega
  have hb0 : 0 ≤ rb := by omega
  have hb3 : rb < 3 := by omega
  have hc0 : 0 ≤ rc := by omega
  have hc3 : rc < 3 := by omega
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

private lemma form_of_mod3_zero (h1 : H1) (n : ℕ) (hn3 : n % 3 = 0) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  obtain ⟨a, b, c, hsum⟩ := h1 (20 * n + 2) (by omega)
  have hsum' : a ^ 2 + b ^ 2 + c ^ 2 = 20 * (n : ℤ) + 2 := by exact_mod_cast hsum
  have hmod5 : (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 2 := by omega
  rcases mod5_cases_of_sum_three_sq a b c hmod5 with (ha0 | hb0 | hc0) | ⟨ha, hb, hc⟩
  · set k := a / 5
    refine ⟨k, b, c, ?_⟩
    have h5 : 5 * k = a := by omega
    have hsq5 : 25 * k ^ 2 = a ^ 2 := by rw [← h5]; ring
    linarith
  · set k := b / 5
    refine ⟨k, a, c, ?_⟩
    have h5 : 5 * k = b := by omega
    have hsq5 : 25 * k ^ 2 = b ^ 2 := by rw [← h5]; ring
    linarith
  · set k := c / 5
    refine ⟨k, a, b, ?_⟩
    have h5 : 5 * k = c := by omega
    have hsq5 : 25 * k ^ 2 = c ^ 2 := by rw [← h5]; ring
    linarith
  · obtain ⟨a', ha'sq, ha'5, _⟩ := align_mod5_two a ha
    obtain ⟨b', hb'sq, hb'5, _⟩ := align_mod5_two b hb
    obtain ⟨c', hc'sq, hc'5, _⟩ := align_mod5_two c hc
    have hsum2 : a' ^ 2 + b' ^ 2 + c' ^ 2 = 20 * (n : ℤ) + 2 := by linarith
    have hmod3 : (a' ^ 2 + b' ^ 2 + c' ^ 2) % 3 = 2 := by omega
    rcases mod3_branch a' b' c' hmod3 with h3a | h3b | h3c
    · exact rotate_div3 a' b' c' (20 * (n : ℤ) + 2) hsum2 ha'5 hb'5 hc'5 h3a
    · exact rotate_div3 b' a' c' (20 * (n : ℤ) + 2) (by linarith) hb'5 ha'5 hc'5 h3b
    · exact rotate_div3 c' a' b' (20 * (n : ℤ) + 2) (by linarith) hc'5 ha'5 hb'5 h3c

private lemma form_of_mod9_eight (h1 : H1) (n : ℕ) (hn9 : n % 9 = 8) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  let q := n / 9
  have hnq : n = 9 * q + 8 := by dsimp [q]; omega
  obtain ⟨a, b, c, hsum⟩ := h1 (20 * q + 18) (by omega)
  have hsum' : (3 * a) ^ 2 + (3 * b) ^ 2 + (3 * c) ^ 2 = 20 * (n : ℤ) + 2 := by
    have hcast : a ^ 2 + b ^ 2 + c ^ 2 = 20 * (q : ℤ) + 18 := by exact_mod_cast hsum
    have hncast : (n : ℤ) = 9 * (q : ℤ) + 8 := by exact_mod_cast hnq
    linarith
  have hmod5 : ((3 * a) ^ 2 + (3 * b) ^ 2 + (3 * c) ^ 2) % 5 = 2 := by omega
  rcases mod5_cases_of_sum_three_sq (3 * a) (3 * b) (3 * c) hmod5 with (ha0 | hb0 | hc0) | ⟨ha, hb, hc⟩
  · set k := (3 * a) / 5
    refine ⟨k, 3 * b, 3 * c, ?_⟩
    have h5 : 5 * k = 3 * a := by omega
    have hsq5 : 25 * k ^ 2 = (3 * a) ^ 2 := by rw [← h5]; ring
    linarith
  · set k := (3 * b) / 5
    refine ⟨k, 3 * a, 3 * c, ?_⟩
    have h5 : 5 * k = 3 * b := by omega
    have hsq5 : 25 * k ^ 2 = (3 * b) ^ 2 := by rw [← h5]; ring
    linarith
  · set k := (3 * c) / 5
    refine ⟨k, 3 * a, 3 * b, ?_⟩
    have h5 : 5 * k = 3 * c := by omega
    have hsq5 : 25 * k ^ 2 = (3 * c) ^ 2 := by rw [← h5]; ring
    linarith
  · obtain ⟨a', ha'sq, ha'5, ha'3⟩ := align_mod5_two (3 * a) ha
    obtain ⟨b', hb'sq, hb'5, hb'3⟩ := align_mod5_two (3 * b) hb
    obtain ⟨c', hc'sq, hc'5, hc'3⟩ := align_mod5_two (3 * c) hc
    have hsum2 : a' ^ 2 + b' ^ 2 + c' ^ 2 = 20 * (n : ℤ) + 2 := by linarith
    obtain ⟨da, hda⟩ := ha'3 ⟨a, rfl⟩
    obtain ⟨db, hdb⟩ := hb'3 ⟨b, rfl⟩
    obtain ⟨dc, hdc⟩ := hc'3 ⟨c, rfl⟩
    have h3 : (a' + 2 * b' + 2 * c') % 3 = 0 := by omega
    exact rotate_div3 a' b' c' (20 * (n : ℤ) + 2) hsum2 ha'5 hb'5 hc'5 h3


-- New elementary denominator-7 rotation and divisibility induction.
private theorem mod5cases (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 2) :
    (a % 5 = 0 ∨ b % 5 = 0 ∨ c % 5 = 0) ∨
    ((a % 5 = 2 ∨ a % 5 = 3) ∧ (b % 5 = 2 ∨ b % 5 = 3) ∧ (c % 5 = 2 ∨ c % 5 = 3)) := by
  set ra := a % 5
  set rb := b % 5
  set rc := c % 5
  have hmod : (ra^2+rb^2+rc^2)%5=2 := by
    have h1 : a=5*(a/5)+ra := by omega
    have h2 : b=5*(b/5)+rb := by omega
    have h3 : c=5*(c/5)+rc := by omega
    have hdiff : a^2+b^2+c^2-(ra^2+rb^2+rc^2)=
        5*(5*(a/5)^2+2*(a/5)*ra+5*(b/5)^2+2*(b/5)*rb+5*(c/5)^2+2*(c/5)*rc) := by
      conv_lhs => rw [h1,h2,h3]
      ring
    omega
  have ha0 : 0≤ra := by omega
  have ha5 : ra<5 := by omega
  have hb0 : 0≤rb := by omega
  have hb5 : rb<5 := by omega
  have hc0 : 0≤rc := by omega
  have hc5 : rc<5 := by omega
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

private theorem align5 (t : ℤ) (h : t%5=2 ∨ t%5=3) :
    ∃ t' : ℤ, t'^2=t^2 ∧ t'%5=2 := by
  rcases h with h|h
  · exact ⟨t,rfl,h⟩
  · exact ⟨-t,by ring,by omega⟩

private theorem q_of_dvd (a b c m : ℤ) (hs : a^2+b^2+c^2=m)
    (ha : a%5=0) : (∃ k y z : ℤ, 25*k^2+y^2+z^2=m) := by
  refine ⟨a/5,b,c,?_⟩
  have h : 5*(a/5)=a := by omega
  calc
    25*(a/5)^2+b^2+c^2 = (5*(a/5))^2+b^2+c^2 := by ring
    _ = m := by rw [h,hs]

private theorem normalize (m : ℤ) (hm : m%5=2) (hn : ¬(∃ k y z : ℤ, 25*k^2+y^2+z^2=m))
    (h : ∃ a b c : ℤ, a^2+b^2+c^2=m) :
    ∃ a b c : ℤ, a^2+b^2+c^2=m ∧ a%5=2 ∧ b%5=2 ∧ c%5=2 := by
  obtain ⟨a,b,c,hs⟩ := h
  rcases mod5cases a b c (by rw [hs]; exact hm) with (ha|hb|hc)|⟨ha,hb,hc⟩
  · exact False.elim (hn (q_of_dvd a b c m hs ha))
  · exact False.elim (hn (q_of_dvd b a c m (by linarith) hb))
  · exact False.elim (hn (q_of_dvd c a b m (by linarith) hc))
  · obtain ⟨a',ha',ha5⟩ := align5 a ha
    obtain ⟨b',hb',hb5⟩ := align5 b hb
    obtain ⟨c',hc',hc5⟩ := align5 c hc
    exact ⟨a',b',c',by linarith,ha5,hb5,hc5⟩

private theorem cover7_fin : ∀ a b c : Fin 7,
    let x : ℤ := a.val
    let y : ℤ := b.val
    let z : ℤ := c.val
    ((x^2+y^2+z^2)%7=3 ∨ (x^2+y^2+z^2)%7=5 ∨ (x^2+y^2+z^2)%7=6) →
      (x=y ∧ y=z) ∨
      (x+2*y+3*z)%7=0 ∨ (x+2*z+3*y)%7=0 ∨
      (y+2*x+3*z)%7=0 ∨ (y+2*z+3*x)%7=0 ∨
      (z+2*x+3*y)%7=0 ∨ (z+2*y+3*x)%7=0 := by decide

private theorem cover7 (a b c : ℤ)
    (h : (a^2+b^2+c^2)%7=3 ∨ (a^2+b^2+c^2)%7=5 ∨ (a^2+b^2+c^2)%7=6) :
    (a%7=b%7 ∧ b%7=c%7) ∨
    (a+2*b+3*c)%7=0 ∨ (a+2*c+3*b)%7=0 ∨
    (b+2*a+3*c)%7=0 ∨ (b+2*c+3*a)%7=0 ∨
    (c+2*a+3*b)%7=0 ∨ (c+2*b+3*a)%7=0 := by
  let ra := a%7
  let rb := b%7
  let rc := c%7
  let x : Fin 7 := ⟨ra.toNat,by dsimp [ra]; omega⟩
  let y : Fin 7 := ⟨rb.toNat,by dsimp [rb]; omega⟩
  let z : Fin 7 := ⟨rc.toNat,by dsimp [rc]; omega⟩
  have hx : (x.val:ℤ)=ra := by dsimp [x,ra]; omega
  have hy : (y.val:ℤ)=rb := by dsimp [y,rb]; omega
  have hz : (z.val:ℤ)=rc := by dsimp [z,rc]; omega
  have h1 : a=7*(a/7)+ra := by dsimp [ra]; omega
  have h2 : b=7*(b/7)+rb := by dsimp [rb]; omega
  have h3 : c=7*(c/7)+rc := by dsimp [rc]; omega
  have hd : a^2+b^2+c^2-(ra^2+rb^2+rc^2)=
      7*(7*(a/7)^2+2*(a/7)*ra+7*(b/7)^2+2*(b/7)*rb+7*(c/7)^2+2*(c/7)*rc) := by
    conv_lhs => rw [h1,h2,h3]
    ring
  have hf := cover7_fin x y z
  dsimp only at hf
  rw [hx,hy,hz] at hf
  have hres : (ra^2+rb^2+rc^2)%7=3 ∨ (ra^2+rb^2+rc^2)%7=5 ∨ (ra^2+rb^2+rc^2)%7=6 := by omega
  have hg := hf hres
  dsimp [ra,rb,rc] at hg
  omega

private theorem rotate_good (a b c m : ℤ) (hs : a^2+b^2+c^2=m)
    (ha : a%5=2) (hb : b%5=2) (hc : c%5=2)
    (h7 : (a+2*b+3*c)%7=0) : (∃ k y z : ℤ, 25*k^2+y^2+z^2=m) := by
  let x := (3*a+6*b+2*c)/7
  let y := (-2*a+3*b-6*c)/7
  let z := (-6*a+2*b+3*c)/7
  have hx : 7*x=3*a+6*b+2*c := by dsimp [x]; omega
  have hy : 7*y= -2*a+3*b-6*c := by dsimp [y]; omega
  have hz : 7*z= -6*a+2*b+3*c := by dsimp [z]; omega
  have he : (7*x)^2+(7*y)^2+(7*z)^2=49*m := by rw [hx,hy,hz,←hs]; ring
  have hn : x^2+y^2+z^2=m := by linarith
  have hy5 : y%5=0 := by omega
  exact q_of_dvd y x z m (by linarith) hy5

private theorem forced_diagonal_mod7 (m a b c : ℤ) (hn : ¬(∃ k y z : ℤ, 25*k^2+y^2+z^2=m))
    (hm7 : m%7=3 ∨ m%7=5 ∨ m%7=6)
    (hs : a^2+b^2+c^2=m) (ha : a%5=2) (hb : b%5=2) (hc : c%5=2) :
    a%7=b%7 ∧ b%7=c%7 := by
  rcases cover7 a b c (by rw [hs]; exact hm7) with h|h|h|h|h|h|h
  · exact h
  · exact False.elim (hn (rotate_good a b c m hs ha hb hc h))
  · exact False.elim (hn (rotate_good a c b m (by linarith) ha hc hb h))
  · exact False.elim (hn (rotate_good b a c m (by linarith) hb ha hc h))
  · exact False.elim (hn (rotate_good b c a m (by linarith) hb hc ha h))
  · exact False.elim (hn (rotate_good c a b m (by linarith) hc ha hb h))
  · exact False.elim (hn (rotate_good c b a m (by linarith) hc hb ha h))

private theorem all_differences_pow7 (m : ℤ) (hn : ¬(∃ k y z : ℤ, 25*k^2+y^2+z^2=m))
    (hm7 : m%7=3 ∨ m%7=5 ∨ m%7=6) (k : ℕ) :
    ∀ a b c : ℤ, a^2+b^2+c^2=m → a%5=2 → b%5=2 → c%5=2 →
      (7:ℤ)^k ∣ a-b ∧ (7:ℤ)^k ∣ b-c := by
  induction k with
  | zero => intro a b c _ _ _ _; simp
  | succ k ih =>
    intro a b c hs ha hb hc
    obtain ⟨h1,h2⟩ := forced_diagonal_mod7 m a b c hn hm7 hs ha hb hc
    let x := (3*a-2*b+6*c)/7
    let y := (6*a+3*b-2*c)/7
    let z := (-2*a+6*b+3*c)/7
    let u := (3*a+6*b-2*c)/7
    let v := (-2*a+3*b+6*c)/7
    let w := (6*a-2*b+3*c)/7
    have hx : 7*x=3*a-2*b+6*c := by dsimp [x]; omega
    have hy : 7*y=6*a+3*b-2*c := by dsimp [y]; omega
    have hz : 7*z= -2*a+6*b+3*c := by dsimp [z]; omega
    have hu : 7*u=3*a+6*b-2*c := by dsimp [u]; omega
    have hv : 7*v= -2*a+3*b+6*c := by dsimp [v]; omega
    have hw : 7*w=6*a-2*b+3*c := by dsimp [w]; omega
    have hf : x^2+y^2+z^2=m := by
      have he : (7*x)^2+(7*y)^2+(7*z)^2=49*m := by rw [hx,hy,hz,←hs]; ring
      linarith
    have hg : u^2+v^2+w^2=m := by
      have he : (7*u)^2+(7*v)^2+(7*w)^2=49*m := by rw [hu,hv,hw,←hs]; ring
      linarith
    obtain ⟨hd1,hd2⟩ := ih x y z hf (by omega) (by omega) (by omega)
    obtain ⟨hd3,hd4⟩ := ih u v w hg (by omega) (by omega) (by omega)
    have ha2 : 2*(a-b)=7*((x-y)+(u-v)) := by omega
    have hb2 : 2*(b-c)=7*((y-z)+(v-w)) := by omega
    have hp : IsCoprime ((7:ℤ)^(k+1)) 2 := (show IsCoprime (7:ℤ) 2 by exact ⟨1,-3,by norm_num⟩).pow_left
    constructor
    · apply hp.dvd_of_dvd_mul_left
      rw [ha2,pow_succ']
      exact mul_dvd_mul_left 7 (dvd_add hd1 hd3)
    · apply hp.dvd_of_dvd_mul_left
      rw [hb2,pow_succ']
      exact mul_dvd_mul_left 7 (dvd_add hd2 hd4)

private theorem zero_of_pow7_dvd (x : ℤ) (h : ∀ k : ℕ, (7:ℤ)^k ∣ x) : x=0 := by
  have hh := h x.natAbs
  have hd : 7^x.natAbs ∣ x.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have hl : x.natAbs < 7^x.natAbs := Nat.lt_pow_self (by decide)
  have h0 := Nat.eq_zero_of_dvd_of_lt hd hl
  omega

private theorem split_prime7 (m : ℤ) (hm4 : m%4=2) (hm5 : m%5=2)
    (hm7 : m%7=3 ∨ m%7=5 ∨ m%7=6)
    (hs : ∃ a b c : ℤ, a^2+b^2+c^2=m) : (∃ k y z : ℤ, 25*k^2+y^2+z^2=m) := by
  by_contra hn
  obtain ⟨a,b,c,hs,ha,hb,hc⟩ := normalize m hm5 hn hs
  have hd1 : a-b=0 := zero_of_pow7_dvd _ (fun k => (all_differences_pow7 m hn hm7 k a b c hs ha hb hc).1)
  have hd2 : b-c=0 := zero_of_pow7_dvd _ (fun k => (all_differences_pow7 m hn hm7 k a b c hs ha hb hc).2)
  have hab : a=b := by omega
  have hbc : b=c := by omega
  rw [hab,hbc] at hs
  have hsq : m=3*c^2 := by linarith
  let d := c/2
  have e : c%2=0 ∨ c%2=1 := by omega
  rcases e with h|h
  · have he : c=2*d := by dsimp [d]; omega
    have h4 : m=4*(3*d^2) := by rw [hsq,he]; ring
    omega
  · have he : c=2*d+1 := by dsimp [d]; omega
    have h4 : m=4*(3*d^2+3*d)+3 := by rw [hsq,he]; ring
    omega

-- Kernel-computed bitset certificate; no witness table, no native_decide.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finitePrefix (n : ℕ) (hn : n≤1000000) (hne : n≠1) : IsRepresentable n := by
  let shifts (L : List ℕ) (w : ℕ) : ℕ :=
    L.foldr (fun i s => (w <<< i) ||| s) 0

  have shifts_test (L : List ℕ) (w n : ℕ) :
      (shifts L w).testBit n = true ↔ ∃ i∈L, i≤n ∧ w.testBit (n-i)=true := by
    induction L with
    | nil => simp [shifts]
    | cons i L ih =>
      simp only [shifts, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at *
      aesop

  have term_nonneg (x : ℤ) : 0≤x*(5*x+1) := by
    rcases le_or_gt 0 x with h|h <;> nlinarith

  have verify_bits (A B : List ℕ)
      (hA : ∀ a∈A, ∃ x : ℤ, x*(5*x+1)=a)
      (hB : ∀ b∈B, ∃ y : ℤ, y*(5*y+1)/2=b)
      (n : ℕ) (h : (shifts A (shifts B (shifts B 1))).testBit n=true) :
      IsRepresentable n := by
    obtain ⟨a,ha,han,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨b,hb,hbn,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨c,hc,hcn,h⟩ := (shifts_test _ _ _).mp h
    have e : n-a-b-c=0 := by
      simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
    obtain ⟨x,hx⟩ := hA a ha
    obtain ⟨y,hy⟩ := hB b hb
    obtain ⟨z,hz⟩ := hB c hc
    have hs : a+b+c=n := by omega
    refine ⟨x,y,z,?_⟩
    rw [hx,hy,hz,←Nat.cast_add,←Nat.cast_add,hs]
  let L : List ℤ := (List.range 1267).map (fun k => (k:ℤ)-633)
  let A := L.map (fun x => (x*(5*x+1)).toNat)
  let B := L.map (fun x => (x*(5*x+1)/2).toNat)
  let V := shifts A (shifts B (shifts B 1))
  have e : V % (1 <<< 1000001) = ((1 <<< 1000001)-1) ^^^ 2 := by decide
  have hb := congrArg (fun x : ℕ => x.testBit n) e
  simp only [Nat.shiftLeft_eq,one_mul] at hb
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    show (2:ℕ)=2^1 by decide, Nat.testBit_two_pow] at hb
  have hlt : n<1000001 := by omega
  have h1 : 1≠n := Ne.symm hne
  simp [hlt,h1] at hb
  apply verify_bits A B _ _ n hb
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,(Int.toNat_of_nonneg (term_nonneg x)).symm⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨y,(Int.toNat_of_nonneg (Int.ediv_nonneg (term_nonneg y) (by decide))).symm⟩


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377224.main := by
  intro h1 h2 h3 n
  constructor
  · intro hrep hne
    subst hne
    exact not_rep_one hrep
  · intro hne
    by_cases hsmall : n≤1000000
    · exact finitePrefix n hsmall hne
    have hlarge : 1000000 < n := by omega
    have hform : ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2 := by
      by_cases h30 : n%3=0
      · exact form_of_mod3_zero h1 n h30
      by_cases h98 : n%9=8
      · exact form_of_mod9_eight h1 n h98
      by_cases h7 : n%7=3 ∨ n%7=4 ∨ n%7=6
      · obtain ⟨a,b,c,hs⟩ := h1 (20*n+2) (by omega)
        have hs' : a^2+b^2+c^2=20*(n:ℤ)+2 := by exact_mod_cast hs
        exact split_prime7 _ (by omega) (by omega) (by omega) ⟨a,b,c,hs'⟩
      have h73 : n%7≠3 := by omega
      have h74 : n%7≠4 := by omega
      have h76 : n%7≠6 := by omega
      by_cases hsf : Squarefree (20*n+2)
      · by_cases h2sq : ∀ q ∈ (20*n+2).primeFactors, q%4=3 →
            Even (padicValNat q (20*n+2))
        · obtain ⟨y,z,h⟩ := Nat.eq_sq_add_sq_iff.mpr h2sq
          refine ⟨0,y,z,?_⟩
          push_cast
          norm_num
          exact_mod_cast h.symm
        · push_neg at h2sq
          exact h3 n hlarge hsf h30 h98 h73 h74 h76 h2sq
      · exact h2 n hlarge hsf h30 h98 h73 h74 h76
    obtain ⟨k,y,z,h⟩ := hform
    exact rep_of_form n k y z h

end OMA.R_oeis_a377224_R2
