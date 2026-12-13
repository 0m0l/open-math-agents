import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1
import Mathlib

/-! Reduction of the composite (p+4)/5 case.
Credit: @pRizz.

The two orientations yield a divisor of the square of (p+m)/5 or (mp+1)/5.
The residue obstructions for m=4,9,14 leave a much smaller class.
The m=14 calculation in the class p=2 mod 7 and the shifted and
5p+1 constructions are adapted from @rickmanelius and @theojk's merged reductions.
The p≠1 mod 13 branch also follows from the two previously merged
siblings once both their old residue conditions and their
prime/composite cases for (5p+1)/6 are combined. -/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2

open SierpinskiEgyptianFractionConjecture
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

private theorem split_of_divisor {m a r t : ℕ} (hm : 0 < m) (ha : 0 < a)
    (haR : a % m = r) (hrt : r + t = m)
    (hc : ∀ e : Fin m, (t * e.val) % m = r ^ 2 % m → e.val = t)
    (hit : (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) m a t) : (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) m a := by
  obtain ⟨d, ⟨e, he⟩, hd⟩ := hit
  have hprod : d * e = a ^ 2 := he.symm
  have heR : e % m = t := by
    apply hc ⟨e % m, Nat.mod_lt e hm⟩
    calc
      (t * (e % m)) % m = (d * e) % m := by rw [← hd, ← Nat.mul_mod]
      _ = r ^ 2 % m := by rw [hprod, pow_two, Nat.mul_mod, haR, ← pow_two]
  have hdN : m ∣ a + d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, haR, hd, hrt, Nat.mod_self]
  have heN : m ∣ a + e := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, haR, heR, hrt, Nat.mod_self]
  obtain ⟨x, hx⟩ := hdN
  obtain ⟨y, hy⟩ := heN
  have hxP : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega, mul_zero] at hx
    omega
  have hyP : 0 < y := by
    by_contra! h
    rw [show y = 0 by omega, mul_zero] at hy
    omega
  refine ⟨x, y, hxP, hyP, Nat.eq_of_mul_eq_mul_left hm ?_⟩
  calc
    m * (m * x * y) = (m * x) * (m * y) := by ring
    _ = (a + d) * (a + e) := by rw [← hx, ← hy]
    _ = a ^ 2 + a * d + a * e + d * e := by ring
    _ = a * ((a + d) + (a + e)) := by rw [hprod]; ring
    _ = m * (a * (x + y)) := by rw [hx, hy]; ring

private theorem orientation_two {p m a : ℕ} (hp : 0 < p) (ha : 0 < a)
    (h : 5 * a = p + m) (hs : (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) m a) : HasSierpinskiDecomposition p := by
  obtain ⟨x, y, hx, hy, he⟩ := hs
  apply decomposition_of_identity hp ha (Nat.mul_pos hp hx) (Nat.mul_pos hp hy)
  calc
    5 * a * (p * x) * (p * y) = p ^ 2 * (5 * a * (x * y)) := by ring
    _ = p ^ 2 * (p * x * y + m * x * y) := by rw [h]; ring
    _ = p * (p * x * (p * y) + a * (p * y) + a * (p * x)) := by rw [he]; ring

private theorem orientation_one {p m a : ℕ} (hp : 0 < p) (ha : 0 < a)
    (h : 5 * a = m * p + 1) (hs : (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) m a) : HasSierpinskiDecomposition p := by
  obtain ⟨x, y, hx, hy, he⟩ := hs
  apply decomposition_of_identity hp (Nat.mul_pos hp ha) hx hy
  calc
    5 * (p * a) * x * y = p * ((5 * a) * (x * y)) := by ring
    _ = p * (x * y + p * (m * x * y)) := by rw [h]; ring
    _ = p * (x * y + p * a * y + p * a * x) := by rw [he]; ring

private theorem divisor_residue_one {m b d : ℕ} (hm : 1 < m) (hb : 0 < b)
    (h : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) m b) (hd : d ∣ b ^ 2) : d % m = 1 := by
  have hdPos := Nat.pos_of_dvd_of_pos hd (pow_pos hb 2)
  have aux : ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q % m = 1) → n % m = 1 := by
    apply Nat.recOnMul (motive := fun n => 0 < n →
      (∀ q : ℕ, q.Prime → q ∣ n → q % m = 1) → n % m = 1)
    · simp
    · simp [Nat.mod_eq_of_lt hm]
    · intro p hp _ ha
      exact ha p hp dvd_rfl
    · intro x y hx hy hxy ha
      have hx1 := hx (Nat.pos_of_dvd_of_pos (dvd_mul_right x y) hxy)
        (fun q hq hd => ha q hq (hd.trans (dvd_mul_right x y)))
      have hy1 := hy (Nat.pos_of_dvd_of_pos (dvd_mul_left y x) hxy)
        (fun q hq hd => ha q hq (hd.trans (dvd_mul_left y x)))
      rw [Nat.mul_mod, hx1, hy1, mul_one, Nat.mod_eq_of_lt hm]
  exact aux d hdPos (fun q hq hqD => h q hq (hq.dvd_of_dvd_pow (hqD.trans hd)))

private theorem coprime_divisor {m b q : ℕ} (hm : 1 < m) (h : b % m = 1) (hq : q ∣ b) :
    q.Coprime m := by
  have hc : b.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by
    simpa only [mul_one, Nat.ModEq, Nat.mod_eq_of_lt hm] using h)
  exact hc.coprime_dvd_left hq

private theorem coprime_remainder {q m : ℕ} (h : q.Coprime m) :
    (q % m).Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem no_hit_from_small_factor {m c b t : ℕ} (hm : 1 < m)
    (hb : 0 < b) (hB : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) m b)
    (hsmall : ∀ a, a ∣ c ^ 2 → a % m ≠ t) : ¬ (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) m (c * b) t := by
  rintro ⟨d, hd, ht⟩
  rw [mul_pow] at hd
  obtain ⟨u, v, hu, hv, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hv1 := divisor_residue_one hm hb hB hv
  have huMod : u % m = t := by
    rw [he, Nat.mul_mod, hv1, mul_one, Nat.mod_mod] at ht
    exact ht
  exact hsmall u hu huMod

private theorem no_hit_four {b : ℕ} (hb : 0 < b) (hr : b % 4 = 1) :
    (¬ (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 4 b 3) ↔ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 b := by
  constructor
  · intro hh q hq hqB
    have hc := coprime_divisor (by decide : 1 < 4) hr hqB
    have hc' := coprime_remainder hc
    have allowed : ∀ r : Fin 4, r.val.Coprime 4 → r.val = 1 ∨ r.val = 3 := by decide
    rcases allowed ⟨q % 4, Nat.mod_lt _ (by decide)⟩ hc' with h | h
    · exact h
    · exact (hh ⟨q, hqB.trans (by rw [pow_two]; exact dvd_mul_right b b), h⟩).elim
  · intro h hh
    obtain ⟨d, hd, hres⟩ := hh
    have := divisor_residue_one (by decide : 1 < 4) hb h hd
    omega

private theorem no_hit_nine {b : ℕ} (hb : 0 < b) (hr : b % 9 = 1) :
    (¬ (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 9 (2 * b) 7) ↔ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 b := by
  constructor
  · intro hh q _ hqB
    have hc := coprime_remainder (coprime_divisor (by decide : 1 < 9) hr hqB)
    have cases : ∀ r : Fin 9, r.val.Coprime 9 →
        r.val = 1 ∨ (2 * r.val) ^ 2 % 9 = 7 ∨ r.val ^ 2 % 9 = 7 ∨
          (2 * r.val) % 9 = 7 := by decide
    have he := (Nat.mod_modEq q 9).symm
    have hmul := he.mul_left 2
    have hqd : q ∣ 2 * b := hqB.trans (dvd_mul_left b 2)
    have h2q : 2 * q ∣ 2 * b := Nat.mul_dvd_mul_left 2 hqB
    rcases cases ⟨q % 9, Nat.mod_lt _ (by decide)⟩ hc with h | h | h | h
    · exact h
    · exact (hh ⟨(2 * q) ^ 2, pow_dvd_pow_of_dvd h2q 2, Eq.trans (hmul.pow 2) h⟩).elim
    · exact (hh ⟨q ^ 2, pow_dvd_pow_of_dvd hqd 2, Eq.trans (he.pow 2) h⟩).elim
    · exact (hh ⟨2 * q, h2q.trans (by rw [pow_two]; exact dvd_mul_right _ _),
          Eq.trans hmul h⟩).elim
  · intro h
    apply no_hit_from_small_factor (by decide) hb h
    intro a ha
    have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) ha
    interval_cases a <;> decide

private theorem no_hit_fourteen {b : ℕ} (hb : 0 < b) (hr : b % 14 = 1) :
    (¬ (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 14 (3 * b) 11) ↔ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 14 b := by
  constructor
  · intro hh q _ hqB
    have hc := coprime_remainder (coprime_divisor (by decide : 1 < 14) hr hqB)
    have cases : ∀ r : Fin 14, r.val.Coprime 14 →
        r.val = 1 ∨ (3 * r.val) ^ 2 % 14 = 11 ∨ r.val ^ 2 % 14 = 11 ∨
          (3 * r.val) % 14 = 11 ∨ r.val = 11 := by decide
    have he := (Nat.mod_modEq q 14).symm
    have hmul := he.mul_left 3
    have hqd : q ∣ 3 * b := hqB.trans (dvd_mul_left b 3)
    have h3q : 3 * q ∣ 3 * b := Nat.mul_dvd_mul_left 3 hqB
    rcases cases ⟨q % 14, Nat.mod_lt _ (by decide)⟩ hc with h | h | h | h | h
    · exact h
    · exact (hh ⟨(3 * q) ^ 2, pow_dvd_pow_of_dvd h3q 2, Eq.trans (hmul.pow 2) h⟩).elim
    · exact (hh ⟨q ^ 2, pow_dvd_pow_of_dvd hqd 2, Eq.trans (he.pow 2) h⟩).elim
    · exact (hh ⟨3 * q, h3q.trans (by rw [pow_two]; exact dvd_mul_right _ _),
          Eq.trans hmul h⟩).elim
    · exact (hh ⟨q, hqd.trans (by rw [pow_two]; exact dvd_mul_right _ _), h⟩).elim
  · intro h
    apply no_hit_from_small_factor (by decide) hb h
    intro a ha
    have hle := Nat.le_of_dvd (by decide : 0 < 3 ^ 2) ha
    interval_cases a <;> decide

private theorem split_four_of_hit {b : ℕ} (hb : 0 < b) (hr : b % 4 = 1) (h : (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 4 b 3) :
    (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) 4 b :=
  split_of_divisor (by decide) hb hr (by decide) (by decide) h

private theorem split_nine_of_hit {b : ℕ} (hb : 0 < b) (hr : b % 9 = 1) (h : (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 9 (2 * b) 7) :
    (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) 9 (2 * b) := by
  have h2 : (2 * b) % 9 = 2 := by rw [Nat.mul_mod, hr]
  exact split_of_divisor (by decide) (by positivity) h2 (by decide) (by decide) h

private theorem split_fourteen_of_hit {b : ℕ} (hb : 0 < b) (hr : b % 14 = 1)
    (h : (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 14 (3 * b) 11) : (fun (m a : ℕ) => ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m * x * y = a * (x + y)) 14 (3 * b) := by
  have h3 : (3 * b) % 14 = 3 := by rw [Nat.mul_mod, hr]
  exact split_of_divisor (by decide) (by positivity) h3 (by decide) (by decide) h

private theorem necessary_prime_residues {k : ℕ} (h : ¬ HasSierpinskiDecomposition (1260 * k + 1)) :
    (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 (252 * k + 1) ∧ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 (1008 * k + 1) ∧
    (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 (126 * k + 1) ∧ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 (1134 * k + 1) ∧
    (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 14 (84 * k + 1) ∧ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 14 (1176 * k + 1) := by
  have hp : 0 < 1260 * k + 1 := by omega
  refine ⟨(no_hit_four (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_four (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_nine (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_nine (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_fourteen (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_fourteen (by omega) (by omega)).mp (fun hh => h ?_)⟩
  · exact orientation_two hp (by omega) (by omega) (split_four_of_hit (by omega) (by omega) hh)
  · exact orientation_one hp (by omega) (by omega) (split_four_of_hit (by omega) (by omega) hh)
  · exact orientation_two hp (by omega) (by omega) (split_nine_of_hit (by omega) (by omega) hh)
  · exact orientation_one hp (by omega) (by omega) (split_nine_of_hit (by omega) (by omega) hh)
  · exact orientation_two hp (by omega) (by omega) (split_fourteen_of_hit (by omega) (by omega) hh)
  · exact orientation_one hp (by omega) (by omega) (split_fourteen_of_hit (by omega) (by omega) hh)




private theorem necessary_prime_residues_one_eighty {k : ℕ}
    (h : ¬ HasSierpinskiDecomposition (180 * k + 1)) :
    (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 (36 * k + 1) ∧ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 (144 * k + 1) ∧
    (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 (18 * k + 1) ∧ (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 (162 * k + 1) := by
  have hp : 0 < 180 * k + 1 := by omega
  refine ⟨(no_hit_four (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_four (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_nine (by omega) (by omega)).mp (fun hh => h ?_),
    (no_hit_nine (by omega) (by omega)).mp (fun hh => h ?_)⟩
  · exact orientation_two hp (by omega) (by omega) (split_four_of_hit (by omega) (by omega) hh)
  · exact orientation_one hp (by omega) (by omega) (split_four_of_hit (by omega) (by omega) hh)
  · exact orientation_two hp (by omega) (by omega) (split_nine_of_hit (by omega) (by omega) hh)
  · exact orientation_one hp (by omega) (by omega) (split_nine_of_hit (by omega) (by omega) hh)

private theorem scaled_identity {p a b k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (he : 5 * a * b * k = p + a + b) : HasSierpinskiDecomposition p := by
  apply decomposition_of_identity
    (x := a*b*k) (y := p*a*k) (z := p*b*k) hp (by positivity) (by positivity) (by positivity)
  calc
    _ = (p^2 * a*b*k^2) * (5*a*b*k) := by ring
    _ = (p^2 * a*b*k^2) * (p+a+b) := by rw [he]
    _ = _ := by ring

private theorem shifted_case {p a d : ℕ} (hp : 0 < p) (ha : 0 < a)
    (_hd : 0 < d) (hdiv : d ∣ p + a) (hda : 5 * a ∣ d + 1) :
    HasSierpinskiDecomposition p := by
  obtain ⟨b, hb⟩ := hdiv
  obtain ⟨k, hk⟩ := hda
  have hbpos : 0 < b := by
    by_contra! h
    simp [show b = 0 by omega] at hb
    omega
  have hkpos : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hk
  apply scaled_identity hp ha hbpos hkpos
  calc
    5 * a * b * k = (5 * a * k) * b := by ring
    _ = (d + 1) * b := by rw [← hk]
    _ = p + a + b := by rw [add_mul, one_mul, ← hb]

private theorem case_two_mod_seven {p : ℕ} (h180 : p % 180 = 1) (h7 : p % 7 = 2) :
    HasSierpinskiDecomposition p := by
  let a := (p + 14) / 5
  have ha : 5 * a = p + 14 := by dsimp [a]; omega
  have haPos : 0 < a := by omega
  have hp : 0 < p := by omega
  have ha14 : a % 14 = 13 := by dsimp [a]; omega
  have hap : (p*a) % 14 = 5 := by rw [Nat.mul_mod, ha14, show p % 14 = 9 by omega]
  have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero (by dsimp [a]; omega)
  have hdiv : 9 ∣ (p * a) ^ 2 := by
    exact pow_dvd_pow_of_dvd (h3a.trans (dvd_mul_left a p)) 2
  obtain ⟨x, y, hx, hy, hs⟩ := split_of_divisor (m := 14) (t := 9) (by decide)
    (by positivity) hap (by decide) (by decide) ⟨9, hdiv, by decide⟩
  apply decomposition_of_identity (x := a) (y := x) (z := y) hp haPos hx hy
  calc
    5 * a * x * y = (p + 14) * (x * y) := by rw [ha]; ring
    _ = p * (x * y) + 14 * x * y := by ring
    _ = p * (x * y + a*y + a*x) := by rw [hs]; ring

private theorem counterexample_mod_seven {p : ℕ} (hp : p.Prime) (hgt : 18001 < p)
    (h180 : p % 180 = 1)
    (hq : ∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3)
    (h : ¬ HasSierpinskiDecomposition p) :
    p % 7 = 1 := by
  rcases (show p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨
      p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 by omega) with hr | hr | hr | hr | hr | hr | hr
  · have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
      (Nat.dvd_of_mod_eq_zero hr)
    omega
  · exact hr
  · exact (h (case_two_mod_seven h180 hr)).elim
  · exact (hq 7 (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)).elim
  · exact (h (shifted_case (by omega) (a := 3) (d := 14) (by decide) (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))).elim
  · have hres := (necessary_prime_residues_one_eighty
      (k := p / 180) (by
        have he : 180 * (p / 180) + 1 = p := by omega
        simpa only [he] using h)).2.2.1
    have hh := hres 7 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  · exact (h (shifted_case (by omega) (a := 1) (d := 14) (by decide) (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))).elim

private theorem five_factor_case {p d : ℕ} (hp : 0 < p) (hd : d ∣ 5 * p + 1)
    (hr : d % 5 = 4) : HasSierpinskiDecomposition p := by
  obtain ⟨e, he⟩ := hd
  have hres : (4 * (e % 5)) % 5 = 1 := by rw [← hr, ← Nat.mul_mod, ← he]; omega
  have heR : e % 5 = 4 := by omega
  let u := d / 5 + 1
  let v := e / 5 + 1
  have hu : 5 * u = d + 1 := by dsimp [u]; omega
  have hv : 5 * v = e + 1 := by dsimp [v]; omega
  have heq : 5 * (5 * u * v) = 5 * (p+u+v) := by
    calc
      5 * (5 * u * v) = (5*u) * (5*v) := by ring
      _ = (d+1)*(e+1) := by rw [hu,hv]
      _ = d*e + d + e + 1 := by ring
      _ = 5 * (p+u+v) := by rw [← he]; omega
  exact scaled_identity (a := u) (b := v) (k := 1) hp (by dsimp [u]; omega)
    (by dsimp [v]; omega) (by decide)
    (by rw [mul_one]; exact Nat.eq_of_mul_eq_mul_left (by decide) heq)

private theorem counterexample_mod_five_factors {p : ℕ} (h180 : p % 180 = 1)
    (h : ¬ HasSierpinskiDecomposition p) : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 5 ((5 * p + 1) / 6) := by
  have h6 : 6 * ((5 * p + 1) / 6) = 5 * p + 1 := by omega
  have hr : ((5 * p + 1) / 6) % 5 = 1 := by omega
  intro q _ hq
  by_contra hbad
  have h0 : q % 5 ≠ 0 := by
    intro hq0
    have h5 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hq0).trans hq)
    omega
  rcases (show q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 by omega) with r | r | r
  · exact h (five_factor_case (d := 2*q) (by omega)
      (h6 ▸ Nat.mul_dvd_mul (by decide : 2 ∣ 6) hq) (by omega))
  · exact h (five_factor_case (d := 3*q) (by omega)
      (h6 ▸ Nat.mul_dvd_mul (by decide : 3 ∣ 6) hq) (by omega))
  · exact h (five_factor_case (d := q) (by omega)
      (h6 ▸ hq.trans (dvd_mul_left _ _)) r)

private theorem legacy_no_second_hit {p : ℕ} (hp : p.Prime) (h180 : p % 180 = 1)
    (h : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 ((p + 9) / 10)) : ¬ (fun (m a r : ℕ) => ∃ d : ℕ, d ∣ a ^ 2 ∧ d % m = r) 9 (p * ((p + 9) / 5)) 7 := by
  let b := (p + 9) / 10
  have hb : b % 9 = 1 := by dsimp [b]; omega
  have hx : (p + 9) / 5 = 2 * b := by dsimp [b]; omega
  have hp9 : p % 9 = 1 := by omega
  have hr : (p * b) % 9 = 1 := by rw [Nat.mul_mod, hp9, hb]
  have hall : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 (p * b) := by
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hqP | hqB
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqP, hp9]
    · exact h q hq hqB
  rw [hx, show p * (2*b) = 2 * (p*b) by ring]
  exact (no_hit_nine (Nat.mul_pos hp.pos (by dsimp [b]; omega)) hr).mpr hall



/-- The remaining class with p congruent to 1 modulo 13. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    p % 7 = 1 → p % 13 = 1 →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (4 * p + 1) / 5 → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 9) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (9 * p + 1) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 14) / 15 → q % 14 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (14 * p + 1) / 15 → q % 14 = 1) →
    HasSierpinskiDecomposition p

/-- The analogous class with p not congruent to 1 modulo 13. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    p % 7 = 1 → p % 13 ≠ 1 →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (4 * p + 1) / 5 → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 9) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (9 * p + 1) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 14) / 15 → q % 14 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (14 * p + 1) / 15 → q % 14 = 1) →
    HasSierpinskiDecomposition p

theorem main : H1 → H2 →
    OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.H2 := by
  intro h1 h2 p hp h180 hgt hcom hq
  by_contra h
  have h7 := counterexample_mod_seven hp hgt h180 hq h
  have h180Eq : p ≡ 1 [MOD 180] := h180
  have h7Eq : p ≡ 1 [MOD 7] := h7
  have hr : p % 1260 = 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (180 : ℕ).Coprime 7)).mp ⟨h180Eq, h7Eq⟩
  let k := p / 1260
  have he : p = 1260 * k + 1 := by dsimp [k]; omega
  obtain ⟨_, b4, a9, b9, a14, b14⟩ := necessary_prime_residues (k := k) (he ▸ h)
  have r4 : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 4 ((4 * p + 1) / 5) := by rwa [show (4 * p + 1) / 5 = 1008*k+1 by omega]
  have f9 : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 ((p + 9) / 10) := by rwa [show (p + 9) / 10 = 126*k+1 by omega]
  have r9 : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 9 ((9 * p + 1) / 10) := by rwa [show (9*p+1)/10 = 1134*k+1 by omega]
  have f14 : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 14 ((p + 14) / 15) := by rwa [show (p+14)/15 = 84*k+1 by omega]
  have r14 : (fun (m a : ℕ) => ∀ q : ℕ, q.Prime → q ∣ a → q % m = 1) 14 ((14 * p + 1) / 15) := by rwa [show (14*p+1)/15 = 1176*k+1 by omega]
  have hsecond := legacy_no_second_hit hp h180 f9
  have hshift : ¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1 := by
    rintro ⟨a, d, ha, hd, hdv, hda⟩
    exact h (shifted_case hp.pos ha hd hdv hda)
  have hfactor := counterexample_mod_five_factors h180 h
  by_cases h13 : p % 13 = 1
  · exact h (h1 p hp h180 hgt hcom hq h7 h13 hsecond hshift hfactor r4 f9 r9 f14 r14)
  · exact h (h2 p hp h180 hgt hcom hq h7 h13 hsecond hshift hfactor r4 f9 r9 f14 r14)

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
