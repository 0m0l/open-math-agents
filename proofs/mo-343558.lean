import OMAStatements.S_mo_343558
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic

namespace Milnor

def D (m a : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => Nat.gcd (m.choose (k + 1)) acc) a

def G (n : ℕ) := D (n + 1) n

def C (n i : ℕ) : ℤ := ↑((n + 1).choose i / G n)

lemma dvdD (d m a : ℕ) :
    d ∣ D m a ↔ ∀ i, 1 ≤ i → i ≤ a → d ∣ m.choose i := by
  induction a with
  | zero => simp [D]; omega
  | succ a ih =>
    change d ∣ Nat.gcd (m.choose (a + 1)) (D m a) ↔ _
    rw [Nat.dvd_gcd_iff, ih]
    constructor
    · rintro ⟨h, H⟩ i hi hi'
      by_cases e : i = a + 1
      · exact e.symm ▸ h
      · exact H i hi (by omega)
    · exact fun H => ⟨H _ (by omega) le_rfl, fun i h l => H i h (by omega)⟩

lemma gcd_eq (m : ℕ) :
    D m (m - 1) = (Finset.Icc 1 (m - 1)).gcd m.choose := by
  have h (d : ℕ) : d ∣ D m (m - 1) ↔ d ∣ (Finset.Icc 1 (m - 1)).gcd m.choose := by
    simp only [dvdD, Finset.dvd_gcd_iff, Finset.mem_Icc, and_imp]
  exact Nat.dvd_antisymm ((h _).mp dvd_rfl) ((h _).mpr dvd_rfl)

lemma gp {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) : G (p ^ t - 1) = p := by
  have h : IsPrimePow (p ^ t) := (isPrimePow_nat_iff _).mpr ⟨p, t, hp, ht, rfl⟩
  have hpos : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
  rw [G, Nat.sub_add_cancel hpos, gcd_eq, Choose.gcd_choose_eq_minFac_of_isPrimePow h,
    hp.pow_minFac (by omega)]

lemma gn {n : ℕ} (hn : 1 ≤ n) (h : ¬ ∃ p t : ℕ, p.Prime ∧ 1 ≤ t ∧ n + 1 = p ^ t) :
    G n = 1 := by
  have h' : ¬ IsPrimePow (n + 1) := by
    intro hh
    obtain ⟨p,t,hp,ht,e⟩ := (isPrimePow_nat_iff _).mp hh
    exact h ⟨p,t,hp,ht,e.symm⟩
  exact (gcd_eq (n + 1)).trans (Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) h')

lemma noSq {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    ¬ p ^ 2 ∣ (p ^ t).choose (p ^ (t - 1)) := by
  have l : p ^ (t - 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos l).ne',
    Nat.factorization_choose_prime_pow hp l (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_pow_self hp]
  omega

lemma gd {n i : ℕ} (hi : 1 ≤ i) (hl : i ≤ n) : G n ∣ (n + 1).choose i :=
  (dvdD _ _ _).mp (dvd_refl (D (n + 1) n)) i hi hl

lemma gne {n : ℕ} (hn : 1 ≤ n) : (G n : ℤ) ≠ 0 := by
  exact_mod_cast ne_zero_of_dvd_ne_zero (Nat.choose_pos (show 1 ≤ n + 1 by omega)).ne'
    (gd le_rfl hn)

lemma gc {n i : ℕ} (hi : 1 ≤ i) (hl : i ≤ n) :
    (G n : ℤ) * C n i = ↑((n + 1).choose i) := by
  unfold C
  exact_mod_cast Nat.mul_div_cancel' (gd hi hl)

lemma other {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)

lemma uniquePow {p q t s : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : 1 ≤ t)
    (_hs : 1 ≤ s) (h : p ^ t - 1 = q ^ s - 1) : p = q ∧ t = s := by
  have e : p ^ t = q ^ s := by
    have := Nat.one_le_pow t p hp.pos
    have := Nat.one_le_pow s q hq.pos
    omega
  have ep : p = q := by
    have d : p ∣ q ^ s := e ▸ dvd_pow_self p (by omega : t ≠ 0)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d)
  subst q
  exact ⟨rfl, (pow_right_strictMono₀ hp.one_lt).injective e⟩

def Coc (n : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → c i = c (n + 1 - i)) ∧
  (∀ i j k, 1 ≤ i → 1 ≤ j → 1 ≤ k → i + j + k = n + 1 →
    ((i + j).choose i : ℤ) * c (i + j) = ((j + k).choose j : ℤ) * c i)

lemma cocC {n : ℕ} (hn : 1 ≤ n) : Coc n (C n) := by
  constructor
  · intro i _ hl
    unfold C
    rw [Nat.choose_symm (show i ≤ n + 1 by omega)]
  · intro i j k hi hj hk e
    apply mul_left_cancel₀ (gne hn)
    rw [mul_left_comm, gc (by omega) (by omega), mul_left_comm (G n : ℤ), gc hi (by omega),
      mul_comm, mul_comm (((j+k).choose j) : ℤ)]
    have h := Nat.choose_mul (n := n+1) (show i ≤ i+j by omega)
    rw [show n + 1 - i = j + k by omega, Nat.add_sub_cancel_left] at h
    exact_mod_cast h

lemma scale {n : ℕ} {c : ℕ → ℤ} (hc : Coc n c) {i : ℕ} (hi : 1 ≤ i) (hl : i ≤ n) :
    ((n + 1 : ℕ) : ℤ) * c i = ((n + 1).choose i : ℤ) * c 1 := by
  by_cases e : i = 1
  · rw [e, Nat.choose_one_right]
  have h := hc.2 1 (i - 1) (n + 1 - i) le_rfl (by omega) (by omega) (by omega)
  rw [show 1 + (i - 1) = i by omega, Nat.choose_one_right,
    show i - 1 + (n + 1 - i) = n by omega] at h
  have b := Nat.add_one_mul_choose_eq n (i - 1)
  rw [Nat.sub_add_cancel hi] at b
  have b' : ((n + 1 : ℕ) : ℤ) * (n.choose (i - 1) : ℤ) =
      ((n+1).choose i : ℤ) * i := by exact_mod_cast b
  apply mul_left_cancel₀ (show (i : ℤ) ≠ 0 by omega)
  rw [mul_left_comm, h, ← mul_assoc, b']
  ring

lemma bezout {m a : ℕ} {x : ℤ} (h : ∀ i, 1 ≤ i → i ≤ a → (m : ℤ) ∣ (m.choose i : ℤ) * x) :
    (m : ℤ) ∣ (D m a : ℤ) * x := by
  induction a with
  | zero => simp [D]
  | succ a ih =>
    change (m : ℤ) ∣ (Nat.gcd (m.choose (a + 1)) (D m a) : ℤ) * x
    rw [Nat.gcd_eq_gcd_ab, add_mul, mul_right_comm _ _ x, mul_right_comm (D m a : ℤ) _ x]
    exact dvd_add (dvd_mul_of_dvd_left (h _ (by omega) le_rfl) _)
      (dvd_mul_of_dvd_left (ih fun i hi hl => h i hi (by omega)) _)

lemma generate {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℤ) (hc : Coc n c) :
    ∃ r : ℤ, (∀ i, 1 ≤ i → i ≤ n → c i = r * C n i) ∧
      ∀ r' : ℤ, (∀ i, 1 ≤ i → i ≤ n → c i = r' * C n i) → r' = r := by
  have d : ((n+1 : ℕ) : ℤ) ∣ (G n : ℤ) * c 1 :=
    bezout fun i hi hl => ⟨c i, (scale hc hi hl).symm⟩
  obtain ⟨r, hr⟩ := d
  have nz : ((n+1 : ℕ) : ℤ) ≠ 0 := by omega
  refine ⟨r, ?_, ?_⟩
  · intro i hi hl
    apply mul_left_cancel₀ nz
    rw [scale hc hi hl, ← gc hi hl, ← mul_assoc _ r, ← hr]
    ring
  · intro s hs
    apply mul_left_cancel₀ nz
    rw [← hr, hs 1 le_rfl hn, mul_left_comm, gc le_rfl hn, Nat.choose_one_right, mul_comm]

open Finset

abbrev R := ℤ × (ℕ → ℤ)
abbrev PS := ℕ → ℕ → R

def unitR : R := (1, fun _ => 0)

def mul (u v : R) : R := (u.1 * v.1, fun k => u.1 * v.2 k + v.1 * u.2 k)

def tot (n : ℕ) (f : ℕ → R) : R := Nat.rec (0 : R) (fun k acc => acc + f k) n

def unitPS (i j : ℕ) : R := if i = 0 ∧ j = 0 then unitR else 0

def conv (P Q : PS) (i j : ℕ) : R :=
  tot (i + 1) fun p => tot (j + 1) fun q => mul (P p q) (Q (i - p) (j - q))

def pw (P : PS) (m : ℕ) : PS := Nat.rec unitPS (fun _ acc => conv acc P) m

def comp (s : ℕ → R) (P : PS) (i j : ℕ) : R :=
  tot (i + j) fun k => mul (s (k + 1)) (pw P (k + 1) i j)

def basis (a : ℤ) (n : ℕ) : R := (0, fun k => if k = n then a else 0)

def coeff (a : ℤ) (m : ℕ) : R :=
  if m = 0 then 0 else if m = 1 then unitR else basis a (m - 1)

def axis (a : ℤ) (i j : ℕ) : R := if j = 0 then coeff a i else 0

def both (i j : ℕ) : R :=
  axis (-1) i j + (if i = 0 then coeff (-1) j else 0)

lemma sum_tot (n : ℕ) (f : ℕ → R) : tot n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma scalar_tot (n : ℕ) (f : ℕ → R) : (tot n f).1 = ∑ k ∈ range n, (f k).1 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma unit_mul (v : R) : mul unitR v = v := by
  ext <;> simp [mul, unitR]

lemma zero_mulR (v : R) : mul 0 v = 0 := by
  ext <;> simp [mul]

lemma pw_one (P : PS) (i j : ℕ) : pw P 1 i j = P i j := by
  change conv unitPS P i j = _
  simp only [conv, sum_tot]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos i)),
      sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
  · simp [unitPS, unit_mul]
  · intro q _ hq
    simp [unitPS, hq, zero_mulR]
  · intro p _ hp
    simp [unitPS, hp, zero_mulR]

lemma delta (f : ℕ → ℤ) (i a : ℕ) :
    (∑ p ∈ range (i+1), if i-p = a then f p else 0) =
      if a ≤ i then f (i-a) else 0 := by
  by_cases h : a ≤ i
  · rw [if_pos h, sum_eq_single_of_mem (i-a) (mem_range.mpr (by omega)), if_pos (by omega)]
    intro p hp hne
    rw [mem_range] at hp
    exact if_neg (by omega)
  · rw [if_neg h]
    exact sum_eq_zero fun p _ => if_neg (by omega)

lemma pick (f : ℕ → ℕ → ℤ) (i j a b : ℕ) (u : ℤ) :
    (∑ p ∈ range (i+1), ∑ q ∈ range (j+1),
      f p q * (if i-p = a ∧ j-q = b then u else 0)) =
    if a ≤ i ∧ b ≤ j then f (i-a) (j-b) * u else 0 := by
  simp only [mul_ite, mul_zero, ite_and]
  by_cases h : b ≤ j
  · have aux (p : ℕ) :
        (∑ q ∈ range (j+1), if i-p = a then (if j-q = b then f p q * u else 0) else 0) =
          if i-p = a then f p (j-b) * u else 0 := by
      by_cases e : i-p = a
      · simp only [if_pos e, delta, if_pos h]
      · simp [e]
    simp only [aux, delta, if_pos h]
  · have hh (q : ℕ) : j-q ≠ b := by omega
    simp [hh, h]

def LinearPart (P : PS) (b : ℤ) : Prop :=
  ∀ i j, (P i j).1 = (if i = 1 ∧ j = 0 then 1 else 0) +
    (if i = 0 ∧ j = 1 then b else 0)

lemma step {P : PS} {b : ℤ} (h : LinearPart P b) (m i j : ℕ) :
    (pw P (m+1) i j).1 =
      (if 1 ≤ i then (pw P m (i-1) j).1 else 0) +
      (if 1 ≤ j then (pw P m i (j-1)).1 * b else 0) := by
  change (conv (pw P m) P i j).1 = _
  unfold LinearPart at h
  simp only [conv, scalar_tot, mul, h, mul_add, sum_add_distrib]
  rw [pick (fun p q => (pw P m p q).1), pick (fun p q => (pw P m p q).1)]
  simp

lemma scalar_pw {P : PS} {b : ℤ} (h : LinearPart P b) (m i j : ℕ) :
    (pw P m i j).1 = if i + j = m then (m.choose i : ℤ) * b ^ j else 0 := by
  induction m generalizing i j with
  | zero =>
    change (unitPS i j).1 = _
    by_cases e : i = 0 ∧ j = 0
    · simp [unitPS, unitR, e.1, e.2]
    · simp [unitPS, e]
  | succ m ih =>
    rw [step h, ih, ih]
    by_cases e : i + j = m + 1
    · rw [if_pos e]
      cases i with
      | zero =>
        obtain rfl : j = m + 1 := by omega
        simp [pow_succ]
      | succ i =>
        cases j with
        | zero =>
          obtain rfl : i = m := by omega
          simp
        | succ j =>
          simp [show i + (j + 1) = m by omega, show i + 1 + j = m by omega,
            Nat.choose_succ_succ, pow_succ]
          ring
    · rw [if_neg e]
      split_ifs <;> omega

lemma fst_coeff (a : ℤ) (i : ℕ) : (coeff a i).1 = if i = 1 then 1 else 0 := by
  unfold coeff
  split_ifs <;> simp_all [unitR, basis]

lemma lin_axis (a : ℤ) : LinearPart (axis a) 0 := by
  intro i j
  by_cases e : j = 0 <;> simp [axis, e, fst_coeff]

lemma lin_both : LinearPart both 1 := by
  intro i j
  by_cases e : i = 0 <;> by_cases d : j = 0 <;> simp [both, axis, e, d, fst_coeff]

lemma basis_mul (a : ℤ) (n : ℕ) (v : R) :
    mul (basis a n) v = basis (v.1 * a) n := by
  ext <;> simp [mul, basis, mul_ite]

lemma basis_zero (n : ℕ) : basis 0 n = 0 := by
  ext <;> simp [basis]

lemma comp_large {P : PS} {b : ℤ} (h : LinearPart P b) (a : ℤ) {i j n : ℕ}
    (hn : 1 ≤ n) (e : i + j = n + 1) :
    comp (coeff a) P i j = basis (((n+1).choose i : ℤ) * b ^ j * a) n + P i j := by
  unfold comp
  rw [sum_tot, e, sum_range_succ]
  have first : (∑ k ∈ range n, mul (coeff a (k+1)) (pw P (k+1) i j)) = P i j := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · rw [pw_one]
      exact unit_mul _
    · intro k hk hk0
      have ne : i + j ≠ k+1 := by rw [mem_range] at hk; omega
      rw [show coeff a (k+1) = basis a k by simp [coeff, hk0],
        basis_mul, scalar_pw h, if_neg ne, zero_mul, basis_zero]
  rw [first, show coeff a (n+1) = basis a n by simp [coeff, show n ≠ 0 by omega],
    basis_mul, scalar_pw h, if_pos e, add_comm]

lemma inverse (a : ℤ) (i j : ℕ) :
    comp (coeff a) (axis (-a)) i j = if i = 1 ∧ j = 0 then unitR else 0 := by
  by_cases e : i + j ≤ 1
  · rcases Nat.eq_zero_or_pos (i+j) with h | h
    · simp [comp, h, tot, show i ≠ 1 by omega]
    · have h1 : i+j = 1 := by omega
      unfold comp
      rw [sum_tot, h1, sum_range_one, pw_one, show coeff a (0+1) = unitR by rfl, unit_mul]
      by_cases hj : j = 0
      · simp [axis, hj, show i = 1 by omega, coeff]
      · simp [axis, hj]
  · have ne : ¬ (i = 1 ∧ j = 0) := by omega
    rw [if_neg ne, comp_large (lin_axis (-a)) a (n := i+j-1) (by omega) (by omega)]
    by_cases hj : j = 0
    · subst j
      have hi : i ≠ 0 := by omega
      have hi' : i ≠ 1 := by omega
      ext k <;> simp [axis, coeff, hi, hi', Nat.sub_add_cancel (show 1 ≤ i by omega), basis]
      split <;> simp
    · simp [axis, hj, zero_pow hj, basis_zero]

lemma mixed {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) (hl : i ≤ n) :
    comp (coeff 1) both i (n+1-i) = basis ((G n : ℤ) * C n i) n := by
  rw [gc hi hl, comp_large lin_both 1 hn (by omega)]
  simp [both, axis, show n+1-i ≠ 0 by omega, show i ≠ 0 by omega]

lemma primeRow {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    G (p ^ t - 1) = p ∧
    (∀ i, 1 ≤ i → i ≤ p ^ t - 1 → p ∣ (p ^ t).choose i) ∧
    ¬ p ^ 2 ∣ (p ^ t).choose (p ^ (t - 1)) ∧
    ∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ (p ^ t).choose 1 := by
  refine ⟨gp hp ht, ?_, noSq hp ht, ?_⟩
  · intro i hi hl
    have d := gd hi hl
    rw [gp hp ht, Nat.sub_add_cancel (Nat.one_le_pow t p hp.pos)] at d
    exact d
  · intro q hq hne
    rw [Nat.choose_one_right]
    exact fun h => other hq hp hne (hq.dvd_of_dvd_pow h)

lemma criterion {n : ℕ} (r : ℤ) (hn : 1 ≤ n) :
    (r = 1 ∨ r = -1) ↔ (r * (G n : ℤ) = ↑(G n) ∨ r * (G n : ℤ) = -↑(G n)) := by
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · left
      apply mul_right_cancel₀ (gne hn)
      rwa [one_mul]
    · right
      apply mul_right_cancel₀ (gne hn)
      rwa [neg_one_mul]

lemma primeH {p t : ℕ} {r : ℤ} (hp : p.Prime) (ht : 1 ≤ t) (hr : r = 1 ∨ r = -1) :
    (p : ℤ) ∣ r * (G (p^t-1) : ℤ) ∧
    ¬ (↑(p^2 : ℕ) : ℤ) ∣ r * (G (p^t-1) : ℤ) ∧
    ∀ q : ℕ, q.Prime → q ≠ p → ¬ (q : ℤ) ∣ r * (G (p^t-1) : ℤ) := by
  rw [gp hp ht]
  have h (d : ℕ) : (d : ℤ) ∣ r * (p : ℤ) ↔ d ∣ p := by
    rcases hr with rfl | rfl <;> simp <;> norm_cast
  rw [h, h]
  refine ⟨dvd_rfl, ?_, fun q hq he => mt (h q).mp (other hq hp he)⟩
  intro hd
  have l := Nat.le_of_dvd hp.pos hd
  have := hp.one_lt
  nlinarith

lemma nonprimeH {n : ℕ} {r : ℤ} (hn : 1 ≤ n)
    (h : ¬ ∃ p t : ℕ, p.Prime ∧ 1 ≤ t ∧ n+1 = p^t) (hr : r = 1 ∨ r = -1) :
    (r * (G n : ℤ) = 1 ∨ r * (G n : ℤ) = -1) ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ r * (G n : ℤ) := by
  rw [gn hn h, Nat.cast_one, mul_one]
  refine ⟨hr, fun p hp => ?_⟩
  have h1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  rcases hr with rfl | rfl <;> simp [h1]

end Milnor

open Milnor

theorem OMA.solution : type_of% @OMA.S_mo_343558.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ hp hq ht hs h => uniquePow hp hq ht hs h
  · exact fun _ _ hp ht => primeRow hp ht
  · exact fun _ hn h => gn hn h
  · exact fun _ hn => ⟨fun _ hi hl => gc hi hl, cocC hn, generate hn⟩
  · exact inverse 1
  · exact inverse (-1)
  · exact fun _ _ hn hi hl => mixed hn hi hl
  · exact fun _ r hn => criterion r hn
  · exact fun _ _ _ hp ht hr => primeH hp ht hr
  · exact fun _ _ hn h hr => nonprimeH hn h hr
