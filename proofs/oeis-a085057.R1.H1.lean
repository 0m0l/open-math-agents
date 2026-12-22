import OMAReductions.R_oeis_a085057_R1

/-!
Start with denominator {1, ..., n} and numerator {n+1, ..., 2n}. Their
quotient is C = choose (2n) n. For each pair of factors p in C, exchange a
denominator element x with the numerator element px, dividing the quotient
by p². Distinct odd parts prevent any two exchanges from reusing an element.
The remaining quotient is the squarefree part of C, also that of (2n)!.
-/

open Finset OMA.S_oeis_a085057

namespace FactorialPartition

/-- The largest integer whose square divides a positive integer. -/
def squareRootFactor (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)

theorem split_square {m : ℕ} (hm : m ≠ 0) :
    m = sqfreePart m * squareRootFactor m ^ 2 := by
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ p ∈ m.primeFactors,
        p ^ (m.factorization p % 2) * (p ^ (m.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow]; rfl

theorem square_invariance {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqfreePart (a * b ^ 2) = sqfreePart a := by
  have hb2 := pow_ne_zero 2 hb
  have hpar (p : ℕ) : (a * b ^ 2).factorization p % 2 = a.factorization p % 2 := by
    rw [Nat.factorization_mul ha hb2, Nat.factorization_pow]
    simp [Finsupp.add_apply, Finsupp.smul_apply, Nat.add_mod]
  unfold sqfreePart
  simp_rw [hpar]
  symm
  apply Finset.prod_subset
  · rw [Nat.primeFactors_mul ha hb2]
    exact Finset.subset_union_left
  · intro p hp hpa
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hd : ¬p ∣ a := fun h => hpa (Nat.mem_primeFactors.mpr ⟨hprime, h, ha⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Odd markers allocated to the prime two. Every nonunit marker has two prime factors. -/
def marker : ℕ → ℕ
  | 0 => 1
  | j + 1 => 15 * (2*j+1)

theorem marker_odd (j : ℕ) : Odd (marker j) := by
  cases j with
  | zero => exact ⟨0, rfl⟩
  | succ j => exact ⟨15*j+7, by simp [marker]; omega⟩

theorem marker_injective : Function.Injective marker := by
  intro j k h
  cases j <;> cases k <;> simp [marker] at * <;> omega

theorem marker_ne_prime_power {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (j : ℕ) :
    marker j ≠ p^t := by
  intro h
  cases j with
  | zero =>
    have hd := dvd_pow_self p ht.ne'
    rw [← h] at hd
    have := Nat.le_of_dvd (by decide : 0 < marker 0) hd
    have := hp.two_le
    simp [marker] at *
    omega
  | succ j =>
    have h3 : 3 ∣ marker (j+1) := ⟨5*(2*j+1), by simp [marker]; ring⟩
    have h5 : 5 ∣ marker (j+1) := ⟨3*(2*j+1), by simp [marker]; ring⟩
    rw [h] at h3 h5
    have p3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    have pr5 : Nat.Prime 5 := by decide
    have p5 := (Nat.prime_dvd_prime_iff_eq pr5 hp).mp (pr5.dvd_of_dvd_pow h5)
    omega

/-- Removing powers of two gives unique odd parts, both before and after a swap. -/
theorem odd_parts {r s : ℕ} (hr : Odd r) (hs : Odd s) (b c : ℕ)
    (h : 2^b*r = 2^c*s) : r = s := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => simpa using h
    | succ c =>
      simp only [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      exact False.elim (hr.not_two_dvd_nat ⟨_, h⟩)
  | succ b ih =>
    cases c with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      exact False.elim (hs.not_two_dvd_nat ⟨_, h.symm⟩)
    | succ c =>
      simp only [pow_succ', Nat.mul_assoc] at h
      exact ih c (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

/-- Odd prime slots use their own prime powers. The exponent offset is one at a
source and two at its destination. -/
def tag (p j offset : ℕ) : ℕ :=
  if p = 2 then marker j else p^(2*j + offset)

theorem tag_odd {p : ℕ} (hp : p.Prime) (j offset : ℕ) : Odd (tag p j offset) := by
  by_cases h : p = 2
  · simpa [tag, h] using marker_odd j
  · simpa [tag, h] using (hp.odd_of_ne_two h).pow (n := 2*j+offset)

theorem tag_injective {p q j k offset : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hoff : 0 < offset) (h : tag p j offset = tag q k offset) : p = q ∧ j = k := by
  by_cases p2 : p = 2 <;> by_cases q2 : q = 2
  · exact ⟨p2.trans q2.symm, marker_injective (by simpa [tag, p2, q2] using h)⟩
  · exact False.elim (marker_ne_prime_power hq (by omega : 0 < 2*k+offset) j
      (by simpa [tag, p2, q2] using h))
  · exact False.elim (marker_ne_prime_power hp (by omega : 0 < 2*j+offset) k
      (by simpa [tag, p2, q2] using h.symm))
  · simp only [tag, if_neg p2, if_neg q2] at h
    have hd := dvd_pow_self p (by omega : 2*j+offset ≠ 0)
    rw [h] at hd
    have pq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
    subst q
    have he := Nat.pow_right_injective hp.two_le h
    exact ⟨rfl, by omega⟩

/-- A positive number at most 2n has a dyadic multiple in (n,2n]. -/
theorem scale_into_interval (n a : ℕ) (ha : 0 < a) (hmax : a ≤ 2*n) :
    ∃ e : ℕ, n < 2^e*a ∧ 2^e*a ≤ 2*n := by
  induction d : 2*n-a using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases h : n < a
    · exact ⟨0, by simpa, by simpa⟩
    · have h2 : 2*a ≤ 2*n := by omega
      obtain ⟨e, he, hle⟩ := ih (2*n-2*a) (by omega) (2*a) (by omega) h2 rfl
      exact ⟨e+1, by simpa [pow_succ, Nat.mul_assoc] using he,
        by simpa [pow_succ, Nat.mul_assoc] using hle⟩

theorem slot_bound {n p j : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hj : j < ((2*n).choose n).factorization p / 2) : p^(2*j+2) ≤ 2*n :=
  (Nat.pow_le_pow_right hp.pos (by omega : 2*j+2 ≤ ((2*n).choose n).factorization p)).trans
    (Nat.pow_factorization_choose_le (by omega))

/-- The two small binary ranges are checked with factorial division, avoiding a
recursive evaluation of the binomial coefficient. -/
theorem binary_small_four {n : ℕ} (h : n < 15) : ¬2^4 ∣ (2*n).choose n := by
  have check : ∀ k : Fin 15, (2*k.val).factorial /
      (k.val.factorial * k.val.factorial) % 16 ≠ 0 := by decide +kernel
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2*n-n = n by omega,
    Nat.dvd_iff_mod_eq_zero]
  exact check ⟨n, h⟩

theorem binary_small_six {n : ℕ} (h : n < 45) : ¬2^6 ∣ (2*n).choose n := by
  have check : ∀ k : Fin 45, (2*k.val).factorial /
      (k.val.factorial * k.val.factorial) % 64 ≠ 0 := by decide +kernel
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2*n-n = n by omega,
    Nat.dvd_iff_mod_eq_zero]
  exact check ⟨n, h⟩

theorem marker_large (j : ℕ) : 2*marker (j+3) ≤ 2^(2*(j+3)+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1+3)+2 = (2*(j+3)+2)+2 by omega, pow_add]
    change 2*(15*(2*(j+3)+1)) ≤ 2^(2*(j+3)+2)*4
    change 2*(15*(2*(j+2)+1)) ≤ 2^(2*(j+3)+2) at ih
    omega

theorem marker_room {n j : ℕ} (hn : 0 < n)
    (hj : j < ((2*n).choose n).factorization 2 / 2) : 2 * marker j ≤ 2*n := by
  have hpos := Nat.choose_pos (by omega : n ≤ 2*n)
  match j with
  | 0 => change 2*1 ≤ 2*n; omega
  | 1 =>
    have hv : 2^4 ∣ (2*n).choose n :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    have h : 15 ≤ n := by
      by_contra! hh
      exact binary_small_four hh hv
    change 30 ≤ 2*n
    omega
  | 2 =>
    have hv : 2^6 ∣ (2*n).choose n :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    have h : 45 ≤ n := by
      by_contra! hh
      exact binary_small_six hh hv
    change 90 ≤ 2*n
    omega
  | j+3 => exact (marker_large j).trans (slot_bound hn Nat.prime_two hj)

theorem room {n p j : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hj : j < ((2*n).choose n).factorization p / 2) : p * tag p j 1 ≤ 2*n := by
  by_cases h : p = 2
  · subst p
    simpa [tag] using marker_room hn hj
  · simpa [tag, h, show 2*j+2 = (2*j+1)+1 by omega, pow_succ'] using slot_bound hn hp hj

theorem dest_formula (p j e : ℕ) :
    p*(2^e*tag p j 1) = 2^(e+(if p = 2 then 1 else 0))*tag p j 2 := by
  by_cases h : p = 2
  · subst p
    simp [tag, pow_succ]
    ring
  · simp [tag, h, show 2*j+2 = (2*j+1)+1 by omega, pow_succ]
    ring

abbrev Index := Σ _ : ℕ, ℕ

def slots (m : ℕ) : Finset Index :=
  m.primeFactors.sigma (fun p => range (m.factorization p / 2))

theorem slot_data {m : ℕ} (i : ↑(slots m)) :
    i.val.1.Prime ∧ i.val.2 < m.factorization i.val.1 / 2 := by
  obtain ⟨hp, hj⟩ := Finset.mem_sigma.mp i.property
  exact ⟨(Nat.mem_primeFactors.mp hp).1, Finset.mem_range.mp hj⟩

theorem slot_tag_injective {m offset : ℕ} (ho : 0 < offset) :
    Function.Injective (fun i : ↑(slots m) => tag i.val.1 i.val.2 offset) := by
  intro a b h
  obtain ⟨hp, hj⟩ := tag_injective (slot_data a).1 (slot_data b).1 ho h
  apply Subtype.ext
  rcases a with ⟨⟨p, j⟩, ha⟩
  rcases b with ⟨⟨q, k⟩, hb⟩
  change p = q at hp
  change j = k at hj
  subst q
  subst k
  rfl

theorem scaled_tag_injective {m offset : ℕ} (ho : 0 < offset) (e : ↑(slots m) → ℕ) :
    Function.Injective (fun i : ↑(slots m) => 2^(e i)*tag i.val.1 i.val.2 offset) := by
  intro a b hab
  apply slot_tag_injective ho
  exact odd_parts (tag_odd (slot_data a).1 _ _) (tag_odd (slot_data b).1 _ _) _ _ hab

theorem slot_product (m : ℕ) : (∏ i : ↑(slots m), i.val.1) = squareRootFactor m := by
  rw [Finset.prod_coe_sort (slots m) (fun i => i.1)]
  simp [slots, Finset.prod_sigma, squareRootFactor]

theorem interval_product (n : ℕ) : (∏ x ∈ Icc 1 n, x) = n.factorial := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext x; simp
  rw [h, Finset.prod_Ico_id_eq_factorial]

theorem initial_quotient (n : ℕ) :
    (∏ x ∈ Icc (n+1) (2*n), x) = (2*n).choose n * ∏ x ∈ Icc 1 n, x := by
  have hd : Disjoint (Icc (n+1) (2*n)) (Icc 1 n) := by
    rw [Finset.disjoint_left]
    intro x ha hb
    simp only [mem_Icc] at ha hb
    omega
  have he : Icc (n+1) (2*n) ∪ Icc 1 n = Icc 1 (2*n) := by
    ext x
    simp only [mem_union, mem_Icc]
    omega
  have hprod := Finset.prod_union (f := fun x : ℕ => x) hd
  rw [he, interval_product, interval_product] at hprod
  rw [interval_product]
  apply Nat.mul_right_cancel n.factorial_pos
  rw [← hprod]
  simpa [show 2*n-n = n by omega] using
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)).symm

/-- Exchange disjoint pairs across the two halves. Since the destination in
each pair is the source times its weight, exchanging all pairs removes the
square of the product of the weights from the initial quotient. -/
theorem exchange {ι : Type*} [Fintype ι] {n q P : ℕ} (s t w : ι → ℕ)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hsl : ∀ i, 1 ≤ s i ∧ s i ≤ n) (htu : ∀ i, n < t i ∧ t i ≤ 2*n)
    (hpair : ∀ i, t i = w i * s i) (hw : (∏ i, w i) = P) (hP : 0 < P)
    (hq : (2*n).choose n = q*P^2) : IsValue n q := by
  classical
  let L := Icc 1 n
  let U := Icc (n+1) (2*n)
  let S := univ.image s
  let T := univ.image t
  have hSL : S ⊆ L := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (hsl i)
  have hTU : T ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (htu i)
  have hdUS : Disjoint (U \ T) S := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_Icc.mp (mem_sdiff.mp hx).1).1
    have h2 := (mem_Icc.mp (hSL hy)).2
    omega
  have hdLT : Disjoint (L \ S) T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_Icc.mp (mem_sdiff.mp hx).1).2
    have h2 := (mem_Icc.mp (hTU hy)).1
    omega
  have hcomp : Icc 1 (2*n) \ ((U \ T) ∪ S) = (L \ S) ∪ T := by
    ext x
    have hsx : x ∈ S → 1 ≤ x ∧ x ≤ n := fun h => mem_Icc.mp (hSL h)
    have htx : x ∈ T → n+1 ≤ x ∧ x ≤ 2*n := fun h => mem_Icc.mp (hTU h)
    simp only [mem_sdiff, mem_union, L, U, mem_Icc]
    by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp_all <;> omega
  refine ⟨(U \ T) ∪ S, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hu | hs'
    · have h := mem_Icc.mp (mem_sdiff.mp hu).1
      exact mem_Icc.mpr ⟨by omega, h.2⟩
    · have h := mem_Icc.mp (hSL hs')
      exact mem_Icc.mpr ⟨h.1, by omega⟩
  · have hcard : S.card = T.card := by
      simp [S, T, card_image_of_injective _ hs, card_image_of_injective _ ht]
    have hu : U.card = n := by simp only [U, Nat.card_Icc]; omega
    have hle := Finset.card_le_card hTU
    rw [Finset.card_union_of_disjoint hdUS, Finset.card_sdiff_of_subset hTU, hu, hcard]
    omega
  · have sv : (∏ x ∈ S, x) = ∏ i, s i := Finset.prod_image hs.injOn
    have tv : (∏ x ∈ T, x) = ∏ i, t i := Finset.prod_image ht.injOn
    have ts : (∏ x ∈ T, x) = P * ∏ x ∈ S, x := by
      rw [sv, tv]
      simp_rw [hpair]
      rw [Finset.prod_mul_distrib, hw]
    have spos : 0 < ∏ x ∈ S, x :=
      Finset.prod_pos fun x hx => (mem_Icc.mp (hSL hx)).1
    have hL := Finset.prod_sdiff (f := fun x : ℕ => x) hSL
    have hU := Finset.prod_sdiff (f := fun x : ℕ => x) hTU
    have hquot : (∏ x ∈ U \ T, x) * P = (2*n).choose n * ∏ x ∈ L \ S, x := by
      apply Nat.mul_right_cancel spos
      calc
        _ = (∏ x ∈ U \ T, x) * ∏ x ∈ T, x := by rw [ts, mul_assoc]
        _ = ∏ x ∈ U, x := hU
        _ = (2*n).choose n * ∏ x ∈ L, x := initial_quotient n
        _ = _ := by rw [← hL, mul_assoc]
    have hrest : (∏ x ∈ U \ T, x) = q * (∏ x ∈ L \ S, x) * P := by
      apply Nat.mul_right_cancel hP
      rw [hquot, hq]
      ring
    rw [hcomp, Finset.prod_union hdLT, Finset.prod_union hdUS, hrest, ts]
    ring

theorem attain : OMA.R_oeis_a085057_R1.H1 := by
  classical
  intro n hn
  let C := (2*n).choose n
  let I := ↑(slots C)
  have hc : C ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2*n)).ne'
  have hf : (2*n).factorial = C * n.factorial^2 := by
    simpa [C, pow_two, mul_assoc, show 2*n-n = n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)).symm
  have hsf : sqfreePart (2*n).factorial = sqfreePart C := by
    rw [hf, square_invariance hc n.factorial_pos.ne']
  change IsValue n (sqfreePart (2*n).factorial)
  rw [hsf]
  have hchoose (i : I) : ∃ e : ℕ,
      n < 2^e*(i.val.1*tag i.val.1 i.val.2 1) ∧
      2^e*(i.val.1*tag i.val.1 i.val.2 1) ≤ 2*n := by
    obtain ⟨hp, hj⟩ := slot_data i
    have hodd := tag_odd hp i.val.2 1
    obtain ⟨k, hk⟩ := hodd
    have hm : 0 < tag i.val.1 i.val.2 1 := by omega
    exact scale_into_interval n _ (Nat.mul_pos hp.pos hm) (room hn hp hj)
  choose e he using hchoose
  let s (i : I) := 2^(e i)*tag i.val.1 i.val.2 1
  let t (i : I) := i.val.1 * s i
  let w (i : I) := i.val.1
  have hpairbounds (i : I) : n < t i ∧ t i ≤ 2*n := by
    simpa [t, s, Nat.mul_left_comm] using he i
  have hs : Function.Injective s := scaled_tag_injective (by decide : 0 < 1) e
  have ht : Function.Injective t := by
    intro a b hab
    change _ * (2^_ * tag _ _ 1) = _ * (2^_ * tag _ _ 1) at hab
    rw [dest_formula, dest_formula] at hab
    exact scaled_tag_injective (by decide : 0 < 2)
      (fun i : I => e i + (if i.val.1 = 2 then 1 else 0)) hab
  have hsl (i : I) : 1 ≤ s i ∧ s i ≤ n := by
    have hp := (slot_data i).1
    have hle := (hpairbounds i).2
    change i.val.1 * s i ≤ 2*n at hle
    have hl : 2*s i ≤ i.val.1*s i := Nat.mul_le_mul_right (s i) hp.two_le
    obtain ⟨k, hk⟩ := tag_odd hp i.val.2 1
    have hpos : 0 < tag i.val.1 i.val.2 1 := by omega
    exact ⟨Nat.mul_pos (pow_pos (by decide : 0 < 2) _) hpos, by omega⟩
  have hw : (∏ i : I, w i) = squareRootFactor C := slot_product C
  have hP : 0 < squareRootFactor C := by
    rw [← hw]
    exact Finset.prod_pos fun i _ => (slot_data i).1.pos
  exact exchange s t w hs ht hsl hpairbounds (fun _ => rfl) hw hP (split_square hc)

end FactorialPartition

theorem OMA.solution : OMA.R_oeis_a085057_R1.H1 := by
  exact FactorialPartition.attain
