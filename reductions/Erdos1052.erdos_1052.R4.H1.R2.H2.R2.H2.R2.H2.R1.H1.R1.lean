import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-! # Counting the square components through the negative Pell equation

-- Credit: @JinhyeokYun

For b odd primes of odd exponent and s split primes receiving at least
one square component, this file proves omega(n) <= 1+3b+2(2^s-1).
The first-coordinate contraction is related to the method of @Aryan-Poonacha
in PR 58763 and the common-divisor proof of @UlteriorAI. We track all four
cross-gcds at once. This handles the exceptional Pell coefficient 2 and
lets us count square components even when their shifts have unboundedly
many ordinary receivers. Compare the matching estimate in the reduction
Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H3.R1.
-/

namespace PellOddSplitR4Count1052

private theorem transfer {x a : ℕ} {X : ℤ} (h : (a : ℤ) ∣ X - x) :
    X.natAbs.Coprime a ↔ x.Coprime a := by
  have coincide {p : ℕ} (hp : p ∣ a) : p ∣ X.natAbs ↔ p ∣ x := by
    have d := (Int.natCast_dvd_natCast.mpr hp).trans h
    rw [← Int.natCast_dvd, ← Int.natCast_dvd_natCast]
    exact ⟨fun z => by simpa using dvd_sub z d, fun z => by simpa using dvd_add d z⟩
  constructor
  · intro h'
    exact Nat.eq_one_of_dvd_coprimes h'
      ((coincide (Nat.gcd_dvd_right x a)).mpr (Nat.gcd_dvd_left x a)) (Nat.gcd_dvd_right x a)
  · intro h'
    exact Nat.eq_one_of_dvd_coprimes h'
      ((coincide (Nat.gcd_dvd_right X.natAbs a)).mp (Nat.gcd_dvd_left X.natAbs a))
      (Nat.gcd_dvd_right X.natAbs a)

private theorem step {d x y a b : ℕ} (hd : 1 < d) (hax : a < x)
    (ha : a^2 + 1 = d * b^2) (hx : x^2 + 1 = d * y^2) :
    ∃ X Y : ℕ, X < x ∧ X^2 + 1 = d * Y^2 ∧
      (X.Coprime a ↔ x.Coprime a) ∧ (X.Coprime b ↔ x.Coprime b) ∧
      (Y.Coprime a ↔ y.Coprime a) ∧ (Y.Coprime b ↔ y.Coprime b) := by
  have hb : 0 < b := by by_contra! h; simp [show b = 0 by omega] at ha
  have aa : 0 < a := by
    have : d ≤ d * b^2 := Nat.le_mul_of_pos_right _ (by positivity)
    by_contra! h
    rw [show a = 0 by omega] at ha
    norm_num at ha
    omega
  have h1 : (d : ℤ)*b^2 = (a : ℤ)^2 + 1 := by exact_mod_cast ha.symm
  have h2 : (d : ℤ)*y^2 = (x : ℤ)^2 + 1 := by exact_mod_cast hx.symm
  let t : ℤ := (d : ℤ)*b*y - (a : ℤ)*x
  let X : ℤ := x - 2*a*t
  let Y : ℤ := 2*b*t - y
  have pos : 0 < t := by
    apply sub_pos.mpr
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have h3 : ((d : ℤ)*b*y)^2 = ((a : ℤ)^2+1)*((x : ℤ)^2+1) := by
      rw [← h1, ← h2]; ring
    nlinarith only [h3, sq_nonneg (a : ℤ), sq_nonneg (x : ℤ)]
  have diff : (a : ℤ)*y < (b : ℤ)*x := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply (mul_lt_mul_iff_right₀ (show 0 < (d : ℤ) by positivity)).mp
    have h3 : (d : ℤ)*((b : ℤ)*x)^2 - (d : ℤ)*((a : ℤ)*y)^2 =
        (x : ℤ)^2 - (a : ℤ)^2 := by
      linear_combination (x : ℤ)^2 * h1 - (a : ℤ)^2 * h2
    have al : (a : ℤ) < x := by exact_mod_cast hax
    nlinarith only [al, (show 0 ≤ (a : ℤ) by positivity), h3]
  have xplus : X + x = 2*(d : ℤ)*b*((b : ℤ)*x-(a : ℤ)*y) := by
    dsimp [X, t]; linear_combination -2*(x : ℤ)*h1
  have yminus : Y - y = 2*(a : ℤ)*((a : ℤ)*y-(b : ℤ)*x) := by
    dsimp [Y, t]; linear_combination 2*(y : ℤ)*h1
  have sz : |X| < (x : ℤ) := by
    have l : 0 < X + x := xplus ▸ mul_pos (by positivity) (sub_pos.mpr diff)
    have r : 0 < 2*(a : ℤ)*t := by positivity
    apply abs_lt.mpr
    dsimp [X] at *
    omega
  have z : X^2 + 1 = (d : ℤ) * Y^2 := by
    have e : X^2 - (d : ℤ)*Y^2 =
        (x : ℤ)^2 - (d : ℤ)*y^2 + 4*t^2*((a : ℤ)^2+1-(d : ℤ)*b^2) := by
      dsimp [X, Y, t]; ring
    rw [h1, sub_self, mul_zero, add_zero] at e
    linarith
  refine ⟨X.natAbs, Y.natAbs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (X.natAbs : ℤ) < x by simpa using sz)
  · have z' : (X.natAbs : ℤ)^2 + 1 = (d : ℤ) * (Y.natAbs : ℤ)^2 := by simpa
    exact_mod_cast z'
  · exact transfer ⟨-2*t, by dsimp [X]; ring⟩
  · have h : (b : ℤ) ∣ -X - x :=
      ⟨-2*(d : ℤ)*((b : ℤ)*x-(a : ℤ)*y), by linear_combination -xplus⟩
    simpa using transfer h
  · exact transfer ⟨2*((a : ℤ)*y-(b : ℤ)*x), by linear_combination yminus⟩
  · have h : (b : ℤ) ∣ -Y - y := ⟨-2*t, by dsimp [Y]; ring⟩
    simpa using transfer h

theorem separation {d x y a b : ℕ} (hd : 1 < d)
    (ha : a^2 + 1 = d * b^2) (hx : x^2 + 1 = d * y^2)
    (co : x.Coprime a) :
    d = 2 ∧ y.Coprime b ∧ x.Coprime b ∧ y.Coprime a := by
  induction m : x + a using Nat.strong_induction_on generalizing x y a b with
  | h m ih =>
    rcases lt_trichotomy a x with h | h | h
    · obtain ⟨X, Y, hX, he, cc, xb, ya, yb⟩ := step hd h ha hx
      obtain ⟨dd, g, u, v⟩ := ih (X+a) (by omega) ha he (cc.mpr co) rfl
      exact ⟨dd, yb.mp g, xb.mp u, ya.mp v⟩
    · subst a
      have h1 : x = 1 := Nat.eq_one_of_dvd_coprimes co dvd_rfl dvd_rfl
      subst x
      norm_num at ha hx
      have hy : 0 < y := by by_contra! h; simp [show y = 0 by omega] at hx
      have hb : 0 < b := by by_contra! h; simp [show b = 0 by omega] at ha
      have dl := Nat.le_mul_of_pos_right d (show 0 < b^2 by positivity)
      have bl := Nat.le_mul_of_pos_left (b^2) (show 0 < d by omega)
      have be : b = 1 := by nlinarith
      simp [be, show d = 2 by omega]
    · obtain ⟨A, B, hA, he, cc, ay, bx, by'⟩ := step hd h hx ha
      obtain ⟨dd, g, u, v⟩ := ih (x+A) (by omega) he hx (cc.mpr co.symm).symm rfl
      exact ⟨dd, (by'.mp g.symm).symm, (bx.mp u.symm).symm, (ay.mp v.symm).symm⟩

end PellOddSplitR4Count1052

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1_H1_R1

open Finset PellOddSplitR4Count1052 OMA.R_Erdos1052_erdos_1052_R4

/-- Count only odd primes which have odd exponent, including one. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ((n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p))).card ≤ b

/-- Count only odd primes occurring in two different shifted components,
with at least one shift coming from an odd square component. -/
def H2 : Prop :=
  ∃ s : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ((n.primeFactors.erase 2).filter (fun r =>
      2 ≤ (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card ∧
      ∃ p ∈ n.primeFactors.erase 2, Even (n.factorization p) ∧
        r ∣ 1 + p ^ n.factorization p)).card ≤ s

theorem combine {k b s B S : ℕ} (h : k ≤ 1 + 3*b + 2*(2^s-1))
    (hb : b ≤ B) (hs : s ≤ S) : k ≤ 1 + 3*B + 2*(2^S-1) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  omega

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1.H1 := by
  let half (x : ℕ) := (x^2 + 1) / 2
  let kernel (x : ℕ) := (half x).primeFactors.filter (fun r => Odd ((half x).factorization r))
  let root (x : ℕ) := ∏ r ∈ (half x).primeFactors, r ^ ((half x).factorization r / 2)
  let coeff (x : ℕ) := 2 * ∏ r ∈ kernel x, r

  have odd_half {x : ℕ} (h : Odd x) : Odd (half x) ∧ x^2 + 1 = 2 * half x := by
    obtain ⟨k, rfl⟩ := h
    have e : (2*k+1)^2 + 1 = 2*(2*(k^2+k)+1) := by ring
    unfold half
    rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨⟨_, rfl⟩, rfl⟩

  have pell {x : ℕ} (h : Odd x) : x^2+1 = coeff x * (root x)^2 := by
    have ha := (odd_half h).1
    have hz : half x ≠ 0 := by rintro e; rw [e] at ha; simp at ha
    unfold coeff kernel root
    rw [(odd_half h).2, mul_assoc, prod_filter, ← prod_pow, ← prod_mul_distrib]
    congr 1
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hz]
    apply prod_congr rfl
    intro p _
    dsimp
    rw [← pow_mul]
    split_ifs with ho
    · rw [← pow_succ']
      congr 1
      rw [Nat.odd_iff] at ho
      omega
    · rw [one_mul]
      congr 1
      rw [Nat.odd_iff] at ho
      omega

  have coeff_lt (x : ℕ) : 1 < coeff x := by
    have hp : 0 < ∏ r ∈ kernel x, r :=
      prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
    unfold coeff
    omega

  have empty_of_two {x : ℕ} (h : coeff x = 2) : kernel x = ∅ := by
    by_contra! ne
    obtain ⟨r, hr⟩ := ne
    have dv : r ∣ ∏ p ∈ kernel x, p := dvd_prod_of_mem _ hr
    have he : (∏ p ∈ kernel x, p) = 1 := by unfold coeff at h; omega
    rw [he] at dv
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).ne_one (Nat.eq_one_of_dvd_one dv)

  have compare {x y : ℕ} (hx : Odd x) (hy : Odd y) (co : x.Coprime y)
      (hk : kernel x = kernel y) :
      kernel x = ∅ ∧ (root x).Coprime (root y) ∧ (root x).Coprime y := by
    have ec : coeff x = coeff y := by simp [coeff, hk]
    have py := pell hy
    rw [← ec] at py
    obtain ⟨two, a, _, b⟩ := separation (coeff_lt x) py (pell hx) co
    exact ⟨empty_of_two two, a, b⟩

  have root_prime {x : ℕ} (hx : Odd x) (lt : 1 < x) (hk : kernel x = ∅) :
      ∃ r : ℕ, r.Prime ∧ r ∣ root x ∧ r ∣ half x := by
    have he : x^2+1 = 2 * (root x)^2 := by simpa [coeff, hk] using pell hx
    have hn : root x ≠ 1 := by intro h; rw [h] at he; nlinarith
    obtain ⟨r, hp, hr⟩ := Nat.exists_prime_and_dvd hn
    have hh : half x = (root x)^2 := by have := (odd_half hx).2; omega
    exact ⟨r, hp, hr, hh.symm ▸ dvd_pow hr (by decide : 2 ≠ 0)⟩

  have count (A B C : Finset ℕ) (x : ℕ → ℕ)
      (data : ∀ p ∈ A, Odd (x p) ∧ 1 < x p ∧ p ∣ x p)
      (distinct : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (x p).Coprime (x q))
      (support : ∀ p ∈ A, ∀ r : ℕ, r.Prime → r ∣ half (x p) → r ∈ A ∨ r ∈ B ∨ r ∈ C)
      (oddOutside : ∀ p ∈ A, ∀ r ∈ kernel (x p), r ∉ C → r ∈ B ∧ r ∉ A)
      (single : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ r : ℕ, r.Prime →
        r ∣ half (x p) → r ∣ half (x q) → r ∈ C) :
      A.card ≤ 2 * B.card + 2 * (2^C.card - 1) + (C \ (A ∪ B)).card := by
    classical
    let U := A.filter (fun p => kernel (x p) = ∅)
    let G := A.filter (fun p => kernel (x p) ≠ ∅ ∧ kernel (x p) ⊆ C)
    let T := A \ G
    have hs : G ⊆ A := filter_subset _ _
    have hu : U ⊆ A := filter_subset _ _
    have hgood : G.card ≤ 2^C.card - 1 := by
      have bound : G.card ≤ (C.powerset.erase ∅).card := by
        apply card_le_card_of_injOn (fun p => kernel (x p))
        · intro p hp
          exact mem_erase.mpr ⟨(mem_filter.mp hp).2.1, mem_powerset.mpr (mem_filter.mp hp).2.2⟩
        intro p hp q hq he
        by_contra ne
        exact (mem_filter.mp hp).2.1
          (compare (data p (hs hp)).1 (data q (hs hq)).1
            (distinct p (hs hp) q (hs hq) ne) he).1
      simpa [card_erase_of_mem (mem_powerset.mpr (empty_subset C))] using bound
    have row (p : ℕ) (hp : p ∈ T) : ∃ r : ℕ, r.Prime ∧ r ∣ half (x p) ∧
        ((p ∈ U ∧ r ∣ root (x p)) ∨ (r ∈ B ∧ r ∉ A ∧ r ∉ C)) := by
      obtain ⟨pa, ng⟩ := mem_sdiff.mp hp
      by_cases hk : kernel (x p) = ∅
      · obtain ⟨r, hr, hd, he⟩ := root_prime (data p pa).1 (data p pa).2.1 hk
        exact ⟨r, hr, he, Or.inl ⟨mem_filter.mpr ⟨pa, hk⟩, hd⟩⟩
      have miss : ¬ kernel (x p) ⊆ C := fun h => ng (mem_filter.mpr ⟨pa, hk, h⟩)
      obtain ⟨r, hr, nc⟩ := not_subset.mp miss
      obtain ⟨rb, na⟩ := oddOutside p pa r hr nc
      obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hr).1
      exact ⟨r, pr, dv, Or.inr ⟨rb, na, nc⟩⟩
    choose! f pf dv status using row
    have inj : Set.InjOn f (T : Set ℕ) := by
      intro p hp q hq eq
      by_contra ne
      have pa := (mem_sdiff.mp hp).1
      have qa := (mem_sdiff.mp hq).1
      have split := single p pa q qa ne (f p) (pf p hp) (dv p hp) (eq.symm ▸ dv q hq)
      obtain ⟨pu, pd⟩ := (status p hp).resolve_right fun e => e.2.2 split
      obtain ⟨qu, qd⟩ := (status q hq).resolve_right fun e => e.2.2 (eq ▸ split)
      have he := (mem_filter.mp pu).2.trans (mem_filter.mp qu).2.symm
      have co := (compare (data p pa).1 (data q qa).1 (distinct p pa q qa ne) he).2.1
      exact (pf p hp).ne_one (Nat.eq_one_of_dvd_coprimes co pd (eq.symm ▸ qd))
    have targets : T.card ≤ ((A \ U) ∪ (B ∪ (C \ (A ∪ B)))).card := by
      apply card_le_card_of_injOn f _ inj
      intro p hp
      have pa := (mem_sdiff.mp hp).1
      rcases status p hp with ⟨pu, pd⟩ | ⟨fb, _⟩
      · by_cases fa : f p ∈ A
        · apply mem_union_left
          refine mem_sdiff.mpr ⟨fa, ?_⟩
          intro fu
          have eq := (mem_filter.mp pu).2.trans (mem_filter.mp fu).2.symm
          have co : (x p).Coprime (x (f p)) := by
            apply distinct p pa _ fa
            intro h
            have fp := pf p hp
            have bad : f p ∣ (x p)^2 + 1 := by
              rw [(odd_half (data p pa).1).2]
              exact dvd_mul_of_dvd_right (dv p hp) 2
            have dd : f p ∣ x p := by simpa only [← h] using (data p pa).2.2
            have one := (Nat.dvd_add_right (dvd_pow dd (by decide : 2 ≠ 0))).mp bad
            exact fp.ne_one (Nat.eq_one_of_dvd_one one)
          have cr := (compare (data p pa).1 (data _ fa).1 co eq).2.2
          exact (pf p hp).ne_one (Nat.eq_one_of_dvd_coprimes cr pd (data _ fa).2.2)
        · rcases support p pa _ (pf p hp) (dv p hp) with bad | fb | fc
          · exact (fa bad).elim
          · exact mem_union_right _ (mem_union_left _ fb)
          · by_cases fb : f p ∈ B
            · exact mem_union_right _ (mem_union_left _ fb)
            · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨fc,
                fun e => (mem_union.mp e).elim fa fb⟩))
      · exact mem_union_right _ (mem_union_left _ fb)
    have small : (T \ U).card ≤ B.card := by
      apply card_le_card_of_injOn f _ (inj.mono (show (↑(T \ U) : Set ℕ) ⊆ ↑T from
        fun _ h => (mem_sdiff.mp h).1))
      intro p hp
      obtain ⟨pt, nu⟩ := mem_sdiff.mp hp
      exact ((status p pt).resolve_left (fun z => nu z.1)).1
    have tr := targets.trans (card_union_le _ _)
    have br := card_union_le B (C \ (A ∪ B))
    have ug : U ⊆ T := by
      intro p hp
      exact mem_sdiff.mpr ⟨hu hp, fun h => (mem_filter.mp h).2.1 (mem_filter.mp hp).2⟩
    rw [card_sdiff_of_subset ug] at small
    rw [card_sdiff_of_subset hu] at tr
    have tc : T.card = A.card - G.card := card_sdiff_of_subset hs
    have := card_le_card hu
    omega

  let block (n p : ℕ) := p ^ n.factorization p
  let coord (n p : ℕ) := p ^ (n.factorization p / 2)
  let small (n Y : ℕ) := (n.primeFactors.erase 2).filter (fun p => block n p ≤ Y)
  let squares (n Y : ℕ) := (small n Y).filter (fun p => Even (n.factorization p))
  let odds (n Y : ℕ) := (small n Y).filter (fun p => Odd (n.factorization p))
  let sources (n r : ℕ) := n.primeFactors.filter (fun p => r ∣ 1 + block n p)
  let split (n Y : ℕ) :=
    (n.primeFactors.erase 2).filter (fun r => r ≤ Y ∧ 2 ≤ (sources n r).card ∧
      ∃ p ∈ squares n Y, p ∈ sources n r)

  have part (n Y : ℕ) : squares n Y ∪ odds n Y = small n Y := by
    ext p
    simp only [squares, odds, mem_union, mem_filter, ← and_or_left]
    simp [Nat.even_or_odd]

  have card_part (n Y : ℕ) : (small n Y).card = (squares n Y).card + (odds n Y).card := by
    rw [← part, card_union_of_disjoint]
    exact disjoint_left.mpr fun p hp hq => (Nat.not_even_iff_odd.mpr (mem_filter.mp hq).2)
      (mem_filter.mp hp).2

  have info {n Y p : ℕ} (h : p ∈ squares n Y) :
      p ∈ n.primeFactors ∧ Odd (coord n p) ∧ 1 < coord n p ∧ p ∣ coord n p ∧
      block n p = (coord n p)^2 ∧ half (coord n p) ≤ Y := by
    obtain ⟨ha, he⟩ := mem_filter.mp h
    obtain ⟨hb, hy⟩ := mem_filter.mp ha
    obtain ⟨hne, hm⟩ := mem_erase.mp hb
    obtain ⟨pr, dv, nn⟩ := Nat.mem_primeFactors.mp hm
    have ep := pr.factorization_pos_of_dvd nn dv
    have eq : block n p = (coord n p)^2 := by
      unfold block coord
      rw [← pow_mul]
      congr 1
      rw [Nat.even_iff] at he
      omega
    have hd : p ∣ coord n p := by
      rw [Nat.even_iff] at he
      exact dvd_pow_self p (by omega : n.factorization p / 2 ≠ 0)
    have ho : Odd (coord n p) := (pr.odd_of_ne_two hne).pow
    have lb : 1 < coord n p := pr.one_lt.trans_le (Nat.le_of_dvd (by
      unfold coord; exact pow_pos pr.pos _) hd)
    have hh := (odd_half ho).2
    refine ⟨hm, ho, lb, hd, eq, ?_⟩
    rw [eq] at hy
    omega

  have supply {n Y p r : ℕ}
      (hn : 0 < n) (bal : (∏ p ∈ n.primeFactors, (1 + block n p)) = 2 * n)
      (hp : p ∈ squares n Y) (hr : r.Prime) (dv : r ∣ half (coord n p)) :
      p ∈ sources n r ∧
      (r ∈ split n Y ∨ (r ∈ small n Y ∧ n.factorization r = (half (coord n p)).factorization r
        ∧ (sources n r).card ≤ 1)) := by
    obtain ⟨pm, ho, _, _, eq, hY⟩ := info hp
    obtain ⟨odd, hh⟩ := odd_half ho
    have ne : r ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat dv
    have h2 : 1 + block n p = 2 * half (coord n p) := by rw [eq, add_comm, hh]
    have src : p ∈ sources n r := mem_filter.mpr ⟨pm, by rw [h2]; exact dvd_mul_of_dvd_right dv _⟩
    refine ⟨src, ?_⟩
    have nz : half (coord n p) ≠ 0 := by rintro e; rw [e] at odd; simp at odd
    have n2 : ¬r ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have rn : r ∣ n := by
      have d : r ∣ 2 * n := by
        rw [← bal]
        exact (mem_filter.mp src).2.trans (dvd_prod_of_mem (fun t => 1 + block n t) pm)
      exact (hr.dvd_mul.mp d).resolve_left n2
    have rm : r ∈ n.primeFactors.erase 2 :=
      mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr ⟨hr, rn, hn.ne'⟩⟩
    by_cases hsp : 2 ≤ (sources n r).card
    · exact Or.inl (mem_filter.mpr ⟨rm, (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans hY, hsp, p, hp, src⟩)
    have one : (sources n r).card ≤ 1 := by omega
    have val : (∑ t ∈ n.primeFactors, (1 + block n t).factorization r) = n.factorization r := by
      rw [← Nat.factorization_prod_apply (g := fun t => 1 + block n t) (fun _ _ => by omega),
        bal, Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd n2, zero_add]
    have only (t : ℕ) (ht : t ∈ n.primeFactors) (hne : t ≠ p) :
        (1 + block n t).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hne (card_le_one.mp one _ (mem_filter.mpr ⟨ht, hd⟩) p src))
    rw [sum_eq_single_of_mem p pm only, h2, Nat.factorization_mul (by decide : 2 ≠ 0) nz,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd n2, zero_add] at val
    refine Or.inr ⟨mem_filter.mpr ⟨rm, ?_⟩, val.symm, one⟩
    unfold block
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
      ((hr.pow_dvd_iff_le_factorization nz).mpr val.symm.le)).trans hY

  have physical {n : ℕ} (hn : 0 < n)
      (bal : (∏ p ∈ n.primeFactors, (1 + block n p)) = 2 * n) (Y : ℕ) :
      (small n Y).card ≤ 3 * (odds n Y).card + 2 * (2^(split n Y).card - 1) +
        (split n Y \ small n Y).card := by
    have h := count (squares n Y) (odds n Y) (split n Y) (coord n)
      (fun p hp => ⟨(info hp).2.1, (info hp).2.2.1, (info hp).2.2.2.1⟩)
    have co (p : ℕ) (hp : p ∈ squares n Y) (q : ℕ) (hq : q ∈ squares n Y) (ne : p ≠ q) :
        (coord n p).Coprime (coord n q) :=
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (info hp).1)
        (Nat.prime_of_mem_primeFactors (info hq).1)).mpr ne).pow_left _).pow_right _
    have sup (p : ℕ) (hp : p ∈ squares n Y) (r : ℕ) (hr : r.Prime)
        (dv : r ∣ half (coord n p)) :
        r ∈ squares n Y ∨ r ∈ odds n Y ∨ r ∈ split n Y := by
      rcases (supply hn bal hp hr dv).2 with hs | ⟨hs, _⟩
      · exact Or.inr (Or.inr hs)
      rw [← part] at hs
      exact or_assoc.mp (Or.inl (mem_union.mp hs))
    have oddout (p : ℕ) (hp : p ∈ squares n Y) (r : ℕ) (hr : r ∈ kernel (coord n p))
        (ns : r ∉ split n Y) : r ∈ odds n Y ∧ r ∉ squares n Y := by
      obtain ⟨hm, ho⟩ := mem_filter.mp hr
      obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hm
      obtain ⟨sm, val, _⟩ := (supply hn bal hp pr dv).2.resolve_left ns
      rw [← val] at ho
      exact ⟨mem_filter.mpr ⟨sm, ho⟩, fun sq => Nat.not_even_iff_odd.mpr ho (mem_filter.mp sq).2⟩
    have single (p : ℕ) (hp : p ∈ squares n Y) (q : ℕ) (hq : q ∈ squares n Y)
        (ne : p ≠ q) (r : ℕ) (hr : r.Prime) (d : r ∣ half (coord n p))
        (e : r ∣ half (coord n q)) : r ∈ split n Y := by
      obtain ⟨ms, alt⟩ := supply hn bal hp hr d
      exact alt.resolve_right fun hs => ne (card_le_one.mp hs.2.2 p ms q (supply hn bal hq hr e).1)
    specialize h co sup oddout single
    rw [part] at h
    rw [card_part]
    omega

  have interval {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Y : ℕ) :
      (small n Y).card ≤ 3 * (odds n Y).card + 2 * (2^(split n Y).card - 1) +
        (split n Y).card := by
    have h := physical hn.2 (balance_eq hn) Y
    exact h.trans (Nat.add_le_add_left (card_le_card sdiff_subset) _)

  have full {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      small n n = n.primeFactors.erase 2 := by
    refine filter_true_of_mem ?_
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    exact Nat.le_of_dvd hn.2 ((pr.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl)

  have global {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      n.primeFactors.card ≤ 1 + 3 * (odds n n).card + 2 * (2^(split n n).card - 1) := by
    have h := physical hn.2 (balance_eq hn) n
    have hs : split n n ⊆ small n n := by rw [full hn]; exact filter_subset _ _
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty, full hn] at h
    by_cases hm : 2 ∈ n.primeFactors
    · rw [card_erase_of_mem hm] at h; omega
    · rw [erase_eq_of_notMem hm] at h; omega

  rintro ⟨b,hb⟩ ⟨s,hs⟩
  refine ⟨1 + 3*b + 2*(2^s-1), ?_⟩
  intro n hn h3
  have lo : (odds n n).card ≤ b := by
    unfold odds
    rw [full hn]
    exact hb n hn h3
  have sBound : (split n n).card ≤ s := by
    refine le_trans (card_le_card ?_) (hs n hn h3)
    intro r hm
    obtain ⟨hr, _, hcard, p, hp, hd⟩ := mem_filter.mp hm
    obtain ⟨px, pe⟩ := mem_filter.mp hp
    rw [full hn] at px
    exact mem_filter.mpr ⟨hr,hcard,p,px,pe,(mem_filter.mp hd).2⟩
  exact combine (global hn) lo sBound

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1_H1_R1
