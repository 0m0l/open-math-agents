import OMAStatements.S_oeis_a210533

-- Reduction oeis-a210533.R2 of A210533: Number of ways to write 2n = x+y (x,y>0) with x-1 and x+1 both prime, and x and x^3+y^3 both practical.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a210533_R2

open OMA.S_oeis_a210533 Finset

lemma subset_coverage (D : Finset ℕ)
    (h : ∀ d ∈ D, d ≤ 1 + ∑ i ∈ D.filter (· < d), i) :
    ∀ k : ℕ, k ≤ ∑ i ∈ D, i → ∃ S ⊆ D, ∑ i ∈ S, i = k := by
  induction D using Finset.induction_on_max with
  | empty =>
    intro k hk
    simp at hk
    exact ⟨∅, Subset.rfl, by simp [hk]⟩
  | insert d D hmax ih =>
    have hn : d ∉ D := fun hd => (lt_irrefl _) (hmax d hd)
    have hr := h d (mem_insert_self _ _)
    rw [filter_insert, if_neg (lt_irrefl d), filter_true_of_mem hmax] at hr
    have small (i : ℕ) (hi : i ∈ D) : i ≤ 1 + ∑ j ∈ D.filter (· < i), j := by
      have hi' := h i (mem_insert_of_mem hi)
      rwa [filter_insert, if_neg (not_lt_of_ge (hmax i hi).le)] at hi'
    intro k hk
    rw [sum_insert hn] at hk
    by_cases hkd : k < d
    · obtain ⟨S, hS, hs⟩ := ih small k (by omega)
      exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · obtain ⟨S, hS, hs⟩ := ih small (k-d) (by omega)
      exact ⟨insert d S, insert_subset_insert d hS,
        by rw [sum_insert (fun hd => hn (hS hd)), hs]; omega⟩

/-- Write d = r*p where p is its least prime factor. Smaller divisors
of m below p are coprime to d. Their multiples by r, together with
divisors below r, are disjoint and supply the required lower bound. -/
lemma extend_gaps {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 1 + ∑ j ∈ m.divisors.filter (· < p), j) :
    ∀ d ∈ m.divisors, d ≤ 1 + ∑ j ∈ m.divisors.filter (· < d), j := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hdm := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    by_cases hd1 : d = 1
    · omega
    let p := d.minFac
    let r := d / p
    have hp : p.Prime := Nat.minFac_prime hd1
    have hpd : p ∣ d := Nat.minFac_dvd d
    have he : r * p = d := Nat.div_mul_cancel hpd
    have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos
    have hrd : r < d := by nlinarith [hp.two_le]
    have hrm : r ∣ m := (show r ∣ d from ⟨p, he.symm⟩).trans hdm
    let A := m.divisors.filter (· < r)
    let B := m.divisors.filter (· < p)
    have ha : r ≤ 1 + ∑ j ∈ A, j := ih r hrd (Nat.mem_divisors.mpr ⟨hrm, hm.ne'⟩)
    have hb : p ≤ 1 + ∑ j ∈ B, j := h p hp (hpd.trans hdm)
    have dis : Disjoint A (B.image (r * ·)) := by
      rw [disjoint_left]
      intro j hj hj'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
      have hi0 := Nat.pos_of_mem_divisors (mem_filter.mp hi).1
      exact (not_le.mpr (mem_filter.mp hj).2) (Nat.le_mul_of_pos_right r hi0)
    have sub : A ∪ B.image (r * ·) ⊆ m.divisors.filter (· < d) := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj1, hj2.trans hrd⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      have hcop : d.Coprime i :=
        Nat.coprime_of_lt_minFac (Nat.pos_of_mem_divisors hi1).ne' hi2
      have hmul := hcop.mul_dvd_of_dvd_of_dvd hdm (Nat.dvd_of_mem_divisors hi1)
      have hri := (mul_dvd_mul_right (show r ∣ d from ⟨p, he.symm⟩) i).trans hmul
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hri, hm.ne'⟩,
        (Nat.mul_lt_mul_of_pos_left hi2 hr).trans_eq he⟩
    have hs := sum_le_sum_of_subset (f := id) sub
    rw [sum_union dis, sum_image (fun i _ j _ hij => Nat.mul_left_cancel hr hij)] at hs
    simp only [id_eq] at hs
    have hh := Nat.mul_le_mul_left r hb
    rw [Nat.mul_add, Nat.mul_one, Finset.mul_sum, he] at hh
    omega

lemma prime_gaps {m : ℕ} (hm : 0 < m) :
    Practical m ↔ ∀ p : ℕ, p.Prime → p ∣ m →
      p ≤ 1 + ∑ j ∈ m.divisors.filter (· < p), j := by
  constructor
  · intro h p hp hpm
    have hs : p ≤ ∑ j ∈ m.divisors, j :=
      single_le_sum (f := id) (by intros; exact Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨hpm, hm.ne'⟩)
    obtain ⟨S, hS, he⟩ := h.2 (p-1) (by omega)
    have sub : S ⊆ m.divisors.filter (· < p) := by
      intro i hi
      have hu : i ≤ ∑ j ∈ S, j :=
        single_le_sum (f := id) (by intros; exact Nat.zero_le _) hi
      exact mem_filter.mpr ⟨hS hi, by have := hp.pos; omega⟩
    have := sum_le_sum_of_subset (f := fun j : ℕ => j) sub
    omega
  · exact fun h => ⟨hm, subset_coverage _ (extend_gaps hm h)⟩


lemma seed_covers {b m p : ℕ} (hb : Practical b) (hd : b ∣ m) (hm : 0 < m)
    (hp : 0 < p) (hl : p ≤ 1 + ∑ j ∈ b.divisors, j) :
    p ≤ 1 + ∑ j ∈ m.divisors.filter (· < p), j := by
  obtain ⟨S, hS, hs⟩ := hb.2 (p-1) (by omega)
  have sub : S ⊆ m.divisors.filter (· < p) := by
    intro i hi
    have hu : i ≤ ∑ j ∈ S, j := single_le_sum (f := id) (by intros; exact Nat.zero_le _) hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors (hS hi)).trans hd, hm.ne'⟩, by omega⟩
  have := sum_le_sum_of_subset (f := fun j : ℕ => j) sub
  omega

lemma from_seed {b m : ℕ} (hb : Practical b) (hd : b ∣ m) (hm : 0 < m) :
    Practical m ↔ ∀ p : ℕ, p.Prime → p ∣ m → 1 + (∑ j ∈ b.divisors, j) < p →
      p ≤ 1 + ∑ j ∈ m.divisors.filter (· < p), j := by
  refine ⟨fun h p hp hpm _ => (prime_gaps hm).mp h p hp hpm, fun h => ?_⟩
  apply (prime_gaps hm).mpr
  intro p hp hpm
  rcases lt_or_ge (1 + ∑ j ∈ b.divisors, j) p with hl | hl
  · exact h p hp hpm hl
  · exact seed_covers hb hd hm hp.pos hl

lemma seed_eight (q : ℕ) (hq : q.Prime) (hl : q ≤ 16) : Practical (8*q) := by
  have h8 : Practical 8 := by
    apply (prime_gaps (by decide : 0 < 8)).mpr
    intro p hp hd
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have h := (Nat.dvd_prime Nat.prime_two).mp this
    rw [show p = 2 by have := hp.two_le; omega]
    decide
  apply (from_seed h8 (dvd_mul_right 8 q) (Nat.mul_pos (by decide) hq.pos)).mpr
  intro p hp hd ht
  rw [show 1 + (∑ j ∈ (8:ℕ).divisors, j) = 16 by decide] at ht
  rcases hp.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 8) hd
    omega
  · have := Nat.le_of_dvd hq.pos hd
    omega

/-- If the odd part first needs a prime above 16, the divisors
of the factor 8 cannot bridge the gap. -/
lemma small_factor {b : ℕ} (hb : 1 < b) (ht : Practical (8*b)) : b.minFac ≤ 16 := by
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have hle := (prime_gaps ht.1).mp ht _ hp
    (dvd_mul_of_dvd_right (Nat.minFac_dvd b) 8)
  have hsub : (8*b).divisors.filter (· < b.minFac) ⊆ (8:ℕ).divisors := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    have hc := Nat.coprime_of_lt_minFac (Nat.pos_of_mem_divisors hi1).ne' hi2
    exact Nat.mem_divisors.mpr ⟨hc.symm.dvd_of_dvd_mul_right
      (Nat.dvd_of_mem_divisors hi1), by decide⟩
  have h := sum_le_sum_of_subset (f := fun j : ℕ => j) hsub
  have h8 : (∑ j ∈ (8:ℕ).divisors, j) = 15 := by decide
  omega


lemma cube_form {n t : ℕ} (ht : t < n) :
    (2*t)^3 + (2*(n-t))^3 = 8 * (n * (n^2 - 3*t*(n-t))) ∧
      0 < n^2 - 3*t*(n-t) := by
  have hn : 0 < n := by omega
  have h : 3*t*(n-t) < n^2 := by
    zify [ht.le]
    nlinarith [sq_nonneg ((n : ℤ) - 2 * t), sq_pos_of_pos (show (0:ℤ) < n by omega)]
  refine ⟨?_, Nat.sub_pos_of_lt h⟩
  zify [ht.le, h.le]
  ring

lemma quadratic_mod {n t : ℕ} (ht : t < n) (q : ℕ) :
    q ∣ (n^2 - 3*t*(n-t)) ↔
    (n : ZMod q)^2 - 3*(t : ZMod q)*(n-t) = 0 := by
  have h := (cube_form ht).2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
  push_cast [ht.le]
  rfl

lemma forced_residues {n t : ℕ} (ht : t < n) (h : 16 < n.minFac)
    (hn : 2 < n) (hp : Practical (8 * (n * (n^2 - 3*t*(n-t))))) :
    ((t : ZMod 7) = 2*n ∨ (t : ZMod 7) = 6*n) ∨
    ((t : ZMod 13) = 6*n ∨ (t : ZMod 13) = 8*n) := by
  let b := n * (n^2 - 3*t*(n-t))
  have hb : 1 < b := lt_of_lt_of_le (by omega : 1 < n)
    (Nat.le_mul_of_pos_right _ (cube_form ht).2)
  let q := b.minFac
  have hq : q.Prime := Nat.minFac_prime (show b ≠ 1 by omega)
  have hq16 : q ≤ 16 := small_factor hb hp
  have hnd : ¬ q ∣ n := fun hd =>
    (not_le_of_gt h) ((Nat.minFac_le_of_dvd hq.two_le hd).trans hq16)
  have hz : (n : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n q).mp hnd
  have he := (quadratic_mod ht q).mp
    ((hq.dvd_mul.mp (show q ∣ n * (n^2 - 3*t*(n-t)) from Nat.minFac_dvd b)).resolve_left hnd)
  clear hnd
  generalize q = r at hq hq16 hz he
  interval_cases r <;> norm_num at hq
  · have hh : ∀ a b : ZMod 2, a ≠ 0 → a^2 - 3*b*(a-b) ≠ 0 := by decide
    exact (hh _ _ hz he).elim
  · have hh : ∀ a b : ZMod 3, a ≠ 0 → a^2 - 3*b*(a-b) ≠ 0 := by decide
    exact (hh _ _ hz he).elim
  · have hh : ∀ a b : ZMod 5, a ≠ 0 → a^2 - 3*b*(a-b) ≠ 0 := by decide
    exact (hh _ _ hz he).elim
  · have hh : ∀ a b : ZMod 7, a^2 - 3*b*(a-b) = 0 → b = 2*a ∨ b = 6*a := by decide
    exact Or.inl (hh _ _ he)
  · have hh : ∀ a b : ZMod 11, a ≠ 0 → a^2 - 3*b*(a-b) ≠ 0 := by decide
    exact (hh _ _ hz he).elim
  · have hh : ∀ a b : ZMod 13, a^2 - 3*b*(a-b) = 0 → b = 6*a ∨ b = 8*a := by decide
    exact Or.inr (hh _ _ he)

lemma seven_factor {n t : ℕ} (ht : t < n)
    (h : (t : ZMod 7) = 2*n ∨ (t : ZMod 7) = 6*n) :
    7 ∣ (n^2 - 3*t*(n-t)) := by
  have hh : ∀ a b : ZMod 7, b = 2*a ∨ b = 6*a → a^2 - 3*b*(a-b) = 0 := by decide
  exact (quadratic_mod ht _).mpr (hh _ _ h)

lemma thirteen_factor {n t : ℕ} (ht : t < n)
    (h : (t : ZMod 13) = 6*n ∨ (t : ZMod 13) = 8*n) :
    13 ∣ (n^2 - 3*t*(n-t)) := by
  have hh : ∀ a b : ZMod 13, b = 6*a ∨ b = 8*a → a^2 - 3*b*(a-b) = 0 := by decide
  exact (quadratic_mod ht _).mpr (hh _ _ h)

lemma centre_gaps (t : ℕ) (hl : (2*t-1).Prime) (hr : (2*t+1).Prime) :
    Practical (2*t) ↔ ∀ p : ℕ, p.Prime → p ∣ 2*t → 13 < p →
      p ≤ 1 + ∑ j ∈ (2*t).divisors.filter (· < p), j := by
  have hmin := hl.two_le
  have hpos : 0 < 2*t := by omega
  by_cases h4 : 2*t = 4
  · rw [h4]
    refine ⟨fun h p hp hd _ => (prime_gaps (by decide : 0 < 4)).mp h p hp hd, fun _ => ?_⟩
    apply (prime_gaps (by decide : 0 < 4)).mpr
    intro p hp hd
    have : p ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> norm_num at hp <;> decide
  have h6 : 6 ∣ 2*t := by
    have h1 : ¬3 ∣ 2*t-1 := by
      intro hd
      have := (Nat.dvd_prime hl).mp hd
      omega
    have h2 : ¬3 ∣ 2*t+1 := by
      intro hd
      have := (Nat.dvd_prime hr).mp hd
      omega
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with ht | ht | ht
    · exact ⟨t/3, by omega⟩
    · exact (h2 ⟨2*(t/3)+1, by omega⟩).elim
    · exact (h1 ⟨2*(t/3)+1, by omega⟩).elim
  have hs : Practical 6 := by
    apply (prime_gaps (by decide : 0 < 6)).mpr
    intro p hp hd
    have : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> norm_num at hp <;> decide
  rw [from_seed hs h6 hpos, show 1 + (∑ j ∈ (6:ℕ).divisors, j) = 13 by decide]

lemma positive_iff (n : ℕ) :
    0 < a n ↔ ∃ t : ℕ, 0 < t ∧ t < n ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧
      (∀ p : ℕ, p.Prime → p ∣ 2*t → 13 < p →
        p ≤ 1 + ∑ j ∈ (2*t).divisors.filter (· < p), j) ∧
      Practical (8 * (n * (n^2 - 3*t*(n-t)))) := by
  have hf : {u : ℕ × ℕ | P n u.1 u.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    rintro ⟨x,y⟩ h
    change P n x y at h
    have := h.1
    exact ⟨show x ≤ 2*n by omega, show y ≤ 2*n by omega⟩
  rw [a, Set.ncard_pos hf]
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    change P n x y at h
    obtain ⟨hs,hx,hy,hl,hr,hc,hp⟩ := h
    have hmin := hl.two_le
    have ho : (x+1) % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t, rfl⟩ : 2 ∣ x := by omega
    have ht : t < n := by omega
    rw [show y = 2*(n-t) by omega, (cube_form ht).1] at hp
    exact ⟨t, by omega, ht, hl, hr, (centre_gaps t hl hr).mp hc, hp⟩
  · rintro ⟨t, h0, ht, hl, hr, hc, hp⟩
    refine ⟨(2*t,2*(n-t)), ?_⟩
    change P n (2*t) (2*(n-t))
    exact ⟨by omega, by omega, by omega, hl, hr, (centre_gaps t hl hr).mpr hc,
      by rwa [(cube_form ht).1]⟩

lemma two_more {b p q : ℕ} (hb : Practical b) (hp : p.Prime) (hq : q.Prime)
    (hl : max p q ≤ 1 + ∑ j ∈ b.divisors, j) : Practical (b * (p*q)) := by
  have hpos := Nat.mul_pos hb.1 (Nat.mul_pos hp.pos hq.pos)
  apply (from_seed hb (dvd_mul_right _ _) hpos).mpr
  intro r hr hd ht
  rcases hr.dvd_mul.mp hd with h | h
  · have hh : b ≤ ∑ j ∈ b.divisors, j := single_le_sum (f := id)
      (by intros; exact Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, hb.1.ne'⟩)
    have := Nat.le_of_dvd hb.1 h
    omega
  · rcases hr.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd hp.pos h
      omega
    · have := Nat.le_of_dvd hq.pos h
      omega

/-- Both residue branches are indispensable already for small inputs. -/
lemma both_needed :
    P 23 4 42 ∧ P 29 4 54 ∧
    (∀ t : Fin 23, (2*t.val-1).Prime → (2*t.val+1).Prime →
      ¬ ((t.val : ZMod 7) = 2*23 ∨ (t.val : ZMod 7) = 6*23)) ∧
    (∀ t : Fin 29, (2*t.val-1).Prime → (2*t.val+1).Prime →
      ¬ ((t.val : ZMod 13) = 6*29 ∨ (t.val : ZMod 13) = 8*29)) := by
  have h4 : Practical 4 := by
    apply (centre_gaps 2 (by decide) (by decide)).mpr
    intro p _ hp h
    have := Nat.le_of_dvd (by decide : 0 < 2*2) hp
    omega
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, h4, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, h4, ?_⟩, by decide, by decide⟩
  · exact two_more (p := 23) (q := 31) (seed_eight 13 (by decide) (by decide))
      (by decide) (by decide) (by decide)
  · exact two_more (p := 29) (q := 97) (seed_eight 7 (by decide) (by decide))
      (by decide) (by decide) (by decide)


/-- Inputs with a small prime factor. The factor 8*minFac(n)
already supplies a practical divisor of the sum of the cubes. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n.minFac ≤ 16 →
    ∃ t : ℕ, 0 < t ∧ t < n ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧
      (∀ p : ℕ, p.Prime → p ∣ 2*t → 13 < p →
        p ≤ 1 + ∑ j ∈ (2*t).divisors.filter (· < p), j) ∧
      let M := 8 * (n * (n^2 - 3*t*(n-t)))
      ∀ p : ℕ, p.Prime → p ∣ M → 1 + (∑ j ∈ (8*n.minFac).divisors, j) < p →
        p ≤ 1 + ∑ j ∈ M.divisors.filter (· < p), j

/-- The other inputs force one of four linear congruences. These give
practical divisors 56 or 104 and allow the indicated larger cutoffs. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 16 < n.minFac →
    ∃ t : ℕ, 0 < t ∧ t < n ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧
      (∀ p : ℕ, p.Prime → p ∣ 2*t → 13 < p →
        p ≤ 1 + ∑ j ∈ (2*t).divisors.filter (· < p), j) ∧
      let M := 8 * (n * (n^2 - 3*t*(n-t)))
      let Test (c : ℕ) := ∀ p : ℕ, p.Prime → p ∣ M → c < p →
        p ≤ 1 + ∑ j ∈ M.divisors.filter (· < p), j
      (((t : ZMod 7) = 2*n ∨ (t : ZMod 7) = 6*n) ∧ Test 121) ∨
      (((t : ZMod 13) = 6*n ∨ (t : ZMod 13) = 8*n) ∧ Test 211)

/-- The congruences and both tests are necessary as well. -/
lemma necessary (ha : ∀ n : ℕ, 2 < n → 0 < a n) : H1 ∧ H2 := by
  constructor
  · intro n hn _
    obtain ⟨t,ht,ht',hl,hr,hc,hp⟩ := (positive_iff n).mp (ha n hn)
    exact ⟨t, ht, ht', hl, hr, hc, fun p h h' _ => (prime_gaps hp.1).mp hp p h h'⟩
  · intro n hn h
    obtain ⟨t,ht,ht',hl,hr,hc,hp⟩ := (positive_iff n).mp (ha n hn)
    refine ⟨t, ht, ht', hl, hr, hc, ?_⟩
    rcases forced_residues ht' h hn hp with h7 | h13
    · exact Or.inl ⟨h7, fun p hh hd _ => (prime_gaps hp.1).mp hp p hh hd⟩
    · exact Or.inr ⟨h13, fun p hh hd _ => (prime_gaps hp.1).mp hp p hh hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210533.main := by
  intro hs hl n hn
  apply (positive_iff n).mpr
  have pos (t : ℕ) (ht : t < n) : 0 < 8 * (n * (n^2 - 3*t*(n-t))) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (cube_form ht).2)
  rcases le_or_gt n.minFac 16 with h | h
  · obtain ⟨t,ht,ht',hp,hq,hc,hg⟩ := hs n hn h
    refine ⟨t, ht, ht', hp, hq, hc, ?_⟩
    have hb := seed_eight _ (Nat.minFac_prime (show n ≠ 1 by omega)) h
    exact (from_seed hb (mul_dvd_mul_left 8 (dvd_mul_of_dvd_left
      (Nat.minFac_dvd n) _)) (pos t ht')).mpr hg
  · obtain ⟨t,ht,ht',hp,hq,hc,hg⟩ := hl n hn h
    refine ⟨t, ht, ht', hp, hq, hc, ?_⟩
    dsimp only at hg
    rcases hg with ⟨h7, ht7⟩ | ⟨h13, ht13⟩
    · have hb := seed_eight 7 (by decide) (by decide)
      apply (from_seed hb (mul_dvd_mul_left 8 (dvd_mul_of_dvd_right
        (seven_factor ht' h7) _)) (pos t ht')).mpr
      rw [show 1 + (∑ j ∈ (8*7:ℕ).divisors, j) = 121 by decide]
      exact ht7
    · have hb := seed_eight 13 (by decide) (by decide)
      apply (from_seed hb (mul_dvd_mul_left 8 (dvd_mul_of_dvd_right
        (thirteen_factor ht' h13) _)) (pos t ht')).mpr
      rw [show 1 + (∑ j ∈ (8*13:ℕ).divisors, j) = 211 by decide]
      exact ht13
end OMA.R_oeis_a210533_R2
