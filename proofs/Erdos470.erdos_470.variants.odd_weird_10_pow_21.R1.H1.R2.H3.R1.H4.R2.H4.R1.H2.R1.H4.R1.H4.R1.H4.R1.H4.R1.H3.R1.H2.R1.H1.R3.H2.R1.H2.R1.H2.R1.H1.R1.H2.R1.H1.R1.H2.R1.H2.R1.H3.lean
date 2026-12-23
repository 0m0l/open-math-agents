import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OddWeirdH3

open Finset ArithmeticFunction

private def IsSubSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, T.sum id = x

private lemma isSubSum_zero (S : Finset ℕ) : IsSubSum S 0 :=
  ⟨∅, empty_subset S, by simp⟩

private lemma isSubSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {x : ℕ} (hx : IsSubSum S₁ x) :
    IsSubSum S₂ x := by
  obtain ⟨T, hT, hsum⟩ := hx
  exact ⟨T, hT.trans h, hsum⟩

private lemma isSubSum_compl {S : Finset ℕ} {x : ℕ} (hx : IsSubSum S x) :
    IsSubSum S (S.sum id - x) := by
  obtain ⟨T, hT, rfl⟩ := hx
  refine ⟨S \ T, sdiff_subset, ?_⟩
  have h1 : (S \ T).sum id + T.sum id = S.sum id := Finset.sum_sdiff hT
  omega

private lemma isSubSum_add_disjoint {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    {x y : ℕ} (hx : IsSubSum S₁ x) (hy : IsSubSum S₂ y) :
    IsSubSum (S₁ ∪ S₂) (x + y) := by
  obtain ⟨T₁, hT₁, rfl⟩ := hx
  obtain ⟨T₂, hT₂, rfl⟩ := hy
  refine ⟨T₁ ∪ T₂, union_subset_union hT₁ hT₂, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hT₁ hT₂ hdisj)]

private lemma isSubSum_image_mul {S : Finset ℕ} (c : ℕ) (hc : 0 < c) {x : ℕ}
    (hx : IsSubSum S x) : IsSubSum (S.image (c * ·)) (c * x) := by
  obtain ⟨T, hT, rfl⟩ := hx
  refine ⟨T.image (c * ·), image_subset_image hT, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hc h)]
  simp only [id_eq]
  rw [← Finset.mul_sum]

private lemma divisors_mul_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hcop : m.Coprime p) :
    m.divisors ∪ m.divisors.image (p * ·) ⊆ (m * p).divisors ∧
      Disjoint m.divisors (m.divisors.image (p * ·)) := by
  have hmp : m * p ≠ 0 := mul_ne_zero hm hp.ne_zero
  constructor
  · apply union_subset
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨hd.1.trans (dvd_mul_right m p), hmp⟩
    · intro d hd
      rw [mem_image] at hd
      obtain ⟨a, ha, rfl⟩ := hd
      rw [Nat.mem_divisors] at ha ⊢
      exact ⟨mul_comm p a ▸ mul_dvd_mul ha.1 (dvd_refl p), hmp⟩
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [mem_image] at hd2
    obtain ⟨a, _, rfl⟩ := hd2
    rw [Nat.mem_divisors] at hd1
    have hp_dvd_m : p ∣ m := (dvd_mul_right p a).trans hd1.1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_m (dvd_refl p))

private lemma isSubSum_mul_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hcop : m.Coprime p)
    {k r : ℕ} (hk : IsSubSum m.divisors k) (hr : IsSubSum m.divisors r) :
    IsSubSum (m * p).divisors (r + p * k) := by
  obtain ⟨hsub, hdisj⟩ := divisors_mul_prime hm hp hcop
  exact isSubSum_mono hsub
    (isSubSum_add_disjoint hdisj hr (isSubSum_image_mul p hp.pos hk))

-- Bitset DP for M0 = 3^4 * 7 * 19 = 10773
private def divs10773 : List ℕ :=
  [1, 3, 7, 9, 19, 21, 27, 57, 63, 81, 133, 171, 189, 399, 513, 567, 1197, 1539, 3591, 10773]

private def stepBits (b d : ℕ) : ℕ := b ||| (b <<< d)

private def dpBits : List ℕ → ℕ
  | [] => 1
  | d :: ds => stepBits (dpBits ds) d

private lemma testBit_stepBits (b d x : ℕ) (h : (stepBits b d).testBit x = true) :
    b.testBit x = true ∨ (d ≤ x ∧ b.testBit (x - d) = true) := by
  unfold stepBits at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact Or.inl h1
  · rw [Nat.testBit_shiftLeft] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact Or.inr h2

private lemma dpBits_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ x : ℕ, (dpBits l).testBit x = true → IsSubSum l.toFinset x
  | [], _, x, hx => by
    simp only [dpBits] at hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hx
    subst hx0
    exact isSubSum_zero _
  | d :: ds, hnd, x, hx => by
    rw [List.nodup_cons] at hnd
    rcases testBit_stepBits (dpBits ds) d x hx with h1 | ⟨hd, h2⟩
    · have ih := dpBits_sound ds hnd.2 x h1
      exact isSubSum_mono (by intro a ha; simp [List.mem_toFinset] at ha ⊢; exact Or.inr ha) ih
    · obtain ⟨T, hT, hsum⟩ := dpBits_sound ds hnd.2 (x - d) h2
      have hd_not_mem : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hT hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | haT
        · simp
        · simp [List.mem_toFinset.mp (hT haT)]
      · rw [Finset.sum_insert hd_not_mem, id_eq, hsum]
        omega

private def bits10773 : ℕ := dpBits divs10773

private lemma base10773_ok :
    (bits10773 >>> 46) % (1 <<< 8496) = (1 <<< 8496) - 1 := by decide +kernel

private lemma testBit_of_mod_ones {b lo count : ℕ}
    (h : (b >>> lo) % (1 <<< count) = (1 <<< count) - 1)
    {x : ℕ} (h1 : lo ≤ x) (h2 : x < lo + count) : b.testBit x = true := by
  have hk : x - lo < count := by omega
  have hbit := congrArg (fun n => n.testBit (x - lo)) h
  rw [Nat.one_shiftLeft] at hbit
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at hbit
  simp only [hk, decide_true, Bool.true_and] at hbit
  rw [Nat.testBit_shiftRight, show lo + (x - lo) = x by omega] at hbit
  exact hbit

private lemma divs10773_nodup : divs10773.Nodup := by decide

private lemma divs10773_sub : divs10773.toFinset ⊆ (10773 : ℕ).divisors := by
  intro d hd
  rw [List.mem_toFinset] at hd
  rw [Nat.mem_divisors]
  refine ⟨?_, by decide⟩
  simp only [divs10773, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cover_10773 {x : ℕ} (h1 : 46 ≤ x) (h2 : x ≤ 8541) :
    IsSubSum (10773 : ℕ).divisors x :=
  isSubSum_mono divs10773_sub
    (dpBits_sound divs10773 divs10773_nodup x
      (testBit_of_mod_ones base10773_ok h1 (by omega)))

private lemma sum_divisors_10773 : (10773 : ℕ).divisors.sum id = 19360 := by
  trans sigma 1 10773
  · exact (sigma_one_apply 10773).symm
  · rw [show (10773 : ℕ) = 3 ^ 4 * 7 * 19 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      show sigma 1 7 = 8 by decide, show sigma 1 19 = 20 by decide]
    decide

private lemma sum_divisors_mul_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hcop : m.Coprime p) :
    (m * p).divisors.sum id = m.divisors.sum id * (p + 1) := by
  have h1 : (m * p).divisors.sum id = sigma 1 (m * p) := (sigma_one_apply (m * p)).symm
  have h2 : m.divisors.sum id = sigma 1 m := (sigma_one_apply m).symm
  rw [h1, h2, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hs : sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  rw [hs]

-- Inductive lifting lemma: if [L, U] is covered for m (with sum s), then [L, p*U + (s - L)] is covered for m*p
private lemma lift_cover {m p s L U : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hcop : m.Coprime p)
    (hs : m.divisors.sum id = s)
    (hcov : ∀ x, L ≤ x → x ≤ U → IsSubSum m.divisors x)
    (hLU : L ≤ U) (hUs : U ≤ s)
    (hstep : L + p ≤ U + 1) (hpL : p * L + L ≤ U + 1)
    (hoverlap : p * L + (s - U) ≤ p * U + U + 1) :
    ∀ y, L ≤ y → y ≤ p * U + (s - L) → IsSubSum (m * p).divisors y := by
  intro y hy1 hy2
  by_cases h1 : y ≤ U
  · simpa using isSubSum_mul_prime hm hp hcop (isSubSum_zero _) (hcov y hy1 h1)
  · by_cases h2 : y ≤ p * U + U
    · let k := min U ((y - L) / p)
      have hk1 : L ≤ k := by
        dsimp only [k]
        rw [le_min_iff]
        refine ⟨hLU, ?_⟩
        rw [Nat.le_div_iff_mul_le hp.pos]
        have : L * p = p * L := mul_comm L p
        omega
      have hk2 : k ≤ U := min_le_left _ _
      have hpk : p * k ≤ y - L := by
        have : k ≤ (y - L) / p := min_le_right _ _
        calc p * k ≤ p * ((y - L) / p) := Nat.mul_le_mul_left p this
          _ ≤ y - L := Nat.mul_div_le (y - L) p
      let r := y - p * k
      have hr1 : L ≤ r := by omega
      have hr2 : r ≤ U := by
        by_cases hmin : U ≤ (y - L) / p
        · have hkU : k = U := min_eq_left hmin
          dsimp only [r]; rw [hkU]; omega
        · have hkD : k = (y - L) / p := min_eq_right (le_of_not_ge hmin)
          have hrem : (y - L) % p < p := Nat.mod_lt (y - L) hp.pos
          have hdm := Nat.div_add_mod (y - L) p
          dsimp only [r]; rw [hkD]; omega
      have heq : r + p * k = y := by omega
      rw [← heq]
      exact isSubSum_mul_prime hm hp hcop (hcov k hk1 hk2) (hcov r hr1 hr2)
    · -- p * U + U < y <= p * U + (s - L)
      let L2 := s - U
      let U2 := s - L
      have hcov2 : ∀ x, L2 ≤ x → x ≤ U2 → IsSubSum m.divisors x := by
        intro x hx1 hx2
        have hc := isSubSum_compl (hcov (s - x) (by omega) (by omega))
        rw [hs, show s - (s - x) = x by omega] at hc
        exact hc
      let k := min U ((y - L2) / p)
      have hk1 : L ≤ k := by
        dsimp only [k]
        rw [le_min_iff]
        refine ⟨hLU, ?_⟩
        rw [Nat.le_div_iff_mul_le hp.pos]
        have : L * p = p * L := mul_comm L p
        omega
      have hk2 : k ≤ U := min_le_left _ _
      have hpk : p * k ≤ y - L2 := by
        have : k ≤ (y - L2) / p := min_le_right _ _
        calc p * k ≤ p * ((y - L2) / p) := Nat.mul_le_mul_left p this
          _ ≤ y - L2 := Nat.mul_div_le (y - L2) p
      let r := y - p * k
      have hr1 : L2 ≤ r := by omega
      have hr2 : r ≤ U2 := by
        by_cases hmin : U ≤ (y - L2) / p
        · have hkU : k = U := min_eq_left hmin
          dsimp only [r, U2]; rw [hkU]; omega
        · have hkD : k = (y - L2) / p := min_eq_right (le_of_not_ge hmin)
          have hrem : (y - L2) % p < p := Nat.mod_lt (y - L2) hp.pos
          have hdm := Nat.div_add_mod (y - L2) p
          dsimp only [r, L2, U2]; rw [hkD]; omega
      have heq : r + p * k = y := by omega
      rw [← heq]
      exact isSubSum_mul_prime hm hp hcop (hcov k hk1 hk2) (hcov2 r hr1 hr2)

private abbrev M0 : ℕ := 10773
private abbrev M1 : ℕ := M0 * 23
private abbrev M2 : ℕ := M1 * 31
private abbrev M3 : ℕ := M2 * 43
private abbrev M4 : ℕ := M3 * 103

private lemma sum_M1 : M1.divisors.sum id = 464640 := by
  rw [sum_divisors_mul_prime (by decide) (by decide) (by decide), sum_divisors_10773]

private lemma sum_M2 : M2.divisors.sum id = 14868480 := by
  rw [sum_divisors_mul_prime (by decide) (by decide) (by decide), sum_M1]

private lemma sum_M3 : M3.divisors.sum id = 654213120 := by
  rw [sum_divisors_mul_prime (by decide) (by decide) (by decide), sum_M2]

private lemma sum_M4 : M4.divisors.sum id = 68038164480 := by
  rw [sum_divisors_mul_prime (by decide) (by decide) (by decide), sum_M3]

private lemma cover_M1 {y : ℕ} (h1 : 46 ≤ y) (h2 : y ≤ 215757) : IsSubSum M1.divisors y :=
  lift_cover (by decide) (by decide) (by decide) sum_divisors_10773
    (fun _ a b => cover_10773 a b) (by decide) (by decide) (by decide) (by decide) (by decide) y h1 h2

private lemma cover_M2 {y : ℕ} (h1 : 46 ≤ y) (h2 : y ≤ 7153061) : IsSubSum M2.divisors y :=
  lift_cover (by decide) (by decide) (by decide) sum_M1
    (fun _ a b => cover_M1 a b) (by decide) (by decide) (by decide) (by decide) (by decide) y h1 h2

private lemma cover_M3 {y : ℕ} (h1 : 46 ≤ y) (h2 : y ≤ 322450057) : IsSubSum M3.divisors y :=
  lift_cover (by decide) (by decide) (by decide) sum_M2
    (fun _ a b => cover_M2 a b) (by decide) (by decide) (by decide) (by decide) (by decide) y h1 h2

private lemma cover_M4 {y : ℕ} (h1 : 46 ≤ y) (h2 : y ≤ 33866568945) : IsSubSum M4.divisors y :=
  lift_cover (by decide) (by decide) (by decide) sum_M3
    (fun _ a b => cover_M3 a b) (by decide) (by decide) (by decide) (by decide) (by decide) y h1 h2

private lemma cover_M4_high {y : ℕ} (h1 : 34171595535 ≤ y) (h2 : y ≤ 68038164434) :
    IsSubSum M4.divisors y := by
  have hc := isSubSum_compl (cover_M4 (y := 68038164480 - y) (by omega) (by omega))
  rw [sum_M4, show 68038164480 - (68038164480 - y) = y by omega] at hc
  exact hc

private lemma cover_M4_small {y : ℕ} (h : y = 12 ∨ y = 24 ∨ y = 30 ∨ y = 36) :
    IsSubSum M4.divisors y := by
  have hsub : M0.divisors ⊆ M4.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans (by decide : M0 ∣ M4), by decide⟩
  apply isSubSum_mono hsub
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{3, 21}, by decide, by decide⟩
  · exact ⟨{3, 27}, by decide, by decide⟩
  · exact ⟨{9, 27}, by decide, by decide⟩

private def noBadE (E : ℕ) : Bool :=
  let sM := 68038164480
  let D := 1453362
  let rhs := sM * (sM + D) - D * E
  (List.range 16688).all fun i =>
    let p := 60259 + 2 * i
    rhs % (D * p - sM) != 0

private lemma noBadE_ok : noBadE 6 = true ∧ noBadE 18 = true ∧ noBadE 42 = true := by
  decide +kernel

private lemma E_ne_bad {p q E : ℕ} (hp_lo : 60259 ≤ p) (hp_hi : p ≤ 93633) (hp_odd : Odd p)
    (hpq : p < q) (hE : E + 1453362 * p * q = 68038164480 * (p + q + 1)) :
    E ≠ 6 ∧ E ≠ 18 ∧ E ≠ 42 := by
  have check_one : ∀ e : ℕ, noBadE e = true → E = e → False := by
    intro e hno hEe
    subst hEe
    unfold noBadE at hno
    rw [List.all_eq_true] at hno
    obtain ⟨m, hm⟩ := hp_odd
    let i := (p - 60259) / 2
    have hi : i < 16688 := by omega
    have hpi : 60259 + 2 * i = p := by omega
    have hdiv := hno i (List.mem_range.mpr hi)
    dsimp only at hdiv
    rw [hpi, bne_iff_ne, ne_eq] at hdiv
    apply hdiv
    apply Nat.mod_eq_zero_of_dvd
    have hD1 : 68038164480 ≤ 1453362 * p := by omega
    have hD2 : 68038164480 ≤ 1453362 * q := by omega
    have hmul : (1453362 * p - 68038164480) * (1453362 * q - 68038164480) =
        68038164480 * (68038164480 + 1453362) - 1453362 * E := by
      have hE_le : 1453362 * E ≤ 68038164480 * (68038164480 + 1453362) := by
        have h1 : E ≤ 68038164480 * (p + q + 1) := by omega
        have h2 : 1453362 * p * q ≤ 68038164480 * (p + q + 1) := by omega
        have hq_le : q ≤ 2000000 := by
          by_contra! hbig
          have : 68038164480 * (p + q + 1) < 1453362 * p * q := by nlinarith
          omega
        nlinarith
      zify [hD1, hD2, hE_le]
      have hEz : (E : ℤ) + 1453362 * p * q = 68038164480 * (p + q + 1) := by exact_mod_cast hE
      linarith [show ((1453362 : ℤ) * p - 68038164480) * (1453362 * q - 68038164480) =
        1453362 * (1453362 * p * q - 68038164480 * (p + q + 1)) + 68038164480 * (68038164480 + 1453362) by ring]
    exact ⟨1453362 * q - 68038164480, hmul.symm⟩
  exact ⟨check_one 6 noBadE_ok.1, check_one 18 noBadE_ok.2.1, check_one 42 noBadE_ok.2.2⟩

private lemma isSubSum_mpq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpM : M4.Coprime p) (hqM : M4.Coprime q) (hpq : p < q)
    {a b c : ℕ} (ha : IsSubSum M4.divisors a) (hb : IsSubSum M4.divisors b)
    (hc : IsSubSum M4.divisors c) :
    IsSubSum (M4 * p * q).properDivisors (c + b * p + a * q) := by
  have hM0 : M4 ≠ 0 := by decide
  have hMp0 : M4 * p ≠ 0 := mul_ne_zero hM0 hp.ne_zero
  have hMpq0 : M4 * p * q ≠ 0 := mul_ne_zero hMp0 hq.ne_zero
  have hcpq : (M4 * p).Coprime q := Nat.Coprime.mul_left hqM ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq))
  obtain ⟨hsub1, hdisj1⟩ := divisors_mul_prime hM0 hp hpM
  obtain ⟨hsub2, hdisj2⟩ := divisors_mul_prime hMp0 hq hcpq
  have hdisj_all : Disjoint (M4.divisors ∪ M4.divisors.image (p * ·)) (M4.divisors.image (q * ·)) := by
    apply Disjoint.mono hsub1 (image_subset_image (fun d hd => hsub1 (mem_union_left _ hd))) hdisj2
  have hsub_prop : (M4.divisors ∪ M4.divisors.image (p * ·)) ∪ M4.divisors.image (q * ·) ⊆
      (M4 * p * q).properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    have hd_dvd : d ∣ M4 * p * q := by
      rw [mem_union] at hd
      rcases hd with h1 | h2
      · exact (Nat.mem_divisors.mp (hsub1 h1)).1.trans (dvd_mul_right _ q)
      · exact (Nat.mem_divisors.mp (hsub2 (mem_union_right _ (image_subset_image (fun x hx => hsub1 (mem_union_left _ hx)) h2)))).1
    refine ⟨hd_dvd, ?_⟩
    rw [mem_union, mem_union] at hd
    rcases hd with (h1 | h1) | h2
    · have hle : d ≤ M4 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp h1).1
      have : M4 < M4 * p * q := by nlinarith [hp.one_lt, hq.one_lt]
      omega
    · rw [mem_image] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      have hle : x ≤ M4 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx).1
      have : p * x ≤ M4 * p := by nlinarith
      have : M4 * p < M4 * p * q := by nlinarith [hp.one_lt, hq.one_lt]
      omega
    · rw [mem_image] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      have hle : x ≤ M4 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx).1
      have : q * x ≤ M4 * q := by nlinarith
      have : M4 * q < M4 * p * q := by nlinarith [hp.one_lt, hq.one_lt]
      omega
  have h1 := isSubSum_add_disjoint hdisj1 hc (isSubSum_image_mul p hp.pos hb)
  have h2 := isSubSum_add_disjoint hdisj_all h1 (isSubSum_image_mul q hq.pos ha)
  rw [mul_comm p b, mul_comm q a] at h2
  exact isSubSum_mono hsub_prop h2

private lemma pseudoperfect_of_subsum_excess {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hE : IsSubSum n.properDivisors ((∑ i ∈ n.properDivisors, i) - n)) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hE
  refine ⟨hn, n.properDivisors \ T, sdiff_subset, ?_⟩
  have h1 := Finset.sum_sdiff hT (f := id)
  unfold Nat.Abundant at hab
  simp only [id_eq] at h1 hsum
  omega

private lemma main_case {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p)
    (hp_lo : 60259 ≤ p) (hpq : p < q) (hbound : M4 * p * q < 10 ^ 21)
    (hweird : (M4 * p * q).Weird) : False := by
  have hM0 : M4 ≠ 0 := by decide
  have hMp0 : M4 * p ≠ 0 := mul_ne_zero hM0 hp.ne_zero
  have hn0 : 0 < M4 * p * q := Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  have hpM : M4.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h => by
    have : p ∣ 103 ∨ p ∣ 43 ∨ p ∣ 31 ∨ p ∣ 23 ∨ p ∣ 19 ∨ p ∣ 7 ∨ p ∣ 3 := by
      have hfac : M4 = 3 ^ 4 * 7 * 19 * 23 * 31 * 43 * 103 := by decide
      rw [hfac] at h
      rcases hp.dvd_mul.mp h with h | h103
      · rcases hp.dvd_mul.mp h with h | h43
        · rcases hp.dvd_mul.mp h with h | h31
          · rcases hp.dvd_mul.mp h with h | h23
            · rcases hp.dvd_mul.mp h with h | h19
              · rcases hp.dvd_mul.mp h with h3 | h7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hp.dvd_of_dvd_pow h3))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h23)))
          · exact Or.inr (Or.inr (Or.inl h31))
        · exact Or.inr (Or.inl h43)
      · exact Or.inl h103
    rcases hfac_c : this with h | h | h | h | h | h | h <;>
      exact absurd (Nat.le_of_dvd (by decide) h) (by omega)).symm
  have hqM : M4.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h => by
    have : q ∣ 103 ∨ q ∣ 43 ∨ q ∣ 31 ∨ q ∣ 23 ∨ q ∣ 19 ∨ q ∣ 7 ∨ q ∣ 3 := by
      have hfac : M4 = 3 ^ 4 * 7 * 19 * 23 * 31 * 43 * 103 := by decide
      rw [hfac] at h
      rcases hq.dvd_mul.mp h with h | h103
      · rcases hq.dvd_mul.mp h with h | h43
        · rcases hq.dvd_mul.mp h with h | h31
          · rcases hq.dvd_mul.mp h with h | h23
            · rcases hq.dvd_mul.mp h with h | h19
              · rcases hq.dvd_mul.mp h with h3 | h7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hq.dvd_of_dvd_pow h3))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h23)))
          · exact Or.inr (Or.inr (Or.inl h31))
        · exact Or.inr (Or.inl h43)
      · exact Or.inl h103
    rcases hfac_c : this with h | h | h | h | h | h | h <;>
      exact absurd (Nat.le_of_dvd (by decide) h) (by omega)).symm
  have hcpq : (M4 * p).Coprime q := Nat.Coprime.mul_left hqM ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq))
  have hsig : (M4 * p * q).divisors.sum id = 68038164480 * (p + 1) * (q + 1) := by
    rw [sum_divisors_mul_prime hMp0 hq hcpq, sum_divisors_mul_prime hM0 hp hpM, sum_M4]
  have hprop : ∑ i ∈ (M4 * p * q).properDivisors, i = 68038164480 * (p + 1) * (q + 1) - M4 * p * q := by
    have hnot : M4 * p * q ∉ (M4 * p * q).properDivisors := fun hm =>
      (lt_irrefl _) (Nat.mem_properDivisors.mp hm).2
    have hsum := Finset.sum_insert (f := id) hnot
    rw [Nat.insert_self_properDivisors hn0.ne'] at hsum
    simp only [id_eq] at hsum hsig
    omega
  have hab : (M4 * p * q).Abundant := hweird.1
  let E := (∑ i ∈ (M4 * p * q).properDivisors, i) - M4 * p * q
  have hE_pos : 0 < E := by unfold E; unfold Nat.Abundant at hab; omega
  have hE_eq : E + 1453362 * p * q = 68038164480 * (p + q + 1) := by
    have hMval : M4 = 34019808921 := by decide
    have hab' : M4 * p * q < ∑ i ∈ (M4 * p * q).properDivisors, i := hab
    have h1 : 68038164480 * (p + 1) * (q + 1) = 68038164480 * (p + q + 1) + 68038164480 * (p * q) := by ring
    have h2 : 34019808921 * p * q + 34019808921 * p * q = 68038164480 * (p * q) + 1453362 * p * q := by ring
    dsimp only [E]
    rw [hprop, hMval] at hab' ⊢
    omega
  have hp_hi : p ≤ 93633 := by
    by_contra! hbig
    have : 68038164480 * (p + q + 1) ≤ 1453362 * p * q := by nlinarith
    omega
  have hq_hi : q ≤ 487643 := by
    have hMval : M4 = 34019808921 := by decide
    rw [hMval] at hbound
    nlinarith
  have h6E : 6 ∣ E := by
    have h1 : 6 ∣ 1453362 * p * q := ⟨242227 * p * q, by ring⟩
    have h2 : 6 ∣ 68038164480 * (p + q + 1) := ⟨11339694080 * (p + q + 1), by ring⟩
    exact (Nat.dvd_add_iff_left h1).mpr (hE_eq ▸ h2)
  have hne := E_ne_bad hp_lo hp_hi hp_odd hpq hE_eq
  have hE_lt : E < 68038164434 * q := by nlinarith
  apply hweird.2
  apply pseudoperfect_of_subsum_excess hn0 hab
  change IsSubSum (M4 * p * q).properDivisors E
  by_cases hsmall : E ≤ 45
  · have hcases : E = 12 ∨ E = 24 ∨ E = 30 ∨ E = 36 := by omega
    have h := isSubSum_mpq hp hq hpM hqM hpq (isSubSum_zero _) (isSubSum_zero _) (cover_M4_small hcases)
    simpa using h
  by_cases hlow : E / q ≤ 46
  · have hE_le : E ≤ 33866568945 := by
      have hdm := Nat.div_add_mod E q
      have hmod := Nat.mod_lt E hq.pos
      nlinarith
    have h := isSubSum_mpq hp hq hpM hqM hpq (isSubSum_zero _) (isSubSum_zero _) (cover_M4 (by omega) hE_le)
    simpa using h
  -- Helper for 47 <= X / q <= 33866568945
  have solve_mid : ∀ X b : ℕ, 47 ≤ X / q → X / q ≤ 33866568945 → IsSubSum M4.divisors b →
      IsSubSum (M4 * p * q).properDivisors (X + b * p) := by
    intro X b hlo hhi hb
    have hdm := Nat.div_add_mod X q
    have hmod := Nat.mod_lt X hq.pos
    by_cases hrem : 46 ≤ X % q
    · have heq : X % q + b * p + X / q * q = X + b * p := by nlinarith
      rw [← heq]
      exact isSubSum_mpq hp hq hpM hqM hpq
        (cover_M4 (by omega) hhi) hb (cover_M4 hrem (by omega))
    · have heq : (X % q + q) + b * p + (X / q - 1) * q = X + b * p := by
        have h1 : (X / q - 1) * q + q = q * (X / q) := by
          have h2 : (X / q - 1 + 1) * q = X / q * q := by rw [Nat.sub_add_cancel (by omega)]
          linarith [Nat.add_mul (X / q - 1) 1 q]
        omega
      rw [← heq]
      exact isSubSum_mpq hp hq hpM hqM hpq
        (cover_M4 (by omega) (by omega)) hb (cover_M4 (by omega) (by omega))
  by_cases hmid : E / q ≤ 33866568945
  · have h := solve_mid E 0 (by omega) hmid (isSubSum_zero _)
    simpa using h
  by_cases hgap : E / q ≤ 34171595535
  · let B : ℕ := 2468418581
    have hB : IsSubSum M4.divisors B := cover_M4 (by decide) (by decide)
    have hdm := Nat.div_add_mod E q
    have hmod := Nat.mod_lt E hq.pos
    have hE_ge_mid : 33866568946 * q ≤ E := by
      have h0 : 33866568946 * q ≤ E / q * q := Nat.mul_le_mul_right q (by omega)
      have h1 : E / q * q = q * (E / q) := mul_comm _ _
      omega
    have hBp_le : B * p ≤ E := by
      have h1 : B * p ≤ B * q := Nat.mul_le_mul_left B hpq.le
      have h2 : B * q ≤ 33866568946 * q := Nat.mul_le_mul_right q (by decide)
      omega
    let E' := E - B * p
    have hE'lo : 47 ≤ E' / q := by
      rw [Nat.le_div_iff_mul_le hq.pos]
      have h1 : B * p ≤ B * q := Nat.mul_le_mul_left B hpq.le
      have h2 : (47 + B) * q ≤ 33866568946 * q := Nat.mul_le_mul_right q (by decide)
      have h3 : (47 + B) * q = 47 * q + B * q := Nat.add_mul 47 B q
      dsimp only [E']; omega
    have hE'hi : E' / q ≤ 33866568945 := by
      have h1 : E < 34171595536 * q := by
        have h1a : E / q * q ≤ 34171595535 * q := Nat.mul_le_mul_right q hgap
        have h1b : E / q * q = q * (E / q) := mul_comm _ _
        have h1c : 34171595535 * q + q = 34171595536 * q := by ring
        omega
      have h2 : 305026690 * q ≤ B * p := by
        have h2a : 305026690 * q ≤ 305026690 * 487643 := Nat.mul_le_mul_left _ hq_hi
        have h2b : B * 60259 ≤ B * p := Nat.mul_le_mul_left B hp_lo
        have h2c : 305026690 * 487643 ≤ B * 60259 := by decide
        omega
      have h3 : E' < 33866568846 * q := by
        have h3a : 33866568846 * q + 305026690 * q = 34171595536 * q := by ring
        dsimp only [E']; omega
      have h4 : E' / q * q ≤ E' := Nat.div_mul_le_self E' q
      by_contra! hgt
      have h5 : 33866568946 * q ≤ E' / q * q := Nat.mul_le_mul_right q hgt
      have h6 : 33866568846 * q ≤ 33866568946 * q := Nat.mul_le_mul_right q (by decide)
      omega
    have h := solve_mid E' B hE'lo hE'hi hB
    rwa [show E' + B * p = E by omega] at h
  · -- 34171595536 <= E / q <= 68038164433
    have hdm := Nat.div_add_mod E q
    have hmod := Nat.mod_lt E hq.pos
    have hhi : E / q ≤ 68038164433 := by
      by_contra! hgt
      have h1 : 68038164434 * q ≤ E / q * q := Nat.mul_le_mul_right q hgt
      have h2 : E / q * q = q * (E / q) := mul_comm _ _
      omega
    by_cases hrem : 46 ≤ E % q
    · have heq : E % q + 0 * p + E / q * q = E := by
        have h2 : E / q * q = q * (E / q) := mul_comm _ _
        omega
      rw [← heq]
      exact isSubSum_mpq hp hq hpM hqM hpq
        (cover_M4_high (by omega) (by omega)) (isSubSum_zero _) (cover_M4 hrem (by omega))
    · have heq : (E % q + q) + 0 * p + (E / q - 1) * q = E := by
        have h1 : (E / q - 1) * q + q = q * (E / q) := by
          have h2 : (E / q - 1 + 1) * q = E / q * q := by rw [Nat.sub_add_cancel (by omega)]
          linarith [Nat.add_mul (E / q - 1) 1 q]
        omega
      rw [← heq]
      exact isSubSum_mpq hp hq hpM hqM hpq
        (cover_M4_high (by omega) (by omega)) (isSubSum_zero _) (cover_M4 (by omega) (by omega))

end OddWeirdH3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hbound hweird _
  dsimp only [n] at hbound hweird
  rcases xs with _ | ⟨x0, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h3a, _, h3ex⟩, hxs⟩
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h7a, _, h7ex⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h19a, _, h19ex⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h23a, _, h23ex⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h31a, _, h31ex⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h43a, _, h43ex⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases hxs with _ | ⟨⟨_, h103a, _, h103ex⟩, hxs⟩
  cases hxs with | nil =>
  cases ys with
  | nil => simp at hlen
  | cons y1 ys1 =>
    cases ys1 with
    | nil => simp at hlen
    | cons y2 ys2 =>
      cases ys2 with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.foldr_cons, List.foldr_nil] at hys
        obtain ⟨hp_lo, _, hp_pr, hp_odd, ha_pos, hq_lo, _, hq_pr, _, hb_pos, _⟩ := hys
        have hxs_prod : (([x0, x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map
            fun (p, e) => p ^ e).prod = 34019808921 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
          rw [← h3a, ← h7a, ← h19a, ← h23a, ← h31a, ← h43a, ← h103a,
            ← h3ex rfl, ← h7ex rfl, ← h19ex rfl, ← h23ex rfl, ← h31ex rfl, ← h43ex rfl, ← h103ex rfl]
          ring
        rw [hxs_prod] at hbound hweird
        have hpq : y1.1 < y2.1 := by omega
        have ha1 : y1.2 = 1 := by
          by_contra! hne
          have h2 : 2 ≤ y1.2 := by omega
          have h1 : 60259 ^ 2 ≤ y1.1 ^ y1.2 :=
            (Nat.pow_le_pow_left hp_lo 2).trans (Nat.pow_le_pow_right (by omega) h2)
          have hq1 : 60259 ≤ y2.1 ^ y2.2 :=
            (by omega : 60259 ≤ y2.1).trans (Nat.le_self_pow (by omega) y2.1)
          have hmul : 34019808921 * 60259 ^ 2 * 60259 ≤ 34019808921 * y1.1 ^ y1.2 * y2.1 ^ y2.2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hq1
          norm_num at hmul hbound
          omega
        have hb1 : y2.2 = 1 := by
          by_contra! hne
          have h2 : 2 ≤ y2.2 := by omega
          have h1 : 60259 ≤ y1.1 ^ y1.2 :=
            hp_lo.trans (Nat.le_self_pow (by omega) y1.1)
          have hq2 : 60259 ^ 2 ≤ y2.1 ^ y2.2 :=
            (Nat.pow_le_pow_left (by omega : 60259 ≤ y2.1) 2).trans (Nat.pow_le_pow_right (by omega) h2)
          have hmul : 34019808921 * 60259 * 60259 ^ 2 ≤ 34019808921 * y1.1 ^ y1.2 * y2.1 ^ y2.2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hq2
          norm_num at hmul hbound
          omega
        rw [ha1, hb1, pow_one, pow_one] at hbound hweird
        exact OddWeirdH3.main_case hp_pr hq_pr hp_odd hp_lo hpq hbound hweird
