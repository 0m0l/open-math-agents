import OMAStatements.S_oeis_a198472

-- Reduction oeis-a198472.R2 of the practical-number orbit conjecture.
-- Credit: @jmillertasirio

/-!
Both questions are about finite intervals of practical numbers. They use
neither the minimum defining q nor the orbit. For any practical p ≥ 633 congruent
to 6 modulo 12, H2 gives a right endpoint b. For the inputs farther from
b use H1. Thus the nearest split at each such input in [p,b] stays at or
below b. The first halving then lands below the original start, using
3q(n) ≤ 4n from n=633. The strict inequality at the join follows from
the residue of a rise. The small inputs use an independent finite argument.

Sums of two practical numbers were studied by Melfi (J. Number Theory 56,
1996). We construct balanced splits directly using coprime bases. The
separate reduction in #257667 motivated the question about the size
of both summands. This file uses only the original statement.
-/

namespace OMA.R_oeis_a198472_R2

open OMA.S_oeis_a198472 (IsPractical q a)

/-- A practical split within four times the integer square root on either side. -/
def H1 : Prop :=
  ∀ x : ℕ, 633 ≤ x → IsPractical x → x % 12 = 6 →
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧
      u ≤ x + 4 * Nat.sqrt x ∧ v ≤ x + 4 * Nat.sqrt x

/-- Find an endpoint with a common bound for splits in its last short interval. -/
def H2 : Prop :=
  ∀ p : ℕ, 633 ≤ p → IsPractical p → p % 12 = 6 →
    ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧
      ∀ x : ℕ, p ≤ x → x ≤ b → b < x + 4 * Nat.sqrt x →
        IsPractical x → x % 12 = 6 →
        ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

lemma member_bound {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) :
    d ≤ ∑ e ∈ s, e :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd

lemma digit_iff {m : ℕ} :
    (0 < m ∧ ∀ k, k < 2 * m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k) ↔ IsPractical m := by
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun k _ hk => h k (by omega)⟩
  rintro ⟨hm, h⟩
  have base : ∀ k, k ≤ m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k := by
    rintro (_ | k) hk
    · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
    exact h _ (by omega) hk
  refine ⟨hm, fun k hk => ?_⟩
  by_cases e : k < m
  · exact base k e.le
  obtain ⟨s, hs, eq⟩ := base (k - m) (by omega)
  have hms : m ∉ s := fun mem => by have := member_bound mem; omega
  refine ⟨insert m s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩) hs, ?_⟩
  rw [Finset.sum_insert hms, eq]
  omega

lemma ready_one : IsPractical 1 := by
  apply digit_iff.mp
  refine ⟨by decide, fun k hk => ?_⟩
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_refl _, by decide⟩),
    Finset.sum_singleton _ _⟩

/-- Use divisors below r for the remainder and multiples of r for the quotient. -/
theorem digit_extend {m r : ℕ} (hm : IsPractical m) (hr : 0 < r)
    (digits : ∀ k, k < r → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k) :
    IsPractical (m * r) := by
  apply digit_iff.mp
  have pos := Nat.mul_pos hm.1 hr
  refine ⟨pos, fun k hk => ?_⟩
  have rem := Nat.mod_lt k hr
  obtain ⟨s, hs, eqs⟩ := digits _ rem
  obtain ⟨t, ht, eqt⟩ := (digit_iff.mpr hm).2 (k / r)
    ((Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_assoc]))
  have disj : Disjoint s (t.image (fun d => r * d)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd he
    obtain ⟨e, hte, rfl⟩ := Finset.mem_image.mp he
    have low := Nat.le_mul_of_pos_right r (Nat.pos_of_mem_divisors (ht hte))
    have high := member_bound hd
    omega
  refine ⟨s ∪ t.image (fun d => r * d), ?_, ?_⟩
  · intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, pos.ne'⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hs hd)).1 _
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    rw [mul_comm m r]
    exact mul_dvd_mul_left _ (Nat.mem_divisors.mp (ht he)).1
  · rw [Finset.sum_union disj, Finset.sum_image, eqs, ← Finset.mul_sum, eqt]
    · exact Nat.mod_add_div _ _
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h

theorem digit_mul {m r : ℕ} (hm : IsPractical m) (hr : 0 < r) (le : r ≤ 2 * m) :
    IsPractical (m * r) :=
  digit_extend hm hr (fun k hk => (digit_iff.mpr hm).2 k (hk.trans_le le))

lemma ready_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => exact ready_one
  | succ a ih =>
    rw [pow_succ]
    exact digit_mul ih (by decide) (by have := ih.1; omega)

lemma ready_three_pow (b : ℕ) : IsPractical (2 * 3 ^ b) := by
  induction b with
  | zero => exact ready_two_pow 1
  | succ b ih =>
    rw [pow_succ, ← mul_assoc]
    exact digit_mul ih (by decide) (by
      have : 0 < 3 ^ b := by positivity
      omega)

/-- A positive representative, including the case of a zero residue. -/
lemma residue {A B : ℕ} (hA : 1 < A) (co : B.Coprime A) (z : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ≤ A ∧ B * v ≡ z [MOD A] := by
  obtain ⟨w, _, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime co hA
  have inv : B * w ≡ 1 [MOD A] := hw.trans (Nat.mod_eq_of_lt hA).symm
  have rep : B * (w * z % A) ≡ z [MOD A] := by
    calc
      _ ≡ B * (w * z) [MOD A] := (Nat.mod_modEq _ _).mul_left _
      _ ≡ z [MOD A] := by rw [← mul_assoc]; simpa using inv.mul_right z
  by_cases hz : w * z % A = 0
  · refine ⟨A, by omega, le_rfl, ?_⟩
    rw [hz, mul_zero] at rep
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans rep
  exact ⟨_, Nat.pos_of_ne_zero hz, (Nat.mod_lt _ (by omega : 0 < A)).le, rep⟩

/-- Split 2z using practical multiples of two coprime denominators. -/
theorem split_at {A B z : ℕ} (hA : 1 < A) (ra : IsPractical (2 * A)) (rb : IsPractical (2 * B))
    (co : B.Coprime A) (size : A ≤ 4 * B) (lo : A * B < z) (hi : z ≤ 4 * (A * A)) :
    ∃ x y : ℕ, 2 * A ≤ x ∧ 2 * B ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z := by
  obtain ⟨v, hv, vle, res⟩ := residue hA co z
  have small : B * v < z := lt_of_le_of_lt
    ((Nat.mul_le_mul_left B vle).trans_eq (mul_comm _ _)) lo
  obtain ⟨u, eu⟩ := (Nat.modEq_iff_dvd' small.le).mp res
  have sum : A * u + B * v = z := by omega
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at sum; omega
  have ule : u ≤ 2 * (2 * A) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [show A * (2 * (2 * A)) = 4 * (A * A) by ring]
    omega
  refine ⟨2 * A * u, 2 * B * v, Nat.le_mul_of_pos_right _ hu, Nat.le_mul_of_pos_right _ hv,
    (digit_mul ra hu ule), (digit_mul rb hv (by omega)), ?_⟩
  rw [mul_assoc, mul_assoc 2 B, ← mul_add, sum]

theorem large_split {z : ℕ} (hz : 16 ≤ z) :
    ∃ x y : ℕ, 6 ≤ x ∧ 6 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z ∧
      z < 9 * (y * y) ∧ z < x * x := by
  let a := Nat.log 4 z
  let A : ℕ := 2 ^ a
  have ha : 2 ≤ a := Nat.le_log_of_pow_le (by decide) hz
  have hA : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hsq : A * A = 4 ^ a := by rw [show 4 = (2 : ℕ) * 2 by rfl, mul_pow]
  have az : A * A ≤ z := hsq.trans_le (Nat.pow_log_le_self _ (by omega))
  have za : z < 4 * (A * A) := by
    rw [hsq, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let b := Nat.log 3 A
  let B : ℕ := 3 ^ b
  have hb : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using (show 3 ≤ A by omega))
  have hB : 3 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 3) hb
  have ble : B ≤ A := Nat.pow_log_le_self _ (by omega)
  have ab : A < 3 * B := by
    rw [mul_comm, ← show 3 ^ (b + 1) = B * 3 from pow_succ _ _]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have co : B.Coprime A := ((show Nat.Coprime 3 2 by decide).pow_left b).pow_right a
  have ba : B < A := lt_of_le_of_ne ble fun e => by
    rw [e, Nat.coprime_self] at co
    omega
  have lo := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ba (by omega : 0 < A)) az
  have ra : IsPractical (2 * A) := by rw [mul_comm]; exact ready_two_pow (a + 1)
  obtain ⟨x, y, hx, hy, px, py, sum⟩ :=
    split_at (by omega : 1 < A) ra (ready_three_pow b) co (by omega) lo za.le
  refine ⟨x, y, by omega, by omega, px, py, sum, ?_, ?_⟩
  · nlinarith [Nat.mul_self_le_mul_self (show 2 * A ≤ 3 * y by omega)]
  · nlinarith [Nat.mul_self_le_mul_self hx]

/-- A pair avoiding 1 and 2, for every midpoint from 6 onwards. -/
theorem pair {z : ℕ} (hz : 6 ≤ z) :
    ∃ x y : ℕ, 4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z := by
  by_cases h : 16 ≤ z
  · obtain ⟨x, y, hx, hy, px, py, eq, _⟩ := large_split h
    exact ⟨x, y, by omega, by omega, px, py, eq⟩
  by_cases e : z = 6
  · have p : IsPractical 6 := (ready_three_pow 1)
    exact ⟨6, 6, by decide, by decide, p, p, by omega⟩
  obtain ⟨x, y, hx, hy, px, py, eq⟩ := split_at (z := z) (by decide : 1 < 2)
    (ready_two_pow 2) (ready_three_pow 1) (by decide : Nat.Coprime 3 2)
    (by decide) (by omega) (by omega)
  exact ⟨x, y, hx, by omega, px, py, eq⟩

/-- At a midpoint z, choose the closest representative of a residue class
of possible second coordinates. -/
theorem balanced {A B z : ℕ} (hA : 1 < A) (hB : 1 < B)
    (ra : IsPractical (2 * A)) (rb : IsPractical (2 * B)) (co : B.Coprime A)
    (small : A * B < z)
    (left : z + A * B ≤ 8 * (A * A)) (right : z + A * B ≤ 8 * (B * B)) :
    ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧ x + y = 2 * z ∧
      x ≤ z + A * B ∧ y ≤ z + A * B := by
  let t := (z - A * B) / (2 * B)
  have bot : 2 * B * t ≤ z - A * B := Nat.mul_div_le _ _
  have top : z - A * B < 2 * B * t + 2 * B := by
    have h := Nat.mod_add_div (z - A * B) (2 * B)
    have := Nat.mod_lt (z - A * B) (by omega : 0 < 2 * B)
    unfold t
    omega
  rw [mul_assoc] at bot top
  obtain ⟨w, hw, wa, hwz⟩ := residue hA co (z - B * t)
  let v := t + w
  have hv : 0 < v := lt_of_lt_of_le hw (Nat.le_add_left _ _)
  have hvz : B * v ≡ z [MOD A] := by
    have h := hwz.add_left (B * t)
    rw [Nat.add_sub_of_le (show B * t ≤ z by omega), ← Nat.left_distrib] at h
    exact h
  have lower : z ≤ 2 * (B * v) + A * B := by
    have := Nat.le_mul_of_pos_right B hw
    unfold v
    rw [mul_add]
    omega
  have upper : 2 * (B * v) ≤ z + A * B := by
    have := Nat.mul_le_mul_left B wa
    unfold v
    rw [mul_add]
    rw [mul_comm B A] at this
    omega
  have bv : B * v < z := by omega
  obtain ⟨u, eu⟩ := (Nat.modEq_iff_dvd' bv.le).mp hvz
  have sum : A * u + B * v = z := by omega
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at sum; omega
  have leu : u ≤ 2 * (2 * A) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [show A * (2 * (2 * A)) = 4 * (A * A) by ring]
    omega
  have lev : v ≤ 2 * (2 * B) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B)
    rw [show B * (2 * (2 * B)) = 4 * (B * B) by ring]
    omega
  refine ⟨2 * A * u, 2 * B * v, (digit_mul ra hu leu), (digit_mul rb hv lev), ?_⟩
  rw [mul_assoc, mul_assoc 2 B]
  omega

theorem q_comp {x y n : ℕ} (px : IsPractical x) (py : IsPractical y)
    (eq : x + y = 2 * (n + 1)) :
    n < q n ∧ q n ≤ max x y ∧ IsPractical (q n) ∧ IsPractical (2 * (n + 1) - q n) := by
  let S := {k | n < k ∧ k < 2 * (n + 1) ∧ IsPractical k ∧ IsPractical (2 * (n + 1) - k)}
  have xp := px.1
  have yp := py.1
  have ms : max x y ∈ S := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact ⟨by omega, by omega, py, by rwa [show 2 * (n + 1) - y = x by omega]⟩
    rw [max_eq_left h]
    exact ⟨by omega, by omega, px, by rwa [show 2 * (n + 1) - x = y by omega]⟩
  have good : q n ∈ S := Nat.sInf_mem ⟨_, ms⟩
  exact ⟨good.1, Nat.sInf_le ms, good.2.2⟩

lemma q_ready {n : ℕ} (hn : 4 ≤ n) :
    n < q n ∧ q n < 2 * n ∧ IsPractical (q n) ∧ IsPractical (2 * (n + 1) - q n) := by
  have h : ∃ x y, 4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * (n + 1) := by
    by_cases e : n = 4
    · exact ⟨4, 6, by decide, by decide, (ready_two_pow 2),
        (ready_three_pow 1), by omega⟩
    exact pair (by omega)
  obtain ⟨x, y, hx, hy, px, py, eq⟩ := h
  obtain ⟨lt, le, ps⟩ := q_comp px py eq
  exact ⟨lt, by omega, ps⟩

theorem q_close {A B n : ℕ} (hA : 1 < A) (hB : 1 < B)
    (ra : IsPractical (2 * A)) (rb : IsPractical (2 * B)) (co : B.Coprime A)
    (lo : 3 * (A * B) + 3 ≤ n) (left : n + 1 + A * B ≤ 8 * (A * A))
    (right : n + 1 + A * B ≤ 8 * (B * B)) : 3 * q n ≤ 4 * n := by
  obtain ⟨x, y, px, py, eq, hx, hy⟩ := balanced hA hB ra rb co (by omega) left right
  obtain ⟨_, le, _⟩ := q_comp px py eq
  omega

lemma ready_extend {m r : ℕ} (h : IsPractical (2 * m)) (hr : 0 < r) (le : r ≤ 4 * m) :
    IsPractical (2 * (m * r)) := by
  rw [← mul_assoc]
  exact digit_mul h hr (by omega)

lemma scale_two {n : ℕ} (hn : 3075 ≤ n) :
    ∃ A : ℕ, 1 < A ∧ IsPractical (2 * A) ∧ Nat.Coprime 105 A ∧
      3 * (A * A) + 3 ≤ n ∧ n + 1 ≤ 6 * (A * A) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases high : 12300 ≤ n
    · obtain ⟨A, ha, r, co, lo, hi⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨A * 2, by omega, ready_extend r (by decide) (by omega),
        co.mul_right (by decide), ?_⟩
      rw [show A * 2 * (A * 2) = 4 * (A * A) by ring]
      omega
    have base : IsPractical (2 * 4) := ready_two_pow 3
    by_cases first : n < 6144
    · exact ⟨32, by decide, ready_two_pow 6, by decide, by omega, by omega⟩
    by_cases second : n < 11616
    · exact ⟨44, by decide, ready_extend (r := 11) base (by decide) (by decide),
        by decide, by omega, by omega⟩
    exact ⟨52, by decide, ready_extend (r := 13) base (by decide) (by decide),
      by decide, by omega, by omega⟩

lemma scale_three {n : ℕ} (hn : 6078 ≤ n) :
    ∃ B : ℕ, 1 < B ∧ IsPractical (2 * B) ∧ (∃ i : ℕ, B ∣ 105 ^ i) ∧
      3 * (B * B) + 3 ≤ n ∧ n + 1 ≤ 6 * (B * B) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases high : 54702 ≤ n
    · obtain ⟨B, hb, r, ⟨i, hi⟩, lo, up⟩ := ih (n / 9) (by omega) (by omega)
      refine ⟨B * 3, by omega, ready_extend r (by decide) (by omega),
        ⟨i + 1, by rw [pow_succ]; exact Nat.mul_dvd_mul hi (by decide)⟩, ?_⟩
      rw [show B * 3 * (B * 3) = 9 * (B * B) by ring]
      omega
    have base : IsPractical (2 * 9) := ready_three_pow 2
    by_cases first : n < 12150
    · exact ⟨45, by decide, ready_extend (r := 5) base (by decide) (by decide),
        ⟨2, by decide⟩, by omega, by omega⟩
    by_cases second : n < 23814
    · exact ⟨63, by decide, ready_extend (r := 7) base (by decide) (by decide),
        ⟨2, by decide⟩, by omega, by omega⟩
    by_cases third : n < 39366
    · exact ⟨81, by decide, ready_three_pow 4, ⟨4, by decide⟩, by omega, by omega⟩
    have t : IsPractical (2 * 15) := ready_extend (m := 3) (r := 5)
      (ready_three_pow 1) (by decide) (by decide)
    exact ⟨105, by decide, ready_extend (r := 7) t (by decide) (by decide),
      ⟨1, by decide⟩, by omega, by omega⟩

lemma q_far {n : ℕ} (hn : 6078 ≤ n) : 3 * q n ≤ 4 * n := by
  obtain ⟨A, ha, ra, ca, la, ua⟩ := scale_two (by omega : 3075 ≤ n)
  obtain ⟨B, hb, rb, ⟨i, di⟩, lb, ub⟩ := scale_three hn
  have lo : 3 * (A * B) + 3 ≤ n := by
    rcases le_total A B with h | h
    · have := Nat.mul_le_mul_right B h
      omega
    have := Nat.mul_le_mul_left A h
    omega
  exact q_close ha hb ra rb (Nat.Coprime.of_dvd_left di (ca.pow_left i)) lo (by omega) (by omega)

/-- A global one-step bound, including starts of either parity. -/
theorem q_bound {n : ℕ} (hn : 633 ≤ n) : 3 * q n ≤ 4 * n := by
  by_cases tail : 6078 ≤ n
  · exact q_far tail
  have h2 : IsPractical (2 * 2) := ready_two_pow 2
  have h3 : IsPractical (2 * 3) := ready_three_pow 1
  have h4 : IsPractical (2 * 4) := ready_two_pow 3
  have h14 : IsPractical (2 * 14) := ready_extend (r := 7) h2 (by decide) (by decide)
  have h15 : IsPractical (2 * 15) := ready_extend (r := 5) h3 (by decide) (by decide)
  have h20 : IsPractical (2 * 20) := ready_extend (r := 5) h4 (by decide) (by decide)
  have h21 : IsPractical (2 * 21) := ready_extend (r := 7) h3 (by decide) (by decide)
  have h28 : IsPractical (2 * 28) := ready_extend (r := 7) h4 (by decide) (by decide)
  have h33 : IsPractical (2 * 33) := ready_extend (r := 11) h3 (by decide) (by decide)
  have h40 : IsPractical (2 * 40) := ready_extend (r := 10) h4 (by decide) (by decide)
  by_cases a : n < 1358
  · exact q_close (A := 15) (B := 14) (by decide) (by decide) h15 h14
      (by decide) (by omega) (by omega) (by omega)
  by_cases b : n < 2780
  · exact q_close (A := 21) (B := 20) (by decide) (by decide) h21 h20
      (by decide) (by omega) (by omega) (by omega)
  by_cases c : n < 5348
  · exact q_close (A := 33) (B := 28) (by decide) (by decide) h33 h28
      (by decide) (by omega) (by omega) (by omega)
  exact q_close (A := 40) (B := 33) (by decide) (by decide) h40 h33
    (by decide) (by omega) (by omega) (by omega)

lemma even_practical {x : ℕ} (p : IsPractical x) (hx : 2 ≤ x) : 2 ∣ x := by
  obtain ⟨s, sub, sm⟩ := p.2 2 (by decide) hx
  by_contra h
  have ss : s ⊆ {1} := by
    intro d mem
    have pos := Nat.pos_of_mem_divisors (sub mem)
    have ne : d ≠ 2 := fun e => h (e ▸ Nat.dvd_of_mem_divisors (sub mem))
    have := member_bound mem
    exact Finset.mem_singleton.mpr (by omega)
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  simp [sm] at le

lemma mod_practical {x : ℕ} (p : IsPractical x) (hx : 4 ≤ x) (h : ¬ 4 ∣ x) :
    x % 12 = 6 := by
  have two := even_practical p (by omega)
  suffices three : 3 ∣ x by omega
  by_contra bad
  obtain ⟨s, sub, sm⟩ := p.2 4 (by decide) hx
  have ss : s ⊆ {1, 2} := by
    intro d mem
    have pos := Nat.pos_of_mem_divisors (sub mem)
    have dvd := Nat.dvd_of_mem_divisors (sub mem)
    have ne3 : d ≠ 3 := fun e => bad (e ▸ dvd)
    have ne4 : d ≠ 4 := fun e => h (e ▸ dvd)
    have := member_bound mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  norm_num [sm] at le

lemma a_cases {n : ℕ} (hn : 4 ≤ n) :
    (4 ∣ q n ∧ a n = q n / 2 ∧ 4 ≤ a n ∧ 2 ∣ a n ∧ a n < n) ∨
    (a n = q n ∧ n < a n ∧ IsPractical (a n) ∧ a n % 12 = 6) := by
  obtain ⟨lt, gt, px, _⟩ := q_ready hn
  by_cases d : 4 ∣ q n
  · left
    rw [a, if_pos d]
    omega
  right
  rw [a, if_neg d]
  exact ⟨rfl, lt, px, mod_practical px (by omega) d⟩

lemma a_even {n : ℕ} (hn : 4 ≤ n) : 4 ≤ a n ∧ 2 ∣ a n := by
  rcases a_cases hn with ⟨_, _, lo, ev, _⟩ | ⟨_, lt, _, res⟩
  · exact ⟨lo, ev⟩
  omega

lemma exceptional : ¬ IsPractical 222 := by
  intro p
  obtain ⟨s, sub, sm⟩ := p.2 13 (by decide) (by decide)
  have ss : s ⊆ {1, 2, 3, 6} := by
    intro d mem
    have lo := Nat.pos_of_mem_divisors (sub mem)
    have dvd := Nat.dvd_of_mem_divisors (sub mem)
    have hi : d ≤ 13 := (member_bound mem).trans_eq sm
    interval_cases d <;> first | decide | norm_num at dvd
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  norm_num [sm] at le

lemma seventy_eight : IsPractical 78 := by
  apply digit_extend (m := 6) (r := 13) (ready_three_pow 1) (by decide)
  intro k hk
  by_cases lt : k < 12
  · exact (digit_iff.mpr (ready_three_pow 1)).2 k lt
  have e : k = 12 := by omega
  subst k
  exact ⟨{1, 2, 3, 6}, by decide, by decide⟩

/-- Ten bases suffice to exhibit the small pairs, together with 78. -/
lemma short_ready {x : ℕ} (h : (
    x == 78 || [6, 8, 12, 16, 18, 20, 28, 30, 54, 66].any fun m =>
        0 < x && x % m == 0 && x ≤ 2 * m * m) = true) : IsPractical x := by
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨m, hm, ⟨⟨lo, div⟩, hi⟩⟩
  · exact h.symm ▸ seventy_eight
  have r : IsPractical m := by
    have p6 : IsPractical 6 := ready_three_pow 1
    have p8 : IsPractical 8 := ready_two_pow 3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p6
    · exact p8
    · exact digit_mul p6 (r := 2) (by decide) (by decide)
    · exact ready_two_pow 4
    · exact ready_three_pow 2
    · exact digit_mul (ready_two_pow 2) (r := 5) (by decide) (by decide)
    · exact digit_mul (ready_two_pow 2) (r := 7) (by decide) (by decide)
    · exact digit_mul p6 (r := 5) (by decide) (by decide)
    · exact ready_three_pow 3
    exact digit_mul p6 (r := 11) (by decide) (by decide)
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero div
  have pos : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at lo; omega
  rw [mul_comm (2 * m)] at hi
  exact (digit_mul r pos (Nat.le_of_mul_le_mul_left hi r.1))

lemma down_now {n L : ℕ} (hn : 4 ≤ n) (d : 4 ∣ q n) (le : q n < 2 * L) :
    ∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < L := by
  have lt : a n < L := by rw [a, if_pos d]; omega
  exact ⟨1, (a_even hn).1, lt⟩

lemma go_up {n L : ℕ} (_lt : n < a n)
    (step : ∃ j : ℕ, 4 ≤ a^[j] (a n) ∧ a^[j] (a n) < L) :
    ∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < L := by
  obtain ⟨j, h⟩ := step
  exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact h⟩

lemma through_cap {l h b n : ℕ}
    (c : (let short : ℕ → Bool := fun x =>
             x == 78 || [6, 8, 12, 16, 18, 20, 28, 30, 54, 66].any fun m =>
                 0 < x && x % m == 0 && x ≤ 2 * m * m
          (List.range b).all fun n =>
              if l ≤ n ∧ (n ≤ h ∨ (n % 12 = 6 ∧ n ≠ 222)) then
                (List.range (b - n - 1)).any fun j =>
                  short (n + j + 1) && short (n + 1 - j)
              else true) = true) (base : 4 ≤ l)
    (hi : h < b) (sz : b ≤ 2 * l) (lo : l ≤ n) (hn : n ≤ h) :
    (∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < n) := by
  suffices aux : ∀ t x : ℕ, b - x = t → n ≤ x → x < b →
      (x ≤ h ∨ (x % 12 = 6 ∧ x ≠ 222)) → (∃ j : ℕ, 4 ≤ a^[j] x ∧ a^[j] x < n) by
    exact aux _ n rfl le_rfl (by omega) (.inl hn)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x xt start xb ok
    have bound : q x < b := by
      have hh := List.all_eq_true.mp c x (List.mem_range.mpr xb)
      simp only [if_pos (show l ≤ x ∧ (x ≤ h ∨ (x % 12 = 6 ∧ x ≠ 222))
        from ⟨by omega, ok⟩)] at hh
      obtain ⟨j, jlt, bits⟩ := List.any_eq_true.mp hh
      have lt := List.mem_range.mp jlt
      obtain ⟨px, py⟩ := Bool.and_eq_true _ _ |>.mp bits
      have pos := (short_ready py).1
      have eq : x + j + 1 + (x + 1 - j) = 2 * (x + 1) := by omega
      have le := (q_comp (short_ready px) (short_ready py) eq).2.1
      omega
    rcases a_cases (by omega : 4 ≤ x) with ⟨d, _⟩ | ⟨eq, lt, p, res⟩
    · exact down_now (by omega) d (by omega)
    have ne : a x ≠ 222 := fun e => exceptional (e ▸ p)
    exact go_up lt (ih (b - a x) (by omega) (a x) rfl (by omega) (by omega)
      (.inr ⟨res, ne⟩))

set_option maxHeartbeats 3000000 in
/-- The finite part uses only upper bounds on q, without computing its minimum. -/
theorem small_drop {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 632) :
    (∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < n) := by
  by_cases h0 : n ≤ 6
  · exact through_cap (l := 5) (h := 6) (b := 10) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : n ≤ 8
  · exact through_cap (l := 7) (h := 8) (b := 14) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : n ≤ 10
  · exact through_cap (l := 9) (h := 10) (b := 18) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : n ≤ 18
  · exact through_cap (l := 11) (h := 18) (b := 22) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : n ≤ 32
  · exact through_cap (l := 19) (h := 32) (b := 38) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : n ≤ 58
  · exact through_cap (l := 33) (h := 58) (b := 66) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : n ≤ 82
  · exact through_cap (l := 59) (h := 82) (b := 90) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : n ≤ 118
  · exact through_cap (l := 83) (h := 118) (b := 138) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : n ≤ 218
  · exact through_cap (l := 119) (h := 218) (b := 234) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : n ≤ 398
  · exact through_cap (l := 219) (h := 398) (b := 426) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  exact through_cap (l := 399) (h := 632) (b := 738) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)

/-- A barrier gives descent after the first halving, starting one step before p. -/
theorem descent_of_barrier {n p b : ℕ} (hn : 633 ≤ n)
    (hp : a n = p) (rise : n < p) (h :
    p ≤ b ∧ 2 * b ≤ 3 * p ∧ ∀ x, p ≤ x → x ≤ b → IsPractical x → x % 12 = 6 →
        ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b) : (∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < n) := by
  obtain ⟨pb, scale, split⟩ := h
  rcases a_cases (by omega : 4 ≤ n) with ⟨_, _, _, _, _⟩ | ⟨eq, _, pp, pm⟩
  · omega
  have qb := q_bound hn
  have bl : b < 2 * n := by omega
  apply go_up (by omega)
  suffices aux : ∀ t x, b - x = t → p ≤ x → x ≤ b →
      IsPractical x → x % 12 = 6 → (∃ j : ℕ, 4 ≤ a^[j] x ∧ a^[j] x < n) by
    exact aux _ (a n) rfl (by omega) (by omega) pp pm
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x xt px xb rx mod
    obtain ⟨u, v, pu, pv, sum, ub, vb⟩ := split x px xb rx mod
    have qx := (q_comp pu pv sum).2.1
    rcases a_cases (by omega : 4 ≤ x) with ⟨d, _⟩ | ⟨qe, lt, pt, mt⟩
    · exact down_now (by omega) d (by omega)
    exact go_up lt (ih (b - a x) (by omega) (a x) rfl (by omega) (by omega) pt mt)

theorem barrier_of_splits (h₁ : H1) (h₂ : H2) {p : ℕ}
    (hp : 633 ≤ p) (pp : IsPractical p) (mp : p % 12 = 6) :
    ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧ ∀ x, p ≤ x → x ≤ b → IsPractical x → x % 12 = 6 →
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b := by
  obtain ⟨b, pb, bp, e⟩ := h₂ p hp pp mp
  refine ⟨b, pb, bp, ?_⟩
  intro x px xb rx mx
  by_cases t : b < x + 4 * Nat.sqrt x
  · exact e x px xb t rx mx
  obtain ⟨u, v, pu, pv, eq, lo, hi⟩ := h₁ x (by omega) rx mx
  exact ⟨u, v, pu, pv, eq, by omega, by omega⟩

theorem first_drop (h₁ : H1) (h₂ : H2) {n : ℕ}
    (lo : 5 ≤ n) : (∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < n) := by
  by_cases base : n ≤ 632
  · exact small_drop lo base
  rcases a_cases (by omega : 4 ≤ n) with ⟨d, _⟩ | ⟨_, up, pr, mm⟩
  · exact down_now (by omega) d (q_ready (by omega : 4 ≤ n)).2.1
  obtain ⟨b, hb⟩ := barrier_of_splits h₁ h₂ (by omega : 633 ≤ a n) pr mm
  exact descent_of_barrier (by omega) rfl up hb

theorem reach_of_drop (B : ℕ) (drops : ∀ n : ℕ, 5 ≤ n → n ≤ B → (∃ j : ℕ, 4 ≤ a^[j] n ∧ a^[j] n < n))
    {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ B) : ∃ j : ℕ, a^[j] n = 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 4
    · exact ⟨0, e⟩
    obtain ⟨j, low, lt⟩ := drops n (by omega) hi
    obtain ⟨k, hk⟩ := ih _ lt low (by omega)
    exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩

theorem small_all {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 632) :
    ∃ j : ℕ, a^[j] n = 4 :=
  reach_of_drop 632 (fun _ h e => small_drop h e) lo hi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198472.main := by
  intro h₁ h₂ m hm
  exact reach_of_drop m (fun _ lo _ => first_drop h₁ h₂ lo) hm le_rfl

end OMA.R_oeis_a198472_R2
