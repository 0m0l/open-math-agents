import OMAStatements.S_mo_371297

/-!
# Finite tests for pure bases

Write A(n,k) = n^(2^k) + (n+1)^(2^k). Removing the odd part of an
exponent shows that the dyadic tests suffice. For any positive base a,
the first K dyadic sums multiply to (a+1)^(2^K) - a^(2^K). Every larger
base congruent to a modulo this product fails primality in all K tests.
In particular the least positive base L(K) passing the finite sieve exists.

The reduction asks for two estimates on this explicit sequence. The first
asks that K/L(K) be unbounded. The second bounds k/L(k) only at stages
where a prime eliminates the current least base. If K exceeds that deadline
then L(K) survives forever. Conversely, a pure base bounds the nondecreasing
sequence L, so it stabilizes and both estimates follow.
-/

namespace OMA.R_mo_371297_R1

open OMA.S_mo_371297

theorem dyadic_sum_gt_one {a : ℕ} (ha : 0 < a) (k : ℕ) :
    1 < a ^ (2 ^ k) + (a + 1) ^ (2 ^ k) := by
  have h₁ := Nat.one_le_pow (2 ^ k) a ha
  have h₂ := Nat.one_le_pow (2 ^ k) (a + 1) (Nat.succ_pos a)
  omega

/-- Taking the odd part of a positive exponent gives a dyadic divisor. -/
theorem pure_iff_dyadic {n : ℕ} (hn : 0 < n) :
    Pure n ↔ ∀ k : ℕ, ¬ (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime := by
  constructor
  · exact fun h k => h (2 ^ k) (by positivity)
  · intro h d hd hp
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
    rw [pow_mul, pow_mul] at hp
    have hdiv := hm.nat_add_dvd_pow_add_pow (n ^ (2 ^ k)) ((n + 1) ^ (2 ^ k))
    have heq := (Nat.dvd_prime_two_le hp (dyadic_sum_gt_one hn k)).mp hdiv
    exact h k (heq ▸ hp)

/-- The product identity, written additively to avoid truncated subtraction. -/
theorem dyadic_product (a K : ℕ) :
    (∏ k ∈ Finset.range K, (a ^ (2 ^ k) + (a + 1) ^ (2 ^ k))) +
      a ^ (2 ^ K) = (a + 1) ^ (2 ^ K) := by
  induction K with
  | zero => simp [Nat.add_comm]
  | succ K ih =>
    rw [Finset.prod_range_succ, pow_succ 2 K, pow_mul, pow_mul]
    nlinarith only [congrArg (fun x : ℕ => x * (a ^ (2 ^ K) + (a + 1) ^ (2 ^ K))) ih]

/-- For fixed a and K, every positive multiple of the product gives a shift
to a new base passing all K tests. Multiples of q also preserve a modulo q. -/
theorem progression_survives {a : ℕ} (ha : 0 < a) (K : ℕ) {s : ℕ} (hs : 0 < s)
    (hmod : (a + 1) ^ (2 ^ K) - a ^ (2 ^ K) ∣ s) :
    ∀ k < K, ¬ ((a + s) ^ (2 ^ k) + (a + s + 1) ^ (2 ^ k)).Prime := by
  intro k hk hp
  have hprod := dyadic_product a K
  have hfactor := Finset.dvd_prod_of_mem
    (fun i : ℕ => a ^ (2 ^ i) + (a + 1) ^ (2 ^ i)) (Finset.mem_range.mpr hk)
  have hdiv : a ^ (2 ^ k) + (a + 1) ^ (2 ^ k) ∣ s := by
    apply dvd_trans hfactor
    rwa [← hprod, Nat.add_sub_cancel] at hmod
  have hcon := (Nat.add_modEq_left_iff (a := a)).mpr hdiv
  have hsum := (hcon.pow (2 ^ k)).add ((hcon.add_right 1).pow (2 ^ k))
  have hproper := Nat.pow_lt_pow_left (show a < a + s by omega) (show 2 ^ k ≠ 0 by positivity)
  have hle := Nat.pow_le_pow_left (show a + 1 ≤ a + s + 1 by omega) (2 ^ k)
  exact Nat.prime_def_lt'.mp hp |>.2 _ (dyadic_sum_gt_one ha k) (by omega)
    ((hsum.dvd_iff (dvd_refl _)).mpr (dvd_refl _))

theorem finite_survivor (K : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ k < K, ¬ (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime := by
  let s := (1 + 1 : ℕ) ^ (2 ^ K) - 1 ^ (2 ^ K)
  have hs : 0 < s := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by positivity))
  exact ⟨1 + s, by omega, progression_survives (a := 1) (by decide) K hs (dvd_refl _)⟩

theorem least_mono : Monotone (fun K => Nat.find (finite_survivor K)) := by
  intro i j hij
  obtain ⟨hn, h⟩ := Nat.find_spec (finite_survivor j)
  exact Nat.find_min' _ ⟨hn, fun k hk => h k (lt_of_lt_of_le hk hij)⟩

/-- The least finite witnesses attain arbitrarily large depth-to-base ratios. -/
def H1 : Prop := ∀ C : ℕ, ∃ K : ℕ, C * Nat.find (finite_survivor K) < K

/-- A prime that eliminates the least surviving base occurs by a linear
deadline in that base. Both the base and its primality test are finite. -/
def H2 : Prop := ∃ C : ℕ, ∀ k : ℕ,
  let n := Nat.find (finite_survivor k)
  (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime → k ≤ C * n

/-- Once the deadline has passed, the least surviving base is pure. -/
theorem pure_past_deadline {C K : ℕ}
    (deadline : ∀ k : ℕ, let n := Nat.find (finite_survivor k)
      (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime → k ≤ C * n)
    (hK : C * Nat.find (finite_survivor K) < K) :
    Pure (Nat.find (finite_survivor K)) := by
  let n := Nat.find (finite_survivor K)
  obtain ⟨hn, hprefix⟩ := Nat.find_spec (finite_survivor K)
  apply (pure_iff_dyadic hn).2
  by_contra! hbad
  let j := Nat.find hbad
  have hp : (n ^ (2 ^ j) + (n + 1) ^ (2 ^ j)).Prime := Nat.find_spec hbad
  have hKj : K ≤ j := by
    by_contra! hj
    exact hprefix j hj hp
  have heq : Nat.find (finite_survivor j) = n :=
    le_antisymm (Nat.find_min' _ ⟨hn, fun i hi => Nat.find_min hbad hi⟩) (least_mono hKj)
  have hd := deadline j
  dsimp only at hd
  rw [heq] at hd
  exact (Nat.not_lt_of_ge (hd hp)) (lt_of_lt_of_le hK hKj)

theorem main : H1 → H2 → type_of% @OMA.S_mo_371297.main := by
  intro h₁ ⟨C, deadline⟩
  obtain ⟨K, hK⟩ := h₁ C
  exact ⟨_, (Nat.find_spec (finite_survivor K)).1, pure_past_deadline deadline hK⟩

/-- A pure base forces stabilization of the sequence of least finite witnesses. -/
theorem stabilization_of_pure {a : ℕ} (ha : 0 < a) (h : Pure a) :
    ∃ K : ℕ, ∀ j ≥ K, Nat.find (finite_survivor j) = Nat.find (finite_survivor K) := by
  let L := fun K => Nat.find (finite_survivor K)
  have hbound : BddAbove (Set.range L) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Nat.find_min' _ ⟨ha, fun i _ => (pure_iff_dyadic ha).1 h i⟩
  obtain ⟨K, hK⟩ := Nat.sSup_mem (Set.range_nonempty L) hbound
  refine ⟨K, fun j hj => le_antisymm ?_ (least_mono hj)⟩
  change L j ≤ L K
  rw [hK]
  exact le_csSup hbound (Set.mem_range_self j)

/-- Both quantitative hypotheses are necessary as well as jointly sufficient. -/
theorem estimates_of_pure {a : ℕ} (ha : 0 < a) (h : Pure a) : H1 ∧ H2 := by
  constructor
  · intro C
    let K := C * a + 1
    have hle : Nat.find (finite_survivor K) ≤ a :=
      Nat.find_min' _ ⟨ha, fun i _ => (pure_iff_dyadic ha).1 h i⟩
    exact ⟨K, Nat.lt_succ_of_le (Nat.mul_le_mul_left C hle)⟩
  · obtain ⟨K, hK⟩ := stabilization_of_pure ha h
    refine ⟨K, fun j hp => ?_⟩
    by_cases hj : j < K
    · have hn := (Nat.find_spec (finite_survivor j)).1
      exact hj.le.trans (Nat.le_mul_of_pos_right K hn)
    · have heq := (hK (j + 1) (by omega)).trans (hK j (by omega)).symm
      have hnext := (Nat.find_spec (finite_survivor (j + 1))).2 j (Nat.lt_succ_self j)
      rw [heq] at hnext
      exact False.elim (hnext hp)

end OMA.R_mo_371297_R1
