import OMAStatements.S_oeis_a355920

/-!
OEIS A355920. An exceptional prime at exponent n is already exceptional at
d = gcd(n, p - 1). Starting there, lift along one prime factor at a time until
the exponent is n. It then suffices to maximize among primes in the single
progression 1 modulo n. Seed exponents reduce to the primes and four.
-/

-- Credit: @YizhiJiao
namespace OMA.R_oeis_a355920_R1

open OMA.S_oeis_a355920

theorem powerRange_gcd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    Set.range (fun x : ZMod p => x ^ n) =
      Set.range (fun x : ZMod p => x ^ n.gcd (p - 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n (p - 1)
    exact ⟨x ^ k, by dsimp; rw [← pow_mul, Nat.mul_comm k, ← hk]⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simp [hn.ne', (Nat.gcd_pos_of_pos_left _ hn).ne']⟩
    let u : (ZMod p)ˣ := Units.mk0 x hx
    have h := congrArg (fun i : ℤ => u ^ i) (Nat.gcd_eq_gcd_ab n (p - 1))
    rw [zpow_add, zpow_mul' u (n : ℤ), zpow_mul u ((p - 1 : ℕ) : ℤ),
      zpow_natCast, zpow_natCast, zpow_natCast,
      ZMod.units_pow_card_sub_one_eq_one, one_zpow, mul_one] at h
    exact ⟨↑(u ^ n.gcdA (p - 1)), congrArg Units.val h.symm⟩

theorem missing_gcd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (r : ZMod p) :
    (∀ x y : ZMod p, x ^ n + y ^ n ≠ r) ↔
      (∀ x y : ZMod p, x ^ n.gcd (p - 1) + y ^ n.gcd (p - 1) ≠ r) := by
  have transport (a b : ℕ)
      (h : Set.range (fun x : ZMod p => x ^ a) = Set.range (fun x : ZMod p => x ^ b))
      (ha : ∀ x y : ZMod p, x ^ a + y ^ a ≠ r) (x y : ZMod p) :
      x ^ b + y ^ b ≠ r := by
    have pre (z : ZMod p) : ∃ w : ZMod p, w ^ a = z ^ b := by
      change z ^ b ∈ Set.range (fun w : ZMod p => w ^ a)
      rw [h]
      exact ⟨z, rfl⟩
    obtain ⟨x', hx⟩ := pre x
    obtain ⟨y', hy⟩ := pre y
    simpa only [hx, hy] using ha x' y'
  exact ⟨transport _ _ (powerRange_gcd hn hp), transport _ _ (powerRange_gcd hn hp).symm⟩

theorem three_le_gcd_of_missing {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (r : ZMod p) (hr : ∀ x y : ZMod p, x ^ n + y ^ n ≠ r) :
    3 ≤ n.gcd (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (missing_gcd hn hp r).mp hr
  have hd := Nat.gcd_pos_of_pos_left (p - 1) hn
  by_contra! hsmall
  have hcases : n.gcd (p - 1) = 1 ∨ n.gcd (p - 1) = 2 := by omega
  rcases hcases with h1 | h2
  · exact h r 0 (by simp [h1])
  · obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p r
    exact h x y (by simpa only [h2] using hxy)

/-- When the number of unordered pairs of potential power values is smaller than the
field, some residue is missing. -/
theorem missing_of_choose_lt {p n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hk : 0 < k) (hpk : n * k = p - 1) (hsmall : (k + 2).choose 2 < p) :
    ∃ r : ZMod p, ∀ x y : ZMod p, x ^ n + y ^ n ≠ r := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let roots := Polynomial.nthRoots k (1 : ZMod p)
  let values : Finset (ZMod p) := insert 0 roots.toFinset
  have hmem (x : ZMod p) : x ^ n ∈ values := by
    by_cases hx : x = 0
    · simp [values, hx, Nat.ne_of_gt hn]
    · apply Finset.mem_insert_of_mem
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots hk).mpr
      rw [← pow_mul, hpk]
      exact ZMod.pow_card_sub_one_eq_one hx
  have hcard : values.card ≤ k + 1 := by
    have h1 := Finset.card_insert_le (0 : ZMod p) roots.toFinset
    have h2 := Multiset.toFinset_card_le roots
    have h3 := Polynomial.card_nthRoots k (1 : ZMod p)
    dsimp [values, roots] at *
    omega
  let addPair : Sym2 (ZMod p) → ZMod p := Sym2.lift ⟨(· + ·), add_comm⟩
  let sums := values.sym2.image addPair
  have hsum : sums.card < p := by
    calc
      sums.card ≤ values.sym2.card := Finset.card_image_le
      _ = (values.card + 1).choose 2 := Finset.card_sym2 _
      _ ≤ (k + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
      _ < p := hsmall
  have hex : ∃ r : ZMod p, r ∉ sums := by
    by_contra! h
    have he : sums = Finset.univ := Finset.eq_univ_of_forall h
    simp [he, ZMod.card] at hsum
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, fun x y h => hr ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨Sym2.mk (x ^ n) (y ^ n), Finset.mk_mem_sym2_iff.mpr ⟨hmem x, hmem y⟩, h⟩

/-- Bound the exceptional primes within the single progression attached to the exponent. -/
def H1 : Prop := ∀ d : ℕ, 3 ≤ d →
  BddAbove {p : ℕ | p ∈ exceptionalPrimes d ∧ d ∣ p - 1}

/-- A seed is required only for prime exponents. Exponent four is handled below. -/
def H2 : Prop := ∀ d : ℕ, d.Prime → 3 ≤ d → (exceptionalPrimes d).Nonempty

/-- Passing from d to one prime multiple, replace an exceptional prime that leaves
the progression by a larger exceptional prime in the new progression. -/
def H3 : Prop := ∀ d ℓ p : ℕ, 3 ≤ d → ℓ.Prime →
  p ∈ exceptionalPrimes d → d ∣ p - 1 → ¬ (ℓ * d) ∣ p - 1 →
  ∃ w : ℕ, p < w ∧ w ∈ exceptionalPrimes (ℓ * d) ∧ (ℓ * d) ∣ w - 1

lemma exceptional_mul {d p : ℕ} (hp : p ∈ exceptionalPrimes d) (a : ℕ) :
    p ∈ exceptionalPrimes (a * d) := by
  obtain ⟨hprime, r, hmiss⟩ := hp
  exact ⟨hprime, r, fun x y h => hmiss (x ^ a) (y ^ a) (by simpa only [pow_mul] using h)⟩

lemma seed_four : (exceptionalPrimes 4).Nonempty := by
  exact ⟨5, by norm_num, missing_of_choose_lt (n := 4) (k := 1)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)⟩

lemma seed_all (h : H2) (n : ℕ) (hn : 3 ≤ n) : (exceptionalPrimes n).Nonempty := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul q a hq ih =>
    by_cases ha : 3 ≤ a
    · obtain ⟨p,hp⟩ := ih ha
      exact ⟨p, exceptional_mul hp q⟩
    have hc : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · simp at hn
    · simpa using h q hq (by simpa using hn)
    · by_cases hq2 : q = 2
      · subst q
        exact seed_four
      · have hq3 : 3 ≤ q := by have := hq.two_le; omega
        obtain ⟨p, hp⟩ := h q hq hq3
        exact ⟨p, by simpa only [Nat.mul_comm 2 q] using exceptional_mul hp 2⟩

lemma lift_along_factors (h : H3) {d p : ℕ} (hd : 3 ≤ d)
    (hp : p ∈ exceptionalPrimes d) (halign : d ∣ p - 1)
    (k : ℕ) (hk : 0 < k) :
    ∃ w, p ≤ w ∧ w ∈ exceptionalPrimes (k * d) ∧ (k * d) ∣ w - 1 := by
  induction k using induction_on_primes with
  | zero => omega
  | one => exact ⟨p, le_rfl, by simpa using hp, by simpa using halign⟩
  | prime_mul q k hq ih =>
    have hk' : 0 < k := Nat.pos_of_mul_pos_left hk
    obtain ⟨w, hpw, hw, hwdiv⟩ := ih hk'
    rw [Nat.mul_assoc]
    by_cases hnew : q * (k*d) ∣ w-1
    · exact ⟨w, hpw, exceptional_mul hw q, hnew⟩
    have hkd : 3 ≤ k*d := le_trans hd (Nat.le_mul_of_pos_left d hk')
    obtain ⟨v, hvw, hv, hvdiv⟩ := h _ _ _ hkd hq hw hwdiv hnew
    exact ⟨v, hpw.trans hvw.le, hv, hvdiv⟩

lemma aligned_above (h : H3) {n p : ℕ} (hn : 3 ≤ n) (hp : p ∈ exceptionalPrimes n) :
    ∃ w, p ≤ w ∧ w ∈ exceptionalPrimes n ∧ n ∣ w - 1 := by
  obtain ⟨hprime, r, hr⟩ := hp
  let d := n.gcd (p-1)
  have hn' : 0 < n := by omega
  have hd : 3 ≤ d := three_le_gcd_of_missing hn' hprime r hr
  have hpd : p ∈ exceptionalPrimes d :=
    ⟨hprime, r, (missing_gcd hn' hprime r).mp hr⟩
  have hdvd : d ∣ n := Nat.gcd_dvd_left _ _
  have halign : d ∣ p-1 := Nat.gcd_dvd_right _ _
  obtain ⟨k, hk⟩ := hdvd
  have hk' : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have lift := lift_along_factors h hd hpd halign k hk'
  simpa only [Nat.mul_comm k d, ← hk] using lift

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a355920.main := by
  intro h1 h2 h3 n hn
  let S := {p : ℕ | p ∈ exceptionalPrimes n ∧ n ∣ p-1}
  have hb : BddAbove S := h1 n hn
  obtain ⟨p,hp⟩ := seed_all h2 n hn
  obtain ⟨w, _, hw, hwdiv⟩ := aligned_above h3 hn hp
  have hm : sSup S ∈ S := Nat.sSup_mem ⟨w, hw, hwdiv⟩ hb
  obtain ⟨hmax, hdiv⟩ := hm
  refine ⟨sSup S, ⟨hmax, ?_⟩, ((Nat.modEq_iff_dvd' hmax.1.one_lt.le).mpr hdiv).symm⟩
  intro q hq
  obtain ⟨v, hqv, hv, halign⟩ := aligned_above h3 hn hq
  exact hqv.trans (le_csSup hb (show v ∈ S from ⟨hv, halign⟩))

end OMA.R_oeis_a355920_R1
