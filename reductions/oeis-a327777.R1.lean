import OMAStatements.S_oeis_a327777

-- Reduction oeis-a327777.R1 of A327777: Prime numbers whose binary indices have integer mean and integer geometric mean.
-- Credit: @yuka30240
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The unconditional part constructs at least 2^(2^n-1) words of the same bit length.
Pair a low index x dividing L with L^2/x. Requiring x and L to be 1 modulo
D = 2^(n+1) n! makes the arithmetic mean integral and kills every prime obstruction
up to n, while the pairing forces geometric mean L. The distinctness argument uses
two residue classes modulo 2D recursively. It does not assume the factors of L are prime.

The three remaining estimates involve only divisibility statistics of explicit finite sets.
Sifting to the fourth root gives R. The loss to the cube root and the sum of divisor
incidences above it are measured separately on R. If both relative estimates hold then
at least a sixth of R consists of primes. The lower-bound sieve ensures R is nonempty
at unbounded parameters. No distribution assertion about these very sparse sets is
claimed unconditionally.
-/

namespace OMA.R_oeis_a327777_R1

open Finset OMA.S_oeis_a327777

/-- A lower-bound sieve to the fourth root, along an unbounded sequence of parameters.
The normalizing factor is the common bit length. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let D := 2 ^ (n+1) * n.factorial
    let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
    let U := (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1
    let W := (U.powersetCard (2 ^ n - 1)).image (fun X =>
      ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ))
    let R := W.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 4)
    W.card ≤ L ^ 2 * R.card

/-- Retain two thirds when increasing the sifting limit from the fourth to the cube root. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let D := 2 ^ (n+1) * n.factorial
    let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
    let U := (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1
    let W := (U.powersetCard (2 ^ n - 1)).image (fun X =>
      ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ))
    let R := W.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 4)
    let A := R.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 3)
    2 * R.card ≤ 3 * A.card

/-- Upper-band divisor incidence over the entire fourth-root sifted family.
In particular the sum is not restricted to words passing the cube-root sieve. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let D := 2 ^ (n+1) * n.factorial
    let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
    let U := (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1
    let W := (U.powersetCard (2 ^ n - 1)).image (fun X =>
      ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ))
    let R := W.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 4)
    2 * (∑ w ∈ R, (w.divisors.filter (fun d => n < d ∧ w < d ^ 3 ∧ d ^ 2 ≤ w)).card)
      ≤ R.card

/-- The bit positions are one-based, including the least significant bit. -/
lemma recover (S : Finset ℕ) (hs : ∀ x ∈ S, 0 < x) :
    B (∑ x ∈ S, 2 ^ (x - 1)) = S := by
  have hb (n : ℕ) : B n = n.bitIndices.toFinset.image (· + 1) := by
    unfold B
    congr 1
    ext i
    simp only [mem_filter, mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    exact ⟨And.right, fun h => ⟨Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit h), h⟩⟩
  have hinj : Set.InjOn (fun x : ℕ => x - 1) ↑S := by
    intro x hx y hy e
    have := hs x hx
    have := hs y hy
    change x - 1 = y - 1 at e
    omega
  have e : ∑ x ∈ S, 2 ^ (x - 1) = ∑ i ∈ S.image (· - 1), (2 : ℕ) ^ i :=
    (sum_image hinj).symm
  rw [e, hb, toFinset_bitIndices_sum_two_pow, image_image]
  exact (image_congr (g := id) (s := S) (fun x hx => Nat.sub_add_cancel (hs x hx))).trans
    image_id

/-- All positions in the upper half are strictly above the geometric mean. -/
lemma high_pair {L x : ℕ} (hx : x < L) (hd : x ∣ L) :
    x * (L ^ 2 / x) = L ^ 2 ∧ L < L ^ 2 / x := by
  have h := Nat.mul_div_cancel' (dvd_pow hd (by decide : 2 ≠ 0))
  refine ⟨h, ?_⟩
  by_contra! hc
  have he := Nat.mul_le_mul_left x hc
  have hlt := Nat.mul_lt_mul_of_pos_right hx (show 0 < L by omega)
  rw [h, sq] at he
  omega

/-- The map to the complementary divisors is one-to-one. -/
lemma high_inj {L : ℕ} {X : Finset ℕ} (hx : ∀ x ∈ X, x < L ∧ x ∣ L) :
    Set.InjOn (fun x => L ^ 2 / x) ↑X := by
  intro x h y k he
  obtain ⟨ex, hx'⟩ := high_pair (hx x h).1 (hx x h).2
  obtain ⟨hy, hy'⟩ := high_pair (hx y k).1 (hx y k).2
  change L ^ 2 / x = L ^ 2 / y at he
  rw [he] at ex
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L ^ 2 / y) (ex.trans hy.symm)

/-- Distinct choices of low positions can be recovered from the word. -/
lemma pair_bits {L : ℕ} {X : Finset ℕ} (hx : ∀ x ∈ X, x < L ∧ x ∣ L) :
    B (∑ x ∈ X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1))) =
      X ∪ X.image (fun x => L ^ 2 / x) := by
  have hd : Disjoint X (X.image (fun x => L ^ 2 / x)) := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨x, hmem, rfl⟩ := mem_image.mp h
    exact (hx _ hy).1.not_ge (high_pair (hx x hmem).1 (hx x hmem).2).2.le
  have hp : ∀ b ∈ X ∪ X.image (fun x => L ^ 2 / x), 0 < b := by
    intro b h
    rcases mem_union.mp h with hb|hb
    · exact Nat.pos_of_dvd_of_pos (hx b hb).2 (lt_of_le_of_lt (Nat.zero_le _) (hx b hb).1)
    obtain ⟨x, hm, rfl⟩ := mem_image.mp hb
    exact lt_of_le_of_lt (Nat.zero_le _) (high_pair (hx x hm).1 (hx x hm).2).2
  have h := recover _ hp
  rw [sum_union hd, sum_image (high_inj hx), ← sum_add_distrib] at h
  exact h

/-- Every odd prime with q-1 dividing D sees just the Hamming weight. -/
lemma word_mod {S : Finset ℕ} {q D : ℕ} (hq : q.Prime) (h2 : 2 ≠ q)
    (hd : q - 1 ∣ D) (hs : ∀ b ∈ S, 0 < b ∧ b ≡ 1 [MOD D]) :
    (∑ b ∈ S, 2 ^ (b - 1)) ≡ S.card [MOD q] := by
  have h : ∀ b ∈ S, 2 ^ (b - 1) ≡ 1 [MOD q] := by
    intro b hb
    have hb' := hs b hb
    obtain ⟨m, hm⟩ := hd.trans ((Nat.modEq_iff_dvd' hb'.1).mp hb'.2.symm)
    have e := Nat.ModEq.pow_card_sub_one_eq_one hq
      ((Nat.coprime_primes Nat.prime_two hq).mpr h2)
    rw [hm, pow_mul]
    simpa only [one_pow] using e.pow m
  simpa using Nat.ModEq.sum h

/-- The two mean constraints and the exclusion of small factors hold simultaneously. -/
lemma word_ok {n L D : ℕ} {X : Finset ℕ} (hd : D = 2 ^ (n+1) * n.factorial)
    (hl : L ≡ 1 [MOD D]) (hx : ∀ x ∈ X, x < L ∧ x ∣ L ∧ x ≡ 1 [MOD D])
    (ho : 1 ∈ X) (hk : X.card = 2 ^ n) :
    let w := ∑ x ∈ X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1))
    1 < w ∧ (∀ q : ℕ, q.Prime → q ∣ w → n < q) ∧
    (B w).card ∣ ∑ b ∈ B w, b ∧ L ^ (B w).card = ∏ b ∈ B w, b := by
  let Y := X.image fun x => L ^ 2 / x
  have hL := (hx 1 ho).1
  have hX : ∀ x ∈ X, x < L ∧ x ∣ L := fun x h => ⟨(hx x h).1, (hx x h).2.1⟩
  have hy : ∀ b ∈ Y, L < b ∧ b ≡ 1 [MOD D] := by
    intro b hb
    obtain ⟨x, hm, rfl⟩ := mem_image.mp hb
    obtain ⟨e, h⟩ := high_pair (hX x hm).1 (hX x hm).2
    refine ⟨h, ?_⟩
    have h' := (hx x hm).2.2.mul_right (L ^ 2 / x)
    rw [one_mul, e] at h'
    simpa only [one_pow] using h'.symm.trans (hl.pow 2)
  have dj : Disjoint X Y :=
    disjoint_left.mpr fun x h h' => (hx x h).1.not_ge (hy x h').1.le
  have hc : (X ∪ Y).card = 2 ^ (n+1) := by
    rw [card_union_of_disjoint dj, show Y.card = X.card from card_image_iff.mpr (high_inj hX),
      hk, pow_succ, mul_two]
  have hs : ∀ b ∈ X ∪ Y, 0 < b ∧ b ≡ 1 [MOD D] := by
    intro b hb
    rcases mem_union.mp hb with h|h
    · exact ⟨Nat.pos_of_dvd_of_pos (hx b h).2.1 (by omega), (hx b h).2.2⟩
    exact ⟨lt_trans (by omega) (hy b h).1, (hy b h).2⟩
  intro w
  have hw : B w = X ∪ Y := pair_bits hX
  have ew : w = ∑ b ∈ X ∪ Y, 2 ^ (b - 1) := by
    rw [sum_union dj, show Y = _ from rfl, sum_image (high_inj hX), ← sum_add_distrib]
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : L ^ 2 ∈ B w := by
      rw [hw]
      exact mem_union_right _ (mem_image.mpr ⟨1, ho, Nat.div_one _⟩)
    obtain ⟨i, hi, he⟩ := mem_image.mp hm
    have hi' := Nat.ge_two_pow_of_testBit (mem_filter.mp hi).2
    have hsq := Nat.one_lt_pow (n := 2) (by decide) hL
    exact (Nat.one_lt_two_pow (n := i) (by omega)).trans_le hi'
  · intro q hq hqw
    by_contra! hqn
    by_cases hq2 : 2 = q
    · subst q
      have hm : 1 ∈ B w := hw.symm ▸ mem_union_left Y ho
      obtain ⟨i, hi, he⟩ := mem_image.mp hm
      have hh := (mem_filter.mp hi).2
      rw [show i = 0 by omega, Nat.testBit_zero, Nat.mod_eq_zero_of_dvd hqw] at hh
      contradiction
    have hdiv : q - 1 ∣ D := by
      rw [hd]
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by have := hq.two_le; omega) (by omega)) _
    have hmod := word_mod hq hq2 hdiv hs
    rw [← ew, hc] at hmod
    exact hq2 (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow ((hmod.dvd_iff (dvd_refl q)).mp hqw))).symm)
  · have hdiv : (X ∪ Y).card ∣ D := by rw [hc, hd]; exact dvd_mul_right _ _
    have h : (∑ b ∈ X ∪ Y, b) ≡ (X ∪ Y).card [MOD D] := by
      simpa using Nat.ModEq.sum (s := X ∪ Y) (f := id) (g := fun _ => 1)
        (fun b hb => (hs b hb).2)
    exact (h.dvd_iff hdiv).mpr (dvd_refl _)
  · rw [prod_union dj, card_union_of_disjoint dj,
      show Y.card = X.card from card_image_iff.mpr (high_inj hX)]
    unfold Y
    rw [prod_image (high_inj hX), ← prod_mul_distrib]
    calc
      _ = ∏ _x ∈ X, L ^ 2 := by rw [prod_const, ← pow_mul, two_mul]
      _ = _ := prod_congr rfl fun x h => (high_pair (hX x h).1 (hX x h).2).1.symm

/-- Multiplying a block of divisors by 1+D moves it to a disjoint residue class mod 2D.
No assumption of coprimality between the factors is required. -/
lemma divisor_blocks (m D : ℕ) (hd : 0 < D) :
    ∃ S : Finset ℕ, S.card = 2 ^ m ∧
    ∀ x ∈ S, x ∣ (∏ i ∈ range m, (1 + D * 2 ^ i)) ∧ x ≡ 1 [MOD D] := by
  induction m generalizing D with
  | zero => exact ⟨{1}, by simp, by simp [Nat.ModEq.refl]⟩
  | succ m ih =>
    obtain ⟨S, hc, hs⟩ := ih (D * 2) (by omega)
    have h1 : 1 + D ≡ 1 [MOD D] := Nat.add_modEq_right
    have hn : ¬1 + D ≡ 1 [MOD D * 2] := by
      intro he
      have he' := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 D)).mp he.symm
      rw [Nat.add_sub_cancel_left] at he'
      have := Nat.le_of_dvd hd he'
      omega
    have dj : Disjoint S (S.image (fun x => (1 + D) * x)) := by
      refine disjoint_left.mpr fun x hx h => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      have e := (hs y hy).2.mul_left (1 + D)
      rw [mul_one] at e
      exact hn (e.symm.trans (hs _ hx).2)
    refine ⟨S ∪ S.image (fun x => (1 + D) * x), ?_, ?_⟩
    · rw [card_union_of_disjoint dj, card_image_of_injective _ (fun _ _ e =>
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + D) e), hc, pow_succ, mul_two]
    intro x hx
    have e : (∏ i ∈ range (m+1), (1 + D * 2 ^ i)) =
        (1 + D) * (∏ i ∈ range m, (1 + (D * 2) * 2 ^ i)) := by
      rw [prod_range_succ', pow_zero, mul_one, mul_comm]
      exact congrArg ((1 + D) * ·) (prod_congr rfl fun i _ => by rw [pow_succ', mul_assoc])
    rw [e]
    rcases mem_union.mp hx with ha|ha
    · exact ⟨dvd_mul_of_dvd_right (hs x ha).1 _, (hs x ha).2.of_dvd (dvd_mul_right _ _)⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    refine ⟨Nat.mul_dvd_mul_left _ (hs y hy).1, ?_⟩
    simpa only [mul_one] using h1.mul ((hs y hy).2.of_dvd (dvd_mul_right D 2))

/-- Basic facts about the scale, including a lower bound on the available low positions. -/
lemma scale_info (n D : ℕ) (hd : 0 < D) :
    let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
    1 < L ∧ L ≡ 1 [MOD D] ∧
      2 * (2 ^ n - 1) ≤ (L.properDivisors.filter (fun x => x ≡ 1 [MOD D]) |>.erase 1).card := by
  intro L
  have hL : 1 < L := by
    unfold L
    rw [prod_range_succ', pow_zero, mul_one]
    have hpos : 0 < ∏ i ∈ range n, (1 + D * 2 ^ (i + 1)) :=
      prod_pos (fun _ _ => by omega)
    exact lt_of_lt_of_le (by omega : 1 < 1 + D)
      (Nat.le_mul_of_pos_left (1+D) hpos)
  have hmod : L ≡ 1 [MOD D] := by
    have e : ∀ i ∈ range (n+1), (1 + D * 2 ^ i) ≡ 1 [MOD D] := by
      intro i _
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right D _) |>.symm
    simpa [L] using Nat.ModEq.prod e
  refine ⟨hL, hmod, ?_⟩
  obtain ⟨S, hc, hs⟩ := divisor_blocks (n+1) D hd
  have hsub : (S.erase L).erase 1 ⊆ (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1 := by
    intro x hx
    obtain ⟨h1, hx'⟩ := mem_erase.mp hx
    obtain ⟨h2, h3⟩ := mem_erase.mp hx'
    have hu := hs x h3
    have hle : x ≤ L := Nat.le_of_dvd (by omega) hu.1
    exact mem_erase.mpr ⟨h1, mem_filter.mpr
      ⟨Nat.mem_properDivisors.mpr ⟨hu.1, lt_of_le_of_ne hle h2⟩, hu.2⟩⟩
  apply le_trans _ (card_le_card hsub)
  rw [pow_succ] at hc
  have hdel (s : Finset ℕ) (a : ℕ) : s.card ≤ (s.erase a).card + 1 := by
    by_cases ha : a ∈ s
    · rw [card_erase_of_mem ha]; omega
    rw [erase_eq_of_notMem ha]
    omega
  have h1 := hdel S L
  have h2 := hdel (S.erase L) 1
  omega

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_1030.lean#L372-L388 (via LTS Wiki)
lemma pow_two_le_central_binom (b : ℕ) : 2 ^ b ≤ Nat.choose (2 * b) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have heq : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    have hsymm : Nat.choose (2 * b + 1) (b + 1) = Nat.choose (2 * b + 1) b := by
      have h1 : 2 * b + 1 = b + (b + 1) := by omega
      rw [h1, Nat.choose_symm_add]
    have hmono : Nat.choose (2 * b) b ≤ Nat.choose (2 * b + 1) b := by
      cases b with
      | zero => simp
      | succ k =>
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_left _ _
    rw [hsymm, pow_succ]
    omega

lemma word_size {w h : ℕ} (hm : h ∈ B w) (he : ∀ b ∈ B w, b ≤ h) :
    w.size = h := by
  apply le_antisymm
  · apply Nat.size_le.mpr
    have hh : ∀ i ∈ w.bitIndices.toFinset, i < h := by
      intro i hi
      have hi' := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      exact he (i + 1) (mem_image.mpr ⟨i, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit hi')), hi'⟩, rfl⟩)
    simpa using Nat.geomSum_lt (by decide : 2 ≤ 2) hh
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  exact mem_range.mp (mem_filter.mp hi).1

/-- The family contains at least 2^(2^n-1) different words at a single bit length.
All have both integral means and all prime factors larger than n. -/
theorem candidates (n : ℕ) :
    let D := 2 ^ (n+1) * n.factorial
    let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
    let U := (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1
    let W := (U.powersetCard (2 ^ n - 1)).image (fun X =>
      ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ))
    2 ^ (2 ^ n - 1) ≤ W.card ∧
    ∀ w ∈ W, w.size = L ^ 2 ∧ 1 < w ∧ (∀ q : ℕ, q.Prime → q ∣ w → n < q) ∧
    (B w).card ∣ ∑ b ∈ B w, b ∧ L ^ (B w).card = ∏ b ∈ B w, b := by
  intro D L U W
  obtain ⟨hL, hl, hu⟩ := scale_info n D
    (Nat.mul_pos (Nat.two_pow_pos (n+1)) (Nat.factorial_pos n))
  change 1 < L at hL
  let F := U.powersetCard (2 ^ n - 1)
  let f := fun X : Finset ℕ => ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ)
  have hb (X : Finset ℕ) (hm : X ∈ F) : 1 ∉ X :=
    fun h => notMem_erase 1 _ ((mem_powersetCard.mp hm).1 h)
  have hx (X : Finset ℕ) (hm : X ∈ F) :
      ∀ x ∈ insert 1 X, x < L ∧ x ∣ L ∧ x ≡ 1 [MOD D] := by
    intro x h
    rcases mem_insert.mp h with he|h'
    · subst x
      exact ⟨hL, one_dvd _, Nat.ModEq.refl _⟩
    obtain ⟨hh, hr⟩ := mem_filter.mp (mem_erase.mp ((mem_powersetCard.mp hm).1 h')).2
    exact ⟨(Nat.mem_properDivisors.mp hh).2, (Nat.mem_properDivisors.mp hh).1, hr⟩
  have bits (X : Finset ℕ) (hm : X ∈ F) :
      B (f X) = insert 1 X ∪ (insert 1 X).image (fun x => L ^ 2 / x) :=
    pair_bits (fun x h => ⟨(hx X hm x h).1, (hx X hm x h).2.1⟩)
  constructor
  · have low (X : Finset ℕ) (hm : X ∈ F) :
        ((B (f X)).filter (· < L)).erase 1 = X := by
      rw [bits X hm]
      have e : ((insert 1 X ∪ (insert 1 X).image (fun x => L ^ 2 / x)).filter
          (· < L)) = insert 1 X := by
        ext y
        constructor
        · intro hy
          obtain ⟨ha, hlt⟩ := mem_filter.mp hy
          rcases mem_union.mp ha with h|h
          · exact h
          obtain ⟨x, hm', rfl⟩ := mem_image.mp h
          have hk := hx X hm x hm'
          exact (hlt.not_ge (high_pair hk.1 hk.2.1).2.le).elim
        exact fun h => mem_filter.mpr ⟨mem_union_left _ h, (hx X hm _ h).1⟩
      rw [e, erase_insert (hb X hm)]
    have hinj : Set.InjOn f ↑F := by
      intro X h Y k e
      exact (low X h).symm.trans (by rw [e, low Y k])
    change 2 ^ (2 ^ n - 1) ≤ (F.image f).card
    rw [card_image_iff.mpr hinj, show F = U.powersetCard (2 ^ n - 1) from rfl,
      card_powersetCard]
    exact (pow_two_le_central_binom _).trans (Nat.choose_le_choose _ hu)
  intro w hw
  obtain ⟨X, hm, rfl⟩ := mem_image.mp hw
  have ho : 1 ∈ insert 1 X := mem_insert_self _ _
  have hk : (insert 1 X).card = 2 ^ n := by
    rw [card_insert_of_notMem (hb X hm), (mem_powersetCard.mp hm).2]
    exact Nat.sub_add_cancel (Nat.two_pow_pos n)
  refine ⟨?_, word_ok (n := n) (D := D) rfl hl (hx X hm) ho hk⟩
  apply word_size
  · rw [bits X hm]
    exact mem_union_right _ (mem_image.mpr ⟨1, ho, Nat.div_one _⟩)
  intro b hb'
  rw [bits X hm] at hb'
  rcases mem_union.mp hb' with h|h
  · exact le_trans (hx X hm b h).1.le (Nat.le_pow (by decide : 0 < 2))
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  exact Nat.div_le_self _ _

/-- In the fourth-root sifted set every nontrivial divisor at most the square root is prime. -/
lemma small_prime {w n d : ℕ} (hw : ∀ q : ℕ, q.Prime → q ∣ w → n < q)
    (hr : ∀ a ∈ w.divisors, n < a → w < a ^ 4)
    (hd : d ∈ w.divisors) (h1 : 1 < d) (hs : d ^ 2 ≤ w) : d.Prime := by
  by_contra hh
  have hq := Nat.minFac_prime (by omega : d ≠ 1)
  have he := (Nat.minFac_dvd d).trans (Nat.mem_divisors.mp hd).1
  have hy := hr _ (Nat.mem_divisors.mpr ⟨he, (Nat.mem_divisors.mp hd).2⟩) (hw _ hq he)
  have hu := Nat.minFac_sq_le_self (by omega : 0 < d) hh
  rw [show 4 = 2 * 2 by rfl, pow_mul] at hy
  exact hy.not_ge ((Nat.pow_le_pow_left hu 2).trans hs)

/-- Sifting to the cube root leaves only primes and products of two primes.
Each surviving composite costs at least one incidence in the upper band, even for squares. -/
lemma band_cover (n : ℕ) (R : Finset ℕ)
    (hr : ∀ w ∈ R, 1 < w ∧ ∀ q : ℕ, q.Prime → q ∣ w → n < q) :
    let A := R.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 3)
    A.card ≤ (R.filter Nat.Prime).card +
      ∑ w ∈ R, (w.divisors.filter (fun d => n < d ∧ w < d ^ 3 ∧ d ^ 2 ≤ w)).card := by
  intro A
  let C := A.filter (fun w => ¬w.Prime)
  let r := fun w : ℕ => (w.divisors.filter (fun d => n < d ∧ w < d ^ 3 ∧ d ^ 2 ≤ w)).card
  have hsub : A ⊆ R := filter_subset _ _
  have hsub' : C ⊆ R := (filter_subset _ _).trans hsub
  have h1 (w : ℕ) (hw : w ∈ C) : 1 ≤ r w := by
    obtain ⟨ha, hnp⟩ := mem_filter.mp hw
    obtain ⟨hgt, ht⟩ := hr w (hsub' hw)
    have hm : w.minFac ∈ w.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.minFac_dvd w, by omega⟩
    have hl := ht _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd w)
    exact card_pos.mpr ⟨w.minFac, mem_filter.mpr ⟨hm, hl, (mem_filter.mp ha).2 _ hm hl,
      Nat.minFac_sq_le_self (by omega) hnp⟩⟩
  have hcount : C.card ≤ ∑ w ∈ R, r w :=
    calc
      C.card = ∑ _w ∈ C, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ C, r w := sum_le_sum h1
      _ ≤ _ := sum_le_sum_of_subset hsub'
  have hpr : (A.filter Nat.Prime).card ≤ (R.filter Nat.Prime).card :=
    card_le_card (filter_subset_filter _ hsub)
  exact (card_filter_add_card_filter_not (s := A) Nat.Prime).symm.le.trans
    (Nat.add_le_add hpr hcount)

/-- Two relative estimates suffice to keep at least a sixth of the fourth-root sample. -/
theorem sieve (n : ℕ) (W : Finset ℕ)
    (hw : ∀ w ∈ W, 1 < w ∧ ∀ q : ℕ, q.Prime → q ∣ w → n < q) :
    let R := W.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 4)
    let A := R.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 3)
    2 * R.card ≤ 3 * A.card →
    2 * (∑ w ∈ R, (w.divisors.filter (fun d => n < d ∧ w < d ^ 3 ∧ d ^ 2 ≤ w)).card)
      ≤ R.card →
    R.card ≤ 6 * (R.filter Nat.Prime).card := by
  intro R A h1 h2
  have hc := band_cover n R (fun w h => hw w (mem_filter.mp h).1)
  change A.card ≤ (R.filter Nat.Prime).card + _ at hc
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a327777.main := by
  rintro h1 ⟨N₂, h2⟩ ⟨N₃, h3⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hb⟩ := h1 (max a (max N₂ N₃))
  obtain ⟨ha, hN⟩ := max_le_iff.mp hn
  obtain ⟨hN₂, hN₃⟩ := max_le_iff.mp hN
  let D := 2 ^ (n+1) * n.factorial
  let L := ∏ i ∈ range (n+1), (1 + D * 2 ^ i)
  let U := (L.properDivisors.filter (fun x => x ≡ 1 [MOD D])).erase 1
  let W := (U.powersetCard (2 ^ n - 1)).image (fun X =>
    ∑ x ∈ insert 1 X, (2 ^ (x - 1) + 2 ^ (L ^ 2 / x - 1) : ℕ))
  let R := W.filter (fun w => ∀ d ∈ w.divisors, n < d → w < d ^ 4)
  obtain ⟨hc, hw⟩ := candidates n
  have hk : R.card ≤ 6 * (R.filter Nat.Prime).card :=
    sieve n W (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩) (h2 n hN₂) (h3 n hN₃)
  have hpos : 0 < L ^ 2 * R.card := (Nat.two_pow_pos _).trans_le (hc.trans hb)
  have hr : 0 < R.card := Nat.pos_of_mul_pos_left hpos
  obtain ⟨w, hw'⟩ := card_pos.mp (show 0 < (R.filter Nat.Prime).card by omega)
  obtain ⟨hwr, hp⟩ := mem_filter.mp hw'
  obtain ⟨_, _, hq, hs, hg⟩ := hw w (mem_filter.mp hwr).1
  exact ⟨w, ⟨hp, hs, L, hg⟩, ha.trans_lt (hq w hp (dvd_refl _))⟩

end OMA.R_oeis_a327777_R1
