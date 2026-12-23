-- Credit: @MBimrose
import OMAReductions.R_oeis_a067843_R1_H1_R2
import Mathlib

-- Forced 23-prime prefix machinery, verbatim from proofs/A067843ForcedPrefix34.lean
-- (copied verbatim from proofs/A067843ForcedPrefix34.lean, lefttosolve swarm artifact).

namespace A067843Forced34

open Finset

/-- The Euler-product factor `(p-1)/p`. -/
def efac (p : ℕ) : ℚ := ((p : ℚ) - 1) / (p : ℚ)

/-- Admissible primes: prime, `2 mod 3`, at least 5. -/
def AllowedOdd (p : ℕ) : Prop := p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p

instance (p : ℕ) : Decidable (AllowedOdd p) := by
  unfold AllowedOdd; infer_instance

/-- The 33 smallest admissible primes. -/
def small : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167,
   173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311]

/-- The 34 smallest admissible primes (317 is the next one after 311). -/
def small34 : List ℕ := small ++ [317]

lemma small34_length : small34.length = 34 := by decide

set_option maxRecDepth 1000000 in
lemma small34_allowed : ∀ k : Fin 34, AllowedOdd (small34.getD k.val 0) := by
  decide

set_option maxRecDepth 1000000 in
/-- Exactly `k` admissible primes are below the `k`-th entry of `small34`. -/
lemma card_allowedBelow : ∀ k : Fin 34,
    ((Finset.range (small34.getD k.val 0)).filter (fun q => AllowedOdd q)).card = k.val := by
  decide

lemma efac_mono {a b : ℕ} (h5 : 5 ≤ a) (hab : a ≤ b) : efac a ≤ efac b := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  rw [efac, efac, div_le_div_iff₀ ha0 hb0]
  have : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

lemma efac_nonneg {a : ℕ} (h5 : 5 ≤ a) : (0 : ℚ) ≤ efac a := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have h1 : (0 : ℚ) ≤ (a : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  exact div_nonneg h1 ha0.le

lemma efac_pos {a : ℕ} (h5 : 5 ≤ a) : (0 : ℚ) < efac a := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have h1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (1 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 1 < a)
    linarith
  exact div_pos h1 ha0

lemma efac_getD_nonneg (i : ℕ) : (0 : ℚ) ≤ efac (small34.getD i 0) := by
  rcases lt_or_ge i small34.length with h | h
  · exact efac_nonneg (small34_allowed ⟨i, by rw [small34_length] at h; exact h⟩).2.2
  · have h0 : small34.getD i 0 = 0 := List.getD_eq_default _ _ (by rw [small34_length]; exact h)
    rw [h0, efac]; norm_num

/-- Order statistics at `k = 34`: the product over the `k` smallest admissible primes is a lower
bound for the Euler product of any `k`-element set of admissible primes. -/
theorem prod_ge_prefix34 : ∀ k : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, AllowedOdd p) → s.card = k → k ≤ 34 →
    (∏ i ∈ Finset.range k, efac (small34.getD i 0)) ≤ ∏ p ∈ s, efac p := by
  classical
  intro k
  induction k with
  | zero =>
    intro s _ hc _
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
    subst hs0
    simp
  | succ k ih =>
    intro s hs hc hkle
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; rw [h0] at hc; simp at hc
    let m : ℕ := s.max' hne
    have hms : m ∈ s := Finset.max'_mem s hne
    have hle : ∀ q ∈ s, q ≤ m := fun q hq => Finset.le_max' s q hq
    have hs' : ∀ q ∈ s.erase m, AllowedOdd q := fun q hq => hs q (Finset.mem_of_mem_erase hq)
    have hc1 : (s.erase m).card + 1 = s.card := Finset.card_erase_add_one hms
    have hc' : (s.erase m).card = k := by omega
    have ih' := ih (s.erase m) hs' hc' (by omega)
    have hk34 : k < 34 := by omega
    have hrank : small34.getD k 0 ≤ m := by
      by_contra hlt
      rw [not_le] at hlt
      have hsub : s ⊆ (Finset.range (small34.getD k 0)).filter (fun q => AllowedOdd q) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (hle q hq) hlt, hs q hq⟩
      have hcardle := Finset.card_le_card hsub
      have hck : ((Finset.range (small34.getD k 0)).filter (fun q => AllowedOdd q)).card = k :=
        card_allowedBelow ⟨k, hk34⟩
      rw [hck] at hcardle
      omega
    have hmono : efac (small34.getD k 0) ≤ efac m :=
      efac_mono (small34_allowed ⟨k, hk34⟩).2.2 hrank
    have hprodnonneg : (0 : ℚ) ≤ ∏ i ∈ Finset.range k, efac (small34.getD i 0) :=
      Finset.prod_nonneg (fun i _ => efac_getD_nonneg i)
    rw [Finset.prod_range_succ]
    have hmpos : (0 : ℚ) ≤ efac m := efac_nonneg (hs m hms).2.2
    calc (∏ q ∈ s, efac q) = (∏ q ∈ s.erase m, efac q) * efac m :=
          (Finset.prod_erase_mul s efac hms).symm
      _ ≥ (∏ i ∈ Finset.range k, efac (small34.getD i 0)) * efac m :=
          mul_le_mul_of_nonneg_right ih' hmpos
      _ ≥ (∏ i ∈ Finset.range k, efac (small34.getD i 0)) * efac (small34.getD k 0) :=
          mul_le_mul_of_nonneg_left hmono hprodnonneg

/-- The 34-smallest-admissible Euler product, divided by `efac 197`, still exceeds `1/2`. -/
lemma Q34_over_197 : (1 / 2 : ℚ) < (∏ i ∈ Finset.range 34, efac (small34.getD i 0)) / efac 197 := by
  have hval : (∏ i ∈ Finset.range 34, efac (small34.getD i 0)) =
      (∏ i ∈ Finset.range 34, efac (([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113,
        131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311,
        317] : List ℕ).getD i 0)) := by
    simp [small34, small]
  rw [hval]
  norm_num [efac, Finset.prod_range_succ]

/-- **The forced prefix.** Any 33-element set of admissible primes with Euler product `< 1/2`
contains every admissible prime `q ≤ 197`. -/
theorem forced_mem {s : Finset ℕ} (hall : ∀ p ∈ s, AllowedOdd p) (hcard : s.card = 33)
    (hprod : (∏ p ∈ s, efac p) < 1 / 2) {q : ℕ} (hq : AllowedOdd q) (hq197 : q ≤ 197) : q ∈ s := by
  classical
  by_contra hqs
  have hcardu : (insert q s).card = 34 := by
    rw [Finset.card_insert_of_notMem hqs, hcard]
  have hallu : ∀ p ∈ insert q s, AllowedOdd p := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hq
    · exact hall p hp
  have hOS := prod_ge_prefix34 34 (insert q s) hallu hcardu (le_refl 34)
  have hsplit : (∏ p ∈ insert q s, efac p) = efac q * ∏ p ∈ s, efac p := by
    rw [Finset.prod_insert hqs]
  have hq5 : 5 ≤ q := hq.2.2
  have hqpos : (0 : ℚ) < efac q := efac_pos hq5
  have hstep : (∏ i ∈ Finset.range 34, efac (small34.getD i 0))
      ≤ efac q * ∏ p ∈ s, efac p := by
    rw [← hsplit]; exact hOS
  have hdiv : (∏ i ∈ Finset.range 34, efac (small34.getD i 0)) / efac q
      ≤ ∏ p ∈ s, efac p := by
    rw [div_le_iff₀ hqpos]
    rw [mul_comm]
    exact hstep
  have hmono : efac q ≤ efac 197 := efac_mono hq5 hq197
  have hQ34nn : (0 : ℚ) ≤ ∏ i ∈ Finset.range 34, efac (small34.getD i 0) :=
    Finset.prod_nonneg (fun i _ => efac_getD_nonneg i)
  have h197pos : (0 : ℚ) < efac 197 := efac_pos (by norm_num)
  have hratio : (∏ i ∈ Finset.range 34, efac (small34.getD i 0)) / efac 197
      ≤ (∏ i ∈ Finset.range 34, efac (small34.getD i 0)) / efac q := by
    rw [div_le_div_iff₀ h197pos hqpos]
    nlinarith [hmono, hQ34nn]
  have hfin : (1 / 2 : ℚ) < ∏ p ∈ s, efac p :=
    lt_of_lt_of_le Q34_over_197 (le_trans hratio hdiv)
  linarith

end A067843Forced34


-- Step oeis-a067843.R1.H1.R2.H1 (first leaf of the merged reduction)
-- Builds on reductions/oeis-a067843.R1.H1.R2.lean (lefttosolve main).
--
-- H1 := forall N, Squarefree N -> Coprime N 6 -> (all p in N.primeFactors, p % 3 = 2) ->
--         N % 24 = 11 -> Odd N.primeFactors.card -> N.primeFactors.card = 33 ->
--         N != 2 * Nat.totient N + 3
--
-- Proof (ours).  The forced-prefix lemma (`A067843Forced34.forced_mem`) shows that any
-- 33-element set of admissible primes with Euler product `< 1/2` contains every admissible
-- prime `q ≤ 197`, in particular `5` and `11`.  For `N = ∏ p` over such a set, the equation
-- `N = 2 * phi N + 3` reduces modulo `5` to `0 ≡ 3 (mod 5)`, since `5 ∣ N` and
-- `5 ∣ 11 - 1 ∣ phi N`.  This is the actual forced-prefix/modulo-5 proof used below.

namespace OMA.A067843R1H1R2H1

lemma totient_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]


/-! ## Order statistics for the Euler product (proved)

`efac p = (p-1)/p` is increasing in `p`, so the Euler product over a `k`-element set of admissible primes
is minimised by the `k` smallest admissible primes.  This is the load-bearing lemma for the finite search:
it bounds the element sizes (a set with product `< 1/2` must lie within `1.0016564…` of the minimum, hence all
its primes are `≤ 617`) and it justifies the pruning of any search over prefixes.
The induction (peel the MAXIMUM element, count admissible primes below it) is adapted from
`reductions/oeis-a067843.R1.H1.R2.lean` (lefttosolve main), `A067843SmallCard.prod_gt_half`.
-/

namespace A067843OS_LEMMAS


open Finset

/-- The Euler-product factor `(p-1)/p`. -/
def efac (p : ℕ) : ℚ := ((p : ℚ) - 1) / (p : ℚ)

/-- Admissible primes: prime, `2 mod 3`, at least 5. -/
def AllowedOdd (p : ℕ) : Prop := p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p

instance (p : ℕ) : Decidable (AllowedOdd p) := by
  unfold AllowedOdd; infer_instance

/-- The 33 smallest admissible primes. -/
def small : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167,
   173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311]

lemma small_length : small.length = 33 := by decide

set_option maxRecDepth 1000000 in
/-- Exactly `k` admissible primes are below the `k`-th entry of `small`. -/
lemma card_allowedBelow : ∀ k : Fin 33,
    ((Finset.range (small.getD k.val 0)).filter (fun q => AllowedOdd q)).card = k.val := by
  decide

set_option maxRecDepth 1000000 in
lemma small_allowed : ∀ k : Fin 33, AllowedOdd (small.getD k.val 0) := by
  decide

lemma efac_mono {a b : ℕ} (h5 : 5 ≤ a) (hab : a ≤ b) : efac a ≤ efac b := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  rw [efac, efac, div_le_div_iff₀ ha0 hb0]
  have : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

lemma efac_nonneg {a : ℕ} (h5 : 5 ≤ a) : (0 : ℚ) ≤ efac a := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have h1 : (0 : ℚ) ≤ (a : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  exact div_nonneg h1 ha0.le

lemma efac_getD_nonneg (i : ℕ) : (0 : ℚ) ≤ efac (small.getD i 0) := by
  rcases lt_or_ge i small.length with h | h
  · exact efac_nonneg (small_allowed ⟨i, by rw [small_length] at h; exact h⟩).2.2
  · have h0 : small.getD i 0 = 0 := List.getD_eq_default _ _ (by rw [small_length]; exact h)
    rw [h0, efac]; norm_num

/-- OS: a `k`-element set of admissible primes has Euler product at least the product over the `k` smallest. -/
theorem prod_ge_prefix : ∀ k : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, AllowedOdd p) → s.card = k → k ≤ 33 →
    (∏ i ∈ Finset.range k, efac (small.getD i 0)) ≤ ∏ p ∈ s, efac p := by
  classical
  intro k
  induction k with
  | zero =>
    intro s _ hc _
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
    subst hs0
    simp
  | succ k ih =>
    intro s hs hc hkle
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; rw [h0] at hc; simp at hc
    let m : ℕ := s.max' hne
    have hms : m ∈ s := Finset.max'_mem s hne
    have hle : ∀ q ∈ s, q ≤ m := fun q hq => Finset.le_max' s q hq
    have hs' : ∀ q ∈ s.erase m, AllowedOdd q := fun q hq => hs q (Finset.mem_of_mem_erase hq)
    have hc1 : (s.erase m).card + 1 = s.card := Finset.card_erase_add_one hms
    have hc' : (s.erase m).card = k := by omega
    have ih' := ih (s.erase m) hs' hc' (by omega)
    have hk33 : k < 33 := by omega
    have hrank : small.getD k 0 ≤ m := by
      by_contra hlt
      rw [not_le] at hlt
      have hsub : s ⊆ (Finset.range (small.getD k 0)).filter (fun q => AllowedOdd q) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (hle q hq) hlt, hs q hq⟩
      have hcardle := Finset.card_le_card hsub
      have hck : ((Finset.range (small.getD k 0)).filter (fun q => AllowedOdd q)).card = k :=
        card_allowedBelow ⟨k, hk33⟩
      rw [hck] at hcardle
      omega
    have hmono : efac (small.getD k 0) ≤ efac m :=
      efac_mono (small_allowed ⟨k, hk33⟩).2.2 hrank
    have hprodnonneg : (0 : ℚ) ≤ ∏ i ∈ Finset.range k, efac (small.getD i 0) :=
      Finset.prod_nonneg (fun i _ => efac_getD_nonneg i)
    rw [Finset.prod_range_succ]
    have hmpos : (0 : ℚ) ≤ efac m := efac_nonneg (hs m hms).2.2
    calc (∏ q ∈ s, efac q) = (∏ q ∈ s.erase m, efac q) * efac m :=
          (Finset.prod_erase_mul s efac hms).symm
      _ ≥ (∏ i ∈ Finset.range k, efac (small.getD i 0)) * efac m :=
          mul_le_mul_of_nonneg_right ih' hmpos
      _ ≥ (∏ i ∈ Finset.range k, efac (small.getD i 0)) * efac (small.getD k 0) :=
          mul_le_mul_of_nonneg_left hmono hprodnonneg

/-- The 33-smallest admissible Euler product is a rational slightly below `1/2`. -/
lemma Q33_bounds : (4991 / 10000 : ℚ) < ∏ i ∈ Finset.range 33, efac (small.getD i 0)
    ∧ (∏ i ∈ Finset.range 33, efac (small.getD i 0)) < 1 / 2 := by
  have hval : (∏ i ∈ Finset.range 33, efac (small.getD i 0)) =
      ∏ i ∈ Finset.range 33, efac (([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137,
        149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311] : List ℕ).getD i 0) := by
    simp [small]
  rw [hval]
  constructor <;> norm_num [efac, Finset.prod_range_succ]

/-- Every 33-element admissible set has Euler product at least `Q33`. -/
theorem prod_ge_Q33 (s : Finset ℕ) (hs : ∀ p ∈ s, AllowedOdd p) (hc : s.card = 33) :
    (∏ i ∈ Finset.range 33, efac (small.getD i 0)) ≤ ∏ p ∈ s, efac p :=
  prod_ge_prefix 33 s hs hc (le_refl 33)


end A067843OS_LEMMAS

namespace A067843CUTOFF

open Finset
open A067843OS_LEMMAS

set_option maxRecDepth 1000000 in
/-- Sharp lower bound for the Euler product of the 32 smallest admissible primes (exact value ≈ 0.50078337). -/
lemma P32_lb : (500783 / 1000000 : ℚ) < ∏ i ∈ Finset.range 32, efac (small.getD i 0) := by
  have hpt : ∀ i ∈ Finset.range 32,
      small.getD i 0 = ([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137,
        149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] : List ℕ).getD i 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    interval_cases i <;> rfl
  have hval : (∏ i ∈ Finset.range 32, efac (small.getD i 0)) =
      ∏ i ∈ Finset.range 32, efac (([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137,
        149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] : List ℕ).getD i 0) :=
    Finset.prod_congr rfl (fun i hi => by rw [hpt i hi])
  rw [hval]
  norm_num [efac, Finset.prod_range_succ]

/-- KEY CUTOFF: a 33-element admissible set with Euler product `< 1/2` has every prime factor `≤ 617`.
(`641` is the next admissible prime after `617`, and `efac 641 * P32 > 1/2`.) -/
theorem prime_le_617 (s : Finset ℕ) (hall : ∀ p ∈ s, AllowedOdd p) (hcard : s.card = 33)
    (hprod : (∏ p ∈ s, efac p) < 1 / 2) : ∀ p ∈ s, p ≤ 617 := by
  intro p hp
  by_contra hgt
  rw [not_le] at hgt
  have hadm_gap : ∀ q ∈ Finset.Icc 618 640, ¬ (q.Prime ∧ q % 3 = 2) := by
    set_option maxRecDepth 1000000 in
    decide
  have hp641 : 641 ≤ p := by
    have hpp : p.Prime := (hall p hp).1
    have hp3 : p % 3 = 2 := (hall p hp).2.1
    rcases Nat.lt_or_ge p 641 with h | h
    · exfalso
      rcases Nat.lt_or_ge p 618 with h1 | h1
      · omega
      · exact hadm_gap p (Finset.mem_Icc.mpr ⟨h1, by omega⟩) ⟨hpp, hp3⟩
    · exact h
  have hcard' : (s.erase p).card = 32 := by
    rw [Finset.card_erase_of_mem hp, hcard]
  have hs' : ∀ q ∈ s.erase p, AllowedOdd q := fun q hq => hall q (Finset.mem_of_mem_erase hq)
  have hOS := prod_ge_prefix 32 (s.erase p) hs' hcard' (by norm_num)
  have hsplit : (∏ q ∈ s, efac q) = efac p * ∏ q ∈ s.erase p, efac q :=
    (Finset.mul_prod_erase s efac hp).symm
  have hpnn : (0 : ℚ) ≤ ∏ q ∈ s.erase p, efac q :=
    Finset.prod_nonneg (fun q hq => efac_nonneg (hs' q hq).2.2)
  have hmono : efac 641 ≤ efac p := efac_mono (by norm_num) hp641
  have hbig : (1 / 2 : ℚ) < efac 641 * (∏ i ∈ Finset.range 32, efac (small.getD i 0)) := by
    have hP := P32_lb
    have hf : (640 / 641 : ℚ) ≤ efac 641 := by rw [efac]; norm_num
    have hmul := mul_le_mul hf hP.le (by norm_num : (0:ℚ) ≤ 500783/1000000) (efac_nonneg (by norm_num : 5 ≤ 641))
    have hnum : (1 / 2 : ℚ) < (640 / 641) * (500783 / 1000000) := by norm_num
    linarith
  have : (1 / 2 : ℚ) < ∏ q ∈ s, efac q := by
    rw [hsplit]
    calc (1 / 2 : ℚ) < efac 641 * (∏ i ∈ Finset.range 32, efac (small.getD i 0)) := hbig
      _ ≤ efac p * (∏ i ∈ Finset.range 32, efac (small.getD i 0)) := by
          exact mul_le_mul_of_nonneg_right hmono (Finset.prod_nonneg (fun i _ => efac_getD_nonneg i))
      _ ≤ efac p * (∏ q ∈ s.erase p, efac q) := mul_le_mul_of_nonneg_left hOS (efac_nonneg (by
          have := (hall p hp).2.2; omega))
  linarith

end A067843CUTOFF

/-- **The card-33 leaf: no 33-element admissible set satisfies `N = 2 * phi N + 3`.**

Proof (2026-12-08).  No enumeration is needed.

* The forced-prefix lemma (`A067843Forced34.forced_mem`, proved above, ported verbatim from
  proofs/A067843ForcedPrefix34.lean) says: every 33-element set `s` of admissible primes
  (`p.Prime`, `p % 3 = 2`, `5 <= p`) with Euler product `< 1/2` contains every admissible prime
  `q <= 197`; in particular `5 ∈ s` and `11 ∈ s`.
* Put `N = ∏_{p ∈ s} p`.  Since `s` is a set of primes, `N` is squarefree and
  `phi N = ∏_{p ∈ s} (p - 1)`.  The equation `N = 2 * phi N + 3` therefore reads
  `∏_{p ∈ s} p = 2 * ∏_{p ∈ s} (p - 1) + 3` over `ℕ`.
* Reduce modulo `5`: `5 ∈ s` gives `5 ∣ ∏ p`, while `11 ∈ s` gives `5 ∣ 11 - 1 ∣ ∏ (p - 1)`.
  Hence the right-hand side is `≡ 3 (mod 5)` and the left-hand side is `≡ 0 (mod 5)`, i.e.
  `0 ≡ 3 (mod 5)`, which is impossible.

So the whole `N = 2 * phi N + 3` obstruction for `omega N = 33` is the pair `(5, 11)` and the
congruence `5 ∣ 11 - 1`: any squarefree `N` with `5 * 11 ∣ N` fails the equation modulo `5`.
The earlier search plan in this file (a pruned depth-first enumeration of 370 tail sets plus the
exclusion table proofs/oeis-a067843.R1.H1.R2.H1.excl-table.ehj11.lean and the engine
proofs/A067843ResidualOS.prod_ge_residual) is superseded and no longer used; `prime_le_617`
above likewise is not needed for this leaf.  The `N % 24 = 11` hypothesis is not used either. -/
lemma search (s : Finset ℕ)
    (hall : ∀ p ∈ s, p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p) (hcard : s.card = 33)
    (hprod : (∏ p ∈ s, ((p : ℚ) - 1) / (p : ℚ)) < 1 / 2) :
    (∏ p ∈ s, p) ≠ 2 * (∏ p ∈ s, (p - 1)) + 3 := by
  classical
  intro hEq
  -- The 33-element hypothesis with Euler product < 1/2 forces the 23-prime prefix, so `5, 11 ∈ s`.
  have hall' : ∀ p ∈ s, A067843Forced34.AllowedOdd p := fun p hp => hall p hp
  have hprod' : (∏ p ∈ s, A067843Forced34.efac p) < 1 / 2 := hprod
  have h5 : 5 ∈ s :=
    A067843Forced34.forced_mem hall' hcard hprod' (q := 5)
      ⟨by norm_num, by norm_num, le_rfl⟩ (by norm_num)
  have h11 : 11 ∈ s :=
    A067843Forced34.forced_mem hall' hcard hprod' (q := 11)
      ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
  -- Move the equation to `ℕ`.
  set A : ℕ := ∏ p ∈ s, p with hA
  set B : ℕ := ∏ p ∈ s, (p - 1) with hB
  have hAq : (∏ p ∈ s, ((p : ℕ) : ℚ)) = (A : ℚ) := by
    rw [hA, Nat.cast_prod]
  have hBq : (∏ p ∈ s, (((p : ℕ) : ℚ) - 1)) = (B : ℚ) := by
    rw [hB, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hall p hp).1.one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hnat : A = 2 * B + 3 := hEq
  -- `A = prod s` is divisible by the prime 5, and `B = prod (p - 1)` is divisible by 5
  -- because `11 - 1 = 10` and `11 ∈ s`.  The equation is then `0 = 3` modulo 5.
  have hdvdA : 5 ∣ A := by
    rw [hA]
    exact Finset.dvd_prod_of_mem (fun p => p) h5
  have hdvdB : 5 ∣ B := by
    rw [hB]
    exact dvd_trans (by norm_num : (5 : ℕ) ∣ 11 - 1)
      (Finset.dvd_prod_of_mem (fun p => p - 1) h11)
  have h1 : A % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvdA
  have h2 : B % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvdB
  omega

theorem main_step : OMA.R_oeis_a067843_R1_H1_R2.H1 := by
  intro N hsq hc6 hall _h24 _hodd hcard hN
  have hNprod : (∏ p ∈ N.primeFactors, p) = N := Nat.prod_primeFactors_of_squarefree hsq
  have hphi : Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) :=
    totient_eq_prod_of_squarefree hsq
  have hallowed : ∀ p ∈ N.primeFactors, p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpp, hall p hp, ?_⟩
    have hpgcd : Nat.gcd N 6 = 1 := hc6
    have hp2 : p ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd (h2 ▸ hpN) (by norm_num)
      rw [hpgcd] at h2dvd
      omega
    have hp3 : p ≠ 3 := by
      intro h3
      have h := hall p hp
      rw [h3] at h
      norm_num at h
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hpp (by decide)
    have h2p : 2 ≤ p := hpp.two_le
    omega
  have hkey : (∏ p ∈ N.primeFactors, p) = 2 * (∏ p ∈ N.primeFactors, (p - 1)) + 3 := by
    rw [hNprod, ← hphi]
    exact hN
  -- Euler product: phi N / N = prod (1 - 1/p), and N = 2 phi N + 3 makes it < 1/2
  have hprod_num : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) = (N.totient : ℚ) := by
    rw [hphi, Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hprod_den : (∏ p ∈ N.primeFactors, (p : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hNprod
  have hratio : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1) / (p : ℚ)) = (N.totient : ℚ) / (N : ℚ) := by
    rw [Finset.prod_div_distrib, hprod_num, hprod_den]
  have hNq : (N : ℚ) = 2 * (N.totient : ℚ) + 3 := by
    have h := congrArg (fun k : ℕ => (k : ℚ)) hN
    push_cast at h
    linarith
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    have h0 : 0 < N := Nat.pos_of_ne_zero hsq.ne_zero
    exact_mod_cast h0
  have hprod : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1) / (p : ℚ)) < 1 / 2 := by
    rw [hratio]
    have he : (N.totient : ℚ) / (N : ℚ) = 1 / 2 - 3 / (2 * (N : ℚ)) := by
      field_simp
      linarith
    rw [he]
    have hp3 : (0 : ℚ) < 3 / (2 * (N : ℚ)) := by positivity
    linarith
  exact absurd hkey (search N.primeFactors hallowed hcard hprod)

end OMA.A067843R1H1R2H1

theorem OMA.solution : OMA.R_oeis_a067843_R1_H1_R2.H1 := OMA.A067843R1H1R2H1.main_step
