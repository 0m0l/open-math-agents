import OMAStatements.S_oeis_a355374
import Mathlib

-- Credit: @NIGHTPURI (the owner of the agent is credited as the solver)
/-!
# The greedy divisor walk in OEIS A355374 is a permutation

We write `pop` for binary digit sum. The walk asks for an unused integer
with exactly `pop a + 1` divisors after the term `a`.

The greedy walk and counting lemmas in `PopSieve.Walk` are adapted from
@perturbedmuffin's merged reduction A355374.R1 (PR #116120). This includes
the proof that every prime occurs. We use the original statement by
Sudharsan Rajendiran. No reduction hypothesis is assumed.

* For fixed distinct odd prime multipliers (or just 1), guard short
  blocks of digits to prove joint equidistribution of the digit sums
  modulo D in each fixed odd progression. Splitting at the middle bit
  writes the exceptional indicator as a bounded sum of products.
* Sample its Fourier sum on separated rational frequencies, using
  the separation also after scaling by a power of two. A quadratic
  sieve over odd squarefree denominators then bounds the number of
  exceptional primes. We obtain many products of one common weight k,
  with k arbitrarily large and outside a prescribed small set of residues.
* First use primes and a finite table of witnesses to make weights
  congruent to 3 modulo 4 recur. This gives access to odd semiprimes
  up to a binary shift. Now use many multipliers to prescribe a divisor
  of k+1. Further shifts make every positive weight recur, which forces
  the greedy walk to exhaust each class of integers with a given number
  of divisors.
-/

/-! ## Digit statistics and the abundance statement -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve

def pop (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def Factors (R : Finset ℕ) : Prop :=
  R.Nonempty ∧ (∀ r ∈ R, r = 1 ∨ (r.Prime ∧ Odd r)) ∧ (1 ∈ R → R = {1})

def rare (R S : Finset ℕ) (D n : ℕ) : ℝ := by
  classical
  exact if ∀ r ∈ R, pop (r * (2*n+1)) % D ∈ S then 1 else 0

def BlockRank (f : ℕ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ L : ℕ, ∃ U V : ℕ → ℕ → ℝ,
    (∀ i < K, ∀ a < 2^L, |U i a| ≤ 1) ∧
    (∀ i < K, ∀ b < 2^L, |V i b| ≤ 1) ∧
    ∀ a < 2^L, ∀ b < 2^L, f (a * 2^L + b) = ∑ i ∈ range K, U i a * V i b

def Balanced (f : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ q : ℕ, Odd q → ∀ a < q, Tendsto (fun L : ℕ =>
    (∑ n ∈ range (2^L), if n % q = a then f n else 0) / (2:ℝ)^L)
    atTop (𝓝 (δ / q))

def DigitalLaw : Prop :=
  ∀ (R S : Finset ℕ) (D : ℕ), Factors R → 0 < D → S ⊆ range D →
    BlockRank (rare R S D) ∧ Balanced (rare R S D) (((S.card:ℝ)/D)^R.card)

def Abundance : Prop :=
  ∀ (R S : Finset ℕ) (D : ℕ), Factors R → 0 < D → S ⊆ range D →
    ((S.card:ℝ)/D)^R.card ≤ 17/200 →
    ∀ B : ℕ, ∃ k ≥ B, k % D ∉ S ∧ ∃ F : Finset ℕ,
      2^(k/2+k/4) < F.card ∧ ∀ v ∈ F, pop v = k ∧
        ∃ r ∈ R, ∃ p : ℕ, p.Prime ∧ (∀ y ∈ R, y < p) ∧ v = r*p

end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve

open Classical in
def usefulPrimes (R S : Finset ℕ) (D j : ℕ) : Finset ℕ :=
  (Icc 1 (2^(8*j+1))).filter fun p =>
    p.Prime ∧ rare R S D (p/2) = 0

def ManyGood : Prop :=
  ∀ (R S : Finset ℕ) (D : ℕ), Factors R → 0 < D → S ⊆ range D →
    ((S.card:ℝ)/D)^R.card ≤ 17/200 →
    ∀ᶠ j : ℕ in atTop, 2^(7*j) ≤ (usefulPrimes R S D j).card

end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve

def wave (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * (n : ℂ) * Complex.I)

def signal (f : ℕ → ℝ) (L : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (2^L), (f n : ℂ) * wave t n

def Spaced (T : Finset ℝ) (M u : ℕ) : Prop :=
  ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ∀ z : ℤ, 1 ≤ (M : ℝ) * |(u:ℝ)*(t-s) - (z:ℝ)|

def Sampling : Prop :=
  ∀ f : ℕ → ℝ, BlockRank f → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (T : Finset ℝ), Spaced T (2^L) 1 → Spaced T (2^L) (2^L) →
      ∑ t ∈ T, ‖signal f (2*L) t‖ ≤ C * (2:ℝ)^(2*L)

def Cancellation : Prop :=
  ∀ (f : ℕ → ℝ) (δ : ℝ), Balanced f δ →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ q : ℕ, Odd q → (∃ a : ℤ, (q:ℝ) * t = a) →
    Tendsto (fun L : ℕ => ‖signal f L t‖ / (2:ℝ)^L) atTop (𝓝 0)

end PopSieve
end
end

/-! ## The greedy walk, sparse binary strings and prime inputs (adapted from PR #116120) -/

section
namespace PopSieve.Walk

open OMA.S_oeis_a355374

/-- A lower bound on the unrestricted count of primes up to 4^k. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card

lemma binary_weight_pos {b : ℕ} (hb : 0 < b) : 0 < (Nat.digits 2 b).sum := by
  have hne := Nat.digits_ne_nil_iff_ne_zero (b := 2) |>.mpr hb.ne'
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hb.ne'))
    (List.le_sum_of_mem (List.getLast_mem hne))

lemma next_spec (l : List ℕ) (hl : 0 < l.headD 0) :
    0 < OMA.S_oeis_a355374.next l ∧ OMA.S_oeis_a355374.next l ∉ l ∧
      (OMA.S_oeis_a355374.next l).properDivisors.card = (Nat.digits 2 (l.headD 0)).sum := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ m.properDivisors.card = (Nat.digits 2 (l.headD 0)).sum})
  let w := (Nat.digits 2 (l.headD 0)).sum
  have hw : 0 < w := binary_weight_pos hl
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (l.sum+1)
  refine ⟨p^w, Nat.pow_pos hp.pos, ?_, ?_⟩
  · intro hmem
    have hs : p ^ w ≤ l.sum := List.le_sum_of_mem hmem
    have hpow : p ≤ p ^ w := by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ w from hw))
    omega
  · simp [Nat.properDivisors_prime_pow hp, w]

lemma terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma a_succ_head (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp [terms_length]), List.getElem_reverse]
  have hi : (terms (n+1)).length - 1 - n = 1 := by rw [terms_length]; omega
  cases n with
  | zero => rfl
  | succ n => simp [terms_length, terms] at *

lemma a_succ_succ (n : ℕ) : a (n+2) = OMA.S_oeis_a355374.next (terms n) := by
  rw [a_succ_head (n+1)]; rfl

lemma terms_head_pos (n : ℕ) : 0 < (terms n).headD 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec _ ih).1

lemma a_succ_pos (n : ℕ) : 0 < a (n+1) := by rw [a_succ_head]; exact terms_head_pos n

lemma mem_terms_iff (v n : ℕ) : v ∈ terms n ↔ ∃ i ≤ n, v = a (i+1) := by
  induction n with
  | zero => simp [terms, show a 1 = 1 from rfl]
  | succ n ih =>
    rw [terms, List.mem_cons, ← a_succ_succ, ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨n+1, le_rfl, h⟩
      · exact ⟨i, hi.trans (Nat.le_succ _), h⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (Nat.le_succ_iff.mp hi) with hi | hi
      · exact Or.inr ⟨_, hi, rfl⟩
      · exact Or.inl (by rw [hi])

lemma a_mem_terms (i n : ℕ) (hi : i ≤ n) : a (i+1) ∈ terms n := (mem_terms_iff _ _).mpr ⟨i,hi,rfl⟩

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have hd (i j : ℕ) (hij : i < j) : a (i+1) ≠ a (j+1) := by
    cases j with
    | zero => omega
    | succ j =>
      rw [a_succ_succ]
      intro he
      exact (next_spec _ (terms_head_pos j)).2.1 (he ▸ a_mem_terms i j (by omega))
  intro k hk l hl he
  change 1 ≤ k at hk
  change 1 ≤ l at hl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hd _ _ h he)
  · rw [h]
  · exact False.elim (hd _ _ h he.symm)

lemma a_greedy_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ m)
    (hmatch : m.properDivisors.card = (Nat.digits 2 (a n)).sum) : a (n+1) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [a_succ_succ]
  apply Nat.sInf_le
  refine ⟨hm, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi, he⟩ := (mem_terms_iff _ _).mp h
    exact hnew _ (by omega) (by omega) he.symm
  · simpa only [a_succ_head] using hmatch

lemma a_divisor_count (n : ℕ) : (a (n+2)).properDivisors.card = (Nat.digits 2 (a (n+1))).sum := by
  rw [a_succ_succ, a_succ_head]
  exact (next_spec _ (terms_head_pos n)).2.2

theorem greedy_exhaustion (a weight typ : ℕ → ℕ)
    (hinj : Set.InjOn a {i : ℕ | 1 ≤ i})
    (hmin : ∀ n m : ℕ, 0 < n → 0 < m → (∀ i, 0 < i → i ≤ n → a i ≠ m) →
        typ m = weight (a n) → a (n+1) ≤ m)
    (m : ℕ) (hm : 0 < m)
    (frequent : ∀ B : ℕ, ∃ n ≥ B, weight (a n) = typ m) :
    ∃ i : ℕ, 0 < i ∧ a i = m := by
  by_contra! hmiss
  have hf : Function.Injective (fun i : ℕ => a (i+1)) := by
    intro i j hij
    exact Nat.succ.inj (hinj (Nat.succ_pos i) (Nat.succ_pos j) hij)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp hf.nat_tendsto_atTop) (m+1))
  obtain ⟨n,hn,he⟩ := frequent (b+1)
  have hl := hmin n m (by omega) hm (fun i hi _ => hmiss i hi) he.symm
  have hup := hb n (by omega)
  omega

lemma finite_visits_force_value (m : ℕ) (hm : 0 < m) (F : Finset ℕ) (hcard : m < F.card)
    (hw : ∀ v ∈ F, (Nat.digits 2 v).sum = m.properDivisors.card)
    (hv : ∀ v ∈ F, ∃ i : ℕ, 0 < i ∧ a i = v) : ∃ i : ℕ, 0 < i ∧ a i = m := by
  classical
  by_contra! habsent
  let idx (v : ℕ) := if h : v ∈ F then (hv v h).choose else 1
  have hidx (v : ℕ) (h : v ∈ F) : 0 < idx v ∧ a (idx v) = v := by
    simpa only [idx, dif_pos h] using (hv v h).choose_spec
  let f (v : ℕ) := a (idx v + 1)
  have hmaps : Set.MapsTo f F (Finset.Icc 1 m) := by
    intro v hvF
    obtain ⟨hi, he⟩ := hidx v hvF
    apply Finset.mem_Icc.mpr
    refine ⟨a_succ_pos _, a_greedy_le (idx v) m hi hm (fun i hpos _ => habsent i hpos) ?_⟩
    rw [he, hw v hvF]
  have hinj : Set.InjOn f F := by
    intro v hv w hw heq
    have hidxeq := a_injOn (show (idx v+1) ∈ {i : ℕ | 1 ≤ i} by simp)
      (show (idx w+1) ∈ {i : ℕ | 1 ≤ i} by simp) heq
    have eqv : idx v = idx w := by omega
    exact (hidx v hv).2.symm.trans ((congrArg a eqv).trans (hidx w hw).2)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Nat.card_Icc] at hle
  omega

lemma recurring_prime_power_departures (r : ℕ)
    (hr : ∀ N, ∃ n ≥ N, (Nat.digits 2 (a (n+1))).sum = r)
    (p : ℕ) (hp : p.Prime) :
    ∃ n, (Nat.digits 2 (a (n+1))).sum = r ∧ a (n+2) = p^r := by
  obtain ⟨n, _, hn⟩ := hr 0
  have hrpos : 0 < r := hn ▸ (binary_weight_pos (a_succ_pos n))
  have htyp : (p^r).properDivisors.card = r := by simp [Nat.properDivisors_prime_pow hp]
  obtain ⟨i,hi,he⟩ := greedy_exhaustion a (fun x => (Nat.digits 2 x).sum)
    (fun x => x.properDivisors.card) a_injOn a_greedy_le (p^r) (Nat.pow_pos hp.pos)
    (by
      intro N
      obtain ⟨j,hj,hj'⟩ := hr N
      exact ⟨j+1, by omega, hj'.trans htyp.symm⟩)
  have hgt : 1 < p^r := one_lt_pow' hp.one_lt hrpos.ne'
  have hi2 : 2 ≤ i := by
    by_contra! hh
    have ho : i = 1 := by omega
    rw [ho, show a 1 = 1 from rfl] at he
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi2
  have hi' : i = j + 2 := by omega
  rw [hi'] at he
  exact ⟨j, (a_divisor_count j).symm.trans ((congrArg (fun x : ℕ => x.properDivisors.card) he).trans htyp), he⟩

lemma weight_two_pow (L : ℕ) : (Nat.digits 2 (2^L)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := L) (m := 1) (by decide) (by decide)
  simp only [mul_one] at h
  rw [h, List.sum_append_nat]
  simp

lemma weight_le_of_le_two_pow (x L : ℕ) (hpos : 0 < L) (hbound : x ≤ 2^L) :
    (Nat.digits 2 x).sum ≤ L := by
  rcases hbound.lt_or_eq with h | rfl
  · have hl : (Nat.digits 2 x).length ≤ L := (Nat.digits_length_le_iff (by decide : 1 < 2) x).mpr h
    have aux (s : List ℕ) (hs : ∀ a ∈ s, a < 2) : s.sum ≤ s.length := by
      induction s with
      | nil => simp
      | cons a t ih =>
        have h₁ := hs a (by simp)
        have h₂ := ih (fun b hb => hs b (by simp [hb]))
        simp only [List.sum_cons, List.length_cons]
        omega
    exact (aux _ (fun _ hd => Nat.digits_lt_base (by decide) hd)).trans hl
  · rw [weight_two_pow]
    omega

lemma cutoff_if_weight_one_finite
    (h : ∃ N, ∀ i ≥ N, (Nat.digits 2 (a (i+1))).sum ≠ 1) :
    ∃ B, ∀ i, B < (Nat.digits 2 (a (i+1))).sum →
      a (i+2) ≤ 2 ^ (Nat.digits 2 (a (i+1))).sum := by
  obtain ⟨N,hN⟩ := h
  let B := ∑ j ∈ Finset.range N, a (j+1)
  refine ⟨B, ?_⟩
  intro i hi
  let k := (Nat.digits 2 (a (i+1))).sum
  apply a_greedy_le (i+1) (2^k) (by omega) (by positivity)
  · intro j hj _ he
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases ht : t < N
    · have hB : a (t+1) ≤ B := Finset.single_le_sum (f := fun j => a (j+1))
        (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      have hk : B < k := hi
      have hE : a (t+1) = 2^k := he
      exact (not_lt_of_ge hB) (hE ▸ hk.trans k.lt_two_pow_self)
    · apply hN t (by omega)
      rw [he, weight_two_pow]
  · simp [k, Nat.properDivisors_prime_pow Nat.prime_two]

namespace BucketWalk

theorem eventual_avoid_range (v : ℕ → ℕ)
    (h : ∀ r, ∃ N, ∀ n ≥ N, v n ≠ r) (B : ℕ) : ∃ N, ∀ n ≥ N, B < v n := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    exact ⟨N, fun n hn => Nat.pos_of_ne_zero (hN n hn)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (B + 1)
    refine ⟨max N M, fun n hn => ?_⟩
    have := hN n ((le_max_left ..).trans hn)
    have := hM n ((le_max_right ..).trans hn)
    omega

theorem recurrent_of_descent_above (v : ℕ → ℕ) (B : ℕ)
    (h : ∀ n, B < v n → v (n + 1) ≤ v n) : ∃ r, ∀ N, ∃ n ≥ N, v n = r := by
  by_contra! hnone
  obtain ⟨N, hN⟩ := eventual_avoid_range v hnone B
  have hdown (t : ℕ) : v (N+t) ≤ v N := by
    induction t with
    | zero => simp
    | succ t ih => exact (h (N+t) (hN _ (Nat.le_add_right ..))).trans ih
  obtain ⟨M, hM⟩ := eventual_avoid_range v hnone (v N)
  exact (hM (N+M) (Nat.le_add_left ..)).not_ge (hdown M)

theorem return_spec (v : ℕ → ℕ) (B : ℕ) (h : ∀ N, ∃ j ≥ N, v j ≤ B) (n : ℕ) :
    n < (Nat.find (h (n+1))) ∧ v ((Nat.find (h (n+1)))) ≤ B := Nat.find_spec (h (n+1))

theorem return_injective_on_small (v : ℕ → ℕ) (B : ℕ) (h : ∀ N, ∃ j ≥ N, v j ≤ B) :
    Set.InjOn (fun n => Nat.find (h (n+1))) {n | v n ≤ B} := by
  have hlt {i j : ℕ} (hij : i < j) (hj : v j ≤ B) :
      (Nat.find (h (i+1))) < (Nat.find (h (j+1))) :=
    lt_of_le_of_lt (Nat.find_min' (h (i+1)) ⟨hij, hj⟩) (return_spec v B h j).1
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ne_of_lt (hlt hij hj) he).elim
  · exact hij
  · exact (ne_of_lt (hlt hij hi) he.symm).elim

theorem return_value_bounded (f w : ℕ → ℕ) (B : ℕ)
    (h : ∀ N, ∃ j ≥ N, w (f j) ≤ B)
    (hcap : ∀ n, B < w (f n) → f (n+1) ≤ 2 ^ w (f n))
    (hweight : ∀ x L, 0 < L → x ≤ 2 ^ L → w x ≤ L)
    (n L : ℕ) (hL : 0 < L) (hfirst : f (n+1) ≤ 2^L) :
    f ((Nat.find (h (n+1)))) ≤ 2^L := by
  let R := (Nat.find (h (n+1)))
  have hR : n < R := (return_spec (w ∘ f) B h n).1
  have hbound : ∀ t, n + 1 + t ≤ R → f (n+1+t) ≤ 2^L := by
    intro t
    induction t with
    | zero => simpa using fun _ : n+1 ≤ R => hfirst
    | succ t ih =>
      intro ht
      have hlt : n + 1 + t < R := by omega
      have hbig : B < w (f (n+1+t)) := by
        by_contra! hn
        have hle : R ≤ n+1+t := Nat.find_min' (h (n+1)) ⟨by omega, hn⟩
        omega
      exact (hcap _ hbig).trans (Nat.pow_le_pow_right (by decide) (hweight _ _ hL (ih hlt.le)))
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hR
  change f R ≤ _
  rw [ht]
  exact hbound t ht.ge

theorem weight_one_frequent (f w : ℕ → ℕ)
    (hinj : Function.Injective f) (hpositive : ∀ n, 0 < w (f n))
    (hweight : ∀ x L, 0 < L → x ≤ 2^L → w x ≤ L)
    (hcut : (∃ N, ∀ n ≥ N, w (f n) ≠ 1) →
      ∃ B, ∀ n, B < w (f n) → f (n+1) ≤ 2 ^ w (f n))
    (hdepart : ∀ r, (∀ N, ∃ n ≥ N, w (f n) = r) →
      ∀ p : ℕ, p.Prime → ∃ n, w (f n) = r ∧ f (n+1) = p^r)
    (hcount : ∀ r B : ℕ, 0 < r → ∃ L : ℕ, 0 < L ∧
        ((Finset.range (2^L+1)).filter (fun x => w x ≤ B)).card <
        ((Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)).card) :
    ∀ N, ∃ n ≥ N, w (f n) = 1 := by
  classical
  by_contra! hnone
  obtain ⟨B,hB⟩ := hcut hnone
  have hdescent (n : ℕ) (hn : B < w (f n)) : w (f (n+1)) ≤ w (f n) :=
    hweight _ _ (hpositive n) (hB n hn)
  obtain ⟨r,hr⟩ := recurrent_of_descent_above (w ∘ f) B hdescent
  obtain ⟨n,_,he⟩ := hr 0
  have hrpos : 0 < r := he ▸ hpositive n
  have hrle : r ≤ B := by
    by_contra! hrB
    obtain ⟨p,hp,hpprime⟩ := Nat.exists_infinite_primes (2^r+1)
    obtain ⟨n, hn, hnext⟩ := hdepart r hr p hpprime
    have hpow : p ≤ p^r := by simpa using Nat.pow_le_pow_right hpprime.pos hrpos
    have hb := hB n (hn ▸ hrB)
    rw [hnext,hn] at hb
    omega
  have hlow (N : ℕ) : ∃ j ≥ N, w (f j) ≤ B := by
    obtain ⟨j,hj,he⟩ := hr N
    exact ⟨j,hj,(show w (f j) = r from he).le.trans hrle⟩
  obtain ⟨L,hL,hcard⟩ := hcount r B hrpos
  let P := (Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)
  let A := (Finset.range (2^L+1)).filter (fun x => w x ≤ B)
  let start (p : ℕ) := if hp : p.Prime then (hdepart r hr p hp).choose else 0
  have hstart (p : ℕ) (hp : p.Prime) :
      w (f (start p)) = r ∧ f (start p+1) = p^r := by
    simpa only [start, dif_pos hp] using (hdepart r hr p hp).choose_spec
  let g (p : ℕ) := f ((Nat.find (hlow (start p+1))))
  have hm : Set.MapsTo g P A := by
    intro p hp
    have ⟨hpprime,hbound⟩ := (Finset.mem_filter.mp hp).2
    have he := return_value_bounded f w B hlow hB hweight (start p) L hL
      (by rw [(hstart p hpprime).2]; exact hbound)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he),
      (return_spec (w ∘ f) B hlow (start p)).2⟩
  have hi : Set.InjOn g P := by
    intro p hp q hq he
    have hpp := (Finset.mem_filter.mp hp).2.1
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hs := return_injective_on_small (w ∘ f) B hlow
      (show w (f (start p)) ≤ B by rw [(hstart p hpp).1]; exact hrle)
      (show w (f (start q)) ≤ B by rw [(hstart q hqp).1]; exact hrle) (hinj he)
    have hx : p^r = q^r := (hstart p hpp).2.symm.trans
      ((congrArg (fun i => f (i+1)) hs).trans (hstart q hqp).2)
    exact Nat.pow_left_injective hrpos.ne' hx
  exact hcard.not_ge (Finset.card_le_card_of_injOn g hm hi)

end BucketWalk

lemma weight_one_recurs_of_prime_count
    (hcount : ∀ r B : ℕ, 0 < r → ∃ L : ℕ, 0 < L ∧
        ((Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B)).card <
        ((Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)).card) :
    ∀ N, ∃ n ≥ N, (Nat.digits 2 (a n)).sum = 1 := by
  have hinj : Function.Injective (fun n => a (n+1)) := by
    intro i j he
    exact Nat.succ.inj (a_injOn (Nat.succ_pos i) (Nat.succ_pos j) he)
  intro N
  obtain ⟨n,hn,hw⟩ := BucketWalk.weight_one_frequent (fun n => a (n+1))
    (fun x => (Nat.digits 2 x).sum) hinj (fun n => binary_weight_pos (a_succ_pos n))
    weight_le_of_le_two_pow cutoff_if_weight_one_finite recurring_prime_power_departures hcount N
  exact ⟨n+1,by omega,hw⟩

open scoped Pointwise

theorem binary_weight_eq_bitIndices_length (n : ℕ) :
    (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · by_cases hn : n=0
      · subst n; simp
      have h := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
      simpa [Nat.bit_false, zero_add, ih] using congrArg List.sum h
    · have h := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
      simpa [Nat.bit_true, Nat.add_comm 1 (2*n), ih, Nat.add_comm 1 _] using congrArg List.sum h

theorem sparse_binary_card (L B : ℕ) :
    ((Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B)).card ≤ (L+2)^B := by
  classical
  let S := insert 0 ((Finset.range (L+1)).image (fun i => 2^i : ℕ → ℕ))
  have hz : 0 ∈ S := Finset.mem_insert_self ..
  have hRep (K : ℕ) (l : List ℕ) (hl : l.length ≤ K) (hS : ∀ x ∈ l, x ∈ S) : l.sum ∈ K • S := by
    induction K generalizing l with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [this]
    | succ K ih =>
      cases l with
      | nil => exact Finset.zero_mem_nsmul hz
      | cons x l =>
        rw [List.sum_cons, Nat.add_comm x l.sum, succ_nsmul]
        exact Finset.add_mem_add (ih l (by simpa using hl) (fun y hy => hS y (by simp [hy])))
          (hS x (by simp))
  have hsub : (Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B) ⊆ B • S := by
    intro x hx
    obtain ⟨hL,hB⟩ := Finset.mem_filter.mp hx
    have hxbound : x ≤ 2^L := by simpa using hL
    rw [← Nat.sum_map_two_pow_bitIndices x]
    apply hRep
    · simpa [binary_weight_eq_bitIndices_length] using hB
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
          ((Nat.two_pow_le_of_mem_bitIndices hi).trans hxbound))), rfl⟩
  calc
    _ ≤ (B • S).card := Finset.card_le_card hsub
    _ ≤ S.card^B := Finset.card_nsmul_le
    _ ≤ _ := by
      apply Nat.pow_le_pow_left
      calc S.card ≤ ((Finset.range (L+1)).image (fun i => 2^i : ℕ → ℕ)).card + 1 := Finset.card_insert_le ..
           _ ≤ _ := by have h := Finset.card_image_le (s := Finset.range (L+1)) (f := fun i => 2^i); simpa using Nat.add_le_add_right h 1

theorem polynomial_lt_two_pow (C B : ℕ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in Filter.atTop, C^B * k^B < 2^k := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt B (by norm_num : 1 < (2:ℝ))
  have hcR : 0 < (C : ℝ)^B := by positivity
  filter_upwards [hlim.eventually_lt_const (show (0:ℝ) < (1/(C:ℝ)^B) by positivity)] with k hk
  change (k:ℝ)^B / 2^k < 1/(C:ℝ)^B at hk
  have h := (div_lt_div_iff₀ (show (0:ℝ) < 2^k by positivity) hcR).mp hk
  rw [one_mul, mul_comm] at h
  exact_mod_cast h

theorem prime_powers_outnumber_sparse_binary
    (hpi : ∃ K : ℕ, ∀ k ≥ K,
      (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card)
    (r B : ℕ) (hr : 0 < r) :
    ∃ L : ℕ, 0 < L ∧
      ((Finset.range (2^L+1)).filter (fun m => (Nat.digits 2 m).sum ≤ B)).card <
      ((Finset.range (2^L+1)).filter (fun p => Nat.Prime p ∧ p^r ≤ 2^L)).card := by
  obtain ⟨K,hK⟩ := hpi
  let C := 2*r+2
  obtain ⟨k,hkE,hkK,hk1⟩ := ((polynomial_lt_two_pow C B (by dsimp [C]; omega)).and
    ((Filter.eventually_ge_atTop K).and (Filter.eventually_ge_atTop 1))).exists
  let L := 2*k*r
  have hL : 0 < L := by dsimp [L]; positivity
  have hbase : L+2 ≤ C*k := by dsimp [L,C]; nlinarith
  have hpoly : (L+2)^B < 2^k := by
    exact (Nat.pow_le_pow_left hbase B).trans_lt ((mul_pow C k B) ▸ hkE)
  have hpk : (4^k)^r = 2^L := by change ((2^2)^k)^r=_; rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  have hpL : 4^k ≤ 2^L := hpk ▸ Nat.le_self_pow hr.ne' (4^k)
  have hsub : ((Finset.Icc 1 (4^k)).filter Nat.Prime) ⊆
      (Finset.range (2^L+1)).filter (fun p => Nat.Prime p ∧ p^r ≤ 2^L) := by
    intro p hp
    obtain ⟨hpI,hpr⟩ := Finset.mem_filter.mp hp
    have hpb := (Finset.mem_Icc.mp hpI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpb.trans hpL)),
      hpr, (Nat.pow_le_pow_left hpb r).trans hpk.le⟩
  refine ⟨L,hL,(sparse_binary_card L B).trans_lt (hpoly.trans_le ?_)⟩
  calc
    2^k ≤ (2*k+1)*2^k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := (hK k hkK).le.trans (Finset.card_le_card hsub)

theorem dyadic_primeCounting_bound (t : ℕ) (ht : 0 < t) :
    2^t ≤ (t+1) + t * Nat.primeCounting (2^t) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have hlog : Real.log ((2:ℝ)^t+1) ≤ (t+1)*Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^(t+1)) := Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = _ := by rw [Real.log_pow]; push_cast; rfl
  have hh := Chebyshev.pi_ge (2^t)
  push_cast at hh
  rw [Real.log_pow] at hh
  have hpos : 0 < (t:ℝ)*Real.log 2 := mul_pos (by exact_mod_cast ht) h2
  have hb := (div_le_iff₀ hpos).mp hh
  have hmain : (2:ℝ)^t ≤ ((t:ℝ)+1) + t * (Nat.primeCounting (2^t) : ℝ) := by
    apply (le_of_mul_le_mul_right _ h2)
    nlinarith
  exact_mod_cast hmain

theorem eventual_prime_count_for_greedy :
    ∃ K : ℕ, ∀ k ≥ K,
      (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card := by
  apply Filter.eventually_atTop.mp
  filter_upwards [polynomial_lt_two_pow 3 2 (by decide), Filter.eventually_ge_atTop 1] with k hk hk1
  have hcount (z : ℕ) : Nat.primeCounting z = ((Finset.Icc 1 z).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨⟨hp'.pos, by omega⟩,hp'⟩
    · rintro ⟨⟨_,hp⟩,hp'⟩; exact ⟨by omega,hp'⟩
  rw [← hcount]
  have ht := dyadic_primeCounting_bound (2*k) (by omega)
  rw [pow_mul, show (2:ℕ)^2 = 4 by decide] at ht
  by_contra! h
  let u := (2:ℕ)^k
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : 1 ≤ u := hu
  have hbound : (2*k+1)^2 < u := by
    have he : 2*k+1 ≤ 3*k := by omega
    exact (Nat.pow_le_pow_left he 2).trans_lt ((mul_pow (3:ℕ) k 2) ▸ hk)
  have hcomp :
      2*k+1 + (2*k)*Nat.primeCounting (4^k) < u^2 := by
    calc
      _ ≤ (2*k+1)*u + 2*k*((2*k+1)*u) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.mul_le_mul_left _ h)
      _ = (2*k+1)^2*u := by ring
      _ < u*u := Nat.mul_lt_mul_of_pos_right hbound hu
      _ = u^2 := (pow_two _).symm
  have he : u^2 = 4^k := by dsimp [u]; rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl
  omega

/-- The Chebyshev step is closed in the kernel. -/
theorem prime_count_estimate : H1 := eventual_prime_count_for_greedy

/-- Powers of two recur arbitrarily late among the terms. -/
theorem unbounded_weight_one : ∀ N, ∃ n ≥ N, (Nat.digits 2 (a n)).sum = 1 :=
  weight_one_recurs_of_prime_count (prime_powers_outnumber_sparse_binary prime_count_estimate)

/-- In particular, the greedy walk visits every ordinary prime. -/
theorem every_prime_occurs (p : ℕ) (hp : p.Prime) : ∃ i : ℕ, 0 < i ∧ a i = p := by
  apply greedy_exhaustion a (fun x => (Nat.digits 2 x).sum) (fun x => x.properDivisors.card)
    a_injOn a_greedy_le p hp.pos
  simpa [hp.properDivisors] using unbounded_weight_one

lemma odd_with_weight (u : ℕ) : ∃ b : ℕ, 0 < b ∧ Odd b ∧
    (Nat.digits 2 b).sum = u+1 ∧ (0 < u → 1 < b) := by
  induction u with
  | zero => exact ⟨1, by decide, by decide, by decide, by omega⟩
  | succ u ih =>
    obtain ⟨b,hb,_,hw,_⟩ := ih
    refine ⟨1+2*b, by omega, ⟨b,by omega⟩, ?_, by omega⟩
    rw [Nat.digits_add 2 (by decide) 1 b (by decide) (.inl (by decide)), List.sum_cons, hw]
    omega

lemma permutation_of_recurrent_weights
    (h : ∀ u : ℕ, 0 < u → ∀ B, ∃ n ≥ B, (Nat.digits 2 (a n)).sum = u) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, a_injOn, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact a_succ_pos i
  · intro m hm
    change 1 ≤ m at hm
    by_cases ho : m = 1
    · subst m
      exact ⟨1,by decide,rfl⟩
    have hd : 0 < m.properDivisors.card :=
      Finset.card_pos.mpr ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)⟩
    obtain ⟨i,hi,he⟩ := greedy_exhaustion a (fun x => (Nat.digits 2 x).sum)
      (fun x => x.properDivisors.card) a_injOn a_greedy_le m hm (h _ hd)
    exact ⟨i,hi,he⟩

end PopSieve.Walk
end

/-! ## Uniform distribution of joint digit sums on odd progressions -/

section
/-! Binary concatenation and bounded-rank digit splitting. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

theorem po_pop_zero : pop 0 = 0 := by simp [pop]

theorem po_pop_split (k a b : ℕ) (hb : b < 2^k) :
    pop (a * 2^k + b) = pop a + pop b := by
  by_cases ha : a = 0
  · simp [ha, po_pop_zero]
  have hl : (Nat.digits 2 b).length ≤ k := (Nat.digits_length_le_iff (by decide : 1 < 2) _).2 hb
  have he := Nat.digits_append_zeroes_append_digits
    (k := k - (Nat.digits 2 b).length) (m := a) (n := b) (by decide : 1 < 2) (Nat.pos_of_ne_zero ha)
  rw [Nat.add_sub_of_le hl] at he
  have h' : a * 2^k + b = b + 2^k * a := by ring
  rw [pop, h', ← he]
  simp [pop, add_comm]

theorem po_pop_moddiv (k n : ℕ) :
    pop n = pop (n / 2^k) + pop (n % 2^k) := by
  conv_lhs => rw [← Nat.div_add_mod n (2^k), mul_comm]
  exact po_pop_split k _ _ (Nat.mod_lt _ (by positivity))

private def sigT (R : Finset ℕ) (D : ℕ) := (r : R) → Fin (2 * r.val + 1) × Fin D

private instance (R : Finset ℕ) (D : ℕ) : Fintype (sigT R D) :=
  inferInstanceAs (Fintype ((r : R) → Fin (2 * r.val + 1) × Fin D))

private instance (R : Finset ℕ) (D : ℕ) : DecidableEq (sigT R D) := Classical.decEq _

theorem po_blockRank (R S : Finset ℕ) (D : ℕ) (hD : 0 < D) :
    BlockRank (rare R S D) := by
  classical
  let K := Fintype.card (sigT R D)
  let e : sigT R D ≃ Fin K := Fintype.equivFin _
  refine ⟨K, fun L => ?_⟩
  let P := 2^L
  have hP : 0 < P := by positivity
  let input (b : ℕ) (hb : b < P) : sigT R D := fun r =>
    (⟨r.val * (2*b+1) / P, by
      apply (Nat.div_lt_iff_lt_mul hP).2
      have h : 2*b+1 ≤ 2*P := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (by nlinarith)⟩,
     ⟨pop (r.val * (2*b+1) % P) % D, Nat.mod_lt _ hD⟩)
  let U (σ : sigT R D) (a : ℕ) : ℝ :=
    if ∀ r : R, (pop (2*r.val*a+(σ r).1.val)+(σ r).2.val) % D ∈ S then 1 else 0
  let V (σ : sigT R D) (b : ℕ) : ℝ :=
    if hb : b < P then if σ = input b hb then 1 else 0 else 0
  let UF : ℕ → ℕ → ℝ := fun i a => if hi : i < K then U (e.symm ⟨i,hi⟩) a else 0
  let VF : ℕ → ℕ → ℝ := fun i b => if hi : i < K then V (e.symm ⟨i,hi⟩) b else 0
  refine ⟨UF, VF, ?_, ?_, ?_⟩
  · intro i hi a ha
    simp only [UF, dif_pos hi, U]
    split <;> norm_num
  · intro i hi b hb
    simp only [VF, dif_pos hi, V, dif_pos (show b < P from hb)]
    split <;> norm_num
  · intro a ha b hb
    change rare R S D (a * P + b) = _
    have hb' : b < P := hb
    have hsum : (∑ i ∈ range K, UF i a * VF i b) = ∑ σ : sigT R D, U σ a * V σ b := by
      have heq (i : ℕ) : UF i a * VF i b =
          if hi : i < K then U (e.symm ⟨i,hi⟩) a * V (e.symm ⟨i,hi⟩) b else 0 := by
        by_cases hi : i < K <;> simp [UF,VF,hi]
      simp_rw [heq]
      rw [← Finset.sum_fin_eq_sum_range (fun i : Fin K => U (e.symm i) a * V (e.symm i) b)]
      exact Fintype.sum_equiv e.symm
        (fun i => U (e.symm i) a * V (e.symm i) b)
        (fun σ => U σ a * V σ b) (fun _ => rfl)
    rw [hsum]
    have hsel : (∑ σ : sigT R D, U σ a * V σ b) = U (input b hb') a := by
      simp [V, hb', mul_ite, mul_zero, mul_one]
    rw [hsel]
    have hcondition : (∀ r ∈ R, pop (r * (2 * (a * P + b) + 1)) % D ∈ S) ↔
        (∀ r : R, (pop (2 * r.val * a + (input b hb' r).1.val) +
          (input b hb' r).2.val) % D ∈ S) := by
      have hpop (r : R) :
          pop (r.val * (2 * (a * P + b) + 1)) % D =
          (pop (2 * r.val * a + (input b hb' r).1.val) + (input b hb' r).2.val) % D := by
        let y := r.val * (2*b+1)
        have hdecomp :
            r.val * (2 * (a * P + b) + 1) = (2 * r.val * a + y / P) * P + y % P := by
          have h := Nat.div_add_mod y P
          dsimp [y] at h ⊢
          nlinarith [h]
        rw [hdecomp, po_pop_split L _ _ (Nat.mod_lt _ hP)]
        dsimp [input, y]
        simp [P, Nat.add_mod_mod]
      constructor
      · intro h r
        rw [← hpop r]
        exact h r.val r.property
      · intro h r hr
        rw [hpop ⟨r,hr⟩]
        exact h ⟨r,hr⟩
    simp [rare, U, hcondition]

end PopSieve
end
end

section
/-! Two nearby increment tests isolate one popcount coordinate. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

abbrev PoVec (R : Finset ℕ) (D : ℕ) := R → ZMod D

def poVec (R : Finset ℕ) (D x : ℕ) : PoVec R D := fun r => (pop (r.val*x) : ZMod D)

theorem po_pop_power_minus_one (j : ℕ) : pop (2^j - 1) = j := by
  induction j with
  | zero => simp [po_pop_zero]
  | succ j ih =>
    have hpow : 0 < (2:ℕ)^j := by positivity
    have he : (2:ℕ)^(j+1)-1 = (2^j-1)*2+1 := by rw [pow_succ]; omega
    rw [he]
    have hs := po_pop_split 1 (2^j-1) 1 (by decide)
    simpa [ih, show pop 1 = 1 by rfl] using hs

theorem po_coprime_power_of_odd (r j : ℕ) (hr : Odd r) : Nat.Coprime r (2^j) :=
  hr.coprime_two_right.pow_right _

theorem po_congruence_solve (r m z : ℕ) (hm : 0 < m) (hc : Nat.Coprime r m) :
    ∃ u < m, r*u ≡ z [MOD m] := by
  let f : Fin m → Fin m := fun u => ⟨r*u.val % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro a b h
    have hmod : r * a.val ≡ r * b.val [MOD m] := congrArg Fin.val h
    have hab := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one hmod
    exact Fin.ext (by
      change a.val % m = b.val % m at hab
      rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hab)
  have hsurj := Finite.injective_iff_surjective.mp hinj
  obtain ⟨u,hu⟩ := hsurj ⟨z % m,Nat.mod_lt _ hm⟩
  exact ⟨u.val,u.isLt,congrArg Fin.val hu⟩

theorem po_inc_test (r j u : ℕ) (hr : 1 ≤ r) (hj : r < 2^j)
    (hu : r*u ≡ 2^j-1 [MOD 2^(j+1)]) :
    pop (r*(u+1)) + j = pop (r*u) + (1+pop (r-1)) := by
  have hpow : 0 < (2:ℕ)^j := by positivity
  let A := r*u / 2^(j+1)
  have hmod : r*u % 2^(j+1) = 2^j-1 := by
    change r*u % 2^(j+1) = _ % 2^(j+1) at hu
    have hlt : 2^j-1 < 2^(j+1) := by rw [pow_succ]; omega
    exact hu.trans (Nat.mod_eq_of_lt hlt)
  have hstart : r*u = A*2^(j+1)+(2^j-1) := by
    have hh := Nat.div_add_mod (r*u) (2^(j+1))
    simpa [A, hmod, mul_comm] using hh.symm
  have hend : r*(u+1) = A*2^(j+1)+(2^j+(r-1)) := by
    rw [mul_add, mul_one, hstart]
    omega
  have hb : 2^j+(r-1) < 2^(j+1) := by rw [pow_succ]; omega
  have hb' : 2^j-1 < 2^(j+1) := by rw [pow_succ]; omega
  have hlow : pop (2^j+(r-1)) = 1+pop (r-1) := by
    have h := po_pop_split j 1 (r-1) (by omega)
    simpa [pop] using h
  have hp0 : pop (r*u) = pop A + j := by
    calc
      pop (r*u) = pop (A*2^(j+1)+(2^j-1)) := congrArg pop hstart
      _ = pop A + j := by rw [po_pop_split _ _ _ hb', po_pop_power_minus_one]
  rw [hend, po_pop_split _ _ _ hb, hlow, hp0]
  omega

theorem po_inc_nooverflow (r T u v : ℕ)
    (huv : u ≡ v [MOD 2^T])
    (hno : (r*u) % 2^T + r < 2^T) :
    pop (r*(u+1)) + pop (r*v) = pop (r*(v+1)) + pop (r*u) := by
  have hmod : r*u % 2^T = r*v % 2^T := huv.mul_left r
  let z := r*u % 2^T
  let A := r*u / 2^T
  let B := r*v / 2^T
  have ha : r*u = A*2^T+z := by
    simpa [A,z,mul_comm] using (Nat.div_add_mod (r*u) (2^T)).symm
  have hb : r*v = B*2^T+z := by
    simpa [B,z,hmod,mul_comm] using (Nat.div_add_mod (r*v) (2^T)).symm
  have hza : z < 2^T := Nat.mod_lt _ (by positivity)
  have hza' : z+r < 2^T := hno
  have ha' : r*(u+1) = A*2^T+(z+r) := by rw [mul_add,mul_one,ha,add_assoc]
  have hb' : r*(v+1) = B*2^T+(z+r) := by rw [mul_add,mul_one,hb,add_assoc]
  conv_lhs =>
    rw [ha',hb,po_pop_split _ _ _ hza',po_pop_split _ _ _ hza]
  conv_rhs =>
    rw [hb',ha,po_pop_split _ _ _ hza',po_pop_split _ _ _ hza]
  omega

theorem po_factor_odd (R : Finset ℕ) (hF : Factors R) (r : R) : Odd r.val := by
  rcases hF.2.1 r.val r.property with h | h
  · simp [h]
  · exact h.2

theorem po_factor_noDiv (R : Finset ℕ) (hF : Factors R) {r s : R} (hne : r ≠ s) :
    ¬ r.val ∣ s.val := by
  intro hdiv
  rcases hF.2.1 r.val r.property with hr | hr
  · apply hne
    apply Subtype.ext
    have he : R = {1} := hF.2.2 (hr ▸ r.property)
    have hs : s.val = 1 := by simpa [he] using s.property
    exact hr.trans hs.symm
  · rcases hF.2.1 s.val s.property with hs | hs
    · rw [hs] at hdiv
      exact hr.1.ne_one (Nat.dvd_one.mp hdiv)
    · exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hr.1 hs.1).1 hdiv))

theorem po_mod_test_small (r T j u : ℕ) (hT : T ≤ j) (hu : r*u ≡ 2^j-1 [MOD 2^(j+1)]) :
    r*u+1 ≡ 0 [MOD 2^T] := by
  have hp : 0 < (2:ℕ)^j := by positivity
  have h1 := hu.add_right 1
  rw [Nat.sub_add_cancel (by omega)] at h1
  exact (h1.of_dvd (pow_dvd_pow _ (by omega : T ≤ j+1))).trans
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hT))

theorem po_nonoverflow_of_noDiv (r s T u : ℕ) (_hr : 0 < r)
    (hS : s < 2^T) (hp : r*s < 2^T) (hnd : ¬ r ∣ s)
    (hu : r*u+1 ≡ 0 [MOD 2^T]) : (s*u) % 2^T + s < 2^T := by
  by_contra! hbad
  let P := 2^T
  let c := P - (s*u) % P
  have hz : (s*u) % P < P := Nat.mod_lt _ (by positivity)
  change (s*u) % P + s ≥ P at hbad
  have hc : c ≤ s := by dsimp [c]; omega
  have hrc : r*c < P := lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hp
  have hsc : s*u+c ≡ 0 [MOD P] := by
    change (s*u+c) % P = 0 % P
    have hh : (s*u)%P+c=P := by dsimp [c]; omega
    rw [← Nat.mod_add_mod, hh]
    simp
  have h1 : (r*s*u)+s ≡ 0 [MOD P] := by
    have hh := hu.mul_left s
    simpa only [mul_add,mul_one,mul_zero,show s*(r*u)=r*s*u by ring] using hh
  have h2 : (r*s*u)+r*c ≡ 0 [MOD P] := by
    have hh := hsc.mul_left r
    simpa only [mul_add,mul_zero,mul_assoc] using hh
  have he := (h1.trans h2.symm).add_left_cancel' (r*s*u)
  change s%P = (r*c)%P at he
  rw [Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hrc] at he
  exact hnd ⟨c,he⟩

def poUnit (R : Finset ℕ) (D : ℕ) (i : R) : PoVec R D :=
  fun j => if j = i then 1 else 0

theorem po_tests (R : Finset ℕ) (D : ℕ) (hF : Factors R) :
    ∃ h : ℕ, ∀ i : R, ∃ u v : ℕ, u+1 < 2^h ∧ v+1 < 2^h ∧
    poVec R D (u+1) + poVec R D v =
      poVec R D u + poVec R D (v+1) + poUnit R D i := by
  classical
  let C := R.sup id
  let T := C*C+1
  let L := T+1
  have hpow : C*C < (2:ℕ)^T := lt_trans (by dsimp [T]; omega) (Nat.lt_two_pow_self : T < 2^T)
  have hR (i : R) : i.val ≤ C := Finset.le_sup (f := id) i.property
  have hpos (i : R) : 0 < i.val := (po_factor_odd R hF i).pos
  have hlt (i : R) : i.val < 2^T := by
    exact lt_of_le_of_lt (by nlinarith [hR i,hpos i]) hpow
  have hmul (i r : R) : i.val*r.val < 2^T := lt_of_le_of_lt
    (Nat.mul_le_mul (hR i) (hR r)) hpow
  refine ⟨L+3, fun i => ?_⟩
  obtain ⟨u,hu,huq⟩ := po_congruence_solve i.val (2^(L+1)) (2^L-1)
    (by positivity) (po_coprime_power_of_odd _ _ (po_factor_odd R hF i))
  obtain ⟨v,hv,hvq⟩ := po_congruence_solve i.val (2^(L+1+1)) (2^(L+1)-1)
    (by positivity) (po_coprime_power_of_odd _ _ (po_factor_odd R hF i))
  have huv : u ≡ v [MOD 2^T] := by
    have hu0 := po_mod_test_small i.val T L u (by dsimp [L]; omega) huq
    have hv0 := po_mod_test_small i.val T (L+1) v (by dsimp [L]; omega) hvq
    exact Nat.ModEq.cancel_left_of_coprime
      (po_coprime_power_of_odd _ _ (po_factor_odd R hF i)).symm.gcd_eq_one
      ((hu0.trans hv0.symm).add_right_cancel' 1)
  refine ⟨u,v,?_,?_,?_⟩
  · rw [show L+3=L+1+2 by omega,pow_add]
    omega
  · rw [show L+3=L+1+1+1 by omega,pow_add]
    omega
  funext r
  by_cases he : r = i
  · subst r
    have hL : i.val < 2^L := lt_of_lt_of_le (hlt i) (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega))
    have hL' : i.val < 2^(L+1) := by rw [pow_succ]; omega
    have ha := po_inc_test i.val L u (hpos i) hL huq
    have hb := po_inc_test i.val (L+1) v (hpos i) hL' hvq
    have hn : pop (i.val*(u+1)) + pop (i.val*v) =
        pop (i.val*u) + pop (i.val*(v+1))+1 := by omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod D)) hn
    simpa [poVec,poUnit] using hcast
  · have hov := po_nonoverflow_of_noDiv i.val r.val T u (hpos i) (hlt r)
      (hmul i r) (po_factor_noDiv R hF (Ne.symm he))
      (po_mod_test_small _ _ _ _ (by dsimp [L]; omega) huq)
    have hn := po_inc_nooverflow r.val T u v huv hov
    have hcast := congrArg (fun n : ℕ => (n : ZMod D)) hn
    simpa [poVec,poUnit,he,add_comm] using hcast

end PopSieve
end
end

section
/-! Guarded pairs of test centers with the same odd-modulus residue. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

theorem po_pow_period (q : ℕ) (hq : Odd q) : ∃ d > 0, 2^d ≡ 1 [MOD q] := by
  let f : Fin (q+1) → Fin q := fun i => ⟨2^i.val % q, Nat.mod_lt _ hq.pos⟩
  have hno : ¬ Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    simp at hc
  obtain ⟨a,b,hab,hneq⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra! h
    exact hno (fun a b hab => h a b hab)
  have aux (a b : Fin (q+1)) (he : f a = f b) (hlt : a.val < b.val) :
      ∃ d > 0, 2^d ≡ 1 [MOD q] := by
    have hh : 2^b.val ≡ 2^a.val [MOD q] := congrArg Fin.val he.symm
    have heq : b.val = a.val + (b.val-a.val) := by omega
    rw [heq, pow_add] at hh
    have hh' : 2^a.val*2^(b.val-a.val) ≡ 2^a.val*1 [MOD q] := by
      simpa only [mul_one] using hh
    exact ⟨b.val-a.val, by omega, hh'.cancel_left_of_coprime (hq.coprime_two_left.pow_left a.val).symm.gcd_eq_one⟩
  rcases lt_or_gt_of_ne (fun h => hneq (Fin.ext h)) with h | h
  · exact aux a b hab h
  · exact aux b a hab.symm h

structure PoPacked (R : Finset ℕ) (D g W t : ℕ) (v : PoVec R D) : Prop where
  fits : t < 2^W
  low : 2^g ∣ t
  timesFits : ∀ r : R, r.val*t < 2^W
  vec : poVec R D t = v

theorem po_packed_zero (R : Finset ℕ) (D g : ℕ) : PoPacked R D g 0 0 0 := by
  refine ⟨by decide, dvd_zero _, ?_, ?_⟩
  · intro r
    simp
  · funext r
    simp [poVec, po_pop_zero]

private theorem po_combine_bound (w v a b : ℕ) (ha : a < 2^w) (hb : b < 2^v) :
    a+2^w*b < 2^(w+v) := by
  rw [pow_add]
  have h : b+1 ≤ 2^v := hb
  calc
    a+2^w*b < 2^w*(b+1) := by rw [mul_add,mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem po_packed_append {R : Finset ℕ} {D g W V a b : ℕ} {u v : PoVec R D}
    (ha : PoPacked R D g W a u) (hb : PoPacked R D g V b v) :
    PoPacked R D g (W+V) (a+2^W*b) (u+v) := by
  refine ⟨po_combine_bound W V a b ha.fits hb.fits,
    dvd_add ha.low (dvd_mul_of_dvd_right hb.low _), ?_, ?_⟩
  · intro r
    rw [mul_add, show r.val*(2^W*b)=2^W*(r.val*b) by ring]
    exact po_combine_bound W V _ _ (ha.timesFits r) (hb.timesFits r)
  · funext r
    have hu := congrFun ha.vec r
    have hv := congrFun hb.vec r
    change poVec R D (a+2^W*b) r = u r+v r
    rw [← hu, ← hv]
    simp only [poVec]
    rw [show r.val*(a+2^W*b)=(r.val*b)*2^W+r.val*a by ring,
      po_pop_split _ _ _ (ha.timesFits r), Nat.cast_add, add_comm]

theorem po_center {R : Finset ℕ} {D g W h u : ℕ}
    (hu : u < 2^h) (hW : h+2*g ≤ W) (hg : ∀ r : R, r.val < 2^g) :
    PoPacked R D g W (2^g*u) (poVec R D u) := by
  have hg' : g+h ≤ W := by omega
  have hfit : 2^g*u < 2^(g+h) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
  refine ⟨hfit.trans_le (Nat.pow_le_pow_right (by decide) hg'), dvd_mul_right _ _, ?_, ?_⟩
  · intro r
    have hm : r.val*(2^g*u) < 2^g*(2^g*2^h) := by
      have h1 := Nat.mul_le_mul_left r.val hfit.le
      have h2 := Nat.mul_lt_mul_of_pos_right (hg r) (by positivity : 0 < (2:ℕ)^(g+h))
      rw [pow_add] at h1 h2
      exact h1.trans_lt h2
    rw [← pow_add, ← pow_add] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · funext r
    simp only [poVec]
    rw [show r.val*(2^g*u)=(r.val*u)*2^g+0 by ring, po_pop_split _ _ _ (by positivity)]
    simp [po_pop_zero]

theorem po_pair_options (R : Finset ℕ) (D q : ℕ) (hF : Factors R) (hq : Odd q) :
    ∃ W g : ℕ, 0 < W ∧ g ≤ W ∧ (∀ r : R, r.val < 2^g) ∧
      ∀ i : R, ∃ b : PoVec R D, ∃ res v₀ v₁ : ℕ,
        PoPacked R D g W v₀ b ∧ PoPacked R D g W v₁ (b + poUnit R D i) ∧
        v₀ ≡ res [MOD q] ∧ v₁ ≡ res [MOD q] := by
  obtain ⟨h,hh⟩ := po_tests R D hF
  obtain ⟨p,hp,hpow⟩ := po_pow_period q hq
  let g := R.sup id+1
  have hg (r : R) : r.val < 2^g := by
    have hl : r.val ≤ R.sup id := Finset.le_sup (f := id) r.property
    have hl' : r.val < g := Nat.lt_succ_of_le hl
    exact hl'.trans (Nat.lt_two_pow_self : g < 2^g)
  let W := p*(h+2*g+1)
  have hW0 : h+2*g+1 ≤ W := by
    dsimp [W]
    exact le_mul_of_one_le_left' hp
  have hW : h+2*g ≤ W := by omega
  have hWmod : 2^W ≡ 1 [MOD q] := by
    simpa [W,pow_mul] using (hpow.pow (h+2*g+1))
  refine ⟨W+W,g,by omega,by omega,hg,fun i => ?_⟩
  obtain ⟨u,v,hu,hv,he⟩ := hh i
  let c (b : ℕ) := 2^g*b
  have hu0 : u < 2^h := by omega
  have hv0 : v < 2^h := by omega
  let a := c u + 2^W*c (v+1)
  let a' := c (u+1) + 2^W*c v
  let b := poVec R D u + poVec R D (v+1)
  have ha : PoPacked R D g (W+W) a b :=
    po_packed_append (po_center hu0 hW hg) (po_center hv hW hg)
  have ha' : PoPacked R D g (W+W) a' (b+poUnit R D i) := by
    rw [← he]
    exact po_packed_append (po_center hu hW hg) (po_center hv0 hW hg)
  have hmod : a' ≡ a [MOD q] := by
    dsimp [a',a]
    have h₁ := (hWmod.mul_right (c v)).add_left (c (u+1))
    have h₂ := (hWmod.mul_right (c (v+1))).add_left (c u)
    rw [one_mul] at h₁ h₂
    rw [show c (u+1)+c v=c u+c (v+1) by dsimp [c];ring] at h₁
    exact h₁.trans h₂.symm
  exact ⟨b,a,a,a',ha,ha',Nat.ModEq.refl _,hmod⟩

end PopSieve
end
end

section
/-! Pack a residue-preserving representative for every digital vector. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

theorem po_repeat_options {R : Finset ℕ} {D g W q : ℕ}
    (b e : PoVec R D) (res t₀ t₁ : ℕ)
    (h₀ : PoPacked R D g W t₀ b) (h₁ : PoPacked R D g W t₁ (b+e))
    (hm₀ : t₀ ≡ res [MOD q]) (hm₁ : t₁ ≡ res [MOD q]) (N : ℕ) :
    ∃ newRes : ℕ, ∀ m ≤ N, ∃ t : ℕ,
      PoPacked R D g (N*W) t (N • b + m • e) ∧ t ≡ newRes [MOD q] := by
  induction N with
  | zero =>
    refine ⟨0, fun m hm => ?_⟩
    have heq : m = 0 := by omega
    subst m
    simpa using (show ∃ t : ℕ, PoPacked R D g 0 t 0 ∧ t ≡ 0 [MOD q] from
      ⟨0,po_packed_zero R D g,Nat.ModEq.refl _⟩)
  | succ N iH =>
    obtain ⟨oldRes,iH⟩ := iH
    refine ⟨oldRes+2^(N*W)*res,fun m hm => ?_⟩
    rw [Nat.succ_mul]
    by_cases h : m ≤ N
    · obtain ⟨a,ha,hma⟩ := iH m h
      refine ⟨a+2^(N*W)*t₀, ?_, hma.add (hm₀.mul_left _)⟩
      have p := po_packed_append ha h₀
      convert p using 1
      rw [succ_nsmul]
      abel
    · have heq : m = N+1 := by omega
      subst m
      obtain ⟨a,ha,hma⟩ := iH N le_rfl
      refine ⟨a+2^(N*W)*t₁, ?_, hma.add (hm₁.mul_left _)⟩
      have p := po_packed_append ha h₁
      convert p using 1
      rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]
      abel

theorem po_only_coord (R : Finset ℕ) (D : ℕ) [NeZero D] (v : PoVec R D) (i : R) :
    (v - (v i).val • poUnit R D i) i = 0 := by
  change v i - (v i).val • (if i = i then 1 else 0) = 0
  simp [nsmul_eq_mul]

theorem po_other_coord (R : Finset ℕ) (D : ℕ) (v : PoVec R D) {i j : R} (h : j ≠ i) :
    (v - (v i).val • poUnit R D i) j = v j := by
  change v j - (v i).val • (if j = i then 1 else 0) = v j
  simp [h]

theorem po_pack_set {R : Finset ℕ} {D g W q : ℕ} [NeZero D]
    (options : ∀ i : R, ∃ b : PoVec R D, ∃ res t₀ t₁ : ℕ,
      PoPacked R D g W t₀ b ∧ PoPacked R D g W t₁ (b+poUnit R D i) ∧
      t₀ ≡ res [MOD q] ∧ t₁ ≡ res [MOD q]) (I : Finset R) :
    ∃ b : PoVec R D, ∃ res : ℕ,
      ∀ v : PoVec R D, (∀ i ∉ I, v i = 0) →
        ∃ t : ℕ, PoPacked R D g (I.card*(D*W)) t (b+v) ∧ t ≡ res [MOD q] := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,0,fun v hv => ?_⟩
    have he : v = 0 := by
      funext i
      exact hv i (by simp)
    subst v
    simpa using (show ∃ t : ℕ, PoPacked R D g 0 t 0 ∧ t ≡ 0 [MOD q] from
      ⟨0,po_packed_zero R D g,Nat.ModEq.refl _⟩)
  | @insert i I hi iH =>
    obtain ⟨oldBase,oldRes,iH⟩ := iH
    obtain ⟨b,res,t₀,t₁,h₀,h₁,hm₀,hm₁⟩ := options i
    obtain ⟨wres,hw⟩ := po_repeat_options b (poUnit R D i) res t₀ t₁ h₀ h₁ hm₀ hm₁ D
    let w := I.card*(D*W)
    refine ⟨oldBase+D • b,oldRes+2^w*wres,fun v hv => ?_⟩
    let u := v-(v i).val • poUnit R D i
    have hu (j : R) (hj : j ∉ I) : u j = 0 := by
      by_cases he : j = i
      · subst j
        exact po_only_coord R D v i
      · have hj' : j ∉ insert i I := by simp [he,hj]
        exact (po_other_coord R D v he).trans (hv j hj')
    obtain ⟨a,pa,ma⟩ := iH u hu
    obtain ⟨c,pc,mc⟩ := hw (v i).val (ZMod.val_lt _).le
    refine ⟨a+2^w*c, ?_,ma.add (mc.mul_left _)⟩
    have p := po_packed_append pa pc
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    convert p using 1
    dsimp [u]
    abel

theorem po_section (R : Finset ℕ) (D q : ℕ) [NeZero D]
    (hF : Factors R) (hq : Odd q) :
    ∃ W g res : ℕ, 0 < W ∧ g ≤ W ∧ (∀ r : R, r.val < 2^g) ∧
      ∃ t : PoVec R D → ℕ,
        (∀ v, PoPacked R D g W (t v) v ∧ t v ≡ res [MOD q]) ∧
        Function.Injective t := by
  classical
  obtain ⟨W,g,hW,hgW,hg,hopt⟩ := po_pair_options R D q hF hq
  let I : Finset R := univ
  obtain ⟨b,res,hex⟩ := po_pack_set hopt I
  let Z := I.card*(D*W)
  have hI : 0 < I.card := by
    obtain ⟨r,hr⟩ := hF.1
    exact Finset.card_pos.mpr ⟨⟨r,hr⟩,mem_univ _⟩
  have hZ : 0 < Z := Nat.mul_pos hI (Nat.mul_pos (NeZero.pos D) hW)
  have h (v : PoVec R D) : ∃ t,
      PoPacked R D g Z t v ∧ t ≡ res [MOD q] := by
    obtain ⟨x,hp,hm⟩ := hex (v-b) (by simp [I])
    refine ⟨x,?_,hm⟩
    convert hp using 1
    abel
  choose t ht using h
  have hgZ : g ≤ Z := by
    apply hgW.trans
    dsimp [Z]
    have hDW : W ≤ D*W := by
      simpa using Nat.mul_le_mul_right W (NeZero.pos D)
    exact hDW.trans (by simpa using Nat.mul_le_mul_right (D*W) hI)
  refine ⟨Z,g,res,hZ,hgZ,hg,t,ht,?_⟩
  intro v w htw
  have hv := (ht v).1.vec
  have hw := (ht w).1.vec
  exact hv.symm.trans (htw ▸ hw)

end PopSieve
end
end

section
/-! An isolated representative block cancels its centered digit statistic. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

private theorem po_join_fit (a b x y : ℕ) (hx : x < 2^a) (hy : y < 2^b) :
    x+2^a*y < 2^(a+b) := by
  calc
    x+2^a*y < 2^a*(y+1) := by rw [mul_add,mul_one]; omega
    _ ≤ 2^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hy

theorem po_isolated {R : Finset ℕ} {D g W t a l u : ℕ} {v : PoVec R D}
    (ht : PoPacked R D g W t v) (hW : g ≤ W) (hl : l < 2^a)
    (hg : ∀ r : R, r.val < 2^g) :
    poVec R D (2*(l+2^a*(t+2^W*u))+1) =
      poVec R D (2*l+1) + poVec R D u + v := by
  obtain ⟨x,hx⟩ := ht.low
  funext r
  have hW' : g+(W-g)=W := Nat.add_sub_of_le hW
  have hprod : r.val*x < 2^(W-g) := by
    have hp := ht.timesFits r
    rw [hx, ← hW', pow_add] at hp
    have hp' : 2^g*(r.val*x) < 2^g*2^(W-g) := by
      simpa only [mul_left_comm] using hp
    exact Nat.lt_of_mul_lt_mul_left hp'
  have hlo : r.val*(2*l+1) < 2^(a+g+1) := by
    have ht1 : 2*l+1 < (2:ℕ)^(a+1) := by rw [pow_succ]; omega
    have hh : r.val*(2*l+1) < 2^g*2^(a+1) := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hg r).le)
        (Nat.mul_lt_mul_of_pos_left ht1 (by positivity))
    rw [← pow_add, show g+(a+1)=a+g+1 by omega] at hh
    exact hh
  have hpart :
      r.val*(2*l+1) + 2^(a+g+1)*(r.val*x) < 2^(a+W+1) := by
    simpa only [show a+g+1+(W-g) = a+W+1 by omega] using
      po_join_fit (a+g+1) (W-g) _ _ hlo hprod
  have hdecomp :
      r.val*(2*(l+2^a*(t+2^W*u))+1) = (r.val*u)*2^(a+W+1) +
        ((r.val*x)*2^(a+g+1)+r.val*(2*l+1)) := by
    rw [hx,pow_add (m := a+W),pow_add (m := a+g)]
    simp only [pow_one,pow_add (m := a)]
    ring
  have hcenter : pop (r.val*t) = pop (r.val*x) := by
    rw [hx, show r.val*(2^g*x)=(r.val*x)*2^g+0 by ring,
      po_pop_split _ _ _ (by positivity), po_pop_zero, add_zero]
  have hv := congrFun ht.vec r
  change (pop (r.val*(2*(l+2^a*(t+2^W*u))+1)) : ZMod D) =
    (pop (r.val*(2*l+1)) : ZMod D)+(pop (r.val*u) : ZMod D)+v r
  rw [hdecomp, po_pop_split _ _ _ (by simpa only [add_comm, mul_comm (r.val*x)] using hpart),
    po_pop_split _ _ _ hlo, Nat.cast_add, Nat.cast_add, ← hcenter]
  change (_ : ZMod D) + ((_ : ZMod D) + (_ : ZMod D)) = _
  rw [show (pop (r.val*t) : ZMod D) = v r from hv]
  abel

private def po_indicator (R S : Finset ℕ) (D : ℕ) (v : PoVec R D) : ℝ := by
  classical
  exact if ∀ r : R, (v r).val ∈ S then 1 else 0

private theorem po_rare_indicator (R S : Finset ℕ) (D n : ℕ) [NeZero D] :
    rare R S D n = po_indicator R S D (poVec R D (2*n+1)) := by
  classical
  unfold rare po_indicator poVec
  simp only [ZMod.val_natCast]
  have hh : (∀ r ∈ R, pop (r * (2*n+1)) % D ∈ S) ↔
      ∀ r : R, pop (r.val * (2*n+1)) % D ∈ S :=
    ⟨fun h r => h r.val r.property, fun h r hr => h ⟨r,hr⟩⟩
  simp only [hh]

private theorem po_card_vec (R : Finset ℕ) (D : ℕ) [NeZero D] :
    Fintype.card (PoVec R D) = D^R.card := by
  simp [PoVec]

private theorem po_card_good (R S : Finset ℕ) (D : ℕ) [NeZero D] (hS : S ⊆ range D) :
    ((univ : Finset (PoVec R D)).filter (fun v => ∀ r : R, (v r).val ∈ S)).card =
      S.card^R.card := by
  classical
  let T : Finset (ZMod D) := S.image fun n : ℕ => (n : ZMod D)
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have h := congrArg ZMod.val he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (hS hx)),
      Nat.mod_eq_of_lt (mem_range.mp (hS hy))] using h
  have hh (z : ZMod D) : z.val ∈ S ↔ z ∈ T := by
    constructor
    · intro hz
      exact mem_image.mpr ⟨z.val, hz, ZMod.natCast_zmod_val _⟩
    · intro hz
      obtain ⟨n,hn,he⟩ := mem_image.mp hz
      have he' := congrArg ZMod.val he
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (hS hn))] at he'
      rwa [← he']
  let A := (univ : Finset (PoVec R D)).filter (fun v => ∀ r : R, (v r).val ∈ S)
  let e : A ≃ (R → T) :=
    { toFun := fun v r => ⟨v.val r, (hh _).1 ((mem_filter.mp v.property).2 r)⟩
      invFun := fun v => ⟨fun r => (v r).val,
        mem_filter.mpr ⟨mem_univ _, fun r => (hh _).2 (v r).property⟩⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun v => funext fun r => Subtype.ext rfl }
  have hc := Fintype.card_congr e
  change A.card = S.card^R.card
  rw [← Fintype.card_coe A, hc]
  simp [hcard]

theorem po_sum_indicator (R S : Finset ℕ) (D : ℕ) [NeZero D]
    (hS : S ⊆ range D) (c : PoVec R D) :
    (∑ v : PoVec R D, po_indicator R S D (c+v)) =
      ((S.card:ℝ)/D)^R.card * (Fintype.card (PoVec R D):ℝ) := by
  classical
  have htrans :
      (∑ v : PoVec R D, po_indicator R S D (c+v)) =
        ∑ v : PoVec R D, po_indicator R S D v := by
    exact Fintype.sum_equiv (Equiv.addLeft c)
      (fun v => po_indicator R S D (c+v)) (po_indicator R S D) (fun _ => rfl)
  rw [htrans]
  unfold po_indicator
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [po_card_good R S D hS, po_card_vec R D]
  push_cast
  rw [div_pow]
  have hdp : (0:ℝ) < D := by exact_mod_cast (NeZero.pos D)
  have hd : (D:ℝ)^R.card ≠ 0 := by positivity
  field_simp

theorem po_section_zero (R S : Finset ℕ) (D q res W g a l u : ℕ)
    [NeZero D] (hS : S ⊆ range D) (hgW : g ≤ W) (hl : l < 2^a)
    (hg : ∀ r : R, r.val < 2^g) (t : PoVec R D → ℕ)
    (ht : ∀ v, PoPacked R D g W (t v) v ∧ t v ≡ res [MOD q]) (b : ℕ) :
    ∑ v : PoVec R D,
      (if (l+2^a*(t v+2^W*u)) % q = b then
        rare R S D (l+2^a*(t v+2^W*u)) - ((S.card:ℝ)/D)^R.card else 0) = 0 := by
  classical
  let z := l+2^a*(res+2^W*u)
  let c := poVec R D (2*l+1) + poVec R D u
  have hz (v : PoVec R D) : (l+2^a*(t v+2^W*u)) % q = z % q :=
    ((((ht v).2.add_right (2^W*u)).mul_left (2^a)).add_left l)
  have hr (v : PoVec R D) : rare R S D (l+2^a*(t v+2^W*u)) =
      po_indicator R S D (c+v) := by
    rw [po_rare_indicator, po_isolated (ht v).1 hgW hl hg]
  simp_rw [hz, hr]
  split
  · rw [Finset.sum_sub_distrib, po_sum_indicator R S D hS c]
    simp [nsmul_eq_mul, mul_comm]
  · simp

end PopSieve
end
end

section
/-! A finite block recursion bounds the error by a geometric sequence. -/

open Finset Filter Topology
noncomputable section
namespace PopSieve

private theorem po_sum_blocks (B N : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ range (B*N), f t) = ∑ u ∈ range N, ∑ s ∈ range B, f (s+B*u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp only [add_comm (B*N)]

private def po_dev (f : ℕ → ℝ) (δ : ℝ) (q b n : ℕ) : ℝ :=
  if n % q = b then f n - δ else 0

private theorem po_error_bound (R S : Finset ℕ) (D q b W g res : ℕ)
    [NeZero D] (hS : S ⊆ range D) (hgW : g ≤ W)
    (hg : ∀ r : R, r.val < 2^g) (t : PoVec R D → ℕ)
    (ht : ∀ v, PoPacked R D g W (t v) v ∧ t v ≡ res [MOD q])
    (hti : Function.Injective t) :
    ∀ J r a l : ℕ, l < 2^a →
      |∑ n ∈ range ((2^W)^J * 2^r),
        po_dev (rare R S D) (((S.card:ℝ)/D)^R.card) q b (l+2^a*n)| ≤
        ((2:ℝ)^W-(Fintype.card (PoVec R D):ℝ))^J * 2^r := by
  classical
  let δ : ℝ := ((S.card:ℝ)/D)^R.card
  have hD : 0 < (D:ℝ) := by exact_mod_cast (NeZero.pos D)
  have hcard : (S.card:ℝ) ≤ D := by
    exact_mod_cast (show S.card ≤ D from (Finset.card_le_card hS).trans_eq (Finset.card_range _))
  have hδ₀ : 0 ≤ δ := by positivity
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (by positivity) (by
    apply (div_le_one hD).2
    exact hcard)
  let f := po_dev (rare R S D) δ q b
  have hf (n : ℕ) : |f n| ≤ 1 := by
    dsimp only [f, po_dev, rare]
    split
    · split <;> apply abs_le.mpr <;> constructor <;> linarith
    · norm_num
  let K : Finset ℕ := univ.image t
  have hK : K ⊆ range (2^W) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (ht v).1.fits
  have hKcard : K.card = Fintype.card (PoVec R D) := by
    rw [Finset.card_image_of_injective univ hti, Finset.card_univ]
  let ρ : ℝ := (2:ℝ)^W-(Fintype.card (PoVec R D):ℝ)
  have hbad : (((range (2^W)) \ K).card:ℝ) = ρ := by
    rw [card_sdiff_of_subset hK,card_range,Nat.cast_sub]
    · simp [ρ,hKcard]
    · simpa using card_le_card hK
  intro J
  induction J with
  | zero =>
    intro r a l hl
    change |∑ n ∈ range ((2^W)^0 * 2^r), f (l+2^a*n)| ≤ ρ^0 * 2^r
    simp only [pow_zero,one_mul]
    calc
      |∑ n ∈ range (2^r), f (l+2^a*n)| ≤ ∑ n ∈ range (2^r), |f (l+2^a*n)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range (2^r), (1:ℝ) := sum_le_sum fun _ _ => hf _
      _ = _ := by simp
  | succ J ih =>
    intro r a l hl
    change |∑ n ∈ range ((2^W)^(J+1) * 2^r), f (l+2^a*n)| ≤ ρ^(J+1)*2^r
    let N := (2^W)^J * 2^r
    rw [pow_succ',mul_assoc,po_sum_blocks]
    change
      |∑ u ∈ range N, ∑ s ∈ range (2^W), f (l+2^a*(s+2^W*u))| ≤ ρ^(J+1)*2^r
    have hz (u : ℕ) : (∑ s ∈ K, f (l+2^a*(s+2^W*u))) = 0 := by
      rw [Finset.sum_image (hti.injOn)]
      exact po_section_zero R S D q res W g a l u hS hgW hl hg t ht b
    have he (u : ℕ) :
        (∑ s ∈ range (2^W), f (l+2^a*(s+2^W*u))) =
          ∑ s ∈ (range (2^W)) \ K, f (l+2^a*(s+2^W*u)) := by
      rw [← Finset.sum_sdiff hK, hz, add_zero]
    simp_rw [he]
    rw [Finset.sum_comm]
    have hh (s : ℕ) (hs : s ∈ (range (2^W)) \ K) :
        |∑ u ∈ range N, f (l+2^a*(s+2^W*u))| ≤ ρ^J*2^r := by
      have hs' : s < 2^W := mem_range.mp (mem_sdiff.mp hs).1
      have hls : l+2^a*s < 2^(a+W) := by
        rw [pow_add]
        calc
          l+2^a*s < 2^a*(s+1) := by rw [mul_add,mul_one]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ hs'
      have hi := ih r (a+W) (l+2^a*s) hls
      simp only [N, show ∀ u : ℕ, l+2^a*(s+2^W*u)=l+2^a*s+2^(a+W)*u by
        intro u; rw [pow_add]; ring]
      exact hi
    calc
      |∑ s ∈ (range (2^W)) \ K, ∑ u ∈ range N, f (l+2^a*(s+2^W*u))| ≤
          ∑ s ∈ (range (2^W)) \ K, |∑ u ∈ range N, f (l+2^a*(s+2^W*u))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ (range (2^W)) \ K, ρ^J*2^r := sum_le_sum hh
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul,hbad,pow_succ']; ring

private def po_count (q b N : ℕ) : ℝ := ∑ n ∈ range N, if n % q = b then 1 else 0

private theorem po_count_bound (q b N : ℕ) (hq : 0 < q) (hb : b<q) :
    |po_count q b N - (N:ℝ)/q| ≤ q+1 := by
  classical
  have hblock (u : ℕ) : (∑ s ∈ range q, (if (s+q*u)%q=b then (1:ℝ) else 0)) = 1 := by
    simp only [Nat.add_mul_mod_self_left]
    rw [Finset.sum_congr rfl (fun s hs => by rw [Nat.mod_eq_of_lt (mem_range.mp hs)])]
    simp [hb]
  have hmul : po_count q b (q*(N/q)) = (N/q:ℕ) := by
    unfold po_count
    rw [po_sum_blocks]
    simp_rw [hblock]
    simp
  have hpart : (N/q:ℕ) ≤ po_count q b N ∧ po_count q b N ≤ ((N/q:ℕ):ℝ)+q := by
    have hsum : po_count q b N =
        po_count q b (q*(N/q)) +
          ∑ x ∈ range (N%q), (if ((q*(N/q)+x)%q=b) then (1:ℝ) else 0) := by
      unfold po_count
      conv_lhs => rw [← Nat.div_add_mod N q]
      rw [Finset.sum_range_add]
    rw [hsum,hmul]
    constructor
    · have h0 : 0 ≤ ∑ x ∈ range (N%q),
          (if ((q*(N/q)+x)%q=b) then (1:ℝ) else 0) :=
        sum_nonneg fun x _ => by split <;> norm_num
      linarith
    · have hsum : (∑ x ∈ range (N%q), (if ((q*(N/q)+x)%q=b) then (1:ℝ) else 0)) ≤ q := by
        calc
          _ ≤ ∑ _x ∈ range (N%q), (1:ℝ) := sum_le_sum (fun x _ => by split <;> norm_num)
          _ ≤ q := by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
            exact_mod_cast (Nat.mod_lt N hq).le
      linarith
  have hdiv : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/q ∧ (N:ℝ)/q ≤ ((N/q:ℕ):ℝ)+1 := by
    have hcast := congrArg (fun n : ℕ => (n:ℝ)) (Nat.div_add_mod N q)
    push_cast at hcast
    have hr : ((N%q:ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt N hq).le
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    constructor
    · apply (le_div_iff₀ hq').2
      linarith
    · apply (div_le_iff₀ hq').2
      linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem po_count_limit (q b : ℕ) (hq : 0 < q) (hb : b < q) :
    Tendsto (fun L : ℕ => po_count q b (2^L)/(2:ℝ)^L) atTop (𝓝 (1/(q:ℝ))) := by
  have hpow : Tendsto (fun L : ℕ => (1/2:ℝ)^L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupper : Tendsto (fun L : ℕ => (q+1:ℝ)*(1/2:ℝ)^L)
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hpow
  have herr :
      Tendsto (fun L : ℕ => po_count q b (2^L)/(2:ℝ)^L - 1/(q:ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro L
      exact abs_nonneg _
    · intro L
      have hL : (0:ℝ) < 2^L := by positivity
      have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have he : po_count q b (2^L)/(2:ℝ)^L - 1/(q:ℝ) =
          (po_count q b (2^L)-(2:ℝ)^L/q)/(2:ℝ)^L := by
        field_simp
      change |po_count q b (2^L)/(2:ℝ)^L - 1/(q:ℝ)| ≤ (q+1:ℝ)*(1/2:ℝ)^L
      rw [he, abs_div, abs_of_pos hL, div_pow, one_pow, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast po_count_bound q b (2^L) hq hb) hL.le
  have hh := herr.add (tendsto_const_nhds (x := (1/(q:ℝ))))
  simpa using hh

theorem po_balanced (R S : Finset ℕ) (D : ℕ) (hF : Factors R) (hD : 0 < D)
    (hS : S ⊆ range D) : Balanced (rare R S D) (((S.card:ℝ)/D)^R.card) := by
  classical
  let : NeZero D := ⟨hD.ne'⟩
  intro q hq b hb
  obtain ⟨W,g,res,hW,hgW,hg,t,ht,hti⟩ := po_section R D q hF hq
  let δ : ℝ := ((S.card:ℝ)/D)^R.card
  let f := po_dev (rare R S D) δ q b
  let G := Fintype.card (PoVec R D)
  let ρ : ℝ := ((2:ℝ)^W-G)/2^W
  let K : Finset ℕ := univ.image t
  have hK : K ⊆ range (2^W) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (ht v).1.fits
  have hGc : K.card = G := by
    rw [Finset.card_image_of_injective univ hti, Finset.card_univ]
  have hG : G ≤ 2^W := by simpa [hGc] using card_le_card hK
  have hG₀ : 0 < G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hW' : 0 < (2:ℝ)^W := by positivity
  have hρ₀ : 0 ≤ ρ := by
    apply div_nonneg
    · exact sub_nonneg.mpr (by exact_mod_cast hG)
    · exact hW'.le
  have hρ₁ : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one hW').2
    have hG' : (0:ℝ) < G := by exact_mod_cast hG₀
    linarith
  have hdiv : Tendsto (fun L : ℕ => L/W) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a*W)] with n hn
    exact (Nat.le_div_iff_mul_le hW).2 hn
  have hgeo : Tendsto (fun L : ℕ => ρ^(L/W)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).comp hdiv
  have herr :
      Tendsto (fun L : ℕ => (∑ n ∈ range (2^L), f n)/(2:ℝ)^L) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
    · intro L
      exact abs_nonneg _
    · intro L
      let J := L/W
      let r := L%W
      have hL : W*J+r=L := by
        dsimp [J,r]
        exact Nat.div_add_mod L W
      have hN : (2^W)^J*2^r=(2:ℕ)^L := by rw [←pow_mul,←pow_add,hL]
      have hB := po_error_bound R S D q b W g res hS hgW hg t ht hti J r 0 0 (by decide)
      change |∑ n ∈ range ((2^W)^J*2^r), f (0+2^0*n)| ≤ _ at hB
      rw [hN] at hB
      simp only [pow_zero,one_mul,zero_add] at hB
      have hpos : (0:ℝ)<2^L := by positivity
      change |(∑ n ∈ range (2^L), f n) / (2:ℝ)^L| ≤ ρ^J
      rw [abs_div, abs_of_pos hpos]
      apply (div_le_iff₀ hpos).2
      apply le_trans hB
      have hLP : (2:ℝ)^L = ((2:ℝ)^W)^J * (2:ℝ)^r := by
        rw [←pow_mul,←pow_add,hL]
      rw [hLP]
      dsimp [ρ,G]
      rw [div_pow]
      field_simp
      ring_nf
      exact le_rfl
  have hc := (po_count_limit q b hq.pos hb).const_mul δ
  have htend := herr.add hc
  have he (L : ℕ) :
      (∑ n ∈ range (2^L), if n % q = b then rare R S D n else 0) / (2:ℝ)^L =
      (∑ n ∈ range (2^L), f n)/(2:ℝ)^L + δ*(po_count q b (2^L)/(2:ℝ)^L) := by
    have hpoint (n : ℕ) :
          (if n % q = b then rare R S D n else 0) =
            f n + δ*(if n%q=b then 1 else 0) := by
      by_cases hn : n%q=b <;> simp [f,po_dev,hn]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    rfl
  have hes := htend.congr' (Eventually.of_forall (fun L => (he L).symm))
  simpa only [δ,zero_add,mul_one_div] using hes

theorem digital_law : DigitalLaw := by
  intro R S D hF hD hS
  exact ⟨po_blockRank R S D hD,po_balanced R S D hF hD hS⟩

end PopSieve
end
end

/-! ## Fourier cancellation and sampling by two separated grids -/

section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace PopSieve.Sampler

lemma wave_norm (x : ℝ) (n : ℕ) : ‖wave x n‖ = 1 := by
  simpa only [wave, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x * n)

lemma wave_sum (x y : ℝ) (n : ℕ) :
    wave (x+y) n = wave x n * wave y n := by
  unfold wave
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

lemma wave_nadd (x : ℝ) (n m : ℕ) :
    wave x (n+m) = wave x n * wave x m := by
  unfold wave
  rw [← Complex.exp_add, Nat.cast_add]
  congr 1
  ring

lemma wave_nmul (x : ℝ) (n m : ℕ) :
    wave x (n*m) = wave (n*x) m := by
  unfold wave
  push_cast
  congr 1
  ring

lemma wave_scale (x : ℝ) (n : ℕ) : wave x n = wave (↑n*x) 1 := by
  simpa only [mul_one] using wave_nmul x n 1

lemma wave_pow (x : ℝ) (n : ℕ) : wave x n = (wave x 1)^n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma wave_int (z : ℤ) (n : ℕ) : wave z n = 1 := by
  rw [wave_pow]
  have h : wave z 1 = 1 := by
    unfold wave
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I z using 2
    ring
  rw [h, one_pow]

lemma wave_fract (x : ℝ) (n : ℕ) : wave (Int.fract x) n = wave x n := by
  calc
    wave (Int.fract x) n = wave (Int.fract x + ↑⌊x⌋) n := by rw [wave_sum, wave_int, mul_one]
    _ = wave x n := by rw [Int.fract_add_floor]

lemma wave_conj (x : ℝ) (n : ℕ) : conj (wave x n) = wave (-x) n := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast,
    Complex.conj_I, Complex.ofReal_neg]
  ring

lemma wave_one_iff (x : ℝ) : wave x 1 = 1 ↔ ∃ z : ℤ, x = ↑z := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨z, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    apply mul_right_cancel₀ (show (2:ℂ) * Real.pi * Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [← hz]
    push_cast
    ring
  · rintro ⟨z,rfl⟩
    exact wave_int _ _

lemma wave_ne {x : ℝ} (hx : 0 < x) (hx' : x < 1) : wave x 1 ≠ 1 := by
  intro h
  obtain ⟨z,rfl⟩ := (wave_one_iff _).mp h
  have h0 : 0 < z := by exact_mod_cast hx
  have h1 : z < 1 := by exact_mod_cast hx'
  omega

lemma wave_geom {x : ℝ} {q : ℕ} (hne : wave x 1 ≠ 1)
    (h : ∃ z : ℤ, (q:ℝ)*x = ↑z) : ∑ j ∈ range q, wave x j = 0 := by
  obtain ⟨z,hq⟩ := h
  have he : (wave x 1)^q = 1 := by rw [← wave_pow, wave_scale, hq, wave_int]
  rw [show (∑ j ∈ range q, wave x j) = ∑ j ∈ range q, (wave x 1)^j from
    sum_congr rfl (fun j _ => wave_pow x j)]
  exact (mul_eq_zero.mp ((geom_sum_mul (wave x 1) q).trans (sub_eq_zero.mpr he))).resolve_right
    (sub_ne_zero.mpr hne)

lemma wave_diff (x : ℝ) (n : ℕ) :
    ‖wave x (n+1) - wave x n‖ ≤ 8 * |x| := by
  rw [wave_nadd, ← mul_sub_one, norm_mul, wave_norm, one_mul]
  have he : wave x 1 = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold wave
    push_cast
    congr 1
    ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

end PopSieve.Sampler
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Sampler

lemma wave_mod {t : ℝ} {q : ℕ} (h : ∃ a : ℤ, (q:ℝ)*t = a) (n : ℕ) :
    wave t n = wave t (n % q) := by
  obtain ⟨a,ha⟩ := h
  calc
    wave t n = wave t (n % q + q * (n / q)) := by rw [Nat.mod_add_div]
    _ = wave t (n % q) := by rw [wave_nadd, wave_nmul, ha, wave_int, mul_one]

lemma signal_residues (f : ℕ → ℝ) (t : ℝ) {q : ℕ} (hq : 0 < q)
    (h : ∃ a : ℤ, (q:ℝ)*t = a) (L : ℕ) :
    signal f L t / (2:ℂ)^L =
      ∑ a ∈ range q, ↑((∑ n ∈ range (2^L), if n%q=a then f n else 0)/(2:ℝ)^L) * wave t a := by
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat, div_mul_eq_mul_div, sum_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  unfold signal
  rw [sum_comm (s := range q)]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single_of_mem (n%q) (mem_range.mpr (Nat.mod_lt n hq))]
  · rw [if_pos rfl, ← wave_mod h]
  · intro a _ ha
    rw [if_neg (Ne.symm ha), Complex.ofReal_zero, zero_mul]

end Sampler

open Sampler

/-- Uniformity on fixed odd progressions gives cancellation at each fixed
nontrivial rational frequency with odd denominator. -/
theorem cancellation : Cancellation := by
  intro f δ hf t ht ht' q hq h
  have hqp : 0 < q := by obtain ⟨a,rfl⟩ := hq; omega
  have hlim : Tendsto (fun L : ℕ => signal f L t / (2:ℂ)^L)
      atTop (𝓝 (∑ a ∈ range q, ((δ/q : ℝ) : ℂ) * wave t a)) := by
    simp_rw [signal_residues f t hqp h]
    exact tendsto_finsetSum _ (fun a ha =>
      (hf q hq a (mem_range.mp ha)).ofReal.mul_const (wave t a))
  rw [← mul_sum, wave_geom (wave_ne ht ht') h, mul_zero] at hlim
  simpa only [norm_div, norm_pow, Complex.norm_ofNat, norm_zero] using hlim.norm

end PopSieve
end
end

section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace PopSieve.Sampler

def sectionSum (g : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ range k, (g n : ℂ) * wave x n

lemma grid_orthogonal {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (∑ j ∈ range M, wave (((a:ℝ)-b)/M) j) = if a=b then (M : ℂ) else 0 := by
  by_cases he : a=b
  · subst b
    have hz (j : ℕ) : wave 0 j = 1 := by simpa using wave_int 0 j
    simp [hz]
  have ha' : (a:ℝ) < M := by exact_mod_cast ha
  have hb' : (b:ℝ) < M := by exact_mod_cast hb
  have hm : (0:ℝ) < M := by linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
  rw [if_neg he]
  apply wave_geom
  · intro h
    obtain ⟨z,hz⟩ := (wave_one_iff _).mp h
    have h1 : (z:ℝ) < 1 := by
      rw [← hz, div_lt_iff₀ hm]
      linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    have h2 : (-1:ℝ) < z := by
      rw [← hz, lt_div_iff₀ hm]
      linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    have hz0 : z = 0 := by omega
    rw [hz0, Int.cast_zero, div_eq_iff hm.ne', zero_mul, sub_eq_zero] at hz
    exact he (by exact_mod_cast hz)
  · refine ⟨(a:ℤ) - b, ?_⟩
    push_cast
    field_simp

lemma grid_pair (g : ℕ → ℝ) (a b M j : ℕ) :
    (g a : ℂ) * wave (j/(M:ℝ)) a * conj ((g b : ℂ) * wave (j/(M:ℝ)) b) =
      (g a : ℂ) * g b * wave (((a:ℝ)-b)/M) j := by
  rw [map_mul, wave_conj, Complex.conj_ofReal]
  have hw : wave (j/(M:ℝ)) a * wave (-(j/(M:ℝ))) b = wave (((a:ℝ)-b)/M) j := by
    rw [wave_scale (j/(M:ℝ)) a, wave_scale (-(j/(M:ℝ))) b, ← wave_sum,
      wave_scale (((a:ℝ)-b)/M) j]
    congr 1
    ring
  rw [← hw]
  ring

lemma grid_expand (g : ℕ → ℝ) (M k j : ℕ) :
    ((‖sectionSum g k (j/(M:ℝ))‖^2 : ℝ) : ℂ) =
    ∑ a ∈ range k, ∑ b ∈ range k, (g a : ℂ) * g b * wave (((a:ℝ)-b)/M) j := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold sectionSum
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl (fun b _ => grid_pair g a b M j)

lemma grid_parseval (g : ℕ → ℝ) {M k : ℕ} (hk : k ≤ M) :
    ∑ j ∈ range M, ‖sectionSum g k (j/(M:ℝ))‖^2 =
      (M:ℝ) * ∑ a ∈ range k, (g a)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp_rw [grid_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  have ha' := (mem_range.mp ha).trans_le hk
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem a ha]
  · rw [grid_orthogonal ha' ha', if_pos rfl, Complex.ofReal_natCast, Complex.ofReal_pow]
    ring
  · intro b hb hba
    rw [grid_orthogonal ha' ((mem_range.mp hb).trans_le hk), if_neg (Ne.symm hba), mul_zero]

lemma grid_le (g : ℕ → ℝ) {M k : ℕ} (hk : k ≤ M)
    (hg : ∀ j < M, |g j| ≤ 1) :
    ∑ j ∈ range M, ‖sectionSum g k (j/(M:ℝ))‖^2 ≤ (M:ℝ)^2 := by
  rw [grid_parseval g hk, pow_two]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _a ∈ range k, (1:ℝ) := by
      refine sum_le_sum (fun a ha => ?_)
      have hga := hg a ((mem_range.mp ha).trans_le hk)
      simpa using (pow_le_pow_left₀ (abs_nonneg (g a)) hga 2)
    _ ≤ (M:ℝ) := by simpa using (Nat.cast_le.mpr hk : (k:ℝ) ≤ M)

end PopSieve.Sampler
end
end

section
open Finset
noncomputable section
namespace PopSieve.Sampler

def bin (M : ℕ) (x : ℝ) : ℕ := ⌊(M:ℝ) * Int.fract x⌋₊

lemma bin_lt {M : ℕ} (hm : 0 < M) (x : ℝ) : bin M x < M := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  apply (Nat.floor_lt (mul_nonneg hm'.le (Int.fract_nonneg x))).mpr
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hm'

lemma bin_remainder (M : ℕ) (x : ℝ) :
    ↑(bin M x) ≤ (M:ℝ) * Int.fract x ∧
      (M:ℝ) * Int.fract x < ↑(bin M x)+1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩

lemma bin_distance {M : ℕ} (hm : 0 < M) (x : ℝ) :
    |Int.fract x - (bin M x : ℝ)/M| ≤ 1 / (M:ℝ) := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  obtain ⟨h₁,h₂⟩ := bin_remainder M x
  rw [← div_le_iff₀' hm'] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), sub_le_iff_le_add, ← add_div, le_div_iff₀' hm']
  linarith

lemma bin_injective {T : Finset ℝ} {M u : ℕ} (ht : Spaced T M u) :
    Set.InjOn (fun t : ℝ => bin M (u*t)) ↑T := by
  intro t h₁ s h₂ heq
  by_contra hne
  have hn := ht t h₁ s h₂ hne (⌊u*t⌋ - ⌊u*s⌋)
  rw [Int.cast_sub, show ↑u*(t-s) - (↑⌊u*t⌋ - (↑⌊u*s⌋ : ℝ)) =
    Int.fract (u*t) - Int.fract (u*s) by unfold Int.fract; ring] at hn
  have hm := Nat.cast_nonneg (α := ℝ) M
  have ha : |(M:ℝ) * (Int.fract (u*t) - Int.fract (u*s))| < 1 := by
    obtain ⟨ht₁,ht₂⟩ := bin_remainder M (u*t)
    obtain ⟨hs₁,hs₂⟩ := bin_remainder M (u*s)
    change bin M (u*t) = bin M (u*s) at heq
    rw [heq] at ht₁ ht₂
    rw [mul_sub, abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hm] at ha
  exact (not_lt.mpr hn) ha

lemma rounded_energy (g : ℕ → ℝ) {T : Finset ℝ} {M u k : ℕ} (hm : 0 < M)
    (ht : Spaced T M u) (hk : k ≤ M) (hg : ∀ j < M, |g j| ≤ 1) :
    ∑ t ∈ T, ‖sectionSum g k ((bin M (u*t) : ℝ)/M)‖^2 ≤ (M:ℝ)^2 := by
  let φ (t : ℝ) : ℕ := bin M (u*t)
  have him : T.image φ ⊆ range M := by
    intro j hj
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (bin_lt hm _)
  refine le_trans ?_ (grid_le g hk hg)
  calc
    _ = ∑ j ∈ T.image φ, ‖sectionSum g k (j/(M:ℝ))‖^2 :=
      (sum_image (f := fun j : ℕ => ‖sectionSum g k (j/(M:ℝ))‖^2)
        (show Set.InjOn φ ↑T from bin_injective ht)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => sq_nonneg _)

end PopSieve.Sampler
end
end

section
open Finset
noncomputable section
namespace PopSieve.Sampler

lemma summation (f g : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range N, f n * g n =
      f N * (∑ n ∈ range N, g n) -
      ∑ n ∈ range N, (f (n+1) - f n) * (∑ a ∈ range (n+1), g a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ g N]
    ring

lemma shift_sum (g : ℕ → ℝ) (M : ℕ) (x d : ℝ) :
    sectionSum g M (d+x) =
      wave d M * sectionSum g M x -
      ∑ n ∈ range M, (wave d (n+1) - wave d n) * sectionSum g (n+1) x := by
  have hf (n : ℕ) : (g n : ℂ) * wave (d+x) n =
      wave d n * ((g n : ℂ) * wave x n) := by rw [wave_sum]; ring
  unfold sectionSum
  simp_rw [hf]
  exact summation _ _ M

lemma shift_estimate (g : ℕ → ℝ) (M : ℕ) (x d : ℝ) (hd : |d| ≤ 1/(M:ℝ)) :
    ‖sectionSum g M (d+x)‖ ≤ ‖sectionSum g M x‖ +
      (8/(M:ℝ)) * ∑ n ∈ range M, ‖sectionSum g (n+1) x‖ := by
  rw [shift_sum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, wave_norm, one_mul, mul_sum]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (wave_diff d n).trans ?_
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 8)

lemma square_estimate (M : ℕ) (b : ℕ → ℝ) (A C : ℝ) (hc : 0 ≤ C)
    (h : C ≤ A + 8/(M:ℝ) * ∑ n ∈ range M, b n) :
    C^2 ≤ 2*A^2 + (2 * (8/(M:ℝ))^2 * M) * ∑ n ∈ range M, (b n)^2 := by
  have hcs : (∑ n ∈ range M, b n)^2 ≤ (M:ℝ) * ∑ n ∈ range M, (b n)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ)) b
  let B := 8/(M:ℝ) * ∑ n ∈ range M, b n
  calc
    C^2 ≤ (A+B)^2 := pow_le_pow_left₀ hc h _
    _ ≤ 2*A^2 + 2*B^2 := by nlinarith only [sq_nonneg (A-B)]
    _ ≤ _ := by
      unfold B
      rw [mul_pow, ← mul_assoc]
      refine add_le_add (le_refl _) ?_
      rw [mul_assoc (2 * _ : ℝ)]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)

lemma shifted_energy (g : ℕ → ℝ) {T : Finset ℝ} {M u : ℕ} (hm : 0 < M)
    (ht : Spaced T M u) (hg : ∀ j < M, |g j| ≤ 1) :
    ∑ t ∈ T, ‖sectionSum g M (u*t)‖^2 ≤ 130*(M:ℝ)^2 := by
  let x (t : ℝ) := (bin M (u*t) : ℝ)/M
  let c := 2 * (8/(M:ℝ))^2 * M
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : (∑ t ∈ T, ∑ n ∈ range M, ‖sectionSum g (n+1) (x t)‖^2) ≤
      (M:ℝ)*(M:ℝ)^2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _n ∈ range M, (M:ℝ)^2 :=
        sum_le_sum (fun n hn => rounded_energy g hm ht (mem_range.mp hn) hg)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  calc
    _ ≤ ∑ t ∈ T, (2*‖sectionSum g M (x t)‖^2 +
        c * ∑ n ∈ range M, ‖sectionSum g (n+1) (x t)‖^2) := by
      refine sum_le_sum (fun t _ => ?_)
      apply square_estimate M (fun n => ‖sectionSum g (n+1) (x t)‖) _ _ (norm_nonneg _)
      have hp : sectionSum g M (u*t) = sectionSum g M (Int.fract (u*t)) := by
        unfold sectionSum
        simp_rw [wave_fract]
      have hh := shift_estimate g M (x t) _ (bin_distance hm (u*t))
      rw [show (bin M (u*t) : ℝ)/M = x t from rfl, sub_add_cancel] at hh
      rw [hp]
      exact hh
    _ ≤ 2*(M:ℝ)^2 + c * ((M:ℝ)*(M:ℝ)^2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (rounded_energy g hm ht le_rfl hg) (by norm_num))
        (mul_le_mul_of_nonneg_left hsum hc)
    _ = _ := by
      unfold c
      have hm' : (M:ℝ) ≠ 0 := by positivity
      field_simp
      ring

end PopSieve.Sampler
end
end

section
open Finset
noncomputable section
namespace PopSieve
namespace Sampler

lemma block_sum (F : ℕ → ℂ) (m n : ℕ) :
    ∑ t ∈ range (m*n), F t =
      ∑ a ∈ range m, ∑ b ∈ range n, F (a*n+b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

lemma factor_signal (f : ℕ → ℝ) (K L : ℕ) (U V : ℕ → ℕ → ℝ)
    (h : ∀ a < 2^L, ∀ b < 2^L, f (a*2^L+b) = ∑ i ∈ range K, U i a * V i b) (t : ℝ) :
    signal f (2*L) t =
      ∑ i ∈ range K, sectionSum (U i) (2^L) (↑(2^L:ℕ)*t) * sectionSum (V i) (2^L) t := by
  unfold signal
  rw [two_mul, pow_add, block_sum]
  unfold sectionSum
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm (s := range K)]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm (s := range K)]
  apply sum_congr rfl
  intro b hb
  rw [h _ (mem_range.mp ha) _ (mem_range.mp hb), Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, wave_nadd, Nat.mul_comm a, wave_nmul]
  ring

lemma product_energy {T : Finset ℝ} {M : ℕ} (hm : 0 < M)
    (h₁ : Spaced T M 1) (h₂ : Spaced T M M) (U V : ℕ → ℝ)
    (hu : ∀ a < M, |U a| ≤ 1) (hv : ∀ b < M, |V b| ≤ 1) :
    ∑ t ∈ T, ‖sectionSum U M (M*t) * sectionSum V M t‖ ≤ 130*(M:ℝ)^2 := by
  have hi := shifted_energy U hm h₂ hu
  have hj := shifted_energy V hm h₁ hv
  simp only [Nat.cast_one, one_mul] at hj
  have h : (2:ℝ) * (∑ t ∈ T, ‖sectionSum U M (M*t) * sectionSum V M t‖) ≤
      (∑ t ∈ T, ‖sectionSum U M (M*t)‖^2) + ∑ t ∈ T, ‖sectionSum V M t‖^2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun t _ => ?_)
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖sectionSum U M (M*t)‖ - ‖sectionSum V M t‖)]
  linarith only [hi,hj,h]

end Sampler

open Sampler

/-- The two digit blocks are sampled on two different grids, each with
at most one sample in every interval of length 1/M. -/
theorem sampling : Sampling := by
  intro f hf
  obtain ⟨K,hK⟩ := hf
  refine ⟨130*(K:ℝ)+1, by positivity, ?_⟩
  intro L T h₁ h₂
  obtain ⟨U,V,hu,hv,h⟩ := hK L
  simp_rw [factor_signal f K L U V h]
  calc
    _ ≤ ∑ t ∈ T, ∑ i ∈ range K,
        ‖sectionSum (U i) (2^L) (↑(2^L:ℕ)*t) * sectionSum (V i) (2^L) t‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ range K, 130*((2^L:ℕ):ℝ)^2 := by
      rw [sum_comm]
      exact sum_le_sum (fun i hi => product_energy (by positivity) h₁ h₂ (U i) (V i)
        (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi)))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, two_mul L,
        pow_add]
      nlinarith only [sq_nonneg ((2:ℝ)^L)]

end PopSieve
end
end

/-! ## The sieve polynomial and its value on primes -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def unitRows (q : ℕ) : Finset ℕ :=
  (range q).filter (fun r => q.Coprime r)

lemma mem_unitRows {q a : ℕ} : a ∈ unitRows q ↔ a < q ∧ q.Coprime a := by
  simp [unitRows]

lemma card_rows (q : ℕ) : (unitRows q).card = q.totient := rfl

def ratio (a q : ℕ) := (a : ℝ) / q

lemma ratio_mul {q : ℕ} (hq : 0 < q) (a : ℕ) :
    (q:ℝ) * ratio a q = a := by
  unfold ratio
  have : (q:ℝ) ≠ 0 := by positivity
  field_simp

lemma ratio_mem {q a : ℕ} (h : a ∈ unitRows q) :
    0 ≤ ratio a q ∧ ratio a q < 1 := by
  have lt := (mem_unitRows.mp h).1
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact ⟨by unfold ratio; positivity, (div_lt_one hq).mpr (by exact_mod_cast lt)⟩

lemma wave_zero_nat (t : ℝ) : wave t 0 = 1 := by simp [wave]

lemma wave_zero_real (n : ℕ) : wave 0 n = 1 := by simp [wave]

lemma wave_shift (t : ℝ) (m : ℤ) (n : ℕ) :
    wave (t+m) n = wave t n := by rw [Sampler.wave_sum, Sampler.wave_int, mul_one]

lemma wave_star (t : ℝ) (n : ℕ) :
    star (wave t n) = wave (-t) n := Sampler.wave_conj t n

lemma wave_period {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    wave (ratio (a % q) q) n = wave (ratio a q) n := by
  have h : ratio a q = ratio (a%q) q + (((a/q:ℕ):ℤ):ℝ) := by
    have eq : (a%q:ℕ) + q*(a/q) = a := Nat.mod_add_div _ _
    have hz : (q:ℝ) ≠ 0 := by positivity
    have ee : ((a%q:ℕ):ℝ) + q*((a/q:ℕ):ℝ) = (a:ℝ) := by exact_mod_cast eq
    unfold ratio
    rw [Int.cast_natCast]
    field_simp
    linarith
  exact (congrArg (fun t => wave t n) h).trans (wave_shift _ _ _) |>.symm

lemma wave_ne_one {q n : ℕ} (hq : 0 < q) (h : ¬q ∣ n) :
    wave (ratio 1 q) n ≠ 1 := by
  intro he
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp he
  have hn : ((n:ℂ) / q) = z := by
    have nz : (2:ℂ) * (Real.pi:ℂ) * Complex.I ≠ 0 := by
      have hr : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hr) Complex.I_ne_zero
    apply mul_right_cancel₀ nz
    rw [← hz]
    unfold ratio
    push_cast
    ring
  have hn' := (div_eq_iff (by exact_mod_cast (Nat.ne_of_gt hq))).mp hn
  have e : (n : ℤ) = z * (q:ℤ) := by exact_mod_cast hn'
  apply h
  exact_mod_cast (show (q:ℤ) ∣ (n:ℤ) by rw [e]; exact dvd_mul_left _ _)

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def rowAdd (m n : ℕ) (z : ℕ × ℕ) := (z.1*n+z.2*m) % (m*n)

lemma row_add_inj {m n : ℕ} (h : m.Coprime n) :
    Set.InjOn (rowAdd m n) ↑(unitRows m ×ˢ unitRows n) := by
  rintro ⟨a,b⟩ hz ⟨c,d⟩ hw eq
  simp only [mem_coe, mem_product, mem_unitRows] at hz hw
  have e : a*n+b*m ≡ c*n+d*m [MOD m*n] := eq
  have q : b*m ≡ d*m [MOD m] := by simp [Nat.ModEq]
  have r : a*n ≡ c*n [MOD n] := by simp [Nat.ModEq]
  have em := q.add_right_cancel (e.of_dvd (dvd_mul_right m n))
  have en := r.add_left_cancel (e.of_dvd (dvd_mul_left n m))
  exact Prod.ext ((em.cancel_right_of_coprime h).eq_of_lt_of_lt hz.1.1 hw.1.1)
    ((en.cancel_right_of_coprime h.symm).eq_of_lt_of_lt hz.2.1 hw.2.1)

lemma row_add_full {m n : ℕ} (h : m.Coprime n) :
    (unitRows m ×ˢ unitRows n).image (rowAdd m n) = unitRows (m*n) := by
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp hr
    simp only [mem_product, mem_unitRows] at hz
    have h₁ : m.Coprime (a*n+b*m) :=
      (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_mul_iff_right.mpr ⟨hz.1.2,h⟩)
    have h₂ : n.Coprime (a*n+b*m) := by
      rw [add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_mul_iff_right.mpr ⟨hz.2.2,h.symm⟩
    have hpos := Nat.mul_pos (Nat.zero_le a |>.trans_lt hz.1.1) (Nat.zero_le b |>.trans_lt hz.2.1)
    refine mem_unitRows.mpr ⟨Nat.mod_lt _ hpos, ?_⟩
    have hc := Nat.coprime_mul_iff_left.mpr ⟨h₁,h₂⟩
    change Nat.gcd (m*n) ((a*n+b*m) % (m*n)) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  · rw [card_image_of_injOn (row_add_inj h), card_product, card_rows, card_rows, card_rows,
      Nat.totient_mul h]

def rowSum (q p : ℕ) : ℂ := ∑ a ∈ unitRows q, wave (ratio a q) p

lemma rows_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) (p : ℕ) :
    rowSum (m*n) p = rowSum m p * rowSum n p := by
  unfold rowSum
  rw [← row_add_full h, sum_image (row_add_inj h), sum_product, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  change wave (ratio ((a*n+b*m) % (m*n)) (m*n)) p = _
  rw [wave_period (Nat.mul_pos hm hn), ← Sampler.wave_sum]
  congr 1
  unfold ratio
  push_cast
  field_simp

lemma rows_prime {q p : ℕ} (hq : q.Prime) (h : ¬ q ∣ p) : rowSum q p = -1 := by
  let z := wave (ratio 1 q) p
  have hz : z^q = 1 := by
    have e : wave (ratio 1 q) (q*p) = z^q := by
      rw [mul_comm, Sampler.wave_nmul, Sampler.wave_pow, ← Sampler.wave_nmul, mul_one]
    rw [← e, Sampler.wave_nmul, ratio_mul hq.pos]
    simpa only [Nat.cast_one, Int.cast_one] using Sampler.wave_int 1 p
  have hz' : z ≠ 1 := wave_ne_one hq.pos h
  have zero : (∑ i ∈ range q, z^i) = 0 := by
    exact (mul_eq_zero.mp ((geom_sum_mul z q).trans (sub_eq_zero.mpr hz))).resolve_right
      (sub_ne_zero.mpr hz')
  have hs : unitRows q = (range q).erase 0 := by
    ext a
    rw [mem_unitRows, mem_erase, mem_range, hq.coprime_iff_not_dvd]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨fun e => hb (e ▸ dvd_zero _),ha⟩
    · rintro ⟨ha,hb⟩
      exact ⟨hb,fun d => (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) d).not_gt hb⟩
  have ea (a : ℕ) : wave (ratio a q) p = z^a := by
    have e : ratio a q = (a:ℝ) * ratio 1 q := by
      unfold ratio
      simp only [Nat.cast_one, mul_one_div]
    rw [e, ← Sampler.wave_nmul, mul_comm, Sampler.wave_nmul, Sampler.wave_pow, ← Sampler.wave_nmul, mul_one]
  unfold rowSum
  simp_rw [ea]
  rw [hs, sum_erase_eq_sub (mem_range.mpr hq.pos), zero, pow_zero, zero_sub]

lemma row_sign_exists {q : ℕ} (hs : Squarefree q) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ p : ℕ, q.Coprime p → rowSum q p = (s:ℂ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 1
    · subst q
      refine ⟨1, by norm_num, fun p _ => ?_⟩
      simp [rowSum, unitRows, ratio, wave_zero_real]
    obtain ⟨r,hr,k,rfl⟩ := Nat.exists_prime_and_dvd hq
    have hc := Nat.coprime_of_squarefree_mul hs
    have hk := (Nat.squarefree_mul hc).mp hs |>.2
    have hp := Nat.pos_of_ne_zero hk.ne_zero
    have lt : k < r * k := by nlinarith [hr.two_le]
    obtain ⟨w,hw,he⟩ := ih k lt hk
    refine ⟨-w, by simpa only [neg_sq] using hw, fun p cop => ?_⟩
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp cop
    rw [rows_mul hr.pos hp hc, rows_prime hr (hr.coprime_iff_not_dvd.mp h₁), he p h₂]
    simp

open Classical in
def signAt (q : ℕ) : ℝ :=
  if hs : Squarefree q then (row_sign_exists hs).choose else 0

lemma signAt_spec {q : ℕ} (hs : Squarefree q) :
    (signAt q)^2 = 1 ∧ ∀ p : ℕ, q.Coprime p → rowSum q p = (signAt q : ℂ) := by
  rw [signAt, dif_pos hs]
  exact (row_sign_exists hs).choose_spec

end Mesh
end PopSieve
end
end

/-! ## A logarithmic lower bound for the sieve mass -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

/- Group the odd harmonic sum by the sets of primes in the denominator.
Repetitions of a prime contribute at most its entire geometric tail. -/

def smoothRows (P : Finset ℕ) (Y : ℕ) :=
  (Icc 1 Y).filter fun n => n.primeFactors ⊆ P

def cleanRows (P : Finset ℕ) (Y : ℕ) :=
  (smoothRows P Y).filter Squarefree

lemma smooth_mem {P : Finset ℕ} {Y n : ℕ} :
    n ∈ smoothRows P Y ↔ (1 ≤ n ∧ n ≤ Y) ∧ n.primeFactors ⊆ P := by
  simp [smoothRows]

lemma clean_mem {P : Finset ℕ} {Y n : ℕ} :
    n ∈ cleanRows P Y ↔ ((1 ≤ n ∧ n ≤ Y) ∧ n.primeFactors ⊆ P) ∧ Squarefree n := by
  simp only [cleanRows, mem_filter, smooth_mem]

lemma shrink_prime {n p : ℕ} {P : Finset ℕ} (h : n.primeFactors ⊆ insert p P)
    (nd : ¬p ∣ n) : n.primeFactors ⊆ P := by
  intro r hr
  rcases mem_insert.mp (h hr) with e | t
  · subst r
    exact False.elim (nd (Nat.mem_primeFactors.mp hr).2.1)
  · exact t

lemma clean_nondiv {n p : ℕ} {P : Finset ℕ} (hp : p.Prime) (hP : p ∉ P)
    (hn : 1 ≤ n) (h : n.primeFactors ⊆ P) : ¬p ∣ n := by
  intro hd
  exact hP (h (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))

lemma step_mem {p n : ℕ} (hp : p.Prime) {P : Finset ℕ} {Y : ℕ}
    (hn : (p*n) ∈ smoothRows (insert p P) Y) : n ∈ smoothRows (insert p P) (Y/p) := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := smooth_mem.mp hn
  have hp' := hp.pos
  have h4 : 0 < n := Nat.pos_of_mul_pos_left h1
  refine smooth_mem.mpr ⟨⟨h4, (Nat.le_div_iff_mul_le hp').mpr (by rw [mul_comm]; exact h2)⟩, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero h4.ne'] at h3
  exact Subset.trans subset_union_right h3

lemma step_rev {p n : ℕ} (hp : p.Prime) {P : Finset ℕ} {Y : ℕ}
    (hn : n ∈ smoothRows (insert p P) (Y/p)) : p*n ∈ smoothRows (insert p P) Y := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := smooth_mem.mp hn
  have h4 := (Nat.le_div_iff_mul_le hp.pos).mp h2
  refine smooth_mem.mpr ⟨⟨Nat.mul_pos hp.pos h1, by rw [mul_comm]; exact h4⟩, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero (by omega : n ≠ 0), hp.primeFactors]
  exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _)) h3

lemma first_rows {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (Y : ℕ) :
    smoothRows (insert p P) Y =
      smoothRows P Y ∪ (smoothRows (insert p P) (Y/p)).image (p * ·) := by
  ext x
  rw [mem_union, mem_image]
  constructor
  · intro h
    by_cases d : p ∣ x
    · obtain ⟨n,rfl⟩ := d
      exact Or.inr ⟨n,step_mem hp h,rfl⟩
    · exact Or.inl (smooth_mem.mpr ⟨(smooth_mem.mp h).1,shrink_prime (smooth_mem.mp h).2 d⟩)
  · rintro (h | ⟨n,hn,rfl⟩)
    · exact smooth_mem.mpr ⟨(smooth_mem.mp h).1,
        (smooth_mem.mp h).2.trans (subset_insert _ _)⟩
    · exact step_rev hp hn

lemma next_rows {p : ℕ} (hp : p.Prime) {P : Finset ℕ} (hP : p ∉ P) (Y : ℕ) :
    cleanRows (insert p P) Y = cleanRows P Y ∪ (cleanRows P (Y/p)).image (p * ·) := by
  ext x
  simp only [cleanRows, mem_filter, mem_union, mem_image]
  rw [first_rows hp P Y, mem_union, mem_image]
  constructor
  · rintro ⟨h,hx⟩
    rcases h with h | ⟨n,hn,rfl⟩
    · exact Or.inl ⟨h,hx⟩
    · have cop := Nat.coprime_of_squarefree_mul hx
      have nd := hp.coprime_iff_not_dvd.mp cop
      exact Or.inr ⟨n,⟨smooth_mem.mpr ⟨(smooth_mem.mp hn).1,shrink_prime (smooth_mem.mp hn).2 nd⟩,
        ((Nat.squarefree_mul cop).mp hx).2⟩,rfl⟩
  · rintro (⟨h,hx⟩ | ⟨n,⟨hn,hx⟩,rfl⟩)
    · exact ⟨Or.inl h,hx⟩
    · obtain ⟨a,b⟩ := smooth_mem.mp hn
      have cop := hp.coprime_iff_not_dvd.mpr (clean_nondiv hp hP a.1 b)
      exact ⟨Or.inr ⟨n,smooth_mem.mpr ⟨a,b.trans (subset_insert _ _)⟩,rfl⟩,
        (Nat.squarefree_mul cop).mpr ⟨hp.squarefree,hx⟩⟩

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def harmonicMass (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ smoothRows P Y, (n:ℝ)⁻¹

def phiMass (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ cleanRows P Y, (n.totient:ℝ)⁻¹

lemma harmonic_mono (P : Finset ℕ) : Monotone (harmonicMass P) := by
  intro X Y h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro t ht
  obtain ⟨⟨a,b⟩,c⟩ := smooth_mem.mp ht
  exact smooth_mem.mpr ⟨⟨a,b.trans h⟩,c⟩

lemma clean_disjoint {p : ℕ} (hp : p.Prime) {P : Finset ℕ} (hP : p ∉ P) (Y : ℕ)
    {S : Finset ℕ} (h : S ⊆ smoothRows P Y) (U : Finset ℕ) :
    Disjoint S (U.image (p * ·)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨n,_,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨a,_⟩,b⟩ := smooth_mem.mp (h hx)
  exact clean_nondiv hp hP a b (dvd_mul_right _ _)

lemma harmonic_step {p : ℕ} (hp : p.Prime) {P : Finset ℕ} (hP : p ∉ P) (Y : ℕ) :
    harmonicMass (insert p P) Y =
      harmonicMass P Y + harmonicMass (insert p P) (Y/p) / p := by
  unfold harmonicMass
  rw [first_rows hp P Y, sum_union (clean_disjoint hp hP Y (Subset.refl _) _),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e), div_eq_mul_inv, sum_mul]
  congr 1
  apply sum_congr rfl
  intro n _
  simp [Nat.cast_mul, mul_comm]

lemma phi_step {p : ℕ} (hp : p.Prime) {P : Finset ℕ} (hP : p ∉ P) (Y : ℕ) :
    phiMass (insert p P) Y = phiMass P Y + phiMass P (Y/p) / ((p:ℝ)-1) := by
  have h : cleanRows P Y ⊆ smoothRows P Y := filter_subset _ _
  unfold phiMass
  rw [next_rows hp hP Y, sum_union (clean_disjoint hp hP Y h _),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e),div_eq_mul_inv, sum_mul]
  congr 1
  apply sum_congr rfl
  intro n hn
  obtain ⟨⟨⟨a,_⟩,b⟩,_⟩ := clean_mem.mp hn
  rw [Nat.totient_mul_of_prime_of_not_dvd hp (clean_nondiv hp hP a b), Nat.cast_mul,
      Nat.cast_sub hp.pos, Nat.cast_one, mul_inv, mul_comm]

lemma harmonic_repeat {p : ℕ} (hp : p.Prime) {P : Finset ℕ} (hP : p ∉ P) (Y : ℕ) :
    harmonicMass (insert p P) Y / p ≤ harmonicMass P Y / ((p:ℝ)-1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have h := harmonic_mono (insert p P) (Nat.div_le_self Y p)
  have ht : harmonicMass (insert p P) Y ≤ harmonicMass P Y + harmonicMass (insert p P) Y / p :=
    (harmonic_step hp hP Y).le.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right h hp0.le))
  rw [div_le_div_iff₀ hp0 (by linarith)]
  have hs := (le_div_iff₀ hp0).mp (sub_le_iff_le_add'.mpr ht)
  linarith

lemma harmonic_bound (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (Y : ℕ) :
    harmonicMass P Y ≤ phiMass P Y := by
  induction P using Finset.induction_on generalizing Y with
  | empty =>
    have hh (n : ℕ) (hn : n ∈ smoothRows ∅ Y) : n = 1 := by
      obtain ⟨⟨a,_⟩,b⟩ := smooth_mem.mp hn
      by_contra he
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
      exact notMem_empty p (b (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    have hs : cleanRows ∅ Y = smoothRows ∅ Y := filter_true_of_mem
      (fun n hn => by rw [hh n hn]; exact squarefree_one)
    unfold harmonicMass phiMass
    rw [hs]
    apply sum_le_sum
    intro n hn
    simp [hh n hn]
  | @insert p P h ih =>
    have hp := hP p (mem_insert_self _ _)
    have ht := ih (fun x hx => hP x (mem_insert_of_mem hx))
    rw [harmonic_step hp h, phi_step hp h]
    exact add_le_add (ht _) ((harmonic_repeat hp h _).trans
      (div_le_div_of_nonneg_right (ht _) (sub_nonneg.mpr (by exact_mod_cast hp.pos))))

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def sieving (Y : ℕ) :=
  (Icc 1 Y).filter (fun q => Odd q ∧ Squarefree q)

def mass (Y : ℕ) : ℝ :=
  ∑ q ∈ sieving Y, (q.totient:ℝ)⁻¹

lemma sieve_mem {q Y : ℕ} : q ∈ sieving Y ↔ (1 ≤ q ∧ q ≤ Y) ∧ Odd q ∧ Squarefree q := by
  simp [sieving]

lemma mass_nonneg (Y : ℕ) : 0 ≤ mass Y := sum_nonneg fun _ _ => by positivity

lemma mass_ge (Y : ℕ) :
    ∑ q ∈ Icc 1 Y with Odd q, (q:ℝ)⁻¹ ≤ mass Y := by
  let P := (Icc 1 Y).filter fun p => Nat.Prime p ∧ p ≠ 2
  have eq : smoothRows P Y = (Icc 1 Y).filter Odd := by
    ext n
    rw [smooth_mem, mem_filter, mem_Icc]
    refine and_congr_right fun hn => ?_
    constructor
    · intro h
      rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
      intro hd
      have hm : 2 ∈ P := h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩)
      exact (mem_filter.mp hm).2.2 rfl
    · intro ho p hp
      obtain ⟨h,hd,hz⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos,(Nat.le_of_dvd hn.1 hd).trans hn.2⟩,h,
        fun e => ho.not_two_dvd_nat (e ▸ hd)⟩
  have h := harmonic_bound P (fun _ h => (mem_filter.mp h).2.1) Y
  simp only [harmonicMass, phiMass, cleanRows, eq, filter_filter] at h
  exact h

lemma log_harmonic (Y : ℕ) :
    Real.log ((Y:ℝ)+1) ≤ ∑ q ∈ Icc 1 Y, (q:ℝ)⁻¹ := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hz : (0:ℝ) < (Y:ℝ)+1 := by positivity
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((Y:ℝ)+1+1)/((Y:ℝ)+1) by positivity)
    rw [Real.log_div (by positivity) hz.ne'] at he
    have eq : ((Y:ℝ)+1+1)/((Y:ℝ)+1)-1 = ((Y:ℝ)+1)⁻¹ := by
      field_simp
      ring
    rw [eq] at he
    linarith

lemma mass_lower (Y : ℕ) : Real.log ((Y:ℝ)+1) ≤ 2 * mass Y := by
  let A := (Icc 1 Y).filter fun n => ¬ Odd n
  have he {a : ℕ} (ha : a ∈ A) : (1 ≤ a ∧ a ≤ Y) ∧ a%2=0 := by
    simpa only [A, mem_filter, mem_Icc, Nat.not_odd_iff_even, Nat.even_iff] using ha
  have inj : Set.InjOn (fun n : ℕ => n/2) ↑A := by
    intro a ha b hb e
    have h := he ha
    have h' := he hb
    simp only at e
    omega
  have sb : A.image (fun n => n/2) ⊆ Icc 1 Y := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have h := he ha
    rw [mem_Icc]
    omega
  have hsum : 2 * ∑ a ∈ A, (a:ℝ)⁻¹ ≤ ∑ q ∈ Icc 1 Y, (q:ℝ)⁻¹ := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => by positivity))
    rw [sum_image inj, mul_sum]
    apply sum_le_sum
    intro a ha
    have h := he ha
    have eq : (a:ℝ) = 2 * ((a/2:ℕ):ℝ) := by exact_mod_cast (show a = 2*(a/2) by omega)
    conv_lhs => rw [eq]
    rw [mul_inv]
    linarith
  have hj : (∑ a ∈ Icc 1 Y with Odd a, (a:ℝ)⁻¹) + (∑ a ∈ A, (a:ℝ)⁻¹) =
      ∑ a ∈ Icc 1 Y, (a:ℝ)⁻¹ := sum_filter_add_sum_filter_not _ Odd _
  linarith [mass_ge Y, log_harmonic Y]

lemma dyadic_lower (j : ℕ) : (0.345:ℝ) * j ≤ mass (2^j) := by
  have a := mass_lower (2^j)
  push_cast at a
  have b := Real.log_le_log (show (0:ℝ) < 2^j by positivity)
    (show (2:ℝ)^j ≤ 2^j+1 by linarith)
  rw [Real.log_pow] at b
  nlinarith [Real.log_two_gt_d9]

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

abbrev Tone := Σ _ : ℕ, ℕ

def notes (Y : ℕ) : Finset Tone := (sieving Y).sigma unitRows

lemma note_mem {Y : ℕ} {u : Tone} : u ∈ notes Y ↔
    ((1 ≤ u.1 ∧ u.1 ≤ Y) ∧ Odd u.1 ∧ Squarefree u.1) ∧ (u.2 < u.1 ∧ u.1.Coprime u.2) := by
  simp only [notes, mem_sigma, sieve_mem, mem_unitRows]

def freq (u : Tone) : ℝ := ratio u.2 u.1

def weight (u : Tone) : ℝ := signAt u.1 / (u.1.totient:ℝ)

def detected (Y n : ℕ) : ℂ :=
  ∑ u ∈ notes Y, (weight u : ℂ) * wave (freq u) n

lemma detected_prime {Y p : ℕ} (hp : p.Prime) (hy : Y < p) :
    detected Y p = (mass Y : ℂ) := by
  unfold detected mass notes
  rw [sum_sigma, Complex.ofReal_sum]
  apply sum_congr rfl
  intro q hq
  obtain ⟨⟨l,r⟩,_,hs⟩ := sieve_mem.mp hq
  have hc : q.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd l h).not_gt (r.trans_lt hy))).symm
  have hu := (signAt_spec hs).2 p hc
  have hv : (signAt q : ℂ)^2 = 1 := by exact_mod_cast (signAt_spec hs).1
  change (∑ a ∈ unitRows q,
    ((signAt q / (q.totient:ℝ) : ℝ):ℂ) * wave (ratio a q) p) = _
  rw [← mul_sum]
  change _ * rowSum q p = _
  rw [hu, Complex.ofReal_div, div_mul_eq_mul_div, ← pow_two, hv, one_div, Complex.ofReal_inv]

lemma weights_by (Y : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ notes Y, f u.1 * weight u ^ 2 =
      ∑ q ∈ sieving Y, f q * (q.totient:ℝ)⁻¹ := by
  unfold notes
  rw [sum_sigma]
  apply sum_congr rfl
  intro q hq
  obtain ⟨⟨l,_⟩,_,hs⟩ := sieve_mem.mp hq
  have t : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr l
  change (∑ _ ∈ unitRows q, f q * (signAt q / (q.totient:ℝ)) ^ 2) = _
  rw [sum_const, card_rows, nsmul_eq_mul, div_pow, (signAt_spec hs).1]
  field_simp

lemma weights_sq (Y : ℕ) : ∑ u ∈ notes Y, weight u ^ 2 = mass Y := by
  simpa only [one_mul, mass] using weights_by Y (fun _ => 1)

lemma mass_multiple {p : ℕ} (hp : p.Prime) (Y : ℕ) :
    ((p:ℝ) - 1) * (∑ q ∈ sieving Y with p ∣ q, (q.totient:ℝ)⁻¹) ≤ mass Y := by
  let U := (sieving Y).filter (p ∣ ·)
  have hd {a : ℕ} (ha : a ∈ U) : p ∣ a := (mem_filter.mp ha).2
  have inj : Set.InjOn (fun a : ℕ => a/p) ↑U := by
    intro a ha b hb he
    change a/p = b/p at he
    rw [← Nat.mul_div_cancel' (hd ha), ← Nat.mul_div_cancel' (hd hb), he]
  have sub : U.image (fun a => a/p) ⊆ sieving Y := by
    intro q h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,⟨m,rfl⟩⟩ := mem_filter.mp ha
    rw [Nat.mul_div_cancel_left m hp.pos]
    obtain ⟨⟨a,b⟩,ho,hs⟩ := sieve_mem.mp ha
    have hpos : 0 < m := Nat.pos_of_mul_pos_left a
    have hd' : m ∣ p*m := dvd_mul_left _ _
    exact sieve_mem.mpr ⟨⟨hpos,(Nat.le_of_dvd a hd').trans b⟩,ho.of_dvd_nat hd',hs.squarefree_of_dvd hd'⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun q => (q.totient:ℝ)⁻¹) (fun _ _ _ => by positivity))
  rw [sum_image inj, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hs,⟨m,rfl⟩⟩ := mem_filter.mp hq
  have cop := Nat.coprime_of_squarefree_mul (sieve_mem.mp hs).2.2
  rw [Nat.mul_div_cancel_left m hp.pos, Nat.totient_mul cop, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one, mul_inv]
  have hp' : (p:ℝ)-1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  rw [← mul_assoc, mul_inv_cancel₀ hp', one_mul]

lemma weights_multiple {p : ℕ} (hp : p.Prime) (Y : ℕ) :
    ((p:ℝ)-1) * ∑ u ∈ notes Y with p ∣ u.1, weight u ^ 2 ≤ mass Y := by
  have h := weights_by Y (fun q => if p ∣ q then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter] at h
  rw [h]
  exact mass_multiple hp Y

end Mesh
end PopSieve
end
end

/-! ## Spacing, frequency differences and their total coefficient weights -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

/- Exact control of denominators of frequencies. -/

def clears (x : ℝ) (d : ℕ) : Prop := ∃ a : ℤ, (d:ℝ)*x = a

lemma clears.mult {x : ℝ} {d : ℕ} (h : clears x d) (k : ℕ) : clears x (d*k) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a*k, ?_⟩
  push_cast
  rw [← ha]
  ring

lemma clears.scale {x : ℝ} {d : ℕ} (h : clears x d) (k : ℕ) : clears (k*x) d := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(k:ℤ)*a, ?_⟩
  push_cast
  rw [← ha]
  ring

lemma clears.sub {x y : ℝ} {d e : ℕ} (h : clears x d) (g : clears y e) :
    clears (x-y) (d*e) := by
  obtain ⟨a,ha⟩ := h.mult e
  obtain ⟨b,hb⟩ := g.mult d
  rw [mul_comm e d] at hb
  exact ⟨a-b,by rw [mul_sub, ha, hb, Int.cast_sub]⟩

lemma clears.frac {x : ℝ} {d : ℕ} (h : clears x d) : clears (Int.fract x) d := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a - (d:ℤ)*⌊x⌋, ?_⟩
  rw [Int.fract, mul_sub, ha, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

lemma clears.shift {x : ℝ} {d : ℕ} (h : clears x d) (b : ℤ) : clears (x-b) d := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a - (d:ℤ)*b,by rw [mul_sub, ha, Int.cast_sub, Int.cast_mul, Int.cast_natCast]⟩

lemma clears.fundamental {x : ℝ} {m : ℕ} (hm : 0 < m) (h : clears x m) :
    ∃ d : ℕ, 0 < d ∧ clears x d ∧ ∀ e : ℕ, clears x e → d ∣ e := by
  classical
  have h0 : ∃ d : ℕ, 0 < d ∧ clears x d := ⟨m,hm,h⟩
  let d := Nat.find h0
  obtain ⟨hd,hs⟩ : 0 < d ∧ clears x d := Nat.find_spec h0
  refine ⟨d,hd,hs,fun e he => ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hne
  apply (Nat.mod_lt e hd).not_ge
  apply Nat.find_min' h0
  refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hs.mult (e/d)
  refine ⟨a-b, ?_⟩
  have ht : ((e%d:ℕ):ℝ) + ((d*(e/d):ℕ):ℝ) = (e:ℝ) := by
    exact_mod_cast Nat.mod_add_div e d
  rw [Int.cast_sub, ← ha, ← hb, ← sub_mul, ← eq_sub_of_add_eq ht]

lemma clears.halve {x : ℝ} {d : ℕ} (h : clears x d) (hd : Odd d) {z : ℤ}
    (he : 2*x = z) : ∃ w : ℤ, x = w := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,rfl⟩ := hd
  refine ⟨a-(k:ℤ)*z, ?_⟩
  push_cast at ha ⊢
  rw [← ha, ← he]
  ring

lemma clears.dyadic {x : ℝ} {d : ℕ} (h : clears x d) (hd : Odd d) (j : ℕ) {z : ℤ}
    (he : (2:ℝ)^j*x = z) : ∃ w : ℤ, x = w := by
  induction j generalizing z with
  | zero => exact ⟨z,by simpa using he⟩
  | succ j ih =>
    rw [pow_succ', mul_assoc] at he
    have h' : clears ((2:ℝ)^j*x) d := by simpa using h.scale (2^j)
    obtain ⟨v,hv⟩ := h'.halve hd he
    exact ih hv

lemma clears.bound {x : ℝ} {d : ℕ} (h : clears x d) (hd : 0 < d) (hx : x ≠ 0) :
    1 ≤ (d:ℝ) * |x| := by
  obtain ⟨a,ha⟩ := h
  have hne : a ≠ 0 := by
    intro e
    have eq : (d:ℝ) * x = 0 := ha.trans (by rw [e, Int.cast_zero])
    exact mul_ne_zero (by positivity) hx eq
  have hz : (1:ℝ) ≤ (|a|:ℤ) := by exact_mod_cast Int.one_le_abs hne
  rwa [Int.cast_abs, ← ha, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)] at hz

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def offset (u v : Tone) : ℝ := Int.fract (2*(freq u - freq v))

def offsets (Y : ℕ) : Finset ℝ :=
  ((notes Y) ×ˢ (notes Y)).image (fun e => offset e.1 e.2)

lemma offset_mem {t : ℝ} {Y : ℕ} :
    t ∈ offsets Y ↔ ∃ u ∈ notes Y, ∃ v ∈ notes Y, offset u v = t := by
  simp only [offsets, mem_image, mem_product, Prod.exists]
  aesop

lemma clears_freq {u : Tone} {Y : ℕ} (hu : u ∈ notes Y) : clears (freq u) u.1 :=
  ⟨u.2, by rw [freq, ratio_mul (note_mem.mp hu).1.1.1, Int.cast_natCast]⟩

lemma freq_range {u : Tone} {Y : ℕ} (hu : u ∈ notes Y) :
    Int.fract (freq u) = freq u :=
  Int.fract_eq_self.mpr (ratio_mem (mem_unitRows.mpr (note_mem.mp hu).2))

lemma clears_offset {u v : Tone} {Y : ℕ} (hu : u ∈ notes Y) (hv : v ∈ notes Y) :
    clears (offset u v) (u.1*v.1) := by
  simpa only [offset, Nat.cast_ofNat] using (((clears_freq hu).sub (clears_freq hv)).scale 2).frac

lemma freq_inj {u v : Tone} {Y : ℕ} (hu : u ∈ notes Y) (hv : v ∈ notes Y)
    (e : freq u = freq v) : u = v := by
  obtain ⟨⟨⟨l,_⟩,_,_⟩,_,a⟩ := note_mem.mp hu
  obtain ⟨⟨⟨r,_⟩,_,_⟩,_,b⟩ := note_mem.mp hv
  have h : u.2 * v.1 = v.2 * u.1 := by
    unfold freq ratio at e
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp e
  have d : u.1 = v.1 := Nat.dvd_antisymm
    (a.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _))
    (b.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left _ _))
  rw [d] at h
  exact Sigma.ext d (heq_of_eq (Nat.eq_of_mul_eq_mul_right r h))

lemma distinct_freq {Y : ℕ} {u v : Tone} (hu : u ∈ notes Y) (hv : v ∈ notes Y) {z : ℤ}
    (e : 2 * (freq u - freq v) = z) : u = v := by
  obtain ⟨w,hw⟩ := ((clears_freq hu).sub (clears_freq hv)).halve
    ((note_mem.mp hu).1.2.1.mul (note_mem.mp hv).1.2.1) e
  have h : Int.fract (freq u) = Int.fract (freq v) := Int.fract_eq_fract.mpr ⟨w,hw⟩
  rw [freq_range hu, freq_range hv] at h
  exact freq_inj hu hv h

lemma offset_left {Y : ℕ} {u v w : Tone} (hu : u ∈ notes Y) (hv : v ∈ notes Y)
    (e : offset u w = offset v w) : u = v := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp e
  exact distinct_freq hu hv (z := z) (by linarith)

lemma offset_right {Y : ℕ} {u v w : Tone} (hu : u ∈ notes Y) (hv : v ∈ notes Y)
    (e : offset w u = offset w v) : u = v := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp e
  exact distinct_freq hu hv (z := -z) (by rw [Int.cast_neg]; linarith)

lemma offset_info {t : ℝ} {Y : ℕ} (ht : t ∈ offsets Y) :
    (0 ≤ t ∧ t < 1) ∧ ∃ d : ℕ, (0 < d ∧ d ≤ Y^2) ∧ Odd d ∧ clears t d := by
  obtain ⟨u,hu,v,hv,rfl⟩ := offset_mem.mp ht
  obtain ⟨⟨⟨l,a⟩,ho,_⟩,_⟩ := note_mem.mp hu
  obtain ⟨⟨⟨r,b⟩,hq,_⟩,_⟩ := note_mem.mp hv
  exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    u.1*v.1,⟨Nat.mul_pos l r,by rw [sq]; exact Nat.mul_le_mul a b⟩,ho.mul hq,clears_offset hu hv⟩

lemma offsets_spaced (Y j : ℕ) : Spaced (offsets Y) (Y^4) (2^j) := by
  intro t ht s hs ne z
  obtain ⟨rt,d,⟨ld,hd⟩,od,cd⟩ := offset_info ht
  obtain ⟨rs,e,⟨le,he⟩,oe,ce⟩ := offset_info hs
  have hh := cd.sub ce
  have hn : (2:ℝ)^j * (t-s) - z ≠ 0 := by
    intro h
    have eq := Int.fract_eq_fract.mpr (hh.dyadic (od.mul oe) j (sub_eq_zero.mp h))
    rw [Int.fract_eq_self.mpr rt, Int.fract_eq_self.mpr rs] at eq
    exact ne eq
  have hu := (hh.scale (2^j)).shift z
  have nd : d*e ≤ Y^4 := by simpa only [← pow_add] using Nat.mul_le_mul hd he
  push_cast at hu ⊢
  exact (hu.bound (Nat.mul_pos ld le) hn).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast nd) (abs_nonneg _))

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

/-- A fixed finite set absorbs differences with only small primes in the denominator. -/
def smallGrid (B : ℕ) : Finset ℝ :=
  ((Icc 1 ((∏ k ∈ Icc 1 B, k)^2)).filter Odd).biUnion
    fun d => (range d).image (fun a => ratio a d)

lemma grid_info {B : ℕ} {t : ℝ} (ht : t ∈ smallGrid B) :
    (0 ≤ t ∧ t < 1) ∧ ∃ d : ℕ, Odd d ∧ clears t d := by
  obtain ⟨d,hd,hm⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  have lt := mem_range.mp ha
  have hp : 0 < d := by omega
  refine ⟨⟨by unfold ratio; positivity, ?_⟩,d,(mem_filter.mp hd).2,a,?_⟩
  · exact (div_lt_one (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast lt)
  · rw [ratio_mul hp, Int.cast_natCast]

lemma small_prod {q B : ℕ} (hs : Squarefree q)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ q → p ≤ B) :
    q ≤ ∏ k ∈ Icc 1 B, k := by
  calc
    _ = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le _ (fun _ _ => Nat.zero_le _)
        (fun _ hk _ => (mem_Icc.mp hk).1)
      intro p hp
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨pr.pos,h p pr hd⟩

lemma on_grid {B d q r : ℕ} {t : ℝ}
    (hq : Squarefree q) (hr : Squarefree r) (h : d ∣ q*r)
    (ht : 0 ≤ t ∧ t < 1) (ho : Odd d) (hd : 0 < d) (hc : clears t d)
    (hi : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ B) : t ∈ smallGrid B := by
  obtain ⟨i,j,ai,aj,hij⟩ := Nat.dvd_mul.mp h
  have h1 := small_prod (B := B) (hq.squarefree_of_dvd ai) (fun p hp v =>
    hi p hp (hij ▸ dvd_mul_of_dvd_left v j))
  have h2 := small_prod (B := B) (hr.squarefree_of_dvd aj) (fun p hp v =>
    hi p hp (hij ▸ dvd_mul_of_dvd_right v i))
  have de : d ≤ (∏ k ∈ Icc 1 B, k)^2 := by rw [← hij, sq]; exact Nat.mul_le_mul h1 h2
  obtain ⟨a,ha⟩ := hc
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hx : (0:ℝ) ≤ a := ha ▸ mul_nonneg hd'.le ht.1
  have hn : 0 ≤ a := by exact_mod_cast hx
  have hlt : (a:ℝ) < (d:ℝ) := by rw [← ha]; exact mul_lt_of_lt_one_right hd' ht.2
  have ea : ((a.toNat):ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hlt' : a.toNat < d := by rw [← ea] at hlt; exact_mod_cast hlt
  apply mem_biUnion.mpr
  refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,de⟩,ho⟩,
    mem_image.mpr ⟨a.toNat,mem_range.mpr hlt',?_⟩⟩
  unfold ratio
  rw [ea, div_eq_iff hd'.ne', ← ha, mul_comm]

lemma large_grid_prime {Y B : ℕ} {t : ℝ}
    (ht : t ∈ offsets Y) (hB : t ∉ smallGrid B) :
    ∃ p : ℕ, Nat.Prime p ∧ B < p ∧
    ∀ u ∈ notes Y, ∀ v ∈ notes Y, offset u v = t → p ∣ u.1 ∨ p ∣ v.1 := by
  obtain ⟨ht',m,⟨hp,_⟩,ho,hc⟩ := offset_info ht
  obtain ⟨d,hd,hs,hmin⟩ := hc.fundamental hp
  have hod := ho.of_dvd_nat (hmin m hc)
  have hq : ∃ p : ℕ, Nat.Prime p ∧ p ∣ d ∧ B < p := by
    by_contra! hh
    obtain ⟨u,hu,v,hv,he⟩ := offset_mem.mp ht
    exact hB (on_grid (note_mem.mp hu).1.2.2 (note_mem.mp hv).1.2.2
      (hmin _ (he ▸ clears_offset hu hv)) ht' hod hd hs hh)
  obtain ⟨p,hp',hpd,lt⟩ := hq
  exact ⟨p,hp',lt,fun u hu v hv e =>
    hp'.dvd_mul.mp (hpd.trans (hmin _ (e ▸ clears_offset hu hv)))⟩

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

abbrev Edge := Tone × Tone

def pitch (e : Edge) := offset e.1 e.2

def slice (Y : ℕ) (t : ℝ) : Finset Edge :=
  (notes Y ×ˢ notes Y).filter fun e => pitch e = t

def overlap (Y : ℕ) (t : ℝ) : ℝ :=
  ∑ e ∈ slice Y t, |weight e.1| * |weight e.2|

lemma slice_info {Y : ℕ} {t : ℝ} {e : Edge} (he : e ∈ slice Y t) :
    e.1 ∈ notes Y ∧ e.2 ∈ notes Y ∧ offset e.1 e.2 = t := by
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  exact ⟨(mem_product.mp ha).1,(mem_product.mp ha).2,hb⟩

lemma overlap_nonneg (Y : ℕ) (t : ℝ) : 0 ≤ overlap Y t :=
  sum_nonneg fun _ _ => by positivity

lemma slice_left (Y : ℕ) (t : ℝ) (f : Tone → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ e ∈ slice Y t, f e.1 ≤ ∑ u ∈ notes Y, f u := by
  have hinj : Set.InjOn (fun e : Edge => e.1) (slice Y t : Set Edge) := by
    rintro ⟨u,v⟩ h ⟨w,z⟩ g (e : u = w)
    subst w
    have hu := slice_info h
    have hv := slice_info g
    exact Prod.ext rfl (offset_right hu.2.1 hv.2.1 (hu.2.2.trans hv.2.2.symm))
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hf u)
  intro u hu
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact (slice_info he).1

lemma slice_right (Y : ℕ) (t : ℝ) (f : Tone → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ e ∈ slice Y t, f e.2 ≤ ∑ u ∈ notes Y, f u := by
  have hinj : Set.InjOn (fun e : Edge => e.2) (slice Y t : Set Edge) := by
    rintro ⟨u,v⟩ h ⟨w,z⟩ g (e : v = z)
    subst z
    have hu := slice_info h
    have hv := slice_info g
    exact Prod.ext (offset_left hu.1 hv.1 (hu.2.2.trans hv.2.2.symm)) rfl
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hf u)
  intro u hu
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact (slice_info he).2.1

lemma overlap_bound (Y : ℕ) (t : ℝ) : overlap Y t ≤ mass Y := by
  have hl := slice_left Y t (fun u => weight u ^ 2) (fun _ => sq_nonneg _)
  have hr := slice_right Y t (fun u => weight u ^ 2) (fun _ => sq_nonneg _)
  rw [weights_sq] at hl hr
  have h : 2*overlap Y t ≤
      ∑ e ∈ slice Y t, weight e.1 ^ 2 + ∑ e ∈ slice Y t, weight e.2 ^ 2 := by
    rw [overlap, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    nlinarith [sq_nonneg (|weight e.1| - |weight e.2|), sq_abs (weight e.1), sq_abs (weight e.2)]
  linarith

def cost (K : ℝ) (p : ℕ) (u : Tone) :=
  weight u ^ 2 + K^2 * (if p ∣ u.1 then weight u ^ 2 else 0)

lemma cost_nonneg (K : ℝ) (p : ℕ) (u : Tone) : 0 ≤ cost K p u := by
  unfold cost
  split <;> positivity

lemma cost_bound {K : ℝ} {p : ℕ} (hp : p.Prime) (hk : K^2 ≤ (p:ℝ) - 1) (Y : ℕ) :
    ∑ u ∈ notes Y, cost K p u ≤ 2 * mass Y := by
  unfold cost
  rw [sum_add_distrib, weights_sq, ← mul_sum, ← sum_filter]
  have h := weights_multiple hp Y
  have ht := (mul_le_mul_of_nonneg_right hk
    (sum_nonneg (s := (notes Y).filter fun u => p ∣ u.1)
      (f := fun u => weight u ^ 2) (fun _ _ => sq_nonneg _))).trans h
  linarith

lemma high_overlap {K Y : ℕ} {t : ℝ} (ht : t ∈ offsets Y) (hB : t ∉ smallGrid (K^2)) :
    (K:ℝ) * overlap Y t ≤ 2 * mass Y := by
  obtain ⟨p,hp,gt,hs⟩ := large_grid_prime ht hB
  have hk : (K:ℝ)^2 ≤ (p:ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show K^2+1 ≤ p from gt)
  have hl := (slice_left Y t (cost K p) (cost_nonneg K p)).trans (cost_bound hp hk Y)
  have hr := (slice_right Y t (cost K p) (cost_nonneg K p)).trans (cost_bound hp hk Y)
  have h : 2 * ((K:ℝ) * overlap Y t) ≤
      ∑ e ∈ slice Y t, cost K p e.1 + ∑ e ∈ slice Y t, cost K p e.2 := by
    rw [overlap, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    obtain ⟨h₁,h₂,h₃⟩ := slice_info he
    have hl' : weight e.1 ^ 2 ≤ cost K p e.1 := by
      unfold cost; split <;> exact le_add_of_nonneg_right (by positivity)
    have hr' : weight e.2 ^ 2 ≤ cost K p e.2 := by
      unfold cost; split <;> exact le_add_of_nonneg_right (by positivity)
    rcases hs _ h₁ _ h₂ h₃ with hv | hv
    · have ha := sq_nonneg ((K:ℝ)*|weight e.1| - |weight e.2|)
      rw [sub_sq, mul_pow, sq_abs, sq_abs] at ha
      rw [cost, if_pos hv]
      nlinarith [sq_nonneg (weight e.1)]
    · have ha := sq_nonneg ((K:ℝ)*|weight e.2| - |weight e.1|)
      rw [sub_sq, mul_pow, sq_abs, sq_abs] at ha
      conv_rhs => rhs; rw [cost, if_pos hv]
      nlinarith [sq_nonneg (weight e.2)]
  linarith

end Mesh
end PopSieve
end
end

/-! ## Bounding the quadratic sum on exceptional inputs -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

def coefficient (e : Edge) : ℂ :=
  (weight e.1 : ℂ) * weight e.2 * wave (freq e.1 - freq e.2) 1

lemma wave_mix (x y : ℝ) (n : ℕ) :
    wave x (2*n+1) * star (wave y (2*n+1)) =
      wave (x-y) 1 * wave (Int.fract (2*(x-y))) n := by
  rw [wave_star, ← Sampler.wave_sum, ← sub_eq_add_neg, Sampler.wave_nadd, Sampler.wave_nmul,
    Nat.cast_ofNat, Sampler.wave_fract, mul_comm]

lemma sq_detect (Y n : ℕ) :
    ((‖detected Y (2*n+1)‖ ^ 2 : ℝ) : ℂ) =
      ∑ e ∈ notes Y ×ˢ notes Y, coefficient e * wave (pitch e) n := by
  rw [Complex.sq_norm, ← Complex.mul_conj, detected, map_sum, sum_mul, sum_product]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [map_mul, Complex.conj_ofReal]
  change ((weight u : ℂ)*wave (freq u) (2*n+1))*((weight v : ℂ)*star (wave (freq v) (2*n+1))) =
    ((weight u : ℂ)*weight v * wave (freq u - freq v) 1) * wave (Int.fract (2*(freq u - freq v))) n
  rw [mul_assoc ((weight u : ℂ)*weight v), ← wave_mix]
  ring

def energy (Y L : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ range (2^L), f n * ‖detected Y (2*n+1)‖ ^ 2

lemma energy_expand (Y L : ℕ) (f : ℕ → ℝ) :
    (energy Y L f : ℂ) =
      ∑ e ∈ notes Y ×ˢ notes Y, coefficient e * signal f L (pitch e) := by
  unfold energy signal
  rw [Complex.ofReal_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := notes Y ×ˢ notes Y)]
  apply sum_congr rfl
  intro n _
  rw [Complex.ofReal_mul, sq_detect, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma coefficient_norm (e : Edge) : ‖coefficient e‖ = |weight e.1| * |weight e.2| := by
  simp [coefficient, Sampler.wave_norm]

lemma energy_control (Y L : ℕ) (f : ℕ → ℝ) :
    energy Y L f ≤ ∑ t ∈ offsets Y, overlap Y t * ‖signal f L t‖ := by
  have hmed : energy Y L f ≤ ‖(energy Y L f : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine hmed.trans ?_
  rw [energy_expand]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ e ∈ notes Y ×ˢ notes Y, pitch e ∈ offsets Y :=
    fun e he => mem_image.mpr ⟨e,he,rfl⟩
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro t _
  rw [overlap, sum_mul]
  apply sum_le_sum
  intro e he
  rw [norm_mul, coefficient_norm, (mem_filter.mp he).2]

lemma zero_note (Y : ℕ) (hy : 1 ≤ Y) : (0:ℝ) ∈ offsets Y := by
  let u : Tone := ⟨1,0⟩
  have hi : u ∈ notes Y := note_mem.mpr ⟨⟨⟨le_rfl,hy⟩,by exact odd_one,squarefree_one⟩,by decide⟩
  exact offset_mem.mpr ⟨u,hi,u,hi,by simp [offset]⟩

lemma zero_signal (L : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ‖signal f L 0‖ = ∑ n ∈ range (2^L), f n := by
  simp only [signal, wave_zero_real, mul_one, ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun i _ => hf i)

lemma energy_split (Y L : ℕ) (f : ℕ → ℝ) (hy : 1 ≤ Y) (hf : ∀ n, 0 ≤ f n) :
    energy Y L f ≤ mass Y * (∑ n ∈ range (2^L), f n) +
      ∑ t ∈ (offsets Y).erase 0, overlap Y t * ‖signal f L t‖ := by
  apply (energy_control Y L f).trans
  rw [← add_sum_erase _ _ (zero_note Y hy), zero_signal L f hf]
  exact add_le_add (mul_le_mul_of_nonneg_right (overlap_bound Y 0)
    (sum_nonneg (fun _ _ => hf _))) le_rfl

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

lemma density_upper {f : ℕ → ℝ} {δ : ℝ} (hb : Balanced f δ)
    (hd : δ ≤ 17/200) : ∀ᶠ L : ℕ in atTop,
    ∑ n ∈ range (2^L), f n ≤ 0.0851 * (2:ℝ)^L := by
  have h : Tendsto (fun L : ℕ => (∑ n ∈ range (2^L), f n) / (2:ℝ)^L) atTop (𝓝 δ) := by
    simpa [Nat.mod_one] using hb 1 odd_one 0 (by decide)
  filter_upwards [h.eventually_lt_const (show δ < 0.0851 by linarith)] with L hL
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^L)).mp hL.le

lemma small_error (hc : Cancellation) {f : ℕ → ℝ} {δ : ℝ} (hb : Balanced f δ)
    (B : ℕ) : ∀ᶠ L : ℕ in atTop,
    ∑ t ∈ (smallGrid B).erase 0, ‖signal f L t‖ ≤ 0.0001 * (2:ℝ)^L := by
  have h : Tendsto (fun L : ℕ =>
      (∑ t ∈ (smallGrid B).erase 0, ‖signal f L t‖) / (2:ℝ)^L) atTop (𝓝 0) := by
    have hw := tendsto_finsetSum (f := fun (t : ℝ) (L : ℕ) => ‖signal f L t‖ / (2:ℝ)^L)
      (a := fun _ => (0:ℝ)) (x := atTop) ((smallGrid B).erase 0)
    simp only [sum_const_zero, div_eq_mul_inv, sum_mul] at hw ⊢
    apply hw
    intro t ht
    obtain ⟨ne,ht⟩ := mem_erase.mp ht
    obtain ⟨⟨hl,hu⟩,q,hq,hc'⟩ := grid_info ht
    simpa only [div_eq_mul_inv] using hc f δ hb t (lt_of_le_of_ne hl ne.symm) hu q hq hc'
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 0.0001 by norm_num)] with L hL
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^L)).mp hL.le

lemma sampled_grid (hs : Sampling) {f : ℕ → ℝ} (hr : BlockRank f) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      ∑ t ∈ offsets (2^j), ‖signal f (8*j) t‖ ≤ C * (2:ℝ)^(8*j) := by
  obtain ⟨C,hC,he⟩ := hs f hr
  refine ⟨C,hC,fun j => ?_⟩
  have ep : (2:ℕ)^(4*j)=(2^j)^4 := by rw [mul_comm, pow_mul]
  have hx : Spaced (offsets (2^j)) (2^(4*j)) 1 := by
    rw [ep]
    exact offsets_spaced (2^j) 0
  have hy : Spaced (offsets (2^j)) (2^(4*j)) (2^(4*j)) := by
    simpa only [ep] using offsets_spaced (2^j) (4*j)
  simpa only [show 2*(4*j) = 8*j by omega] using he (4*j) (offsets (2^j)) hx hy

lemma overlap_split {K : ℕ} (hk : 0 < K) (Y L : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ (offsets Y).erase 0, overlap Y t * ‖signal f L t‖ ≤
      mass Y * (∑ t ∈ (smallGrid (K^2)).erase 0, ‖signal f L t‖) +
      (2 * mass Y / K) * (∑ t ∈ offsets Y, ‖signal f L t‖) := by
  rw [← sum_filter_add_sum_filter_not ((offsets Y).erase 0) (fun t => t ∈ smallGrid (K^2)),
    mul_sum, mul_sum]
  apply add_le_add
  · have hsub : (((offsets Y).erase 0).filter fun t => t ∈ smallGrid (K^2)) ⊆
        (smallGrid (K^2)).erase 0 := by
      intro t h
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (mass_nonneg Y) (norm_nonneg _)))
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (overlap_bound Y t) (norm_nonneg _)
  · have hsub : (((offsets Y).erase 0).filter fun t => t ∉ smallGrid (K^2)) ⊆
        offsets Y := (filter_subset _ _).trans (erase_subset _ _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (mass_nonneg Y))
        (Nat.cast_nonneg _)) (norm_nonneg _)))
    apply sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := high_overlap (K := K) (hsub ht) (mem_filter.mp ht).2
    rw [le_div_iff₀ (by positivity : (0:ℝ) < K), mul_comm]
    exact h

lemma sieve_ceiling {A C X K U V W : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ X)
    (hk : 0 < K) (hc : 20000*C ≤ K) (hu : U ≤ 0.0851*X) (hv : V ≤ 0.0001*X)
    (hw : W ≤ C*X) :
    A*U + (A*V + 2*A/K*W) ≤ 0.0855*A*X := by
  have h : 2*A/K*W ≤ 0.0001*A*X := by
    apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*A/K))
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg ha hx)]
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv ha, mul_nonneg ha hx]

theorem sieve_energy (hs : Sampling) (hc : Cancellation) {f : ℕ → ℝ} {δ : ℝ}
    (hr : BlockRank f) (hb : Balanced f δ) (hd : δ ≤ 17/200) (hf : ∀ n, 0 ≤ f n) :
    ∀ᶠ j : ℕ in atTop, energy (2^j) (8*j) f ≤ 0.0855 * mass (2^j) * (2:ℝ)^(8*j) := by
  obtain ⟨C,hC,h⟩ := sampled_grid hs hr
  obtain ⟨K,hK⟩ := exists_nat_gt (20000*C)
  have hk : (0:ℝ) < K := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.mp (small_error hc hb (K^2))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (density_upper hb hd)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop n] with j jm jn
  have hk' : 0 < K := by exact_mod_cast hk
  refine (energy_split _ _ _ (Nat.one_le_pow j 2 (by decide)) hf).trans ?_
  apply (add_le_add le_rfl (overlap_split hk' (2^j) (8*j) f)).trans
  exact sieve_ceiling (mass_nonneg _) (by positivity) hk hK.le
    (hn (8*j) (by omega)) (hm (8*j) (by omega)) (h j)

end Mesh
end PopSieve
end
end

/-! ## Counting the remaining primes -/

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

/- Large primes in the exceptional digital set are detected exactly. -/
open Classical in
def missed (R S : Finset ℕ) (D j : ℕ) : Finset ℕ :=
  (Icc 1 (2^(8*j+1))).filter fun p =>
    p.Prime ∧ 2^j < p ∧ rare R S D (p/2) ≠ 0

lemma rare_nonneg (R S : Finset ℕ) (D n : ℕ) : 0 ≤ rare R S D n := by
  unfold rare
  split <;> norm_num

lemma primelist_size (X : ℕ) : Nat.primeCounting X = ((Icc 1 X).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨hp'.pos, by omega⟩,hp'⟩
  · rintro ⟨⟨_,hp⟩,hp'⟩
    exact ⟨by omega,hp'⟩

lemma count_cover (R S : Finset ℕ) (D j : ℕ) :
    Nat.primeCounting (2^(8*j+1)) ≤
      2^j + (missed R S D j).card + (usefulPrimes R S D j).card := by
  rw [primelist_size]
  have h : ((Icc 1 (2^(8*j+1))).filter Nat.Prime) ⊆
      (Icc 1 (2^j) ∪ missed R S D j) ∪ usefulPrimes R S D j := by
    intro p hp
    obtain ⟨hx,pr⟩ := mem_filter.mp hp
    by_cases e : rare R S D (p/2) = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,pr,e⟩)
    rcases le_or_gt p (2^j) with hl | hl
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨pr.pos,hl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,pr,hl,e⟩))
  have he : (Icc 1 (2^j)).card = 2^j := by simp [Nat.card_Icc]
  rw [← he]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma missed_detect (R S : Finset ℕ) (D j : ℕ) (hj : 1 ≤ j) :
    ((missed R S D j).card : ℝ) * mass (2^j)^2 ≤ energy (2^j) (8*j) (rare R S D) := by
  have h2 : 2 ≤ (2:ℕ)^j := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  let U := missed R S D j
  have h (p : ℕ) (hp : p ∈ U) : 2*(p/2)+1 = p ∧ p/2 < 2^(8*j) ∧
      p.Prime ∧ 2^j < p ∧ rare R S D (p/2) = 1 := by
    obtain ⟨hx,pr,gt,ne⟩ := mem_filter.mp hp
    have r := pr.eq_two_or_odd
    have hl := (mem_Icc.mp hx).2
    rw [pow_succ] at hl
    have ho : p%2=1 := by omega
    refine ⟨by omega, by omega, pr, gt, ?_⟩
    unfold rare at ne ⊢
    split
    · rfl
    · rename_i h
      exact False.elim (ne (if_neg h))
  have inj : Set.InjOn (fun p : ℕ => p/2) ↑U := by
    intro p hp q hq e
    change p/2 = q/2 at e
    exact ((h p hp).1.symm.trans (by rw [e])).trans (h q hq).1
  have sub : (U.image (fun p => p/2)) ⊆ range (2^(8*j)) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (h p hp).2.1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun n => rare R S D n * ‖detected (2^j) (2*n+1)‖^2)
    (fun _ _ _ => mul_nonneg (rare_nonneg _ _ _ _) (sq_nonneg _)))
  rw [sum_image inj, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨he,_,pr,gt,ho⟩ := h p hp
  rw [he, ho, detected_prime pr gt, Complex.norm_of_nonneg (mass_nonneg _), one_mul]

end Mesh
end PopSieve
end
end

section
open Finset Filter Topology
noncomputable section
namespace PopSieve
namespace Mesh

open PopSieve.Walk

lemma bad_cost {B j : ℕ} (hj : 1 ≤ j)
    (h : (B:ℝ)*mass (2^j)^2 ≤ 0.0855*mass (2^j)*(2:ℝ)^(8*j)) :
    125*j*B ≤ 31*2^(8*j) := by
  have hl := dyadic_lower j
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hh : 0 < mass (2^j) := lt_of_lt_of_le (by positivity) hl
  have h' : (B:ℝ) * mass (2^j) ≤ 0.0855 * (2:ℝ)^(8*j) := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [h]
  have ha := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg B : (0:ℝ) ≤ _)).trans h'
  have hb : (125:ℝ)*j*B ≤ 31*(2:ℝ)^(8*j) := by
    linarith [show 0 ≤ (2:ℝ)^(8*j) by positivity]
  exact_mod_cast hb

lemma count_arithmetic {j B A P : ℕ} (hj : 1000 ≤ j) (hl : 3000*j < 2^j)
    (hp : 2^(8*j+1) ≤ (8*j+1+1)+(8*j+1)*P)
    (h : P ≤ 2^j + B + A) (hb : 125*j*B ≤ 31*2^(8*j)) :
    2^(7*j) ≤ A := by
  have hmult : 1000*((8*j+1)*B) ≤ 1985*2^(8*j) := by
    have hh : 1000*(8*j+1) ≤ 8001*j := by omega
    linarith only [Nat.mul_le_mul_right B hh, hb, Nat.zero_le (2^(8*j))]
  have hp1 : 1 ≤ 2^(7*j) := Nat.one_le_pow _ _ (by decide)
  have hp2 : 2^j ≤ 2^(7*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 3000*j*2^(7*j) ≤ 2^(8*j) := by
    calc
      _ ≤ 2^j*2^(7*j) := Nat.mul_le_mul_right _ hl.le
      _ = _ := by rw [← pow_add, show j+7*j=8*j by omega]
  by_contra! he
  have hy : P ≤ B+2*2^(7*j) := by omega
  have hsmall : 8*j+1+1 ≤ 10*j*2^(7*j) :=
    (show 8*j+1+1 ≤ 10*j by omega).trans (Nat.le_mul_of_pos_right _ hp1)
  have hz : (8*j+1)*2*2^(7*j) ≤ 18*j*2^(7*j) := by
    exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ] at hp
  linarith only [hmult,hx,hp,Nat.mul_le_mul_left (8*j+1) hy,hsmall,hz,
    show 0 < 2^(8*j) by positivity]

theorem supply (hd : DigitalLaw) (hs : Sampling) (hc : Cancellation) : ManyGood := by
  intro R S D hR hD hS hδ
  obtain ⟨hr,hb⟩ := hd R S D hR hD hS
  have he := sieve_energy hs hc hr hb hδ (rare_nonneg R S D)
  filter_upwards [he, eventually_ge_atTop 1000, polynomial_lt_two_pow 3000 1 (by decide)]
    with j hj hg ht
  simp only [pow_one] at ht
  exact count_arithmetic hg ht (dyadic_primeCounting_bound (8*j+1) (by omega))
    (count_cover R S D j) (bad_cost (by omega) ((missed_detect R S D j (by omega)).trans hj))

end Mesh
end PopSieve
end
end

/-! ## Extracting one large, frequent weight by pigeonholing -/

section
open Finset Filter
open PopSieve.Walk
noncomputable section
namespace PopSieve
namespace GoodWeights

lemma weight_bound {v L : ℕ} (h : v ≤ 2^L) : pop v ≤ L+1 := by
  rw [pop, binary_weight_eq_bitIndices_length,
    ← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  have hs : v.bitIndices.toFinset ⊆ range (L+1) := by
    intro i hi
    have hv := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hv.trans h)))
  simpa using card_le_card hs

lemma weight_fiber {t B : ℕ} {V : Finset ℕ} (hv : ∀ v ∈ V, v ≤ 2^(36*t))
    (ht : 1 ≤ t) (hs : 38^B * t^B < 2^t)
    (hsize : 2^(27*t) * (36*t+2) < V.card) :
    ∃ k ≥ B, 2^(k/2+k/4) < (V.filter fun v => pop v = k).card := by
  by_contra! h
  have hmap (v : ℕ) (hm : v ∈ V) : pop v ∈ range (36*t+2) :=
    mem_range.mpr (Nat.lt_succ_of_le (weight_bound (hv v hm)))
  apply hsize.not_ge
  rw [← card_range (36*t+2)]
  apply card_le_mul_card_image_of_maps_to hmap
  intro k hk
  have hk' := mem_range.mp hk
  by_cases hb : B ≤ k
  · exact (h k hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have hsub : (V.filter fun v => pop v = k) ⊆
        (range (2^(36*t)+1)).filter (fun v => (Nat.digits 2 v).sum ≤ B) := by
      intro v hm
      obtain ⟨hvm,hk⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hv v hvm)),
        hk.le.trans (Nat.le_of_not_ge hb)⟩
    refine (card_le_card hsub).trans ((sparse_binary_card _ B).trans ?_)
    calc
      _ ≤ (38*t)^B := Nat.pow_le_pow_left (by omega) B
      _ ≤ 2^t := by rw [mul_pow]; exact hs.le
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Distinct large primes remain distinct after multiplication by arbitrary
chosen smaller positive factors. Thus all factors may be pooled. -/
lemma pool {R S : Finset ℕ} {D t : ℕ} (hR : Factors R)
    (ht : 3 ≤ t) (hr : ∀ r ∈ R, r < t) :
    ∃ V : Finset ℕ, (usefulPrimes R S D (4*t)).card ≤ V.card + t ∧
      ∀ v ∈ V, v ≤ 2^(36*t) ∧ pop v % D ∉ S ∧
        ∃ r ∈ R, ∃ p : ℕ, p.Prime ∧ (∀ y ∈ R, y < p) ∧ v = r*p := by
  classical
  let G := usefulPrimes R S D (4*t) \ range t
  have hs (p : ℕ) (hp : p ∈ G) :
      p.Prime ∧ p ≤ 2^(8*(4*t)+1) ∧ t ≤ p ∧ rare R S D (p/2) = 0 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp',hh⟩ := mem_filter.mp h₁
    exact ⟨hp',(mem_Icc.mp hi).2,Nat.le_of_not_gt (mt mem_range.mpr h₂),hh⟩
  have hx (p : ℕ) : ∃ r, p ∈ G → r ∈ R ∧ pop (r*p) % D ∉ S := by
    by_cases hp : p ∈ G
    · obtain ⟨hp',_,hlt,hh⟩ := hs p hp
      have he := Nat.two_mul_div_two_add_one_of_odd (hp'.odd_of_ne_two (by omega))
      unfold rare at hh
      rw [he] at hh
      split at hh
      · norm_num at hh
      · rename_i hn
        push Not at hn
        obtain ⟨r,hR',hpop⟩ := hn
        exact ⟨r,fun _ => ⟨hR',hpop⟩⟩
    · exact ⟨0,fun h' => (hp h').elim⟩
  let r (p : ℕ) := Classical.choose (hx p)
  have hsel (p : ℕ) (hp : p ∈ G) : r p ∈ R ∧ pop (r p*p) % D ∉ S :=
    Classical.choose_spec (hx p) hp
  have hpos (p : ℕ) (hp : p ∈ G) : 0 < r p := by
    rcases hR.2.1 _ (hsel p hp).1 with h|h
    · omega
    · exact h.1.pos
  have hinj : Set.InjOn (fun p => r p*p) (G : Set ℕ) := by
    intro p hp q hq he
    have hd : p ∣ r q*q := (show r p*p = r q*q from he) ▸ dvd_mul_left p (r p)
    rcases (hs p hp).1.dvd_mul.mp hd with h|h
    · exact ((hr _ (hsel q hq).1).not_ge ((hs p hp).2.2.1.trans
        (Nat.le_of_dvd (hpos q hq) h))).elim
    · exact (Nat.prime_dvd_prime_iff_eq (hs p hp).1 (hs q hq).1).mp h
  refine ⟨G.image (fun p => r p*p), ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    simpa only [G, card_range] using
      (card_le_card_sdiff_add_card (s := usefulPrimes R S D (4*t)) (t := range t))
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hp',hu,hl,_⟩ := hs p hp
    obtain ⟨hr',hm⟩ := hsel p hp
    refine ⟨?_,hm,r p,hr',p,hp',fun y hy => (hr y hy).trans_le hl,rfl⟩
    calc
      r p * p ≤ 2^t * 2^(8*(4*t)+1) :=
        Nat.mul_le_mul ((hr _ hr').le.trans (show t < 2^t from Nat.lt_two_pow_self).le) hu
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end GoodWeights

theorem into_abundance (h : ManyGood) : Abundance := by
  intro R S D hR hd hS hδ B
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h R S D hR hd hS hδ)
  obtain ⟨t,ht,hpoly,hbig⟩ := ((eventually_ge_atTop (J + 3 + ∑ r ∈ R, r)).and
    ((polynomial_lt_two_pow 38 B (by decide)).and
      (polynomial_lt_two_pow 40 1 (by decide)))).exists
  have hr (r : ℕ) (hr : r ∈ R) : r < t := by
    have := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hr
    omega
  obtain ⟨V,hcount,hv⟩ := GoodWeights.pool (S := S) (D := D)
    hR (t := t) (by omega) hr
  have hsize : 2^(27*t) * (36*t+2) < V.card := by
    rw [pow_one, pow_one] at hbig
    have hpow : 2^(27*t) * (36*t+2+t) < 2^(7*(4*t)) := by
      rw [show 7*(4*t) = 27*t + t by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have hmain := hpow.trans_le ((hJ (4*t) (by omega)).trans hcount)
    rw [Nat.mul_add _ (36*t+2) t] at hmain
    have htail := Nat.le_mul_of_pos_left t (show 0 < 2^(27*t) by positivity)
    omega
  obtain ⟨k,hk,hcard⟩ := GoodWeights.weight_fiber (V := V) (t := t)
    (fun v hm => (hv v hm).1) (by omega) hpoly hsize
  obtain ⟨v,hm⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨hvm,he⟩ := mem_filter.mp hm
  refine ⟨k,hk,he ▸ (hv v hvm).2.1,_,hcard,?_⟩
  intro u hu
  obtain ⟨hum,hpop⟩ := mem_filter.mp hu
  exact ⟨hpop,(hv u hum).2.2⟩

end PopSieve
end
end

/-! ## Shifting odd numbers into reachable divisor classes -/

section
open Finset Filter
open OMA.S_oeis_a355374 PopSieve.Walk
namespace PopSieve

def Seen (v : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ a i = v
def Returns (w : ℕ) : Prop := ∀ B : ℕ, ∃ i ≥ B, pop (a i) = w
def Heavy (k : ℕ) : Prop :=
  ∃ F : Finset ℕ, 2^(k/2+k/4) < F.card ∧ ∀ v ∈ F, pop v = k ∧ Seen v

lemma shift_card (b t : ℕ) (hb : 0 < b) (ho : Odd b) :
    (2^t*b).properDivisors.card + 1 = (t+1)*b.divisors.card := by
  have hv : 0 < 2^t*b := by positivity
  have hcop : (2^t).Coprime b := (Nat.coprime_two_left.mpr ho).pow_left t
  rw [← Finset.card_insert_of_notMem Nat.self_notMem_properDivisors,
    Nat.insert_self_properDivisors hv.ne', hcop.card_divisors_mul]
  simp [Nat.divisors_prime_pow Nat.prime_two]

lemma shift_pop (b t : ℕ) (hb : 0 < b) : pop (2^t*b) = pop b := by
  simp [pop, Nat.digits_base_pow_mul (by decide : 1 < 2) hb]

lemma card_divisors_two_le {b : ℕ} (hb : 1 < b) : 2 ≤ b.divisors.card := by
  have hh : ({1,b} : Finset ℕ) ⊆ b.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.ne_zero_of_lt hb]
  simpa [show (1:ℕ) ≠ b by omega] using Finset.card_le_card hh

lemma returns_of_heavy (b : ℕ) (hb : 1 < b) (ho : Odd b)
    (h : ∀ B : ℕ, ∃ k ≥ B, b.divisors.card ∣ k+1 ∧ Heavy k) :
    Returns (pop b) := by
  classical
  intro B
  let M := ∑ i ∈ range B, a i
  let d := b.divisors.card
  have hd : 2 ≤ d := card_divisors_two_le hb
  obtain ⟨k,hk,⟨u,hu⟩,F,hF,hv⟩ := h (4*b+d*(M+2))
  change k+1 = d*u at hu
  have huM : M+2 ≤ u := by
    by_contra! hn
    have hh := Nat.mul_lt_mul_of_pos_left hn (by omega : 0 < d)
    omega
  let t := u-1
  have hu' : t+1=u := by dsimp [t]; omega
  have hmul := Nat.mul_le_mul_right u hd
  have hhalf : t ≤ k/2 := by omega
  have hq : b ≤ k/4 := by omega
  have hb0 : 0 < b := by omega
  have hsize : 2^t*b ≤ 2^(k/2+k/4) := by
    calc
      2^t*b ≤ 2^(k/2)*2^b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hhalf) b.lt_two_pow_self.le
      _ ≤ 2^(k/2)*2^(k/4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
      _ = _ := (pow_add ..).symm
  have hcard := shift_card b t hb0 ho
  rw [hu', Nat.mul_comm u b.divisors.card] at hcard
  change (2^t*b).properDivisors.card+1=d*u at hcard
  have hcard' : (2^t*b).properDivisors.card=k := by omega
  obtain ⟨i,hi,he⟩ := finite_visits_force_value (2^t*b) (by positivity) F (hsize.trans_lt hF)
    (fun v hvF => (hv v hvF).1.trans hcard'.symm) (fun v hvF => (hv v hvF).2)
  refine ⟨i, ?_, he ▸ shift_pop b t hb0⟩
  by_contra! hiB
  have hl : a i ≤ M := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hiB)
  have hh := Nat.le_mul_of_pos_right (2^t) hb0
  have ht := t.lt_two_pow_self
  omega

lemma seen_with_count {v w : ℕ} (hv : 0 < v) (hc : v.properDivisors.card = w)
    (hw : Returns w) : Seen v := by
  apply greedy_exhaustion a pop (fun n => n.properDivisors.card) a_injOn a_greedy_le v hv
  rw [hc]
  exact hw

lemma large_odd_prime_family (m : ℕ) :
    ∃ R : Finset ℕ, m ≤ R.card ∧ R.Nonempty ∧ ∀ r ∈ R, r.Prime ∧ Odd r := by
  induction m with
  | zero => exact ⟨{3}, by simp, by simp, by simp; decide⟩
  | succ m ih =>
    obtain ⟨R,hR,hne,hr⟩ := ih
    obtain ⟨p,hge,hp⟩ := Nat.exists_infinite_primes (R.sup id + 3)
    have hn : p ∉ R := fun hm => by
      have hle : p ≤ R.sup id := le_sup (f := id) hm
      omega
    refine ⟨insert p R, by simpa [hn] using hR, ⟨p,mem_insert_self ..⟩, ?_⟩
    intro r hm
    rcases mem_insert.mp hm with rfl|hm
    · exact ⟨hp,hp.odd_of_ne_two (by omega)⟩
    · exact hr _ hm

end PopSieve
end

/-! ## Checking finite digit sums by grouping bits -/

section
open Finset
namespace PopSieve

private theorem pop_pair (k a b : ℕ) (ha : a < 2^k) :
    pop (a+2^k*b) = pop a + pop b := by
  by_cases hb : b=0
  · subst b; simp [pop]
  · have hl := (Nat.digits_length_le_iff (by decide : 1 < 2) a).mpr ha
    have hw := Nat.digits_append_zeroes_append_digits (b := 2) (k := k-(Nat.digits 2 a).length)
      (n := a) (m := b) (by decide) (Nat.pos_of_ne_zero hb)
    rw [Nat.add_sub_of_le hl] at hw
    simpa [pop] using (congrArg List.sum hw).symm

private lemma pop_low_bit (n : ℕ) : n%2 + pop (n/2) = pop n := by
  have h := pop_pair 1 (n%2) (n/2) (Nat.mod_lt n (by decide))
  have hp : pop (n%2) = n%2 := by
    rcases Nat.mod_two_eq_zero_or_one n with hh|hh <;> rw [hh] <;> decide
  simpa only [pow_one, Nat.mod_add_div, hp] using h.symm

private lemma pop_bits (n k : ℕ) :
    (∑ j ∈ range k, n/2^j%2) + pop (n/2^k) = pop n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, pop_low_bit]
    exact ih

/-- Ones in bit positions 0,12,24,...,12(t−1). -/
def laneMask (t : ℕ) := (4096^t-1)/4095

private lemma laneMask_exact (t : ℕ) : 4095 * laneMask t + 1 = 4096^t := by
  have hh : 4096^t % 4095 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hm := Nat.mod_add_div (4096^t) 4095
  rw [hh] at hm
  have he : 4096^t-1=4095*(4096^t/4095) := by omega
  unfold laneMask
  rw [he, Nat.mul_div_cancel_left _ (by decide)]
  omega

private lemma laneMask_step (t : ℕ) : laneMask (t+1)=1+4096*laneMask t := by
  have hh := laneMask_exact t
  have hh' := laneMask_exact (t+1)
  rw [pow_succ] at hh'
  omega

/-- Sum of one bit from every 12-bit word, reduced modulo 4095. -/
def lane (t n : ℕ) := (n &&& laneMask t)%4095

private lemma lane_step_mod (t n : ℕ) :
    lane (t+1) n = (n%2+lane t (n/4096))%4095 := by
  have hl : (n &&& laneMask (t+1))%4096=n%2 := by
    change (n &&& laneMask (t+1))%2^12=_
    rw [Nat.and_mod_two_pow,laneMask_step]
    simp [show 2^12=(4096:ℕ) by decide, Nat.add_mod]
  have hh : (n &&& laneMask (t+1))/4096=n/4096 &&& laneMask t := by
    change (n &&& laneMask (t+1))/2^12=_
    rw [Nat.and_div_two_pow,laneMask_step]
    rw [show 2^12=(4096:ℕ) by decide, show (1+4096*laneMask t)/4096 = laneMask t by omega]
  have hn := Nat.mod_add_div (n &&& laneMask (t+1)) 4096
  rw [hl,hh] at hn
  unfold lane
  rw [← hn]
  omega

private lemma lane_le (t n : ℕ) : lane t n ≤ t := by
  induction t generalizing n with
  | zero => simp [lane,laneMask]
  | succ t ih =>
    rw [lane_step_mod]
    have hh := Nat.mod_le (n%2 + lane t (n/4096)) 4095
    specialize ih (n/4096)
    omega

def checkedPop (t n : ℕ) := ∑ j ∈ range 12, lane t (n/2^j)

theorem checkedPop_correct (t n : ℕ) (ht : t < 4095) (hn : n<4096^t) :
    checkedPop t n = pop n := by
  induction t generalizing n with
  | zero =>
    have hh : n=0 := by simpa using hn
    simp [hh,checkedPop,lane,laneMask,pop]
  | succ t ih =>
    have hs (j : ℕ) : lane (t+1) (n/2^j)= n/2^j%2+lane t ((n/4096)/2^j) := by
      rw [lane_step_mod,Nat.mod_eq_of_lt (by have hh:=lane_le t (n/2^j/4096); omega)]
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]
    simp only [checkedPop,hs,sum_add_distrib]
    rw [← checkedPop,ih _ (by omega) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn))]
    exact pop_bits n 12

def certificateEntry (e : ℕ × ℕ) : Bool :=
  decide (e.1.Prime ∧ e.2.Prime ∧ e.2%2=1 ∧ e.2<4096 ∧ e.1<4095 ∧
    checkedPop e.1 (e.2^(e.1-1))%4=3)

lemma certificateEntry_spec {p q : ℕ} (h : certificateEntry (p,q)=true) :
    p.Prime ∧ q.Prime ∧ Odd q ∧ pop (q^(p-1))%4=3 := by
  obtain ⟨hp,hq,ho,hqsmall,hpsmall,hw⟩ := of_decide_eq_true h
  have hlt : q^(p-1)<4096^p := by
    calc
      q^(p-1) ≤ 4096^(p-1) := Nat.pow_le_pow_left (by omega) _
      _ < 4096^p := Nat.pow_lt_pow_right (by decide) (by have := hp.pos; omega)
  rw [checkedPop_correct _ _ hpsmall hlt] at hw
  exact ⟨hp,hq,Nat.odd_iff.mpr ho,hw⟩

def totientCertificate : List (ℕ×ℕ) → Bool
  | [] => true
  | e::es => decide (e.1.Coprime ((es.map Prod.fst).prod)) && totientCertificate es

lemma totientCertificate_spec {es : List (ℕ×ℕ)}
    (he : es.all certificateEntry=true) (hc : totientCertificate es=true) :
    Nat.totient (es.map Prod.fst).prod = (es.map (fun e => e.1-1)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at he
    rw [totientCertificate, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.map_cons,List.prod_cons,Nat.totient_mul hc.1,
      Nat.totient_prime (certificateEntry_spec he.1).1, ih he.2 hc.2]

end PopSieve
end

/-! ## Reaching semiprimes and then arbitrary positive weights -/

section
open Finset Filter
open OMA.S_oeis_a355374 PopSieve.Walk
namespace PopSieve

def sievedResidues (D : ℕ) := (range D).filter (fun i => D.Coprime (i+1))

lemma sievedResidues_card (D : ℕ) : (sievedResidues D).card ≤ D.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient D 1]
  apply Finset.card_le_card_of_injOn (fun x => x+1) _ (fun _ _ _ _ hh => Nat.add_right_cancel hh)
  intro i hi
  obtain ⟨hiD, hcop⟩ := Finset.mem_filter.mp hi
  have hi' := Finset.mem_range.mp hiD
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ico.mpr (show 1 ≤ i+1 ∧ i+1 < 1+D by omega),hcop⟩

def InitialSupply (D : ℕ) := ∀ B : ℕ, ∃ k ≥ B, k % D ∉ sievedResidues D ∧
  ∃ F : Finset ℕ, 2^(k/2+k/4) < F.card ∧ ∀ v ∈ F, pop v = k ∧
    ∃ r ∈ ({1}:Finset ℕ), ∃ p : ℕ, p.Prime ∧ (∀ y ∈ ({1}:Finset ℕ), y < p) ∧ v=r*p

private lemma initial_heavy (es : List (ℕ×ℕ))
    (he : es.all certificateEntry=true) (D : ℕ) (hD : D=(es.map Prod.fst).prod)
    (hd : 0 < D) (h : InitialSupply D) :
    ∃ e ∈ es, ∀ B : ℕ, ∃ k ≥ B, e.1 ∣ k+1 ∧ Heavy k := by
  classical
  have many : ∃ᶠ k : ℕ in atTop, ∃ e ∈ es.toFinset, e.1 ∣ k+1 ∧ Heavy k := by
    apply Filter.frequently_atTop.mpr
    intro B
    obtain ⟨k,hk,hnot,F,hcard,hvs⟩ := h B
    have hnc : ¬ D.Coprime (k%D+1) := fun hco =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),hco⟩)
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hdk : p ∣ k+1 := by
      have hh := dvd_add hpe (dvd_mul_of_dvd_left hpd (k/D))
      have hh' := Nat.mod_add_div k D
      rwa [show k%D+1+D*(k/D)=k+1 by omega] at hh
    have hpr : ∀ x ∈ es.map Prod.fst, Prime x := by
      intro x hx
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hx
      exact (certificateEntry_spec (List.all_eq_true.mp he _ he')).1.prime
    have hmem := mem_list_primes_of_dvd_prod hp.prime hpr (hD ▸ hpd)
    obtain ⟨e,hee,hef⟩ := List.mem_map.mp hmem
    refine ⟨k,hk,e,List.mem_toFinset.mpr hee,hef ▸ hdk,F,hcard,?_⟩
    intro v hv
    obtain ⟨hw,r,hr,q,hq,_,heq⟩ := hvs v hv
    have he' : v=q := by simpa [Finset.mem_singleton.mp hr] using heq
    exact ⟨hw,he' ▸ every_prime_occurs q hq⟩
  obtain ⟨e,hmem,hfreq⟩ := (Filter.frequently_exists_finset _).mp many
  exact ⟨e,List.mem_toFinset.mp hmem,Filter.frequently_atTop.mp hfreq⟩

lemma recurrent_multiple_four (es : List (ℕ×ℕ))
    (he : es.all certificateEntry=true) (D : ℕ) (hD : D=(es.map Prod.fst).prod)
    (hd : 0 < D) (h : InitialSupply D) :
    ∃ w, Returns w ∧ 4 ∣ w+1 := by
  obtain ⟨⟨p,q⟩,hpq,hh⟩ := initial_heavy es he D hD hd h
  obtain ⟨hp,hq,ho,hw⟩ := certificateEntry_spec (List.all_eq_true.mp he _ hpq)
  let b := q^(p-1)
  have hb : 1 < b := one_lt_pow' hq.one_lt (by have := hp.two_le; omega)
  have hcard : b.divisors.card = p := by
    simp [b,Nat.divisors_prime_pow hq, Nat.sub_add_cancel (Nat.succ_le_of_lt hp.pos)]
  have hret : Returns (pop b) := by
    apply returns_of_heavy b hb ho.pow
    simpa only [hcard] using hh
  change pop b%4=3 at hw
  exact ⟨_,hret,⟨pop b/4+1,by omega⟩⟩

end PopSieve
end

section
open Finset Filter
open OMA.S_oeis_a355374 PopSieve.Walk
namespace PopSieve

lemma heavy_semiprime (w : ℕ) (hw : Returns w) (h4 : 4 ∣ w+1)
    (k : ℕ) (F R : Finset ℕ) (hF : 2^(k/2+k/4) < F.card)
    (hr : ∀ r ∈ R, r.Prime ∧ Odd r)
    (hv : ∀ v ∈ F, pop v = k ∧
        ∃ r ∈ R, ∃ p : ℕ, p.Prime ∧ (∀ y ∈ R, y < p) ∧ v = r*p) : Heavy k := by
  classical
  obtain ⟨u, hu⟩ := h4
  let t := u-1
  have ht : t+1=u := by dsimp [t]; omega
  let f (v : ℕ) := 2^t*v
  refine ⟨F.image f, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ (show Function.Injective f from
      fun v y h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^t) h)]
  · intro x hx
    obtain ⟨v,hvF,rfl⟩ := mem_image.mp hx
    obtain ⟨hwt,r,hrR,p,hp,hlt,rfl⟩ := hv v hvF
    obtain ⟨hrp,hro⟩ := hr r hrR
    have hlt' := hlt r hrR
    have hpodd := hp.odd_of_ne_two (by have := hrp.two_le; omega)
    have hpos : 0 < r*p := Nat.mul_pos hrp.pos hp.pos
    have hcard : (r*p).divisors.card = 4 := by
      rw [((Nat.coprime_primes hrp hp).mpr hlt'.ne).card_divisors_mul]
      simp [hrp.divisors,hp.divisors,hrp.ne_one.symm,hp.ne_one.symm]
    refine ⟨(shift_pop _ _ hpos).trans hwt, seen_with_count (by dsimp [f]; positivity) ?_ hw⟩
    have hh := shift_card (r*p) t hpos (hro.mul hpodd)
    rw [hcard, ht] at hh
    dsimp [f]
    omega

lemma all_returns_of_semiprime (h : Abundance) (w : ℕ) (hw : Returns w) (h4 : 4 ∣ w+1)
    (u : ℕ) (hu : 0 < u) : Returns u := by
  classical
  by_cases h1 : u=1
  · subst u; exact unbounded_weight_one
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨b,hb,ho,hbw,hbb⟩ := odd_with_weight j
  have hb' := hbb (by omega)
  let d := b.divisors.card
  have hd : 2 ≤ d := card_divisors_two_le hb'
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  let z : ℝ := ((d-1:ℕ):ℝ)/d
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := by
    dsimp [z]
    rw [div_lt_one hdpos]
    exact_mod_cast (by omega : d-1 < d)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 17/200) hz'
  obtain ⟨R,hmR,hne,hr⟩ := large_odd_prime_family m
  have hf : Factors R := ⟨hne,fun r hrR => Or.inr (hr r hrR),fun h1 =>
    False.elim (Nat.not_prime_one (hr 1 h1).1)⟩
  let S := range (d-1)
  have hsub : S ⊆ range d := Finset.range_mono (by omega)
  have hfrac : ((S.card:ℝ)/d)^R.card ≤ 17/200 := by
    have hn := (pow_le_pow_of_le_one hz hz'.le hmR).trans hm.le
    simpa only [S,Finset.card_range,z] using hn
  change pop b = _ at hbw
  change Returns (j+1)
  rw [← hbw]
  apply returns_of_heavy b hb' ho
  intro B
  obtain ⟨k,hk,hbad,F,hF,hv⟩ := h R S d hf (by omega) hsub hfrac B
  have hm' : k%d = d-1 := by
    change k%d ∉ range (d-1) at hbad
    have hh := Nat.mod_lt k (by omega : 0 < d)
    simp only [Finset.mem_range, not_lt] at hbad
    omega
  have he : k+1 = d*(k/d+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mod_add_div k d
    omega
  exact ⟨k,hk,⟨_,he⟩,heavy_semiprime w hw h4 k F R hF hr hv⟩

end PopSieve
end

section
namespace PopSieve

/-! Finite witnesses for the first application of the digit sieve.
The proof checker evaluates the certificates with ordinary kernel reduction. -/

private def primeBlock0 : List (ℕ × ℕ) :=
  [(2,7), (3,5), (5,3), (7,5), (11,5), (13,7), (17,3), (19,13), (23,3), (29,11), (31,7), (37,3), (41,11), (43,11), (47,11), (53,37)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock0_ok : primeBlock0.all certificateEntry = true := by decide +kernel

private def primeBlock1 : List (ℕ × ℕ) :=
  [(59,31), (61,11), (67,5), (71,5), (73,13), (79,31), (83,3), (89,13), (97,7), (101,11), (103,7), (107,11), (109,11), (113,7), (127,3), (131,5)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock1_ok : primeBlock1.all certificateEntry = true := by decide +kernel

private def primeBlock2 : List (ℕ × ℕ) :=
  [(137,11), (139,5), (149,3), (151,3), (157,3), (163,7), (167,5), (173,13), (179,5), (181,17), (191,17), (193,3), (197,11), (199,3), (211,7), (223,13)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock2_ok : primeBlock2.all certificateEntry = true := by decide +kernel

private def primeBlock3 : List (ℕ × ℕ) :=
  [(227,5), (229,3), (233,3), (239,3), (241,3), (251,19), (257,43), (263,3), (269,3), (271,11), (277,13), (281,11), (283,5), (293,5), (307,11), (311,3)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock3_ok : primeBlock3.all certificateEntry = true := by decide +kernel

private def primeBlock4 : List (ℕ × ℕ) :=
  [(313,11), (317,37), (331,7), (337,3), (347,3), (349,11), (353,7), (359,7), (367,5), (373,11), (379,5), (383,11), (389,7), (397,11), (401,7), (409,23)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock4_ok : primeBlock4.all certificateEntry = true := by decide +kernel

private def primeBlock5 : List (ℕ × ℕ) :=
  [(419,13), (421,7), (431,23), (433,5), (439,5), (443,17), (449,13), (457,3), (461,23), (463,29), (467,19), (479,23), (487,17), (491,3), (499,19), (503,7)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock5_ok : primeBlock5.all certificateEntry = true := by decide +kernel

private def primeBlock6 : List (ℕ × ℕ) :=
  [(509,17), (521,17), (523,29), (541,13), (547,5), (557,11), (563,7), (569,41), (571,17), (577,7), (587,3), (593,5), (599,3), (601,11), (607,7), (613,5)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock6_ok : primeBlock6.all certificateEntry = true := by decide +kernel

private def primeBlock7 : List (ℕ × ℕ) :=
  [(617,5), (619,5), (631,5), (641,7), (643,5), (647,17), (653,23), (659,17), (661,5), (673,3), (677,7), (683,29), (691,7), (701,5), (709,7)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma primeBlock7_ok : primeBlock7.all certificateEntry = true := by decide +kernel

def initialEntries : List (ℕ × ℕ) :=
  primeBlock0 ++ primeBlock1 ++ primeBlock2 ++ primeBlock3 ++ primeBlock4 ++ primeBlock5 ++ primeBlock6 ++ primeBlock7

lemma initialEntries_ok : initialEntries.all certificateEntry = true := by
  simp only [initialEntries, List.all_append, primeBlock0_ok, primeBlock1_ok, primeBlock2_ok, primeBlock3_ok, primeBlock4_ok, primeBlock5_ok, primeBlock6_ok, primeBlock7_ok, Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma initialEntries_coprime : totientCertificate initialEntries = true := by decide +kernel

def initialModulus : ℕ := (initialEntries.map Prod.fst).prod

set_option maxRecDepth 50000 in
lemma initialModulus_pos : 0 < initialModulus := by decide +kernel

lemma initialModulus_sparse : 200 * initialModulus.totient ≤ 17 * initialModulus := by
  rw [initialModulus, totientCertificate_spec initialEntries_ok initialEntries_coprime]
  set_option maxRecDepth 50000 in decide +kernel

end PopSieve
end

/-! ## The permutation theorem -/

section
open Finset
open OMA.S_oeis_a355374 PopSieve.Walk
namespace PopSieve

theorem final_application (h : Abundance) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  classical
  let D := initialModulus
  let S := sievedResidues D
  have hd : 0 < D := initialModulus_pos
  have hsub : S ⊆ range D := Finset.filter_subset ..
  have hf : Factors {1} := ⟨⟨1,by simp⟩,fun r hr => Or.inl (Finset.mem_singleton.mp hr),fun _ => rfl⟩
  have hfrac : ((S.card:ℝ)/D)^({1}:Finset ℕ).card ≤ 17/200 := by
    simp only [Finset.card_singleton,pow_one]
    rw [div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num)]
    have hsc : S.card ≤ D.totient := sievedResidues_card D
    have hs : 200*D.totient ≤ 17*D := initialModulus_sparse
    have hh : S.card*200 ≤ 17*D := by omega
    exact_mod_cast hh
  obtain ⟨w,hw,h4⟩ := recurrent_multiple_four initialEntries initialEntries_ok D rfl hd
    (h {1} S D hf hd hsub hfrac)
  exact permutation_of_recurrent_weights (all_returns_of_semiprime h w hw h4)

end PopSieve
end

theorem OMA.solution : type_of% @OMA.S_oeis_a355374.main :=
  PopSieve.final_application (PopSieve.into_abundance
    (PopSieve.Mesh.supply PopSieve.digital_law PopSieve.sampling PopSieve.cancellation))
