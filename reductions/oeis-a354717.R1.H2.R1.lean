import OMAReductions.R_oeis_a354717_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A354717 via missing values and rare large common factors

For any fixed m, sieve the cofactors k so that no prime up to B divides k.
If m*k occurs, it has the local profile of m unless at least one noncoprime
pair ending there has no common prime up to B. A finite packing inequality
charges each sieved multiple to a hole, an exceptional index, or a legal
slot for m. The sieve retains a proportion at least 1 / sqrt(8*B+4).

Unlike the maximum and pointwise jump criterion in PR #262643, this uses
a subsequence of prefixes with a vanishing fraction of holes and a tail
bound on exceptional indices. Outliers in value and in jumps are allowed.
We derive the entire permutation conjecture under these two estimates.
Neither estimate is assumed in the finite sieve or packing results.

Source: https://oeis.org/A354717. Local rule and greedy construction from
the parent reduction (PR #163027).
-/

namespace OMA.R_oeis_a354717_R1_H2_R1
open Finset OMA.S_oeis_a354717

/-- Along some unbounded prefix lengths N, the proportion of values
below N absent from the first N positions has liminf zero. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D R : ℕ, ∃ N ≥ R,
    D * (range N \ (range N).image a).card ≤ N

/-- For arbitrarily large B, at most C*N/B indices in every sufficiently
long prefix end a noncoprime pair of distance at most three without a
common prime at most B. No bound on individual jumps or gcds is required. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∃ C : ℕ, ∀ R : ℕ, ∃ B ≥ R, ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∃ E : Finset ℕ, B * E.card ≤ C * N ∧
      ∀ i < N, i ∉ E → ∀ j < i, i ≤ j + 3 → ¬ (a j).Coprime (a i) →
        ∃ p ≤ B, Nat.Prime p ∧ p ∣ a j ∧ p ∣ a i

/-- An elementary lower sieve bound. In the odd step,
(2*n+1)*(2*n+3) is strictly less than (2*n+2)^2. -/
lemma sieve (n : ℕ) : ∃ M : ℕ, 0 < M ∧
    (∀ p ≤ 2*n+2, Nat.Prime p → p ∣ M) ∧
    M^2 ≤ 4*(2*n+1)*M.totient^2 := by
  induction n with
  | zero =>
    refine ⟨2, by decide, ?_, by rw [Nat.totient_two]; decide⟩
    intro p hp prime
    have := prime.two_le
    have : p = 2 := by omega
    exact this ▸ dvd_rfl
  | succ n ih =>
    obtain ⟨M, pos, cover, bound⟩ := ih
    have split (p : ℕ) (hp : p ≤ 2*(n+1)+2) (pr : p.Prime) :
        p ≤ 2*n+2 ∨ p = 2*n+3 := by
      have := pr.eq_two_or_odd
      omega
    by_cases new : (2*n+3).Prime
    · refine ⟨(2*n+3)*M, Nat.mul_pos new.pos pos, ?_, ?_⟩
      · intro p hp pr
        rcases split p hp pr with h|rfl
        · exact (cover p h pr).trans (dvd_mul_left _ _)
        · exact dvd_mul_right _ _
      · have lower : (2*n+2)*M.totient ≤ ((2*n+3)*M).totient := by
          by_cases d : 2*n+3 ∣ M
          · rw [Nat.totient_mul_of_prime_of_dvd new d]
            exact Nat.mul_le_mul_right _ (by omega)
          · rw [Nat.totient_mul_of_prime_of_not_dvd new d]
            exact Nat.mul_le_mul_right _ (by omega)
        have odd : (2*n+3)*(2*n+1) ≤ (2*n+2)^2 := by nlinarith
        calc
          _ = (2*n+3)^2*M^2 := mul_pow _ _ _
          _ ≤ (2*n+3)^2*(4*(2*n+1)*M.totient^2) := Nat.mul_le_mul_left _ bound
          _ = (4*(2*(n+1)+1)*M.totient^2)*((2*n+3)*(2*n+1)) := by ring
          _ ≤ (4*(2*(n+1)+1)*M.totient^2)*(2*n+2)^2 := Nat.mul_le_mul_left _ odd
          _ = 4*(2*(n+1)+1)*((2*n+2)*M.totient)^2 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
    · refine ⟨M, pos, ?_, bound.trans (Nat.mul_le_mul_right _ (by omega))⟩
      intro p hp pr
      rcases split p hp pr with h|rfl
      · exact cover p h pr
      · exact (new pr).elim

lemma periods (M t : ℕ) :
    ((range (M*t)).filter (fun x => M.Coprime x)).card = M.totient*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.mul_succ, range_eq_Ico,
        ← Ico_union_Ico_eq_Ico (Nat.zero_le (M*t)) (Nat.le_add_right _ M),
        filter_union, card_union_of_disjoint, ← range_eq_Ico, ih,
        Nat.filter_coprime_Ico_eq_totient]
    apply disjoint_left.mpr
    intro x h₁ h₂
    exact (Nat.not_le_of_gt (mem_Ico.mp (mem_filter.mp h₁).1).2)
      (mem_Ico.mp (mem_filter.mp h₂).1).1

lemma transfer {a : ℕ → ℕ} (ha : Valid a) (one : a 0 = 1)
    {i m k M B : ℕ} (eq : a i = m*k) (rough : M.Coprime k)
    (cover : ∀ p ≤ B, Nat.Prime p → p ∣ M)
    (small : ∀ j < i, i ≤ j+3 → ¬ (a j).Coprime (a i) →
      ∃ p ≤ B, Nat.Prime p ∧ p ∣ a j ∧ p ∣ a i) :
    ∀ j < i, i ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ i%4 = 0) := by
  intro j hj near
  have rule : (a j).Coprime (a i) ↔ j%4 = 0 ∨ i%4 = 0 :=
    FourCoprime.local_rule ha one hj near
  rw [← rule]
  constructor
  · intro cm
    by_contra bad
    obtain ⟨p, pb, pr, dj, di⟩ := small j hj near bad
    rw [eq] at di
    rcases pr.dvd_mul.mp di with dm|dk
    · exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt dj dm cm
    · exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt (cover p pb pr) dk rough
  · rw [eq, Nat.coprime_mul_iff_right]
    exact And.left



/-- Finite packing for every valid sequence starting at 1.
L need only contain all the legal indices. E can overcount exceptions. -/
lemma packing {a : ℕ → ℕ} (ha : Valid a) (one : a 0 = 1)
    {m M t N B : ℕ} (hm : 0 < m) (fits : m*M*t ≤ N)
    (cover : ∀ p ≤ B, Nat.Prime p → p ∣ M)
    (E L : Finset ℕ)
    (small : ∀ i < N, i ∉ E → ∀ j < i, i ≤ j+3 → ¬ (a j).Coprime (a i) →
      ∃ p ≤ B, Nat.Prime p ∧ p ∣ a j ∧ p ∣ a i)
    (legal : ∀ i < N, (∀ j < i, i ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ i%4 = 0)) → i ∈ L) :
    M.totient*t ≤ (range N \ (range N).image a).card + E.card + L.card := by
  let S := (range (M*t)).filter (fun k => M.Coprime k)
  let H := range N \ (range N).image a
  have sub : S.image (fun k => m*k) ⊆ (H ∪ E.image a) ∪ L.image a := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    obtain ⟨lt, cop⟩ := mem_filter.mp hk
    have inside : m*k < N :=
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp lt) hm).trans_le (by
        rw [← Nat.mul_assoc]; exact fits)
    by_cases used : m*k ∈ (range N).image a
    · obtain ⟨i, hi, eq⟩ := mem_image.mp used
      have hn := mem_range.mp hi
      by_cases he : i ∈ E
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, he, eq⟩))
      · exact mem_union_right _ (mem_image.mpr
          ⟨i, legal i hn (transfer ha one eq cop cover (small i hn he)), eq⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr inside, used⟩))
  have inj : Function.Injective (fun k : ℕ => m*k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  calc
    M.totient*t = S.card := (periods M t).symm
    _ = (S.image (fun k => m*k)).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card sub
    _ ≤ (H ∪ E.image a).card + (L.image a).card := card_union_le _ _
    _ ≤ H.card + (E.image a).card + (L.image a).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le

lemma sieve_gain {M B d : ℕ} (pos : 0 < M) (big : 12*d^2 < B)
    (bound : M^2 ≤ 4*(2*B+1)*M.totient^2) :
    d*M < B*M.totient := by
  have bp : 0 < B := by omega
  have tp := Nat.totient_pos.mpr pos
  have strict : d^2 * (4*(2*B+1)) < B^2 := by
    calc
      _ ≤ d^2 * (12*B) := Nat.mul_le_mul_left _ (by omega)
      _ = 12*d^2*B := by ring
      _ < B*B := Nat.mul_lt_mul_of_pos_right big bp
      _ = B^2 := (sq B).symm
  have h : (d*M)^2 < (B*M.totient)^2 := by
    rw [mul_pow, mul_pow]
    refine (Nat.mul_le_mul_left _ bound).trans_lt ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos tp)
  by_contra! hle
  exact (Nat.not_le_of_gt h) (Nat.pow_le_pow_left hle _)

/-- The last incomplete period costs at most a factor of two once N ≥ m*M. -/
lemma large_supply {m M B C N : ℕ} (hm : 0 < m) (pos : 0 < M)
    (big : 12*(2*(C+2)*m)^2 < B) (enough : m*M ≤ N)
    (bound : M^2 ≤ 4*(2*B+1)*M.totient^2) :
    (C+2)*N < B*(M.totient*(N/(m*M))) := by
  have gain := sieve_gain pos big bound
  let t := N/(m*M)
  have mp := Nat.mul_pos hm pos
  have tp : 1 ≤ t := (Nat.le_div_iff_mul_le mp).mpr (by simpa using enough)
  have up : N ≤ m*M*(2*t) :=
    (Nat.lt_mul_div_succ N mp).le.trans (Nat.mul_le_mul_left _ (by change t+1 ≤ 2*t; omega))
  calc
    _ ≤ (C+2)*(m*M*(2*t)) := Nat.mul_le_mul_left _ up
    _ = (2*(C+2)*m*M)*t := by ring
    _ < B*M.totient*t := Nat.mul_lt_mul_of_pos_right gain tp
    _ = _ := Nat.mul_assoc _ _ _


/-- The two estimates force arbitrarily late legal slots, even for
prime powers. The local profile ignores whether m has already been used. -/
lemma recurrence {a : ℕ → ℕ} (ha : LexLeast a) (one : a 0 = 1)
    (holes : H1) (tails : H2) (m : ℕ) (hm : 0 < m) (K : ℕ) :
    ∃ i ≥ K, ∀ j < i, i ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ i%4 = 0) := by
  obtain ⟨C, tailBound⟩ := tails a ha
  obtain ⟨B, hb, N₀, tailE⟩ := tailBound (12*(2*(C+2)*m)^2 + 1)
  obtain ⟨M, pos, primes, bound⟩ := sieve B
  obtain ⟨N, hn, few⟩ := holes a ha B (N₀ + B*K + m*M)
  obtain ⟨E, cost, small⟩ := tailE N (by omega)
  have gain := large_supply (C := C) (B := B) (N := N) hm pos hb (by omega) bound
  by_contra skip
  have legal (i : ℕ) (_ : i < N)
      (ok : ∀ j < i, i ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ i%4 = 0)) :
      i ∈ range K := by
    apply mem_range.mpr
    exact lt_of_not_ge (fun le => skip ⟨i,le,ok⟩)
  have pack := packing ha.1 one hm (Nat.mul_div_le N (m*M))
    (fun p (le : p ≤ B) pr => primes p (by omega) pr) E (range K) small legal
  have spend := Nat.mul_le_mul_left B pack
  rw [card_range, Nat.mul_add, Nat.mul_add] at spend
  rw [Nat.add_mul] at gain
  omega

theorem permutation (holes : H1) (tails : H2) :
    ∃ a : ℕ → ℕ, LexLeast a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  refine ⟨_, FourCoprime.lexicographically_least, fun m hm => ?_⟩
  exact FourCoprime.hits_of_frequent hm
    (recurrence FourCoprime.lexicographically_least (FourCoprime.start (by decide : 0 < 4))
      holes tails m hm)

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H2 := by
  intro holes tails m hm _ K
  exact recurrence FourCoprime.lexicographically_least (FourCoprime.start (by decide : 0 < 4))
    holes tails m (by omega) K

end OMA.R_oeis_a354717_R1_H2_R1
