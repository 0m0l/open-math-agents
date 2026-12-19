import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

-- Reduction oeis-a269304.R4 of A269304: a(n) = n + n/gpf(n) + 1, where gpf(n) is the greatest prime factor of n or 1 if n = 1.
-- Credit: @AaronChapman
-- Novel split: absolute sources in the positive integers (no positive preimage under step),
-- partitioned by parity. Every positive start lies on the forward orbit of some absolute source
-- (preimages are strictly smaller), so if every even source and every odd source meets the
-- orbit of 1, then every pair of starts coalesces.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a269304_R4

open OMA.S_oeis_a269304

/-- Every even absolute source (no positive preimage) eventually meets the orbit of 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ m : ℕ, 1 ≤ m → step m ≠ n) → n % 2 = 0 →
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1

/-- Every odd absolute source (no positive preimage) eventually meets the orbit of 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ m : ℕ, 1 ≤ m → step m ≠ n) → n % 2 = 1 →
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1

lemma step_gt {n : ℕ} (hn : 1 ≤ n) : n < step n := by
  change n < n + n / max 1 (n.primeFactors.sup id) + 1
  have : 0 ≤ n / max 1 (n.primeFactors.sup id) := Nat.zero_le _
  omega

lemma preimage_lt {m n : ℕ} (hm : 1 ≤ m) (h : step m = n) : m < n := by
  have := step_gt hm
  omega

/-- Every positive integer lies on the forward orbit of some absolute source. -/
lemma exists_source_ancestor (n : ℕ) (hn : 1 ≤ n) :
    ∃ s i : ℕ, 1 ≤ s ∧ (∀ m : ℕ, 1 ≤ m → step m ≠ s) ∧ (step^[i]) s = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : ∀ m : ℕ, 1 ≤ m → step m ≠ n
    · exact ⟨n, 0, hn, hs, rfl⟩
    · push_neg at hs
      obtain ⟨m, hm1, hmn⟩ := hs
      have hlt : m < n := preimage_lt hm1 hmn
      obtain ⟨s, i, hs1, hsrc, heq⟩ := ih m hlt hm1
      refine ⟨s, i + 1, hs1, hsrc, ?_⟩
      rw [Function.iterate_succ_apply', heq, hmn]

lemma source_meets_one (evenSrc : H1) (oddSrc : H2) (s : ℕ)
    (hs1 : 1 ≤ s) (hsrc : ∀ m : ℕ, 1 ≤ m → step m ≠ s) :
    ∃ i j : ℕ, (step^[i]) s = (step^[j]) 1 := by
  by_cases he : s % 2 = 0
  · exact evenSrc s hs1 hsrc he
  · have ho : s % 2 = 1 := by omega
    exact oddSrc s hs1 hsrc ho

lemma meets_one (evenSrc : H1) (oddSrc : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  obtain ⟨s, t, hs1, hsrc, heq⟩ := exists_source_ancestor n hn
  obtain ⟨i, j, hij⟩ := source_meets_one evenSrc oddSrc s hs1 hsrc
  refine ⟨i, j + t, ?_⟩
  calc
    (step^[i]) n = (step^[i]) ((step^[t]) s) := by rw [heq]
    _ = (step^[t]) ((step^[i]) s) := Function.Commute.iterate_iterate_self step _ _ _
    _ = (step^[t]) ((step^[j]) 1) := by rw [hij]
    _ = (step^[j + t]) 1 := by
      rw [← Function.iterate_add_apply, Nat.add_comm j t, Function.iterate_add_apply]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro evenSrc oddSrc a b ha hb
  obtain ⟨i, j, hij⟩ := meets_one evenSrc oddSrc a ha
  obtain ⟨u, v, huv⟩ := meets_one evenSrc oddSrc b hb
  refine ⟨v + i, j + u, fun k => ?_⟩
  have eq : (step^[v + i]) a = (step^[j + u]) b := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hij, huv]
    exact Function.Commute.iterate_iterate_self step _ _ _
  simpa only [Nat.add_comm (v + i) k, Nat.add_comm (j + u) k, Function.iterate_add_apply] using
    congrArg (step^[k]) eq

end OMA.R_oeis_a269304_R4

-- Fresh head under non-batch title for merger (fork Actions enabled).
