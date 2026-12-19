import OMAReductions.R_oeis_a357595_R1

/-!
# Exact and modular collisions for OEIS A357595

Credit: @TheBeems
Source: https://oeis.org/A357595

Write J(i) = i + 1 + a(i) with zero-based indices. H1 bounds exact
collisions in a dyadic window. H2 asks for arbitrarily late windows
with a bound on congruent pairs having distinct J-values. If the
window misses residue zero, Cauchy–Schwarz on the other residues
contradicts the two bounds.
-/

namespace OMA.R_oeis_a357595_R1_H2_R1

open OMA.S_oeis_a357595
open OMA.R_oeis_a357595_R1 (a_inj a_pos inv pre_succ)
open scoped BigOperators

/-- Exact collisions have vanishing density among ordered pairs in the window. -/
def H1 : Prop :=
  let J : ℕ → ℕ := fun i => i + 1 + a i
  ∀ k : ℕ, 0 < k → ∃ M : ℕ, ∀ N ≥ M,
    let s := Finset.Ico N (2 * N)
    k * ((s.product s).filter fun x => J x.1 = J x.2).card ≤ N ^ 2

/-- At arbitrarily late scales the distinct-value collisions satisfy the residue bound. -/
def H2 : Prop :=
  let J : ℕ → ℕ := fun i => i + 1 + a i
  ∀ p : ℕ, Nat.Prime p → ∀ M : ℕ, ∃ N ≥ M,
    let s := Finset.Ico N (2 * N)
    2 * p * (p - 1) *
      ((s.product s).filter fun x => J x.1 % p = J x.2 % p ∧ J x.1 ≠ J x.2).card
      ≤ (2 * p - 1) * N ^ 2

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/Green14.green_14_polynomial.R1.H3.lean#L74-L82 (via LTS Wiki)
private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hreal : (∑ x ∈ s, (f x : ℝ)) ^ 2 ≤
      (∑ _x ∈ s, (1 : ℝ) ^ 2) * ∑ x ∈ s, (f x : ℝ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => (f x : ℝ))
  have hcast : (((∑ x ∈ s, f x) ^ 2 : ℕ) : ℝ) ≤
      ((s.card * ∑ x ∈ s, (f x) ^ 2 : ℕ) : ℝ) := by
    simpa using hreal
  exact_mod_cast hcast

/-- Counting equal-value pairs by fibers bounds their number from below. -/
private lemma collision_lower_bound (s t : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ t) :
    s.card ^ 2 ≤ t.card * ((s.product s).filter fun x => f x.1 = f x.2).card := by
  let c := (s.product s).filter fun x => f x.1 = f x.2
  let d : ℕ → ℕ := fun r => (s.filter fun i => f i = r).card
  have hfirst : s.card = ∑ r ∈ t, d r := by
    refine Finset.card_eq_sum_card_fiberwise (s := s) (t := t) (f := f) ?_
    intro i hi
    exact hf i hi
  have hpair : c.card = ∑ r ∈ t, (c.filter fun x => f x.1 = r).card := by
    refine Finset.card_eq_sum_card_fiberwise (s := c) (t := t) (f := fun x => f x.1) ?_
    intro x hx
    have hc : x ∈ c := hx
    exact hf x.1 (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  have hfiber (r : ℕ) : (c.filter fun x => f x.1 = r).card = d r ^ 2 := by
    have heq : c.filter (fun x => f x.1 = r) =
        (s.filter fun i => f i = r) ×ˢ (s.filter fun j => f j = r) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hc, hir⟩ := Finset.mem_filter.mp hx
        change x ∈ (s.product s).filter (fun y => f y.1 = f y.2) at hc
        obtain ⟨hs, hij⟩ := Finset.mem_filter.mp hc
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hs
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hi, hir⟩, Finset.mem_filter.mpr ⟨hj, hij.symm.trans hir⟩⟩
      · intro hx
        obtain ⟨hxi, hxj⟩ := Finset.mem_product.mp hx
        obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hxi
        obtain ⟨hj, hjr⟩ := Finset.mem_filter.mp hxj
        apply Finset.mem_filter.mpr
        refine ⟨?_, hir⟩
        change x ∈ (s.product s).filter (fun y => f y.1 = f y.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hir.trans hjr.symm⟩
    rw [heq, Finset.card_product, pow_two]
  simp_rw [hfiber] at hpair
  change s.card ^ 2 ≤ t.card * c.card
  rw [hfirst, hpair]
  exact sq_sum_le_card_mul_sum_sq t d

/-- Modular collisions split into exact collisions and distinct-value collisions. -/
private lemma collision_split (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :
    ((s.product s).filter fun x => f x.1 % p = f x.2 % p).card =
      ((s.product s).filter fun x => f x.1 = f x.2).card +
        ((s.product s).filter fun x => f x.1 % p = f x.2 % p ∧ f x.1 ≠ f x.2).card := by
  let c := (s.product s).filter fun x => f x.1 % p = f x.2 % p
  have hleft : c.filter (fun x => f x.1 = f x.2) =
      (s.product s).filter (fun x => f x.1 = f x.2) := by
    ext x
    simp only [c, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, congrArg (fun y => y % p) h.2⟩, h.2⟩
  have hright : c.filter (fun x => f x.1 ≠ f x.2) =
      (s.product s).filter (fun x => f x.1 % p = f x.2 % p ∧ f x.1 ≠ f x.2) := by
    ext x
    simp only [c, Finset.mem_filter, and_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not (s := c) (fun x => f x.1 = f x.2)
  rw [hleft, hright] at hsplit
  exact hsplit.symm

/-- The two upper bounds give a strict upper bound on the total collisions. -/
private lemma collision_upper_bound {p N A B : ℕ} (hN : 0 < N)
    (hA : 4 * p * p * A ≤ N ^ 2)
    (hB : 2 * p * (p - 1) * B ≤ (2 * p - 1) * N ^ 2) (hp : 0 < p) :
    ¬ N ^ 2 ≤ (p - 1) * (A + B) := by
  intro hlower
  have hdouble : 2 * (2 * p * (p - 1) * A) ≤ N ^ 2 := calc
    2 * (2 * p * (p - 1) * A) = (4 * p * (p - 1)) * A := by ring
    _ ≤ (4 * p * p) * A := Nat.mul_le_mul_right A
      (Nat.mul_le_mul_left (4 * p) (Nat.sub_le p 1))
    _ ≤ N ^ 2 := hA
  have hsq : 0 < N ^ 2 := pow_pos hN _
  have hstrict : 2 * p * (p - 1) * A < N ^ 2 := by omega
  have hadd : 1 + (2 * p - 1) = 2 * p := by omega
  have hlt : 2 * p * ((p - 1) * (A + B)) < 2 * p * N ^ 2 := calc
    2 * p * ((p - 1) * (A + B)) =
        2 * p * (p - 1) * A + 2 * p * (p - 1) * B := by ring
    _ < N ^ 2 + (2 * p - 1) * N ^ 2 := add_lt_add_of_lt_of_le hstrict hB
    _ = (1 + (2 * p - 1)) * N ^ 2 := by rw [Nat.add_mul, one_mul]
    _ = 2 * p * N ^ 2 := by rw [hadd]
  exact (not_lt_of_ge (Nat.mul_le_mul_left (2 * p) hlower)) hlt

/-- An injective sequence of positive integers eventually exceeds each bound. -/
private lemma eventually_above (m : ℕ) : ∃ M : ℕ, ∀ n ≥ M, m < a n := by
  induction m with
  | zero => exact ⟨0, fun n _ => a_pos n⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases h : ∃ j, a j = m + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max M (j + 1), fun n hn => ?_⟩
      have hmn := hM n (le_trans (le_max_left _ _) hn)
      have hjn : j + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hne : a n ≠ m + 1 := by
        intro heq
        have : n = j := a_inj (heq.trans hj.symm)
        omega
      omega
    · refine ⟨M, fun n hn => ?_⟩
      have hmn := hM n hn
      have hne : a n ≠ m + 1 := fun heq => h ⟨n, heq⟩
      omega

private lemma mem_prefix_exists (m n : ℕ) (h : m ∈ pre n) : ∃ j, a j = m := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [pre_succ, List.mem_append] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨n, (List.mem_singleton.mp h).symm⟩

/-- An unused positive number sharing a factor is an admissible greedy choice. -/
private lemma next_le_of_candidate {i m : ℕ} (hm : 0 < m) (hm' : m ∉ pre (i + 1))
    (hne : m ≠ i + 1 + a i) (hgcd : 1 < Nat.gcd m (i + 1 + a i)) :
    a (i + 1) ≤ m := by
  have hlen : (pre (i + 1)).length = i + 1 := (inv (i + 1)).2.2
  have hpre : pre (i + 1) ≠ [] := by
    intro heq
    simp [heq] at hlen
  have hlast : (pre (i + 1)).getLastD 0 = a i := by
    rw [pre_succ]
    exact List.getLastD_concat
  change next (pre (i + 1)) ≤ m
  unfold next
  rw [if_neg hpre]
  apply Nat.sInf_le
  change 0 < m ∧ m ∉ pre (i + 1) ∧ m ≠ (pre (i + 1)).length +
    (pre (i + 1)).getLastD 0 ∧
      1 < Nat.gcd m ((pre (i + 1)).length + (pre (i + 1)).getLastD 0)
  rw [hlen, hlast]
  exact ⟨hm, hm', hne, hgcd⟩

end

theorem main : H1 → H2 → OMA.R_oeis_a357595_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hp0 : 0 < p := hp.pos
  obtain ⟨M₁, hM₁⟩ := h1 (4 * p * p) (by positivity)
  obtain ⟨M₂, hM₂⟩ := eventually_above m
  let M := max M₁ (max M₂ m)
  obtain ⟨N, hN, hB⟩ := h2 p hp M
  have hNM₁ : M₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNM₂ : M₂ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hmN : m ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN0 : 0 < N := by omega
  let J : ℕ → ℕ := fun i => i + 1 + a i
  let s := Finset.Ico N (2 * N)
  let t := Finset.Ico 1 p
  have hA := hM₁ N hNM₁
  have hit : ∃ i ∈ s, p ∣ J i := by
    by_contra hnone
    have hmap (i : ℕ) (hi : i ∈ s) : J i % p ∈ t := by
      have hmod : J i % p ≠ 0 := fun h =>
        hnone ⟨i, hi, Nat.dvd_of_mod_eq_zero h⟩
      exact Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hp0⟩
    have hs : s.card = N := by
      change (Finset.Ico N (2 * N)).card = N
      rw [Nat.card_Ico]
      omega
    have ht : t.card = p - 1 := Nat.card_Ico 1 p
    have hlower := collision_lower_bound s t (fun i => J i % p) hmap
    change s.card ^ 2 ≤ t.card *
      ((s.product s).filter fun x => J x.1 % p = J x.2 % p).card at hlower
    rw [hs, ht, collision_split s J p] at hlower
    exact collision_upper_bound hN0 hA hB hp0 hlower
  obtain ⟨i, hi, hpi⟩ := hit
  have hNi : N ≤ i := (Finset.mem_Ico.mp hi).1
  by_contra hmissing
  have hm' : m ∉ pre (i + 1) := fun h => hmissing (mem_prefix_exists m (i + 1) h)
  have hne : m ≠ J i := by
    dsimp [J]
    omega
  have hgcdpos : 0 < Nat.gcd m (J i) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hpgcd : p ∣ Nat.gcd m (J i) := Nat.dvd_gcd hpm hpi
  have hle : p ≤ Nat.gcd m (J i) := Nat.le_of_dvd hgcdpos hpgcd
  have hnext : a (i + 1) ≤ m :=
    next_le_of_candidate (by omega) hm' hne (hp.one_lt.trans_le hle)
  have habove : m < a (i + 1) := hM₂ (i + 1) (by omega)
  omega

end OMA.R_oeis_a357595_R1_H2_R1
