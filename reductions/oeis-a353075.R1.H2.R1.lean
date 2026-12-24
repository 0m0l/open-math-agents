import OMAReductions.R_oeis_a353075_R1

/-!
# A difference graph for A353075

Let G consist of the midpoints of consecutive sequence values at distance four.
The driver at such a pair is exactly the square of the midpoint. On G draw an
edge between two distinct numbers if their distance also belongs to G.

H1 asks for positive upper density of G. H2 asks for sublinear independence
number on its initial segments. Both are about local gaps and additive patterns
in the observed values, with no conditions on primes or on missing values.
For example, the first 5000 entries of the OEIS table give 274 distinct centers.
The positive differences of {0,378,858,1236,2496,4452} are all among them.

If m is missing, the greedy rule and injectivity eventually forbid drivers
divisible by m. Coloring the centers modulo a sufficiently large multiple of m
then gives a proper finite coloring, contradicting the two estimates together.
-/

namespace OMA.R_oeis_a353075_R1_H2_R1

open Finset OMA.S_oeis_a353075 OMA.R_oeis_a353075_R1

/-- Positive upper density of the centers, counting distinct values. -/
def H1 : Prop :=
  let G := fun t : ℕ => ∃ k : ℕ,
    let x := (terms k).getD 0 0
    let y := (terms k).getD 1 0
    x + y = 2 * t ∧ Int.natAbs ((x : ℤ) - y) = 4
  ∃ C : ℕ, ∀ B : ℕ, ∃ N ≥ B, ∃ S : Finset ℕ, S ⊆ range N ∧
    (∀ t ∈ S, G t) ∧ N < C * S.card

/-- Every positive-density subset of the centers contains two centers
whose positive difference is itself a center, at every sufficiently large scale. -/
def H2 : Prop :=
  let G := fun t : ℕ => ∃ k : ℕ,
    let x := (terms k).getD 0 0
    let y := (terms k).getD 1 0
    x + y = 2 * t ∧ Int.natAbs ((x : ℤ) - y) = 4
  ∀ D : ℕ, ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ range N →
    (∀ t ∈ S, G t) → N < D * S.card → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ G (y - x)

/-- A color class modulo q is large enough to contain an edge. -/
lemma multiple_of_difference {G : ℕ → Prop}
    (dense : ∃ C : ℕ, ∀ B : ℕ, ∃ N ≥ B, ∃ S : Finset ℕ, S ⊆ range N ∧
      (∀ t ∈ S, G t) ∧ N < C * S.card)
    (edges : ∀ D : ℕ, ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ range N →
      (∀ t ∈ S, G t) → N < D * S.card → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ G (y - x))
    {q : ℕ} (hq : 0 < q) : ∃ t : ℕ, q ≤ t ∧ q ∣ t ∧ G t := by
  obtain ⟨C, hC⟩ := dense
  obtain ⟨B, hB⟩ := edges (C * q)
  obtain ⟨N, hN, S, hS, hG, hsize⟩ := hC B
  let T := fun r => S.filter fun x => x % q = r
  have hsum : S.card = ∑ r ∈ range q, (T r).card :=
    card_eq_sum_card_fiberwise (f := fun x => x % q)
      (fun x _ => mem_range.mpr (Nat.mod_lt x hq))
  have large : ∃ r ∈ range q, N < C * q * (T r).card := by
    by_contra! allSmall
    have h := sum_le_sum allSmall
    rw [← Finset.mul_sum, ← hsum, sum_const, card_range, smul_eq_mul] at h
    exact (not_lt_of_ge h) (by
      rw [mul_comm C q, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hsize hq)
  obtain ⟨r, _, hr⟩ := large
  have hsub : T r ⊆ S := filter_subset _ _
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := hB N hN (T r) (hsub.trans hS)
    (fun t ht => hG t (hsub ht)) hr
  have hmod : y % q = x % q := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
  have hdiv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  exact ⟨_, Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdiv, hdiv, hd⟩

lemma persist {i j z : ℕ} (h : i ≤ j) (hz : z ∈ terms i) : z ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hz
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

/-- There is a finite prefix containing every value ≤ m that ever occurs. -/
lemma stabilize (m : ℕ) : ∃ b : ℕ, ∀ z ≤ m, ∀ k : ℕ, z ∈ terms k → z ∈ terms b := by
  induction m with
  | zero =>
    refine ⟨0, fun z hz k hk => ?_⟩
    have := (terms_inv k).2.1 z hk
    omega
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : ∃ k, m + 1 ∈ terms k
    · obtain ⟨k, hk⟩ := h
      refine ⟨max b k, fun z hz i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hz with rfl | hlt
      · exact persist (le_max_right _ _) hk
      · exact persist (le_max_left _ _) (hb z (by omega) i hi)
    · refine ⟨b, fun z hz i hi => hb z ?_ i hi⟩
      have : z ≠ m + 1 := fun he => h ⟨i, he ▸ hi⟩
      omega

lemma occurs {m k : ℕ} (h : m ∈ terms k) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  have hlen : i < k + 2 := by simpa [List.length_reverse, (terms_inv k).2.2] using hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (i+1) (k+i+1) (by omega) (by omega), Nat.add_sub_cancel,
    rev_getD_le k _ _ (by omega) hlen, List.getD_eq_getElem _ _ hi, hval]

lemma square_key {x y t : ℕ} (hs : x + y = 2 * t)
    (hd : Int.natAbs ((x : ℤ) - y) = 4) : x * y + Int.natAbs ((x : ℤ) - y) = t ^ 2 := by
  rw [hd]
  rcases (show (y = x + 4 ∧ t = x + 2) ∨ (x = y + 4 ∧ t = y + 2) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

theorem main : H1 → H2 → OMA.R_oeis_a353075_R1.H2 := by
  intro dense edges m hm
  obtain ⟨b, hb⟩ := stabilize m
  let q := m * ((terms b).sum + 1)
  have hq : (terms b).sum < q := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega : 0 < m))
  obtain ⟨t, ht, hdiv, k, hs, hd⟩ := multiple_of_difference
    (G := fun t => ∃ k : ℕ,
      (terms k).getD 0 0 + (terms k).getD 1 0 = 2 * t ∧
      Int.natAbs (((terms k).getD 0 0 : ℤ) - (terms k).getD 1 0) = 4)
    dense edges (by omega : 0 < q)
  have hl : (terms k).length = k + 2 := (terms_inv k).2.2
  have hbk : b < k := by
    by_contra! hle
    have low (i : ℕ) (hi : i < 2) : (terms k).getD i 0 ≤ (terms b).sum := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.le_sum_of_mem (persist hle (List.getElem_mem _))
    have := low 0 (by decide)
    have := low 1 (by decide)
    omega
  by_cases hmem : m ∈ terms k
  · exact occurs hmem
  have hdvd : m ∣ t ^ 2 := dvd_pow (dvd_trans (dvd_mul_right _ _) hdiv) (by decide)
  have hnext : next (terms k) ≤ m := by
    unfold next
    apply Nat.sInf_le
    refine ⟨by omega, hmem, ?_⟩
    rw [square_key hs hd, Nat.gcd_eq_left hdvd]
    omega
  have hmt : m ≤ t := (Nat.le_mul_of_pos_right m (Nat.succ_pos (terms b).sum)).trans ht
  have hadm := next_spec (terms k) (by rw [square_key hs hd]; nlinarith only [hm, hmt])
  have hearly := hb _ hnext (k+1) (List.mem_cons_self ..)
  exact (hadm.2.1 (persist hbk.le hearly)).elim

end OMA.R_oeis_a353075_R1_H2_R1
