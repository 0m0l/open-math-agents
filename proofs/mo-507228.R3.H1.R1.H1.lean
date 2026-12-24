import OMAReductions.R_mo_507228_R3_H1_R1
import Mathlib

/- Sun's prescribed LCM problem, lower interval of @ordinarybob's reduction #187624.
Keep a full prime power for each prime of k! as in @RGerhardt-Pressmind's #174181.
The other entries can be any divisors of k!. Measure their sum above a baseline of ones.

Increasing k by four buys at least two extra entries, and 24*k! divides (k+4)!.
Multiplying all m old entries by 24 sends an excess d to 23*m + 24*d.
Use the two new entries for the remainder modulo 24. Below the shift, keep
the old entries unscaled and use the two new entries to bridge the short gap. -/

namespace LCM66
open OMA.S_mo_507228
open scoped BigOperators

/-- Adapt @RGerhardt-Pressmind's prime-power construction in mo-507228.R3.
Any extra divisors of k! leave the lcm unchanged. -/
lemma fillSlots (k d : ℕ) (x : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hx : ∀ i, 0 < x i) (hd : ∀ i, x i ∣ k.factorial)
    (hs : (∑ i, x i) = k - k.factorial.primeFactors.card + d) :
    sumWithLcm k (k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) + d) := by
  classical
  let P := k.factorial.primeFactors
  let q (p : P) : ℕ := (p : ℕ) ^ k.factorial.factorization p
  have hq (p : P) : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hbound : P.card ≤ k := OMA.R_mo_507228_R3.factorial_primeFactors_card_le k
  let m := k - P.card
  let e : (P ⊕ Fin m) ≃ Fin k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    dsimp [m]
    omega)
  let w : P ⊕ Fin m → ℕ := Sum.elim q x
  have hprod : (∏ p : P, q p) = k.factorial :=
    (Nat.prod_primeFactors_coe_pow_factorization (Nat.factorial_ne_zero k)).symm
  refine ⟨1, Nat.zero_lt_one, fun i => w (e.symm i), ?_, ?_, ?_⟩
  · intro i
    change 0 < w (e.symm i)
    cases e.symm i with
    | inl p => exact hq p
    | inr j => exact hx j
  · rw [e.symm.sum_comp w, Fintype.sum_sum_type]
    change (∑ p : P, q p) + (∑ i, x i) = k + (∑ p ∈ P, (p ^ k.factorial.factorization p - 1)) + d
    have hsum : (∑ p : P, q p) = P.card + ∑ p : P, (q p - 1) := by
      calc
        _ = ∑ p : P, (1 + (q p - 1)) := Finset.sum_congr rfl fun p _ => by
          have := hq p
          omega
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hsum, hs, ← Finset.sum_coe_sort P (fun p : ℕ => p ^ k.factorial.factorization p - 1)]
    change P.card + (∑ p : P, (q p - 1)) + (k - P.card + d) =
      k + (∑ p : P, (q p - 1)) + d
    omega
  · rw [OMA.R_mo_507228_R3.factorial_run_one]
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      cases e.symm i with
      | inl p =>
        exact (Finset.dvd_prod_of_mem q (Finset.mem_univ p)).trans (dvd_of_eq hprod)
      | inr j => exact hd j
    · have hP : Finset.univ.lcm q = k.factorial := by
        rw [Finset.lcm_eq_prod, hprod]
        exact fun _ _ _ _ h => Nat.pairwise_coprime_pow_primeFactors_factorization h
      apply (dvd_of_eq hP.symm).trans
      apply Finset.lcm_dvd
      intro p _
      have h := Finset.dvd_lcm (f := fun i => w (e.symm i)) (Finset.mem_univ (e (Sum.inl p)))
      rw [e.symm_apply_apply] at h
      exact h

end LCM66
namespace LCM66

/-- An excess over the all-ones sum, using divisors of the factorial. -/
def Fill (k m d : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, x i ∣ k.factorial) ∧ (∑ i, x i) = m + d

theorem Fill.up {k m d l : ℕ} (h : Fill k m d) (hkl : k ≤ l) : Fill l m d := by
  obtain ⟨x,hx,hd,hs⟩ := h
  exact ⟨x,hx,fun i => (hd i).trans (Nat.factorial_dvd_factorial hkl),hs⟩

theorem Fill.add {k m d a : ℕ} (h : Fill k m d) (ha : a + 1 ∣ k.factorial) :
    Fill k (m + 1) (d + a) := by
  obtain ⟨x,hx,hd,hs⟩ := h
  refine ⟨Fin.cons (a+1) x, ?_, ?_, ?_⟩
  · intro i
    exact Fin.cases (Nat.succ_pos a) hx i
  · intro i
    exact Fin.cases ha hd i
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]
    omega

theorem Fill.pad {k m d t : ℕ} (h : Fill k m d) (ht : m ≤ t) : Fill k t d := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih.add (a := 0) (one_dvd _)

/-- At most one new prime can occur in the next two positions. -/
private theorem pairBound (k : ℕ) (hk : 2 ≤ k) :
    (k + 2).factorial.primeFactors.card ≤ k.factorial.primeFactors.card + 1 := by
  let a := k + 1 + k % 2
  have sub : (k + 2).factorial.primeFactors ⊆ insert a k.factorial.primeFactors := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    apply Finset.mem_insert.mpr
    by_cases hpk : p ≤ k
    · exact Or.inr (h.mem_primeFactors (h.dvd_factorial.mpr hpk) (Nat.factorial_ne_zero k))
    · left
      have := h.dvd_factorial.mp hd
      have := h.eq_two_or_odd
      dsimp [a]
      omega
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- Four more factors leave at least two more slots free. -/
theorem slots4 (k : ℕ) (hk : 5 ≤ k) :
    k - k.factorial.primeFactors.card + 2 ≤ k + 4 - (k + 4).factorial.primeFactors.card := by
  have hsub : k.factorial.primeFactors ⊆ Finset.Icc 1 k := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨h.pos, h.dvd_factorial.mp hd⟩
  have hk' : k.factorial.primeFactors.card ≤ k := by
    simpa using Finset.card_le_card hsub
  have h1 := pairBound k (by omega)
  have h2 := pairBound (k + 2) (by omega)
  change (k + 4).factorial.primeFactors.card ≤ (k + 2).factorial.primeFactors.card + 1 at h2
  omega

theorem factor4 (k : ℕ) : 24 * k.factorial ∣ (k + 4).factorial := by
  rw [Nat.add_comm k 4]
  exact Nat.factorial_mul_factorial_dvd_factorial_add 4 k

theorem gap (k : ℕ) (hk : 5 ≤ k) :
    23 * (k - k.factorial.primeFactors.card) ≤ 2 ^ k + 23 := by
  have hs : ({2, 3, 5} : Finset ℕ) ⊆ k.factorial.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have h : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide
    exact h.mem_primeFactors (h.dvd_factorial.mpr (by omega)) (Nat.factorial_ne_zero k)
  have hc := Finset.card_le_card hs
  have hc3 : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hbound (n : ℕ) (hn : 5 ≤ n) : 23 * (n - 3) ≤ 2 ^ n + 23 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have := hbound k hk
  omega

/-- The short intervals starting at 0, 5, 11, 14, 19, 23 and 29 cover 0 to 32. -/
theorem digits (d : ℕ) (hd : d ≤ 32) :
    ∃ a b : ℕ, a+1 ∣ 120 ∧ b+1 ∣ 120 ∧ a+b = d := by
  have put (a : ℕ) (ha : a+1 ∣ 120) (lo : a ≤ d) (hi : d ≤ a+5) :
      ∃ a b : ℕ, a+1 ∣ 120 ∧ b+1 ∣ 120 ∧ a+b = d := by
    have h : ∀ j : Fin 6, j.val+1 ∣ 120 := by decide
    exact ⟨a, d-a, ha, h ⟨d-a, by omega⟩, by omega⟩
  by_cases h : d ≤ 5
  · exact put 0 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 10
  · exact put 5 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 16
  · exact put 11 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 19
  · exact put 14 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 24
  · exact put 19 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 28
  · exact put 23 (by decide) (by omega) (by omega)
  exact put 29 (by decide) (by omega) (by omega)

theorem Fill.two {k m d r : ℕ} (h : Fill k m d) (hk : 5 ≤ k) (hr : r ≤ 32) :
    Fill k (m + 2) (d + r) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := digits r hr
  have h120 : 120 ∣ k.factorial := Nat.factorial_dvd_factorial hk
  rw [← Nat.add_assoc]
  exact (h.add (a := a) (ha.trans h120)).add (a := b) (hb.trans h120)

theorem tiny {k d : ℕ} (hk : 5 ≤ k) (hd : d ≤ 32) : Fill k 2 d := by
  have h : Fill k 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  simpa only [zero_add] using h.two hk hd

theorem medium {k d : ℕ} (hk : 6 ≤ k) (hd : d ≤ 151) : Fill k 3 d := by
  have step (a : ℕ) (ha : a+1 ∣ 720) (lo : a ≤ d) (hi : d ≤ a + 32) : Fill k 3 d := by
    have ht : Fill 6 2 (d - a) := tiny (by decide) (by omega)
    simpa only [Nat.sub_add_cancel lo] using (ht.add (a := a) ha).up hk
  by_cases h : d ≤ 32
  · exact step 0 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 61
  · exact step 29 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 91
  · exact step 59 (by decide) (by omega) (by omega)
  by_cases h : d ≤ 121
  · exact step 89 (by decide) (by omega) (by omega)
  exact step 119 (by decide) (by omega) (by omega)

theorem eight {d : ℕ} (hd : d ≤ 256) : Fill 8 4 d := by
  by_cases h : d ≤ 151
  · exact (medium (k := 8) (by decide) h).pad (by decide)
  have ht : Fill 8 3 (d - 119) := medium (by decide) (by omega)
  simpa only [Nat.sub_add_cancel (show 119 ≤ d by omega)] using
    ht.add (a := 119) (by decide)

theorem Fill.scale {k m d : ℕ} (h : Fill k m d) :
    Fill (k + 4) m (23*m + 24*d) := by
  obtain ⟨x,hx,hd,hs⟩ := h
  refine ⟨fun i => 24 * x i, fun i => Nat.mul_pos (by decide) (hx i),
    fun i => (Nat.mul_dvd_mul_left 24 (hd i)).trans (factor4 k), ?_⟩
  rw [← Finset.mul_sum, hs]
  omega

theorem extend (k : ℕ) (hk : 5 ≤ k)
    (ih : ∀ d : ℕ, d ≤ 2^k → Fill k (k - k.factorial.primeFactors.card) d)
    (d : ℕ) (hd : d ≤ 2^(k+4)) :
    Fill (k+4) (k+4 - (k+4).factorial.primeFactors.card) d := by
  let m := k - k.factorial.primeFactors.card
  apply Fill.pad _ (slots4 k hk)
  by_cases h : d < 23*m
  · have hg : 23*m ≤ 2^k + 23 := gap k hk
    let t := min d (2^k)
    have ht : t ≤ d := min_le_left _ _
    have hr : d - t ≤ 32 := by dsimp [t]; omega
    simpa only [Nat.add_sub_of_le ht] using
      ((ih t (min_le_right _ _)).up (show k ≤ k+4 by omega)).two (by omega) hr
  · rw [pow_add, show (2:ℕ)^4 = 16 by decide] at hd
    let q := (d - 23*m) / 24
    let r := (d - 23*m) % 24
    have hq : q ≤ 2^k := by dsimp [q]; omega
    have hr : r ≤ 32 := by dsimp [r]; omega
    have he : 23*m + 24*q + r = d := by dsimp [q,r]; omega
    have x : Fill (k+4) (m+2) (23*m+24*q+r) := (ih q hq).scale.two (by omega) hr
    rw [he] at x
    exact x

theorem spanAll (k : ℕ) (hk : 5 ≤ k) :
    ∀ d : ℕ, d ≤ 2^k → Fill k (k - k.factorial.primeFactors.card) d := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 9 ≤ k
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
      exact extend j (by omega) (ih j (by omega) (by omega))
    intro d hd
    have h0 (n : ℕ) (hn : 2 ≤ n) :
        n.factorial.primeFactors.card ≤ n - 1 := by
      have hs : n.factorial.primeFactors ⊆ Finset.Icc 2 n := by
        intro p hp
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_Icc.mpr ⟨hp.two_le, hp.dvd_factorial.mp hd⟩
      have hc := Finset.card_le_card hs
      rw [Nat.card_Icc] at hc
      omega
    have e2 := h0 2 (by decide)
    have e3 := h0 3 (by decide)
    have h2 := pairBound 2 (by decide)
    have h3 := pairBound 3 (by decide)
    have h4 := pairBound 4 (by decide)
    have h5 := pairBound 5 (by decide)
    have h6 := pairBound 6 (by decide)
    change (Nat.factorial 4).primeFactors.card ≤ _ at h2
    change (Nat.factorial 5).primeFactors.card ≤ _ at h3
    change (Nat.factorial 6).primeFactors.card ≤ _ at h4
    change (Nat.factorial 7).primeFactors.card ≤ _ at h5
    change (Nat.factorial 8).primeFactors.card ≤ _ at h6
    rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl | rfl | rfl | rfl
    · exact (tiny (k := 5) (by decide) hd).pad (by omega)
    · exact (medium (k := 6) (by decide) (d := d) (hd.trans (by decide))).pad (by omega)
    · exact (medium (k := 7) (by decide) (d := d) (hd.trans (by decide))).pad (by omega)
    · exact (eight hd).pad (by omega)

end LCM66

open LCM66

theorem OMA.solution : OMA.R_mo_507228_R3_H1_R1.H1 := by
  intro k n hk hlo hhi
  let t := k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)
  change t ≤ n at hlo
  obtain ⟨x,hx,hd,hs⟩ := spanAll k hk (n - t) (by omega)
  have h := fillSlots k (n - t) x hx hd hs
  change OMA.S_mo_507228.sumWithLcm k (t + (n - t)) at h
  rwa [Nat.add_sub_of_le hlo] at h
