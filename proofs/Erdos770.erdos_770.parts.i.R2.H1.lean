import OMAReductions.R_Erdos770_erdos_770_parts_i_R2
import Mathlib

/-! Step Erdos770.erdos_770.parts.i.R2.H1: hypothesis H1 of reduction Erdos770.erdos_770.parts.i.R2
Credit: @nunukim
`m < h n` iff `m < 3` or the gcd of `i ^ n - 1` over `2 ≤ i ≤ m` is not `1`; a prime factor `q` of
that gcd exceeds `m` (else `q ∣ q ^ n - 1`), and `q ∣ i ^ n - 1` iff the order of `i` mod `q`
divides `n`. -/

namespace OMA.E770H1

open Erdos770

/-- The gcd in the definition of `h`. -/
def G (n k : ℕ) : ℕ := ((Finset.Icc 2 k).image fun i => (i ^ n - 1)).gcd id

lemma dvd_G (n k q : ℕ) : q ∣ G n k ↔ ∀ i ∈ Finset.Icc 2 k, q ∣ i ^ n - 1 := by
  unfold G
  rw [Finset.dvd_gcd_iff]
  simp only [Finset.mem_image, id, forall_exists_index, and_imp]
  constructor
  · intro h i hi
    exact h _ i hi rfl
  · rintro h _ i hi rfl
    exact h i hi

lemma G_anti (n : ℕ) {k m : ℕ} (hkm : k ≤ m) : G n m ∣ G n k :=
  Finset.gcd_mono (Finset.image_subset_image (Finset.Icc_subset_Icc_right hkm))

lemma lt_h (m n : ℕ) : (m : ℕ∞) < h n ↔ m < 3 ∨ G n m ≠ 1 := by
  have key : (m : ℕ∞) < h n ↔ ∀ x ∈ {m : ℕ∞ | 2 < m ∧
      ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}, (m : ℕ∞) < x := by
    unfold h
    constructor
    · intro hlt x hx
      exact hlt.trans_le (sInf_le hx)
    · intro hall
      by_cases hne : {m : ℕ∞ | 2 < m ∧
          ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}.Nonempty
      · exact hall _ (csInf_mem hne)
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, sInf_empty]
        exact ENat.coe_lt_top m
  rw [key]
  constructor
  · intro hall
    by_contra hcon
    push_neg at hcon
    have hmem : (m : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧
        ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1} := by
      refine ⟨by exact_mod_cast (by omega : 2 < m), ?_⟩
      rw [ENat.toNat_coe]
      exact hcon.2
    exact lt_irrefl _ (hall _ hmem)
  · intro hm x hx
    induction x using ENat.recTopCoe with
    | top => exact ENat.coe_lt_top m
    | coe k =>
      obtain ⟨h2, hg⟩ := hx
      rw [ENat.toNat_coe] at hg
      have h2' : 2 < k := by exact_mod_cast h2
      have : m < k := by
        rcases hm with hm | hm
        · omega
        · by_contra hkm
          have hd := G_anti n (not_lt.1 hkm)
          have hg' : G n k = 1 := hg
          rw [hg'] at hd
          exact hm (Nat.dvd_one.1 hd)
      exact_mod_cast this

lemma L_dvd_iff (m n q : ℕ) (hq : q.Prime) :
    (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n ↔
      ∀ i ∈ Finset.Icc 2 m, q ∣ i ^ n - 1 := by
  rw [Finset.lcm_dvd_iff]
  refine forall₂_congr fun i hi => ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.1 hi).1
  have hpos : 1 ≤ i ^ n := Nat.one_le_pow _ _ (by omega)
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_pow,
    Nat.cast_one, sub_eq_zero]

lemma G_ne_one (m n : ℕ) (hm : 3 ≤ m) :
    G n m ≠ 1 ↔ ∃ q : ℕ, q.Prime ∧ m < q ∧ ∀ i ∈ Finset.Icc 2 m, q ∣ i ^ n - 1 := by
  constructor
  · intro hG
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (m + 1)
      exact ⟨q, hqp, by omega, fun i _ => by simp⟩
    · have hqp := Nat.minFac_prime hG
      have hall := (dvd_G n m _).1 (Nat.minFac_dvd (G n m))
      refine ⟨_, hqp, ?_, hall⟩
      by_contra hle
      have h1 := hall _ (Finset.mem_Icc.2 ⟨hqp.two_le, not_lt.1 hle⟩)
      have h2 : (G n m).minFac ∣ (G n m).minFac ^ n := dvd_pow_self _ hn.ne'
      have hpos : 1 ≤ (G n m).minFac ^ n := Nat.one_le_pow _ _ hqp.pos
      have h3 : (G n m).minFac ∣ 1 := by
        have := Nat.dvd_sub h2 h1
        rwa [Nat.sub_sub_self hpos] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.1 h3)
  · rintro ⟨q, hq, -, hall⟩ hG
    have := (dvd_G n m q).2 hall
    rw [hG] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)

theorem main : ∀ m n : ℕ, (m : ℕ∞) < h n ↔ m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧
    (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n := by
  intro m n
  rw [lt_h]
  by_cases hm : m < 3
  · simp [hm]
  · refine or_congr Iff.rfl ?_
    rw [G_ne_one m n (by omega)]
    exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ =>
      (L_dvd_iff m n q hq).symm

end OMA.E770H1

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R2.H1 := OMA.E770H1.main
