import OMAStatements.S_oeis_a337868
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A337868Proof
open OMA.S_oeis_a337868 Finset

/-- The residues coprime to `n`. -/
def U (n : ℕ) : Finset ℕ := (range n).filter (fun x => n.Coprime x)

lemma card_U (n : ℕ) : (U n).card = n.totient := (Nat.totient_eq_card_coprime n).symm

lemma zero_notMem_U (n : ℕ) (hn : 2 ≤ n) : 0 ∉ U n := by
  intro h
  have h1 : n.Coprime 0 := (mem_filter.mp h).2
  rw [Nat.coprime_zero_right] at h1
  omega

lemma mem_R (n y : ℕ) : y ∈ R n ↔ ∃ x r, x < n ∧ 2 ≤ r ∧ r ≤ n ∧ x ^ r % n = y := by
  unfold R
  constructor
  · intro h
    obtain ⟨⟨x, r⟩, hxr, rfl⟩ := mem_image.mp h
    rw [mem_product, mem_range, mem_Icc] at hxr
    exact ⟨x, r, hxr.1, hxr.2.1, hxr.2.2, rfl⟩
  · rintro ⟨x, r, hx, hr1, hr2, rfl⟩
    refine mem_image.mpr ⟨(x, r), ?_, rfl⟩
    rw [mem_product, mem_range, mem_Icc]
    exact ⟨hx, hr1, hr2⟩

lemma sub_R (n : ℕ) (hn : 2 ≤ n) : insert 0 (U n) ⊆ R n := by
  intro y hy
  rw [mem_R]
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨0, 2, by omega, le_refl 2, hn, by simp⟩
  · obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    rw [mem_range] at hy1
    have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    have hlt : n.totient < n := Nat.totient_lt n (by omega)
    refine ⟨y, n.totient + 1, hy1, by omega, by omega, ?_⟩
    have h : y ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hy2.symm
    have h2 : y ^ (n.totient + 1) ≡ 1 * y [MOD n] := by
      rw [pow_succ]
      exact h.mul_right y
    rw [one_mul] at h2
    have h3 : y ^ (n.totient + 1) % n = y % n := h2
    rw [h3, Nat.mod_eq_of_lt hy1]

lemma R_sub (n : ℕ) (hn : 2 ≤ n) (h : ∃ p : ℕ, p.Prime ∧ (n = p ∨ n = p ^ 2)) :
    R n ⊆ insert 0 (U n) := by
  intro y hy
  rw [mem_R] at hy
  obtain ⟨x, r, hx, hr1, hr2, rfl⟩ := hy
  rw [mem_insert]
  by_cases hc : n.Coprime x
  · right
    unfold U
    rw [mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have h1 : n.Coprime (x ^ r) := Nat.Coprime.pow_right r hc
    have h2 : Nat.gcd n (x ^ r % n) = Nat.gcd n (x ^ r) := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact h2.trans h1
  · left
    obtain ⟨p, hp, hnp | rfl⟩ := h
    · rw [← hnp] at hp
      have hpx : n ∣ x := by
        by_contra hnd
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt hpx hx
      subst hx0
      rw [zero_pow (by omega)]
      exact Nat.zero_mod n
    · have hpx : p ∣ x := by
        by_contra hnd
        exact hc (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
      have h2 : p ^ 2 ∣ x ^ r := (pow_dvd_pow_of_dvd hpx 2).trans (pow_dvd_pow x hr1)
      exact Nat.mod_eq_zero_of_dvd h2

lemma extra (n : ℕ) (hn : 2 ≤ n) (h : ¬ ∃ p : ℕ, p.Prime ∧ (n = p ∨ n = p ^ 2)) :
    n.totient + 2 ≤ (R n).card := by
  obtain ⟨p, hp, hpn⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  have hplt : p < n := by
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn
    rcases Nat.lt_or_ge p n with h1 | h1
    · exact h1
    · exact absurd ⟨p, hp, Or.inl (by omega)⟩ h
  have hy0 : p ^ 2 % n ≠ 0 := by
    intro h0
    have hd : n ∣ p ^ 2 := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨m, hm, hnm⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm3 with rfl | rfl | rfl
    · rw [pow_zero] at hnm
      omega
    · rw [pow_one] at hnm
      exact h ⟨p, hp, Or.inl hnm⟩
    · exact h ⟨p, hp, Or.inr hnm⟩
  have hyU : p ^ 2 % n ∉ U n := by
    intro hmem
    have hc : Nat.gcd n (p ^ 2 % n) = 1 := (mem_filter.mp hmem).2
    have hpy : p ∣ p ^ 2 % n := (Nat.dvd_mod_iff hpn).mpr (dvd_pow_self p (by norm_num))
    have hg : p ∣ Nat.gcd n (p ^ 2 % n) := Nat.dvd_gcd hpn hpy
    rw [hc] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  have hsub : insert (p ^ 2 % n) (insert 0 (U n)) ⊆ R n := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [mem_R]
      exact ⟨p, 2, hplt, le_refl 2, hn, rfl⟩
    · exact sub_R n hn hz
  have hnot : p ^ 2 % n ∉ insert 0 (U n) := by
    intro hmem
    rcases mem_insert.mp hmem with h0 | hU
    · exact hy0 h0
    · exact hyU hU
  have hcard : (insert (p ^ 2 % n) (insert 0 (U n))).card = n.totient + 2 := by
    rw [card_insert_of_notMem hnot, card_insert_of_notMem (zero_notMem_U n hn), card_U]
  rw [← hcard]
  exact card_le_card hsub

end A337868Proof

open OMA.S_oeis_a337868 A337868Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a337868.main := by
  intro n hn
  unfold a
  constructor
  · intro h
    by_contra hne
    have h2 := extra n hn hne
    omega
  · intro h
    have e : R n = insert 0 (U n) := Finset.Subset.antisymm (R_sub n hn h) (sub_R n hn)
    rw [e, Finset.card_insert_of_notMem (zero_notMem_U n hn), card_U]
