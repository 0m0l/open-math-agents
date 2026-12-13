import OMAStatements.S_oeis_a123723
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Primality of the quotients by four in A123723

Translation by 2q and reflection show that all squares modulo 4q are
represented by 0,1,...,q. If q=uv is composite, the two representatives
u+v and |u-v| have the same square. This collision proves the
necessary primality condition requested by the conjecture.

Source: https://oeis.org/A123723. Original proof: @Solitude1312, PR #26936.
Previous proof revision: @colorcatalyst (ffdffe4de19a2fa39fad63c1211652996e8dab7f).
-/

open OMA.S_oeis_a123723

namespace OMA.A123723

lemma shf (q k : ℕ) : (k + 2 * q) ^ 2 ≡ k ^ 2 [MOD 4 * q] := by
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-((k : ℤ) + q), ?_⟩
  push_cast
  ring

lemma mir (q k : ℕ) (hk : k ≤ 2 * q) :
    (2 * q - k) ^ 2 ≡ k ^ 2 [MOD 4 * q] := by
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(k : ℤ) - q, ?_⟩
  push_cast [hk]
  ring

lemma fld (q : ℕ) (hq : 0 < q) :
    squares (4 * q) = (Finset.range (q + 1)).image (fun k => k ^ 2 % (4 * q)) := by
  have small (j : ℕ) (hj : j < 2 * q) : ∃ t ≤ q, t ^ 2 ≡ j ^ 2 [MOD 4 * q] := by
    by_cases h : j ≤ q
    · exact ⟨j, h, Nat.ModEq.rfl⟩
    · exact ⟨2 * q - j, by omega, mir q j hj.le⟩
  ext s
  unfold squares
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < 2 * q
    · obtain ⟨t, ht, he⟩ := small k h
      exact ⟨t, by omega, he⟩
    · let j := k - 2 * q
      have hj : j < 2 * q := by dsimp [j]; omega
      have hk' : k = j + 2 * q := by dsimp [j]; omega
      obtain ⟨t, ht, he⟩ := small j hj
      exact ⟨t, by omega, hk' ▸ he.trans (shf q j).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩

lemma col (u v : ℕ) (hv : 2 ≤ v) (hvu : v ≤ u) :
    ¬ Set.InjOn (fun k : ℕ => k ^ 2 % (4 * (u * v))) (Finset.range (u * v + 1)) := by
  intro hinj
  have hu := Nat.mul_le_mul_left u hv
  have hsum : u + v ≤ u * v := by omega
  have hmod : (u - v) ^ 2 ≡ (u + v) ^ 2 [MOD 4 * (u * v)] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨1, ?_⟩
    push_cast [hvu]
    ring
  have he := hinj (x₁ := u - v) (x₂ := u + v)
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hmod
  omega

lemma pfc {q : ℕ} (hq : 2 ≤ q)
    (hcount : (squares (4 * q)).card = q + 1) : q.Prime := by
  rw [fld q (by omega)] at hcount
  have hi := Finset.card_image_iff.mp (hcount.trans (Finset.card_range (q + 1)).symm)
  by_contra hn
  obtain ⟨u, v, hu, hv, he⟩ := (Nat.not_prime_iff_exists_mul_eq hq).mp hn
  have hu2 : 2 ≤ u := by
    by_contra! h
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp_all
  have hv2 : 2 ≤ v := by
    by_contra! h
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> simp_all
  rcases le_total v u with huv | hvu
  · exact col u v hv2 huv (he ▸ hi)
  · have he' : v * u = q := (Nat.mul_comm v u).trans he
    exact col v u hu2 hvu (he' ▸ hi)

lemma conjecture (m : ℕ) (hm : qualifies m) (hi : 4 ≤ preceding m) (hd : 4 ∣ m) :
    (m / 4).Prime := by
  have hr : preceding m ≤ m - 1 := by
    classical
    unfold preceding
    simpa using (Finset.card_filter_le (Finset.Ico 1 m) qualifies)
  obtain ⟨q, he⟩ := hd
  have hq : 1 < q := by omega
  have hc := hm.2
  rw [he, show (4 * q + 4) / 4 = q + 1 by omega] at hc
  rw [he, Nat.mul_div_cancel_left _ (by decide)]
  exact pfc hq hc

end OMA.A123723

theorem OMA.solution : type_of% @OMA.S_oeis_a123723.main :=
  OMA.A123723.conjecture
