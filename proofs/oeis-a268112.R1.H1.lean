import OMAReductions.R_oeis_a268112_R1

/-!
# Proof of `oeis-a268112.R1.H1`

For any prime `p` and `k : ℕ`, if `(p : ℤ) ∣ (H k).num` then `(p : ℤ) ∣ (H (k / p)).num`.

Splitting `H k = ∑_{i=1}^k 1/i` into multiples of `p` and non-multiples of `p` yields
`H k = (1 / p) * H (k / p) + q`, where `q` is a sum of unit fractions `1 / i` with `¬ p ∣ i`,
so `¬ p ∣ q.den`. Clearing denominators in `ℤ` shows `(p : ℤ) ∣ (H k).den * q.den * (H (k / p)).num`.
Since `(H k).reduced` and `(p : ℤ) ∣ (H k).num` imply `¬ p ∣ (H k).den`, primality of `p` gives
`(p : ℤ) ∣ (H (k / p)).num`.
-/

namespace OMA.Proof_oeis_a268112_R1_H1

open OMA.S_oeis_a268112

private lemma not_dvd_den_add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := by
  intro hd
  have hmul : p ∣ a.den * b.den := dvd_trans hd (Rat.add_den_dvd a b)
  rcases hp.dvd_mul.mp hmul with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma not_dvd_den_inv_nat {p i : ℕ} (hi : 1 ≤ i) (hnd : ¬ p ∣ i) :
    ¬ p ∣ ((1 : ℚ) / (i : ℚ)).den := by
  let r : ℚ := ⟨1, i, by omega, Nat.coprime_one_left i⟩
  have hr : r = (1 : ℚ) / (i : ℚ) := by
    rw [← Rat.num_div_den r]
    rfl
  rw [← hr]
  exact hnd

private lemma not_dvd_den_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i ∧ ¬ p ∣ i) :
    ¬ p ∣ (∑ i ∈ s, (1 : ℚ) / (i : ℚ)).den := by
  classical
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [hp.not_dvd_one]
  · intro a t hat ih hs
    rw [Finset.sum_insert hat]
    have ha := hs a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 1 ≤ i ∧ ¬ p ∣ i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    exact not_dvd_den_add hp (not_dvd_den_inv_nat ha.1 ha.2) (ih ht)

end OMA.Proof_oeis_a268112_R1_H1

open OMA.S_oeis_a268112 OMA.Proof_oeis_a268112_R1_H1

theorem OMA.solution : OMA.R_oeis_a268112_R1.H1 := by
  classical
  intro p k hp hdvd
  let sDiv : Finset ℕ := (Finset.Icc 1 k).filter (fun i => p ∣ i)
  let sNdiv : Finset ℕ := (Finset.Icc 1 k).filter (fun i => ¬ p ∣ i)
  have hsplit : H k = (∑ i ∈ sDiv, (1 : ℚ) / i) + (∑ i ∈ sNdiv, (1 : ℚ) / i) := by
    unfold H
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun i => p ∣ i) _).symm
  have hdiv_eq : (∑ i ∈ sDiv, (1 : ℚ) / i) = ((1 : ℚ) / p) * H (k / p) := by
    unfold H
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p m⟩
      · exact Nat.le_mul_of_pos_left m hp.pos |>.trans' hm1
      · calc p * m ≤ p * (k / p) := Nat.mul_le_mul_left p hmk
          _ ≤ k := Nat.mul_div_le k p
    · intro m₁ _ m₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_left hp.pos hEq
    · intro i hi
      obtain ⟨hIcc, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1, hk⟩ := Finset.mem_Icc.mp hIcc
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at h1
      have hmk : m ≤ k / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmk⟩, rfl⟩
    · intro m _
      push_cast
      ring
  set q : ℚ := ∑ i ∈ sNdiv, (1 : ℚ) / i
  have hq_den : ¬ p ∣ q.den := not_dvd_den_sum hp sNdiv fun i hi => by
    obtain ⟨hIcc, hnd⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Icc.mp hIcc).1, hnd⟩
  have hEqQ : H k = ((1 : ℚ) / p) * H (k / p) + q := by
    rw [hsplit, hdiv_eq]
  -- Clear denominators into ℤ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd1 : ((H k).den : ℚ) ≠ 0 := by exact_mod_cast (H k).den_nz
  have hd2 : ((H (k / p)).den : ℚ) ≠ 0 := by exact_mod_cast (H (k / p)).den_nz
  have hd3 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hZ_in_Q :
      ((H k).num * (p : ℤ) * ((H (k / p)).den : ℤ) * (q.den : ℤ) : ℚ) =
        (((H k).den : ℤ) * (q.den : ℤ) * (H (k / p)).num +
          ((H k).den : ℤ) * (p : ℤ) * ((H (k / p)).den : ℤ) * q.num : ℚ) := by
    have h1 := congrArg (fun x : ℚ => x * ((H k).den : ℚ) * (p : ℚ) * ((H (k / p)).den : ℚ) * (q.den : ℚ)) hEqQ
    have hr1 : H k = ((H k).num : ℚ) / ((H k).den : ℚ) := (Rat.num_div_den (H k)).symm
    have hr2 : H (k / p) = ((H (k / p)).num : ℚ) / ((H (k / p)).den : ℚ) :=
      (Rat.num_div_den (H (k / p))).symm
    have hr3 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hr1, hr2, hr3] at h1
    push_cast
    field_simp [hp0, hd1, hd2, hd3] at h1
    linarith
  have hZ :
      (H k).num * (p : ℤ) * ((H (k / p)).den : ℤ) * (q.den : ℤ) =
        ((H k).den : ℤ) * (q.den : ℤ) * (H (k / p)).num +
          ((H k).den : ℤ) * (p : ℤ) * ((H (k / p)).den : ℤ) * q.num := by
    exact_mod_cast hZ_in_Q
  have hdvd_prod : (p : ℤ) ∣ ((H k).den : ℤ) * (q.den : ℤ) * (H (k / p)).num := by
    have h_lhs : (p : ℤ) ∣ (H k).num * (p : ℤ) * ((H (k / p)).den : ℤ) * (q.den : ℤ) :=
      ⟨(H k).num * ((H (k / p)).den : ℤ) * (q.den : ℤ), by ring⟩
    have h_t2 : (p : ℤ) ∣ ((H k).den : ℤ) * (p : ℤ) * ((H (k / p)).den : ℤ) * q.num :=
      ⟨((H k).den : ℤ) * ((H (k / p)).den : ℤ) * q.num, by ring⟩
    have h_eq : ((H k).den : ℤ) * (q.den : ℤ) * (H (k / p)).num =
        (H k).num * (p : ℤ) * ((H (k / p)).den : ℤ) * (q.den : ℤ) -
          ((H k).den : ℤ) * (p : ℤ) * ((H (k / p)).den : ℤ) * q.num := by linarith
    rw [h_eq]
    exact dvd_sub h_lhs h_t2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd_hk : ¬ (p : ℤ) ∣ ((H k).den : ℤ) := by
    intro h
    have hnat : p ∣ (H k).den := Int.natCast_dvd_natCast.mp h
    have hnum_nat : p ∣ (H k).num.natAbs := Int.natCast_dvd.mp hdvd
    have hcop := (H k).reduced
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hnum_nat hnat)
  have hnd_q : ¬ (p : ℤ) ∣ (q.den : ℤ) := fun h => hq_den (Int.natCast_dvd_natCast.mp h)
  rcases hpZ.dvd_or_dvd hdvd_prod with h12 | h3
  · rcases hpZ.dvd_or_dvd h12 with h1 | h2
    · exact False.elim (hnd_hk h1)
    · exact False.elim (hnd_q h2)
  · exact h3
