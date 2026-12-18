import OMAStatements.S_oeis_a400194

open OMA.S_oeis_a400194 Finset

-- The divisor-chain argument is from xor2k's original proof.
private theorem chain {n a b : ℕ} (hn : n ≠ 0) (h : IsDense n a b)
    (k d : ℕ) (hd : 2 ^ k * d ∣ n) :
    2 ^ k * d ∈ terms n a b ↔ d ∈ terms n a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hd ⊢
    have hm := dvd_trans (dvd_mul_left (2 ^ k * d) 2) hd
    rw [← ih hm]
    simp only [terms, mem_filter, Nat.mem_divisors, hd, hm, true_and]
    have h₁ := h.2.2.2.2.1 (2 ^ k * d) (Nat.mem_divisors.mpr ⟨hm, hn⟩)
    have h₂ := h.2.2.2.2.2 (2 * (2 ^ k * d)) (Nat.mem_divisors.mpr ⟨hd, hn⟩)
    omega

private theorem valuation {k d : ℕ} (hd : Odd d) : padicValNat 2 (2 ^ k * d) = k := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd2 : ¬ 2 ∣ d := by simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hd)
  rw [padicValNat.mul (by positivity) hd0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hd2, add_zero]

private theorem card_chain {n a b : ℕ} (hn : n ≠ 0) (h : IsDense n a b) :
    (terms n a b).card = (padicValNat 2 n + 1) * ((terms n a b).filter Odd).card := by
  let S := range (padicValNat 2 n + 1) ×ˢ (terms n a b).filter Odd
  let f (p : ℕ × ℕ) := 2 ^ p.1 * p.2
  have hdvd {d : ℕ} (hd : d ∈ terms n a b) : d ∣ n :=
    Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have eq : terms n a b = S.image f := by
    ext t
    simp only [S, f, mem_image, Prod.exists, mem_product, mem_range, mem_filter]
    constructor
    · intro ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hn (zero_dvd_iff.mp (hdvd ht))
      obtain ⟨k, d, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht0
      exact ⟨k, d, ⟨Nat.lt_succ_of_le ((padicValNat_dvd_iff_le hn).mp
        (dvd_trans (dvd_mul_right (2 ^ k) d) (hdvd ht))), (chain hn h k d (hdvd ht)).mp ht, ho⟩, rfl⟩
    · rintro ⟨k, d, ⟨hk, hd, ho⟩, rfl⟩
      have hp := (padicValNat_dvd_iff_le hn).mpr (Nat.le_of_lt_succ hk)
      exact (chain hn h k d ((Nat.coprime_two_left.mpr ho).pow_left k |>.mul_dvd_of_dvd_of_dvd hp
        (hdvd hd))).mpr hd
  have inj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    rintro ⟨k, d⟩ hp ⟨l, e⟩ hq he
    have odd_mem {p : ℕ × ℕ} (hp : p ∈ S) : Odd p.2 :=
      (mem_filter.mp (mem_product.mp hp).2).2
    have hk := congrArg (padicValNat 2) he
    change padicValNat 2 (2 ^ k * d) = padicValNat 2 (2 ^ l * e) at hk
    rw [valuation (odd_mem hp), valuation (odd_mem hq)] at hk
    subst l
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  calc
    (terms n a b).card = (S.image f).card := congrArg Finset.card eq
    _ = _ := by rw [card_image_of_injOn inj]; simp [S]

theorem OMA.solution : type_of% @OMA.S_oeis_a400194.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hv : a001511 n = padicValNat 2 n + 1 := by
    simp [a001511, padicValNat.mul two_ne_zero hn0, Nat.add_comm]
  rw [hv]
  unfold OMA.S_oeis_a400194.a a400195
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder
    (g := fun x : ℕ => (padicValNat 2 n + 1) * x)
    (fun _ _ h => Nat.mul_le_mul_left _ h) (Nat.mul_zero _)]
  exact Finset.sup_congr rfl (fun p hp => card_chain hn0 (mem_filter.mp hp).2)
