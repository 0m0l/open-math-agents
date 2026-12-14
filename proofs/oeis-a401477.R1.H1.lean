import OMAReductions.R_oeis_a401477_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open Finset
open scoped Pointwise

/-- The nonzero fifth-power fibers have at most five elements. Four applications
of Cauchy–Davenport then fill the field with sums of five fifth powers. -/
private theorem five_fifths {p : ℕ} (hp : p.Prime) (z : ZMod p) :
    ∃ a b c d e : ZMod p, a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 = z := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  let A : Finset (ZMod p) := univ.image (fun x : ZMod p => x ^ 5)
  have hz : (0 : ZMod p) ∈ A := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hn : A.Nonempty := ⟨0, hz⟩
  have hsize : p - 1 ≤ 5 * (A.card - 1) := by
    have h := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ZMod p => x ^ 5) (s := univ.erase 0) (t := A.erase 0)
      (fun x hx => mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hx).1,
        mem_image_of_mem _ (mem_univ _)⟩) 5 (by
        intro y _
        calc
          _ ≤ (Polynomial.nthRoots 5 y).toFinset.card := by
            apply card_le_card
            intro x hx
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide)).mpr
              (mem_filter.mp hx).2)
          _ ≤ _ := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 5 y))
    simpa only [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      card_erase_of_mem hz] using h
  have h₂ := ZMod.cauchy_davenport hp hn hn
  have h₃ := ZMod.cauchy_davenport hp (hn.add hn) hn
  have h₄ := ZMod.cauchy_davenport hp ((hn.add hn).add hn) hn
  have h₅ := ZMod.cauchy_davenport hp (((hn.add hn).add hn).add hn) hn
  have full : A + A + A + A + A = univ := by
    apply eq_univ_of_card
    have hu := card_le_univ (A + A + A + A + A)
    rw [ZMod.card] at hu ⊢
    have := hn.card_pos
    omega
  have hmem : z ∈ A + A + A + A + A := full ▸ mem_univ z
  obtain ⟨v₄, hv₄, e, he, rfl⟩ := mem_add.mp hmem
  obtain ⟨v₃, hv₃, d, hd, rfl⟩ := mem_add.mp hv₄
  obtain ⟨v₂, hv₂, c, hc, rfl⟩ := mem_add.mp hv₃
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hv₂
  obtain ⟨a, _, rfl⟩ := mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := mem_image.mp hb
  obtain ⟨c, _, rfl⟩ := mem_image.mp hc
  obtain ⟨d, _, rfl⟩ := mem_image.mp hd
  obtain ⟨e, _, rfl⟩ := mem_image.mp he
  exact ⟨a, b, c, d, e, rfl⟩

/-- Lift a power with initial root 1, correcting one base-p digit at a time. -/
private theorem lift_power {p d : ℕ} (hp : p.Prime) (hd : (d : ZMod p) ≠ 0)
    (y : ℤ) (hy : (y : ZMod p) = 1) (k : ℕ) :
    ∃ x : ℕ, (x : ZMod (p ^ k)) ^ d = (y : ZMod (p ^ k)) := by
  let : Fact p.Prime := ⟨hp⟩
  have lift : ∀ j : ℕ, ∃ x : ℤ, (x : ZMod p) = 1 ∧
      (p : ℤ) ^ (j + 1) ∣ y - x ^ d := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simpa only [zero_add, pow_one, one_pow] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 1) p).mp (by simp [hy])
    | succ j ih =>
      obtain ⟨x, hx, e, he⟩ := ih
      let q := (p : ℤ) ^ (j + 1)
      let u : ℤ := ((e : ZMod p) / (d : ZMod p)).val
      have hu : (u : ZMod p) = (e : ZMod p) / (d : ZMod p) := by simp [u]
      have hq : (q : ZMod p) = 0 := by simp [q]
      have hc : (p : ℤ) ∣ e - x ^ (d - 1) * u * d :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
          push_cast
          rw [hx, hu]
          simp [hd])
      obtain ⟨v, hv⟩ := hc
      obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub (q * u) x d
      refine ⟨x + q * u, by push_cast; simp [hx, hq], v - (p : ℤ) ^ j * u ^ 2 * w, ?_⟩
      change y - (x + q * u) ^ d = q * p * (v - (p : ℤ) ^ j * u ^ 2 * w)
      change y - x ^ d = q * e at he
      have hqp : (p : ℤ) ^ j * p = q := (pow_succ _ _).symm
      linear_combination he - hw + q * hv + q * u ^ 2 * w * hqp
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨x, _, hx⟩ := lift k
  have hk : (p : ℤ) ^ k ∣ y - x ^ d :=
    (pow_dvd_pow (p : ℤ) (Nat.le_succ k)).trans hx
  refine ⟨(x : ZMod (p ^ k)).val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (x ^ d) y (p ^ k)).mpr (by
    simpa only [Nat.cast_pow] using hk)
  simpa only [Int.cast_pow] using h

theorem OMA.solution : OMA.R_oeis_a401477_R1.H1 := by
  intro n p hp k
  by_cases hsmall : p = 2 ∨ p = 3
  · -- For 2 and 3 the fifth power fixes every residue. Lift the first summand.
    have h₅ : ∀ t : ZMod p, t ^ 5 = t := by
      rcases hsmall with rfl | rfl <;> decide
    have hu : ((5 : ℕ) : ZMod p) ≠ 0 := by
      rcases hsmall with rfl | rfl <;> decide
    let : NeZero p := ⟨hp.ne_zero⟩
    let b := ((n : ZMod p) - 1).val
    have hb : (b : ZMod p) ^ 5 = (n : ZMod p) - 1 := by
      rw [h₅, ZMod.natCast_zmod_val]
    have hy : (((n : ℤ) - (b : ℤ) ^ 5 : ℤ) : ZMod p) = 1 := by
      push_cast
      rw [hb]
      ring
    obtain ⟨a, ha⟩ := lift_power hp hu _ hy k
    refine ⟨a, b, 0, 0, 0, 0, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simp only [zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      add_zero, Nat.cast_add, Nat.cast_pow]
    push_cast at ha
    rw [ha]
    ring
  · -- All other primes allow lifting the sixth power from 1.
    have hu : ((6 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdiv : p ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 p).mp hz
      rcases hp.dvd_mul.mp hdiv with h | h
      · exact hsmall (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      · exact hsmall (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    obtain ⟨a, b, c, d, e, h⟩ := five_fifths hp ((n : ZMod p) - 1)
    let : NeZero p := ⟨hp.ne_zero⟩
    let s := a.val ^ 5 + b.val ^ 5 + c.val ^ 5 + d.val ^ 5 + e.val ^ 5
    have hs : (s : ZMod p) = (n : ZMod p) - 1 := by simpa [s] using h
    have hy : (((n : ℤ) - s : ℤ) : ZMod p) = 1 := by
      push_cast
      rw [hs]
      ring
    obtain ⟨f, hf⟩ := lift_power hp hu _ hy k
    refine ⟨a.val, b.val, c.val, d.val, e.val, f, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    change ((s + f ^ 6 : ℕ) : ZMod (p ^ k)) = _
    push_cast at hf ⊢
    rw [hf]
    ring
