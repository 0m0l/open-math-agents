import OMAStatements.S_oeis_a231329

/- Robert Price's OEIS A231329. Previous accepted proofs by @3e3dev and
@matthewthomasoc. Shortening by @accorneroluca, with Codex. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a231329.main := by
  rintro n ⟨hd, hp⟩
  have ho : Odd n := by
    by_contra h
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    rw [← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    rw [show (19 : ZMod 23) = -4 by decide, (Nat.not_odd_iff_even.mp h).neg_pow,
      ← two_mul] at hd
    exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide)) hd
  by_contra hn
  have h₂ : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at hp
  obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := Nat.exists_dvd_of_not_prime2 h₂ hn
  obtain ⟨oa, ob⟩ := Nat.odd_mul.mp ho
  obtain ⟨c, hc⟩ := oa.nat_add_dvd_pow_add_pow 19 4
  obtain ⟨d, hd⟩ := ob.nat_add_dvd_pow_add_pow (19 ^ a) (4 ^ a)
  rw [← pow_mul, ← pow_mul] at hd
  rw [hd, hc, mul_assoc, Nat.mul_div_cancel_left _ (by decide)] at hp
  have mono : StrictMono fun k : ℕ => (19 : ℕ) ^ k + 4 ^ k :=
    (pow_right_strictMono₀ (by decide)).add (pow_right_strictMono₀ (by decide))
  have lo := mono (show 1 < a by omega)
  have hi := mono hab
  dsimp only at lo hi
  rcases Nat.prime_mul_iff.mp hp with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e, mul_one] at hd
    omega
  · rw [e] at hc
    norm_num at hc lo
    omega
