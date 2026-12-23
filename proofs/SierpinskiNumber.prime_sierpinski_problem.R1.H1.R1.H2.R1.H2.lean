import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1

namespace ModCertificates

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem S {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    (((fun y => y * y % m)^[t] x : ℕ) : ZMod d) = (x : ZMod d) ^ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', cast_mod hd, Nat.cast_mul, ih, ← sq, ← pow_mul, ← pow_succ]

abbrev C (k t : ℕ) : Prop :=
  let m := k * 2 ^ (t + 1) + 1
  t < 8192 ∧ k < 2 ^ (t + 1) ∧ m % 2 = 1 ∧ 1 < m ∧ (fun x => x * x % m)^[t] (3 ^ k % m) + 1 = m

theorem P {k t : ℕ} (H : C k t) : ∃ n ≤ 8192, (k * 2 ^ n + 1).Prime := by
  obtain ⟨b, h, o, l, c⟩ := H
  refine ⟨t + 1, b, ?_⟩
  set m := k * 2 ^ (t + 1) + 1 with e
  by_contra hn
  have hd := Nat.minFac_dvd m
  have : Fact m.minFac.Prime := ⟨Nat.minFac_prime l.ne'⟩
  have : Fact (2 < m.minFac) := ⟨this.1.two_le.lt_of_ne fun h => by rw [← h] at hd; omega⟩
  have x : ((3 : ZMod m.minFac) ^ k) ^ 2 ^ t = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod m.minFac) c
    push_cast [S hd, cast_mod hd, (ZMod.natCast_eq_zero_iff _ _).2 hd] at this
    linear_combination this
  have ho : orderOf ((3 : ZMod m.minFac) ^ k) = 2 ^ (t + 1) :=
    orderOf_eq_prime_pow (by rw [x]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, x, neg_one_sq])
  have := ho ▸ orderOf_le_card_univ (x := (3 : ZMod m.minFac) ^ k)
  rw [ZMod.card] at this
  nlinarith [Nat.minFac_sq_le_self (by omega) hn, Nat.one_lt_two_pow' t]

def E (k : ℕ) : ℕ :=
  ([345720, 255126, 50556, 108808, 221108, 240666, 26379, 25733, 8411, 226275, 517429, 117487, 144813,
    169888, 194522, 333441, 175535, 269969, 283122, 118445, 74, 298943, 410879, 70389, 388887, 3673,
    520672, 24227, 589994, 25001, 211543, 330756].filter (· % 151 == k % 151)).sum / 151 + 4103

end ModCertificates

theorem OMA.solution : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1.H2 :=
  fun k hk => ModCertificates.P
    ((by decide +kernel : ∀ k ∈ _, ModCertificates.C k (ModCertificates.E k)) k hk)
