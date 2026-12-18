import OMAStatements.S_mo_476199
import Mathlib

lemma sq_aux (p : ℕ) (hp : Nat.Coprime p 24) : p ^ 2 ≡ 1 [MOD 24] := by
  have h : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hc : Nat.Coprime (p % 24) 24 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm] at hp
    simpa [Nat.Coprime, Nat.gcd_comm] using hp
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  interval_cases h24 : (p % 24) <;> first | rfl | (exfalso; revert hc; decide)

lemma pow_aux (p x : ℕ) (hp : Nat.Coprime p 24) (hx : Odd x) : p ^ x ≡ p [MOD 24] := by
  obtain ⟨k, rfl⟩ := hx
  have := (sq_aux p hp).pow k
  rw [one_pow, ← pow_mul] at this
  calc p ^ (2 * k + 1) = p ^ (2 * k) * p := pow_succ _ _
    _ ≡ 1 * p [MOD 24] := this.mul_right p
    _ = p := one_mul p

theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz h1 h2
  have e1 := pow_aux p x hp hx
  have e2 := pow_aux q y hq hy
  have e3 := pow_aux r z hr hz
  unfold Nat.ModEq at e1 e2 e3
  omega
