import OMAReductions.R_oeis_a212210_R1

-- Step oeis-a212210.R1.H1: hypothesis H1 of reduction oeis-a212210.R1
-- Credit: @markgoho
-- H1 := ∀ x y, 1 < y → y ≤ 60 → y ≤ x → π(x + y) ≤ π(x) + π(y)
--
-- Method: for x ≥ 5 every prime in (x, x + y] is coprime to 30, so the number of primes there
-- is at most the number of integers in the window coprime to 30. That number only depends on
-- x mod 30, and for each of the 30 residues and each y ≤ 60 it is at most π(y) (kernel check).
-- The cases x ≤ 4 are checked directly.

namespace OMA.A212210H1

theorem window : ∀ r : Fin 30, ∀ y : Fin 61, 1 < y.val →
    Nat.count (fun k => Nat.Coprime (r.val + 1 + k) 30) y.val ≤ Nat.count Nat.Prime (y.val + 1) := by
  decide +kernel

theorem small : ∀ x : Fin 5, ∀ y : Fin 5, 1 < y.val → y.val ≤ x.val →
    Nat.count Nat.Prime (x.val + y.val + 1) ≤
      Nat.count Nat.Prime (x.val + 1) + Nat.count Nat.Prime (y.val + 1) := by
  decide +kernel

theorem prime_coprime30 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : Nat.Coprime p 30 := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30] at hd
  rcases (hp.dvd_mul).1 hd with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · rcases (hp.dvd_mul).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega

theorem coprime_mod (x k : ℕ) :
    Nat.Coprime (x + 1 + k) 30 ↔ Nat.Coprime (x % 30 + 1 + k) 30 := by
  have hx : x + 1 + k = (x % 30 + 1 + k) + 30 * (x / 30) := by
    have := Nat.mod_add_div x 30
    omega
  rw [hx]
  unfold Nat.Coprime
  rw [Nat.gcd_add_mul_left_left]

end OMA.A212210H1

open OMA.A212210H1

theorem OMA.solution : OMA.R_oeis_a212210_R1.H1 := by
  intro x y hy1 hy60 hyx
  simp only [Nat.primeCounting, Nat.primeCounting']
  by_cases hx : x ≤ 4
  · exact small ⟨x, by omega⟩ ⟨y, by omega⟩ hy1 hyx
  · have hsplit : x + y + 1 = (x + 1) + y := by omega
    rw [hsplit, Nat.count_add]
    have h1 : Nat.count (fun k => Nat.Prime (x + 1 + k)) y ≤
        Nat.count (fun k => Nat.Coprime (x + 1 + k) 30) y :=
      Nat.count_mono_left (fun k _ hk => prime_coprime30 hk (by omega))
    have h2 : Nat.count (fun k => Nat.Coprime (x + 1 + k) 30) y =
        Nat.count (fun k => Nat.Coprime (x % 30 + 1 + k) 30) y := by
      congr 1
      funext k
      exact propext (coprime_mod x k)
    have h3 := window ⟨x % 30, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ hy1
    simp only at h3
    omega
