import OMAReductions.R_mo_487456_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_487456 (MoufangLoop)

theorem OMA.solution : OMA.R_mo_487456_R1.H1 := by
  intro L M hL hassoc hcomm
  letI : CommMonoid L :=
    { M.toMulOneClass with mul_assoc := hassoc, mul_comm := hcomm }
  obtain ⟨⟨a, b, c, hgen⟩, horders⟩ := hL
  have hexp (x : L) : x ^ (6 : ℕ) = 1 := by
    rcases horders x with h | h
    · calc
        x ^ (6 : ℕ) = (x ^ (2 : ℕ)) ^ (3 : ℕ) := pow_mul x 2 3
        _ = 1 := by rw [pow_two, h, one_pow]
    · have hcube : x ^ (3 : ℕ) = 1 := by
        rwa [pow_succ, pow_two]
      calc
        x ^ (6 : ℕ) = (x ^ (3 : ℕ)) ^ (2 : ℕ) := pow_mul x 3 2
        _ = 1 := by rw [hcube, one_pow]
  let S : Set L := {x | ∃ i j k : ℕ, a ^ i * b ^ j * c ^ k = x}
  have hone : (1 : L) ∈ S := ⟨0, 0, 0, by simp⟩
  have hmul : ∀ x y : L, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    rcases hx with ⟨i, j, k, rfl⟩
    rcases hy with ⟨p, q, r, rfl⟩
    refine ⟨i + p, j + q, k + r, ?_⟩
    simp only [pow_add]
    ac_rfl
  have hpow (x : L) (hx : x ∈ S) (n : ℕ) : x ^ n ∈ S := by
    induction n with
    | zero => simpa only [pow_zero] using hone
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ _ ih hx
  have hcancel (x y : L) : x ^ (5 : ℕ) * (x * y) = y := by
    rw [← mul_assoc, ← pow_succ, hexp, one_mul]
  have hleft (x y z : L) (hx : x ∈ S) (hz : z ∈ S) (h : x * y = z) : y ∈ S := by
    rw [← hcancel x y, h]
    exact hmul _ _ (hpow x hx 5) hz
  have hright (x y z : L) (hy : y ∈ S) (hz : z ∈ S) (h : x * y = z) : x ∈ S := by
    exact hleft y x z hy hz ((hcomm y x).trans h)
  have hS : S = Set.univ := hgen S hone
    ⟨1, 0, 0, by simp⟩ ⟨0, 1, 0, by simp⟩ ⟨0, 0, 1, by simp⟩ hmul hleft hright
  have hmod (x : L) (n : ℕ) : x ^ (n % 6) = x ^ n := by
    calc
      x ^ (n % 6) = x ^ (n % 6) * (x ^ (6 : ℕ)) ^ (n / 6) := by
        rw [hexp, one_pow, mul_one]
      _ = x ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  let f : Fin 6 × Fin 6 × Fin 6 → L := fun t => a ^ t.1.val * b ^ t.2.1.val * c ^ t.2.2.val
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ S := hS.symm ▸ Set.mem_univ x
    obtain ⟨i, j, k, h⟩ := hx
    refine ⟨(⟨i % 6, Nat.mod_lt _ (by decide)⟩, ⟨j % 6, Nat.mod_lt _ (by decide)⟩,
      ⟨k % 6, Nat.mod_lt _ (by decide)⟩), ?_⟩
    change a ^ (i % 6) * b ^ (j % 6) * c ^ (k % 6) = x
    simpa only [hmod] using h
  letI : Finite L := Finite.of_surjective f hf
  letI : Fintype L := Fintype.ofFinite L
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_surjective f hf
