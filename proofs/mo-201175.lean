import OMAStatements.S_mo_201175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201175.main := by
  let step (n : ℕ) : ℕ := 3 * (n / 2)

  let iter (n k : ℕ) : ℕ := (step^[k]) n

  have residue (x y n : ℕ) (h : ∀ k, k < n → iter x k % 2 = iter y k % 2) :
      x ≡ y [MOD 2 ^ n] := by
    induction n generalizing x y with
    | zero => simp only [pow_zero, Nat.ModEq, Nat.mod_one]
    | succ n ih =>
      have h0 := h 0 (by omega)
      have hs : ∀ k, k < n → iter (step x) k % 2 = iter (step y) k % 2 := by
        intro k hk
        have t := h (k + 1) (by omega)
        simpa [iter, Function.iterate_succ_apply] using t
      have hx := ih (step x) (step y) hs
      have hc : Nat.Coprime (2 ^ n) 3 := (by decide : Nat.Coprime 2 3).pow_left n
      have hd : x / 2 ≡ y / 2 [MOD 2 ^ n] := by
        apply Nat.ModEq.cancel_left_of_coprime hc
        simpa [step] using hx
      have he := hd.mul_left' 2
      have hf := he.add (show x % 2 ≡ y % 2 [MOD 2 * 2 ^ n] by
        have h0' : x % 2 = y % 2 := by simpa [iter] using h0
        rw [h0'])
      have hx' : x = 2 * (x / 2) + x % 2 := by omega
      have hy' : y = 2 * (y / 2) + y % 2 := by omega
      simpa [pow_succ, Nat.mul_comm, ← hx', ← hy'] using hf

  have unique_itinerary (x y : ℕ) (h : ∀ k, iter x k % 2 = iter y k % 2) : x = y := by
    have hm := residue x y (x + y + 1) (by intros; exact h _)
    have hx : x < 2 ^ (x + y + 1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self : x+y+1 < 2 ^ (x+y+1))
    have hy : y < 2 ^ (x + y + 1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self : x+y+1 < 2 ^ (x+y+1))
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm

  have mono (n x : ℕ) (h : 6 ≤ x) : x + n ≤ iter x n := by
    induction n generalizing x with
    | zero => simp [iter]
    | succ n ih =>
      have := ih (step x) (by simp only [step]; omega)
      simp only [iter, step, Function.iterate_succ_apply] at *
      omega

  have not_periodic : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ k, N ≤ k → iter 6 (k + T) % 2 = iter 6 k % 2 := by
    rintro ⟨N, T, ht, hp⟩
    have eq := unique_itinerary (iter 6 (N+T)) (iter 6 N) fun k => by
      simpa [iter, ← Function.iterate_add_apply, Nat.add_comm, Nat.add_left_comm] using hp (N+k) (by omega)
    have := mono T (iter 6 N) (by have := mono N 6; omega)
    simp only [iter, ← Function.iterate_add_apply, Nat.add_comm T] at this eq
    omega

  let H := AddSubgroup.zmultiples (2 : ℤ)

  let phi : H →+ ℤ := {
    toFun h := 3 * ((h : ℤ) / 2)
    map_zero' := by simp
    map_add' a b := by
      simp only [AddSubgroup.coe_add]
      rw [Int.add_ediv_of_dvd_left (Int.mem_zmultiples_iff.1 a.2)]
      ring }

  let stepZ (z : ℤ) : ℤ := 3 * (z / 2)

  let parity (k : ℕ) : Fin 2 := ⟨iter 6 k % 2, by omega⟩

  have iter_cast (x n : ℕ) : (stepZ^[n]) (x : ℤ) = (iter x n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [iter, Function.iterate_succ_apply', stepZ, step, Int.natCast_ediv]

  intro universal
  obtain ⟨N, T, hT, hperiod⟩ := universal ℤ inferInstance H 2 (fun i => (i : ℤ))
    (fun z => ⟨⟨(z % 2).toNat, by omega⟩, ⟨⟨z - z % 2, Int.mem_zmultiples_iff.2 ⟨z / 2, by omega⟩⟩, by simp; omega⟩,
      fun i ⟨h, hh⟩ => by obtain ⟨c, hc⟩ := Int.mem_zmultiples_iff.1 h.2; ext; simp at hh ⊢; omega⟩)
    phi stepZ (fun h i => by
      obtain ⟨c, hc⟩ := Int.mem_zmultiples_iff.1 h.2
      change 3 * (((h : ℤ) + (i : ℕ)) / 2) = 3 * ((h : ℤ) / 2)
      omega)
    6 parity (fun k => ⟨⟨(iter 6 k : ℤ) - (iter 6 k % 2 : ℕ), Int.mem_zmultiples_iff.2 ⟨(iter 6 k : ℤ) / 2, by omega⟩⟩,
      by simpa [parity] using iter_cast 6 k⟩)
  exact not_periodic ⟨N, T, hT, fun k hk => by simpa [parity] using congrArg Fin.val (hperiod k hk)⟩
