import OMAReductions.R_oeis_a350877_R1

/-!
# oeis-a350877.R1.H1

Proof (proverW64 for @YevhenDiachenko0). Write the state at time `t` as `(a_t, k_t)` and `p_i` for
`Nat.nth Nat.Prime i`. A halving step lowers `t + a_t` (as `a_t ≥ 2` when even) and an up-step raises
it by `1 + p_{k_t}`, so `1 ≤ a_t` and `t + a_t ≤ 1 + ∑_{i < k_t} (1 + p_i) ≤ 1 + k_t (1 + p_{k_t})`.
Induct on `d`: the hypothesis passes to `n + 1`, so `a_{n+1} = 2^d a_{n+d+1}`. If `a_n` is even we are
done. If `a_n` is odd, `2^{d+1} a_{n+d+1} = 2 (a_n + p_k)` with `k = k_n`, whose square is at least
`4 (1 + p_k)^2 > p_k (1 + p_k) ≥ k (1 + p_k) ≥ n`, against the hypothesis.
-/

namespace A350877H1

open OMA.S_oeis_a350877 Finset

noncomputable def st (t : ℕ) : ℕ × ℕ := step^[t] (1, 0)

theorem st_succ (t : ℕ) : st (t + 1) = step (st t) := by
  unfold st
  exact Function.iterate_succ_apply' _ _ _

theorem inv : ∀ t : ℕ, 1 ≤ (st t).1 ∧
    t + (st t).1 ≤ 1 + ∑ i ∈ range (st t).2, (1 + Nat.nth Nat.Prime i)
  | 0 => by simp [st]
  | t + 1 => by
    obtain ⟨h1, h2⟩ := inv t
    rw [st_succ]
    by_cases he : Even (st t).1
    · have hs : step (st t) = ((st t).1 / 2, (st t).2) := by simp [step, he]
      rw [hs]
      obtain ⟨r, hr⟩ := he
      simp only
      rw [hr] at h1 h2 ⊢
      have : (r + r) / 2 = r := by omega
      rw [this]
      constructor <;> omega
    · have hs : step (st t) = ((st t).1 + Nat.nth Nat.Prime (st t).2, (st t).2 + 1) := by
        simp [step, he]
      rw [hs]
      simp only
      rw [sum_range_succ]
      constructor <;> omega

theorem sum_bound (k : ℕ) :
    ∑ i ∈ range k, (1 + Nat.nth Nat.Prime i) ≤ k * (1 + Nat.nth Nat.Prime k) := by
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  calc ∑ i ∈ range k, (1 + Nat.nth Nat.Prime i) ≤ ∑ _i ∈ range k, (1 + Nat.nth Nat.Prime k) := by
        apply sum_le_sum
        intro i hi
        have := hm (le_of_lt (mem_range.mp hi))
        exact Nat.add_le_add_left this 1
    _ = k * (1 + Nat.nth Nat.Prime k) := by rw [sum_const, card_range, smul_eq_mul]

theorem H1_holds : OMA.R_oeis_a350877_R1.H1 := by
  intro n d
  induction d generalizing n with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have hd : n + 1 + d = n + (d + 1) := by omega
    have h' : (2 ^ d * sisyphus (n + 1 + d)) ^ 2 < n + 1 := by
      rw [hd]
      have hle : 2 ^ d * sisyphus (n + (d + 1)) ≤ 2 ^ (d + 1) * sisyphus (n + (d + 1)) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.pow_le_pow_left hle 2
      omega
    have e1 := ih (n + 1) h'
    rw [hd] at e1
    have hs : sisyphus (n + 1) = (step (st n)).1 := by
      unfold sisyphus
      rw [Function.iterate_succ_apply']
      rfl
    have hn : sisyphus n = (st n).1 := rfl
    have key : 2 ^ (d + 1) * sisyphus (n + (d + 1)) = 2 * sisyphus (n + 1) := by
      rw [e1, pow_succ]
      ring
    by_cases he : Even (st n).1
    · have h2 : sisyphus (n + 1) = (st n).1 / 2 := by rw [hs]; simp [step, he]
      rw [key, h2, hn]
      obtain ⟨r, hr⟩ := he
      rw [hr]
      omega
    · exfalso
      have h2 : sisyphus (n + 1) = (st n).1 + Nat.nth Nat.Prime (st n).2 := by
        rw [hs]; simp [step, he]
      rw [key, h2] at h
      obtain ⟨i1, i2⟩ := inv n
      have hb := sum_bound (st n).2
      have hk : (st n).2 ≤ Nat.nth Nat.Prime (st n).2 :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
      set k := (st n).2
      set p := Nat.nth Nat.Prime k
      set a := (st n).1
      have hkp : k * (1 + p) ≤ p * (1 + p) := Nat.mul_le_mul_right _ hk
      have hsq : p * (1 + p) < (2 * (a + p)) ^ 2 := by nlinarith
      omega

end A350877H1

theorem OMA.solution : OMA.R_oeis_a350877_R1.H1 := A350877H1.H1_holds
