import OMAReductions.R_Erdos942_erdos_942_R3

/-!
# Hypothesis H2 of the reduction `Erdos942.erdos_942.R3`

`erdos_942.h n` counts the powerful integers in `[n^2,(n+1)^2)`. We prove
`H2 : ∃ a > 0, ∃ᶠ n, (log n)^a ≤ h n` with `a = 1/3`, from a quantitative
pigeonhole lemma (`erdos942_r3h2_box`): for every `K ≥ 1` some `m` has
`K ≤ h m + h (m+1)` and `m ≤ 2 * (nth Prime K)^(3K)`.

The construction follows the simultaneous-approximation argument of the
Erdős-problems forum (De Koninck–Luca / rickyc lower bound) in the formal
shape of `proofs/Erdos942.erdos_942.variants.limsup.lean` (box principle on
`j ↦ (#boxes of fract(j*2/sqrt(p_i^3))))`; credit to that file's author.

Credit: @MBimrose
-/

open Nat Finset

/-- Quantitative pigeonhole lemma: for every `K ≥ 1` there is `m` with
`K ≤ h m + h (m+1)` and `m ≤ 2 * (nth Prime K)^(3K)`. -/
theorem erdos942_r3h2_box (K : ℕ) (hK : 1 ≤ K) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * (Nat.nth Nat.Prime K) ^ (3 * K) ∧
      K ≤ Erdos942.erdos_942.h m + Erdos942.erdos_942.h (m + 1) := by
  have hKpos : 0 < K := hK
  let p := nth Nat.Prime
  have hp n : (p n).Prime := prime_nth_prime n
  have hsm : StrictMono p := nth_strictMono infinite_setOfPred_prime
  set Q := p K ^ 3
  have hQ : (0 : ℝ) < Q := by have := (hp K).pos; positivity
  let c (i : Fin K) := Real.sqrt ((p i : ℝ) ^ 3)
  have hc i : 0 < c i := Real.sqrt_pos.mpr (by have := (hp i).pos; positivity)
  let g (j : ℕ) (i : Fin K) := (j : ℝ) * 2 * (c i)⁻¹
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (j : Fin (Q ^ K + 1)) (i : Fin K) => Fin.mk ⌊Int.fract (g j i) * Q⌋₊
      ((floor_lt (by positivity)).mpr (mul_lt_of_lt_one_left hQ (Int.fract_lt_one _))))
    (by simp)
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hf.symm (by omega)
  set n := (b.1 - a.1) * 2
  have hNn : 2 ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  set m := n - 1
  let z (i : Fin K) : ℤ := ⌊g b i⌋ - ⌊g a i⌋
  have hbd i : (m : ℝ) < z i * c i ∧ (z i : ℝ) * c i < m + 2 := by
    set x := Int.fract (g b i)
    set y := Int.fract (g a i)
    have hi : (⌊y * Q⌋₊ : ℝ) = ⌊x * Q⌋₊ := congrArg (Nat.cast ∘ Fin.val) (congrFun hf i)
    have habs : |x - y| * Q < 1 := by
      rw [← abs_of_pos hQ, ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith [floor_le (a := x * Q) (by positivity), lt_floor_add_one (x * Q),
        floor_le (a := y * Q) (by positivity), lt_floor_add_one (y * Q)]
    have hcQ : c i ≤ Q := (Real.sqrt_le_left hQ.le).mpr <| by
      norm_cast; exact (pow_le_pow_left' (hsm i.2).le 3).trans (le_self_pow two_ne_zero Q)
    have hmn : (m : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    suffices |(n : ℝ) - z i * c i| < 1 by rw [abs_lt] at this; constructor <;> linarith
    rw [show (n : ℝ) - z i * c i = (x - y) * c i by
      simp only [n, z, x, y, g, Int.fract, Nat.cast_mul, Nat.cast_sub hlt.le, Int.cast_sub]
      field_simp [(hc i).ne']; ring, abs_mul, abs_of_pos (hc i)]
    nlinarith [abs_nonneg (x - y)]
  set h := Erdos942.erdos_942.h
  have hsum : K ≤ h m + h (m + 1) := by
    dsimp [h, Erdos942.erdos_942.h]
    refine le_trans ?_ (card_union_le _ _)
    rw [← filter_union, Ico_union_Ico_eq_Ico (by gcongr; omega) (by gcongr; omega),
      ← Fintype.card_fin K, ← Finset.card_univ]
    apply card_le_card_of_injOn (fun (i : Fin K) => p i ^ 3 * (z i).natAbs ^ 2)
    · intro i _
      have ⟨hlo, hhi⟩ := hbd i
      have hsq : ((z i : ℝ) * c i) ^ 2 = (p i : ℝ) ^ 3 * |(z i : ℝ)| ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, mul_comm]
      simp; refine ⟨⟨by rify; nlinarith, by rify; nlinarith⟩, fun q hq => ?_⟩
      obtain ⟨hqp, hqd, -⟩ := mem_primeFactors.mp hq
      rcases hqp.dvd_mul.mp hqd with h | h <;> have h2 := pow_dvd_pow_of_dvd (hqp.dvd_of_dvd_pow h) 2
      · exact (h2.trans (pow_dvd_pow _ (by omega))).mul_right _
      · exact h2.mul_left _
    · intro i _ j _ hij
      by_contra hne
      have hne0 l : (z l).natAbs ≠ 0 := fun h0 =>
        absurd (hbd l).1 (by simp [Int.natAbs_eq_zero.mp h0])
      have h1 := congrArg (·.factorization (p i)) hij
      simp [Nat.factorization_mul, (hp i).ne_zero, (hp j).ne_zero, hne0 i, hne0 j,
        (hp i).factorization_pow, (hp j).factorization_pow,
        (hsm.injective.ne (Fin.val_ne_of_ne hne)).symm] at h1
      omega
  have hbnd : m ≤ 2 * (Nat.nth Nat.Prime K) ^ (3 * K) := by
    have hbit : b.1 ≤ Q ^ K := by omega
    have hsub : b.1 - a.1 ≤ Q ^ K := by omega
    have h1 : m ≤ (b.1 - a.1) * 2 := by omega
    calc m ≤ (b.1 - a.1) * 2 := h1
      _ ≤ Q ^ K * 2 := by gcongr
      _ = 2 * (Nat.nth Nat.Prime K) ^ (3 * K) := by
        simp only [Q, p, pow_mul]; ring
  exact ⟨m, by omega, hbnd, hsum⟩

/-- The `K`-th prime is at most `2 ^ (K + 1)` (Bertrand + minimality of `Nat.nth`). -/
theorem erdos942_r3h2_nth_prime_le_two_pow (K : ℕ) : Nat.nth Nat.Prime K ≤ 2 ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨p, hpp, hlow, hup⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (K + 1)) (by positivity)
    have hleast := Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime (K + 1)
    have hmem : p ∈ {i | Nat.Prime i ∧ ∀ k < K + 1, Nat.nth Nat.Prime k < i} := by
      refine ⟨hpp, fun k hk => ?_⟩
      have hk' : k ≤ K := Nat.lt_succ_iff.mp hk
      exact lt_of_le_of_lt (le_trans (Nat.nth_monotone Nat.infinite_setOfPred_prime hk') ih) hlow
    calc Nat.nth Nat.Prime (K + 1) ≤ p := hleast.2 hmem
      _ ≤ 2 * 2 ^ (K + 1) := hup
      _ = 2 ^ (K + 1 + 1) := by rw [pow_succ]; ring

/-- The number of powerful numbers in `[n^2,(n+1)^2)` is at most the window length `2n+1`. -/
theorem erdos942_r3h2_h_le_two_mul_add_one (n : ℕ) :
    Erdos942.erdos_942.h n ≤ 2 * n + 1 := by
  have h1 : (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).card = 2 * n + 1 := by
    rw [Nat.card_Ico]; ring_nf; omega
  have h2 : Erdos942.erdos_942.h n ≤ (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).card :=
    Finset.card_filter_le _ _
  omega

/-- The box lemma and the prime-range bound imply `H2` with `a = 1/3`. -/
theorem erdos942_r3h2_analytic
    (Hb : ∀ K : ℕ, 1 ≤ K → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * (Nat.nth Nat.Prime K) ^ (3 * K) ∧
      K ≤ Erdos942.erdos_942.h m + Erdos942.erdos_942.h (m + 1))
    (Hp : ∀ K : ℕ, Nat.nth Nat.Prime K ≤ 2 ^ (K + 1)) :
    OMA.R_Erdos942_erdos_942_R3.H2 := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  apply Filter.frequently_atTop.mpr
  intro N
  let K := max (2 * N + 1) 13
  have hK13 : 13 ≤ K := le_max_right _ _
  have hKN : 2 * N + 1 ≤ K := le_max_left _ _
  have hKpos : 1 ≤ K := le_trans (by norm_num) hK13
  obtain ⟨m, hm1, hmb, hKsum⟩ := Hb (2 * K) (by omega)
  obtain ⟨n, hncase, hhn⟩ : ∃ n, (n = m ∨ n = m + 1) ∧ K ≤ Erdos942.erdos_942.h n := by
    by_cases h : K ≤ Erdos942.erdos_942.h m
    · exact ⟨m, Or.inl rfl, h⟩
    · exact ⟨m + 1, Or.inr rfl, by omega⟩
  have hlog : Real.log (n : ℝ) ≤ 13 * (K : ℝ) ^ 2 := by
    have hp2 : Nat.nth Nat.Prime (2 * K) ≤ 2 ^ (2 * K + 1) := Hp (2 * K)
    have hp3 : (Nat.nth Nat.Prime (2 * K)) ^ (3 * (2 * K)) ≤ 2 ^ (12 * K ^ 2 + 6 * K) := by
      calc (Nat.nth Nat.Prime (2 * K)) ^ (3 * (2 * K))
          ≤ (2 ^ (2 * K + 1)) ^ (3 * (2 * K)) := Nat.pow_le_pow_left hp2 _
        _ = 2 ^ ((2 * K + 1) * (3 * (2 * K))) := by rw [← pow_mul]
        _ = 2 ^ (12 * K ^ 2 + 6 * K) := by
            rw [show (2 * K + 1) * (3 * (2 * K)) = 12 * K ^ 2 + 6 * K by ring]
    have hmb' : m ≤ 2 ^ (12 * K ^ 2 + 6 * K + 1) := by
      calc m ≤ 2 * (Nat.nth Nat.Prime (2 * K)) ^ (3 * (2 * K)) := hmb
        _ ≤ 2 * 2 ^ (12 * K ^ 2 + 6 * K) := by gcongr
        _ = 2 ^ (12 * K ^ 2 + 6 * K + 1) := by rw [pow_succ]; ring
    have hstep : m + 1 ≤ 2 ^ (12 * K ^ 2 + 6 * K + 2) := by
      have h2x : (1 : ℕ) ≤ 2 ^ (12 * K ^ 2 + 6 * K + 1) := Nat.one_le_two_pow
      rw [show 12 * K ^ 2 + 6 * K + 2 = (12 * K ^ 2 + 6 * K + 1) + 1 by ring, pow_succ]
      nlinarith
    have hexp : 12 * K ^ 2 + 6 * K + 2 ≤ 13 * K ^ 2 := by nlinarith
    have hnle : n ≤ 2 ^ (13 * K ^ 2) := by
      rcases hncase with h | h
      · rw [h]
        exact le_trans hmb' (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
      · rw [h]
        exact le_trans hstep (Nat.pow_le_pow_right (by norm_num) hexp)
    have hpos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    calc Real.log (n : ℝ) ≤ Real.log ((2 ^ (13 * K ^ 2) : ℕ) : ℝ) := by
          refine Real.log_le_log hpos ?_
          exact_mod_cast hnle
      _ = 13 * (K : ℝ) ^ 2 * Real.log 2 := by
          push_cast
          rw [Real.log_pow]
          push_cast
          ring
      _ ≤ 13 * (K : ℝ) ^ 2 := by
          nlinarith [Real.log_two_lt_d9, sq_nonneg (K : ℝ)]
  have hlog2 : (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := by
      refine Real.log_nonneg ?_
      have : (1 : ℕ) ≤ n := by omega
      exact_mod_cast this
    have h1 : (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (13 * (K : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hnonneg hlog (by norm_num)
    have h2 : (13 * (K : ℝ) ^ 2) ^ (1 / 3 : ℝ) ≤ ((K : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
      have hKr : (13 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK13
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      nlinarith
    have h3 : ((K : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (K : ℝ) := by
      rw [← Real.rpow_natCast (K : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg K)]
      norm_num
    linarith
  have hnN : N ≤ n := by
    have h2 : Erdos942.erdos_942.h n ≤ 2 * n + 1 := erdos942_r3h2_h_le_two_mul_add_one n
    omega
  exact ⟨n, hnN, le_trans hlog2 (by exact_mod_cast hhn)⟩

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R3.H2 :=
  erdos942_r3h2_analytic erdos942_r3h2_box erdos942_r3h2_nth_prime_le_two_pow
