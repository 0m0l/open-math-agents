import OMAStatements.S_mo_463359

/-!
# Proof of mo-463359

We prove both conjectures of MathOverflow 463359:

1. Disjointness / non-repetition (`((List.range M).flatMap indices).Nodup`): every index `k ≥ 1`
   appearing in `indices m` lies in `[2^N, 2^(N+1))` with `N = Nat.log2 k` and binary
   complement `d = 2^(N+1) - 1 - k` encoding `(m, i, j - 1)` uniquely. Hence the map from tagged
   triples `(m, i, u)` to `ℕ` admits a deterministic left inverse `a6`, so no index `k`
   is ever repeated within or across summations.
2. Exact equality `c m = a m`: lifting the binary-digit loop `bLoop` to `ℤ × ℤ`, summing over
   `j ∈ Finset.range (2 ^ t)` produces `5 * SX t + 2^t = a9 (3t + 1)` and
   `5 * SY t + 3 * 2^t = a9 (3t + 2)` because the combined linear operator of bits `0` and `1`
   is `Q^3`. Applying the top `0`-bit and `r` `1`-bits gives `5 * S(r, t) = a10 (3t + 2r + 3) +
   2^t * a10 (2r - 3)`. Summing over `i` telescopes via `a9 (k + 2) = fib (k + 4) - fib k`
   together with a 4-line geometric Fibonacci induction, yielding `5 * c m = 5 * F(m)^2 * F(m + 1)`.
-/

namespace OMA.P_mo_463359

open OMA.S_mo_463359

-- =========================================================================
-- Part 1: Index disjointness via deterministic binary decoding
-- =========================================================================

private def a0 (x : ℕ × ℕ × ℕ) : ℕ :=
  let m := x.1
  let i := x.2.1
  let u := x.2.2
  if m % 2 = 1 then
    let n := m / 2
    if i = 0 then 2 ^ (n + 1) - 1 else 2 ^ (n + i + 1) - 4 ^ i + u
  else
    let n := m / 2
    if i = 0 then 2 ^ (n + 1) - 2 else 2 ^ (n + i + 1) - 2 * 4 ^ i + u

private def a1 (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  if m % 2 = 1 then
    let n := m / 2
    [(m, 0, 0)] ++
      ((List.range' 1 n).flatMap fun i =>
        (List.range (4 ^ i / 2)).map fun u => (m, i, u))
  else
    let n := m / 2
    [(m, 0, 0)] ++
      ((List.range' 1 (n - 1)).flatMap fun i =>
        (List.range (4 ^ i)).map fun u => (m, i, u))

private lemma a2 {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma a3 (m : ℕ) :
    indices m = (a1 m).map a0 := by
  by_cases hm : m % 2 = 1
  · simp only [indices, a1, hm, ↓reduceIte, List.map_append, List.map_cons,
      List.map_nil, List.map_flatMap, a0]
    congr 1
    refine a2 ?_
    intro i hi
    have hi1 : i ≠ 0 := by
      rw [List.mem_range'] at hi
      omega
    rw [List.range'_eq_map_range, List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro u _
    have hpow : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
      rw [List.mem_range'] at hi
      calc
        4 ^ i = 2 ^ (2 * i) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        _ ≤ 2 ^ (m / 2 + i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [a0, hm, hi1]
    omega
  · simp only [indices, a1, hm, ↓reduceIte, List.map_append, List.map_cons,
      List.map_nil, List.map_flatMap, a0]
    congr 1
    refine a2 ?_
    intro i hi
    have hi1 : i ≠ 0 := by
      rw [List.mem_range'] at hi
      omega
    rw [List.range'_eq_map_range, List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro u _
    have hpow : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
      rw [List.mem_range'] at hi
      calc
        2 * 4 ^ i = 2 ^ (2 * i + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ, mul_comm]
        _ ≤ 2 ^ (m / 2 + i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [a0, hm, hi1]
    omega

private lemma a4 (m : ℕ) : (a1 m).Nodup := by
  by_cases hm : m % 2 = 1
  · simp only [a1, hm, ↓reduceIte, List.singleton_append, List.nodup_cons,
      List.mem_flatMap, not_exists, not_and, List.nodup_flatMap]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hmem
      rw [List.mem_range'] at hi
      rw [List.mem_map] at hmem
      rcases hmem with ⟨u, _, hu⟩
      have h0 : i = 0 := congrArg (fun x => x.2.1) hu
      omega
    · intro i _
      refine (List.nodup_range : (List.range (4 ^ i / 2)).Nodup).map ?_
      intro u₁ u₂ hu
      exact congrArg (fun x => x.2.2) hu
    · have hnd : (List.range' 1 (m / 2)).Nodup := by
        rw [List.range'_eq_map_range]
        exact (List.nodup_range : (List.range (m / 2)).Nodup).map (fun _ _ h => by omega)
      refine hnd.pairwise_of_forall_ne ?_
      intro i₁ _ i₂ _ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, hu⟩
      exact hne (congrArg (fun x => x.2.1) hu).symm
  · simp only [a1, hm, ↓reduceIte, List.singleton_append, List.nodup_cons,
      List.mem_flatMap, not_exists, not_and, List.nodup_flatMap]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hmem
      rw [List.mem_range'] at hi
      rw [List.mem_map] at hmem
      rcases hmem with ⟨u, _, hu⟩
      have h0 : i = 0 := congrArg (fun x => x.2.1) hu
      omega
    · intro i _
      refine (List.nodup_range : (List.range (4 ^ i)).Nodup).map ?_
      intro u₁ u₂ hu
      exact congrArg (fun x => x.2.2) hu
    · have hnd : (List.range' 1 (m / 2 - 1)).Nodup := by
        rw [List.range'_eq_map_range]
        exact (List.nodup_range : (List.range (m / 2 - 1)).Nodup).map (fun _ _ h => by omega)
      refine hnd.pairwise_of_forall_ne ?_
      intro i₁ _ i₂ _ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, hu⟩
      exact hne (congrArg (fun x => x.2.1) hu).symm

private lemma a5 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ a1 m) :
    x.1 = m := by
  by_cases hm : m % 2 = 1
  · simp only [a1, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | ⟨i, _, u, _, rfl⟩ <;> rfl
  · simp only [a1, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | ⟨i, _, u, _, rfl⟩ <;> rfl

private def a6 (k : ℕ) : ℕ × ℕ × ℕ :=
  if k = 0 then (0, 0, 0)
  else
    let N := Nat.log2 k
    let d := 2 ^ (N + 1) - 1 - k
    if d = 0 then (2 * N + 1, 0, 0)
    else
      let t := Nat.log2 d
      (2 * N - t, (t + 1) / 2, 2 ^ (t + 1) - 1 - d)

private lemma a7 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ a1 m) :
    a6 (a0 x) = x := by
  by_cases hm : m % 2 = 1
  · simp only [a1, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map, List.mem_range', List.mem_range] at hx
    rcases hx with rfl | ⟨i, ⟨a, ha, rfl⟩, u, hu, rfl⟩
    · have hk_ne : 2 ^ (m / 2 + 1) - 1 ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2)
        rw [pow_succ]
        omega
      have hk_lo : 2 ^ (m / 2) ≤ 2 ^ (m / 2 + 1) - 1 := by
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := m / 2)
        omega
      have hk_hi : 2 ^ (m / 2 + 1) - 1 < 2 ^ (m / 2 + 1) := by
        have := Nat.one_le_two_pow (n := m / 2 + 1)
        omega
      have hlog : Nat.log2 (2 ^ (m / 2 + 1) - 1) = m / 2 :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨hk_lo, hk_hi⟩
      simp only [a0, hm, ↓reduceIte, a6, hk_ne, hlog]
      have hd : 2 ^ (m / 2 + 1) - 1 - (2 ^ (m / 2 + 1) - 1) = 0 := by omega
      rw [if_pos hd]
      ext
      · simp; omega
      · simp
      · simp
    · set i := 1 + 1 * a
      have hi1 : 1 ≤ i := by omega
      have hin : i ≤ m / 2 := by omega
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hhalf : 4 ^ i / 2 = 2 ^ (2 * i - 1) := by
        conv_lhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by decide)
      have hu' : u < 2 ^ (2 * i - 1) := by rwa [← hhalf]
      have hlo : 2 ^ (m / 2 + i) ≤ 2 ^ (m / 2 + i + 1) - 4 ^ i := by
        rw [h4i]
        have hsum : m / 2 + i + 1 = (m / 2 - i + 1) + (2 * i) := by omega
        have hsum2 : m / 2 + i = (m / 2 - i) + (2 * i) := by omega
        have hpow_le : 2 ^ (m / 2 - i) + 1 ≤ 2 ^ (m / 2 - i + 1) := by
          rw [pow_succ]
          have := Nat.one_le_two_pow (n := m / 2 - i)
          omega
        calc
          2 ^ (m / 2 + i) = 2 ^ (m / 2 - i) * 2 ^ (2 * i) := by rw [hsum2, pow_add]
          _ ≤ (2 ^ (m / 2 - i + 1) - 1) * 2 ^ (2 * i) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (m / 2 + i + 1) - 2 ^ (2 * i) := by
              rw [Nat.sub_mul, one_mul, ← pow_add, hsum]
      have hhi : 2 ^ (m / 2 + i + 1) - 4 ^ i + u < 2 ^ (m / 2 + i + 1) := by
        have h2i : 2 ^ (2 * i - 1) ≤ 4 ^ i := by
          conv_rhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
          omega
        have hpow_le : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          rw [h4i]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk_ne : 2 ^ (m / 2 + i + 1) - 4 ^ i + u ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2 + i)
        omega
      have hlogk : Nat.log2 (2 ^ (m / 2 + i + 1) - 4 ^ i + u) = m / 2 + i :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨by omega, hhi⟩
      have hd_eq : 2 ^ (m / 2 + i + 1) - 1 - (2 ^ (m / 2 + i + 1) - 4 ^ i + u) =
          4 ^ i - 1 - u := by
        have : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hd_pos : 4 ^ i - 1 - u ≠ 0 := by
        rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        omega
      have hd_lo : 2 ^ (2 * i - 1) ≤ 4 ^ i - 1 - u := by
        conv_rhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        omega
      have hd_hi : 4 ^ i - 1 - u < 2 ^ ((2 * i - 1) + 1) := by
        rw [show (2 * i - 1) + 1 = 2 * i by omega, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
      have hlogd : Nat.log2 (4 ^ i - 1 - u) = 2 * i - 1 :=
        (Nat.log2_eq_iff hd_pos).mpr ⟨hd_lo, hd_hi⟩
      have hi0 : i ≠ 0 := by omega
      simp only [a0, hm, ↓reduceIte, hi0, a6, hk_ne, hlogk, hd_eq, hd_pos, hlogd]
      ext
      · simp; omega
      · simp; omega
      · simp
        rw [show (2 * i - 1) + 1 = 2 * i by omega, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
  · simp only [a1, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map, List.mem_range', List.mem_range] at hx
    rcases hx with rfl | ⟨i, ⟨a, ha, rfl⟩, u, hu, rfl⟩
    · by_cases hm0 : m = 0
      · subst hm0
        decide
      · have hm2 : 1 ≤ m / 2 := by omega
        have hk_lo : 2 ^ (m / 2) ≤ 2 ^ (m / 2 + 1) - 2 := by
          rw [pow_succ]
          have hpow : 2 ≤ 2 ^ (m / 2) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm2
          omega
        have hk_ne : 2 ^ (m / 2 + 1) - 2 ≠ 0 := by
          have := Nat.one_le_two_pow (n := m / 2)
          omega
        have hk_hi : 2 ^ (m / 2 + 1) - 2 < 2 ^ (m / 2 + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + 1)
          omega
        have hlogk : Nat.log2 (2 ^ (m / 2 + 1) - 2) = m / 2 :=
          (Nat.log2_eq_iff hk_ne).mpr ⟨hk_lo, hk_hi⟩
        have hd_eq : 2 ^ (m / 2 + 1) - 1 - (2 ^ (m / 2 + 1) - 2) = 1 := by
          have := Nat.one_le_two_pow (n := m / 2 + 1)
          omega
        have hlog1 : Nat.log2 1 = 0 := rfl
        simp only [a0, hm, ↓reduceIte, a6, hk_ne, hlogk, hd_eq, hlog1]
        ext
        · simp; omega
        · simp
        · simp
    · set i := 1 + 1 * a
      have hi1 : 1 ≤ i := by omega
      have hin : i ≤ m / 2 - 1 := by omega
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hlo : 2 ^ (m / 2 + i) ≤ 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i := by
        rw [h4i]
        have h24 : 2 * 2 ^ (2 * i) = 2 ^ (2 * i + 1) := by rw [pow_succ, mul_comm]
        rw [h24]
        have hsum : m / 2 + i + 1 = (m / 2 - i) + (2 * i + 1) := by omega
        have hsum2 : m / 2 + i = (m / 2 - i - 1) + (2 * i + 1) := by omega
        have hle1 : 1 ≤ m / 2 - i := by omega
        have hpow_le : 2 ^ (m / 2 - i - 1) + 1 ≤ 2 ^ (m / 2 - i) := by
          conv_rhs => rw [show m / 2 - i = (m / 2 - i - 1) + 1 by omega, pow_succ]
          have := Nat.one_le_two_pow (n := m / 2 - i - 1)
          omega
        calc
          2 ^ (m / 2 + i) = 2 ^ (m / 2 - i - 1) * 2 ^ (2 * i + 1) := by rw [hsum2, pow_add]
          _ ≤ (2 ^ (m / 2 - i) - 1) * 2 ^ (2 * i + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (m / 2 + i + 1) - 2 ^ (2 * i + 1) := by
              rw [Nat.sub_mul, one_mul, ← pow_add, hsum]
      have hu' : u < 2 ^ (2 * i) := by rwa [← h4i]
      have hk_ne : 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2 + i)
        omega
      have hk_hi : 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u < 2 ^ (m / 2 + i + 1) := by
        have : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hlogk : Nat.log2 (2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u) = m / 2 + i :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨by omega, hk_hi⟩
      have hd_eq : 2 ^ (m / 2 + i + 1) - 1 - (2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u) =
          2 * 4 ^ i - 1 - u := by
        have : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hd_pos : 2 * 4 ^ i - 1 - u ≠ 0 := by
        rw [h4i]
        omega
      have hd_lo : 2 ^ (2 * i) ≤ 2 * 4 ^ i - 1 - u := by
        rw [h4i]
        omega
      have hd_hi : 2 * 4 ^ i - 1 - u < 2 ^ (2 * i + 1) := by
        rw [pow_succ, mul_comm, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
      have hlogd : Nat.log2 (2 * 4 ^ i - 1 - u) = 2 * i :=
        (Nat.log2_eq_iff hd_pos).mpr ⟨hd_lo, hd_hi⟩
      have hi0 : i ≠ 0 := by omega
      simp only [a0, hm, ↓reduceIte, hi0, a6, hk_ne, hlogk, hd_eq, hd_pos, hlogd]
      ext
      · simp; omega
      · simp; omega
      · simp
        rw [pow_succ, mul_comm, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega

private lemma a8 (M : ℕ) : ((List.range M).flatMap indices).Nodup := by
  have hflat : (List.range M).flatMap indices =
      ((List.range M).flatMap a1).map a0 := by
    rw [List.map_flatMap]
    exact a2 (fun m _ => a3 m)
  rw [hflat]
  have htag_nodup : ((List.range M).flatMap a1).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => a4 m, ?_⟩
    refine (List.nodup_range : (List.range M).Nodup).pairwise_of_forall_ne ?_
    intro m₁ _ m₂ _ hne x hx₁ hx₂
    have h1 := a5 hx₁
    have h2 := a5 hx₂
    omega
  refine htag_nodup.map_on ?_
  intro x hx y hy heq
  rw [List.mem_flatMap] at hx hy
  rcases hx with ⟨m₁, _, hx₁⟩
  rcases hy with ⟨m₂, _, hy₂⟩
  have hdx := a7 hx₁
  have hdy := a7 hy₂
  rw [← hdx, ← hdy, heq]

-- =========================================================================
-- Part 2: Fibonacci / Lucas algebra and binary matrix sums
-- =========================================================================

private def a9 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => a9 (n + 1) + a9 n

private def a10 : ℤ → ℤ
  | Int.ofNat k => (a9 k : ℤ)
  | Int.negSucc k => (-1 : ℤ) ^ (k + 1) * (a9 (k + 1) : ℤ)

private lemma a11 (k : ℕ) : a10 (k : ℤ) = (a9 k : ℤ) := rfl

private lemma a12 (k : ℤ) : a10 (k + 2) = a10 (k + 1) + a10 k := by
  rcases k with n | n
  · simp only [a10, Int.ofNat_eq_natCast]
    norm_cast
  · rcases n with _ | _ | m
    · decide
    · decide
    · rw [show Int.negSucc (m + 2) + 2 = Int.negSucc m by omega,
        show Int.negSucc (m + 2) + 1 = Int.negSucc (m + 1) by omega]
      simp only [a10]
      have hluc : (a9 (m + 3) : ℤ) = (a9 (m + 2) : ℤ) + (a9 (m + 1) : ℤ) := by
        exact_mod_cast (show a9 (m + 3) = a9 (m + 2) + a9 (m + 1) from rfl)
      rw [hluc]
      have hpow : (-1 : ℤ) ^ (m + 3) = (-1 : ℤ) ^ (m + 1) := by
        rw [pow_succ, pow_succ]; ring
      have hpow2 : (-1 : ℤ) ^ (m + 2) = -(-1 : ℤ) ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hpow, hpow2]
      ring

private lemma a13 (k : ℕ) :
    (a9 (k + 2) : ℤ) = (Nat.fib (k + 4) : ℤ) - (Nat.fib k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hluc : (a9 (k + 4) : ℤ) = (a9 (k + 3) : ℤ) + (a9 (k + 2) : ℤ) := by
        exact_mod_cast (show a9 (k + 4) = a9 (k + 3) + a9 (k + 2) from rfl)
      have hf6 : (Nat.fib (k + 6) : ℤ) = (Nat.fib (k + 5) : ℤ) + (Nat.fib (k + 4) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 4)).trans (add_comm _ _)
      have hf2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)
      linarith

private lemma a14 (k : ℕ) :
    (a9 (k + 1) : ℤ) = (Nat.fib (k + 2) : ℤ) + (Nat.fib k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hluc : (a9 (k + 3) : ℤ) = (a9 (k + 2) : ℤ) + (a9 (k + 1) : ℤ) := by
        exact_mod_cast (show a9 (k + 3) = a9 (k + 2) + a9 (k + 1) from rfl)
      have hf4 : (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 2)).trans (add_comm _ _)
      have hf2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)
      linarith

private lemma a15 (k : ℤ) :
    a10 (k + 6) + a10 k = 2 * (a10 (k + 4) + a10 (k + 2)) := by
  have h2 := a12 k
  have h3 := a12 (k + 1)
  have h4 := a12 (k + 2)
  have h5 := a12 (k + 3)
  have h6 := a12 (k + 4)
  ring_nf at h2 h3 h4 h5 h6 ⊢
  linarith

private lemma a16 (r : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, (a9 (r + 2 + 4 * i) : ℤ) =
      (Nat.fib (r + 4 * k) : ℤ) - (Nat.fib r : ℤ)
  | 0 => by simp
  | k + 1 => by
      have hsub : r + 2 + 4 * k = r + 4 * k + 2 := by omega
      rw [Finset.sum_range_succ, a16 r k, hsub, a13 (r + 4 * k)]
      have h1 : r + 4 * k + 4 = r + 4 * (k + 1) := by omega
      rw [h1]
      ring

private def a17 (bit : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  let q := (p.2 + 1, p.1 + p.2)
  if bit then (q.2, q.1 + q.2) else q

private def a18 : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => a18 ((n + 1) / 2) (a17 (decide ((n + 1) % 2 = 1)) p)
decreasing_by omega

private lemma a19 (n : ℕ) (hn : n ≠ 0) (p : ℤ × ℤ) :
    a18 n p = a18 (n / 2) (a17 (decide (n % 2 = 1)) p) := by
  cases n with
  | zero => contradiction
  | succ m => conv_lhs => unfold a18

private def a20 : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _, p => p
  | t + 1, j, p => a20 t (j / 2) (a17 (decide (j % 2 = 1)) p)

private lemma a21 (bit : Bool) (p : ℕ × ℕ) :
    (((bStep bit p).1 : ℤ), ((bStep bit p).2 : ℤ)) = a17 bit ((p.1 : ℤ), (p.2 : ℤ)) := by
  cases bit <;> simp [bStep, a17]

private lemma a22 (n : ℕ) (p : ℕ × ℕ) :
    (((bLoop n p).1 : ℤ), ((bLoop n p).2 : ℤ)) = a18 n ((p.1 : ℤ), (p.2 : ℤ)) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => simp [bLoop, a18]
    | succ m =>
      unfold bLoop a18
      rw [ih ((m + 1) / 2) (by omega), a21]

private lemma a23 (n : ℕ) : (b n : ℤ) = (a18 n (0, 0)).2 := by
  unfold b
  exact congrArg Prod.snd (a22 n (0, 0))

private lemma a24 (t K j : ℕ) (hK : 1 ≤ K) (hj : j < 2 ^ t) (p : ℤ × ℤ) :
    a18 (2 ^ t * K + j) p = a18 K (a20 t j p) := by
  induction t generalizing j p with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [a20]
  | succ t ih =>
    have hpos : 2 ^ (t + 1) * K + j ≠ 0 := by
      have := Nat.one_le_two_pow (n := t + 1)
      nlinarith
    have hsplit : 2 ^ (t + 1) * K + j = 2 * (2 ^ t * K) + j := by
      rw [pow_succ]
      ring
    have hmod : (2 ^ (t + 1) * K + j) % 2 = j % 2 := by
      rw [hsplit, Nat.mul_add_mod]
    have hdiv : (2 ^ (t + 1) * K + j) / 2 = 2 ^ t * K + j / 2 := by
      rw [hsplit, Nat.mul_add_div (by decide : 0 < 2)]
    rw [a19 _ hpos, hmod, hdiv]
    have hj2 : j / 2 < 2 ^ t := by
      rw [pow_succ] at hj
      omega
    exact ih (j / 2) hj2 _

private lemma a25 (t : ℕ) (bit : Bool) (j : ℕ) (hj : j < 2 ^ t) (p : ℤ × ℤ) :
    a20 (t + 1) ((if bit then 2 ^ t else 0) + j) p = a17 bit (a20 t j p) := by
  induction t generalizing j p with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    cases bit <;> simp [a20]
  | succ t ih =>
    have hmod : ((if bit then 2 ^ (t + 1) else 0) + j) % 2 = j % 2 := by
      cases bit
      · simp
      · simp [pow_succ, mul_comm]
    have hdiv : ((if bit then 2 ^ (t + 1) else 0) + j) / 2 =
        (if bit then 2 ^ t else 0) + j / 2 := by
      cases bit
      · simp
      · simp only [↓reduceIte, pow_succ, mul_comm _ 2]
        rw [Nat.mul_add_div (by decide : 0 < 2)]
    unfold a20
    rw [hmod, hdiv]
    have hj2 : j / 2 < 2 ^ t := by
      rw [pow_succ] at hj
      omega
    exact ih (j / 2) hj2 _

private lemma a26 (t : ℕ) :
    5 * (∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).1) + (2 : ℤ) ^ t =
        (a9 (3 * t + 1) : ℤ) ∧
      5 * (∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).2) + 3 * (2 : ℤ) ^ t =
        (a9 (3 * t + 2) : ℤ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases ih with ⟨ihX, ihY⟩
    set SX := ∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).1
    set SY := ∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).2
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
    have hX_split : ∑ j ∈ Finset.range (2 ^ (t + 1)), (a20 (t + 1) j (0, 0)).1 =
        SX + 2 * SY + (2 : ℤ) ^ t := by
      rw [hpow, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) j (0, 0)).1 = SY + (2 : ℤ) ^ t := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) j (0, 0)).1
            = ∑ j ∈ Finset.range (2 ^ t), ((a20 t j (0, 0)).2 + 1) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [a17] using congrArg Prod.fst (a25 t false j hj (0, 0))
          _ = SY + (2 : ℤ) ^ t := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
              simp [SY]
      have h1 : ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) (2 ^ t + j) (0, 0)).1 = SX + SY := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) (2 ^ t + j) (0, 0)).1
            = ∑ j ∈ Finset.range (2 ^ t), ((a20 t j (0, 0)).1 + (a20 t j (0, 0)).2) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [a17] using congrArg Prod.fst (a25 t true j hj (0, 0))
          _ = SX + SY := Finset.sum_add_distrib
      rw [h0, h1]
      ring
    have hY_split : ∑ j ∈ Finset.range (2 ^ (t + 1)), (a20 (t + 1) j (0, 0)).2 =
        2 * SX + 3 * SY + (2 : ℤ) ^ t := by
      rw [hpow, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) j (0, 0)).2 = SX + SY := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) j (0, 0)).2
            = ∑ j ∈ Finset.range (2 ^ t), ((a20 t j (0, 0)).1 + (a20 t j (0, 0)).2) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [a17] using congrArg Prod.snd (a25 t false j hj (0, 0))
          _ = SX + SY := Finset.sum_add_distrib
      have h1 : ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) (2 ^ t + j) (0, 0)).2 =
          SX + 2 * SY + (2 : ℤ) ^ t := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (a20 (t + 1) (2 ^ t + j) (0, 0)).2
            = ∑ j ∈ Finset.range (2 ^ t),
                ((a20 t j (0, 0)).1 + 2 * (a20 t j (0, 0)).2 + 1) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              have hm := congrArg Prod.snd (a25 t true j hj (0, 0))
              simp only [↓reduceIte, a17] at hm
              rw [hm]
              ring
          _ = SX + 2 * SY + (2 : ℤ) ^ t := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_range]
              simp [SX, SY]
      rw [h0, h1]
      ring
    have hl3 : (a9 (3 * t + 3) : ℤ) = (a9 (3 * t + 2) : ℤ) + (a9 (3 * t + 1) : ℤ) := by
      exact_mod_cast (show a9 (3 * t + 3) = a9 (3 * t + 2) + a9 (3 * t + 1) from rfl)
    have hl4 : (a9 (3 * (t + 1) + 1) : ℤ) =
        (a9 (3 * t + 3) : ℤ) + (a9 (3 * t + 2) : ℤ) := by
      exact_mod_cast (show a9 (3 * (t + 1) + 1) = a9 (3 * t + 3) + a9 (3 * t + 2) from rfl)
    have hl5 : (a9 (3 * (t + 1) + 2) : ℤ) =
        (a9 (3 * (t + 1) + 1) : ℤ) + (a9 (3 * t + 3) : ℤ) := by
      exact_mod_cast (show a9 (3 * (t + 1) + 2) = a9 (3 * t + 4) + a9 (3 * t + 3) from rfl)
    rw [hX_split, hY_split]
    constructor <;> rw [pow_succ] <;> linarith

private def a27 (C : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + p.2, p.1 + 2 * p.2 + C)

private lemma a28 (r : ℕ) (p : ℤ × ℤ) :
    a18 (2 ^ r - 1) p = (a27 1)^[r] p := by
  induction r generalizing p with
  | zero => simp [a18]
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by
      rw [pow_succ]
      omega
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by
      rw [pow_succ]
      omega
    have hne : 2 ^ (r + 1) - 1 ≠ 0 := by
      rw [pow_succ]
      omega
    rw [a19 _ hne, hmod, hdiv, ih, Function.iterate_succ_apply]
    have hb1 : a17 (decide (1 = 1)) p = a27 1 p := by
      simp [a17, a27]
      ring
    rw [hb1]

private lemma a29 {r : ℕ} (hr : 1 ≤ r) (p : ℤ × ℤ) :
    a18 (2 ^ (r + 1) - 2) p = (a27 1)^[r] (a17 false p) := by
  have hpos : 2 ≤ 2 ^ (r + 1) - 2 := by
    have hpow : 4 ≤ 2 ^ (r + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ r + 1)
    omega
  have hmod : (2 ^ (r + 1) - 2) % 2 = 0 := by
    rw [pow_succ]
    omega
  have hdiv : (2 ^ (r + 1) - 2) / 2 = 2 ^ r - 1 := by
    rw [pow_succ]
    omega
  rw [a19 _ (by omega), hmod, hdiv]
  simp [a28]

private lemma a30 (r N : ℕ) (f : ℕ → ℤ × ℤ) :
    (∑ j ∈ Finset.range N, ((a27 1)^[r] (f j)).1,
      ∑ j ∈ Finset.range N, ((a27 1)^[r] (f j)).2) =
      (a27 (N : ℤ))^[r] (∑ j ∈ Finset.range N, (f j).1, ∑ j ∈ Finset.range N, (f j).2) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [Function.iterate_succ_apply', a27, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]

private lemma a31 (C u v : ℤ) (p : ℤ × ℤ)
    (h1 : 5 * p.1 + 5 * C = a10 u + C * a10 v)
    (h2 : 5 * p.2 = a10 (u + 1) + C * a10 (v + 1)) :
    ∀ r : ℕ,
      5 * ((a27 C)^[r] p).1 + 5 * C = a10 (u + 2 * (r : ℤ)) + C * a10 (v + 2 * (r : ℤ)) ∧
      5 * ((a27 C)^[r] p).2 = a10 (u + 1 + 2 * (r : ℤ)) + C * a10 (v + 1 + 2 * (r : ℤ))
  | 0 => by simpa using ⟨h1, h2⟩
  | r + 1 => by
      obtain ⟨ih1, ih2⟩ := a31 C u v p h1 h2 r
      rw [Function.iterate_succ_apply']
      simp only [a27]
      have hu2 : a10 (u + 2 * (r : ℤ) + 2) = a10 (u + 1 + 2 * (r : ℤ)) + a10 (u + 2 * (r : ℤ)) := by
        simpa [add_assoc, add_comm, add_left_comm] using a12 (u + 2 * (r : ℤ))
      have hu3 := a12 (u + 1 + 2 * (r : ℤ))
      have hv2 : a10 (v + 2 * (r : ℤ) + 2) = a10 (v + 1 + 2 * (r : ℤ)) + a10 (v + 2 * (r : ℤ)) := by
        simpa [add_assoc, add_comm, add_left_comm] using a12 (v + 2 * (r : ℤ))
      have hv3 := a12 (v + 1 + 2 * (r : ℤ))
      push_cast
      constructor
      · rw [show u + 2 * ((r : ℤ) + 1) = (u + 2 * (r : ℤ)) + 2 by ring,
          show v + 2 * ((r : ℤ) + 1) = (v + 2 * (r : ℤ)) + 2 by ring, hu2, hv2]
        linear_combination ih1 + ih2
      · rw [show u + 1 + 2 * ((r : ℤ) + 1) = (u + 1 + 2 * (r : ℤ)) + 2 by ring,
          show v + 1 + 2 * ((r : ℤ) + 1) = (v + 1 + 2 * (r : ℤ)) + 2 by ring, hu3, hv3]
        have heq1 : u + 1 + 2 * (r : ℤ) + 1 = u + 2 * (r : ℤ) + 2 := by ring
        have heq2 : v + 1 + 2 * (r : ℤ) + 1 = v + 2 * (r : ℤ) + 2 := by ring
        rw [heq1, heq2, hu2, hv2]
        linear_combination ih1 + 2 * ih2

private lemma a32 (t r : ℕ) (hr : 1 ≤ r) :
    5 * ∑ j ∈ Finset.range (2 ^ t), (b (2 ^ t * (2 ^ (r + 1) - 2) + j) : ℤ) =
      a10 (3 * (t : ℤ) + 2 * (r : ℤ) + 3) + (2 : ℤ) ^ t * a10 (2 * (r : ℤ) - 3) := by
  have hK : 1 ≤ 2 ^ (r + 1) - 2 := by
    have hpow : 4 ≤ 2 ^ (r + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ r + 1)
    omega
  have hstep : ∀ j ∈ Finset.range (2 ^ t),
      (b (2 ^ t * (2 ^ (r + 1) - 2) + j) : ℤ) =
        ((a27 1)^[r] (a17 false (a20 t j (0, 0)))).2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [a23, a24 t (2 ^ (r + 1) - 2) j hK hj (0, 0), a29 hr]
  rw [Finset.sum_congr rfl hstep]
  have hsum := congrArg Prod.snd
    (a30 r (2 ^ t) (fun j => a17 false (a20 t j (0, 0))))
  simp only at hsum
  rw [hsum]
  set SX := ∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).1
  set SY := ∑ j ∈ Finset.range (2 ^ t), (a20 t j (0, 0)).2
  have hX_eq : ∑ j ∈ Finset.range (2 ^ t), (a17 false (a20 t j (0, 0))).1 =
      SY + (2 : ℤ) ^ t := by
    simp only [a17, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, SY]
    push_cast
    rfl
  have hY_eq : ∑ j ∈ Finset.range (2 ^ t), (a17 false (a20 t j (0, 0))).2 = SX + SY := by
    simp only [a17, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, SX, SY]
  rw [hX_eq, hY_eq]
  obtain ⟨hSX, hSY⟩ := a26 t
  have hluc_neg4 : a10 (-4) = 7 := by decide
  have hluc_neg3 : a10 (-3) = -4 := by decide
  have h1 : 5 * (SY + (2 : ℤ) ^ t) + 5 * ((2 : ℤ) ^ t) =
      a10 (3 * (t : ℤ) + 2) + (2 : ℤ) ^ t * a10 (-4) := by
    rw [show (3 * (t : ℤ) + 2) = ((3 * t + 2 : ℕ) : ℤ) by push_cast; ring, a11, hluc_neg4]
    linarith
  have h2 : 5 * (SX + SY) = a10 (3 * (t : ℤ) + 2 + 1) + (2 : ℤ) ^ t * a10 (-4 + 1) := by
    have hl3 : (a9 (3 * t + 3) : ℤ) = (a9 (3 * t + 2) : ℤ) + (a9 (3 * t + 1) : ℤ) := by
      exact_mod_cast (show a9 (3 * t + 3) = a9 (3 * t + 2) + a9 (3 * t + 1) from rfl)
    rw [show 3 * (t : ℤ) + 2 + 1 = ((3 * t + 3 : ℕ) : ℤ) by push_cast; ring,
      show (-4 + 1 : ℤ) = -3 by norm_num, hluc_neg3, a11]
    linarith
  have hres := (a31 ((2 : ℤ) ^ t) (3 * (t : ℤ) + 2) (-4) (SY + (2 : ℤ) ^ t, SX + SY)
    h1 h2 r).2
  push_cast at hres ⊢
  rw [show 3 * (t : ℤ) + 2 * (r : ℤ) + 3 = 3 * (t : ℤ) + 2 + 1 + 2 * (r : ℤ) by ring,
    show 2 * (r : ℤ) - 3 = -4 + 1 + 2 * (r : ℤ) by ring]
  exact hres

private lemma a33 (r : ℕ) :
    a18 (2 ^ r - 1) (0, 0) =
      if r = 0 then (0, 0) else ((Nat.fib (2 * r - 1) : ℤ) - 1, (Nat.fib (2 * r) : ℤ)) := by
  induction r with
  | zero => simp [a18]
  | succ r ih =>
    rw [a28, Function.iterate_succ_apply', ← a28, ih]
    rcases eq_or_ne r 0 with rfl | hr
    · decide
    · simp only [hr, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, a27]
      have hf1 : (Nat.fib (2 * r + 1) : ℤ) =
          (Nat.fib (2 * r) : ℤ) + (Nat.fib (2 * r - 1) : ℤ) := by
        have h : 2 * r + 1 = (2 * r - 1) + 2 := by omega
        rw [h, Nat.fib_add_two]
        have h2 : 2 * r - 1 + 1 = 2 * r := by omega
        rw [h2]
        push_cast
        ring
      have hf2 : (Nat.fib (2 * (r + 1)) : ℤ) =
          (Nat.fib (2 * r + 1) : ℤ) + (Nat.fib (2 * r) : ℤ) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.fib_add_two]
        push_cast
        ring
      have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [hsub]
      ext <;> simp <;> linarith

private lemma a34 {r : ℕ} (hr : 1 ≤ r) : (b (2 ^ r - 1) : ℤ) = (Nat.fib (2 * r) : ℤ) := by
  rw [a23, a33, if_neg (by omega)]

private lemma a35 (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
  exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)

private lemma a36 {k : ℕ} (hk : 2 ≤ k) :
    (Nat.fib k : ℤ) = (Nat.fib (k - 1) : ℤ) + (Nat.fib (k - 2) : ℤ) := by
  have h := a35 (k - 2)
  have h1 : k - 2 + 2 = k := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  rwa [h1, h2] at h

private lemma a37 {n : ℕ} (hn : 1 ≤ n) :
    (b (2 ^ (n + 1) - 2) : ℤ) = 2 * (Nat.fib (2 * n) : ℤ) := by
  have hsum := a32 0 n hn
  simp only [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, add_zero,
    Nat.cast_zero, mul_zero, zero_add] at hsum
  have h1 : a10 (2 * (n : ℤ) + 3) + a10 (2 * (n : ℤ) - 3) =
      2 * (a10 (2 * (n : ℤ) + 1) + a10 (2 * (n : ℤ) - 1)) := by
    simpa [show (2 * (n : ℤ) - 3) + 6 = 2 * (n : ℤ) + 3 by ring,
      show (2 * (n : ℤ) - 3) + 4 = 2 * (n : ℤ) + 1 by ring,
      show (2 * (n : ℤ) - 3) + 2 = 2 * (n : ℤ) - 1 by ring] using
      a15 (2 * (n : ℤ) - 3)
  have h2 : a10 (2 * (n : ℤ) + 1) + a10 (2 * (n : ℤ) - 1) = 5 * (Nat.fib (2 * n) : ℤ) := by
    rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) by omega,
      a11, a11]
    have ha := a14 (2 * n)
    have hb := a14 (2 * n - 2)
    have hidx1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    have hidx2 : 2 * n - 2 + 2 = 2 * n := by omega
    rw [hidx1, hidx2] at hb
    have hfib1 := a35 (2 * n)
    have hfib2 := a35 (2 * n - 1)
    have hfib3 := a35 (2 * n - 2)
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at hfib2
    rw [hidx1, hidx2] at hfib3
    linarith
  linarith

private lemma a38 (b : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 b, f i = ∑ k ∈ Finset.range b, f (k + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), Finset.sum_range_succ, ih]

private lemma a39 (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℤ) ^ (2 * k + 1) * a10 (2 * (n : ℤ) - 2 * (k : ℤ) - 3) =
      -2 * (Nat.fib (2 * n) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range n,
            (2 : ℤ) ^ (2 * (k + 1) + 1) * a10 (2 * ((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          4 * ∑ k ∈ Finset.range n,
            (2 : ℤ) ^ (2 * k + 1) * a10 (2 * (n : ℤ) - 2 * (k : ℤ) - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring_nf
    rw [hshift, ih]
    simp only [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    norm_num
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · have hluc : a10 (2 * ((n : ℤ) + 1) - 3) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 2) : ℤ) := by
        rw [show 2 * ((n : ℤ) + 1) - 3 = ((2 * n - 1 : ℕ) : ℤ) by omega]
        change (a9 (2 * n - 1) : ℤ) = _
        have h := a14 (2 * n - 2)
        have h1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
        have h2 : 2 * n - 2 + 2 = 2 * n := by omega
        rwa [h1, h2] at h
      have hfib_prev := a36 (by omega : 2 ≤ 2 * n)
      have hfib1 : (Nat.fib (2 * n + 1) : ℤ) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 1) : ℤ) := by
        have h := a35 (2 * n - 1)
        rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
      have hfib2 : (Nat.fib (2 * (n + 1)) : ℤ) =
          (Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n) : ℤ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        exact a35 (2 * n)
      rw [hluc]
      linarith

private lemma a40 (m : ℕ) :
    ∑ k ∈ Finset.range m, (4 : ℤ) ^ (k + 1) * a10 (2 * (m : ℤ) - 2 * (k : ℤ) - 3) =
      -4 * (Nat.fib (2 * m) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range m,
            (4 : ℤ) ^ ((k + 1) + 1) * a10 (2 * ((m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          4 * ∑ k ∈ Finset.range m,
            (4 : ℤ) ^ (k + 1) * a10 (2 * (m : ℤ) - 2 * (k : ℤ) - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      rw [pow_succ']
      ring_nf
    rw [hshift, ih]
    simp only [zero_add, pow_one, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rcases eq_or_ne m 0 with rfl | hm
    · decide
    · have hluc : a10 (2 * ((m : ℤ) + 1) - 3) =
          (Nat.fib (2 * m) : ℤ) + (Nat.fib (2 * m - 2) : ℤ) := by
        rw [show 2 * ((m : ℤ) + 1) - 3 = ((2 * m - 1 : ℕ) : ℤ) by omega]
        change (a9 (2 * m - 1) : ℤ) = _
        have h := a14 (2 * m - 2)
        have h1 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
        have h2 : 2 * m - 2 + 2 = 2 * m := by omega
        rwa [h1, h2] at h
      have hfib_prev := a36 (by omega : 2 ≤ 2 * m)
      have hfib1 : (Nat.fib (2 * m + 1) : ℤ) =
          (Nat.fib (2 * m) : ℤ) + (Nat.fib (2 * m - 1) : ℤ) := by
        have h := a35 (2 * m - 1)
        rwa [show 2 * m - 1 + 2 = 2 * m + 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega] at h
      have hfib2 : (Nat.fib (2 * (m + 1)) : ℤ) =
          (Nat.fib (2 * m + 1) : ℤ) + (Nat.fib (2 * m) : ℤ) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        exact a35 (2 * m)
      rw [hluc]
      linarith

private lemma a41 (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib (m + 1) : ℤ) * (Nat.fib m : ℤ) - (Nat.fib m : ℤ) ^ 2 =
      (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf := a35 m
    have hpow : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by rw [pow_succ]; ring
    rw [hf, hpow, ← ih]
    ring

private lemma a42 (m : ℕ) :
    (Nat.fib (2 * m) : ℤ) = (Nat.fib m : ℤ) * (2 * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h := Nat.fib_add (m - 1) m
    have hidx1 : m - 1 + m + 1 = 2 * m := by omega
    have hidx2 : m - 1 + 1 = m := by omega
    rw [hidx1, hidx2] at h
    have hprev := a36 (by omega : 2 ≤ m + 1)
    have heq1 : m + 1 - 1 = m := by omega
    have heq2 : m + 1 - 2 = m - 1 := by omega
    rw [heq1, heq2] at hprev
    have hq : (Nat.fib (2 * m) : ℤ) =
        (Nat.fib (m - 1) : ℤ) * (Nat.fib m : ℤ) + (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast h
    have hsub : (Nat.fib (m - 1) : ℤ) = (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ) := by linarith
    rw [hq, hsub]
    ring

private lemma a43 (m : ℕ) :
    5 * (a m : ℤ) = (Nat.fib (3 * m + 1) : ℤ) - (-1 : ℤ) ^ m * (Nat.fib (m + 2) : ℤ) := by
  have h3m : (Nat.fib (3 * m + 1) : ℤ) =
      (Nat.fib (2 * m) : ℤ) * (Nat.fib m : ℤ) +
        (Nat.fib (2 * m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
    have h := Nat.fib_add (2 * m) m
    rw [show 2 * m + m + 1 = 3 * m + 1 by omega] at h
    exact_mod_cast h
  have h2m1 : (Nat.fib (2 * m + 1) : ℤ) =
      (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 := by
    have h := Nat.fib_add m m
    rw [show m + m + 1 = 2 * m + 1 by omega] at h
    have hq : (Nat.fib (2 * m + 1) : ℤ) =
        (Nat.fib m : ℤ) * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast h
    linarith [sq (Nat.fib m : ℤ), sq (Nat.fib (m + 1) : ℤ)]
  have hfm2 := a35 m
  have hsq := a41 m
  have h2m := a42 m
  have ha : (a m : ℤ) = (Nat.fib m : ℤ) ^ 2 * (Nat.fib (m + 1) : ℤ) := by
    unfold a; push_cast; ring
  rw [ha, h3m, h2m, h2m1, hfm2, ← hsq]
  ring

private lemma a44 (m : ℕ) : c m = a m := by
  suffices h5 : 5 * (c m : ℤ) = 5 * (a m : ℤ) by omega
  by_cases hm : m % 2 = 1
  · set n := m / 2
    have hm_eq : m = 2 * n + 1 := by omega
    rw [hm_eq]
    simp only [c, show (2 * n + 1) % 2 = 1 by omega, ↓reduceIte,
      show (2 * n + 1) / 2 = n by omega]
    push_cast
    rw [a34 (by omega : 1 ≤ n + 1), show 2 * (n + 1) = 2 * n + 2 by omega]
    rw [mul_add, Finset.mul_sum]
    have hinner : ∀ i ∈ Finset.Icc 1 n,
        5 * ∑ j ∈ Finset.Icc 1 (4 ^ i / 2), (b (2 ^ (n + i + 1) - 4 ^ i + j - 1) : ℤ) =
          (a9 (2 * n + 4 * i + 2) : ℤ) +
            (2 : ℤ) ^ (2 * i - 1) * a10 (2 * (n : ℤ) - 2 * (i : ℤ) - 1) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hhalf : 4 ^ i / 2 = 2 ^ (2 * i - 1) := by
        rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by decide)
      rw [hhalf, a38]
      have hcongr : ∑ u ∈ Finset.range (2 ^ (2 * i - 1)),
            (b (2 ^ (n + i + 1) - 4 ^ i + (u + 1) - 1) : ℤ) =
          ∑ u ∈ Finset.range (2 ^ (2 * i - 1)),
            (b (2 ^ (2 * i - 1) * (2 ^ (n + 1 - i + 1) - 2) + u) : ℤ) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        have hmul : 2 ^ (2 * i - 1) * (2 ^ (n + 1 - i + 1) - 2) =
            2 ^ (n + i + 1) - 4 ^ i := by
          rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_succ, h4i]
          have h1 : 2 * i - 1 + (n + 1 - i + 1) = n + i + 1 := by omega
          have h2 : 2 * i - 1 + 1 = 2 * i := by omega
          rw [h1, h2]
        rw [hmul]
        have heq : 2 ^ (n + i + 1) - 4 ^ i + (u + 1) - 1 = 2 ^ (n + i + 1) - 4 ^ i + u := by
          omega
        rw [heq]
      rw [hcongr, a32 (2 * i - 1) (n + 1 - i) (by omega)]
      have he1 : 3 * ((2 * i - 1 : ℕ) : ℤ) + 2 * ((n + 1 - i : ℕ) : ℤ) + 3 =
          ((2 * n + 4 * i + 2 : ℕ) : ℤ) := by
        have h2i : 1 ≤ 2 * i := by omega
        have hle : i ≤ n + 1 := by omega
        push_cast [h2i, hle]
        omega
      have he2 : 2 * ((n + 1 - i : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 2 * (i : ℤ) - 1 := by
        have : i ≤ n + 1 := by omega
        push_cast [this]
        omega
      rw [he1, he2, a11]
    have houter :
        ∑ i ∈ Finset.Icc 1 n, 5 * ∑ j ∈ Finset.Icc 1 (4 ^ i / 2),
            (b (2 ^ (n + i + 1) - 4 ^ i + j - 1) : ℤ) =
          ∑ i ∈ Finset.Icc 1 n, ((a9 (2 * n + 4 * i + 2) : ℤ) +
            (2 : ℤ) ^ (2 * i - 1) * a10 (2 * (n : ℤ) - 2 * (i : ℤ) - 1)) :=
      Finset.sum_congr rfl hinner
    rw [houter, Finset.sum_add_distrib, a38, a38]
    have hA : ∑ k ∈ Finset.range n, (a9 (2 * n + 4 * (k + 1) + 2) : ℤ) =
        (Nat.fib (6 * n + 4) : ℤ) - (Nat.fib (2 * n + 4) : ℤ) := by
      have h := a16 (2 * n + 4) n
      have hidx : 2 * n + 4 + 4 * n = 6 * n + 4 := by omega
      rw [hidx] at h
      rw [← h]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring_nf
    have hB : ∑ k ∈ Finset.range n,
          (2 : ℤ) ^ (2 * (k + 1) - 1) * a10 (2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1) =
        -2 * (Nat.fib (2 * n) : ℤ) := by
      have h := a39 n
      rw [← h]
      refine Finset.sum_congr rfl ?_
      intro k _
      have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have he2 : 2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 2 * (k : ℤ) - 3 := by
        push_cast; ring
      rw [he1, he2]
    rw [hA, hB, a43 (2 * n + 1)]
    have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow, show 3 * (2 * n + 1) + 1 = 6 * n + 4 by omega,
      show 2 * n + 1 + 2 = 2 * n + 3 by omega]
    have hf24 := a35 (2 * n + 2)
    have hf22 := a35 (2 * n)
    have hf23 := a35 (2 * n + 1)
    linarith
  · set n := m / 2
    have hm_eq : m = 2 * n := by omega
    rw [hm_eq]
    rcases eq_or_ne n 0 with hn0 | hn
    · rw [hn0]
      simp [c, a, b, bLoop]
    · simp only [c, show 2 * n % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show 2 * n / 2 = n by omega]
      push_cast
      rw [a37 (by omega : 1 ≤ n), mul_add, Finset.mul_sum]
      have hinner : ∀ i ∈ Finset.Icc 1 (n - 1),
          5 * ∑ j ∈ Finset.Icc 1 (4 ^ i), (b (2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1) : ℤ) =
            (a9 (2 * n + 4 * i + 3) : ℤ) +
              (2 : ℤ) ^ (2 * i) * a10 (2 * (n : ℤ) - 2 * (i : ℤ) - 3) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have h4i : 4 ^ i = 2 ^ (2 * i) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4i, a38]
        have hcongr : ∑ u ∈ Finset.range (2 ^ (2 * i)),
              (b (2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + (u + 1) - 1) : ℤ) =
            ∑ u ∈ Finset.range (2 ^ (2 * i)),
              (b (2 ^ (2 * i) * (2 ^ (n - i + 1) - 2) + u) : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro u _
          have hmul : 2 ^ (2 * i) * (2 ^ (n - i + 1) - 2) =
              2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) := by
            rw [Nat.mul_sub_left_distrib, ← pow_add, mul_comm _ 2]
            have h1 : 2 * i + (n - i + 1) = n + i + 1 := by omega
            rw [h1]
          rw [hmul]
          have heq : 2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + (u + 1) - 1 =
              2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + u := by
            omega
          rw [heq]
        rw [hcongr, a32 (2 * i) (n - i) (by omega)]
        have he1 : 3 * ((2 * i : ℕ) : ℤ) + 2 * ((n - i : ℕ) : ℤ) + 3 =
            ((2 * n + 4 * i + 3 : ℕ) : ℤ) := by
          have : i ≤ n := by omega
          push_cast [this]
          omega
        have he2 : 2 * ((n - i : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 2 * (i : ℤ) - 3 := by
          have : i ≤ n := by omega
          push_cast [this]
          omega
        rw [he1, he2, a11]
      have houter :
          ∑ i ∈ Finset.Icc 1 (n - 1), 5 * ∑ j ∈ Finset.Icc 1 (4 ^ i),
              (b (2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1) : ℤ) =
            ∑ i ∈ Finset.Icc 1 (n - 1), ((a9 (2 * n + 4 * i + 3) : ℤ) +
              (2 : ℤ) ^ (2 * i) * a10 (2 * (n : ℤ) - 2 * (i : ℤ) - 3)) :=
        Finset.sum_congr rfl hinner
      rw [houter, Finset.sum_add_distrib, a38, a38]
      have hA : ∑ k ∈ Finset.range (n - 1), (a9 (2 * n + 4 * (k + 1) + 3) : ℤ) =
          (Nat.fib (6 * n + 1) : ℤ) - (Nat.fib (2 * n + 5) : ℤ) := by
        have h := a16 (2 * n + 5) (n - 1)
        have hidx : 2 * n + 5 + 4 * (n - 1) = 6 * n + 1 := by omega
        rw [hidx] at h
        rw [← h]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring_nf
      have hB : ∑ k ∈ Finset.range (n - 1),
            (2 : ℤ) ^ (2 * (k + 1)) * a10 (2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          -4 * (Nat.fib (2 * n - 2) : ℤ) := by
        have h := a40 (n - 1)
        have hidx : 2 * (n - 1) = 2 * n - 2 := by omega
        rw [hidx] at h
        rw [← h]
        refine Finset.sum_congr rfl ?_
        intro k _
        have h2pow : (2 : ℤ) ^ (2 * (k + 1)) = (4 : ℤ) ^ (k + 1) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
        have he2 : 2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3 =
            2 * ((n - 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 3 := by
          have : 1 ≤ n := by omega
          push_cast [this]
          ring
        rw [h2pow, he2]
      rw [hA, hB, a43 (2 * n)]
      have hpow : (-1 : ℤ) ^ (2 * n) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow, one_mul, show 3 * (2 * n) + 1 = 6 * n + 1 by omega]
      have hf25 := a35 (2 * n + 3)
      have hf24 := a35 (2 * n + 2)
      have hf23 := a35 (2 * n + 1)
      have hf22 := a35 (2 * n)
      have hf21 : (Nat.fib (2 * n + 1) : ℤ) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 1) : ℤ) := by
        have h := a35 (2 * n - 1)
        rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
      have hf20 := a36 (by omega : 2 ≤ 2 * n)
      linarith

theorem a45 :
    (∀ m : ℕ, c m = a m) ∧
    (∀ M : ℕ, ((List.range M).flatMap indices).Nodup) :=
  ⟨a44, a8⟩

end OMA.P_mo_463359

theorem OMA.solution : type_of% @OMA.S_mo_463359.main :=
  OMA.P_mo_463359.a45
