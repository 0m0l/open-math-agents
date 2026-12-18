import OMAStatements.S_oeis_a124758
import Mathlib

namespace P

open OMA.S_oeis_a124758

def D (p : ℕ) (P : List ℕ) : ℕ := (List.zipWith (fun x y => y - x) (p :: P) P).prod

lemma D_shift (P : List ℕ) : ∀ p c, D (p + c) (P.map (· + c)) = D p P := by
  induction P <;> intro p c <;> simp_all [D, Nat.add_sub_add_right]

lemma a_eq_D (k : ℕ) : a k = D 0 (onePos k) := by
  simp [a, comp, D, List.prod_reverse]

def pos (d : List ℕ) : List ℕ :=
  ((List.range d.length).filter (fun i => d.getD i 0 = 1)).map (· + 1)

lemma P2 (b n : ℕ) (hb : b < 2) (h : b ≠ 0 ∨ n ≠ 0) :
    onePos (b + 2 * n) = (if b = 1 then [1] else []) ++ (onePos n).map (· + 1) := by
  show pos _ = _ ++ (pos _).map _
  rw [Nat.digits_add 2 one_lt_two b n hb h]
  unfold pos
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  split_ifs <;> simp_all [List.map_map, Function.comp_def]

lemma onePos_K (f j : ℕ) :
    onePos (2 ^ f * (2 * j + 1)) = (f + 1) :: (onePos j).map (· + (f + 1)) := by
  induction f with
  | zero => rw [pow_zero, one_mul, add_comm, P2 1 j (by omega) (by omega)]; simp
  | succ f ih =>
    rw [show 2 ^ (f + 1) * (2 * j + 1) = 0 + 2 * (2 ^ f * (2 * j + 1)) by ring,
      P2 0 _ (by omega) (by right; positivity), ih]
    simp [Function.comp_def, add_assoc]

lemma a_zero : a 0 = 1 := by simp [a_eq_D, onePos, D]

lemma K (f j : ℕ) : a (2 ^ f * (2 * j + 1)) = (f + 1) * a j := by
  rw [a_eq_D, onePos_K, a_eq_D j, ← D_shift (onePos j) 0 (f + 1)]; simp [D]

lemma decomp {n : ℕ} (hn : 0 < n) : ∃ f j, n = 2 ^ f * (2 * j + 1) := by
  obtain ⟨f, _, ⟨j, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'; exact ⟨f, j, rfl⟩

lemma V (f j : ℕ) : padicValNat 2 (2 ^ f * (2 * j + 1)) = f := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), Nat.add_zero]

theorem p1 (n : ℕ) : a (2 * n + 1) = a n := by simpa using K 0 n

theorem p2 (n : ℕ) (hn : 0 < n) :
    (a (2 * n) : ℚ) = (1 + 1 / (padicValNat 2 (2 * n) : ℚ)) * a n ∧
    (a (2 * n) : ℤ) = 2 * a n + a (n - 2 ^ padicValNat 2 n) - a (2 * n - 2 ^ padicValNat 2 n) := by
  obtain ⟨f, j, rfl⟩ := decomp hn
  rw [V, show 2 ^ f * (2 * j + 1) - 2 ^ f = 2 ^ (f + 1) * j from Nat.sub_eq_of_eq_add (by ring),
    show 2 * (2 ^ f * (2 * j + 1)) - 2 ^ f = 2 ^ f * (2 * (2 * j) + 1) from
      Nat.sub_eq_of_eq_add (by ring),
    show 2 * (2 ^ f * (2 * j + 1)) = 2 ^ (f + 1) * (2 * j + 1) by ring, V, K, K, K]
  refine ⟨by push_cast; field_simp, ?_⟩
  rcases j.eq_zero_or_pos with rfl | hj
  · simp [a_zero]; ring
  · obtain ⟨g, i, rfl⟩ := decomp hj
    rw [show 2 ^ (f + 1) * (2 ^ g * (2 * i + 1)) = 2 ^ (f + 1 + g) * (2 * i + 1) by ring,
      show 2 * (2 ^ g * (2 * i + 1)) = 2 ^ (g + 1) * (2 * i + 1) by ring, K, K, K]
    push_cast; ring

theorem p3 (n : ℕ) : a (4 * n + 2) = 2 * a n ∧ (a (4 * n) : ℤ) = 2 * a (2 * n) - a n := by
  refine ⟨by rw [show 4 * n + 2 = 2 ^ 1 * (2 * n + 1) by ring, K], ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [a_zero]
  · obtain ⟨f, j, rfl⟩ := decomp hn
    rw [show 4 * (2 ^ f * (2 * j + 1)) = 2 ^ (f + 2) * (2 * j + 1) by ring,
      show 2 * (2 ^ f * (2 * j + 1)) = 2 ^ (f + 1) * (2 * j + 1) by ring, K, K, K]
    push_cast; ring

lemma sum_split (g : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), g k = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

theorem p4 (n : ℕ) : ((∑ k ∈ Finset.range (2 ^ n), a k : ℕ) : ℤ) = A001519 (n + 1) := by
  have e (k : ℕ) : (a (2 * (2 * k)) : ℤ) + a (2 * (2 * k + 1)) = 2 * a (2 * k) + a k := by
    rw [show 2 * (2 * k) = 4 * k by ring, show 2 * (2 * k + 1) = 4 * k + 2 by ring, (p3 k).2,
      (p3 k).1]
    push_cast; ring
  have key : ∀ n : ℕ, (∑ k ∈ Finset.range (2 ^ n), (a k : ℤ)) = A001519 (n + 1) ∧
      (∑ k ∈ Finset.range (2 ^ n), (a (2 * k) : ℤ)) = A001519 (n + 2) - A001519 (n + 1) := by
    intro n
    induction n with
    | zero => simp [a_zero, A001519]
    | succ n ih =>
      rw [pow_succ, mul_comm, sum_split, sum_split]
      simp only [p1, e, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2]
      constructor <;> simp [A001519]
      ring
  push_cast
  exact (key n).1

def c : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * c n + 1

lemma a_two_c (n : ℕ) : a (2 * c n) = 2 ^ n := by
  induction n with
  | zero => simp [c, a_zero]
  | succ n ih => rw [c, show 2 * (4 * c n + 1) = 2 ^ 1 * (2 * (2 * c n) + 1) by ring, K, ih]; ring

theorem p5 (n : ℕ) : a ((4 ^ n - 1) / 3) = A011782 n := by
  have : 3 * c n + 1 = 4 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ← ih, c]; ring
  rw [show (4 ^ n - 1) / 3 = c n by omega]
  cases n with
  | zero => simp [c, a_zero, A011782]
  | succ m => rw [c, show 4 * c m + 1 = 2 * (2 * c m) + 1 by ring, p1, a_two_c]; simp [A011782]

lemma M (k : ℕ) : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
  have : 0 < 2 ^ k := by positivity
  rw [pow_succ]; omega

lemma a_mersenne (k : ℕ) : a (2 ^ k - 1) = 1 := by
  induction k with
  | zero => exact a_zero
  | succ k ih => rw [M, p1, ih]

theorem p6 (n m : ℕ) (hn : 0 < n) : a (2 ^ m * (2 ^ n - 1)) = m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [M, K, a_mersenne, mul_one]

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a124758.main :=
  ⟨P.p1, P.p2, P.p3, P.p4, P.p5, P.p6⟩
