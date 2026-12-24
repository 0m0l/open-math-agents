import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3
-- Credit: @ilakkmanoharan
-- Isolate residue 27 and discharge every cofactor whose first maximal halving
-- run pays the debt after the common 19-step prefix and initial odd run.
-- The fixed-window witnesses of research PR #277443 discharge five further
-- cofactor classes using the shortcut parity bridge from PR #251173.
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID 0009-0008-8073-5416. OpenAI Codex assisted.

open Function CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3

private theorem count_add (x a b : ℕ) :
    ((Finset.range (a + b)).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
      ((Finset.range a).filter (fun i => collatzStep^[i] x % 2 = 0)).card +
      ((Finset.range b).filter (fun i => collatzStep^[i] (collatzStep^[a] x) % 2 = 0)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a, Function.iterate_add_apply]

private theorem step_even (x : ℕ) (h : x % 2 = 0) : collatzStep x = x / 2 :=
  if_pos (Nat.even_iff.mpr h)

private theorem step_odd (x : ℕ) (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  apply if_neg
  rw [Nat.even_iff]
  omega

private theorem count_one (x : ℕ) :
    ((Finset.range 1).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
      (if x % 2 = 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_range_one, Function.iterate_zero_apply]

private theorem advance (x j z c : ℕ) (hs : collatzStep^[j] x = z)
    (hc : ((Finset.range j).filter (fun i => collatzStep^[i] x % 2 = 0)).card = c) :
    collatzStep^[j + 1] x = collatzStep z ∧
      ((Finset.range (j + 1)).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
        c + (if z % 2 = 0 then 1 else 0) := by
  constructor
  · rw [Nat.add_comm j 1, Function.iterate_add_apply, Function.iterate_one, hs]
  · rw [count_add, count_one, hs, hc]

private theorem affine_initial (q : ℕ) :
    collatzStep^[19] (41 + 6144 * q) = 137 + 19683 * q ∧
      ((Finset.range 19).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 11 := by
  have p0 : collatzStep^[0] (41 + 6144 * q) = 41 + 6144 * q ∧
      ((Finset.range 0).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 0 := by
    simp
  have p1 : collatzStep^[1] (41 + 6144 * q) = 124 + 18432 * q ∧
      ((Finset.range 1).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 0 := by
    have h := advance _ 0 (41 + 6144 * q) _ p0.1 p0.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p2 : collatzStep^[2] (41 + 6144 * q) = 62 + 9216 * q ∧
      ((Finset.range 2).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 1 := by
    have h := advance _ 1 (124 + 18432 * q) _ p1.1 p1.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p3 : collatzStep^[3] (41 + 6144 * q) = 31 + 4608 * q ∧
      ((Finset.range 3).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 2 := by
    have h := advance _ 2 (62 + 9216 * q) _ p2.1 p2.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p4 : collatzStep^[4] (41 + 6144 * q) = 94 + 13824 * q ∧
      ((Finset.range 4).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 2 := by
    have h := advance _ 3 (31 + 4608 * q) _ p3.1 p3.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p5 : collatzStep^[5] (41 + 6144 * q) = 47 + 6912 * q ∧
      ((Finset.range 5).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 3 := by
    have h := advance _ 4 (94 + 13824 * q) _ p4.1 p4.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p6 : collatzStep^[6] (41 + 6144 * q) = 142 + 20736 * q ∧
      ((Finset.range 6).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 3 := by
    have h := advance _ 5 (47 + 6912 * q) _ p5.1 p5.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p7 : collatzStep^[7] (41 + 6144 * q) = 71 + 10368 * q ∧
      ((Finset.range 7).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 4 := by
    have h := advance _ 6 (142 + 20736 * q) _ p6.1 p6.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p8 : collatzStep^[8] (41 + 6144 * q) = 214 + 31104 * q ∧
      ((Finset.range 8).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 4 := by
    have h := advance _ 7 (71 + 10368 * q) _ p7.1 p7.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p9 : collatzStep^[9] (41 + 6144 * q) = 107 + 15552 * q ∧
      ((Finset.range 9).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 5 := by
    have h := advance _ 8 (214 + 31104 * q) _ p8.1 p8.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p10 : collatzStep^[10] (41 + 6144 * q) = 322 + 46656 * q ∧
      ((Finset.range 10).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 5 := by
    have h := advance _ 9 (107 + 15552 * q) _ p9.1 p9.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p11 : collatzStep^[11] (41 + 6144 * q) = 161 + 23328 * q ∧
      ((Finset.range 11).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 6 := by
    have h := advance _ 10 (322 + 46656 * q) _ p10.1 p10.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p12 : collatzStep^[12] (41 + 6144 * q) = 484 + 69984 * q ∧
      ((Finset.range 12).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 6 := by
    have h := advance _ 11 (161 + 23328 * q) _ p11.1 p11.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p13 : collatzStep^[13] (41 + 6144 * q) = 242 + 34992 * q ∧
      ((Finset.range 13).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 7 := by
    have h := advance _ 12 (484 + 69984 * q) _ p12.1 p12.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p14 : collatzStep^[14] (41 + 6144 * q) = 121 + 17496 * q ∧
      ((Finset.range 14).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 8 := by
    have h := advance _ 13 (242 + 34992 * q) _ p13.1 p13.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p15 : collatzStep^[15] (41 + 6144 * q) = 364 + 52488 * q ∧
      ((Finset.range 15).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 8 := by
    have h := advance _ 14 (121 + 17496 * q) _ p14.1 p14.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p16 : collatzStep^[16] (41 + 6144 * q) = 182 + 26244 * q ∧
      ((Finset.range 16).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 9 := by
    have h := advance _ 15 (364 + 52488 * q) _ p15.1 p15.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p17 : collatzStep^[17] (41 + 6144 * q) = 91 + 13122 * q ∧
      ((Finset.range 17).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 10 := by
    have h := advance _ 16 (182 + 26244 * q) _ p16.1 p16.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p18 : collatzStep^[18] (41 + 6144 * q) = 274 + 39366 * q ∧
      ((Finset.range 18).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 10 := by
    have h := advance _ 17 (91 + 13122 * q) _ p17.1 p17.2
    rw [step_odd _ (by omega), if_neg (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have p19 : collatzStep^[19] (41 + 6144 * q) = 137 + 19683 * q ∧
      ((Finset.range 19).filter (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 11 := by
    have h := advance _ 18 (274 + 39366 * q) _ p18.1 p18.2
    rw [step_even _ (by omega), if_pos (by omega)] at h
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  exact p19

private theorem odd_pair (x : ℕ) (h : x % 2 = 1) :
    collatzStep^[2] x + 1 = 3 * (x + 1) / 2 ∧
      ((Finset.range 2).filter (fun i => collatzStep^[i] x % 2 = 0)).card = 1 := by
  have he : (3 * x + 1) % 2 = 0 := by omega
  constructor
  · rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one,
      step_odd x h, step_even _ he]
    omega
  · rw [show 2 = 1 + 1 by decide, count_add, count_one, count_one, Function.iterate_one,
      step_odd x h, if_pos he, if_neg (show x % 2 ≠ 0 by omega)]

private theorem odd_run (j x u : ℕ) (hx : x + 1 = 2 ^ j * u) :
    collatzStep^[2 * j] x + 1 = 3 ^ j * u ∧
      ((Finset.range (2 * j)).filter (fun i => collatzStep^[i] x % 2 = 0)).card = j := by
  induction j generalizing x u with
  | zero => simpa using hx
  | succ j ih =>
    have hx' : x + 1 = 2 * (2 ^ j * u) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] using hx
    obtain ⟨hs, hc⟩ := odd_pair x (by omega)
    have hn : collatzStep^[2] x + 1 = 2 ^ j * (3 * u) := by
      rw [hs, hx', show 2 ^ j * (3 * u) = 3 * (2 ^ j * u) by ac_rfl]
      omega
    obtain ⟨ht, he⟩ := ih (collatzStep^[2] x) (3 * u) hn
    constructor
    · rw [show 2 * (j + 1) = 2 * j + 2 by omega, Function.iterate_add_apply, ht,
        Nat.pow_succ, Nat.mul_assoc]
    · rw [show 2 * (j + 1) = 2 + 2 * j by omega, count_add, hc, he]
      omega

private theorem even_run (j u : ℕ) :
    collatzStep^[j] (2 ^ j * u) = u ∧
      ((Finset.range j).filter (fun i => collatzStep^[i] (2 ^ j * u) % 2 = 0)).card = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let z := 2 ^ (j + 1) * u
    have hx : z = 2 * (2 ^ j * u) := by dsimp [z]; rw [Nat.pow_succ]; ac_rfl
    have he : z % 2 = 0 := by rw [hx]; omega
    have hs : collatzStep^[1] z = 2 ^ j * u := by
      rw [Function.iterate_one, step_even _ he, hx]
      omega
    change collatzStep^[j + 1] z = u ∧
      ((Finset.range (j + 1)).filter (fun i => collatzStep^[i] z % 2 = 0)).card = j + 1
    constructor
    · rw [Function.iterate_add_apply, hs, ih.1]
    · rw [Nat.add_comm j 1, count_add, count_one, if_pos he, hs, ih.2]

private theorem odd_unit (x : ℕ) (hx : 0 < x) :
    ∃ k u : ℕ, x = 2 ^ k * u ∧ u % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x % 2 = 1
    · exact ⟨0, x, by simp, h⟩
    · obtain ⟨k, u, hk, hu⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨k + 1, u, ?_, hu⟩
      rw [show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by rw [Nat.pow_succ]; ac_rfl, ← hk]
      omega

private def shortcut (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 0 then 0 else 1) + shortcutOddCount t (shortcut x)

private theorem shortcut_add_even (x k : ℕ) :
    shortcut (x + 2 * k) = shortcut x + (if x % 2 = 0 then 1 else 3) * k := by
  unfold shortcut
  rw [show (x + 2 * k) % 2 = x % 2 by omega]
  split <;> omega

private theorem shortcutOddCount_add_pow (t x k : ℕ) :
    shortcutOddCount t (x + 2 ^ t * k) = shortcutOddCount t x := by
  induction t generalizing x k with
  | zero => rfl
  | succ t ih =>
    rw [show 2 ^ (t + 1) * k = 2 * (2 ^ t * k) by rw [pow_succ]; ac_rfl]
    simp only [shortcutOddCount, show (x + 2 * (2 ^ t * k)) % 2 = x % 2 by omega,
      shortcut_add_even]
    rw [Nat.mul_left_comm (if x % 2 = 0 then 1 else 3), ih]

private abbrev evenCount (m x : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

private theorem shortcut_evenCount (t x : ℕ) : evenCount (t + shortcutOddCount t x) x = t := by
  induction t generalizing x with
  | zero => simp [shortcutOddCount, evenCount]
  | succ t ih =>
    simp only [evenCount] at ih ⊢
    by_cases hx : x % 2 = 0
    · have hs : collatzStep^[1] x = shortcut x := by
        rw [Function.iterate_one, step_even _ hx]
        simp [shortcut, hx]
      have hm : t + 1 + shortcutOddCount (t + 1) x =
          1 + (t + shortcutOddCount t (shortcut x)) := by
        simp only [shortcutOddCount, hx, if_true, Nat.zero_add]
        omega
      rw [hm, count_add, count_one, hs, ih, if_pos hx]
      omega
    · have ho : x % 2 = 1 := by omega
      have he : (3 * x + 1) % 2 = 0 := by omega
      have hs : collatzStep^[2] x = shortcut x := by
        rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one,
          step_odd x ho, step_even _ he]
        simp [shortcut, hx]
      have hm : t + 1 + shortcutOddCount (t + 1) x =
          2 + (t + shortcutOddCount t (shortcut x)) := by
        simp only [shortcutOddCount, hx, if_false]
        omega
      rw [hm, count_add, (odd_pair x ho).2, hs, ih]
      omega

private theorem ordinary_residue_witness (q : ℕ)
    (hq : q % 16 ∈ ([4, 5, 9, 11, 13] : List ℕ)) :
    ∃ m : ℕ, m ≤ 24 ∧ 27 * m + 10 ≤ 44 * evenCount m (41 + 6144 * q) := by
  have hshift : 41 + 6144 * q =
      41 + 6144 * (q % 16) + 2 ^ 15 * (3 * (q / 16)) := by omega
  have hodd : shortcutOddCount 15 (41 + 6144 * q) ≤ 9 := by
    rw [hshift, shortcutOddCount_add_pow]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h <;> rw [h] <;> decide
  refine ⟨15 + shortcutOddCount 15 (41 + 6144 * q), by omega, ?_⟩
  rw [shortcut_evenCount]
  omega

def H1 : Prop :=
  ∀ n : ℕ, 32768 ≤ n → n % 4096 ≠ 27 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823,
      1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675,
      3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 27 * m + 10 ≤ 44 * ((Finset.range m).filter
      (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card

def H2 : Prop :=
  ∀ q k u e v : ℕ, 8 ≤ q → q % 3 ≠ 2 →
    q % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ) →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H2 := by
  intro hother htail n hn hr hx h3
  by_cases h27 : n % 4096 = 27
  · let q := n / 4096
    have hrepr : n = 27 + 4096 * q := by dsimp [q]; omega
    have hy : (3 * n + 1) / 2 = 41 + 6144 * q := by omega
    by_cases hwindow : q % 16 ∈ ([4, 5, 9, 11, 13] : List ℕ)
    · obtain ⟨m, _, hm⟩ := ordinary_residue_witness q hwindow
      exact ⟨m, by simpa only [evenCount, hy] using hm⟩
    have hq : 8 ≤ q := by omega
    have hq3 : q % 3 ≠ 2 := by omega
    obtain ⟨hstart, hcount⟩ := affine_initial q
    obtain ⟨k, u, hu, huodd⟩ := odd_unit (138 + 19683 * q) (by omega)
    obtain ⟨ho, hoc⟩ := odd_run k (137 + 19683 * q) u (by omega)
    have hmono : 2 ^ k * u ≤ 3 ^ k * u :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ (3 : ℕ) by decide) k)
    obtain ⟨e, v, hv, hvodd⟩ := odd_unit (3 ^ k * u - 1) (by omega)
    have hv' : 3 ^ k * u = 2 ^ e * v + 1 := by omega
    have hpost : collatzStep^[19 + 2 * k] (41 + 6144 * q) = 2 ^ e * v := by
      rw [Nat.add_comm 19, Function.iterate_add_apply, hstart]
      omega
    have hcpost : ((Finset.range (19 + 2 * k)).filter
        (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 11 + k := by
      rw [count_add, hstart, hcount, hoc]
    obtain ⟨hev, hec⟩ := even_run e v
    have hstate : collatzStep^[(19 + 2 * k) + e] (41 + 6144 * q) = v := by
      rw [Nat.add_comm (19 + 2 * k), Function.iterate_add_apply, hpost, hev]
    have hc : ((Finset.range ((19 + 2 * k) + e)).filter
        (fun i => collatzStep^[i] (41 + 6144 * q) % 2 = 0)).card = 11 + k + e := by
      rw [count_add, hpost, hcpost, hec]
    by_cases hshort : 39 + 10 * k ≤ 17 * e
    · refine ⟨(19 + 2 * k) + e, ?_⟩
      rw [hy, hc]
      omega
    · obtain ⟨m, hm⟩ := htail q k u e v hq hq3 hwindow hu huodd hv' hvodd (by omega)
      refine ⟨((19 + 2 * k) + e) + m, ?_⟩
      rw [hy, count_add, hc, hstate]
      omega
  · exact hother n hn h27 hr hx h3

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3
