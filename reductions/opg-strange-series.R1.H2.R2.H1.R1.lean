-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_opg_strange_series_R1_H2_R2

/-!
Lifts `opg-strange-series.R1.H2.R2.H1` from mod 256 to mod 4096 and reduces `n >= 1000`
descent under `f` to the shortcut parity density bound `27 * o_T(j) <= 17 * j`, while isolating
the 60 classes modulo 4096 certified in at most 12 shortcut steps as `H1`.
-/

namespace OMA.R_opg_strange_series_R1_H2_R2_H1_R1

open OMA.S_opg_strange_series Function Finset

private lemma shortcut_prefix_bound (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n j : ℕ) (hge : ∀ i ≤ j, n ≤ T^[i] n) :
    2 ^ j * n ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * T^[j] n ≤
      (3 * n + 1) ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun i hi => hge i (Nat.le_succ_of_le hi))
    let o := ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card
    have hnot : j ∉ Finset.range j := by simp
    have hstep : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
    by_cases hodd : T^[j] n % 2 = 1
    · have ho : ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card = o + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd, Finset.card_insert_of_notMem]
        simp [hnot]
      rw [ho, hstep, hT, if_neg (by omega : T^[j] n % 2 ≠ 0)]
      have hhalf : 2 * ((3 * T^[j] n + 1) / 2) = 3 * T^[j] n + 1 := by omega
      have hmul : n * (3 * T^[j] n + 1) ≤ (3 * n + 1) * T^[j] n := by
        nlinarith [hge j (Nat.le_succ j)]
      calc
        2 ^ (j + 1) * n ^ (o + 1) * ((3 * T^[j] n + 1) / 2)
            = 2 ^ j * n ^ o * (n * (2 * ((3 * T^[j] n + 1) / 2))) := by rw [pow_succ, pow_succ]; ring
        _ = 2 ^ j * n ^ o * (n * (3 * T^[j] n + 1)) := by rw [hhalf]
        _ ≤ 2 ^ j * n ^ o * ((3 * n + 1) * T^[j] n) := Nat.mul_le_mul_left _ hmul
        _ = (3 * n + 1) * (2 ^ j * n ^ o * T^[j] n) := by ring
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ o * n) := Nat.mul_le_mul_left _ ih'
        _ = (3 * n + 1) ^ (o + 1) * n := by rw [pow_succ]; ring
    · have hev : T^[j] n % 2 = 0 := by omega
      have ho : ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card = o := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hodd]
      rw [ho, hstep, hT, if_pos hev]
      have hhalf : 2 * (T^[j] n / 2) = T^[j] n := by omega
      calc
        2 ^ (j + 1) * n ^ o * (T^[j] n / 2) = 2 ^ j * n ^ o * T^[j] n := by
          rw [pow_succ]
          calc
            2 ^ j * 2 * n ^ o * (T^[j] n / 2) = 2 ^ j * n ^ o * (2 * (T^[j] n / 2)) := by ring
            _ = 2 ^ j * n ^ o * T^[j] n := by rw [hhalf]
        _ ≤ (3 * n + 1) ^ o * n := ih'

private lemma pow17_base : 3001 ^ 17 < 2 ^ 27 * 1000 ^ 17 := by decide

private lemma shortcut_ratio_of_linear_27_17 {j o : ℕ} (hj : 1 ≤ j) (hlin : 27 * o ≤ 17 * j) :
    3001 ^ o < 2 ^ j * 1000 ^ o := by
  by_cases ho : o = 0
  · subst o
    simpa using Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)
  · have hbase := Nat.pow_lt_pow_left pow17_base ho
    have hpow2 : 2 ^ (27 * o) ≤ 2 ^ (17 * j) := Nat.pow_le_pow_right (by decide) hlin
    have hmain : 3001 ^ (17 * o) < (2 ^ j * 1000 ^ o) ^ 17 := by
      calc
        3001 ^ (17 * o) < (2 ^ 27 * 1000 ^ 17) ^ o := by simpa [pow_mul] using hbase
        _ = 2 ^ (27 * o) * 1000 ^ (17 * o) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ 2 ^ (17 * j) * 1000 ^ (17 * o) := Nat.mul_le_mul_right _ hpow2
        _ = (2 ^ j * 1000 ^ o) ^ 17 := by
          calc
            2 ^ (17 * j) * 1000 ^ (17 * o) = (2 ^ j) ^ 17 * (1000 ^ o) ^ 17 := by
              rw [Nat.mul_comm 17 j, Nat.mul_comm 17 o, ← pow_mul, ← pow_mul]
            _ = (2 ^ j * 1000 ^ o) ^ 17 := by rw [← mul_pow]
    by_contra! hle
    have hpowle := Nat.pow_le_pow_left hle 17
    have hpowle' : (2 ^ j * 1000 ^ o) ^ 17 ≤ 3001 ^ (17 * o) := by
      calc
        (2 ^ j * 1000 ^ o) ^ 17 ≤ (3001 ^ o) ^ 17 := hpowle
        _ = 3001 ^ (17 * o) := by rw [← pow_mul, Nat.mul_comm o 17]
    exact (not_le_of_gt hmain) hpowle'

private lemma f_shortcut_step (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {x : ℕ} (hx : 1 < x) :
    ∃ k : ℕ, f^[k] x = T x := by
  by_cases he : x % 2 = 0
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one, hT, if_pos he]
    have hne1 : x ≠ 1 := by omega
    have hn1 : x % 2 ≠ 1 := by omega
    simp [f, hne1, hn1]
  · have ho : x % 2 = 1 := by omega
    refine ⟨2, ?_⟩
    change f (f x) = T x
    have hne1 : x ≠ 1 := by omega
    have hfx : f x = 3 * x + 1 := by simp [f, hne1, ho]
    have h31 : 3 * x + 1 ≠ 1 := by omega
    have h3m : (3 * x + 1) % 2 ≠ 1 := by omega
    rw [hfx, hT, if_neg he, f, if_neg h31, if_neg h3m]

private lemma descent_of_shortcut {n j : ℕ} (hn : 1000 ≤ n) (hj : 1 ≤ j)
    (hlin : 27 * ((Finset.range j).filter (fun i =>
      (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)).card ≤ 17 * j) :
    ∃ k : ℕ, f^[k] n < n := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  let o := ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card
  have hlin' : 27 * o ≤ 17 * j := hlin
  have hratio := shortcut_ratio_of_linear_27_17 hj hlin'
  have hdrop : ∃ i : ℕ, T^[i] n < n := by
    by_contra! hge
    have hpb := shortcut_prefix_bound T hT n j (fun i _ => hge i)
    have hstep1 : 2 ^ j * n ^ o * n ≤ (3 * n + 1) ^ o * n :=
      le_trans (Nat.mul_le_mul_left _ (hge j)) hpb
    have hstep2 : 2 ^ j * n ^ o ≤ (3 * n + 1) ^ o :=
      Nat.le_of_mul_le_mul_right hstep1 (by omega : 0 < n)
    have hlinN : 1000 * (3 * n + 1) ≤ 3001 * n := by omega
    have hp := Nat.pow_le_pow_left hlinN o
    have hcontr : 2 ^ j * 1000 ^ o * n ^ o ≤ 3001 ^ o * n ^ o := by
      calc
        2 ^ j * 1000 ^ o * n ^ o = 1000 ^ o * (2 ^ j * n ^ o) := by ring
        _ ≤ 1000 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ hstep2
        _ = (1000 * (3 * n + 1)) ^ o := by rw [mul_pow]
        _ ≤ (3001 * n) ^ o := hp
        _ = 3001 ^ o * n ^ o := by rw [mul_pow]
    have hpos : 0 < n ^ o := by positivity
    have hstrict := Nat.mul_lt_mul_of_pos_right hratio hpos
    omega
  by_contra! hge_f
  have hreach : ∀ i : ℕ, ∃ k : ℕ, f^[k] n = T^[i] n := by
    intro i
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      have hgt : 1 < T^[i] n := by
        have := hge_f k
        omega
      obtain ⟨d, hd⟩ := f_shortcut_step T hT hgt
      refine ⟨d + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hd, Function.iterate_succ_apply']
  obtain ⟨i, hi⟩ := hdrop
  obtain ⟨k, hk⟩ := hreach i
  have hfk := hge_f k
  omega

private lemma small_filter_ok :
    (List.range 1000).all (fun m =>
      if 1 < m ∧ m % 3 = 0 ∧ m % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ)
      then decide (m ∈ ([27, 111, 159, 231, 255, 303, 327, 411, 423, 447, 495, 507, 543, 603, 615, 639, 795, 879, 927, 999] : List ℕ))
      else true) = true := by
  decide +kernel

private lemma small_descent_ok :
    ([27, 111, 159, 231, 255, 303, 327, 411, 423, 447, 495, 507, 543, 603, 615, 639, 795, 879, 927, 999] : List ℕ).all (fun m =>
      (List.range 97).any (fun k => decide (f^[k] m < m))) = true := by
  decide +kernel

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 4096 ∈ ([231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 12 ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 1000 ≤ n → n % 3 = 0 →
    n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
    n % 4096 ∉ ([231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R2.H1 := by
  intro h1 h2 n hn hmod h256
  by_cases hbound : n < 1000
  · have hmem_rng : n ∈ List.range 1000 := List.mem_range.mpr hbound
    have hall := List.all_eq_true.mp small_filter_ok n hmem_rng
    have hcond : 1 < n ∧ n % 3 = 0 ∧ n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) := ⟨hn, hmod, h256⟩
    rw [if_pos hcond] at hall
    have hsmall : n ∈ ([27, 111, 159, 231, 255, 303, 327, 411, 423, 447, 495, 507, 543, 603, 615, 639, 795, 879, 927, 999] : List ℕ) := of_decide_eq_true hall
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp small_descent_ok n hsmall)
    exact ⟨k, of_decide_eq_true hk⟩
  · have hge : 1000 ≤ n := by omega
    by_cases hf : n % 4096 ∈ ([231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071] : List ℕ)
    · obtain ⟨j, hj, _, hlin⟩ := h1 n hf
      exact descent_of_shortcut hge hj hlin
    · obtain ⟨j, hj, hlin⟩ := h2 n hge hmod h256 hf
      exact descent_of_shortcut hge hj hlin

end OMA.R_opg_strange_series_R1_H2_R2_H1_R1
