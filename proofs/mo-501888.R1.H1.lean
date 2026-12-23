import OMAReductions.R_mo_501888_R1
import Mathlib

namespace M501888

def step (n j : ℕ) (L : List ℕ) : List ℕ :=
  (L.flatMap fun v => [v, v + 4 * 5 ^ j]).filter (fun w => (n * n * w + 1) % 5 ^ (j + 1) = 0)

def S (n : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => step n j (S n j)

def good (n k : ℕ) : Bool :=
  (S n k).isEmpty && (List.range k).all (fun j => j == 0 || (S n j).all (fun v => n * n * v + 1 != 5 ^ j))

def cert (n : ℕ) : Bool := n % 5 == 0 || (List.range 11).any (good n)

theorem cert_all : ∀ n < 1001, 2 ≤ n → cert n = true := by
  decide +kernel


theorem split (N j : ℕ) (a : ℕ → ℕ) (hj : j ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) =
      ∑ i ∈ Finset.Ioc 0 (N - j), a i * 5 ^ (N - i) + ∑ i ∈ Finset.Ioc (N - j) N, a i * 5 ^ (N - i) := by
  rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le (N - j)) (Nat.sub_le N j)]
  rfl

theorem split_dvd (N j : ℕ) (a : ℕ → ℕ) (hj : j ≤ N) :
    5 ^ j ∣ ∑ i ∈ Finset.Ioc 0 (N - j), a i * 5 ^ (N - i) := by
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_Ioc] at hi
  exact Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) _

theorem t_succ (N j : ℕ) (a : ℕ → ℕ) (hj : j < N) :
    ∑ i ∈ Finset.Ioc (N - (j + 1)) N, a i * 5 ^ (N - i) =
      ∑ i ∈ Finset.Ioc (N - j) N, a i * 5 ^ (N - i) + a (N - j) * 5 ^ j := by
  rw [← Finset.sum_Ioc_consecutive _ (show N - (j + 1) ≤ N - j by omega) (Nat.sub_le N j)]
  have h1 : N - j = (N - (j + 1)) + 1 := by omega
  have h2 : Finset.Ioc (N - (j + 1)) (N - j) = {N - j} := by
    rw [h1, Nat.Ioc_succ_singleton]
  rw [h2, Finset.sum_singleton, add_comm, show N - (N - j) = j by omega]

theorem mem_S (N n : ℕ) (a : ℕ → ℕ) (ha : ∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4)
    (heq : n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) + 1 = 5 ^ N) :
    ∀ j ≤ N, ∑ i ∈ Finset.Ioc (N - j) N, a i * 5 ^ (N - i) ∈ S n j := by
  have hc : ∀ j ≤ N, (n * n * ∑ i ∈ Finset.Ioc (N - j) N, a i * 5 ^ (N - i) + 1) % 5 ^ j = 0 := by
    intro j hj
    apply Nat.mod_eq_zero_of_dvd
    rw [split N j a hj, mul_add] at heq
    have h5 : 5 ^ j ∣ 5 ^ N := pow_dvd_pow 5 hj
    have hP : 5 ^ j ∣ n ^ 2 * ∑ i ∈ Finset.Ioc 0 (N - j), a i * 5 ^ (N - i) :=
      Dvd.dvd.mul_left (split_dvd N j a hj) _
    rw [← heq, add_assoc] at h5
    rw [sq] at h5 hP
    exact (Nat.dvd_add_right hP).mp h5
  intro j
  induction j with
  | zero => intro _; simp [S]
  | succ j ih =>
    intro hj
    rw [t_succ N j a (by omega)]
    simp only [S, step, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨_, ih (by omega), ?_⟩, ?_⟩
    · have hm : N - j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases ha _ hm with h | h <;> simp [h]
    · have := hc (j + 1) hj
      rw [t_succ N j a (by omega)] at this
      simpa using this

theorem main_H1 : ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 2 ≤ n → n ≤ 1000 →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → False := by
  intro N n a hN hn2 hn ha heq0
  have hpos : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have heq : n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) + 1 = 5 ^ N := by omega
  have hc := cert_all n (by omega) hn2
  simp only [cert, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hc
  rcases hc with h5 | ⟨k, hk, hg⟩
  · have h1 : 5 ∣ 5 ^ N := dvd_pow_self 5 hN.ne'
    have h2 : 5 ∣ n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) :=
      Dvd.dvd.mul_right (Dvd.dvd.pow (Nat.dvd_of_mod_eq_zero h5) two_ne_zero) _
    rw [← heq] at h1
    have := (Nat.dvd_add_right h2).mp h1
    omega
  · simp only [good, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hg
    obtain ⟨hempty, hall⟩ := hg
    rcases le_or_gt k N with hkN | hkN
    · have := mem_S N n a ha heq k hkN
      rw [hempty] at this
      simp at this
    · have hm := mem_S N n a ha heq N le_rfl
      have hs := split N N a le_rfl
      simp only [Nat.sub_self, Finset.Ioc_self, Finset.sum_empty, zero_add] at hs
      rcases hall N hkN with h0 | hv
      · omega
      · apply hv _ hm
        rw [Nat.sub_self, ← hs, ← heq, sq]

end M501888

theorem OMA.solution : OMA.R_mo_501888_R1.H1 := M501888.main_H1
