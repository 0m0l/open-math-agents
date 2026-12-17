import OMAStatements.S_oeis_a185511
import Mathlib

namespace OMA.P85511

open OMA.S_oeis_a185511

def tri (s : ℕ) : ℕ := s * (s - 1) / 2

theorem tri_succ (s : ℕ) : tri (s + 1) = tri s + s := by
  unfold tri
  have h : (s + 1) * (s + 1 - 1) = s * (s - 1) + s * 2 := by
    rcases s with _ | s
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem tri_mono {s s' : ℕ} (h : s ≤ s') : tri s ≤ tri s' := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem T_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : T n k = tri (n + k - 1) + n := by
  unfold T tri
  rw [show n + k - 2 = n + k - 1 - 1 by omega]

theorem T_surj (i : ℕ) (hi : 1 ≤ i) : ∃ n k, 1 ≤ n ∧ 1 ≤ k ∧ T n k = i := by
  have hex : ∃ s, i ≤ tri (s + 1) := by
    refine ⟨i, ?_⟩
    rw [tri_succ]; omega
  set s := Nat.find hex with hs
  have hs1 : i ≤ tri (s + 1) := Nat.find_spec hex
  have hs2 : tri s < i := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h]; simp [tri]; omega
    · have := Nat.find_min hex (show s - 1 < s by omega)
      rw [show s - 1 + 1 = s by omega] at this
      omega
  rw [tri_succ] at hs1
  refine ⟨i - tri s, s + 1 - (i - tri s), by omega, by omega, ?_⟩
  rw [T_eq _ _ (by omega) (by omega), show i - tri s + (s + 1 - (i - tri s)) - 1 = s by omega]
  omega

theorem T_inj {n k n' k' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn' : 1 ≤ n') (hk' : 1 ≤ k')
    (h : T n k = T n' k') : n = n' ∧ k = k' := by
  rw [T_eq _ _ hn hk, T_eq _ _ hn' hk'] at h
  have key : n + k - 1 = n' + k' - 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := tri_mono (show n + k - 1 + 1 ≤ n' + k' - 1 by omega)
      rw [tri_succ] at h1
      omega
    · have h1 := tri_mono (show n' + k' - 1 + 1 ≤ n + k - 1 by omega)
      rw [tri_succ] at h1
      omega
  rw [key] at h
  omega

/-- Every prime lies in exactly one row. -/
theorem row_unique {x n n' : ℕ} (h : InRow n x) (h' : InRow n' x) (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    n = n' := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', e⟩ := h'
  exact (T_inj hn' hk' hn hk e).1.symm

theorem row_exists {x : ℕ} (hx : 1 ≤ x) : ∃ n, 1 ≤ n ∧ InRow n x := by
  obtain ⟨n, k, hn, hk, e⟩ := T_surj x hx
  exact ⟨n, hn, k, hk, e⟩

theorem prime_pos (m : ℕ) : 1 ≤ prime m := (Nat.prime_nth_prime _).one_lt.le

end OMA.P85511

open OMA.S_oeis_a185511 OMA.P85511 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185511.main := by
  intro hconj a ha
  classical
  -- each row of A185511 is infinite
  have hinf : ∀ n, 1 ≤ n → (setOf (fun m => m ∈ S n)).Infinite := by
    intro n hn
    have hI := hconj n hn
    let idx : ℕ → ℕ := fun k => Nat.count Nat.Prime (T n k) + 1
    have hidx : Set.InjOn idx {k : ℕ | 1 ≤ k ∧ (T n k).Prime} := by
      intro k hk k' hk' e
      have e1 : Nat.nth Nat.Prime (Nat.count Nat.Prime (T n k)) =
          Nat.nth Nat.Prime (Nat.count Nat.Prime (T n k')) := by
        simp only [idx] at e
        rw [Nat.add_right_cancel e]
      rw [Nat.nth_count hk.2, Nat.nth_count hk'.2] at e1
      exact (T_inj hn hk.1 hn hk'.1 e1).2
    have himg := hI.image hidx
    refine himg.mono ?_
    rintro m ⟨k, hk, rfl⟩
    refine ⟨by simp [idx], k, hk.1, ?_⟩
    simp only [prime, idx, Nat.add_sub_cancel]
    rw [Nat.nth_count hk.2]
  have hU_mem : ∀ n k, 1 ≤ n → U n k ∈ S n := by
    intro n k hn
    exact Nat.nth_mem_of_infinite (hinf n hn) _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, k, hn, hk, rfl⟩ := T_surj i hi
    rw [ha n k hn hk]
    exact (hU_mem n k hn).1
  · intro i hi j hj e
    obtain ⟨n, k, hn, hk, rfl⟩ := T_surj i hi
    obtain ⟨n', k', hn', hk', rfl⟩ := T_surj j hj
    rw [ha n k hn hk, ha n' k' hn' hk'] at e
    have h1 := hU_mem n k hn
    have h2 := hU_mem n' k' hn'
    rw [e] at h1
    have hnn : n = n' := row_unique h1.2 h2.2 hn hn'
    subst hnn
    have hkk : k - 1 = k' - 1 := Nat.nth_injective (hinf n hn) e
    rw [show k = k' by omega]
  · intro m hm
    obtain ⟨n, hn, hrow⟩ := row_exists (prime_pos m)
    have hmS : m ∈ S n := ⟨hm, hrow⟩
    refine ⟨T n (Nat.count (fun x => x ∈ S n) m + 1), ?_, ?_⟩
    · obtain ⟨k, hk, -⟩ := T_surj 1 le_rfl
      have := T_eq n (Nat.count (fun x => x ∈ S n) m + 1) hn (by omega)
      show 1 ≤ _
      omega
    · rw [ha n _ hn (by omega)]
      simp only [U, Nat.add_sub_cancel]
      exact Nat.nth_count hmS
