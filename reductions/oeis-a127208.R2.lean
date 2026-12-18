import OMAStatements.S_oeis_a127208

/-!
# An effective cutoff for the Noe-Post Lucas coincidence conjecture

The source uses the initial window `[-1,...,-1,n]`. H1 isolates the
unbounded cutoff from the two-log case of Matveev's theorem and certified
rational intervals. H2 checks only orders up to 18 and indices up to 67.

Source https://oeis.org/A127208
Credit @ilpoli. The recurrence and prefix lemmas are adapted from
@jh005479-sudo's reduction in PR #169165.
-/

namespace NoePostLucasReduction

open OMA.S_oeis_a127208 (window lucas)

theorem win_len {n : ℕ} (hn : 0 < n) (k : ℕ) : (window n k).length = n := by
  induction k with
  | zero => simp [window]; omega
  | succ k ih => simp [window, ih]; omega

theorem lucas_succ (n k : ℕ) : lucas n (k+1) = (window n k).sum := by
  simp [lucas, window]

theorem tail_entry {n k i : ℕ} (hn : 0 < n) (hi : i+1 < n) :
    (window n (k+1))[i]'(by rw [win_len hn]; omega) =
    (window n k)[i+1]'(by rw [win_len hn]; omega) := by
  simp only [window]
  rw [List.getElem_append_left (by simp [win_len hn]; omega), List.getElem_tail]

theorem shift_entry (k n i s : ℕ) (hn : 0 < n) (hi : i+s < n) :
    (window n (k+s))[i]'(by rw [win_len hn]; omega) =
    (window n k)[i+s]'(by rw [win_len hn]; omega) := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [show k+(s+1)=(k+s)+1 by omega, tail_entry hn (by omega)]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (i+1) (by omega)

theorem last_entry {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (window n k)[n-1]'(by rw [win_len hn]; omega) = lucas n k := by
  rw [lucas, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [win_len hn, show n-1<n by omega]

theorem head_initial {n k : ℕ} (hn : 0 < n) (hk : k+1<n) :
    (window n k)[0]'(by rw [win_len hn]; omega) = -1 := by
  have hs := shift_entry 0 n 0 k hn (by omega)
  simp only [Nat.zero_add] at hs
  rw [hs]; simp [window, List.getElem_append_left, show k<n-1 by omega]

theorem head_old {n k : ℕ} (hn : 0 < n) (hk : n-1 ≤ k) :
    (window n k)[0]'(by rw [win_len hn]; omega) = lucas n (k+1-n) := by
  have hs := shift_entry (k+1-n) n 0 (n-1) hn (by omega)
  simpa only [show k+1-n+(n-1)=k by omega, Nat.zero_add, last_entry hn] using hs

theorem sum_window_tail (l : List ℤ) (h : 0 < l.length) :
    l.tail.sum = l.sum - l[0] := by
  cases l with
  | nil => simp at h
  | cons x l => simp

theorem double_rec {n : ℕ} (hn : 0 < n) (k : ℕ) :
    lucas n (k+2)=2*lucas n (k+1) - (window n k)[0]'(by rw [win_len hn]; omega) := by
  rw [lucas_succ, lucas_succ, window, List.sum_append, sum_window_tail _ (by rw [win_len hn]; omega)]
  simp; ring

theorem lucas_zero (n : ℕ) : lucas n 0 = n := by simp [lucas, window]

theorem lucas_one {n : ℕ} (hn : 0 < n) : lucas n 1 = 1 := by
  rw [lucas_succ, window]; simp [List.sum_replicate_int, Nat.cast_sub (show 1 ≤ n by omega)]

end NoePostLucasReduction

namespace NoePostLucasReduction

open OMA.S_oeis_a127208 (window lucas)

theorem early {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    lucas n (k+1)=2*lucas n k+1 := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [double_rec (by omega),head_initial (by omega) (by omega)]; ring

theorem late {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    lucas n (k+1)=2*lucas n k-lucas n (k-n) := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [double_rec (by omega),head_old (by omega) (by omega)]; rfl

theorem prefix_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    lucas n k = 2^k - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; simpa using lucas_one (by omega : 0<n)
    · rw [early (by omega) (by omega), ih (by omega) (by omega), pow_succ]; ring

theorem below_first {n : ℕ} (hn : 2 ≤ n) : (n:ℤ) < (2:ℤ)^n-1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; push_cast; omega

theorem strict_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    lucas n k < lucas n (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k<n
    · rw [early hk he, prefix_eq hk (by omega)]
      have hp : 0 < (2:ℤ)^k := by positivity
      omega
    rw [late hn (by omega)]
    by_cases hkn : k=n
    · subst k; rw [Nat.sub_self, lucas_zero, prefix_eq (by omega) le_rfl]; have := below_first hn; omega
    have hj : 1 ≤ k-n := by omega
    have hji : k-n < k := by omega
    have step : ∀ d : ℕ, k-n+d < k → lucas n (k-n) < lucas n (k-n+d+1) := by
      intro d
      induction d with
      | zero => intro hd; simpa using ih (k-n) (by omega) hj
      | succ d h => intro hd; exact (h (by omega)).trans (ih (k-n+d+1) (by omega) (by omega))
    have hlt := step (k-(k-n)-1) (by omega)
    rw [show k-n+(k-(k-n)-1)+1=k by omega] at hlt
    omega

theorem strict_index {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hij : i<j) :
    lucas n i < lucas n j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  subst j
  induction d with
  | zero => simpa using strict_step hn i hi
  | succ d ih => exact (ih (by omega)).trans (strict_step hn (i+1+d) (by omega))

end NoePostLucasReduction

namespace OMA.R_oeis_a127208_R2

open OMA.S_oeis_a127208 (lucas)
open NoePostLucasReduction (prefix_eq strict_index)

/-- The effective bounds for a coincidence beyond both initial blocks. -/
def H1 : Prop :=
  ∀ n m k j : ℕ, 2 ≤ n → n < m → n < k → m < j → lucas n k = lucas m j →
    m ≤ 18 ∧ k ≤ 67 ∧ j ≤ 34

/-- The two coincidences in the bounded region beyond both initial blocks. -/
def H2 : Prop :=
  ∀ n m k j : ℕ, 2 ≤ n → n < m → m ≤ 18 → n < k → k ≤ 67 →
    m < j → j ≤ 34 → lucas n k = lucas m j →
      (n = 2 ∧ m = 3 ∧ lucas n k = 11) ∨ (n = 3 ∧ m = 4 ∧ lucas n k = 5071)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127208.main := by
  intro cutoff finite n m k j hn hnm hk hj heq
  by_cases hjm : j ≤ m
  · exact Or.inl ⟨j, hj, hjm, heq.trans (prefix_eq hj hjm)⟩
  have hn_lt_k : n < k := by
    by_contra! hkn
    have hl := strict_index (n := m) (i := m) (j := j) (by omega) (by omega) (by omega)
    rw [prefix_eq (by omega : 1 ≤ m) le_rfl, ← heq, prefix_eq hk hkn] at hl
    have hpow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega)
    omega
  obtain ⟨hm, hk_max, hj_max⟩ := cutoff n m k j hn hnm hn_lt_k (by omega) heq
  rcases finite n m k j hn hnm hm hn_lt_k hk_max (by omega) hj_max heq with h | h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, Or.inr h.2.2⟩)
  · exact Or.inr (Or.inr h)

end OMA.R_oeis_a127208_R2
