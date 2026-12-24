import OMAStatements.S_oeis_a330411

/-!
Restart a running-modulus recursion at a later modulus that is a multiple
of the base. The new state is itself a multiple of the base, so a modulus
of size b*d needs only d starting states, one of which is the zero state.
In particular, if b > n, restarting at modulus b forces zero.

Reference: Dearden and Metzger, Running Modulus Recursions, JIS 13 (2010),
Article 10.1.6, for the recurrence and normalization of initial states.
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a330411_R1

open OMA.S_oeis_a330411

theorem restart (b n : ℕ) (x : ℤ) (t k : ℕ) :
    z b (n+t) (z b n x t) k = z b n x (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.add_succ, z, ih]
    congr 1
    have hm : k + 1 + (n+t) = t + k + 1 + n := by omega
    exact_mod_cast hm

private theorem zero_state (b n : ℕ) (k : ℕ) : z b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [z, ih]

private theorem splice (b n : ℕ) (x : ℤ) (t K : ℕ)
    (ht : ∀ k, K ≤ k → z b (n+t) (z b n x t) k = 0) :
    ∃ J, ∀ j, J ≤ j → z b n x j = 0 := by
  refine ⟨t+K, ?_⟩
  intro j hj
  have hj' : t+(j-t) = j := by omega
  have h := ht (j-t) (by omega)
  rwa [restart, hj'] at h

/-- At a positive time with modulus b*d, the admissible states are b*r
for integer r in the half-open interval [0,d). -/
theorem aligned_state {b n t d : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hM : n+t = b*d) (x : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < (d : ℤ) ∧ z b n x t = (b : ℤ)*r := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hM' : u+1+n = b*d := by omega
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, mul_zero] at hM
    omega
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  let a : ℤ := z b n x u
  let B : ℤ := (b : ℤ)*(d : ℤ)
  have hB : 0 < B := mul_pos hb' hd'
  let r := a - (d : ℤ)*(((b : ℤ)*a)/B)
  have he : ((b : ℤ)*a) % B = (b : ℤ)*r := by
    rw [Int.emod_def]
    dsimp only [r, B]
    ring
  refine ⟨r, ?_, ?_, ?_⟩
  · have hnon := Int.emod_nonneg ((b : ℤ)*a) hB.ne'
    rw [he] at hnon
    by_contra! h
    exact (not_lt_of_ge hnon) (mul_neg_of_pos_of_neg hb' h)
  · have hlt := Int.emod_lt_of_pos ((b : ℤ)*a) hB
    rw [he] at hlt
    by_contra! h
    exact (not_le_of_gt hlt) (mul_le_mul_of_nonneg_left h hb'.le)
  · rw [z, hM', Nat.cast_mul]
    exact he

/-- A base exceeding the starting modulus is forced to zero at modulus b. -/
theorem stops_when_base_large {b n : ℕ} (hb : 0 < b) (h : n < b) (x : ℤ) :
    ∀ k, b-n ≤ k → z b n x k = 0 := by
  let t := b-n
  have ht : 0 < t := Nat.sub_pos_of_lt h
  have hm : n+t = b*1 := by dsimp [t]; omega
  obtain ⟨r, hr0, hr1, hr⟩ := aligned_state hb ht hm x
  have hzero : z b n x t = 0 := by
    rw [hr, show r = 0 by omega, mul_zero]
  intro k hk
  have hkt : t+(k-t)=k := by omega
  have he := restart b n x t (k-t)
  rw [hzero, zero_state, hkt] at he
  exact he.symm

/-- Normalized nonzero starting states at even moduli, for base two. -/
def H1 : Prop :=
  ∀ (d : ℕ) (r : ℤ), 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z 2 (2*d) (2*r) k = 0

/-- Normalized nonzero starting states at multiples of bases at least three. -/
def H2 : Prop :=
  ∀ (b d : ℕ) (r : ℤ), 2 < b → 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b (b*d) ((b : ℤ)*r) k = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330411.main := by
  intro two larger b n hb hn x
  rcases lt_or_ge n b with hbig | hsmall
  · exact ⟨b-n, stops_when_base_large (by omega) hbig x⟩
  let d := n+1
  let t := b*d-n
  have hd : 1 < d := by dsimp [d]; omega
  have hlt : n < b*d := by
    have hb' : 1 ≤ b := by omega
    have hd' : d ≤ b*d := by simpa using Nat.mul_le_mul_right d hb'
    exact (show n < d by dsimp [d]; omega).trans_le hd'
  have ht : 0 < t := Nat.sub_pos_of_lt hlt
  have hM : n+t = b*d := by dsimp [t]; omega
  obtain ⟨r, hr0, hrd, hr⟩ := aligned_state (by omega : 0 < b) ht hM x
  by_cases hz : r=0
  · have hx : z b n x t = 0 := by rw [hr, hz, mul_zero]
    exact splice b n x t 0 (fun k _ => by rw [hx]; exact zero_state _ _ _)
  have hrp : 0 < r := by omega
  rcases eq_or_lt_of_le (show 2 ≤ b by omega) with he | he
  · subst b
    obtain ⟨K,hK⟩ := two d r hd hrp hrd
    exact splice 2 n x t K (fun k hk => by rw [hM,hr]; exact hK k hk)
  · obtain ⟨K,hK⟩ := larger b d r he hd hrp hrd
    exact splice b n x t K (fun k hk => by rw [hM,hr]; exact hK k hk)

end OMA.R_oeis_a330411_R1

