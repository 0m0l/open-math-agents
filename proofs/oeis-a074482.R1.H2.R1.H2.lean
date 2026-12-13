import OMAReductions.R_oeis_a074482_R1_H2_R1

/-! A recurring quotient forces a constant tail: late downward crossings
of any fixed threshold are followed by permanent recovery. The remainder
then follows the doubling-error argument also used by diptobiswas for
A074483, here formulated entirely in natural numbers. -/
namespace OMA.C_074482

open OMA.S_oeis_a074482

private theorem rt_step (n k : Nat) (hk : 0 < k) :
    b n (k+1) = b n k + b n k % (k+n) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem rt_barrier {P t v : Nat} (ht : 4*P+4 ≤ t) (hv : P*(t+1) ≤ v) :
    P*(t+2) ≤ v+v%t := by
  rw [Nat.mul_add, Nat.mul_one] at hv
  rw [Nat.mul_add]
  by_cases large : P*t+t ≤ v
  · omega
  let r := v-P*t
  have hr : v = P*t+r := by dsimp [r]; omega
  have hrlt : r < t := by omega
  have hrem : v%t = r := by
    rw [hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
  omega

private theorem rt_rebound {P t w : Nat} (ht : 4*P+4 ≤ t) (hlo : P*t ≤ w)
    (hdrop : w < P*(t+1)) : P*(t+3) ≤ w + w%(t+1) := by
  cases P with
  | zero => simp at hdrop
  | succ p =>
    rw [Nat.succ_mul] at hlo
    rw [Nat.succ_mul, Nat.mul_add, Nat.mul_one] at hdrop
    let r := w-p*(t+1)
    have hr : w = p*(t+1)+r := by
      dsimp [r]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hrlin := hr
    rw [Nat.mul_add, Nat.mul_one] at hrlin
    have hrlt : r < t+1 := by omega
    have hrem : w%(t+1) = r := by
      rw [hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    rw [hrem, Nat.succ_mul, Nat.mul_add]
    omega

private theorem rt_forward {F : Nat → Prop} {K : Nat} (hK : F K)
    (step : ∀ k, K ≤ k → F k → F (k+1)) (k : Nat) (hk : K ≤ k) : F k := by
  have aux : ∀ d, F (K+d) := by
    intro d
    induction d with
    | zero => exact hK
    | succ d ih => exact step (K+d) (by omega) ih
  have he : K+(k-K) = k := by omega
  exact he ▸ aux (k-K)

theorem recurrent_threshold (n P : Nat) (hP : 1 ≤ P) :
    (∃ N : Nat, ∀ k, N ≤ k → P ≤ b n k / (k+n)) ∨
    (∃ N : Nat, ∀ k, N ≤ k → b n k / (k+n) < P) := by
  let T := 4*P+4
  by_cases guard : ∃ K : Nat, T ≤ K ∧ P*(K+n+1) ≤ b n K
  · obtain ⟨K,hK,hg⟩ := guard
    left
    refine ⟨K, ?_⟩
    have stay : ∀ k, K ≤ k → P*(k+n+1) ≤ b n k := by
      apply rt_forward (F := fun k => P*(k+n+1) ≤ b n k) hg
      intro k hk ih
      have ht : 4*P+4 ≤ k+n := by dsimp [T] at hK; omega
      have h := rt_barrier ht ih
      rw [rt_step n k (by dsimp [T] at hK; omega)]
      simpa only [show k+1+n+1 = (k+n)+2 by omega] using h
    intro k hk
    apply (Nat.le_div_iff_mul_le (by dsimp [T] at hK; omega : 0 < k+n)).mpr
    have h := stay k hk
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  by_cases hit : ∃ K : Nat, T ≤ K ∧ P*(K+n) ≤ b n K
  · obtain ⟨K,hK,hh⟩ := hit
    left
    refine ⟨K, ?_⟩
    have stay : ∀ k, K ≤ k → P*(k+n) ≤ b n k := by
      apply rt_forward (F := fun k => P*(k+n) ≤ b n k) hh
      intro k hk ih
      apply Classical.byContradiction
      intro neg
      have drop : b n (k+1) < P*((k+n)+1) := by
        rw [show (k+n)+1 = k+1+n by omega]
        omega
      have hkpos : 0 < k := by dsimp [T] at hK; omega
      have step := rt_step n k hkpos
      have hlo : P*(k+n) ≤ b n (k+1) := by omega
      have ht : 4*P+4 ≤ k+n := by dsimp [T] at hK; omega
      have h := rt_rebound ht hlo drop
      apply guard
      refine ⟨k+2, by omega, ?_⟩
      rw [show k+2 = (k+1)+1 by omega, rt_step n (k+1) (by omega)]
      simpa only [show (k+1)+1+n+1 = (k+n)+3 by omega,
        show k+1+n = (k+n)+1 by omega] using h
    intro k hk
    exact (Nat.le_div_iff_mul_le (by dsimp [T] at hK; omega : 0 < k+n)).mpr (stay k hk)
  · right
    refine ⟨T, ?_⟩
    intro k hk
    apply (Nat.div_lt_iff_lt_mul (by dsimp [T] at hk; omega : 0 < k+n)).mpr
    have h : ¬ P*(k+n) ≤ b n k := fun hx => hit ⟨k,hk,hx⟩
    omega

private theorem pow_grows (j : Nat) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    by_cases h : j=0
    · subst j; decide
    · omega

/-- A remainder bounded by t+i cannot deviate from its fixed point when its
deviation doubles at every step. The two inequalities avoid integer subtraction. -/
theorem bounded_remainder {R : Nat → Nat} {t Q : Nat}
    (hstep : ∀ i, R (i+1)+Q = 2*R i) (bound : ∀ i, R i < t+i) :
    R 0 = Q := by
  let j := t+Q+4
  have big := pow_grows j
  have cap := bound j
  by_cases h : Q < R 0
  · have grows (i : Nat) : Q+2^i ≤ R i := by
      induction i with
      | zero => change _ + 1 ≤ _; omega
      | succ i ih => rw [Nat.pow_succ]; have hnext := hstep i; omega
    have hj := grows j
    dsimp [j] at big cap hj
    omega
  · by_cases ne : R 0 = Q
    · exact ne
    exfalso
    have shrinks (i : Nat) : R i+2^i ≤ Q := by
      induction i with
      | zero => change _ + 1 ≤ _; omega
      | succ i ih => rw [Nat.pow_succ]; have hnext := hstep i; omega
    have hj := shrinks j
    dsimp [j] at big hj
    omega

/-- A constant tail quotient is already on the exact ray at its first position. -/
theorem constant_quotient {n K Q : Nat}
    (hq : ∀ i, b n (K+i+1)/(K+i+1+n) = Q) :
    b n (K+1) = Q*(K+1+n)+Q := by
  let t := K+1+n
  let R (i : Nat) := b n (K+i+1) % (t+i)
  have denom (i : Nat) : K+i+1+n = t+i := by dsimp [t]; omega
  have hsplit (i : Nat) : R i+(t+i)*Q = b n (K+i+1) := by
    have h := Nat.mod_add_div (b n (K+i+1)) (K+i+1+n)
    rw [hq i,denom i] at h
    exact h
  have advance (i : Nat) : b n (K+(i+1)+1) = b n (K+i+1) + R i := by
    change b n ((K+i)+2) = b n (K+i+1) + b n (K+i+1) % (t+i)
    rw [b,denom i]
  have hstep (i : Nat) : R (i+1)+Q = 2*R i := by
    have h1 := hsplit i
    have h2 := hsplit (i+1)
    rw [advance i,show t+(i+1) = (t+i)+1 by omega,Nat.add_mul,Nat.one_mul] at h2
    omega
  have cap (i : Nat) : R i < t+i := Nat.mod_lt _ (by dsimp [t]; omega)
  have hfirst := bounded_remainder hstep cap
  have h0 := hsplit 0
  simp only [Nat.add_zero,hfirst] at h0
  simpa only [t,Nat.mul_comm, Nat.add_comm] using h0.symm

/-- Every sufficiently late position of a constant quotient tail lies on the ray. -/
theorem ray_tail {n Q N : Nat}
    (h : ∀ k ≥ N, b n (k+1)/(k+1+n)=Q) (k : Nat) (hk : N ≤ k) :
    b n (k+1)=Q*(k+1+n)+Q :=
  constant_quotient (fun i => h (k+i) (by omega))

theorem constant_rows_coalesce {n m Q : Nat}
    (hn : ∃ N : Nat, ∀ i ≥ N, b n (i+1)/(i+1+n)=Q)
    (hm : ∃ M : Nat, ∀ j ≥ M, b m (j+1)/(j+1+m)=Q) :
    ∃ i j : Nat, i+n=j+m ∧ b n (i+1)=b m (j+1) := by
  obtain ⟨N,hN⟩ := hn
  obtain ⟨M,hM⟩ := hm
  let i := N+M+m
  let j := N+M+n
  have same : i+n=j+m := by dsimp [i,j]; omega
  refine ⟨i,j,same,?_⟩
  rw [ray_tail hN i (by dsimp [i]; omega),ray_tail hM j (by dsimp [j]; omega),
    show i+1+n=j+1+m by omega]

/-- A quotient attained arbitrarily late is eventually the only quotient. -/
theorem recurrent_is_eventual {n Q : Nat} (hQ : 0 < Q)
    (recurs : ∀ K : Nat, ∃ i ≥ K, b n (i+1)/(i+1+n)=Q) :
    ∃ K : Nat, ∀ i ≥ K, b n (i+1)/(i+1+n)=Q := by
  obtain ⟨lo,hlo⟩ : ∃ K : Nat, ∀ k ≥ K, Q ≤ b n k/(k+n) := by
    rcases recurrent_threshold n Q hQ with high | ⟨K,h⟩
    · exact high
    · obtain ⟨i,hi,he⟩ := recurs K
      have := h (i+1) (by omega)
      omega
  obtain ⟨up,hup⟩ : ∃ K : Nat, ∀ k ≥ K, b n k/(k+n) < Q+1 := by
    rcases recurrent_threshold n (Q+1) (by omega) with ⟨K,h⟩ | low
    · obtain ⟨i,hi,he⟩ := recurs K
      have := h (i+1) (by omega)
      omega
    · exact low
  refine ⟨max lo up,?_⟩
  intro i hi
  exact Nat.le_antisymm (Nat.le_of_lt_succ (hup (i+1) (by omega))) (hlo (i+1) (by omega))

end OMA.C_074482

theorem OMA.solution : OMA.R_oeis_a074482_R1_H2_R1.H2 := by
  intro n m Q _ _ hQ hn hm
  exact OMA.C_074482.constant_rows_coalesce (OMA.C_074482.recurrent_is_eventual hQ hn)
    (OMA.C_074482.recurrent_is_eventual hQ hm)
