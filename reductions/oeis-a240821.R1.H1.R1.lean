import OMAReductions.R_oeis_a240821_R1

/-!
Separate the orbit at indices divisible by k from the remaining indices in
Hofstadter's recurrence with parameters (2k,k). The totalized evaluator returns
zero at invalid lookups. Its restriction to multiples of k exactly rescales
the evaluator with k = 1, even when the sequence has a failed lookup.
Source: https://oeis.org/A240821
-/

namespace OMA.R_oeis_a240821_R1_H1_R1

theorem exists_evaluator : ∃ term : ℕ → ℕ → ℕ, (∀ k i : ℕ, term k i =
  if _hk : k = 0 then 0 else
  if _hi : i ≤ 2*k then i else
  let a := term k (i-k)
  let b := term k (i-2*k)
  if _ha : 0 < a ∧ a < i then
    if _hb : 0 < b ∧ b < i then term k (i-a) + term k (i-b) else 0
  else 0) := by
  let body (k i : ℕ) (prev : ∀ j : ℕ, j < i → ℕ) : ℕ :=
    if hk : k = 0 then 0 else
    if hi : i ≤ 2*k then i else
    let a := prev (i-k) (by omega)
    let b := prev (i-2*k) (by omega)
    if ha : 0 < a ∧ a < i then
      if hb : 0 < b ∧ b < i then prev (i-a) (by omega) + prev (i-b) (by omega) else 0
    else 0
  refine ⟨fun k ↦ Nat.lt_wfRel.wf.fix (body k), ?_⟩
  intro k i
  exact WellFounded.fix_eq _ _ i


theorem on_multiples (term : ℕ → ℕ → ℕ) (spec : (∀ k i : ℕ, term k i =
  if _hk : k = 0 then 0 else
  if _hi : i ≤ 2*k then i else
  let a := term k (i-k)
  let b := term k (i-2*k)
  if _ha : 0 < a ∧ a < i then
    if _hb : 0 < b ∧ b < i then term k (i-a) + term k (i-b) else 0
  else 0)) (k : ℕ) (hk : 0 < k) (n : ℕ) : term k (k*n) = k*term 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · have hsmall : k*n ≤ 2*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k small
      rw [spec k (k*n),spec 1 n]
      simp [hk.ne', hsmall,small]
    · have large : ¬ k*n ≤ 2*k := by
        simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left (show 2<n by omega) hk
      have m1 := ih (n-1) (by omega)
      have m2 := ih (n-2) (by omega)
      rw [spec k (k*n),spec 1 n]
      simp only [hk.ne',large,Nat.one_ne_zero,Nat.mul_one,small,↓reduceDIte]
      rw [show k*n-k=k*(n-1) by rw [Nat.mul_sub]; simp,
          show k*n-2*k=k*(n-2) by rw [Nat.mul_sub,Nat.mul_comm k 2],m1,m2]
      set a := term 1 (n-1)
      set b := term 1 (n-2)
      have bounds (c : ℕ) : (0 < k*c ∧ k*c < k*n) ↔ (0 < c ∧ c < n) := by
        simp [hk]
      by_cases ha : 0 < a ∧ a < n
      · have sa := (bounds a).mpr ha
        by_cases hb : 0 < b ∧ b < n
        · have sb := (bounds b).mpr hb
          rw [dif_pos sa,dif_pos sb,dif_pos ha,dif_pos hb,← Nat.mul_sub,← Nat.mul_sub,
            ih (n-a) (by omega),ih (n-b) (by omega),Nat.mul_add]
        · have sb := mt (bounds b).mp hb
          rw [dif_pos sa,dif_neg sb,dif_pos ha,dif_neg hb,Nat.mul_zero]
      · have sa := mt (bounds a).mp ha
        rw [dif_neg sa,dif_neg ha,Nat.mul_zero]

/-- The recurrence with unit lag is immortal. -/
def H1 : Prop := OMA.S_oeis_a240821.Immortal 2 1

/-- The indices in the remaining residue classes stay defined under the
totalized nested recurrence. Invalid lookups return zero. -/
def H2 : Prop := ∀ term : ℕ → ℕ → ℕ, (∀ k i : ℕ, term k i =
  if _hk : k = 0 then 0 else
  if _hi : i ≤ 2*k then i else
  let a := term k (i-k)
  let b := term k (i-2*k)
  if _ha : 0 < a ∧ a < i then
    if _hb : 0 < b ∧ b < i then term k (i-a) + term k (i-b) else 0
  else 0) →
  ∀ k i : ℕ, 1 < k → 2*k < i → ¬ k ∣ i → 0 < term k i

theorem positive_iff (term : ℕ → ℕ → ℕ) (spec : (∀ k i : ℕ, term k i =
  if _hk : k = 0 then 0 else
  if _hi : i ≤ 2*k then i else
  let a := term k (i-k)
  let b := term k (i-2*k)
  if _ha : 0 < a ∧ a < i then
    if _hb : 0 < b ∧ b < i then term k (i-a) + term k (i-b) else 0
  else 0)) (k : ℕ) (hk : 0 < k) :
    (∀ i : ℕ, 0 < i → 0 < term k i) ↔ OMA.S_oeis_a240821.Immortal (2*k) k := by
  constructor
  · intro pos
    refine ⟨term k, fun i _ hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [spec k i]
      simp [hk.ne',hi]
    · have hterm := pos i (by omega)
      have eqn := spec k i
      simp only [hk.ne',↓reduceDIte,not_le.mpr hi] at eqn
      split at eqn
      · rename_i ha
        split at eqn
        · rename_i hb
          exact ⟨ha.2,hb.2,eqn⟩
        · omega
      · omega
  · rintro ⟨f,initial,rec⟩
    have agree (i : ℕ) : 0 < i → term k i = f i ∧ 0 < f i := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro ip
        by_cases small : i ≤ 2*k
        · rw [initial i ip small,spec k i]
          simp [hk.ne',small,ip]
        · obtain ⟨ha,hb,hs⟩ := rec i (by omega)
          obtain ⟨ea,pa⟩ := ih (i-k) (by omega) (by omega)
          obtain ⟨eb,pb⟩ := ih (i-2*k) (by omega) (by omega)
          obtain ⟨ex,px⟩ := ih (i-f (i-k)) (by omega) (by omega)
          obtain ⟨ey,py⟩ := ih (i-f (i-2*k)) (by omega) (by omega)
          have eqn := spec k i
          simp [hk.ne',small,ea,eb,ha,hb,pa,pb,ex,ey] at eqn
          omega
    exact fun i hi ↦ (agree i hi).1 ▸ (agree i hi).2

theorem necessary (h : OMA.R_oeis_a240821_R1.H1) : H1 ∧ H2 := by
  refine ⟨by simpa [H1] using h 1 (by decide),?_⟩
  intro term spec k i hk hi _
  exact (positive_iff term spec k (by omega)).mpr (h k (by omega)) i (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a240821_R1.H1 := by
  intro base off k hk
  obtain ⟨term,spec⟩ := exists_evaluator
  apply (positive_iff term spec k hk).mp
  intro i hi
  by_cases small : i ≤ 2*k
  · rw [spec k i]
    simp [hk.ne',small,hi]
  · by_cases multiple : k ∣ i
    · obtain ⟨m,rfl⟩ := multiple
      rw [on_multiples term spec k hk m]
      have hbase := (positive_iff term spec 1 (by decide)).mpr (show OMA.S_oeis_a240821.Immortal (2*1) 1 from base)
      exact Nat.mul_pos hk (hbase m (Nat.pos_of_mul_pos_left hi))
    · have kn : k ≠ 1 := by rintro rfl; exact multiple (one_dvd _)
      exact off term spec k i (by omega) (by omega) multiple

end OMA.R_oeis_a240821_R1_H1_R1
