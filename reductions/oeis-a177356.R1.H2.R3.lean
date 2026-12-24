import OMAReductions.R_oeis_a177356_R1

/-!
Symmetric approximation and the two boundary states of a rumor sequence.
The three hypotheses below are open. Only the reduction is proved.
The finite comparison works in every base b ≥ 2, including the binary case.
-/
namespace OMA.R_oeis_a177356_R1_H2_R3
open OMA.S_oeis_a177356

/-- On arbitrarily large rows divisible by b, approximate each positive
multiple of b below the row by a finite weighted word. No restrictions on
the partial sums and no prescription of the sign of the final error. -/
def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ L : ℕ, ∃ n > L, b ∣ n ∧
    ∀ x : ℕ, 0 < x → x < n → b ∣ x →
      ∃ k : ℕ, 0 < k ∧ ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
        |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1

/-- Only finitely many visits to 1 from 1. -/
def H2 : Prop :=
  ∀ b m : ℕ, 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m 1 j ≠ 1

/-- Only finitely many visits to the largest residue from the largest residue. -/
def H3 : Prop :=
  ∀ b m : ℕ, 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

/-- A candidate residual that leaves the strip cannot come back.
While the actual trajectory is strictly interior, every candidate still
inside the strip coincides with the actual trajectory. -/
lemma barrier {b n x k : ℕ} (hb : 1 < b) (E : ℕ → ℤ)
    (start : E 0 = x)
    (step : ∀ i < k, ∃ d : ℕ, d < b ∧
      E (i+1) = b * E i - (↑(i+1+n) : ℤ) * d)
    (inside : ∀ j, 0 < j → j ≤ k →
      2 ≤ rumorSeq b n x j ∧ rumorSeq b n x j + 2 ≤ j+n) :
    ∀ j ≤ k, E j ≤ -2 ∨ (↑(j+n) : ℤ) + 2 ≤ E j ∨ E j = rumorSeq b n x j := by
  intro j hj
  induction j with
  | zero => exact Or.inr (Or.inr start)
  | succ i ih =>
    obtain ⟨d,hd,hs⟩ := step i hj
    have hh : (2 : ℤ) ≤ b := by omega
    let M : ℤ := ↑(i+1+n)
    have hm : 0 < M := by unfold M; omega
    change E (i+1) = b * E i - M * d at hs
    rcases ih (by omega) with lo|hi|eq
    · left
      have h := mul_le_mul_of_nonneg_left lo (show (0:ℤ) ≤ b by omega)
      linarith only [h, hs, mul_nonneg hm.le (Int.natCast_nonneg d), hh]
    · right; left
      have low : M + 1 ≤ E i := by unfold M; omega
      have a := mul_le_mul_of_nonneg_left low (show (0:ℤ) ≤ b by omega)
      have c := mul_le_mul_of_nonneg_left (show (d:ℤ)+1 ≤ b by omega) hm.le
      change M + 2 ≤ E (i+1)
      linarith only [hs,a,c,hh]
    · let q := b * rumorSeq b n x i / (i+1+n)
      have he : (b:ℤ) * E i = (rumorSeq b n x (i+1) : ℤ) + M*q := by
        rw [eq, rumorSeq]
        unfold M q
        exact_mod_cast (Nat.mod_add_div (b * rumorSeq b n x i) (i+1+n)).symm
      obtain ⟨a,c⟩ := inside (i+1) (by omega) hj
      rcases lt_trichotomy q d with lt|same|gt
      · left
        have h := mul_le_mul_of_nonneg_left (show (q:ℤ)+1 ≤ d by omega) hm.le
        have z : (rumorSeq b n x (i+1) : ℤ) + 2 ≤ M := by unfold M; omega
        linarith only [h,he,hs,z]
      · right; right
        rw [same] at he
        linarith only [he,hs]
      · right; left
        have h := mul_le_mul_of_nonneg_left (show (d:ℤ)+1 ≤ q by omega) hm.le
        have z : (2 : ℤ) ≤ rumorSeq b n x (i+1) := by omega
        change M + 2 ≤ E (i+1)
        linarith only [h,he,hs,z]

lemma contact {b n x k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (d : ℕ → ℕ) (hd : ∀ i < k, d i < b)
    (h : |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1) :
    ∃ j, 0 < j ∧ j ≤ k ∧ (rumorSeq b n x j = 0 ∨
      rumorSeq b n x j = 1 ∨ rumorSeq b n x j + 1 = j+n) := by
  let E (t : ℕ) : ℤ := (b : ℤ)^t * x - ∑ i ∈ Finset.range t,
    (b : ℤ)^(t-1-i) * (i+1+n : ℕ) * d i
  have st : E 0 = x := by simp [E]
  have step (i : ℕ) (hi : i < k) : ∃ a : ℕ, a < b ∧
      E (i+1) = b * E i - (↑(i+1+n) : ℤ) * a := by
    refine ⟨d i,hd i hi,?_⟩
    unfold E
    rw [Finset.sum_range_succ, mul_sub, Finset.mul_sum]
    have eq : (∑ j ∈ Finset.range i, (b:ℤ)^(i+1-1-j) * (j+1+n : ℕ) * d j) =
        ∑ j ∈ Finset.range i, (b:ℤ) * ((b:ℤ)^(i-1-j) * (j+1+n : ℕ) * d j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show i+1-1-j = i-1-j+1 by omega, pow_succ]
      ring
    rw [eq, show i+1-1-i = 0 by omega, pow_zero, pow_succ]
    ring
  by_contra! no
  have interior (j : ℕ) (hj : 0 < j) (hj' : j ≤ k) :
      2 ≤ rumorSeq b n x j ∧ rumorSeq b n x j + 2 ≤ j+n := by
    have := no j hj hj'
    have lt : rumorSeq b n x j < j+n := by
      cases j with
      | zero => omega
      | succ j => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
    omega
  change |E k| ≤ 1 at h
  have := abs_le.mp h
  have := interior k hk le_rfl
  rcases barrier hb E st step interior k le_rfl with h1|h2|h3 <;> omega


/-- Restarting preserves the absolute modulus. -/
lemma resume (b n x s i : ℕ) :
    rumorSeq b n x (s+i) = rumorSeq b (s+n) (rumorSeq b n x s) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq,
      show s+i+1+n = i+1+(s+n) by omega]

/-- It suffices to control visits to a moving value starting at that value. -/
lemma last_visit (b n x : ℕ) (f : ℕ → ℕ)
    (bound : ∀ m ≥ n, ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (f m) j ≠ f (j+m)) :
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b n x j ≠ f (j+n) := by
  by_cases hit : ∃ s, rumorSeq b n x s = f (s+n)
  · obtain ⟨s,hs⟩ := hit
    obtain ⟨T,hT⟩ := bound (s+n) (by omega)
    refine ⟨s+T, ?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ j by omega)
    rw [resume, hs, show s+i+n = i+(s+n) by omega]
    exact hT i (by omega)
  · exact ⟨0,fun j _ h => hit ⟨j,h⟩⟩

/-- At every positive step with modulus divisible by b, the residue
is itself a multiple of b. -/
lemma row {b n x s : ℕ} (hs : 0 < s) (dv : b ∣ s+n) :
    rumorSeq b n x s < s+n ∧ b ∣ rumorSeq b n x s := by
  cases s with
  | zero => omega
  | succ i =>
    rw [rumorSeq]
    refine ⟨Nat.mod_lt _ (by omega),?_⟩
    have d := dvd_mul_of_dvd_left dv (b * rumorSeq b n x i / (i+1+n))
    have h := dvd_mul_right b (rumorSeq b n x i)
    rw [← Nat.mod_add_div (b * rumorSeq b n x i) (i+1+n)] at h
    exact (Nat.dvd_add_iff_left d).mpr h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a177356_R1.H2 := by
  intro approx lower upper b n x hb hn _ _
  obtain ⟨A,hA⟩ := last_visit b n x (fun _ => 1)
    (fun m hm => lower b m hb (by omega))
  obtain ⟨B,hB⟩ := last_visit b n x (fun m => m-1) (by
    intro m hm
    obtain ⟨T,hT⟩ := upper b m hb (by omega)
    exact ⟨T, fun j hj => by have := hT j hj; omega⟩)
  obtain ⟨M,hM,dv,cover⟩ := approx b hb (n+A+B)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show n ≤ M by omega)
  obtain ⟨lt,div⟩ := row (x:=x) (by omega : 0 < s) dv
  by_cases zero : rumorSeq b n x s = 0
  · exact ⟨s, zero⟩
  obtain ⟨k,hk,d,hd,close⟩ := cover _ (Nat.pos_of_ne_zero zero) lt div
  obtain ⟨j,_,_,evt⟩ := contact (by omega : 1 < b) hk d hd close
  rw [← resume] at evt
  have ha := hA (s+j) (by omega)
  have hc := hB (s+j) (by omega)
  exact ⟨s+j, by omega⟩

end OMA.R_oeis_a177356_R1_H2_R3

