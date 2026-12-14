import OMAReductions.R_oeis_a154263_R1
import Mathlib

namespace OMA.A154263H1

def oddPs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def isOP (p : ℕ) : Bool :=
  p % 2 == 1 && 1 < p && oddPs.all (fun d => p == d || p % d != 0)

lemma small_prime_mem (m : ℕ) (h1 : m ≤ 54) (hp : m.Prime) (h2 : m ≠ 2) : m ∈ oddPs := by
  interval_cases m <;> simp_all [oddPs] <;> norm_num at hp

lemma isOP_sound (p : ℕ) (hp : isOP p = true) (hle : p ≤ 3000) : p.Prime ∧ Odd p := by
  simp only [isOP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
  obtain ⟨⟨hodd, h1⟩, hall⟩ := hp
  refine ⟨?_, Nat.odd_iff.mpr hodd⟩
  by_contra hnp
  have hm2 := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm1 := hmp.two_le
  have hle54 : p.minFac ≤ 54 := by nlinarith
  have hlt : p.minFac < p := by nlinarith
  have hne2 : p.minFac ≠ 2 := by
    intro h; rw [h] at hdvd; omega
  rcases hall _ (small_prime_mem _ hle54 hmp hne2) with h | h
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

def fibT : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584]

lemma fibT_eq : ∀ s < 19, fibT.getD s 0 = Nat.fib s := by decide

def check (n s t : ℕ) : Bool :=
  fibT.getD s 0 + (fibT.getD t 0) ^ 3 < n &&
  isOP (n - fibT.getD s 0 - (fibT.getD t 0) ^ 3) &&
  (fibT.getD s 0 % 2 == 1 || fibT.getD t 0 % 2 == 1)

def hasW (n : ℕ) : Bool :=
  (List.range' 2 6).any fun t => (List.range' 2 17).any fun s => check n s t

lemma set_finite (n : ℕ) : {x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 1 < x.2.1 ∧ 1 < x.2.2 ∧
    x.1 + Nat.fib x.2.1 + (Nat.fib x.2.2) ^ 3 = n ∧
    (Odd (Nat.fib x.2.1) ∨ Odd (Nat.fib x.2.2))}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic (n + 1)).prod (Set.finite_Iic (n + 1)))).subset
  rintro ⟨p, s, t⟩ ⟨-, -, -, -, h, -⟩
  dsimp only at h
  have hs := Nat.le_fib_add_one s
  have ht := Nat.le_fib_add_one t
  have : Nat.fib t ≤ Nat.fib t ^ 3 := by
    rcases Nat.eq_zero_or_pos (Nat.fib t) with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) _
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

lemma hasW_sound (n : ℕ) (hn : n ≤ 3000) (h : hasW n = true) : 0 < OMA.S_oeis_a154263.a n := by
  simp only [hasW, List.any_eq_true, List.mem_range'_1] at h
  obtain ⟨t, ⟨ht1, ht2⟩, s, ⟨hs1, hs2⟩, hc⟩ := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hlt, hp⟩, hodd⟩ := hc
  rw [fibT_eq s (by omega), fibT_eq t (by omega)] at hlt hp hodd
  obtain ⟨hpr, hpo⟩ := isOP_sound _ hp (by omega)
  unfold OMA.S_oeis_a154263.a
  apply (Set.ncard_pos (set_finite n)).mpr
  refine ⟨(n - Nat.fib s - Nat.fib t ^ 3, s, t), hpr, hpo, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  rcases hodd with h | h
  · exact Or.inl (Nat.odd_iff.mpr h)
  · exact Or.inr (Nat.odd_iff.mpr h)

def allW : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => hasW lo && allW (lo + 1) k

lemma allW_sound : ∀ k lo n, allW lo k = true → lo ≤ n → n < lo + k → hasW n = true := by
  intro k
  induction k with
  | zero => intro lo n _ h1 h2; omega
  | succ k ih =>
    intro lo n h h1 h2
    simp only [allW, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · exact e ▸ h.1
    · exact ih (lo + 1) n h.2 (by omega) (by omega)

set_option maxRecDepth 20000 in
lemma ok0 : allW 5 500 = true := by decide
set_option maxRecDepth 20000 in
lemma ok1 : allW 505 500 = true := by decide
set_option maxRecDepth 20000 in
lemma ok2 : allW 1005 500 = true := by decide
set_option maxRecDepth 20000 in
lemma ok3 : allW 1505 500 = true := by decide
set_option maxRecDepth 20000 in
lemma ok4 : allW 2005 500 = true := by decide
set_option maxRecDepth 20000 in
lemma ok5 : allW 2505 496 = true := by decide

end OMA.A154263H1

open OMA.A154263H1 in
theorem OMA.solution : OMA.R_oeis_a154263_R1.H1 := by
  intro n h5 h3000
  apply hasW_sound n h3000
  by_cases a0 : n < 505
  · exact allW_sound 500 5 n ok0 (by omega) (by omega)
  by_cases a1 : n < 1005
  · exact allW_sound 500 505 n ok1 (by omega) (by omega)
  by_cases a2 : n < 1505
  · exact allW_sound 500 1005 n ok2 (by omega) (by omega)
  by_cases a3 : n < 2005
  · exact allW_sound 500 1505 n ok3 (by omega) (by omega)
  by_cases a4 : n < 2505
  · exact allW_sound 500 2005 n ok4 (by omega) (by omega)
  exact allW_sound 496 2505 n ok5 (by omega) (by omega)
