import OMAReductions.R_oeis_a259084_R1

/-!
Check the prime ranks and all listed powers in the kernel. A short recursion looks for a zero below the cutoff. Powers of 101 always end in 01 for positive exponents.
-/

namespace A259084Cert1
open OMA.S_oeis_a259084 Finset

private def primeList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]

private def pv (i : Fin terms.length) := primeList.getD i.val 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem table :
    ∀ i : Fin terms.length, (pv i).Prime ∧ Nat.count Nat.Prime (pv i) = i.val ∧
      0 ∉ Nat.digits 10 ((pv i)^(terms.get i)) ∧ (pv i = 101 ↔ i.val = 25) ∧ pv i ≤ 373 := by
  decide +kernel

theorem attained (i : Fin terms.length) :
    terms.get i ∈ zeroFreeExponents (i.val+1) ∧
    (i.val = 25 → ∀ k ∈ zeroFreeExponents (i.val+1), k ≤ terms.get i) := by
  obtain ⟨hp,hc,hd,hi,_⟩ := table i
  have he : Nat.nth Nat.Prime i.val = pv i := hc ▸ Nat.nth_count hp
  have hmem (k : ℕ) : k ∈ zeroFreeExponents (i.val+1) ↔
      0 ∉ Nat.digits 10 ((pv i)^k) := by
    simp only [zeroFreeExponents,Set.mem_ofPred_eq,Nat.add_sub_cancel,he]
  refine ⟨(hmem _).mpr hd,?_⟩
  intro hi' k hk
  by_contra! h
  have h0 := (hmem _).mp hk
  rw [hi.mpr hi'] at h0
  have hbig : 101 ≤ (101:ℕ)^k :=
    Nat.le_self_pow (by omega) _
  have hone : 101^k % 100 = 1 := by
    simpa only [Nat.ModEq, one_pow, show (1:ℕ)%100=1 by decide] using
      (show 101 ≡ 1 [MOD 100] by decide).pow k
  have hq : 0 < 101^k / 10 := (Nat.div_pos (by omega) (by decide))
  rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) hq] at h0
  exact h0 (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (by omega))))



-- A bounded recursion detects a zero among actual digits only.
private def hit : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => if x = 0 then false else if x % 10 = 0 then true else hit n (x / 10)

private theorem sound (n x : ℕ) (h : hit n x = true) : 0 ∈ Nat.digits 10 x := by
  induction n generalizing x with
  | zero => simp [hit] at h
  | succ n ih =>
    rw [hit] at h
    split at h
    · contradiction
    rw [Nat.digits_def' (by decide) (by omega),List.mem_cons]
    split at h
    · exact Or.inl (by omega)
    · exact Or.inr (ih _ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
private theorem small :
    ∀ i : Fin terms.length, ∀ k : Fin 56, terms.get i < k.val →
      hit 150 ((pv i)^k.val) = true := by
  decide +kernel

theorem checked (i : Fin terms.length) :
    terms.get i ∈ zeroFreeExponents (i.val+1) ∧
    ∀ k ∈ zeroFreeExponents (i.val+1), (i.val = 25 ∨ k < 56) → k ≤ terms.get i := by
  refine ⟨(attained i).1,?_⟩
  intro k hk h
  rcases h with h | h
  · exact (attained i).2 h k hk
  by_contra! hlt
  have hc := (table i).2.1
  have he : Nat.nth Nat.Prime i.val = pv i := hc ▸ Nat.nth_count (table i).1
  simp only [zeroFreeExponents,Set.mem_ofPred_eq,Nat.add_sub_cancel,he] at hk
  exact hk (sound 150 _ (small i ⟨k,h⟩ hlt))

theorem rank_bound (i : Fin terms.length) : Nat.nth Nat.Prime i.val ≤ 373 := by
  obtain ⟨hp,hc,_,_,hl⟩ := table i
  have he : Nat.nth Nat.Prime i.val = pv i := hc ▸ Nat.nth_count hp
  exact he.le.trans hl

end A259084Cert1

theorem OMA.solution : OMA.R_oeis_a259084_R1.H1 := fun i => ⟨A259084Cert1.rank_bound i, A259084Cert1.checked i⟩
