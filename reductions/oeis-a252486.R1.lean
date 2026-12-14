import OMAStatements.S_oeis_a252486

/-! For a divisor p of n, scaling a representation of p^6 gives one of n^6
with the same length. For large primes it suffices to represent the quintic gap
p^6-(p-1)^6. For primes through 10^200 we instead use a certified interval
of unrestricted sums, adjoining one unit. Source: https://oeis.org/A252486 -/

namespace OMA.R_oeis_a252486_R1
open OMA.S_oeis_a252486

private theorem initial : a 2 = 64 := by
  change sInf {k | (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^6 = 2^6)} = 64
  have witness : (∃ f : Fin 64 → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^6 = 2^6) := ⟨fun _ => 1,by decide,by simp⟩
  apply le_antisymm (Nat.sInf_le (show 64 ∈ {k | (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^6 = 2^6)} from witness))
  apply le_csInf (show ({k | (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^6 = 2^6)} : Set ℕ).Nonempty from ⟨64,witness⟩)
  intro k hk
  obtain ⟨f,hf,val⟩ := hk
  have ones (i : Fin k) : f i = 1 := by have := hf i; omega
  simpa [ones] using val.ge

private theorem dilate {d k m : ℕ} (hm : 0 < m) (h : (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < d) ∧ ∑ i, (f i)^6 = d^6)) : (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < (d*m)) ∧ ∑ i, (f i)^6 = (d*m)^6) := by
  obtain ⟨f,hf,v⟩ := h
  refine ⟨fun i => f i*m,fun i => ⟨Nat.mul_pos (hf i).1 hm,
    Nat.mul_lt_mul_of_pos_right (hf i).2 hm⟩,?_⟩
  simp only [Nat.mul_pow,← Finset.sum_mul,v]

private theorem join_gap {n b : ℕ} (hb : 0 < b) (hbn : b < n)
    (rep : ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = (n^6-b^6)) : ∃ k ≤ 64, (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^6 = n^6) := by
  obtain ⟨l,pos,len,val⟩ := rep
  have hpow : b^6 ≤ n^6 := Nat.pow_le_pow_left hbn.le _
  have total : b^6 + (l.map (· ^ 6)).sum = n^6 := by omega
  let terms := b::l
  have total' : (terms.map (· ^ 6)).sum = n^6 := by simpa [terms] using total
  refine ⟨terms.length,by simp [terms]; omega,fun i : Fin terms.length => terms[(i : ℕ)],?_,?_⟩
  · intro i
    change 0 < terms[(i : ℕ)] ∧ terms[(i : ℕ)] < n
    have mem := List.getElem_mem (l := terms) i.isLt
    change terms[(i : ℕ)] ∈ b::l at mem
    rcases List.mem_cons.mp mem with eq | hl
    · rw [eq]; exact ⟨hb,hbn⟩
    · refine ⟨pos _ hl,?_⟩
      have mem' : terms[(i : ℕ)] ^ 6 ∈ l.map (· ^ 6) := List.mem_map_of_mem hl
      have small := List.le_sum_of_mem mem'
      by_contra! hn
      have H := Nat.pow_le_pow_left hn 6
      have hbpow : 0 < b^6 := by positivity
      omega
  · have eq := congrArg List.sum (List.ofFn_getElem_eq_map terms (fun t : ℕ => t^6))
    simpa only [List.sum_ofFn,total'] using eq

private theorem small_tail (n : ℕ) (h : 2 ≤ n) (h' : n ≤ 8) : ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = (n^6-1) := by
  interval_cases n
  · exact ⟨List.replicate 63 1,by decide,by decide,by decide⟩
  · exact ⟨List.replicate 24 1 ++ List.replicate 11 2,by decide,by decide,by decide⟩
  · exact ⟨[1,1,2,2,2,2,2,2,2,3,3,3,3,3],by decide,by decide,by decide⟩
  · exact ⟨List.replicate 14 1 ++ [2,2] ++ List.replicate 10 3 ++ [4,4],
      by decide,by decide,by decide⟩
  · exact ⟨List.replicate 9 1 ++ [2,2,2,3,3,3,3,4,4,4,5,5],by decide,by decide,by decide⟩
  · exact ⟨List.replicate 7 1 ++ List.replicate 8 2 ++ [4,4,5,6,6],by decide,by decide,by decide⟩
  · exact ⟨[1,1,3,4,4,4,5,5,5,5,6,6,6,6],by decide,by decide,by decide⟩

/-- A complete interval of ordinary positive sixth-power sums. -/
def H1 : Prop := ∀ x : ℕ, 518805 ≤ x → x ≤ (10^200)^6 → ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = x

/-- The residual large-prime problem only concerns gaps between adjacent
sixth powers, polynomials of degree five. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10^200 < p → ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = (p^6-(p-1)^6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252486.main := by
  intro block tail n hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have good : ∃ k ≤ 64, (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < p) ∧ ∑ i, (f i)^6 = p^6) := by
    by_cases hsmall : p ≤ 8
    · apply join_gap (b := 1) (by decide) hp.one_lt
      simpa using small_tail p hp.two_le hsmall
    by_cases hlim : p ≤ 10^200
    · apply join_gap (b := 1) (by decide) hp.one_lt
      simp only [one_pow]
      have lower := Nat.pow_le_pow_left (show 9 ≤ p by omega) 6
      have upper := Nat.pow_le_pow_left hlim 6
      exact block _ (by norm_num at lower; omega) (by omega)
    · exact join_gap (b := p-1) (by have := hp.two_le; omega) (by omega)
        (tail p hp (by omega))
  obtain ⟨k,hk,v⟩ := good
  obtain ⟨m,hm⟩ := Nat.minFac_dvd n
  have hmpos : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz,Nat.mul_zero] at hm
    omega
  have scaled := dilate hmpos v
  change (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < (n.minFac*m)) ∧ ∑ i, (f i)^6 = (n.minFac*m)^6) at scaled
  rw [← hm] at scaled
  rw [initial]
  exact (Nat.sInf_le (s := {k | (∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^6 = n^6)}) scaled).trans hk

end OMA.R_oeis_a252486_R1
