import OMAStatements.S_arxiv_1905_05723
import Mathlib

open Finset Function
open OMA.S_arxiv_1905_05723


private def pos (m : ℕ) (l : ℕ → ℕ) (i : ℕ) := l i + (m-1-i)

private lemma revSum (m : ℕ) : ∑ i ∈ range m, (m-1-i) = ∑ i ∈ range m, i := by
  exact Finset.sum_range_reflect (fun i => i) m

private lemma stable {m k l} (h : IsPartitionIn m k l) : IsPartitionIn m k (seidelShift m k l) := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold seidelShift
  split_ifs with ht
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have := ha hij
      dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · intro i hi; simp [Nat.not_lt.mpr hi]
  · exact ⟨fun i j hij => ha (by omega : i+1 ≤ j+1), (ha (by decide : 0 ≤ 0+1)).trans hb, fun i hi => hc _ (by omega)⟩

private lemma step {m k l} (hm : 0 < m) (h : IsPartitionIn m k l) (f : ℕ → ℕ) :
    ∑ i ∈ range m, f (pos m (seidelShift m k l) i) = ∑ i ∈ range m, f ((pos m l i + 1) % (m+k)) := by
  obtain ⟨a,b,c⟩ := h
  unfold seidelShift
  split_ifs with ht
  · apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    have := a (Nat.zero_le i)
    unfold pos
    simp only [if_pos hi]; rw [Nat.mod_eq_of_lt (by omega)]; congr 1 <;> omega
  · cases m with
    | zero => omega
    | succ s =>
      rw [sum_range_succ, sum_range_succ']
      congr 1
      · apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
        have := a (Nat.zero_le (i+1))
        unfold pos; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; congr 1 <;> omega
      · unfold pos; dsimp only; rw [c (s+1) le_rfl]; have he : l 0 + (s+1-1-0) + 1 = s+1+k := by omega
        rw [he]; simp

private lemma iterSum {m k} (hm : 0 < m) (p : ℕ) (l) (h : IsPartitionIn m k l) (f : ℕ → ℕ) :
    ∑ i ∈ range m, f (pos m ((seidelShift m k)^[p] l) i) = ∑ i ∈ range m, f ((pos m l i + p) % (m+k)) := by
  induction p generalizing l with
  | zero =>
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    have := h.1 (Nat.zero_le i); have := h.2.1
    simp [pos,Nat.mod_eq_of_lt (show l i + (m-1-i) < m+k by omega)]
  | succ p ih =>
    rw [iterate_succ_apply, ih _ (stable h), step hm h (fun x => f ((x+p)%(m+k)))]
    simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 p]

private lemma rot (n a : ℕ) [NeZero n] : ∑ p ∈ range n, (a+p)%n = ∑ p ∈ range n, p := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  convert Equiv.sum_comp (Equiv.addRight (⟨a%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) (fun x : Fin n => x.val) using 1
  apply sum_congr rfl; intro i _; change (a+i.val)%n = (i.val+a%n)%n; rw [Nat.add_mod_mod,Nat.add_comm]

private lemma total (m k : ℕ) (l) (h : IsPartitionIn m k l) :
    ((∑ p ∈ range (m+k), size m ((seidelShift m k)^[p] l) : ℕ) : ℚ) = 1/2*k*m*(m+k) := by
  cases m with
  | zero => simp [size]
  | succ s =>
    let m := s+1
    have hm : 0 < m := by dsimp [m]; omega
    haveI : NeZero (m+k) := ⟨by omega⟩
    have hh := sum_congr (s₁ := range (m+k)) rfl (fun p _ => iterSum hm p l h id)
    rw [sum_comm (s := range (m+k)) (t := range m) (f := fun p i => id ((pos m l i + p) % (m+k)))] at hh
    simp only [id_eq,rot,pos,sum_add_distrib,revSum,sum_const,card_range,smul_eq_mul] at hh
    change (∑ p ∈ range (m+k), size m ((seidelShift m k)^[p] l)) + (m+k)*(∑ i ∈ range m, i) = m*(∑ i ∈ range (m+k), i) at hh
    have h1 := sum_range_id_mul_two (m+k)
    have h2 := sum_range_id_mul_two m
    have hn : m+k-1+1=m+k := by omega
    have hd : m-1+1=m := by omega
    change ((∑ p ∈ range (m+k), size m ((seidelShift m k)^[p] l) : ℕ) : ℚ) = _
    zify at hh h1 h2 hn hd
    push_cast at *
    change _ = 1/2*(k:ℚ)*(s+1:ℚ)*((s+1:ℚ)+k)
    qify at hh h1 h2 hn hd
    grind



theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨total m k, ?_⟩
  intro l u hl hu hs
  by_contra! hn
  have hp : 0 < m+k := by
    by_contra! he
    have hz : m=0 := by omega
    simp [hz,size] at hs
  have hlt := Finset.sum_lt_sum (s := range (m+k)) (fun p _ => hn p) ⟨0,mem_range.mpr hp,by simpa using hs⟩
  have he := (total m k u hu).trans (total m k l hl).symm
  exact (ne_of_lt hlt) (by exact_mod_cast he)
