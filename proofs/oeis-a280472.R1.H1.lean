import OMAReductions.R_oeis_a280472_R1

/-! Verification of Zhi-Wei Sun’s octagonal and strict-partition representations through 10000. Qing-Hu Hou previously checked positivity numerically through one billion (OEIS A280472). -/
namespace PartitionCheck
open Nat.Partition

def bounded (n k : ℕ) : Finset n.Partition :=
  restricted n (fun i => i ≤ k ∧ ¬Even i)

private theorem step (n k : ℕ) :
    (bounded n (k+1)).card = (bounded n k).card +
      if k+1 ≤ n ∧ ¬Even (k+1) then (bounded (n-(k+1)) (k+1)).card else 0 := by
  have h := Finset.card_filter_add_card_filter_not (s := bounded n (k+1)) (fun p => k+1 ∈ p.parts)
  have h1 : (bounded n (k+1)).filter (fun p => k+1 ∉ p.parts) = bounded n k := by
    ext p; simp [bounded, restricted]; grind
  rw [h1] at h
  rw [← h, add_comm]
  congr
  split_ifs with h2
  · obtain ⟨h2, h3⟩ := h2
    let e := partitionWithPartEquiv (by omega : 1 ≤ k+1) h2
    apply Finset.card_bij' (fun p hp => e ⟨p, (Finset.mem_filter.1 hp).2⟩) (fun q _ => (e.symm q).1)
    all_goals intro p hp
    all_goals have := hp
    all_goals simp_all [e, bounded, restricted]
    exact fun i hi => this.1 i (Multiset.mem_of_mem_erase hi)
  · simp [bounded, restricted, Finset.filter_eq_empty_iff]
    grind [le_of_mem_parts]

private theorem base (n : ℕ) : (bounded n 0).card = if n = 0 then 1 else 0 := by
  rcases n with _|n
  · simp [bounded, restricted]
  · simp [bounded, restricted, Finset.filter_eq_empty_iff]
    intro p
    by_contra! h
    simpa [Multiset.sum_eq_zero fun x hx => (h x hx).1] using p.parts_sum

def count : ℕ → ℕ → ℕ → ℕ
  | b+1, n, k+1 => count b n k + if k+1 ≤ n ∧ ¬Even (k+1) then count b (n-(k+1)) (k+1) else 0
  | _, n, _ => if n = 0 then 1 else 0

theorem correct (b n k : ℕ) (h : n+k ≤ b) : (bounded n k).card = count b n k := by
  induction b generalizing n k with
  | zero =>
    obtain rfl : k=0 := by omega
    exact base n
  | succ b ih =>
    cases k with
    | zero => exact base n
    | succ k =>
      rw [count, step, ih n k (by omega)]
      split_ifs with yes
      · rw [ih _ _ (by omega)]
      · rfl

theorem strict (n : ℕ) : (distincts n).card = count (n+n) n n := by
  rw [← card_odds_eq_card_distincts, ← correct _ _ _ le_rfl]
  congr 1
  ext p
  simp [bounded, odds, restricted]
  grind [le_of_mem_parts]

end PartitionCheck

namespace OctagonalCoverage
open PartitionCheck OMA.S_oeis_a280472

private def shifts (value : α → ℕ) (mask : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (mask <<< value x) ||| shifts value mask xs

private theorem shifts_sound {value : α → ℕ} {mask n : ℕ} {xs : List α}
    (h : (shifts value mask xs).testBit n) :
    ∃ x j, mask.testBit j ∧ n = value x + j := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp [shifts] at h
    rcases h with ⟨hx, hbit⟩ | h
    · exact ⟨x, n-value x, hbit, by omega⟩
    · exact ih h

private def total := shifts (fun x => x*(3*x-2)) (shifts (fun y => y*(3*y+2))
  (shifts (fun m => count (m+m) m m) 1 (List.range 44)) (List.range 60)) (List.range 60)

private theorem all_bits : ((total >>> 1) &&& (2^10000-1)) = 2^10000-1 := by
  decide +kernel

theorem witness : OMA.R_oeis_a280472_R1.H1 := by
  intro n hn hN
  have h := congrArg (fun v : ℕ => v.testBit (n-1)) all_bits
  have hi : n-1 < 10000 := by omega
  have e : 1+(n-1)=n := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.and_true,Nat.testBit_shiftRight,e] at h
  obtain ⟨x,i,hi,hx⟩ := shifts_sound h
  obtain ⟨y,j,hj,hy⟩ := shifts_sound hi
  obtain ⟨m,k,hk,hm⟩ := shifts_sound hj
  have hk' := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
  refine (Set.ncard_pos ((Set.finite_Iic (n,n,n)).subset ?_)).2 ⟨⟨x,y,q m⟩,⟨m,rfl⟩,?_⟩
  · rintro ⟨x,y,v⟩ ⟨_,e⟩
    have := Nat.mul_le_mul_left x (show x ≤ 3*x-2 by omega)
    have := Nat.mul_le_mul_left y (show y ≤ 3*y+2 by omega)
    have := Nat.le_mul_self x
    have := Nat.le_mul_self y
    simp only [Set.mem_Iic, Prod.mk_le_mk] at e ⊢
    omega
  · simp only [q, strict]
    omega

end OctagonalCoverage

theorem OMA.solution : OMA.R_oeis_a280472_R1.H1 := by
  exact OctagonalCoverage.witness
