import OMAReductions.R_mo_511219_R1_H3_R1

/-! Evaluate the near-fan coefficient tests through 24 vertices. The kernel
checks the complete list after a factorial quotient replaces each binomial. -/

namespace AssocShell

def F (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

end AssocShell

namespace AssocShell

private def quickF (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k=0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * ((v-3+k).factorial / (k.factorial*(v-3).factorial)) / (v-2) : ℕ) : ℤ) else 0

private theorem fan_quick : F = quickF := by
  funext v k
  simp [F, quickF,Nat.choose_eq_factorial_div_factorial (Nat.le_add_left k (v-3))]

private def quickP (v j k : ℕ) :=
  ((List.range (k+1)).map (fun i => quickF j i * quickF (v-j) (k-i))).sum

private def quickN (v j k : ℕ) := shift (quickF v) 1 k + quickF (v-1) k +
  shift (quickF (v-1)) 1 k -2*shift (quickF (v-1)) 2 k -
  shift (quickP v j) 1 k + shift (quickP v j) 2 k

private theorem pair_quick : P = quickP := by
  funext n j k
  have h : (List.range (k+1)).toFinset = Finset.range (k+1) := by ext; simp
  simp [P,quickP, fan_quick, ←List.sum_toFinset _ (List.nodup_range ..), h]

private theorem near_quick : N=quickN := by funext n j k; simp [N, quickN, fan_quick,pair_quick]

private def checkRow (n : ℕ) : Bool := (List.range (n/2+1)).all fun j =>
  2 > j || (List.range (n-2)).all fun k =>
    1 > k || decide (quickN n j (k-1) * quickN n j (k+1) ≤ quickN n j k ^ 2)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
private theorem rows24 : ∀ n : Fin 25, checkRow n.val = true := by decide +kernel

theorem small_gons (n j k : ℕ) (hn : n ≤ 24) (hj : 2 ≤ j) (hr : 2*j ≤ n)
    (hk : 1 ≤ k) (he : k < n-2) : N n j (k-1) * N n j (k+1) ≤ N n j k ^ 2 := by
  rw [near_quick]
  have cert := rows24 ⟨n, by omega⟩
  simp only [checkRow,List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at cert
  have a := cert j (by omega)
  rcases a with a | a
  · omega
  · exact (a k he).resolve_left (by omega)

end AssocShell

theorem OMA.solution : OMA.R_mo_511219_R1_H3_R1.H1 := by
  exact AssocShell.small_gons
