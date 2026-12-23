import OMAStatements.S_mo_480289
import Mathlib

/-!
Use the fourteen words of the existing solution expressed as bit masks.
Source: https://github.com/lefttosolve2/open-math-agents/blob/fb05bd55bc7374a06dca9b521e2ab90dec4a13ce/proofs/mo-480289.lean (via LTS Wiki)

Every column after the first two splits the words seven to seven. Thus the
distance bounds at a putative center are all tight. One weighted sum of those
fourteen equalities already gives a contradiction. Its attainable values are
computed by two shifts and a union per column, starting with the singleton {0}.
-/

namespace BinaryCenter

private def word (i : Fin 14) (j : Fin 28) : Bool :=
  let rows : List ℕ := [0, 115005732, 245146968, 183597208, 225039436,
    155120176, 120043968, 258478000, 231105420, 64341728, 213069412,
    59711004, 8323580, 65532]
  rows[i.val]!.testBit j.val

private def weight (i : Fin 14) : ℕ :=
  [1185, 198, 1355, 210, 2292, 1463, 2188, 3595, 2264, 1633, 444, 1289,
    12, 2280][i.val]!

private def cost (j : Fin 28) (b : Bool) :=
  ∑ i, weight i * (if b ≠ word i j then 1 else 0)

private def attainable : List (Fin 28) → ℕ
  | [] => 1
  | j :: js =>
    let rest := attainable js
    (rest <<< cost j false) ||| (rest <<< cost j true)

private lemma reachable (s : Fin 28 → Bool) (js : List (Fin 28)) :
    (attainable js).testBit (js.map fun j => cost j (s j)).sum = true := by
  induction js with
  | nil => simp [attainable]
  | cons j js ih =>
    simp only [attainable, List.map_cons, List.sum_cons, Nat.testBit_or, Bool.or_eq_true]
    cases s j
    · left
      simp [Nat.testBit_shiftLeft, ih]
    · right
      simp [Nat.testBit_shiftLeft, ih]

private lemma tight (s : Fin 28 → Bool) (h : ∀ i, hammingDist s (word i) ≤ 13) :
    ∀ i, hammingDist s (word i) = 13 := by
  have col : ∀ (j : Fin 28) (b : Bool), (if j.val < 2 then 0 else 7) ≤
      ∑ i : Fin 14, if b ≠ word i j then 1 else 0 := by decide +kernel
  have eq : (∑ i, hammingDist s (word i)) = ∑ _ : Fin 14, 13 := by
    apply le_antisymm (Finset.sum_le_sum fun i _ => h i)
    simp only [hammingDist, Finset.card_filter]
    rw [Finset.sum_comm]
    exact le_trans (show (∑ _ : Fin 14, 13) ≤
      ∑ j : Fin 28, if j.val < 2 then 0 else 7 by decide)
      (Finset.sum_le_sum fun j _ => col j (s j))
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp eq i (Finset.mem_univ i)

end BinaryCenter

open BinaryCenter in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480289.main) := by
  intro H
  have diam : ∀ i j, hammingDist (word i) (word j) ≤ 14 := by decide +kernel
  obtain ⟨s,hs⟩ := H 7 (by decide) (Finset.univ.image word)
    (Finset.card_image_le.trans (by decide)) (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact diam i j)
  have he := tight s fun i => hs _ (Finset.mem_image_of_mem word (Finset.mem_univ i))
  have ht : (∑ j, cost j (s j)) = ∑ i, weight i * 13 := by
    unfold cost
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => congrArg (weight i * ·) (he i)
  have hit := reachable s (List.finRange 28)
  rw [← List.ofFn_eq_map, Fin.sum_ofFn, ht] at hit
  exact (by decide +kernel :
    (attainable (List.finRange 28)).testBit (∑ i, weight i * 13) ≠ true) hit
