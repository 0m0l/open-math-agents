import OMAStatements.S_mo_402619
import Mathlib

-- Problem: mo-402619
-- Upstream: https://mathoverflow.net/questions/402619
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_402619
namespace OMA.Aux_mo_402619

lemma rc {a b : RatC} (h : a.re = b.re) (g : a.im = b.im) : a = b := by
  cases a
  cases b
  simp_all

variable (m : ℕ) (v : Fin (m+1) → RatC) (k : Fin (m+1))

lemma ef : sl2E m (sl2F m v) k =
    ratCMul (ratCOfInt (((k.val : ℤ)+1)*(m-k.val : ℤ))) (v k) := by
  unfold sl2E sl2F
  split
  · simp [show m - (k.val + 1) + 1 = m - k.val by omega]
    apply rc <;> simp [ratCMul, ratCOfInt, Nat.cast_sub (show k.val ≤ m by omega)] <;> ring
  · have h : k.val = m := by omega
    simp [h, ratCMul, ratCOfInt]

lemma fe : sl2F m (sl2E m v) k =
    ratCMul (ratCOfInt ((m-k.val+1 : ℤ)*k.val)) (v k) := by
  unfold sl2F sl2E
  split
  · have h : k.val - 1 < m := by omega
    have e : k.val - 1 + 1 = k.val := by omega
    simp [h, e]
    apply rc <;> simp [ratCMul, ratCOfInt, Nat.cast_sub (show k.val ≤ m by omega)] <;> ring
  · have h : k.val = 0 := by omega
    simp [h, ratCMul, ratCOfInt]

lemma count (n : ℕ) (t : ℤ) :
    (finCount (fun j : Fin n => decide (2 * (j.val : ℤ) = t)) : ℤ) =
    if 0 ≤ t ∧ t < 2 * (n : ℤ) ∧ t % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => simp [finCount]; omega
  | succ n ih =>
    simp only [finCount, Fin.val_castSucc, Nat.cast_add, ih, decide_eq_true_eq]
    split_ifs <;> simp <;> omega

lemma wt (t : ℤ) : weightMult m t =
    if 0 ≤ (m : ℤ) - t ∧ (m : ℤ) - t < 2 * ((m+1 : ℕ) : ℤ) ∧
      ((m : ℤ) - t) % 2 = 0 then 1 else 0 := by
  unfold weightMult sl2Weight
  rw [← count]
  congr 2
  funext j
  simp only [decide_eq_decide]
  omega

lemma sums {n : ℕ} (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]; rfl

lemma counts {n : ℕ} (p : Fin n → Bool) :
    (finCount p : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    simp [Fin.last, apply_ite Nat.cast]

lemma dim {B : ℕ} (h : m ≤ B) : evalOne B (weightMult m) = (m : ℤ)+1 := by
  simp only [evalOne, sums, weightMult, counts, decide_eq_true_eq]
  rw [Finset.sum_comm]
  have e (i : Fin (m+1)) :
      (∑ j : Fin (2*B+1), if sl2Weight m i = (j.val : ℤ) - B then (1 : ℤ) else 0) = 1 := by
    unfold sl2Weight
    let j : Fin (2*B+1) := ⟨B+m-2*i.val, by omega⟩
    rw [Finset.sum_eq_single j]
    · dsimp [j]; split <;> omega
    · intro b _ hb
      have := mt Fin.ext hb
      dsimp [j] at this
      split <;> omega
    · simp
  simp [e]

lemma weyl (t : ℤ) : laurentMul 1 weylDenom (weightMult m) t = weylNum m t := by
  norm_num [laurentMul, finSumInt, weylDenom, weylNum, wt]
  split_ifs <;> omega

lemma conv (f : ℤ → ℤ) (t : ℤ) :
    laurentMul 1 weylDenom f t = f (t-1) - f (t+1) := by
  norm_num [laurentMul, finSumInt, weylDenom]
  ring

lemma diff (t : ℤ) : weightMult m (t-1) - weightMult m (t+1) = weylNum m t := by
  rw [← conv, weyl]

lemma E1 : sl2E m (su2X1 m v) k =
    ratCMul ratCI (ratCAdd (sl2E m (sl2E m v) k) (sl2E m (sl2F m v) k)) := by
  simp only [sl2E, su2X1, vecSmul, vecAdd]
  split <;> apply rc <;> simp [ratCMul, ratCOfInt, ratCI, ratCAdd] <;> ring

lemma E2 : sl2E m (su2X2 m v) k =
    ratCSub (sl2E m (sl2F m v) k) (sl2E m (sl2E m v) k) := by
  simp only [sl2E, su2X2, vecSub]
  split <;> apply rc <;> simp [ratCMul, ratCOfInt, ratCSub] <;> ring

lemma F1 : sl2F m (su2X1 m v) k =
    ratCMul ratCI (ratCAdd (sl2F m (sl2E m v) k) (sl2F m (sl2F m v) k)) := by
  simp only [sl2F, su2X1, vecSmul, vecAdd]
  split <;> apply rc <;> simp [ratCMul, ratCOfInt, ratCI, ratCAdd] <;> ring

lemma F2 : sl2F m (su2X2 m v) k =
    ratCSub (sl2F m (sl2F m v) k) (sl2F m (sl2E m v) k) := by
  simp only [sl2F, su2X2, vecSub]
  split <;> apply rc <;> simp [ratCMul, ratCOfInt, ratCSub] <;> ring

lemma x12 : opBracket (su2X1 m) (su2X2 m) v = vecSmul (ratCOfInt 2) (su2X3 m v) := by
  funext j
  change ratCSub (ratCMul ratCI (ratCAdd (sl2E m (su2X2 m v) j) (sl2F m (su2X2 m v) j)))
    (ratCSub (sl2F m (su2X1 m v) j) (sl2E m (su2X1 m v) j)) = _
  rw [E2, F2, F1, E1, ef, fe]
  apply rc <;> simp [ratCSub, ratCAdd, ratCMul, ratCI, ratCOfInt, vecSmul, su2X3, sl2H, sl2Weight] <;> ring

lemma rel1 : opBracket (sl2H m) (sl2E m) v = vecSmul (ratCOfInt 2) (sl2E m v) := by
  funext j
  simp only [opBracket, vecSub, vecSmul, sl2H, sl2E]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCSub, sl2Weight] <;> ring

lemma rel2 : opBracket (sl2H m) (sl2F m) v = vecSmul (ratCOfInt (-2)) (sl2F m v) := by
  funext j
  simp only [opBracket, vecSub, vecSmul, sl2H, sl2F]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCSub, sl2Weight, Nat.cast_sub] <;> ring

lemma rel3 : opBracket (sl2E m) (sl2F m) v = sl2H m v := by
  funext j
  simp only [opBracket, vecSub, sl2H, ef, fe]
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCSub, sl2Weight] <;> ring

lemma rel5 : opBracket (su2X2 m) (su2X3 m) v = vecSmul (ratCOfInt 2) (su2X1 m v) := by
  funext j
  simp only [opBracket, vecSmul, vecSub, vecAdd, su2X1, su2X2, su2X3, sl2H, sl2E, sl2F]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCI, ratCAdd, ratCSub, sl2Weight, Nat.cast_sub] <;> ring

lemma rel6 : opBracket (su2X3 m) (su2X1 m) v = vecSmul (ratCOfInt 2) (su2X2 m v) := by
  funext j
  simp only [opBracket, vecSmul, vecSub, vecAdd, su2X1, su2X2, su2X3, sl2H, sl2E, sl2F]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCI, ratCAdd, ratCSub, sl2Weight, Nat.cast_sub] <;> ring

lemma rel8 : splitConj m (sl2H m v) = sl2H m (splitConj m v) := by
  funext j
  simp only [sl2H, splitConj]
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj, sl2Weight]

lemma rel9 : splitConj m (sl2E m v) = sl2E m (splitConj m v) := by
  funext j
  simp only [sl2E, splitConj]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj]

lemma rel10 : splitConj m (sl2F m v) = sl2F m (splitConj m v) := by
  funext j
  simp only [sl2F, splitConj]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj, Nat.cast_sub]

lemma rel11 : splitConj m (splitConj m v) = v := by
  funext j
  simp only [splitConj]
  all_goals
    apply rc <;> simp (disch := omega) [ratCConj]

lemma rel13 : su2Struct m (su2X1 m v) = su2X1 m (su2Struct m v) := by
  funext j
  simp only [vecSmul, vecAdd, su2X1, sl2E, sl2F, su2Struct]
  have up (h : m - j.val + 1 < m+1) :
      v ⟨m - j.val + 1, h⟩ = v ⟨m - (j.val - 1), by omega⟩ := by
    congr 1
    ext
    simp only
    omega
  have dn (h : m - j.val - 1 < m+1) :
      v ⟨m - j.val - 1, h⟩ = v ⟨m - (j.val + 1), by omega⟩ := by
    congr 1
  split_ifs <;> try omega
  all_goals
    try simp only [up, dn]
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj, ratCI, ratCAdd, Nat.cast_sub] <;> first | ring1 | simp [show j.val = 0 by omega]

lemma rel14 : su2Struct m (su2X2 m v) = su2X2 m (su2Struct m v) := by
  funext j
  simp only [vecSub, su2X2, sl2E, sl2F, su2Struct]
  have up (h : m - j.val + 1 < m+1) :
      v ⟨m - j.val + 1, h⟩ = v ⟨m - (j.val - 1), by omega⟩ := by
    congr 1
    ext
    simp only
    omega
  have dn (h : m - j.val - 1 < m+1) :
      v ⟨m - j.val - 1, h⟩ = v ⟨m - (j.val + 1), by omega⟩ := by
    congr 1
  split_ifs <;> try omega
  all_goals
    try simp only [up, dn]
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj, ratCSub, Nat.cast_sub] <;> first | ring1 | simp [show j.val = 0 by omega]

lemma rel15 : su2Struct m (su2X3 m v) = su2X3 m (su2Struct m v) := by
  funext j
  simp only [vecSmul, su2X3, sl2H, su2Struct]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj, ratCI, sl2Weight, Nat.cast_sub] <;> ring

lemma rel17 (r : ℕ) (v : Fin (2*r+1) → RatC) : su2Struct (2 * r) (su2Struct (2 * r) v) = v := by
  funext j
  simp only [su2Struct]
  have e : (⟨2*r - (2*r - j.val), by omega⟩ : Fin (2*r+1)) = j := by ext; simp; omega
  simp only [e]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj]

lemma rel19 (r : ℕ) (v : Fin (2*r+1+1) → RatC) : su2Struct (2 * r + 1) (su2Struct (2 * r + 1) v) = vecSmul (ratCOfInt (-1)) v := by
  funext j
  simp only [vecSmul, su2Struct]
  have e : (⟨2*r+1 - (2*r+1 - j.val), by omega⟩ : Fin (2*r+1+1)) = j := by ext; simp; omega
  simp only [e]
  split_ifs <;> try omega
  all_goals
    apply rc <;> simp (disch := omega) [ratCMul, ratCOfInt, ratCConj]

lemma pairDim (a b B : ℕ) (ha : a ≤ B) (hb : b ≤ B) :
    evalOne2D B (complexPairChar a b) = 2 * (((a : ℤ)+1)*(b+1)) := by
  have ea := dim a ha
  have eb := dim b hb
  simp only [evalOne, sums] at ea eb
  simp only [evalOne2D, sums, complexPairChar, Finset.sum_add_distrib,
    ← Finset.mul_sum, ea, eb, ← Finset.sum_mul]
  ring

lemma pairW (a b : ℕ) (x y : ℤ) :
    laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) x y =
      weylNum a x * weylNum b y + weylNum b x * weylNum a y := by
  rw [← diff, ← diff, ← diff, ← diff]
  norm_num [laurentMul2D, finSumInt, weylDenom, complexPairChar]
  ring

end OMA.Aux_mo_402619
open OMA.Aux_mo_402619

theorem OMA.solution : type_of% @OMA.S_mo_402619.main := by
  refine ⟨fun m v => ⟨rel1 m v, rel2 m v, rel3 m v, x12 m v, rel5 m v, rel6 m v⟩,
    ⟨fun m v => ⟨rel8 m v, rel9 m v, rel10 m v, rel11 m v⟩,
     fun m v => ⟨rel13 m v, rel14 m v, rel15 m v⟩, rel17, fun r v => ⟨rel19 r v, ?_⟩⟩,
    ?_, ?_, ?_⟩
  · intro h k
    have e := rel19 r v
    rw [h, h] at e
    have a := congrArg RatC.re (congrFun e k)
    have b := congrArg RatC.im (congrFun e k)
    simp [vecSmul, ratCMul, ratCOfInt] at a b
    apply rc <;> simp [ratCOfInt] <;> linarith
  · intro m
    refine ⟨?_, dim m le_rfl, weyl m⟩
    intro k
    rw [wt, wt]
    split_ifs <;> omega
  · intro m
    refine ⟨dim m le_rfl, weyl m, ?_, ?_⟩
    · have h := dim m le_rfl
      simp only [evalOne, sums] at h
      simp only [evalOne, sums, selfConjRealChar, ← Finset.mul_sum, h]
    · intro k
      rw [conv, ← diff]
      simp only [selfConjRealChar]
      ring
  · intro a b
    refine ⟨?_, ?_, pairDim a b _ (le_max_left _ _) (le_max_right _ _), pairW a b⟩
    · intro x y
      unfold complexPairChar
      ring
    · intro h
      refine ⟨a, b, ?_⟩
      simp only [wt]
      split_ifs <;> omega
