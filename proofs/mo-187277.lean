import OMAStatements.S_mo_187277
import Mathlib

-- Problem: mo-187277
-- Upstream: https://mathoverflow.net/questions/187277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_187277
open OMA.S_mo_187277

lemma expand (p : LPoly) (s : Finset ℤ) (h : ∀ x ∈ p, x.2 ∈ s) :
    evalNeg1 p = ∑ k ∈ s, coeff p k * signPow k := by
  induction p with
  | nil => simp [evalNeg1, coeff]
  | cons x t ih =>
    obtain ⟨c,e⟩ := x
    have he : e ∈ s := h (c,e) (by simp)
    rw [evalNeg1, ih (fun y hy => h y (by simp [hy]))]
    simp [coeff, add_mul, Finset.sum_add_distrib, ite_mul, he]

lemma congrEval {p q : LPoly} (h : lEq p q) : evalNeg1 p = evalNeg1 q := by
  let s := ((p ++ q).map Prod.snd).toFinset
  rw [expand p s (fun x hx => List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, by simp [hx], rfl⟩)),
      expand q s (fun x hx => List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, by simp [hx], rfl⟩))]
  simp only [h _]

lemma signs (a b : ℤ) : signPow (a+b) = signPow a * signPow b := by
  unfold signPow
  split_ifs <;> omega

lemma app (p q : LPoly) : evalNeg1 (p ++ q) = evalNeg1 p + evalNeg1 q := by
  induction p with
  | nil => simp [evalNeg1]
  | cons x t ih => cases x; simp [evalNeg1, ih, add_assoc]

lemma monoEval (c e : ℤ) (q : LPoly) :
    evalNeg1 (q.map (fun x => (c*x.1,e+x.2))) = c * signPow e * evalNeg1 q := by
  induction q with
  | nil => simp [evalNeg1]
  | cons x t ih => cases x; simp only [List.map_cons, evalNeg1, signs, ih]; ring

lemma prodEval (p q : LPoly) : evalNeg1 (lMul p q) = evalNeg1 p * evalNeg1 q := by
  induction p with
  | nil => simp [lMul, evalNeg1]
  | cons x t ih => cases x; rw [lMul, app, monoEval, ih, evalNeg1, add_mul]

lemma invEval (p : LPoly) : evalNeg1 (lInv p) = evalNeg1 p := by
  unfold lInv
  induction p with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨c,e⟩ := x
    have h : signPow (-e) = signPow e := by unfold signPow; split_ifs <;> omega
    simp only [List.map_cons, evalNeg1, h, ih]

lemma shiftEval (p : LPoly) (k : ℤ) :
    evalNeg1 (lShift k p) = signPow k * evalNeg1 p := by
  simpa [lShift, add_comm k] using monoEval 1 k p

lemma negEval (p : LPoly) : evalNeg1 (lNeg p) = -evalNeg1 p := by
  simpa [lNeg, show signPow 0 = 1 by rfl] using monoEval (-1) 0 p

lemma square (p : LPoly) (h : isFoxMilnor p) :
    ∃ s : ℤ, evalNeg1 p = s*s ∨ evalNeg1 p = -(s*s) := by
  obtain ⟨f,k,h|h⟩ := h <;> refine ⟨evalNeg1 f, ?_⟩ <;>
    rw [congrEval h] <;> simp only [negEval, shiftEval, prodEval, invEval] <;>
    unfold signPow <;> split <;> simp

lemma parity (p : LPoly) : evalNeg1 p % 2 = eval1 p % 2 := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases x
    rw [evalNeg1, eval1]
    unfold signPow
    split <;> simp only [mul_neg, mul_one] <;> omega

lemma oddSq (s : ℤ) (h : s % 2 = 1) : s*s % 8 = 1 := by
  rw [Int.mul_emod]
  have hr : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> norm_num

lemma normalized (p : LPoly) (hn : eval1 p = 1 ∨ eval1 p = -1) (hf : isFoxMilnor p) :
    ∃ s : ℤ, (evalNeg1 p = s*s ∨ evalNeg1 p = -(s*s)) ∧ s*s % 8 = 1 := by
  obtain ⟨s,hs⟩ := square p hf
  have hp := parity p
  refine ⟨s,hs,oddSq s ?_⟩
  have ht : s*s % 2 = 1 := by omega
  rw [Int.mul_emod] at ht
  by_contra h
  rw [show s % 2 = 0 by omega] at ht
  norm_num at ht

lemma twist (a : ℤ) :
    isFoxMilnor (twistAlex a) ↔ ∃ m : ℕ, a = -((m : ℤ) * (m + 1)) := by
  constructor
  · intro hf
    obtain ⟨s,hs,h8⟩ := normalized _ (Or.inl (by simp [twistAlex, eval1]; ring)) hf
    have he : evalNeg1 (twistAlex a) = 1 - 4*a := by
      norm_num [twistAlex, evalNeg1, signPow]
      ring
    have eq : 1 - 4*a = s*s := by omega
    have ha : (s.natAbs : ℤ) * s.natAbs = s*s := by
      rw [Int.natCast_natAbs, ← abs_mul, abs_of_nonneg (mul_self_nonneg s)]
    have ho : (s.natAbs : ℤ) % 2 = 1 := by
      rw [← ha, Int.mul_emod] at h8
      by_contra h
      have hh : (s.natAbs : ℤ) % 8 = 0 ∨ (s.natAbs : ℤ) % 8 = 2 ∨
          (s.natAbs : ℤ) % 8 = 4 ∨ (s.natAbs : ℤ) % 8 = 6 := by omega
      rcases hh with h|h|h|h <;> rw [h] at h8 <;> norm_num at h8
    use s.natAbs / 2
    have hm : (s.natAbs : ℤ) = 2 * ((s.natAbs / 2 : ℕ) : ℤ) + 1 := by omega
    rw [hm] at ha
    nlinarith
  · rintro ⟨m,rfl⟩
    refine ⟨[((m : ℤ)+1,1), (-(m : ℤ),0)], 0, Or.inl ?_⟩
    intro k
    norm_num [twistAlex, lShift, lMul, lInv, coeff]
    split_ifs <;> ring

lemma checkPronic (k r : ℕ) :
    hasPronic k r = true ↔ ∃ m ≤ r, m * (m+1) = k := by
  induction r with
  | zero => simp [hasPronic]
  | succ r ih =>
    rw [hasPronic, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h|⟨m,hm,h⟩)
      · exact ⟨r+1, le_rfl, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨m,hm,h⟩
      by_cases he : m = r+1
      · subst m; exact Or.inl h
      · exact Or.inr ⟨m, by omega, h⟩

lemma test (a : ℤ) :
    isNegPronic a = true ↔ ∃ m : ℕ, a = -((m : ℤ) * (m + 1)) := by
  unfold isNegPronic
  split
  · rw [checkPronic]
    constructor
    · rintro ⟨m,_,h⟩
      have he : (m : ℤ) * (m+1) = ((-a).toNat : ℤ) := by exact_mod_cast h
      exact ⟨m, by omega⟩
    · rintro ⟨m,rfl⟩
      have he : (- -((m : ℤ) * (m+1))).toNat = m*(m+1) := by
        rw [neg_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← Nat.cast_mul, Int.toNat_natCast]
      exact ⟨m, by rw [he]; nlinarith, he.symm⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m,rfl⟩
    nlinarith

lemma bound (len : ℕ) (lo : ℤ) (B : ℕ) (h : -lo < (B : ℤ)*(B+1)) :
    countInRange lo len isNegPronic ≤ B := by
  induction len generalizing lo B with
  | zero => simp [countInRange]
  | succ n ih =>
    rw [countInRange]
    split
    · rename_i ht
      obtain ⟨m,rfl⟩ := (test lo).mp ht
      have hm : (m : ℤ) < B := by
        by_contra! hh
        nlinarith
      have hi := ih (-((m : ℤ)*(m+1))+1) m (by omega)
      omega
    · simpa using ih (lo+1) B (by omega)

lemma count (N B : ℕ) (h : N < B*(B+1)) : countFMTwist N ≤ B := by
  apply bound
  rw [neg_neg]
  exact_mod_cast h

lemma density (D : ℕ) (hd : 0 < D) (N : ℕ) (hn : D*D ≤ N) :
    D * countFMTwist N < 2*N+1 := by
  have hdN : D ≤ N := by nlinarith
  have hq : D ≤ N / D := (Nat.le_div_iff_mul_le hd).mpr hn
  have h1 := Nat.mod_add_div N D
  have h2 := Nat.mod_lt N hd
  have hb : N < (N/D+1)*(N/D+1+1) := by
    have := Nat.mul_le_mul_right (N/D+1) (show D ≤ N/D+1+1 by omega)
    nlinarith
  have := Nat.mul_le_mul_left D (count N _ hb)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

lemma obstruction (p : LPoly) (hn : eval1 p = 1 ∨ eval1 p = -1)
    (h : evalNeg1 p % 8 ≠ 1 ∧ evalNeg1 p % 8 ≠ 7) : ¬isFoxMilnor p := by
  intro hf
  obtain ⟨s,hs,h8⟩ := normalized p hn hf
  omega

end OMA.Aux_mo_187277

open OMA.S_mo_187277 OMA.Aux_mo_187277

theorem OMA.solution : type_of% @OMA.S_mo_187277.main := by
  refine ⟨⟨square, normalized⟩, fun a => ⟨twist a, (test a).trans (twist a).symm⟩,
    ⟨?_, ?_, ?_, (fun hf => (by decide : isNegPronic 2 ≠ true) ((test 2).mpr ((twist 2).mp hf))),
      (twist (-2)).mpr ⟨1, by norm_num⟩, ?_, ?_⟩, count, density⟩
  all_goals apply obstruction <;> decide
