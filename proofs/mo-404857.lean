import OMAStatements.S_mo_404857
import Mathlib

-- Problem: mo-404857
-- Upstream: https://mathoverflow.net/questions/404857
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_404857

namespace OMA.Aux_mo_404857

variable {n : Nat}

lemma cop (a b : Monom n) :
    monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
  constructor
  · intro h
    funext i
    have := h i
    unfold monomLcm monomAdd
    omega
  · intro h i
    have := congrFun h i
    unfold monomLcm monomAdd at this
    omega

lemma evAdd (a b : Monom n) (x : Fin n → Int) :
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x := by
  induction n with
  | zero => simp [evalMonom]
  | succ n ih =>
    simp only [evalMonom, monomAdd, pow_add]
    have h := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)
    unfold monomAdd at h
    rw [h]
    ring

lemma evMul (a : Monom n) (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spMulMonom a p) x = evalMonom a x * evalSPoly p x := by
  induction p with
  | nil => simp [spMulMonom, evalSPoly]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [spMulMonom, List.map_cons, evalSPoly, evAdd] at ih ⊢
    rw [ih]
    ring

lemma evSub (p q : SPoly n) (x : Fin n → Int) :
    evalSPoly (p ++ spNeg q) x = evalSPoly p x - evalSPoly q x := by
  induction p with
  | nil =>
    induction q with
    | nil => simp [spNeg, evalSPoly]
    | cons t q ih =>
      obtain ⟨m, c⟩ := t
      simp only [List.nil_append, spNeg, List.map_cons, evalSPoly] at ih ⊢
      rw [ih]
      ring
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    rw [List.cons_append, evalSPoly, ih, evalSPoly]
    ring

lemma expGt (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

lemma squareLe (m : Nat) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

end OMA.Aux_mo_404857

open OMA.Aux_mo_404857

theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    refine ⟨?_, ?_, ?_, ?_, cop a b⟩
    · rintro ⟨i, hi, _⟩
      exact lt_irrefl _ hi
    · rintro ⟨i, hi, h⟩ ⟨j, hj, g⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ⟨i, hi.trans_eq (g i hij), fun k hk =>
          (h k hk).trans (g k (lt_trans hk hij))⟩
      · subst j
        exact ⟨i, hi.trans hj, fun k hk => (h k hk).trans (g k hk)⟩
      · exact ⟨j, (h j hij).trans_lt hj, fun k hk =>
          (h k (lt_trans hk hij)).trans (g k hk)⟩
    · by_cases hab : a = b
      · exact Or.inr (Or.inl hab)
      have ex : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
      let s := Finset.univ.filter fun j => a j ≠ b j
      have hs : s.Nonempty := by
        obtain ⟨j, hj⟩ := ex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let i := s.min' hs
      have hi : a i ≠ b i := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
      have he : ∀ j : Fin n, j.val < i.val → a j = b j := by
        intro j hj
        by_contra hn
        have hle : i ≤ j := Finset.min'_le s j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hn⟩)
        exact (not_lt_of_ge hle) hj
      rcases lt_or_gt_of_ne hi with h | h
      · exact Or.inl ⟨i, h, he⟩
      · exact Or.inr (Or.inr ⟨i, h, fun j hj => (he j hj).symm⟩)
    · rintro ⟨i, hi, h⟩
      exact ⟨i, Nat.add_lt_add_right hi _, fun j hj =>
        congrArg (· + c j) (h j hj)⟩
  · intro n a b p q x h
    have ha : monomSub (monomLcm a b) a = b := by
      rw [(cop a b).mp h]
      funext i
      simp [monomSub, monomAdd]
    have hb : monomSub (monomLcm a b) b = a := by
      rw [(cop a b).mp h]
      funext i
      simp [monomSub, monomAdd]
    simp only [sPoly, ha, hb, evSub, evMul, evalSPoly]
    ring
  · intro d n hd _
    exact ⟨(expGt n).trans_le (Nat.pow_le_pow_left hd n),
      Nat.pow_lt_pow_right (by omega : 1 < d) (expGt n)⟩
  · intro d k hd _
    refine ⟨max 4 (k + 1), fun n hn => ?_⟩
    unfold bezoutBound mayrMeyerBound
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by omega : 1 < d)
    apply lt_of_lt_of_le _ (squareLe n (by omega))
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
