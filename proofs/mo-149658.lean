import OMAStatements.S_mo_149658
import Mathlib

-- Problem: mo-149658
-- Upstream: https://mathoverflow.net/questions/149658
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_149658
open OMA.S_mo_149658

noncomputable def D (f : ℝ → ℝ) := deriv f
noncomputable def P (a : ℝ) (n : ℕ) (x : ℝ) := (x-a)^n / (n.factorial : ℝ)

lemma step (a : ℝ) (n : ℕ) : D (P a (n+1)) = P a n := by
  funext x
  unfold D P
  refine ((((hasDerivAt_id' x).sub_const a).pow (n+1)).div_const ((n+1).factorial : ℝ)).deriv.trans ?_
  simp [Nat.factorial_succ]
  field_simp

lemma jet (a : ℝ) (k n : ℕ) : D^[k] (P a n) a = if k = n then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [P]
    | succ n => simp [P]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | succ n => rw [step, ih]; simp
    | zero =>
      have hz : D (P a 0) = fun _ => 0 := by funext x; unfold D P; simp
      have h : D^[k] (fun _ => 0) = fun _ => 0 :=
        Function.iterate_fixed (show D (fun _ => 0) = fun _ => 0 by funext x; simp [D]) k
      rw [hz, h]
      simp

variable {m : ℕ}

noncomputable def sep (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (q : (Fin m → ℝ) × ℝ) :=
  g q.2 * ∏ j, f j (q.1 j)

lemma timeSep (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (k : ℕ) :
    partialT^[k] (sep g f) = sep (D^[k] g) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext q
    unfold partialT sep D
    exact deriv_mul_const_field (u := D^[k] g) (x := q.2) (∏ j, f j (q.1 j))

lemma spaceOne (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (i : Fin m) :
    partialX i (sep g f) = sep g (Function.update f i (D (f i))) := by
  funext q
  have splitProd (b : Fin m → ℝ → ℝ) (x : Fin m → ℝ) :
      (∏ j, b j (x j)) = b i (x i) * ∏ j ∈ Finset.univ.erase i, b j (x j) :=
    (Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i)).symm
  have h (s : ℝ) : sep g f (Function.update q.1 i s, q.2) =
      g q.2 * (f i s * ∏ j ∈ Finset.univ.erase i, f j (q.1 j)) := by
    unfold sep
    rw [splitProd]
    simp only [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold partialX
  simp only [h, deriv_const_mul_field, deriv_mul_const_field]
  unfold sep D
  rw [splitProd, Function.update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma spaceIter (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (i : Fin m) (k : ℕ) :
    (partialX i)^[k] (sep g f) = sep g (Function.update f i (D^[k] (f i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, spaceOne, Function.update_self,
      Function.update_idem, Function.iterate_succ_apply']

lemma spaceList (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (α : Fin m → ℕ)
    (l : List (Fin m)) (hl : l.Nodup) :
    l.foldr (fun i acc => (partialX i)^[α i] acc) (sep g f) =
      sep g (fun j => if j ∈ l then D^[α j] (f j) else f j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih hd, spaceIter]
    apply congrArg (sep g)
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

lemma mixed (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (α : Fin m → ℕ) (k : ℕ) :
    partialMulti α k (sep g f) = sep (D^[k] g) (fun j => D^[α j] (f j)) := by
  unfold partialMulti partialXMulti
  rw [timeSep, spaceList _ _ _ _ (List.nodup_finRange m)]
  simp [List.mem_finRange]

lemma delta (p : (Fin m → ℝ) × ℝ) (a b : (Fin m → ℕ) × ℕ) :
    partialMulti b.1 b.2 (sep (P p.2 a.2) (fun j => P (p.1 j) (a.1 j))) p =
      if b = a then 1 else 0 := by
  classical
  rw [mixed]
  simp only [sep, jet]
  by_cases h : b = a
  · subst b; simp
  rw [if_neg h]
  by_cases ht : b.2 = a.2
  · have hn : ∃ i, b.1 i ≠ a.1 i := by
      by_contra! he
      exact h (Prod.ext (funext he) ht)
    obtain ⟨i, hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  · rw [if_neg ht, zero_mul]

lemma commute (φ : ℝ → ℝ) (u : (Fin m → ℝ) × ℝ → ℝ) (α : Fin m → ℕ)
    (l : List (Fin m)) :
    l.foldr (fun i acc => (partialX i)^[α i] acc) (fun q => φ q.2 * u q) =
      fun p => φ p.2 * l.foldr (fun i acc => (partialX i)^[α i] acc) u p := by
  have iter (i : Fin m) (v : (Fin m → ℝ) × ℝ → ℝ) (k : ℕ) :
      (partialX i)^[k] (fun q => φ q.2 * v q) =
        fun p => φ p.2 * (partialX i)^[k] v p := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext p
      unfold partialX
      exact deriv_const_mul_field (v := fun s => (partialX i)^[k] v (Function.update p.1 i s, p.2)) (x := p.1 i) (φ p.2)
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, iter]; rfl

end OMA.Aux_mo_149658

open OMA.S_mo_149658 OMA.Aux_mo_149658

theorem OMA.solution : type_of% @OMA.S_mo_149658.main := by
  classical
  intro m S c
  constructor
  · intro h a ha ht p
    have hg : ContDiff ℝ (⊤ : ℕ∞) (P p.2 a.2) := by
      unfold P
      fun_prop
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin m → ℝ) × ℝ =>
        ∏ j, P (p.1 j) (a.1 j) (q.1 j)) := by
      apply contDiff_prod
      intro j _
      unfold P
      fun_prop
    have he := h _ _ hg hu p
    change applyDiffOp S c (sep (P p.2 a.2) (fun j => P (p.1 j) (a.1 j))) p = _ at he
    have hz : P p.2 a.2 p.2 = 0 := by simp [P, zero_pow ht.ne']
    rw [hz, zero_mul] at he
    simpa [applyDiffOp, delta, ha] using he
  · intro h φ u _ _ p
    unfold applyDiffOp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rcases Nat.eq_zero_or_pos b.2 with he | hp
    · simp only [he, partialMulti, Function.iterate_zero_apply, partialXMulti,
        commute φ u b.1 (List.finRange m)]
      ring
    · simp [h b hb hp p]
