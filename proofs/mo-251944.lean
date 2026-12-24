import OMAStatements.S_mo_251944
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_251944
namespace CyclicProof

variable {k A : Type*} [CommRing k] [Ring A] {n : ℕ}

private lemma kernel [Nontrivial k] (L : LinearFormTruncPoly2 k) :
    ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w, L.toFun (v.mul w) = 0 := by
  let x : TruncPoly2 k := ⟨0, 1, 0⟩
  let y : TruncPoly2 k := ⟨0, 0, 1⟩
  have aux (v : TruncPoly2 k) (h : v.c0 = 0) (hv : L.toFun v = 0) (w : TruncPoly2 k) :
      L.toFun (v.mul w) = 0 := by
    have e : v.mul w = TruncPoly2.smul w.c0 v := by
      simp [TruncPoly2.mul, TruncPoly2.smul, h, mul_comm]
    rw [e, L.map_smul, hv, mul_zero]
  by_cases hx : L.toFun x = 0
  · exact ⟨x, fun e => one_ne_zero (congrArg TruncPoly2.c1 e), aux x rfl hx⟩
  · let v := (TruncPoly2.smul (-L.toFun y) x).add (TruncPoly2.smul (L.toFun x) y)
    refine ⟨v, ?_, aux v ?_ ?_⟩
    · intro e
      apply hx
      simpa [v, x, y, TruncPoly2.smul, TruncPoly2.add, TruncPoly2.zero] using
        congrArg TruncPoly2.c2 e
    · simp [v, x, y, TruncPoly2.smul, TruncPoly2.add]
    · unfold v
      rw [L.map_add, L.map_smul, L.map_smul]
      ring

private lemma der_ext {D E : DerTruncPoly2 k} (h : D.toFun = E.toFun) : D = E := by
  cases D
  cases E
  congr

private lemma obstruction [Nontrivial k] (Δ : DerTruncPoly2 k → TruncPoly2 k)
    (hb : ∀ (z : TruncPoly2 k) (D : DerTruncPoly2 k),
      D.toFun z = (Δ (DerTruncPoly2.act z D)).add (z.mul (Δ D)).neg) : False := by
  let D : DerTruncPoly2 k :=
    { toFun := fun w => ⟨0, 0, w.c1⟩
      map_add := by intros; simp [TruncPoly2.add]
      map_smul := by intros; simp [TruncPoly2.smul]
      leibniz := by intros; simp [TruncPoly2.mul, TruncPoly2.add] }
  let x : TruncPoly2 k := ⟨0, 1, 0⟩
  have he : DerTruncPoly2.act x D = DerTruncPoly2.act TruncPoly2.zero D := by
    apply der_ext
    funext w
    simp [DerTruncPoly2.act, x, D, TruncPoly2.zero, TruncPoly2.mul]
  have h₀ := congrArg TruncPoly2.c2 (hb TruncPoly2.zero D)
  have h₁ := congrArg TruncPoly2.c2 (hb x D)
  rw [he] at h₁
  simp only [D, x, TruncPoly2.zero, TruncPoly2.add, TruncPoly2.neg, TruncPoly2.mul,
    zero_mul, add_zero, neg_zero] at h₀ h₁
  exact one_ne_zero (h₁.trans h₀.symm)

private lemma dual (k : Type*) [CommRing k] :
    (∀ u v : DualNum k, (u.mul v).trace = (v.mul u).trace) ∧
    (∀ v : DualNum k, (∀ w : DualNum k, (v.mul w).trace = 0) → v = ⟨0, 0⟩) ∧
    (∀ (c : k) (z : DualNum k),
      DualNum.eulerDer c z = (DualNum.mk (-(z.c0 * c)) 0).add (z.mul ⟨-c, 0⟩).neg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    unfold DualNum.trace DualNum.mul
    dsimp
    ring
  · intro v hv
    have h₀ := hv ⟨0, 1⟩
    have h₁ := hv ⟨1, 0⟩
    simp [DualNum.mul, DualNum.trace] at h₀ h₁
    exact congrArg₂ DualNum.mk h₀ h₁
  · intro c z
    simp [DualNum.eulerDer, DualNum.add, DualNum.mul, DualNum.neg, mul_comm]

private lemma sign_succ (k : Type*) [CommRing k] (r : ℕ) :
    signPow k (r + 1) = -signPow k r := by
  simp [signPow, pow_succ]

private lemma cons_val {d : ℕ} (a : Fin d → A) (i : ℕ) (h : i+1 < d+1) :
    (Fin.cons 1 a : Fin (d+1) → A) ⟨i+1, h⟩ = a ⟨i, by omega⟩ :=
  (Fin.cons_succ (α := fun _ => A) (1 : A) a (⟨i, by omega⟩ : Fin d))

private lemma insert_zero (a : Fin (n + 1) → A) :
    faceTuple 0 (Fin.cons 1 a) = a := by
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [faceTuple]
  · simp [faceTuple, cons_val]
    rfl

private lemma insert_succ (i : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceTuple i.succ.castSucc (Fin.cons 1 a) = Fin.cons 1 (faceTuple i.castSucc a) := by
  have hi : i.val ≤ n := by omega
  have hi' : i.val + 1 ≤ n + 1 := by omega
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [faceTuple, hi']
  · simp only [Fin.cons_succ, faceTuple, Fin.val_castSucc, Fin.val_succ,
      dif_pos hi', dif_pos hi, cons_val, Nat.succ_lt_succ_iff, Nat.succ.injEq]

private lemma homotopy (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    barCoboundary (extraDeg f) a + extraDeg (barCoboundary f) a = f a := by
  change barCoboundary (extraDeg f) a + barCoboundary f (Fin.cons 1 a) = _
  unfold barCoboundary
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  have hz : signPow k 0 = 1 := pow_zero _
  change (∑ i : Fin (n + 1), signPow k i.val * f (Fin.cons 1 (faceTuple i.castSucc a))) +
    (signPow k 0 * f (faceTuple 0 (Fin.cons 1 a)) +
    ∑ i : Fin (n + 1), signPow k (i.val+1) * f (faceTuple i.succ.castSucc (Fin.cons 1 a))) = _
  simp only [insert_zero, insert_succ, hz, one_mul, sign_succ, neg_mul, Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 1500000 in
private lemma faces (i j : Fin (n + 2)) (h : i.val ≤ j.val) (a : Fin (n + 3) → A) :
    faceTuple i (faceTuple j.succ a) = faceTuple j (faceTuple i.castSucc a) := by
  funext m
  have hi : i.val ≤ n + 1 := by omega
  by_cases hj : j.val ≤ n
  · have h₁ : i.val ≤ n := by omega
    have h₂ : j.val + 1 ≤ n + 1 := by omega
    simp only [if_true, faceTuple, Fin.val_succ, Fin.val_castSucc, dif_pos hi, dif_pos hj,
      dif_pos h₁, dif_pos h₂]
    repeat' first | rfl | omega | split
    all_goals simp only [mul_assoc]; congr 3; first | rfl | (apply Fin.ext; dsimp; omega)
  · have h₂ : ¬ j.val + 1 ≤ n + 1 := by omega
    simp only [if_true, faceTuple, Fin.val_succ, Fin.val_castSucc, dif_pos hi, dif_neg hj, dif_neg h₂]
    repeat' first | rfl | omega | split
    all_goals simp only [mul_assoc]; congr 3; first | rfl | (apply Fin.ext; dsimp; omega)

private lemma rotate_zero (a : Fin (n + 2) → A) :
    faceTuple 0 (cycTuple a) = faceTuple (Fin.last _) a := by
  funext m
  simp [faceTuple, cycTuple]

private lemma rotate_succ (i : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceTuple i.succ (cycTuple a) = cycTuple (faceTuple i.castSucc a) := by
  funext m
  have hi : i.val ≤ n := by omega
  simp only [if_true, faceTuple, cycTuple, Fin.val_succ, Fin.val_castSucc, dif_pos hi]
  repeat' first | rfl | omega | split
  all_goals congr 3; omega

omit [Ring A] in
section

private def shift (r : ℕ) (h : r ≤ n + 1) (m : Fin (n + 1)) : Fin (n + 1) :=
  if _ : m.val < r then ⟨m.val + (n + 1) - r, by omega⟩ else ⟨m.val - r, by omega⟩

private lemma rotate_iter (r : ℕ) (hr : r ≤ n + 1) (a : Fin (n+1) → A) (m : Fin (n+1)) :
    (cycTuple^[r] a) m = a (shift r hr m) := by
  induction r generalizing m with
  | zero => simp [shift]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rw [cycTuple]
    split <;> rw [ih (by omega)] <;> apply congrArg a <;> apply Fin.ext <;>
      dsimp only [shift] <;> split <;> split <;> dsimp <;> omega

private lemma power_apply (r : ℕ) (f : Cochain k A n) (a : Fin (n+1) → A) :
    cycOpPow r f a = (-1 : k) ^ (n * r) * f (cycTuple^[r] a) := by
  induction r generalizing a with
  | zero => simp [cycOpPow]
  | succ r ih =>
    rw [cycOpPow, cycOp, ih, Function.iterate_succ_apply, Nat.mul_succ, pow_add, signPow]
    ring

private lemma period (f : Cochain k A n) (a : Fin (n+1) → A) :
    cycOpPow (n+1) f a = f a := by
  have ht : cycTuple^[n+1] a = a := by
    funext m
    rw [rotate_iter _ (le_refl _) a m]
    simp [shift, m.isLt]
  have hs : ∀ d : ℕ, (-1 : k) ^ (d * (d+1)) = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show (d+1)*(d+1+1) = d*(d+1)+2*(d+1) by ring, pow_add, ih, pow_mul]
      simp
  rw [power_apply, ht, hs, one_mul]

private lemma norm_left (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp f a - cycOp (normOp f) a = 0 := by
  apply sub_eq_zero.mpr
  unfold cycOp normOp
  rw [Finset.mul_sum]
  change _ = ∑ r : Fin (n + 1), cycOpPow (r.val + 1) f a
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, period, add_comm]
  rfl

private lemma power_sub (r : ℕ) (f : Cochain k A n) (a : Fin (n+1) → A) :
    cycOpPow r (fun x => f x - cycOp f x) a = cycOpPow r f a - cycOpPow (r+1) f a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    change signPow k n * cycOpPow r _ (cycTuple a) =
      signPow k n * cycOpPow r f (cycTuple a) - signPow k n * cycOpPow (r+1) f (cycTuple a)
    rw [ih, mul_sub]

private lemma norm_right (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp (fun x => f x - cycOp f x) a = 0 := by
  have h := norm_left f a
  unfold cycOp normOp at h
  rw [Finset.mul_sum] at h
  simp only [normOp, power_sub, Finset.sum_sub_distrib]
  exact h

end

private def term (i : Fin (n+2)) (f : Cochain k A n) : Cochain k A (n+1) :=
  fun a => signPow k i.val * f (faceTuple i a)

private lemma step_zero (f : Cochain k A n) :
    cycOp (term 0 f) = term (Fin.last _) f := by
  funext a
  simp [cycOp, term, rotate_zero, signPow]

private lemma step_succ (i : Fin (n+1)) (f : Cochain k A n) :
    cycOp (term i.succ f) = term i.castSucc (cycOp f) := by
  funext a
  simp only [cycOp, term, rotate_succ, Fin.val_succ, Fin.val_castSucc, sign_succ]
  ring

private lemma comm_sub (f : Cochain k A n) (a : Fin (n+2) → A) :
    hochCoboundary f a - cycOp (hochCoboundary f) a =
      barCoboundary (fun x => f x - cycOp f x) a := by
  have hb : hochCoboundary f a = barCoboundary f a + term (Fin.last _) f a := by
    unfold hochCoboundary
    rw [Fin.sum_univ_castSucc]
    rfl
  have ht : cycOp (hochCoboundary f) a = term (Fin.last _) f a + barCoboundary (cycOp f) a := by
    unfold cycOp hochCoboundary
    rw [Finset.mul_sum]
    change (∑ i : Fin (n+2), cycOp (term i f) a) = _
    rw [Fin.sum_univ_succ, step_zero]
    simp only [step_succ]
    rfl
  rw [hb, ht]
  simp only [barCoboundary, mul_sub, Finset.sum_sub_distrib]
  ring

omit [Ring A] in
private lemma step_pow (r : ℕ) (g : Cochain k A n) :
    cycOpPow (r+1) g = cycOpPow r (cycOp g) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg cycOp ih

private lemma move_ge (r j : ℕ) (hr : r ≤ j) (hj : j ≤ n+1) (f : Cochain k A n) :
    cycOpPow r (term ⟨j, by omega⟩ f) =
      term ⟨j-r, by omega⟩ (cycOpPow r f) := by
  induction r generalizing j f with
  | zero => rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      let i : Fin (n+1) := ⟨j, by omega⟩
      change cycOpPow (r+1) (term i.succ f) = _
      rw [step_pow, step_succ, step_pow]
      simp only [Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega) (by omega) (cycOp f)

private lemma move_lt (r j : ℕ) (hr : j < r) (ht : r ≤ n+1) (f : Cochain k A n) :
    cycOpPow r (term ⟨j, by omega⟩ f) =
      term ⟨n+2-r+j, by omega⟩ (cycOpPow (r-1) f) := by
  induction j generalizing r f with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      change cycOpPow (r+1) (term 0 f) = _
      rw [step_pow, step_zero]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.add_zero, Nat.sub_zero]
      exact move_ge r (n+1) (by omega) (by omega) f
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      let i : Fin (n+1) := ⟨j, by omega⟩
      change cycOpPow (r+1) (term i.succ f) = _
      rw [step_pow, step_succ]
      have hp : cycOpPow (r-1) (cycOp f) = cycOpPow r f := by
        rw [← step_pow, Nat.sub_add_cancel (by omega)]
      have hh := ih r (by omega) (by omega) (cycOp f)
      rw [hp] at hh
      refine hh.trans ?_
      apply congrArg (fun x => term x (cycOpPow r f))
      apply Fin.ext
      dsimp
      omega

private def reindex (n : ℕ) :
    Fin (n+2) × Fin (n+1) ≃ Fin (n+2) × Fin (n+1) where
  toFun p := if _ : p.1.val ≤ p.2.val then
      (⟨p.2.val - p.1.val, by omega⟩, ⟨p.1.val, by omega⟩)
    else (⟨n+2-p.1.val+p.2.val, by omega⟩, ⟨p.1.val-1, by omega⟩)
  invFun q := if _ : q.1.val + q.2.val ≤ n then
      (⟨q.2.val, by omega⟩, ⟨q.1.val + q.2.val, by omega⟩)
    else (⟨q.2.val+1, by omega⟩, ⟨q.1.val + q.2.val - (n+1), by omega⟩)
  left_inv p := by
    dsimp only
    split <;> dsimp only <;> split <;> apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv q := by
    dsimp only
    split <;> dsimp only <;> split <;> apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private lemma comm_norm (f : Cochain k A n) (a : Fin (n+2) → A) :
    hochCoboundary (normOp f) a = normOp (barCoboundary f) a := by
  let L := fun p : Fin (n+2) × Fin (n+1) => term p.1 (cycOpPow p.2.val f) a
  let R := fun p : Fin (n+2) × Fin (n+1) => cycOpPow p.1.val (term p.2.castSucc f) a
  have hl : hochCoboundary (normOp f) a = ∑ p, L p := by
    rw [Fintype.sum_prod_type]
    simp only [hochCoboundary, normOp, Finset.mul_sum, L, term]
  have hr : normOp (barCoboundary f) a = ∑ p, R p := by
    rw [Fintype.sum_prod_type]
    simp only [normOp, power_apply, barCoboundary, Finset.mul_sum, R, term]
    rfl
  rw [hl, hr]
  symm
  refine Fintype.sum_equiv (reindex n) R L ?_
  intro p
  dsimp only [R, L, reindex, Equiv.coe_fn_mk]
  split
  · exact congrFun (move_ge p.1.val p.2.val (by omega) (by omega) f) a
  · exact congrFun (move_lt p.1.val p.2.val (by omega) (by omega) f) a

private lemma square (f : Cochain k A n) (a : Fin (n+3) → A) :
    hochCoboundary (hochCoboundary f) a = 0 := by
  let g := fun p : Fin (n+3) × Fin (n+2) =>
    signPow k p.1.val * (signPow k p.2.val * f (faceTuple p.2 (faceTuple p.1 a)))
  have he : hochCoboundary (hochCoboundary f) a = ∑ p, g p := by
    rw [Fintype.sum_prod_type]
    simp only [hochCoboundary, Finset.mul_sum, g]
  let P := fun p : Fin (n+3) × Fin (n+2) => p.2.val < p.1.val
  have : DecidablePred P := fun p => Nat.decLt _ _
  rw [he, ← Finset.sum_filter_add_sum_filter_not Finset.univ P, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p _ => (p.2.castSucc, ⟨p.1.val-1, by omega⟩))
    (fun q hq => (q.2.succ, ⟨q.1.val, by
      have hh := (Finset.mem_filter.mp hq).2
      unfold P at hh
      omega⟩)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.val_castSucc] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.val_succ] at hq ⊢
    omega
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    unfold P at hh
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · intro q _
    apply Prod.ext <;> apply Fin.ext <;> simp
  · rintro ⟨j, i⟩ hp
    have hh : i.val < j.val := (Finset.mem_filter.mp hp).2
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 from by intro e; subst j; simp at hh)
    rw [Fin.val_succ] at hh
    simp only [g, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, sign_succ,
      faces i l (by omega) a]
    ring

private lemma connes_square (f : Cochain k A (n+2)) (a : Fin (n+1) → A) :
    connesB (connesB f) a = 0 := by
  unfold connesB
  simp only [norm_left]
  simp only [normOp, power_apply, extraDeg, mul_zero, Finset.sum_const_zero]

private lemma mixed (f : Cochain k A (n+1)) (a : Fin (n+2) → A) :
    hochCoboundary (connesB f) a + connesB (hochCoboundary f) a = 0 := by
  have hadd (g h : Cochain k A (n+1)) :
      normOp g a + normOp h a = normOp (fun x => g x + h x) a := by
    simp only [normOp, power_apply, mul_add, Finset.sum_add_distrib]
  unfold connesB
  rw [comm_norm, funext (comm_sub f), hadd]
  rw [funext (homotopy (fun x => f x - cycOp f x))]
  exact norm_right f a

end CyclicProof

open CyclicProof in
theorem OMA.solution : type_of% @OMA.S_mo_251944.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _
    refine ⟨kernel, ?_⟩
    rintro ⟨Δ, _, hb⟩
    exact obstruction Δ hb
  · intro k _
    exact dual k
  · intro k A _ _ n
    exact ⟨homotopy, fun f a => ⟨norm_left f a, norm_right f a⟩,
      fun f a => ⟨comm_sub f a, comm_norm f a⟩, square, connes_square, mixed⟩
