import OMAStatements.S_mo_307746
import Mathlib.Tactic

namespace W24A

open FirstOrder Language OMA.S_mo_307746

section Basic
variable (M : Type) [arithLang.Structure M]

def zM : M := Structure.funMap (L := arithLang) (n := 0) false Fin.elim0
def oM : M := Structure.funMap (L := arithLang) (n := 0) true Fin.elim0
def addM (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) false ![x, y]
def mulM (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) true ![x, y]
def ltM (x y : M) : Prop := Structure.RelMap (L := arithLang) (n := 2) () ![x, y]

variable {M}

theorem rzW {β : Type} (w : β → M) : (zeroTerm : arithLang.Term β).realize w = zM M := by
  simp only [zeroTerm, Term.realize, zM]
  congr 1; funext i; exact Fin.elim0 i

theorem roW {β : Type} (w : β → M) : (oneTerm : arithLang.Term β).realize w = oM M := by
  simp only [oneTerm, Term.realize, oM]
  congr 1; funext i; exact Fin.elim0 i

theorem raddW {β : Type} (t1 t2 : arithLang.Term β) (w : β → M) :
    (addTerm t1 t2).realize w = addM M (t1.realize w) (t2.realize w) := by
  simp only [addTerm, Term.realize, addM]
  congr 1; funext i; fin_cases i <;> rfl

theorem rmulW {β : Type} (t1 t2 : arithLang.Term β) (w : β → M) :
    (mulTerm t1 t2).realize w = mulM M (t1.realize w) (t2.realize w) := by
  simp only [mulTerm, Term.realize, mulM]
  congr 1; funext i; fin_cases i <;> rfl

theorem rltW {n : ℕ} (t1 t2 : arithLang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M) :
    (ltFormula t1 t2).Realize v xs ↔
      ltM M (t1.realize (Sum.elim v xs)) (t2.realize (Sum.elim v xs)) := by
  show Structure.RelMap _ _ ↔ _
  unfold ltM; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

theorem reqW {n : ℕ} (t1 t2 : arithLang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M) :
    (BoundedFormula.equal t1 t2).Realize v xs ↔
      t1.realize (Sum.elim v xs) = t2.realize (Sum.elim v xs) := Iff.rfl

theorem liftTW {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M)
    (y : M) : (t.liftAt 1 n).realize (Sum.elim v (Fin.snoc xs y)) = t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt]
  congr 1
  funext s
  rcases s with e | i
  · exact e.elim
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.is_lt, if_true]
    exact Fin.snoc_castSucc (α := fun _ => M) y xs i

theorem rbdAllW {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) (v : Empty → M) (xs : Fin n → M) :
    (bdAll t φ).Realize v xs ↔
      ∀ y, ltM M y (t.realize (Sum.elim v xs)) → φ.Realize v (Fin.snoc xs y) := by
  unfold bdAll
  rw [BoundedFormula.realize_all]
  apply forall_congr'; intro y
  rw [BoundedFormula.realize_imp, rltW, liftTW]
  simp only [Term.realize, Sum.elim_inr, Fin.snoc_last]

theorem rbdExW {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) (v : Empty → M) (xs : Fin n → M) :
    (bdEx t φ).Realize v xs ↔
      ∃ y, ltM M y (t.realize (Sum.elim v xs)) ∧ φ.Realize v (Fin.snoc xs y) := by
  unfold bdEx
  rw [BoundedFormula.realize_ex]
  apply exists_congr; intro y
  rw [BoundedFormula.realize_inf, rltW, liftTW]
  simp only [Term.realize, Sum.elim_inr, Fin.snoc_last]

end Basic

theorem natZ : zM ℕ = 0 := rfl
theorem natO : oM ℕ = 1 := rfl
theorem natAdd (x y : ℕ) : addM ℕ x y = x + y := rfl
theorem natMul (x y : ℕ) : mulM ℕ x y = x * y := rfl
theorem natLt (x y : ℕ) : ltM ℕ x y ↔ x < y := Iff.rfl


theorem snoc10W {M : Type} (q : Fin 0 → M) (x : M) :
    Fin.snoc (α := fun _ => M) q x 0 = x := rfl
theorem snoc20W {M : Type} (q : Fin 0 → M) (x y : M) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) q x) y 0 = x := rfl
theorem snoc21W {M : Type} (q : Fin 0 → M) (x y : M) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) q x) y 1 = y := rfl

theorem liftFunW {M : Type} {n : ℕ} (ys : Fin n → M) (x x' : M) :
    ((Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys x) x') ∘
      fun i : Fin (n + 1) => if (i : ℕ) < n then Fin.castSucc i else i.succ) =
      Fin.snoc (α := fun _ => M) ys x' := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

theorem rIndW (M : Type) [arithLang.Structure M] {n : ℕ}
    (φ : arithLang.BoundedFormula Empty (n + 1)) :
    M ⊨ inductionAxiom φ ↔ ∀ ys : Fin n → M,
      ((∀ x, x = zM M → φ.Realize default (Fin.snoc ys x)) ∧
        (∀ x, φ.Realize default (Fin.snoc ys x) → ∀ x', x' = addM M x (oM M) →
          φ.Realize default (Fin.snoc ys x'))) →
      ∀ x, φ.Realize default (Fin.snoc ys x) := by
  unfold inductionAxiom
  show Formula.Realize _ default ↔ _
  rw [BoundedFormula.realize_alls]
  apply forall_congr'; intro ys
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    reqW, raddW, rzW, roW, Term.realize, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    BoundedFormula.realize_liftAt_one (Nat.le_succ n), liftFunW]

structure QW (M : Type) [arithLang.Structure M] : Prop where
  a1 : ∀ x : M, addM M x (zM M) = x
  a2 : ∀ x y : M, addM M x (addM M y (oM M)) = addM M (addM M x y) (oM M)
  a3 : ∀ x : M, mulM M x (zM M) = zM M
  a4 : ∀ x y : M, mulM M x (addM M y (oM M)) = addM M (mulM M x y) x
  a5 : ∀ x : M, ¬ ltM M x (zM M)
  a6 : ∀ x y : M, ltM M x (addM M y (oM M)) ↔ ltM M x y ∨ x = y
  a7 : ∀ x : M, ¬ ltM M x x
  a8 : addM M (zM M) (oM M) = oM M

theorem qOfPAW (M : Type) [arithLang.Structure M] (hM : M ⊨ PA) : QW M := by
  have hall : ∀ φ ∈ PA, M ⊨ φ := fun φ hφ => Theory.realize_sentence_of_mem PA hφ
  have h1 := hall _ (Or.inl (Set.mem_insert _ _))
  have h2 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h3 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert _ _))))
  have h4 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  have h5 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  have h6 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))))))
  have h7 := hall _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ rfl)))))))
  have a1 : ∀ x : M, addM M x (zM M) = x := by
    intro x; have h := h1 x; simp only [reqW, raddW, rzW] at h; exact h
  have a2 : ∀ x y : M, addM M x (addM M y (oM M)) = addM M (addM M x y) (oM M) := by
    intro x y; have h := h2 x y; simp only [reqW, raddW, roW] at h; exact h
  have a3 : ∀ x : M, mulM M x (zM M) = zM M := by
    intro x; have h := h3 x; simp only [reqW, rmulW, rzW] at h; exact h
  have a4 : ∀ x y : M, mulM M x (addM M y (oM M)) = addM M (mulM M x y) x := by
    intro x y; have h := h4 x y; simp only [reqW, rmulW, raddW, roW] at h; exact h
  have a5 : ∀ x : M, ¬ ltM M x (zM M) := by
    intro x; have h := h5 x; simp only [BoundedFormula.realize_not, rltW, rzW] at h; exact h
  have a6 : ∀ x y : M, ltM M x (addM M y (oM M)) ↔ ltM M x y ∨ x = y := by
    intro x y; have h := h6 x y
    simp only [BoundedFormula.realize_iff, rltW, BoundedFormula.realize_sup, reqW, raddW,
      roW] at h
    exact h
  have a7 : ∀ x : M, ¬ ltM M x x := by
    intro x; have h := h7 x; simp only [BoundedFormula.realize_not, rltW] at h; exact h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
  -- zero plus one via induction
  let ψ : arithLang.BoundedFormula Empty (0 + 1) :=
    BoundedFormula.equal (addTerm zeroTerm (Term.var (Sum.inr (Fin.last 0))))
      (Term.var (Sum.inr (Fin.last 0)))
  have hind := (rIndW M ψ).1 (hall _ (Or.inr ⟨0, ψ, rfl⟩)) default
  have key : ∀ x : M, addM M (zM M) x = x := by
    intro x
    have h := hind ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩ x
    · simp only [ψ, reqW, raddW, rzW, Term.realize, Sum.elim_inr, Fin.snoc_last] at h; exact h
    · simp only [ψ, reqW, raddW, rzW, Term.realize, Sum.elim_inr, Fin.snoc_last]
      rw [hy, a1]
    · simp only [ψ, reqW, raddW, rzW, Term.realize, Sum.elim_inr, Fin.snoc_last] at hy ⊢
      rw [hy', a2, hy]
  exact key _


def numM (M : Type) [arithLang.Structure M] : ℕ → M
  | 0 => zM M
  | a + 1 => addM M (numM M a) (oM M)

def numT {β : Type} : ℕ → arithLang.Term β
  | 0 => zeroTerm
  | a + 1 => addTerm (numT a) oneTerm

theorem rnumT {M : Type} [arithLang.Structure M] {β : Type} (w : β → M) (a : ℕ) :
    (numT a : arithLang.Term β).realize w = numM M a := by
  induction a with
  | zero => exact rzW w
  | succ a ih => simp only [numT, raddW, ih, roW, numM]

theorem numNat (a : ℕ) : numM ℕ a = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [numM, ih, natAdd, natO]

theorem snocNumW {M : Type} [arithLang.Structure M] {n : ℕ} (xs : Fin n → ℕ) (a : ℕ) :
    (fun i => numM M (Fin.snoc (α := fun _ => ℕ) xs a i)) =
      Fin.snoc (α := fun _ => M) (fun i => numM M (xs i)) (numM M a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

section Q
variable {M : Type} [arithLang.Structure M] (hq : QW M)
include hq

theorem numAddW (a b : ℕ) : addM M (numM M a) (numM M b) = numM M (a + b) := by
  induction b with
  | zero => exact hq.a1 _
  | succ b ih =>
    show addM M (numM M a) (addM M (numM M b) (oM M)) = addM M (numM M (a + b)) (oM M)
    rw [hq.a2, ih]

theorem numMulW (a b : ℕ) : mulM M (numM M a) (numM M b) = numM M (a * b) := by
  induction b with
  | zero => exact hq.a3 _
  | succ b ih =>
    show mulM M (numM M a) (addM M (numM M b) (oM M)) = numM M (a * (b + 1))
    rw [hq.a4, ih, numAddW hq, Nat.mul_succ]

theorem numLtW (y : M) (b : ℕ) : ltM M y (numM M b) ↔ ∃ i < b, y = numM M i := by
  induction b with
  | zero =>
    constructor
    · intro h; exact absurd h (hq.a5 y)
    · rintro ⟨i, hi, _⟩; omega
  | succ b ih =>
    show ltM M y (addM M (numM M b) (oM M)) ↔ _
    rw [hq.a6, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨b, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

theorem numInjW {a b : ℕ} (h : numM M a = numM M b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · have := (numLtW hq (numM M a) b).2 ⟨a, hab, rfl⟩
    rw [← h] at this; exact hq.a7 _ this
  · have := (numLtW hq (numM M b) a).2 ⟨b, hab, rfl⟩
    rw [h] at this; exact hq.a7 _ this

theorem numLtIffW (a b : ℕ) : ltM M (numM M a) (numM M b) ↔ a < b := by
  rw [numLtW hq]
  constructor
  · rintro ⟨i, hi, h⟩; rw [numInjW hq h]; exact hi
  · intro h; exact ⟨a, h, rfl⟩

theorem funMapNumW {l : ℕ} (f : arithLang.Functions l) (w : Fin l → ℕ) :
    Structure.funMap f (fun i => numM M (w i)) = numM M (Structure.funMap f w) := by
  match l, f with
  | 0, false =>
    show _ = zM M
    unfold zM; congr 1; funext i; exact Fin.elim0 i
  | 0, true =>
    show _ = addM M (zM M) (oM M)
    rw [hq.a8]; unfold oM; congr 1; funext i; exact Fin.elim0 i
  | 2, false =>
    show _ = numM M (w 0 + w 1)
    rw [← numAddW hq]; unfold addM; congr 1; funext i; fin_cases i <;> rfl
  | 2, true =>
    show _ = numM M (w 0 * w 1)
    rw [← numMulW hq]; unfold mulM; congr 1; funext i; fin_cases i <;> rfl
  | 1, f => exact f.elim
  | _ + 3, f => exact f.elim

theorem termNumW {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ)
    (v : Empty → M) (v' : Empty → ℕ) :
    t.realize (Sum.elim v (fun i => numM M (xs i))) = numM M (t.realize (Sum.elim v' xs)) := by
  induction t with
  | var s =>
    rcases s with e | i
    · exact e.elim
    · rfl
  | func f ts ih =>
    simp only [Term.realize]
    rw [← funMapNumW hq]
    congr 1; funext i; exact ih i

theorem d0AbsW {n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsDelta0 φ) :
    ∀ xs : Fin n → ℕ, φ.Realize (default : Empty → M) (fun i => numM M (xs i)) ↔
      φ.Realize (default : Empty → ℕ) xs := by
  induction h with
  | falsum => intro xs; exact Iff.rfl
  | equal t1 t2 =>
    intro xs
    rw [reqW, reqW, termNumW hq t1 xs _ default, termNumW hq t2 xs _ default]
    exact ⟨numInjW hq, congrArg _⟩
  | lt t1 t2 =>
    intro xs
    rw [rltW, rltW, termNumW hq t1 xs _ default, termNumW hq t2 xs _ default, numLtIffW hq]
    exact (natLt _ _).symm
  | imp h1 h2 ih1 ih2 =>
    intro xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih1, ih2]
  | bdAll t h ih =>
    intro xs
    rw [rbdAllW, rbdAllW, termNumW hq t xs _ default]
    constructor
    · intro H y hy
      rw [← ih, snocNumW]
      exact H _ ((numLtIffW hq _ _).2 hy)
    · intro H y hy
      obtain ⟨i, hi, rfl⟩ := (numLtW hq y _).1 hy
      rw [← snocNumW, ih]
      exact H i hi
  | bdEx t h ih =>
    intro xs
    rw [rbdExW, rbdExW, termNumW hq t xs _ default]
    constructor
    · rintro ⟨y, hy, H⟩
      obtain ⟨i, hi, rfl⟩ := (numLtW hq y _).1 hy
      rw [← snocNumW, ih] at H
      exact ⟨i, hi, H⟩
    · rintro ⟨y, hy, H⟩
      refine ⟨numM M y, (numLtIffW hq _ _).2 hy, ?_⟩
      rw [← snocNumW, ih]
      exact H

end Q


theorem realizeVW {M : Type} [arithLang.Structure M] {n : ℕ} (φ : arithLang.BoundedFormula Empty n)
    (v v' : Empty → M) (xs : Fin n → M) (h : φ.Realize v xs) : φ.Realize v' xs := by
  rwa [Subsingleton.elim v' v]

theorem realize0W {M : Type} [arithLang.Structure M] (φ : arithLang.BoundedFormula Empty 0)
    (v v' : Empty → M) (xs xs' : Fin 0 → M) (h : φ.Realize v xs) : φ.Realize v' xs' := by
  rwa [Subsingleton.elim v' v, Subsingleton.elim xs' xs]

def closeW : (n : ℕ) → arithLang.BoundedFormula Empty n → (Fin n → ℕ) → arithLang.Sentence
  | 0, φ, _ => φ
  | n + 1, φ, xs => closeW n (BoundedFormula.all (BoundedFormula.imp
      (BoundedFormula.equal (Term.var (Sum.inr (Fin.last n))) (numT (xs (Fin.last n)))) φ))
      (fun i => xs (Fin.castSucc i))

theorem closeRealW (M : Type) [arithLang.Structure M] : ∀ (n : ℕ)
    (φ : arithLang.BoundedFormula Empty n) (xs : Fin n → ℕ),
    M ⊨ closeW n φ xs ↔ φ.Realize (default : Empty → M) (fun i => numM M (xs i))
  | 0, φ, xs => by
    show φ.Realize default default ↔ _
    rw [Subsingleton.elim (default : Fin 0 → M) (fun i => numM M (xs i))]
  | n + 1, φ, xs => by
    simp only [closeW, closeRealW M n, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      reqW, Term.realize, Sum.elim_inr, Fin.snoc_last, rnumT]
    have e : Fin.snoc (α := fun _ => M) (fun i => numM M (xs (Fin.castSucc i)))
        (numM M (xs (Fin.last n))) = (fun i => numM M (xs i)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    constructor
    · intro H; rw [← e]; exact H _ rfl
    · intro H y hy; rw [hy, e]; exact H

theorem delta0BothW {n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsDelta0 φ) :
    ∀ k, IsSigmaN k φ ∧ IsPiN k φ
  | 0 => ⟨IsSigmaN.of_delta0 h, IsPiN.of_delta0 h⟩
  | k + 1 => ⟨IsSigmaN.of_pi_pred (delta0BothW h k).2, IsPiN.of_sigma_pred (delta0BothW h k).1⟩

theorem closePiW (j : ℕ) : ∀ (n : ℕ) (φ : arithLang.BoundedFormula Empty n) (xs : Fin n → ℕ),
    IsPiN (j + 1) φ → IsPiN (j + 1) (closeW n φ xs)
  | 0, _, _, h => h
  | n + 1, _, _, h => closePiW j n _ _
      (IsPiN.all (IsPiN.imp ((delta0BothW (IsDelta0.equal _ _) (j + 1)).1) h))

theorem sigNotPiW {j n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsSigmaN j φ) :
    IsPiN j φ.not := by
  rcases j with _ | j
  · cases h with
    | of_delta0 h => exact IsPiN.of_delta0 (IsDelta0.imp h IsDelta0.falsum)
  · exact IsPiN.not_sigma h

theorem sigMonoW {k n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsSigmaN k φ) :
    IsSigmaN (k + 1) φ := by
  refine IsSigmaN.rec (motive_1 := fun k {n} φ _ => IsSigmaN (k + 1) φ)
    (motive_2 := fun k {n} φ _ => IsPiN (k + 1) φ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro n φ h; exact IsSigmaN.of_pi_pred (IsPiN.of_delta0 h)
  · intro k n φ _ ih; exact IsSigmaN.of_pi_pred ih
  · intro k n φ ψ _ _ ih1 ih2; exact IsSigmaN.inf ih1 ih2
  · intro k n φ ψ _ _ ih1 ih2; exact IsSigmaN.sup ih1 ih2
  · intro k n φ _ ih; exact IsSigmaN.not_pi ih
  · intro k n φ ψ _ _ ih1 ih2; exact IsSigmaN.imp ih1 ih2
  · intro k n t φ _ ih; exact IsSigmaN.bdAll t ih
  · intro k n t φ _ ih; exact IsSigmaN.bdEx t ih
  · intro k n φ _ ih; exact IsSigmaN.ex ih
  · intro n φ h; exact IsPiN.of_sigma_pred (IsSigmaN.of_delta0 h)
  · intro k n φ _ ih; exact IsPiN.of_sigma_pred ih
  · intro k n φ ψ _ _ ih1 ih2; exact IsPiN.inf ih1 ih2
  · intro k n φ ψ _ _ ih1 ih2; exact IsPiN.sup ih1 ih2
  · intro k n φ _ ih; exact IsPiN.not_sigma ih
  · intro k n φ ψ _ _ ih1 ih2; exact IsPiN.imp ih1 ih2
  · intro k n t φ _ ih; exact IsPiN.bdAll t ih
  · intro k n t φ _ ih; exact IsPiN.bdEx t ih
  · intro k n φ _ ih; exact IsPiN.all ih

theorem sigMonoLeW {k m n : ℕ} {φ : arithLang.BoundedFormula Empty n} (hkm : k ≤ m)
    (h : IsSigmaN k φ) : IsSigmaN m φ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact sigMonoW ih

section UD
variable {M : Type} [arithLang.Structure M] (hq : QW M)
include hq

theorem piTransferW (j : ℕ) (hT : ∀ ψ : arithLang.Sentence, IsPiN j ψ → ℕ ⊨ ψ → M ⊨ ψ)
    {n : ℕ} {φ : arithLang.BoundedFormula Empty n} (hφ : IsPiN j φ) (xs : Fin n → ℕ)
    (hN : φ.Realize (default : Empty → ℕ) xs) :
    φ.Realize (default : Empty → M) (fun i => numM M (xs i)) := by
  rcases j with _ | j
  · cases hφ with
    | of_delta0 h => exact (d0AbsW hq h xs).2 hN
  · have h1 : ℕ ⊨ closeW n φ xs := by
      rw [closeRealW]; simp only [numNat]; exact realizeVW φ _ _ xs hN
    exact (closeRealW M n φ xs).1 (hT _ (closePiW j n φ xs hφ) h1)

theorem upW (j : ℕ) (hT : ∀ ψ : arithLang.Sentence, IsPiN j ψ → ℕ ⊨ ψ → M ⊨ ψ)
    {k n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsSigmaN k φ) (hk : k = j + 1)
    (xs : Fin n → ℕ) (hN : φ.Realize (default : Empty → ℕ) xs) :
    φ.Realize (default : Empty → M) (fun i => numM M (xs i)) := by
  refine IsSigmaN.rec
    (motive_1 := fun k {n} φ _ => k = j + 1 → ∀ xs : Fin n → ℕ,
      φ.Realize (default : Empty → ℕ) xs → φ.Realize (default : Empty → M) (fun i => numM M (xs i)))
    (motive_2 := fun k {n} φ _ => k = j + 1 → ∀ xs : Fin n → ℕ,
      ¬ φ.Realize (default : Empty → ℕ) xs →
        ¬ φ.Realize (default : Empty → M) (fun i => numM M (xs i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hk xs hN
  -- 1 of_delta0
  · intro n φ _ hk; omega
  -- 2 of_pi_pred
  · intro k n φ hφ _ hk xs hN
    obtain rfl : k = j := by omega
    exact piTransferW hq k hT hφ xs hN
  -- 3 inf
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_inf] at hN ⊢
    exact ⟨ih1 hk xs hN.1, ih2 hk xs hN.2⟩
  -- 4 sup
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_sup] at hN ⊢
    rcases hN with h | h
    · exact Or.inl (ih1 hk xs h)
    · exact Or.inr (ih2 hk xs h)
  -- 5 not_pi
  · intro k n φ _ ih hk xs hN
    rw [BoundedFormula.realize_not] at hN ⊢
    exact ih hk xs hN
  -- 6 imp
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_imp] at hN ⊢
    intro hM
    by_cases hφ : φ.Realize (default : Empty → ℕ) xs
    · exact ih2 hk xs (hN hφ)
    · exact absurd hM (ih1 hk xs hφ)
  -- 7 bdAll
  · intro k n t φ _ ih hk xs hN
    rw [rbdAllW] at hN ⊢
    rw [termNumW hq t xs _ default]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (numLtW hq y _).1 hy
    rw [← snocNumW]
    exact ih hk _ (hN i ((natLt _ _).2 hi))
  -- 8 bdEx
  · intro k n t φ _ ih hk xs hN
    rw [rbdExW] at hN ⊢
    rw [termNumW hq t xs _ default]
    obtain ⟨y, hy, H⟩ := hN
    refine ⟨numM M y, (numLtIffW hq _ _).2 ((natLt _ _).1 hy), ?_⟩
    rw [← snocNumW]
    exact ih hk _ H
  -- 9 ex
  · intro k n φ _ ih hk xs hN
    rw [BoundedFormula.realize_ex] at hN ⊢
    obtain ⟨y, H⟩ := hN
    refine ⟨numM M y, ?_⟩
    rw [← snocNumW]
    exact ih hk _ H
  -- 10 Pi of_delta0
  · intro n φ _ hk; omega
  -- 11 of_sigma_pred
  · intro k n φ hφ _ hk xs hN
    obtain rfl : k = j := by omega
    have := piTransferW hq k hT (sigNotPiW hφ) xs (by rw [BoundedFormula.realize_not]; exact hN)
    rw [BoundedFormula.realize_not] at this
    exact this
  -- 12 Pi inf
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_inf] at hN ⊢
    rintro ⟨h1, h2⟩
    by_cases hφ : φ.Realize (default : Empty → ℕ) xs
    · exact ih2 hk xs (fun h => hN ⟨hφ, h⟩) h2
    · exact ih1 hk xs hφ h1
  -- 13 Pi sup
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_sup] at hN ⊢
    rintro (h | h)
    · exact ih1 hk xs (fun h' => hN (Or.inl h')) h
    · exact ih2 hk xs (fun h' => hN (Or.inr h')) h
  -- 14 not_sigma
  · intro k n φ _ ih hk xs hN
    rw [BoundedFormula.realize_not] at hN ⊢
    have hN' : φ.Realize (default : Empty → ℕ) xs := by
      by_contra hc; exact hN hc
    exact not_not_intro (ih hk xs hN')
  -- 15 Pi imp
  · intro k n φ ψ _ _ ih1 ih2 hk xs hN
    rw [BoundedFormula.realize_imp] at hN ⊢
    have h1 : φ.Realize (default : Empty → ℕ) xs := by
      by_contra h; exact hN (fun h' => absurd h' h)
    have h2 : ¬ ψ.Realize (default : Empty → ℕ) xs := fun h => hN (fun _ => h)
    intro H
    exact ih2 hk xs h2 (H (ih1 hk xs h1))
  -- 16 Pi bdAll
  · intro k n t φ _ ih hk xs hN
    rw [rbdAllW] at hN ⊢
    rw [termNumW hq t xs _ default]
    intro H
    apply hN
    intro y hy
    by_contra hc
    apply ih hk _ hc
    rw [snocNumW]
    exact H _ ((numLtIffW hq _ _).2 ((natLt _ _).1 hy))
  -- 17 Pi bdEx
  · intro k n t φ _ ih hk xs hN
    rw [rbdExW] at hN ⊢
    rw [termNumW hq t xs _ default]
    rintro ⟨y, hy, H⟩
    obtain ⟨i, hi, rfl⟩ := (numLtW hq y _).1 hy
    apply ih hk (Fin.snoc xs i) (fun h => hN ⟨i, (natLt _ _).2 hi, h⟩)
    rw [snocNumW]
    exact H
  -- 18 Pi all
  · intro k n φ _ ih hk xs hN
    rw [BoundedFormula.realize_all] at hN ⊢
    intro H
    apply hN
    intro y
    by_contra hc
    apply ih hk _ hc
    rw [snocNumW]
    exact H _

theorem downW (j : ℕ) (hT : ∀ ψ : arithLang.Sentence, IsPiN j ψ → ℕ ⊨ ψ → M ⊨ ψ)
    {k n : ℕ} {φ : arithLang.BoundedFormula Empty n} (h : IsPiN k φ) (hk : k = j + 1)
    (xs : Fin n → ℕ) (hN : ¬ φ.Realize (default : Empty → ℕ) xs) :
    ¬ φ.Realize (default : Empty → M) (fun i => numM M (xs i)) := by
  subst hk
  have := upW hq j hT (IsSigmaN.not_pi h) rfl xs (by rw [BoundedFormula.realize_not]; exact hN)
  rwa [BoundedFormula.realize_not] at this

end UD


theorem natPAW : ℕ ⊨ PA := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with h | ⟨n, ψ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro x
      show addM ℕ x (zM ℕ) = x
      rfl
    · intro x y
      show addM ℕ x (addM ℕ y (oM ℕ)) = addM ℕ (addM ℕ x y) (oM ℕ)
      rfl
    · intro x
      show mulM ℕ x (zM ℕ) = zM ℕ
      rfl
    · intro x y
      show mulM ℕ x (addM ℕ y (oM ℕ)) = addM ℕ (mulM ℕ x y) x
      rfl
    · intro x
      show ¬ (x < 0)
      omega
    · intro x y
      have : (x < y + 1 ↔ x < y ∨ x = y) := by omega
      simp only [BoundedFormula.realize_iff, rltW, BoundedFormula.realize_sup, reqW, raddW,
        roW]
      exact this
    · intro x
      show ¬ (x < x)
      omega
  · rw [rIndW]
    rintro ys ⟨h0, hs⟩ x
    induction x with
    | zero => exact h0 0 rfl
    | succ x ih => exact hs x ih (x + 1) rfl

theorem modelApproxW (k : ℕ) : ℕ ⊨ approxTheory k :=
  Theory.Model.union natPAW ⟨fun _ hψ => hψ.2⟩

theorem hTW {M : Type} [arithLang.Structure M] {j : ℕ} (h : M ⊨ approxTheory (j + 1)) :
    ∀ ψ : arithLang.Sentence, IsPiN j ψ → ℕ ⊨ ψ → M ⊨ ψ := by
  intro ψ h1 h2
  have h1' : IsPiN (j + 1 - 1) ψ := by simpa using h1
  exact Theory.realize_sentence_of_mem (approxTheory (j + 1)) (Or.inr ⟨h1', h2⟩)

theorem part1W (k : ℕ) : (ℕ ⊨ approxTheory k) ∧ conseqSet (approxTheory k) ⊆ truthSet ∧
    truthSet ⊆ irrefSet (approxTheory k) := by
  have := modelApproxW k
  refine ⟨this, fun σ hσ => ?_, fun σ hσ hn => ?_⟩
  · exact Theory.ModelsBoundedFormula.realize_sentence hσ ℕ
  · have := Theory.ModelsBoundedFormula.realize_sentence hn ℕ
    rw [Sentence.realize_not] at this
    exact this hσ

theorem qOfModelW {T : arithLang.Theory} (hT : PA ⊆ T) (M : Theory.ModelType.{0, 0, 0} T) :
    QW M := qOfPAW M (Theory.Model.mono M.is_model hT)

theorem part3W (k : ℕ) (hk : 1 ≤ k) :
    (∀ σ : arithLang.Sentence, IsSigmaN k σ →
        (σ ∈ conseqSet (approxTheory k) ↔ σ ∈ truthSet)) ∧
      (∀ σ : arithLang.Sentence, IsPiN k σ →
        (σ ∈ irrefSet (approxTheory k) ↔ σ ∈ truthSet)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨fun σ hσ => ⟨fun h => (part1W _).2.1 h, fun h => ?_⟩,
    fun σ hσ => ⟨fun h => ?_, fun h => (part1W _).2.2 h⟩⟩
  · intro M v xs
    have hq := qOfModelW Set.subset_union_left M
    exact realize0W σ _ _ _ _ (upW hq j (hTW M.is_model) hσ rfl default
      (realize0W σ _ _ _ _ h))
  · by_contra hc
    apply h
    intro M v xs
    have hq := qOfModelW Set.subset_union_left M
    rw [BoundedFormula.realize_not]
    intro H
    exact downW hq j (hTW M.is_model) hσ rfl default (fun H' => hc (realize0W σ _ _ _ _ H'))
      (realize0W σ _ _ _ _ H)

theorem approx1ModelW {M : Type} [arithLang.Structure M] (h : M ⊨ PA) :
    M ⊨ approxTheory 1 := by
  refine Theory.Model.union h ⟨fun ψ hψ => ?_⟩
  obtain ⟨h1, h2⟩ := hψ
  have h1' : IsPiN 0 ψ := h1
  cases h1' with
  | of_delta0 hd =>
    have := (d0AbsW (qOfPAW M h) hd default).2 (realize0W ψ _ _ _ _ h2)
    exact realize0W ψ _ _ _ _ this

theorem conseq1W (σ : arithLang.Sentence) : approxTheory 1 ⊨ᵇ σ ↔ PA ⊨ᵇ σ := by
  constructor
  · intro h M v xs
    have : M ⊨ approxTheory 1 := approx1ModelW M.is_model
    exact h (Theory.ModelType.of (approxTheory 1) M) v xs
  · intro h M v xs
    exact h (M.subtheoryModel Set.subset_union_left) v xs

theorem part4W (k : ℕ) (hk : 1 ≤ k) (U : arithLang.Theory) (hPA : PA ⊆ U)
    (hU : { σ | IsSigmaN k σ ∧ σ ∈ truthSet } ⊆ conseqSet U) :
    conseqSet (approxTheory k) ⊆ conseqSet U ∧ irrefSet U ⊆ irrefSet (approxTheory k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have key : ∀ σ : arithLang.Sentence, approxTheory (j + 1) ⊨ᵇ σ → U ⊨ᵇ σ := by
    intro σ h M v xs
    have : M ⊨ approxTheory (j + 1) := by
      refine Theory.Model.union (Theory.Model.mono M.is_model hPA) ⟨fun ψ hψ => ?_⟩
      obtain ⟨h1, h2⟩ := hψ
      have h1' : IsPiN j ψ := by simpa using h1
      exact Theory.ModelsBoundedFormula.realize_sentence (hU ⟨IsSigmaN.of_pi_pred h1', h2⟩) M
    exact h (Theory.ModelType.of _ M) v xs
  exact ⟨fun σ h => key σ h, fun σ h h' => h (key _ h')⟩

theorem part5W (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    conseqSet (approxTheory k) ⊆ conseqSet (approxTheory m) ∧
      irrefSet (approxTheory m) ⊆ irrefSet (approxTheory k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have key : ∀ σ : arithLang.Sentence,
      approxTheory (j + 1) ⊨ᵇ σ → approxTheory (i + 1) ⊨ᵇ σ := by
    intro σ h M v xs
    have hq := qOfModelW Set.subset_union_left M
    have : M ⊨ approxTheory (j + 1) := by
      refine Theory.Model.union (Theory.Model.mono M.is_model Set.subset_union_left)
        ⟨fun ψ hψ => ?_⟩
      obtain ⟨h1, h2⟩ := hψ
      have h1' : IsPiN j ψ := by simpa using h1
      have hs : IsSigmaN (i + 1) ψ :=
        sigMonoLeW (by omega : j + 1 ≤ i + 1) (IsSigmaN.of_pi_pred h1')
      exact realize0W ψ _ _ _ _ (upW hq i (hTW M.is_model) hs rfl default
        (realize0W ψ _ _ _ _ h2))
    exact h (Theory.ModelType.of _ M) v xs
  exact ⟨fun σ h => key σ h, fun σ h h' => h (key _ h')⟩

end W24A

theorem OMA.solution : type_of% @OMA.S_mo_307746.main := by
  refine ⟨fun k _ => W24A.part1W k,
    ⟨Set.ext fun σ => W24A.conseq1W σ, Set.ext fun σ => not_congr (W24A.conseq1W σ.not)⟩,
    fun k hk => W24A.part3W k hk, fun k hk U _ hPA hU => W24A.part4W k hk U hPA hU,
    fun k m hk hkm => W24A.part5W k m hk hkm⟩
