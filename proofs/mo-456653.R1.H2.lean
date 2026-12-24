import OMAReductions.R_mo_456653_R1

-- Step mo-456653.R1.H2: hypothesis H2 of reduction mo-456653.R1
-- Credit: @<handle>
-- H2 := (ℕ ⊨ PA) ∧ ∀ M : Theory.ModelType.{0,0,0} PA, (∀ t : arithLang.Term (Empty ⊕ Fin 0), M ⊨ equal t (numeral …)) → ∀ k φ, IsDelta0 φ → ∀ v, φ.Realize default v ↔ φ.Realize default (numerals of v)
-- Vendored root body (proofs/mo-456653.lean; sorry 0) up to `end OMA.Aux_mo_456653`; the H2 tail uses the
-- root's Δ0 absoluteness lemma `delta` (Sat M p xs ↔ Sat ℕ p xs), `rn` (numeral realize = num) and `standard` (num k = k in ℕ).
import Mathlib

-- Problem: mo-456653
-- Upstream: https://mathoverflow.net/questions/456653
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open FirstOrder FirstOrder.Language OMA.S_mo_456653
namespace OMA.Aux_mo_456653
open Structure
variable {M : Type} [arithLang.Structure M] {n : ℕ}
abbrev F (k : ℕ) := arithLang.BoundedFormula Empty k
abbrev T (k : ℕ) := arithLang.Term (Empty ⊕ Fin k)
def z : M := funMap (L := arithLang) (n := 0) false Fin.elim0
def o : M := funMap (L := arithLang) (n := 0) true Fin.elim0
def A (x y : M) : M := funMap (L := arithLang) (n := 2) false ![x,y]
def B (x y : M) : M := funMap (L := arithLang) (n := 2) true ![x,y]
def R (x y : M) : Prop := RelMap (L := arithLang) (n := 2) () ![x,y]
variable {α : Type}
lemma rz (v : α → M) : zeroTerm.realize v = z := by
  unfold zeroTerm z
  erw [Term.realize_func]
  exact congrArg _ (Subsingleton.elim _ _)
lemma ro (v : α → M) : oneTerm.realize v = o := by
  unfold oneTerm o
  erw [Term.realize_func]
  exact congrArg _ (Subsingleton.elim _ _)
lemma ra (v : α → M) (s t : arithLang.Term α) :
    (addTerm s t).realize v = A (s.realize v) (t.realize v) := by
  unfold addTerm A
  erw [Term.realize_func]
  congr 1
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
lemma rb (v : α → M) (s t : arithLang.Term α) :
    (mulTerm s t).realize v = B (s.realize v) (t.realize v) := by
  unfold mulTerm B
  erw [Term.realize_func]
  congr 1
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
lemma rl (v : Empty → M) (xs : Fin n → M) (s t : T n) :
    (ltFormula s t).Realize v xs ↔ R (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  unfold ltFormula R
  erw [BoundedFormula.Realize]
  apply iff_of_eq
  congr 1
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
lemma re (v : Empty → M) (xs : Fin n → M) (s t : T n) :
    (BoundedFormula.equal s t).Realize v xs ↔ s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) :=
  Iff.rfl

def laws (M : Type) [arithLang.Structure M] : Prop :=
  (∀ x : M, A x z = x) ∧ (∀ x y : M, A x (A y o) = A (A x y) o) ∧
  (∀ x : M, B x z = z) ∧ (∀ x y : M, B x (A y o) = A (B x y) x) ∧
  (∀ x : M, ¬ R x z) ∧ (∀ x y : M, R x (A y o) ↔ R x y ∨ x = y) ∧
  (∀ x : M, ¬ R x x)
open BoundedFormula
lemma characterize : (M ⊨ PA) ↔ laws M ∧
    ∀ k (p : F (k+1)), M ⊨ inductionAxiom p := by
  rw [show (M ⊨ PA) ↔ ∀ s ∈ PA, M ⊨ s from ⟨fun h => h.realize_of_mem, fun h => ⟨h⟩⟩]
  simp only [PA, Set.mem_union, or_imp, forall_and, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, forall_exists_index, forall_eq, laws]
  apply and_congr
  case h₂ => exact ⟨fun h k p => h _ k p rfl, fun h _ k p e => e.symm ▸ h k p⟩
  simp only [Sentence.Realize, Formula.Realize, realize_all, realize_not, realize_iff,
    realize_sup, re, rl, ra, rb, rz, ro, Term.realize_var, Sum.elim_inr]
  rfl

lemma sound : ℕ ⊨ PA := by
  apply characterize.mpr
  constructor
  · refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun x => Nat.not_lt_zero x, fun x y => ?_, fun x => Nat.lt_irrefl x⟩
    exact Nat.lt_succ_iff.trans le_iff_lt_or_eq
  intro k p
  unfold inductionAxiom Sentence.Realize
  rw [realize_alls]
  intro xs
  simp only [realize_imp, realize_inf, realize_all, re, ra, rz, ro, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  rintro ⟨base, step⟩ a
  induction a with
  | zero => exact base 0 rfl
  | succ a ih =>
    have h := (realize_liftAt_one (Nat.le_succ k)).mp (step a ih (a+1) rfl)
    convert h using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [j.isLt]

def num : ℕ → M
  | 0 => z
  | k+1 => A (num k) o

lemma standard (k : ℕ) : num k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num, ih]; rfl

variable [M ⊨ PA]
lemma addN (i j : ℕ) : A (num i) (num j) = (num (i+j) : M) := by
  obtain ⟨h,g,_⟩ := (characterize.mp (inferInstance : M ⊨ PA)).1
  induction j with
  | zero => exact h _
  | succ j ih => rw [show (num (j+1) : M) = A (num j) o from rfl, g, ih]; rfl

lemma mulN (i j : ℕ) : B (num i) (num j) = (num (i*j) : M) := by
  obtain ⟨_,_,h,g,_⟩ := (characterize.mp (inferInstance : M ⊨ PA)).1
  induction j with
  | zero => rw [Nat.mul_zero]; exact h _
  | succ j ih => rw [show (num (j+1) : M) = A (num j) o from rfl, g, ih, addN, Nat.mul_succ]

lemma below (x : M) (j : ℕ) : R x (num j) ↔ ∃ i < j, x = num i := by
  obtain ⟨_,_,_,_,h,g,_⟩ := (characterize.mp (inferInstance : M ⊨ PA)).1
  induction j with
  | zero => simp [num,h]
  | succ j ih =>
    rw [num, g, ih]
    constructor
    · rintro (⟨i,hi,e⟩ | e)
      · exact ⟨i,Nat.lt_succ_of_lt hi,e⟩
      · exact ⟨j,Nat.lt_succ_self _,e⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
      · exact Or.inl ⟨i,l,e⟩
      · exact Or.inr e

lemma injN : Function.Injective (num : ℕ → M) := by
  have ne : ∀ i j : ℕ, i < j → (num i : M) ≠ num j := by
    intro i j h e
    have r := (below (num i : M) j).mpr ⟨i,h,rfl⟩
    rw [e] at r
    exact (characterize.mp (inferInstance : M ⊨ PA)).1.2.2.2.2.2.2 _ r
  intro i j h
  rcases lt_trichotomy i j with l | l | l
  · exact (ne i j l h).elim
  · exact l
  · exact (ne j i l h.symm).elim

lemma leftZero (x : M) : A z x = x := by
  obtain ⟨⟨az,asuc,_⟩,ind⟩ := characterize.mp (inferInstance : M ⊨ PA)
  have h := ind 0 (equal (addTerm zeroTerm (Term.var (.inr 0))) (Term.var (.inr 0)))
  unfold inductionAxiom Sentence.Realize at h
  rw [realize_alls] at h
  specialize h default
  simp only [realize_imp, realize_inf, realize_all, re, ra, rz, ro, Term.realize_var,
    Sum.elim_inr, realize_liftAt_one (Nat.zero_le 1)] at h
  apply h _ x
  constructor
  · intro a ha
    change a = z at ha
    exact ha.symm ▸ az z
  · intro a ha b hb
    change A z a = a at ha
    change b = A a o at hb
    change A z b = b
    rw [hb, asuc, ha]

lemma functions (f : arithLang.Functions n) (v : Fin n → ℕ) :
    funMap f (num ∘ v) = (num (funMap f v) : M) := by
  match n, f with
  | 0, false =>
    rw [Subsingleton.elim (num ∘ v : Fin 0 → M) Fin.elim0]
    rfl
  | 0, true =>
    rw [Subsingleton.elim (num ∘ v : Fin 0 → M) Fin.elim0]
    change o = A (num 0 : M) o
    exact (leftZero o).symm
  | 2, false =>
    rw [show (num ∘ v : Fin 2 → M) = ![num (v 0),num (v 1)] by apply funext; exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩]
    exact addN _ _
  | 2, true =>
    rw [show (num ∘ v : Fin 2 → M) = ![num (v 0),num (v 1)] by apply funext; exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩]
    exact mulN _ _
  | 1, f => exact Empty.elim f
  | _+3, f => exact Empty.elim f

lemma termN (t : T n) (xs : Fin n → ℕ) :
    t.realize (Sum.elim default (num ∘ xs)) = (num (t.realize (Sum.elim default xs)) : M) := by
  induction t with
  | var a => cases a with
    | inl a => exact a.elim
    | inr i => rfl
  | func f ts ih =>
    rw [Term.realize_func, Term.realize_func, ← functions]
    exact congrArg (funMap f) (funext ih)

def Sat (M : Type) [arithLang.Structure M] (p : F n) (xs : Fin n → ℕ) :=
  p.Realize (default : Empty → M) (num ∘ xs)

omit [M ⊨ PA] in
lemma sn (xs : Fin n → ℕ) (i : ℕ) :
    Fin.snoc (num ∘ xs) (num i : M) = (num ∘ Fin.snoc xs i : Fin (n+1) → M) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

lemma bound (t : T n) (xs : Fin n → ℕ) (a : M) :
    (ltFormula (Term.var (.inr (Fin.last n))) (t.liftAt 1 n)).Realize default
      (Fin.snoc (num ∘ xs) a) ↔ ∃ i < t.realize (Sum.elim default xs), a = num i := by
  rw [rl, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt]
  have e : (Sum.elim (default : Empty → M) (Fin.snoc (num ∘ xs) a) ∘
      Sum.map (id : Empty → Empty) (fun i : Fin n =>
        if i.val < n then Fin.castAdd 1 i else Fin.addNat i 1)) =
      Sum.elim default (num ∘ xs) := by
    funext j
    cases j with
    | inl j => exact j.elim
    | inr j =>
      simp only [Function.comp_apply, Sum.map_inr, if_pos j.isLt, Sum.elim_inr]
      exact Fin.snoc_castSucc (α := fun _ => M) a (num ∘ xs) j
  rw [e, termN, below]

lemma satAll (t : T n) (p : F (n+1)) (xs : Fin n → ℕ) :
    Sat M (bdAll t p) xs ↔ ∀ i < t.realize (Sum.elim default xs), Sat M p (Fin.snoc xs i) := by
  unfold Sat bdAll
  simp only [realize_all, realize_imp, bound]
  constructor
  · intro h i hi
    rw [← sn]
    exact h _ ⟨i,hi,rfl⟩
  · rintro h _ ⟨i,hi,rfl⟩
    rw [sn]
    exact h i hi

lemma satEx (t : T n) (p : F (n+1)) (xs : Fin n → ℕ) :
    Sat M (bdEx t p) xs ↔ ∃ i < t.realize (Sum.elim default xs), Sat M p (Fin.snoc xs i) := by
  unfold Sat bdEx
  simp only [realize_ex, realize_inf, bound]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    rw [sn] at h
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,⟨i,hi,rfl⟩,by rw [sn]; exact h⟩

lemma delta {p : F n} (hp : IsDelta0 p) (xs : Fin n → ℕ) :
    Sat M p xs ↔ Sat ℕ p xs := by
  have : ℕ ⊨ PA := sound
  induction hp with
  | falsum => exact Iff.rfl
  | equal s t =>
    unfold Sat
    simp only [re, termN, injN.eq_iff]
  | lt s t =>
    unfold Sat
    simp only [rl, termN, below, injN.eq_iff]
  | imp _ _ ih jh => exact imp_congr (ih xs) (jh xs)
  | bdAll t _ ih => simp only [satAll, ih]
  | bdEx t _ ih => simp only [satEx, ih]

lemma sigma {p : F n} (hp : IsSigma1 p) : ∀ xs, Sat ℕ p xs → Sat M p xs := by
  have : ℕ ⊨ PA := sound
  refine IsSigma1.rec (motive_1 := fun q _ => ∀ xs, Sat ℕ q xs → Sat M q xs)
    (motive_2 := fun q _ => ∀ xs, Sat M q xs → Sat ℕ q xs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ h xs
    exact (delta h xs).mpr
  · intro _ _ _ _ _ f g xs h
    exact realize_inf.mpr ((realize_inf.mp h).imp (f xs) (g xs))
  · intro _ _ _ _ _ f g xs h
    exact realize_sup.mpr ((realize_sup.mp h).imp (f xs) (g xs))
  · intro _ _ _ f xs
    exact mt (f xs)
  · intro _ _ _ _ _ f g xs h a
    exact g xs (h (f xs a))
  · intro _ t _ _ f xs h
    exact (satAll _ _ _).mpr fun i hi => f _ ((satAll _ _ _).mp h i hi)
  · intro _ t _ _ f xs h
    obtain ⟨i,hi,hh⟩ := (satEx _ _ _).mp h
    exact (satEx _ _ _).mpr ⟨i,hi,f _ hh⟩
  · intro _ _ _ f xs h
    obtain ⟨i,hi⟩ := realize_ex.mp h
    apply realize_ex.mpr
    refine ⟨num i, ?_⟩
    rw [sn]
    apply f
    unfold Sat
    rw [← sn, standard i]
    exact hi
  · intro _ _ h xs
    exact (delta h xs).mp
  · intro _ _ _ _ _ f g xs h
    exact realize_inf.mpr ((realize_inf.mp h).imp (f xs) (g xs))
  · intro _ _ _ _ _ f g xs h
    exact realize_sup.mpr ((realize_sup.mp h).imp (f xs) (g xs))
  · intro _ _ _ f xs
    exact mt (f xs)
  · intro _ _ _ _ _ f g xs h a
    exact g xs (h (f xs a))
  · intro _ t _ _ f xs h
    exact (satAll _ _ _).mpr fun i hi => f _ ((satAll _ _ _).mp h i hi)
  · intro _ t _ _ f xs h
    obtain ⟨i,hi,hh⟩ := (satEx _ _ _).mp h
    exact (satEx _ _ _).mpr ⟨i,hi,f _ hh⟩
  · intro _ _ _ f xs h i
    have hh := realize_all.mp h (num i)
    rw [sn] at hh
    have r := f (Fin.snoc xs i) hh
    unfold Sat at r
    rw [← sn, standard i] at r
    exact r

lemma liftAll (p : F (n+1)) : p.all.liftAt 1 0 = (p.liftAt 1 0).all := by
  simp only [BoundedFormula.liftAt, mapTermRel, castLE_rfl]

lemma liftLt (s t : T n) : (ltFormula s t).liftAt 1 0 =
    ltFormula (s.liftAt 1 0) (t.liftAt 1 0) := by
  unfold ltFormula BoundedFormula.liftAt
  erw [mapTermRel]
  congr 1
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩

lemma liftGuard (t : T n) :
    (ltFormula (Term.var (.inr (Fin.last n))) (t.liftAt 1 n)).liftAt 1 0 =
    ltFormula (Term.var (.inr (Fin.last (n+1)))) ((t.liftAt 1 0).liftAt 1 (n+1)) := by
  rw [liftLt]
  suffices e : (t.liftAt 1 n).liftAt 1 0 = (t.liftAt 1 0).liftAt 1 (n+1) by
    rw [e]
    rfl
  unfold Term.liftAt
  rw [Term.relabel_relabel, Term.relabel_relabel]
  congr 1
  funext i
  cases i with
  | inl i => exact i.elim
  | inr i =>
    simp only [Function.comp_apply, Sum.map_inr, if_pos i.isLt, Nat.not_lt_zero, if_false,
      Fin.val_addNat, Nat.add_lt_add_iff_right]
    rfl

lemma liftEx (p : F (n+1)) : p.ex.liftAt 1 0 = (p.liftAt 1 0).ex := by
  exact congrArg BoundedFormula.not (liftAll p.not)

lemma liftBA (t : T n) (p : F (n+1)) :
    (bdAll t p).liftAt 1 0 = bdAll (t.liftAt 1 0) (p.liftAt 1 0) := by
  unfold bdAll
  rw [liftAll]
  exact congrArg BoundedFormula.all (congrArg (fun q => q.imp (p.liftAt 1 0)) (liftGuard t))

lemma liftBE (t : T n) (p : F (n+1)) :
    (bdEx t p).liftAt 1 0 = bdEx (t.liftAt 1 0) (p.liftAt 1 0) := by
  unfold bdEx
  rw [liftEx]
  exact congrArg BoundedFormula.ex (congrArg (fun q => q ⊓ (p.liftAt 1 0)) (liftGuard t))

lemma liftDelta {p : F n} (hp : IsDelta0 p) : IsDelta0 (p.liftAt 1 0) := by
  induction hp with
  | falsum => exact .falsum
  | equal s t => exact IsDelta0.equal (s.liftAt 1 0) (t.liftAt 1 0)
  | lt s t => rw [liftLt]; exact .lt _ _
  | imp _ _ f g => exact IsDelta0.imp f g
  | bdAll t _ f => rw [liftBA]; exact .bdAll _ f
  | bdEx t _ f => rw [liftBE]; exact .bdEx _ f

lemma liftSigma {p : F n} (hp : IsSigma1 p) : IsSigma1 (p.liftAt 1 0) := by
  refine IsSigma1.rec (motive_1 := fun q _ => IsSigma1 (q.liftAt 1 0))
    (motive_2 := fun q _ => IsPi1 (q.liftAt 1 0))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ h
    exact IsSigma1.of_delta0 (liftDelta h)
  · intro _ _ _ _ _ f g
    exact IsSigma1.inf f g
  · intro _ _ _ _ _ f g
    exact IsSigma1.sup f g
  · intro _ _ _ f
    exact IsSigma1.not_pi1 f
  · intro _ _ _ _ _ f g
    exact IsSigma1.imp f g
  · intro _ t _ _ f
    rw [liftBA]
    exact IsSigma1.bdAll _ f
  · intro _ t _ _ f
    rw [liftBE]
    exact IsSigma1.bdEx _ f
  · intro _ _ _ f
    rw [liftEx]
    exact IsSigma1.ex f
  · intro _ _ h
    exact IsPi1.of_delta0 (liftDelta h)
  · intro _ _ _ _ _ f g
    exact IsPi1.inf f g
  · intro _ _ _ _ _ f g
    exact IsPi1.sup f g
  · intro _ _ _ f
    exact IsPi1.not_sigma1 f
  · intro _ _ _ _ _ f g
    exact IsPi1.imp f g
  · intro _ t _ _ f
    rw [liftBA]
    exact IsPi1.bdAll _ f
  · intro _ t _ _ f
    rw [liftBE]
    exact IsPi1.bdEx _ f
  · intro _ _ _ f
    rw [liftAll]
    exact IsPi1.all f

omit [M ⊨ PA] in
lemma sentence (s : arithLang.Sentence) : Sat M s default ↔ M ⊨ s := by
  unfold Sat Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (num ∘ (default : Fin 0 → ℕ) : Fin 0 → M) default]

lemma complete (s : arithLang.Sentence) (h : IsSigma1 s) (hs : ℕ ⊨ s) : PA ⊨ᵇ s := by
  apply Theory.models_sentence_iff.mpr
  intro N
  exact (sentence s).mp (sigma h _ ((sentence s).mpr hs))

omit [M ⊨ PA] in
lemma rn (v : α → M) (i : ℕ) : (numeral i).realize v = num i := by
  induction i with
  | zero => exact rz v
  | succ i ih => rw [numeral, ra, ih, ro, num]

omit [M ⊨ PA] in
lemma inst (p : F 1) (i : ℕ) :
    (M ⊨ instNumeral p i) ↔ Sat M p (Fin.snoc default i) := by
  unfold instNumeral Sentence.Realize Formula.Realize Sat
  simp only [realize_all, realize_imp, re, Term.realize_var, Sum.elim_inr, rn]
  rw [← sn, Subsingleton.elim (num ∘ (default : Fin 0 → ℕ) : Fin 0 → M) default]
  exact ⟨fun h => h _ rfl, fun h a (e : a = num i) => e.symm ▸ h⟩

lemma criterion (s : arithLang.Sentence) :
    (Indep PA s → ℕ ⊨ s) ↔ (¬ (ℕ ⊨ s) → PA ⊨ᵇ s.not) := by
  have : ℕ ⊨ PA := sound
  constructor
  · intro h hn
    by_contra he
    exact hn (h ⟨fun g => hn (Theory.models_sentence_iff.mp g (Theory.ModelType.of PA ℕ)), he⟩)
  · intro h hI
    by_contra hn
    exact hI.2 (h hn)

omit [M ⊨ PA] in
lemma dummy (s : arithLang.Sentence) :
    (M ⊨ (s.not.liftAt 1 0).all) ↔ ¬ (M ⊨ s) := by
  unfold Sentence.Realize Formula.Realize
  have : Nonempty M := ⟨z⟩
  exact realize_all_liftAt_one_self

end OMA.Aux_mo_456653

theorem OMA.solution : OMA.R_mo_456653_R1.H2 := by
  unfold OMA.R_mo_456653_R1.H2
  refine ⟨OMA.Aux_mo_456653.sound, fun M _ k φ hφ v => ?_⟩
  have hR : (fun i : Fin k => (numeral (v i)).realize
      (Sum.elim (default : Empty → M) (default : Fin 0 → M))) =
      (OMA.Aux_mo_456653.num (M := M) ∘ v) :=
    funext fun i => OMA.Aux_mo_456653.rn _ (v i)
  have hstd : (OMA.Aux_mo_456653.num (M := ℕ) ∘ v) = v :=
    funext fun i => OMA.Aux_mo_456653.standard (v i)
  have h := OMA.Aux_mo_456653.delta (M := M) hφ v
  unfold OMA.Aux_mo_456653.Sat at h
  rw [hstd] at h
  rw [hR]
  have hEN : ∀ (d e : Empty → ℕ) (w : Fin k → ℕ), φ.Realize d w ↔ φ.Realize e w :=
    fun d e w => by rw [Subsingleton.elim d e]
  have hEM : ∀ (d e : Empty → M) (w : Fin k → M), φ.Realize d w ↔ φ.Realize e w :=
    fun d e w => by rw [Subsingleton.elim d e]
  exact (hEN _ _ _).trans (h.symm.trans (hEM _ _ _))
