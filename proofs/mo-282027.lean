import OMAStatements.S_mo_282027
import Mathlib

-- Problem: mo-282027
-- Upstream: https://mathoverflow.net/questions/282027
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_282027
open OMA.S_mo_282027
variable {K : CharZeroDomain} {d n : Nat}

local instance (K : CharZeroDomain) : CommRing K.carrier :=
  letI : Add K.carrier := ⟨K.add⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

local instance (K : CharZeroDomain) : NoZeroDivisors K.carrier :=
  ⟨fun {a b} => K.mul_eq_zero a b⟩

local instance (K : CharZeroDomain) : Nontrivial K.carrier :=
  ⟨⟨_, _, K.one_ne_zero⟩⟩

lemma fs (f : Fin n → K.carrier) : finSum K f = ∑ i, f i := by
  induction n with
  | zero => rw [finSum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma ps (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier) :
    evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finPolySum, evalPoly, ih, finSum]

lemma pull (M : Fin d → Fin d → K.carrier) (p : PolyExpr K d) (x : Fin d → K.carrier) :
    evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x) := by
  induction p with
  | coord i => rw [polyPullback, ps]; rfl
  | _ => simp only [polyPullback, evalPoly, *]

variable (A : FinWeylAction K d)

def perm (w : Fin A.order) : Equiv.Perm (Fin A.order) where
  toFun i := A.mul i w
  invFun i := A.mul i (A.inv w)
  left_inv i := by dsimp; rw [A.mul_assoc, A.mul_inv, A.mul_one]
  right_inv i := by dsimp; rw [A.mul_assoc, A.inv_mul, A.mul_one]

lemma reyn (p : PolyExpr K d) : IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  simp only [reynoldsPoly, ps, fs, pull, weylAct, ← A.act_mul]
  exact Equiv.sum_comp (perm A w) (fun i => evalPoly K p (linAct K (A.mat i) x))

lemma productPoly (f : Fin n → PolyExpr K d) :
    ∃ p : PolyExpr K d, ∀ x, evalPoly K p x = ∏ i, evalPoly K (f i) x := by
  induction n with
  | zero =>
    refine ⟨.const K.one, fun x => ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ n ih =>
    obtain ⟨p,h⟩ := ih (fun i => f i.castSucc)
    refine ⟨.mul p (f (Fin.last n)), fun x => ?_⟩
    rw [evalPoly, h, Fin.prod_univ_castSucc]
    rfl

lemma sep (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  constructor
  · intro h
    by_contra hn
    have diff : ∀ w, ∃ i, y i ≠ weylAct A w x i := by
      intro w
      by_contra! he
      exact hn ⟨w, (funext he).symm⟩
    choose i hi using diff
    obtain ⟨q,hq⟩ := productPoly (fun w : Fin A.order =>
      (PolyExpr.add (.coord (i w)) (.neg (.const (weylAct A w x (i w)))) : PolyExpr K d))
    have eq (z) : evalPoly K q z = ∏ w, (z (i w) - weylAct A w x (i w)) := hq z
    have nz : evalPoly K q y ≠ 0 := by
      rw [eq]
      exact Finset.prod_ne_zero_iff.mpr fun w _ => sub_ne_zero.mpr (hi w)
    have van (w) : evalPoly K q (weylAct A w x) = 0 := by
      rw [eq]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (sub_self _)
    let p : PolyExpr K d := .add q (.neg (.const (evalPoly K q y)))
    obtain ⟨r,hr⟩ := productPoly (fun w => polyPullback K (A.mat w) p)
    have formula (z) : evalPoly K r z =
        ∏ w, (evalPoly K q (weylAct A w z) - evalPoly K q y) := by
      rw [hr]
      simp only [pull]
      rfl
    have inv : IsWeylInvariant A r := by
      intro w z
      simp only [formula, weylAct, ← A.act_mul]
      exact Equiv.prod_comp (perm A w)
        (fun j => evalPoly K q (weylAct A j z) - evalPoly K q y)
    have hy : evalPoly K r y = 0 := by
      rw [formula]
      apply Finset.prod_eq_zero (Finset.mem_univ A.one)
      rw [weylAct, A.act_one, sub_self]
    have hx : evalPoly K r x ≠ 0 := by
      rw [formula]
      exact Finset.prod_ne_zero_iff.mpr fun w _ => by rw [van, zero_sub]; exact neg_ne_zero.mpr nz
    exact hx ((h r inv).trans hy)
  · rintro ⟨w,rfl⟩ p hp
    exact (hp w x).symm

lemma rep (S : SphericalSystem K d A) (x y : Fin d → K.carrier) :
    S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
  rw [← sep]
  constructor
  · intro h p hp
    obtain ⟨δ,he⟩ := S.hcImg_surj p hp
    rw [← he, ← he y, ← S.hcChar_sphRep, ← S.hcChar_sphRep, h]
  · intro h
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, S.hcChar_sphRep, h _ (S.hcImg_inv δ)]

lemma bij (S : SphericalSystem K d A) :
    ∃ e : WeylQuot A → S.SphDual,
      IsBijective e ∧ ∀ x, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x := by
  refine ⟨Quot.lift S.sphRep (fun x y => (rep A S x y).mpr), ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => Quot.sound ((rep A S x y).mp h)
  · intro π
    obtain ⟨x,h⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, ?_⟩
    change S.sphRep x = π
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, h]

lemma flipAct (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) ⟨1,by exact Nat.lt_succ_self 1⟩ x 0 = -x 0 := by
  change (0 : K.carrier) + (-1) * x 0 = -x 0
  rw [zero_add, neg_one_mul]

lemma rankOne (K : CharZeroDomain) (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
      (∀ x y : Fin 1 → K.carrier,
        evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
          WeylOrbitRel (sl2WeylAction K) x y) := by
  have formula (x : Fin 1 → K.carrier) :
      evalPoly K (sl2CasimirPoly K ρ) x = (x 0)^2 - ρ^2 := by
    rw [sq, sq]
    rfl
  have inv : IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
    intro w x
    change Fin 2 at w
    fin_cases w
    · exact congrArg (evalPoly K (sl2CasimirPoly K ρ)) ((sl2WeylAction K).act_one x)
    · rw [formula, formula]
      exact congrArg (fun t : K.carrier => t - ρ^2)
        ((congrArg (fun t : K.carrier => t^2) (flipAct x)).trans (neg_sq _))
  refine ⟨inv, fun x y => ⟨?_, ?_⟩⟩
  · rw [formula, formula, sub_left_inj]
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with e | e
    · refine ⟨(sl2WeylAction K).one, ?_⟩
      rw [weylAct, (sl2WeylAction K).act_one]
      funext i
      rw [Subsingleton.elim i 0, e]
    · refine ⟨⟨1,Nat.lt_succ_self 1⟩, ?_⟩
      funext i
      rw [Subsingleton.elim i 0, flipAct, e]
  · rintro ⟨w,rfl⟩
    exact (inv w x).symm

end OMA.Aux_mo_282027

open OMA.Aux_mo_282027

theorem OMA.solution : type_of% @OMA.S_mo_282027.main := by
  exact ⟨fun _ _ => reyn, fun _ _ => sep, fun _ _ A S => ⟨bij A S, rep A S⟩, rankOne⟩
