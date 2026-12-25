import OMAStatements.S_mo_282027
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

open OMA.S_mo_282027
open scoped BigOperators

namespace OMA.P_mo_282027

instance domainRing (K : CharZeroDomain) : CommRing K.carrier :=
  letI : Add K.carrier := ⟨K.add⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

instance domainNoZero (K : CharZeroDomain) : NoZeroDivisors K.carrier :=
  ⟨fun {a b} => K.mul_eq_zero a b⟩

variable {K : CharZeroDomain} {d : Nat}

lemma evalSum {n : Nat} (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier) :
    evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finPolySum, evalPoly, finSum, ih]

lemma finSum_eq {n : Nat} (f : Fin n → K.carrier) : finSum K f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change finSum K (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [ih]

lemma evalPull (A : FinWeylAction K d) (w : Fin A.order) (p : PolyExpr K d)
    (x : Fin d → K.carrier) :
    evalPoly K (polyPullback K (A.mat w) p) x = evalPoly K p (weylAct A w x) := by
  induction p <;> simp only [polyPullback, evalPoly, evalSum, weylAct, linAct, *]

lemma evalReynolds (A : FinWeylAction K d) (p : PolyExpr K d) (x : Fin d → K.carrier) :
    evalPoly K (reynoldsPoly A p) x = ∑ w, evalPoly K p (weylAct A w x) := by
  simp only [reynoldsPoly, evalSum, finSum_eq, evalPull]

lemma invariant (A : FinWeylAction K d) (p : PolyExpr K d) :
    IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  let e : Fin A.order ≃ Fin A.order :=
    ⟨(A.mul · w), (A.mul · (A.inv w)),
      fun a => by simp only [A.mul_assoc, A.mul_inv, A.mul_one],
      fun a => by simp only [A.mul_assoc, A.inv_mul, A.mul_one]⟩
  simp only [evalReynolds]
  simp_rw [show ∀ v, weylAct A v (weylAct A w x) = weylAct A (e v) x from
    fun v => (A.act_mul v w x).symm]
  exact e.sum_comp (fun v => evalPoly K p (weylAct A v x))

lemma vanishing (x : Fin d → K.carrier) (s : Finset (Fin d → K.carrier)) (hx : x ∉ s) :
    ∃ p : PolyExpr K d, evalPoly K p x ≠ 0 ∧ ∀ y ∈ s, evalPoly K p y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const K.one, K.one_ne_zero, by simp⟩
  | @insert z s hz ih =>
    obtain ⟨p, hp, hzero⟩ := ih (fun h => hx (Finset.mem_insert_of_mem h))
    have hne : x ≠ z := fun h => hx (h ▸ Finset.mem_insert_self z s)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra! h
      exact hne (funext h)
    refine ⟨.mul (.add (.coord i) (.neg (.const (z i)))) p, ?_, ?_⟩
    · change (x i - z i) * evalPoly K p x ≠ 0
      exact mul_ne_zero (sub_ne_zero.mpr hi) hp
    · intro y hy
      change (y i - z i) * evalPoly K p y = 0
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [sub_self, zero_mul]
      · rw [hzero y hy, mul_zero]

lemma natCast_eq (K : CharZeroDomain) (n : Nat) :
    (n : K.carrier) = ringNatCast K.zero K.one K.add n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    rfl

lemma separates (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  classical
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ p hp => hw ▸ (hp w x).symm⟩
  by_contra hn
  let sx := Finset.univ.image (fun w => weylAct A w x)
  let sy := Finset.univ.image (fun w => weylAct A w y)
  have hy (w : Fin A.order) : weylAct A w y ≠ x := by
    intro hw
    refine hn ⟨A.inv w, ?_⟩
    rw [← hw]
    change linAct K (A.mat (A.inv w)) (linAct K (A.mat w) y) = y
    rw [← A.act_mul, A.inv_mul]
    exact A.act_one y
  let s := (sx ∪ sy).erase x
  obtain ⟨p, hp, hz⟩ := vanishing x s (Finset.notMem_erase _ _)
  have hx (w : Fin A.order) : evalPoly K p (weylAct A w x) =
      if weylAct A w x = x then evalPoly K p x else 0 := by
    split_ifs with hw
    · rw [hw]
    · exact hz _ (Finset.mem_erase.mpr ⟨hw, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))⟩)
  have hyz (w : Fin A.order) : evalPoly K p (weylAct A w y) = 0 :=
    hz _ (Finset.mem_erase.mpr ⟨hy w, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))⟩)
  have he := h (reynoldsPoly A p) (invariant A p)
  simp only [evalReynolds, hx, hyz, Finset.sum_const_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at he
  refine (mul_ne_zero ?_ hp) he
  rw [natCast_eq]
  exact K.natCast_ne_zero _ (Finset.card_pos.mpr
    ⟨A.one, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.act_one x⟩⟩)

lemma spherical (A : FinWeylAction K d) (S : SphericalSystem K d A) (x y : Fin d → K.carrier) :
    S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
  rw [← separates A x y]
  constructor
  · intro h p hp
    obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
    rw [← hδ x, ← hδ y, ← S.hcChar_sphRep, ← S.hcChar_sphRep, h]
  · intro h
    apply S.hcChar_inj
    funext δ
    simp only [S.hcChar_sphRep]
    exact h _ (S.hcImg_inv δ)

lemma signAct (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) (1 : Fin 2) x 0 = -x 0 := by
  change 0 + (-(1 : K.carrier)) * x 0 = -x 0
  simp

lemma rankOne (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
    (∀ x y, evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
      WeylOrbitRel (sl2WeylAction K) x y) := by
  have ev (x : Fin 1 → K.carrier) :
      evalPoly K (sl2CasimirPoly K ρ) x = x 0 * x 0 + -(ρ * ρ) := rfl
  have inv : IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
    intro w x
    change Fin 2 at w
    fin_cases w
    · exact congrArg (evalPoly K (sl2CasimirPoly K ρ)) ((sl2WeylAction K).act_one x)
    · change evalPoly K (sl2CasimirPoly K ρ) (weylAct (sl2WeylAction K) (1 : Fin 2) x) = _
      simp only [ev, signAct, neg_mul_neg]
  refine ⟨inv, fun x y => ⟨fun h => ?_, fun ⟨w, hw⟩ => hw ▸ (inv w x).symm⟩⟩
  simp only [ev, add_left_inj, mul_self_eq_mul_self_iff] at h
  rcases h with h | h
  · refine ⟨(sl2WeylAction K).one, ((sl2WeylAction K).act_one x).trans ?_⟩
    funext i
    simpa only [Fin.eq_zero i] using h
  · refine ⟨(1 : Fin 2), ?_⟩
    funext i
    rw [Fin.eq_zero i, signAct, h, neg_neg]

end OMA.P_mo_282027

open OMA.P_mo_282027

theorem OMA.solution : type_of% @OMA.S_mo_282027.main := by
  refine ⟨fun _ _ => invariant, fun _ _ => separates, ?_, fun _ => rankOne⟩
  intro K d A S
  let e : WeylQuot A → S.SphDual := Quot.lift S.sphRep (fun x y => (spherical A S x y).2)
  refine ⟨⟨e, ⟨?_, ?_⟩, fun _ => rfl⟩, spherical A S⟩
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => Quot.sound ((spherical A S x y).1 h)
  · intro π
    obtain ⟨x, hx⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, S.hcChar_inj _ _ (funext fun δ => ?_)⟩
    exact (S.hcChar_sphRep x δ).trans (hx δ).symm
