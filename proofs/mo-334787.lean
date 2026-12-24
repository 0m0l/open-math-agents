import OMAStatements.S_mo_334787
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial

open OMA.S_mo_334787 TopologicalSpace Topology
open scoped ComplexConjugate

namespace OMA.Mo334787Counterexample

private abbrev R3 := Fin 3 → ℝ
private abbrev Parameters := R3 × ℂ

private theorem pair_comm {α : Type*} [TopologicalSpace α] (a b : α) :
    pair a b = pair b a :=
  sup_comm _ _

private theorem continuous_pair {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) :=
  (NonemptyCompacts.continuous_singleton.comp hf).sup
    (NonemptyCompacts.continuous_singleton.comp hg)

private theorem balanced_pair_eq {u v a b : R3}
    (h : pair (u + a) (u - a) = pair (v + b) (v - b)) :
    u = v ∧ (a = b ∨ a = -b) := by
  have hsets := congrArg (fun K : NonemptyCompacts R3 => (K : Set R3)) h
  have hend := Set.pair_eq_pair_iff.mp (show
    ({u + a, u - a} : Set R3) = {v + b, v - b} from hsets)
  have hsum : u + u = v + v := by
    calc
      u + u = (u + a) + (u - a) := by abel
      _ = v + v := by
        rcases hend with ⟨hplus, hminus⟩ | ⟨hplus, hminus⟩ <;> rw [hplus, hminus] <;> abel
  have hu : u = v := by
    funext i
    have hi := congrFun hsum i
    change u i + u i = v i + v i at hi
    change u i = v i
    linarith
  refine ⟨hu, ?_⟩
  subst v
  rcases hend with ⟨hplus, _⟩ | ⟨hplus, _⟩
  · exact Or.inl (add_left_cancel hplus)
  · exact Or.inr (add_left_cancel (by simpa only [sub_eq_add_neg] using hplus))

private def spread (w r : ℂ) : R3 := ![r.re, r.im, (r * conj w).re]

private theorem spread_neg_root (w r : ℂ) : spread w (-r) = -spread w r := by
  funext i
  fin_cases i <;> simp [spread, neg_mul]

private theorem spread_neg_parameter (w r : ℂ) :
    spread (-w) r 2 = -spread w r 2 := by
  simp [spread]

private def rootPair (p : Parameters) (r : ℂ) : NonemptyCompacts R3 :=
  pair (p.1 + spread p.2 r) (p.1 - spread p.2 r)

private theorem rootPair_neg (p : Parameters) (r : ℂ) : rootPair p (-r) = rootPair p r := by
  simpa only [rootPair, spread_neg_root, sub_eq_add_neg, neg_neg] using
    pair_comm (p.1 - spread p.2 r) (p.1 + spread p.2 r)

private noncomputable def root (q : ℂ) : ℂ := q ^ ((2 : ℂ)⁻¹)

private theorem root_sq (q : ℂ) : (root q) ^ 2 = q := by
  simpa only [root, Nat.cast_ofNat] using
    (Complex.cpow_nat_inv_pow q (n := 2) (by decide))

private noncomputable def squarePair (x : Parameters × ℂ) : NonemptyCompacts R3 :=
  rootPair x.1 (root x.2)

private theorem squarePair_eq (p : Parameters) {q r : ℂ} (hr : r ^ 2 = q) :
    squarePair (p, q) = rootPair p r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_sq q).trans hr.symm) with h | h
  · simp [squarePair, h]
  · simp [squarePair, h, rootPair_neg]

private theorem continuous_rootPair :
    Continuous (fun x : Parameters × ℂ => rootPair x.1 x.2) := by
  have hs : Continuous (fun x : Parameters × ℂ => spread x.1.2 x.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [spread] <;> fun_prop
  exact continuous_pair (continuous_fst.fst.add hs) (continuous_fst.fst.sub hs)

-- Squaring identifies the two choices of root. The pair descends through this quotient.
private theorem continuous_squarePair : Continuous squarePair := by
  let square : Parameters × ℂ → Parameters × ℂ := Prod.map id (fun r : ℂ => r ^ 2)
  have hproper : IsProperMap (fun r : ℂ => r ^ 2) := by
    have heval : (fun r : ℂ => (Polynomial.X ^ 2 : Polynomial ℂ).eval r) =
        (fun r : ℂ => r ^ 2) := funext fun _ => Polynomial.eval_X_pow 2
    rw [← heval]
    exact Polynomial.isProperMap_eval _ (by simp)
  have hp : IsProperMap square := isProperMap_id.prodMap hproper
  have hsurj : Function.Surjective square := by
    intro x
    exact ⟨(x.1, root x.2), Prod.ext rfl (root_sq x.2)⟩
  have hquot : IsQuotientMap square := hp.isClosedMap.isQuotientMap hp.continuous hsurj
  apply hquot.continuous_iff.mpr
  have hcomp : squarePair ∘ square = fun x => rootPair x.1 x.2 := by
    funext x
    exact squarePair_eq x.1 rfl
  rw [hcomp]
  exact continuous_rootPair

private abbrev S6 := Sphere 6

private def coord (x : S6) (i : Fin 7) : ℝ := x.val i

private theorem continuous_coord (i : Fin 7) : Continuous (fun x : S6 => coord x i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

private def center (x : S6) : R3 := ![coord x 0, coord x 1, coord x 2]

private def zCoord (x : S6) : ℂ := ⟨coord x 3, coord x 4⟩

private def wCoord (x : S6) : ℂ := ⟨coord x 5, coord x 6⟩

private theorem center_neg (x : S6) : center (-x) = -center x := by
  funext i
  fin_cases i <;> rfl

private theorem zCoord_neg (x : S6) : zCoord (-x) = -zCoord x := rfl

private theorem wCoord_neg (x : S6) : wCoord (-x) = -wCoord x := rfl

private theorem wCoord_ne_zero (x : S6) (hu : center x = 0) (hz : zCoord x = 0) :
    wCoord x ≠ 0 := by
  intro hw
  have hx : x.val = 0 := by
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · exact congrFun hu 0
    · exact congrFun hu 1
    · exact congrFun hu 2
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
    · exact congrArg Complex.re hw
    · exact congrArg Complex.im hw
  have hSphere := x.property
  rw [hx] at hSphere
  simp at hSphere

private def input (x : S6) : Parameters × ℂ :=
  ((center x, wCoord x), wCoord x ^ 2 + zCoord x)

private theorem continuous_input : Continuous input := by
  have hc : Continuous center := by
    apply continuous_pi
    intro i
    fin_cases i <;> apply continuous_coord
  have hz : Continuous zCoord :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_coord 3).prodMk (continuous_coord 4))
  have hw : Continuous wCoord :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_coord 5).prodMk (continuous_coord 6))
  exact (hc.prodMk hw).prodMk ((hw.pow 2).add hz)

private noncomputable def firstValue (x : S6) : R3 :=
  center x + spread (wCoord x) (root (input x).2)

private noncomputable def secondValue (x : S6) : R3 :=
  center x - spread (wCoord x) (root (input x).2)

private theorem no_antipodal_pair (x : S6) :
    squarePair (input x) ≠ squarePair (input (-x)) := by
  intro h
  -- The center and the square of the complex part are determined by the pair.
  obtain ⟨hcenter, hspread⟩ := balanced_pair_eq h
  have hu : center x = 0 := by
    change center x = center (-x) at hcenter
    rw [center_neg] at hcenter
    funext i
    have hi := congrFun hcenter i
    change center x i = -center x i at hi
    change center x i = 0
    linarith
  let readComplex (v : R3) : ℂ := ⟨v 0, v 1⟩
  have hq : (input x).2 = (input (-x)).2 := by
    rw [← root_sq (input x).2, ← root_sq (input (-x)).2]
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rcases hspread with he | he
    · exact Or.inl (congrArg readComplex he)
    · exact Or.inr (congrArg readComplex he)
  have hz : zCoord x = 0 := by
    change wCoord x ^ 2 + zCoord x = wCoord (-x) ^ 2 + zCoord (-x) at hq
    rw [wCoord_neg, zCoord_neg, neg_sq] at hq
    linear_combination hq / 2
  have hw := wCoord_ne_zero x hu hz
  -- Both squares are now w². Use the same root w to compare the two pairs.
  have hleft : (wCoord x) ^ 2 = (input x).2 := by simp [input, hz]
  have hright : (wCoord x) ^ 2 = (input (-x)).2 := hleft.trans hq
  change squarePair ((center x, wCoord x), (input x).2) =
    squarePair ((center (-x), wCoord (-x)), (input (-x)).2) at h
  rw [squarePair_eq _ hleft, squarePair_eq _ hright, wCoord_neg] at h
  have hm := (balanced_pair_eq h).2
  rcases hm with hsame | hopposite
  · have hi := congrFun hsame 2
    rw [spread_neg_parameter] at hi
    have hnorm : Complex.normSq (wCoord x) = 0 := by
      change (wCoord x * conj (wCoord x)).re = -(wCoord x * conj (wCoord x)).re at hi
      simp only [Complex.mul_conj, Complex.ofReal_re] at hi
      linarith
    exact hw (Complex.normSq_eq_zero.mp hnorm)
  · have hi : wCoord x = -wCoord x := congrArg readComplex hopposite
    exact hw (by linear_combination hi / 2)

end OMA.Mo334787Counterexample

open OMA.Mo334787Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334787.main) := by
  intro h
  obtain ⟨x, hx⟩ := h 3 firstValue secondValue (continuous_squarePair.comp continuous_input)
  exact no_antipodal_pair x hx
