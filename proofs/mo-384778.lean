import OMAStatements.S_mo_384778
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/384778
-- Crux: a reduced polynomial is nonzero iff its support as a
-- function is nonempty. Coordinate masks cut that support exactly.
namespace OMA.S_mo_384778
noncomputable section
open MvPolynomial
open scoped Classical
variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

private lemma wpow (x : K) (n : ℕ) : x ^ wrap (Fintype.card K) n = x^n := by
  cases n with
  | zero => simp [wrap]
  | succ n =>
    simp only [wrap,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    by_cases h : x = 0
    · simp [h]
    · have e := congrArg (fun m => x^m) (Nat.mod_add_div n (Fintype.card K - 1))
      simp only [pow_add,pow_mul,FiniteField.pow_card_sub_one_eq_one x h,one_pow,mul_one] at e
      rw [pow_succ,pow_succ x n,e]

private lemma neval (P : MvPolynomial I K) (x : I → K) :
    eval x (normal P) = eval x P := by
  unfold normal
  conv_rhs => rw [P.as_sum]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_monomial,eval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Finsupp.mapRange_apply,wpow]

omit [Fintype I] in
private lemma bounded (P : MvPolynomial I K) :
    normal P ∈ restrictDegree I K (Fintype.card K-1) := by
  apply Submodule.sum_mem
  intro e he
  rw [mem_restrictDegree]
  intro s hs i
  have eq := support_monomial_subset hs
  rw [Finset.mem_singleton] at eq
  subst s
  rw [Finsupp.mapRange_apply,wrap]
  have pos : 0 < Fintype.card K - 1 := tsub_pos_of_lt Fintype.one_lt_card
  split
  · exact Nat.zero_le _
  · exact Nat.mod_lt _ pos

private lemma supp (P : MvPolynomial I K) :
    normal P ≠ 0 ↔ ∃ x, eval x P ≠ 0 := by
  constructor
  · intro hn
    by_contra! h
    exact hn (eq_zero_of_eval_eq_zero I K _ (fun x => (neval P x).trans (h x)) (bounded P))
  · rintro ⟨x,h⟩ he
    exact h (by rw [← neval,he,map_zero])

omit [Fintype I] in
private lemma emask (P : MvPolynomial I K) (x : I → K) :
    eval x (mask P) = if eval x P = 0 then 1 else 0 := by
  rw [mask,map_sub,map_one,map_pow]
  split
  · next h => rw [h,zero_pow (tsub_pos_of_lt (Fintype.one_lt_card (α := K))).ne',sub_zero]
  · next h => rw [FiniteField.pow_card_sub_one_eq_one _ h,sub_self]

private lemma eproj (F : J → MvPolynomial I K) (x : I → K) :
    eval x (projector F) = if solves F x then 1 else 0 := by
  rw [projector,map_prod]
  split
  · next h => exact Finset.prod_eq_one fun j _ => by rw [emask,if_pos (h j)]
  · next h =>
      unfold solves at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [emask,if_neg hj])

private lemma estep (P : MvPolynomial I K) (i : I) (a : K) (x : I → K) :
    eval x (step P i a) ≠ 0 ↔ eval x P ≠ 0 ∧ x i = a := by
  rw [step,neval,map_mul,emask,map_sub,eval_X,eval_C,sub_eq_zero]
  by_cases h : x i = a <;> simp [h]

private lemma search (vals : List K) (hv : ∀ a, a ∈ vals) (is : List I)
    (P : MvPolynomial I K) (hp : ∃ x, eval x P ≠ 0) :
    ∃ x, eval x P ≠ 0 ∧ ∀ i ∈ is, greedy vals is P i = x i := by
  induction is generalizing P with
  | nil =>
    obtain ⟨x,hx⟩ := hp
    exact ⟨x,hx,by simp⟩
  | cons i is ih =>
    let b := fun a => decide (step P i a ≠ 0)
    let a := (vals.find? b).getD 0
    have viable : step P i a ≠ 0 := by
      unfold a
      cases h : vals.find? b with
      | none =>
        obtain ⟨x,hx⟩ := hp
        have nz : step P i (x i) ≠ 0 := fun e =>
          ((estep P i (x i) x).mpr ⟨hx,rfl⟩) (by rw [e,map_zero])
        exact (List.find?_eq_none.mp h _ (hv (x i)) (decide_eq_true nz)).elim
      | some c =>
        have hh := List.find?_some h
        exact of_decide_eq_true hh
    have su : ∃ x, eval x (step P i a) ≠ 0 := by
      obtain ⟨x,hx⟩ := (supp _).mp viable
      exact ⟨x,by rw [step,neval];exact hx⟩
    obtain ⟨x,hx,hg⟩ := ih _ su
    obtain ⟨he,ha⟩ := (estep _ _ _ _).mp hx
    refine ⟨x,he,?_⟩
    intro j hj
    change Function.update (greedy vals is (step P i a)) i a j = x j
    by_cases eq : j = i
    · subst j
      rw [Function.update_self,ha]
    · rw [Function.update_of_ne eq]
      exact hg j ((List.mem_cons.mp hj).resolve_left eq)

private theorem countRank (F : J → MvPolynomial I K) :
    ∃ L : R I K →ₗ[K] R I K,
      (∀ u, (L u).val = normal (projector F * u.val)) ∧
      Module.finrank K (LinearMap.range L) = Nat.card {x // solves F x} := by
  let S := {x // solves F x}
  let e := LinearEquiv.ofBijective (evalᵢ I K)
    ⟨LinearMap.ker_eq_bot.mp (ker_evalₗ I K),LinearMap.range_eq_top.mp (range_evalᵢ I K)⟩
  let extz : (S → K) →ₗ[K] ((I → K) → K) :=
    { toFun := fun f x => if h : solves F x then f ⟨x,h⟩ else 0
      map_add' := fun f g => by funext x; by_cases h : solves F x <;> simp [h]
      map_smul' := fun c f => by funext x; by_cases h : solves F x <;> simp [h] }
  let inc := e.symm.toLinearMap.comp extz
  let res : R I K →ₗ[K] (S → K) :=
    { toFun := fun u x => (e u) x.val
      map_add' := fun u v => by funext x; simp
      map_smul' := fun c u => by funext x; simp }
  have inv : Function.LeftInverse res inc := by
    intro f
    funext x
    change e (e.symm (extz f)) x.val = f x
    rw [e.apply_symm_apply]
    exact dif_pos x.property
  refine ⟨inc.comp res,?_,?_⟩
  · intro u
    let m : R I K := ⟨normal (projector F * u.val), bounded _⟩
    have hm : inc (res u) = m := by
      apply e.injective
      change e (e.symm (extz (res u))) = e m
      rw [e.apply_symm_apply]
      funext x
      change (if _h : solves F x then eval x u.val else 0) =
        eval x (normal (projector F * u.val))
      rw [neval,map_mul,eproj]
      by_cases h : solves F x <;> simp [h]
    exact congrArg (fun z : R I K => z.val) hm
  · rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr inv.surjective),LinearMap.finrank_range_of_inj inv.injective,
        Module.finrank_pi,Nat.card_eq_fintype_card]

private lemma nonzero (F : J → MvPolynomial I K) :
    normal (projector F) ≠ 0 ↔ ∃ x, solves F x := by
  rw [supp]
  apply exists_congr
  intro x
  rw [eproj]
  split <;> simp_all

end
end OMA.S_mo_384778
open OMA.S_mo_384778 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_384778.main := by
  classical
  intro I J K _ _ _ _ F vals is hv hi
  refine ⟨?_,?_,countRank F⟩
  · rw [← nonzero]
    simp [solve]
  · intro x hx
    unfold solve at hx
    dsimp only at hx
    split at hx
    · contradiction
    · next hn =>
      have hp : ∃ y, eval y (normal (projector F)) ≠ 0 := by
        obtain ⟨y,hy⟩ := (supp _).mp hn
        exact ⟨y,by rw [neval];exact hy⟩
      obtain ⟨y,hy,he⟩ := search vals hv is _ hp
      have ex : x = y := (Option.some.inj hx).symm.trans (funext fun i => he i (hi i))
      rw [neval,eproj] at hy
      rw [ex]
      split at hy <;> first | assumption | contradiction
