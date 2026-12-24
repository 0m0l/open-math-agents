import OMAStatements.S_mo_132059
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

-- Source: https://mathoverflow.net/questions/132059
-- Credit: @PianothShaveck
-- Crux. Addition is composition along a root and multiplication is
-- the elementary commutator along a two-edge path. A nonidentity
-- transvection fixes exactly a plane in the permutation representation.

namespace IncidenceWord
open OMA.S_mo_132059 MvPolynomial

variable {ι : Type} {p : ℕ} {i j k : Fin 3}

lemma sum (h : i ≠ j) (a b : ZMod p) (v : V p) :
    shear p i j a (shear p i j b v) = shear p i j (a+b) v := by
  funext l
  by_cases e : l = i
  · subst l
    simp [shear,h.symm]
    ring
  simp [shear,e]

lemma bij (h : i ≠ j) (a : ZMod p) : Function.Bijective (shear p i j a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shear p i j (-a), ?_, ?_⟩
  · intro v
    rw [sum h]
    ext l
    simp [shear]
  · intro v
    rw [sum h]
    ext l
    simp [shear]

lemma comm (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : ZMod p) (v : V p) :
    shear p i k a (shear p k j b (shear p i k (-a) (shear p k j (-b) v))) =
      shear p i j (a*b) v := by
  funext l
  by_cases e : l = i
  · subst l
    simp [shear,ik,ik.symm,ij.symm,kj.symm]
    ring
  by_cases d : l = k
  · subst l
    simp [shear,ik.symm,ij.symm,kj.symm]
  simp [shear,e,d]

lemma cat (x : ι → ZMod p) (a b : List (Letter ι)) (v : V p) :
    run p x (a ++ b) v = run p x a (run p x b v) := by
  simp [run]

def signed (s : Bool) (x : ZMod p) := if s then -x else x

lemma compile (P : MvPolynomial ι ℤ) (i j : Fin 3) (ij : i ≠ j) (s : Bool) :
    ∃ w : List (Letter ι), ∀ (p : ℕ) (x : ι → ZMod p) (v : V p),
      run p x w v = shear p i j (signed s (P.eval₂ (Int.castRingHom _) x)) v := by
  induction P using induction_on generalizing i j s with
  | C a =>
    refine ⟨[⟨i,j,ij,.inr a,s⟩],?_⟩
    intro p x v
    rw [eval₂_C]
    rfl
  | add P Q hp hq =>
    obtain ⟨u,hu⟩ := hp i j ij s
    obtain ⟨v,hv⟩ := hq i j ij s
    refine ⟨u ++ v,?_⟩
    intro p x t
    rw [cat,hu,hv,sum ij,eval₂_add]
    cases s <;> simp [signed,add_comm]
  | mul_X P m hp =>
    have ex : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨k,ik,kj⟩ := ex
    obtain ⟨u,hu⟩ := hp i k ik s
    obtain ⟨v,hv⟩ := hp i k ik (!s)
    let b (t : Bool) : List (Letter ι) := [⟨k,j,kj,.inl m,t⟩]
    refine ⟨u ++ (b false ++ (v ++ b true)),?_⟩
    intro p x t
    have e (d : Bool) (r : V p) : run p x (b d) r = shear p k j (signed d (x m)) r := rfl
    rw [cat,cat,cat,hu,hv,e,e,eval₂_mul,eval₂_X]
    have hn (a : ZMod p) : signed (!s) a = - signed s a := by cases s <;> simp [signed]
    have hm (a b : ZMod p) : signed s (a*b) = signed s a * b := by cases s <;> simp [signed]
    rw [hn,hm]
    exact comm ij ik kj _ (x m) _

variable [Fact p.Prime]

lemma fixed (a : ZMod p) (v : V p) : shear p 0 1 a v = v ↔ a = 0 ∨ v 1 = 0 := by
  constructor
  · intro h
    have e := congrFun h 0
    simpa [shear] using e
  · rintro (ha|hv) <;> funext l
    · simp [shear,ha]
    · simp [shear,hv]

lemma count (a : ZMod p) :
    Nat.card {v : V p // shear p 0 1 a v = v} = if a = 0 then p^3 else p^2 := by
  by_cases ha : a = 0
  · let e : {v : V p // shear p 0 1 a v = v} ≃ V p :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v,(fixed a v).mpr (Or.inl ha)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, if_pos ha]
    simp [V,Nat.card_eq_fintype_card,ZMod.card]
  · let e : {v : V p // shear p 0 1 a v = v} ≃ ZMod p × ZMod p :=
      { toFun := fun v => (v.val 0,v.val 2)
        invFun := fun z => ⟨fun k => if k = 0 then z.1 else if k = 1 then 0 else z.2,(fixed a _).mpr (Or.inr rfl)⟩
        left_inv := by
          intro v
          have h := ((fixed a _).mp v.property).resolve_left ha
          apply Subtype.ext
          funext i
          fin_cases i
          · rfl
          · exact h.symm
          · rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, if_neg ha]
    simp [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]

lemma reduceEval (P : MvPolynomial ι ℤ) (x : ι → ℤ) :
    P.eval₂ (Int.castRingHom (ZMod p)) (fun i => (x i : ZMod p)) =
      (eval x P : ZMod p) := by
  induction P using induction_on with
  | C a => rw [eval₂_C,eval_C]; rfl
  | add P Q hp hq => rw [eval₂_add,map_add,Int.cast_add,hp,hq]
  | mul_X P m hp => rw [eval₂_mul,eval₂_X,map_mul,eval_X,Int.cast_mul,hp]

lemma small {a : ℤ} (h : a.natAbs < p) : (a : ZMod p) = 0 ↔ a = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun d => Classical.byContradiction fun ha => ?_,fun e => e.symm ▸ dvd_zero _⟩
  have t := Int.natAbs_le_of_dvd_ne_zero d ha
  exact h.not_ge (by simpa using t)

end IncidenceWord

open IncidenceWord OMA.S_mo_132059 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  intro ι P
  obtain ⟨w,hw⟩ := compile P 0 1 (by decide) false
  have main (p : ℕ) (x : ι → ZMod p) :
      run p x w = shear p 0 1 (P.eval₂ (Int.castRingHom _) x) := funext (hw p x)
  refine ⟨w,?_,?_⟩
  · intro p _ x
    rw [main]
    exact ⟨bij (by decide) _,rfl⟩
  · intro S p _ h x hx
    have hs : (eval x P).natAbs < p :=
      lt_of_le_of_lt (Finset.le_sup (f := fun y => (eval y P).natAbs) hx) h
    unfold character
    simp_rw [main, reduceEval]
    rw [count, if_congr (small hs) rfl rfl]
