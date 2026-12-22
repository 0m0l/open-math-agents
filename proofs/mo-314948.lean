import OMAStatements.S_mo_314948
import Mathlib
open OMA.S_mo_314948
private theorem clearDen {F : Type*} [Field F] {p q r : ℕ} (U : M F p q) (V : M F q r) (f : MvPolynomial (Idx p q r) F) : ∃ (P : Polynomial F) (k : ℕ), ∀ t : F, t ≠ 0 → P.eval t = t^k * MvPolynomial.eval (coord (t • U) (t⁻¹ • V)) f := by
 induction f using MvPolynomial.induction_on with
 | C a => exact ⟨Polynomial.C a,0,by simp⟩
 | add a b ha hb =>
   obtain ⟨A,k,hA⟩ := ha
   obtain ⟨B,l,hB⟩ := hb
   refine ⟨Polynomial.X^l*A+Polynomial.X^k*B,k+l,?_⟩
   intro t ht
   simp [hA t ht,hB t ht,pow_add]; ring
 | mul_X a i ha =>
   obtain ⟨A,k,hA⟩ := ha
   rcases i with ⟨i,j⟩ | ⟨i,j⟩
   · refine ⟨A * Polynomial.X * Polynomial.C (U i j),k,?_⟩
     intro t ht
     simp [hA t ht,coord,Matrix.smul_apply,smul_eq_mul]; ring
   · refine ⟨A * Polynomial.C (V i j),k+1,?_⟩
     intro t ht
     simp [hA t ht,coord,Matrix.smul_apply,smul_eq_mul,pow_succ]; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_314948.main := by
 classical
 intro F _ n p q r X Y
 constructor
 · intro _ ⟨U,V⟩ h
   obtain ⟨⟨a,b⟩,f,hf,uniq⟩ := h
   obtain ⟨P,k,hP⟩ := clearDen U V f
   have h1 := hP 1 one_ne_zero
   simp at h1
   have hp : P ≠ 0 := by intro e; simp [e] at h1; exact hf h1.symm
   obtain ⟨t,ht⟩ := ((Polynomial.finite_setOfPred_isRoot hp).union (Set.Finite.insert 0 (Set.finite_singleton (1:F)))).exists_notMem
   simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ht
   obtain ⟨hr,h0,hne⟩ := ht
   have eqv := uniq (t • U,t⁻¹ • V) (by simp [sol, Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,h0,a,b]) (by intro he; apply hr; rw [Polynomial.IsRoot,hP t h0,he,mul_zero])
   exact Prod.ext ((smul_eq_zero.1 (by rw [sub_smul, one_smul, sub_eq_zero]; exact congrArg Prod.fst eqv : (t - 1) • U = 0)).resolve_left (sub_ne_zero.2 hne)) ((smul_eq_zero.1 (by rw [sub_smul, one_smul, sub_eq_zero]; exact congrArg Prod.snd eqv : (t⁻¹ - 1) • V = 0)).resolve_left (sub_ne_zero.2 (inv_ne_one.2 hne)))
 · intro _
   exact (Finite.card_subtype_le _).trans (by simp [Nat.card_eq_fintype_card, Matrix]; exact le_of_eq (by ring))
