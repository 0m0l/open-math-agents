import OMAStatements.S_mo_286122
import Mathlib

/-!
Evaluate polynomial operations and check the six adjacent edges in both directions.
Triangularity gives independence. A missing edge of the smaller graph detects failure
of the full graph condition.
-/

open OMA.S_mo_286122 in
theorem OMA.solution : type_of% @OMA.S_mo_286122.main := by
  have add {n} (p q : OMA.S_mo_286122.Poly n) (x) : polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
    induction p with
    | nil => exact (zero_add _).symm
    | cons t p ih =>
      change t.1 * evalMono x t.2 + polyEval (polyAdd p q) x = (t.1 * evalMono x t.2 + polyEval p x) + polyEval q x
      rw [ih,add_assoc]
  have sub {n} (p q : OMA.S_mo_286122.Poly n) (x) : polyEval (polySub p q) x = polyEval p x - polyEval q x := by
    rw [polySub,add,sub_eq_add_neg]
    apply congrArg (polyEval p x + ·)
    induction q with
    | nil => exact (neg_zero : -(0 : ℤ) = 0).symm
    | cons t q ih =>
      change -t.1 * evalMono x t.2 + polyEval (polyNeg q) x = -(t.1 * evalMono x t.2 + polyEval q x)
      rw [ih,neg_mul,neg_add]
  have mul {n} (p q : OMA.S_mo_286122.Poly n) (x) : polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
    have mono (l m : List (Fin n)) : evalMono x (l ++ m) = evalMono x l * evalMono x m := by
      induction l with
      | nil => exact (one_mul _).symm
      | cons a l ih => simp only [List.cons_append,evalMono,ih,mul_assoc]
    have term (t : ℤ × List (Fin n)) :
        polyEval (polyMulTerm t q) x = t.1 * evalMono x t.2 * polyEval q x := by
      induction q with
      | nil => exact (mul_zero _).symm
      | cons a q ih =>
        change t.1 * a.1 * evalMono x (t.2 ++ a.2) + polyEval (polyMulTerm t q) x =
          _ * (a.1 * evalMono x a.2 + polyEval q x)
        rw [ih,mono]
        ring
    induction p with
    | nil => exact (zero_mul _).symm
    | cons a p ih => rw [polyMul,add,ih,term]; exact (add_mul (a.1 * evalMono x a.2) (polyEval p x) _).symm
  have root {n} (a b : Fin n) (x) : polyEval (polyRoot a b) x = x a - x b := by
    simp [polyRoot,polyEval,evalMono,sub_eq_add_neg]
  have z {n} (x : Fin n → ℤ) : polyEval polyZero x = 0 := rfl
  have o {n} (x : Fin n → ℤ) : polyEval polyOne x = 1 := rfl
  refine ⟨⟨?_,?_,?_,?_,?_⟩, ?_, ?_, ?_⟩
  · intro n h p w i j _ _
    exact ⟨polyZero,fun x => by rw [sub,z,mul_zero,sub_self]⟩
  · intro n h f g hf hg
    refine ⟨?_,?_,?_⟩ <;> intro w i j a b <;>
      obtain ⟨u,hu⟩ := hf w i j a b <;> obtain ⟨v,hv⟩ := hg w i j a b
    · refine ⟨polyAdd u v,fun x => ?_⟩
      specialize hu x
      specialize hv x
      simp only [sub,add] at hu hv ⊢
      linear_combination hu + hv
    · refine ⟨polySub u v,fun x => ?_⟩
      specialize hu x
      specialize hv x
      simp only [sub] at hu hv ⊢
      linear_combination hu - hv
    · refine ⟨polyAdd (polyMul u (g w)) (polyMul v (f (w.mulSwap i j))),fun x => ?_⟩
      specialize hu x
      specialize hv x
      simp only [sub,add,mul] at hu hv ⊢
      linear_combination polyEval (g w) x * hu + polyEval (f (w.mulSwap i j)) x * hv
  · exact fun _ _ _ h g w i j a b => g w i j a (b.trans (h i))
  · exact fun h _ _ _ a b => b.trans (h.mono _ _ a)
  · intro n h
    exact Nat.le_antisymm (Nat.le_of_lt_succ (h.val _).isLt) (h.ge_id ⟨n,Nat.lt_succ_self n⟩)
  · intro n h w f hf e i j a b c
    obtain ⟨u,hu⟩ := hf w i j a b
    refine ⟨u,fun x => ?_⟩
    specialize hu x
    rw [sub,e i j a b c x,z,sub_zero] at hu
    exact hu
  · have tri : ∀ k l : Fin 6, l.val < k.val → bbClass3 k (s3Perm l) = polyZero := by decide
    have diag : ∀ k : Fin 6, bbClass3 k (s3Perm k) = bbEulerClass hPerm3 (s3Perm k) := by decide
    refine ⟨?_,fun k x => congrArg (fun p => polyEval p x) (diag k),
      fun k l h x => congrArg (fun p => polyEval p x) (tri k l h),?_,by decide⟩
    · have rep (w : OMA.S_mo_286122.Perm 3) : ∃ l, w = s3Perm l := by
        have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
            ∃ l : Fin 6, (s3Perm l).toFun 0 = a ∧ (s3Perm l).toFun 1 = b ∧ (s3Perm l).toFun 2 = c :=
          by decide
        have inj : Function.Injective w.toFun := Function.LeftInverse.injective w.left_inv
        obtain ⟨l,h0,h1,h2⟩ := h (w.toFun 0) (w.toFun 1) (w.toFun 2)
          (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
        have e : w.toFun = (s3Perm l).toFun := by
          funext i
          fin_cases i
          · exact h0.symm
          · exact h1.symm
          · exact h2.symm
        have ei : w.invFun = (s3Perm l).invFun := by
          funext i
          apply inj
          rw [w.right_inv,e,(s3Perm l).right_inv]
        refine ⟨l,?_⟩
        generalize s3Perm l = v at e ei ⊢
        cases w; cases v
        simp only [Perm.mk.injEq]
        exact ⟨e,ei⟩
      let E (a b : Fin 3) (p q : OMA.S_mo_286122.Poly 3) := RootDivides a b (polySub p q)
      have same (a b p) : E a b p p := ⟨polyZero,fun x => by rw [sub,z,mul_zero,sub_self]⟩
      have flip {a b p q} (h : E a b p q) : E b a q p := by
        obtain ⟨u,hu⟩ := h
        refine ⟨u,fun x => ?_⟩
        specialize hu x
        rw [sub] at hu ⊢
        linear_combination -hu
      have e101 : E 0 1 polyZero (polyRoot 1 0) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e202 : E 1 2 polyZero (polyRoot 2 1) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e113 : E 0 2 (polyRoot 1 0) (polyRoot 1 2) := by
        refine ⟨(polySub polyZero polyOne),fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e313 : E 0 2 polyZero (polyRoot 2 0) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e224 : E 0 2 (polyRoot 2 1) (polyRoot 0 1) := by
        refine ⟨(polySub polyZero polyOne),fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e424 : E 0 2 polyZero (polyRoot 2 0) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e135 : E 1 2 (polyRoot 1 2) polyZero := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e335 : E 1 2 (polyRoot 2 0) (polyRoot 1 0) := by
        refine ⟨(polySub polyZero polyOne),fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e435 : E 1 2 polyZero (polyRoot 2 1) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e535 : E 1 2 polyZero (polyMul (polyRoot 2 1) (polyRoot 1 0)) := by
        refine ⟨(polyRoot 1 0),fun x => ?_⟩
        simp only [sub,root,z,mul]
        ring
      have e245 : E 0 1 (polyRoot 0 1) polyZero := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e345 : E 0 1 polyZero (polyRoot 1 0) := by
        refine ⟨polyOne,fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e445 : E 0 1 (polyRoot 2 0) (polyRoot 2 1) := by
        refine ⟨(polySub polyZero polyOne),fun x => ?_⟩
        simp only [sub,root,z,o]
        ring
      have e545 : E 0 1 polyZero (polyMul (polyRoot 2 1) (polyRoot 1 0)) := by
        refine ⟨(polyRoot 2 1),fun x => ?_⟩
        simp only [sub,root,z,mul]
        ring
      intro k w i j hi hj
      obtain ⟨l,rfl⟩ := rep w
      have adj : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
        have h : ∀ a b : Fin 3, a.val < b.val → b.val ≤ (hPerm3.val a).val →
            (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by decide
        exact h i j hi hj
      clear hi hj
      fin_cases k <;> fin_cases l <;> rcases adj with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact same 0 1 polyOne
      · exact same 1 2 polyOne
      · exact same 1 0 polyOne
      · exact same 0 2 polyOne
      · exact same 0 2 polyOne
      · exact same 2 1 polyOne
      · exact same 1 2 polyOne
      · exact same 2 0 polyOne
      · exact same 2 0 polyOne
      · exact same 0 1 polyOne
      · exact same 2 1 polyOne
      · exact same 1 0 polyOne
      · exact e101
      · exact same 1 2 polyZero
      · exact flip e101
      · exact e113
      · exact same 0 2 polyZero
      · exact same 2 1 polyZero
      · exact e135
      · exact flip e113
      · exact same 2 0 polyZero
      · exact same 0 1 polyZero
      · exact flip e135
      · exact same 1 0 polyZero
      · exact same 0 1 polyZero
      · exact e202
      · exact same 1 0 polyZero
      · exact same 0 2 polyZero
      · exact e224
      · exact flip e202
      · exact same 1 2 polyZero
      · exact same 2 0 polyZero
      · exact flip e224
      · exact e245
      · exact same 2 1 polyZero
      · exact flip e245
      · exact same 0 1 polyZero
      · exact same 1 2 polyZero
      · exact same 1 0 polyZero
      · exact e313
      · exact same 0 2 polyZero
      · exact same 2 1 polyZero
      · exact e335
      · exact flip e313
      · exact same 2 0 polyZero
      · exact e345
      · exact flip e335
      · exact flip e345
      · exact same 0 1 polyZero
      · exact same 1 2 polyZero
      · exact same 1 0 polyZero
      · exact same 0 2 polyZero
      · exact e424
      · exact same 2 1 polyZero
      · exact e435
      · exact same 2 0 polyZero
      · exact flip e424
      · exact e445
      · exact flip e435
      · exact flip e445
      · exact same 0 1 polyZero
      · exact same 1 2 polyZero
      · exact same 1 0 polyZero
      · exact same 0 2 polyZero
      · exact same 0 2 polyZero
      · exact same 2 1 polyZero
      · exact e535
      · exact same 2 0 polyZero
      · exact same 2 0 polyZero
      · exact e545
      · exact flip e535
      · exact flip e545
    · intro c x h01 h12 h02 h k
      have nz (i : Fin 6) : polyEval (bbClass3 i (s3Perm i)) x ≠ 0 := by
        fin_cases i
        · exact one_ne_zero
        · exact ne_of_eq_of_ne (root 1 0 x) (sub_ne_zero.mpr h01.symm)
        · exact ne_of_eq_of_ne (root 2 1 x) (sub_ne_zero.mpr h12.symm)
        · exact ne_of_eq_of_ne (root 2 0 x) (sub_ne_zero.mpr h02.symm)
        · exact ne_of_eq_of_ne (root 2 0 x) (sub_ne_zero.mpr h02.symm)
        · change polyEval (polyMul (polyRoot 2 1) (polyRoot 1 0)) x ≠ 0
          rw [mul,root,root]
          exact mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h01.symm)
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        let f (i) := polyEval (c i) x * polyEval (bbClass3 i (s3Perm k)) x
        have off (i) (hi : i ≠ k) : f i = 0 := by
          unfold f
          rcases lt_or_gt_of_ne hi with a|a
          · rw [ih i a,zero_mul]
          · rw [tri _ _ a,z,mul_zero]
        have eq : f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) = 0 := by
          have a := h k x
          unfold bbLinComb3 at a
          rw [show List.finRange 6 = [0,1,2,3,4,5] by decide] at a
          simp only [List.foldr,add,mul,z] at a
          exact a
        apply (mul_eq_zero.mp (show f k = 0 from ?_)).resolve_right (nz k)
        have aux : ∀ (l : Fin 6) (g : Fin 6 → ℤ), (∀ i, i ≠ l → g i = 0) →
            g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + 0))))) = 0 → g l = 0 := by
          intro l g ho he
          fin_cases l
          · rw [ho 1 (by decide),ho 2 (by decide),ho 3 (by decide),ho 4 (by decide),ho 5 (by decide)] at he
            change g 0 = 0
            simpa using he
          · rw [ho 0 (by decide),ho 2 (by decide),ho 3 (by decide),ho 4 (by decide),ho 5 (by decide)] at he
            change g 1 = 0
            simpa using he
          · rw [ho 0 (by decide),ho 1 (by decide),ho 3 (by decide),ho 4 (by decide),ho 5 (by decide)] at he
            change g 2 = 0
            simpa using he
          · rw [ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 4 (by decide),ho 5 (by decide)] at he
            change g 3 = 0
            simpa using he
          · rw [ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide),ho 5 (by decide)] at he
            change g 4 = 0
            simpa using he
          · rw [ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide),ho 4 (by decide)] at he
            change g 5 = 0
            simpa using he
        exact aux k f off eq
  · refine ⟨by decide,?_⟩
    intro h
    obtain ⟨u,hu⟩ := h (s3Perm 3) 0 2 (by decide) (by decide)
    specialize hu (fun i : Fin 3 => if i.val = 2 then (1 : ℤ) else 0)
    change (1 : ℤ) = (0 - 0) * polyEval u (fun i : Fin 3 => if i.val = 2 then (1 : ℤ) else 0) at hu
    norm_num at hu
