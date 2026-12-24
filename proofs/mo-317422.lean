import OMAStatements.S_mo_317422

namespace OMA.RankEx

abbrev Letter := Fin 2 × Fin 3
abbrev A := FreeAlgebra ℚ Letter
abbrev x : Letter → A := FreeAlgebra.ι ℚ

def aug : A →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ (fun _ : Letter => 0)
def cst : A →+* A := (algebraMap ℚ A).comp aug.toRingHom

noncomputable def probe (l : Letter) : A →ₐ[ℚ] Matrix (Fin 2) (Fin 2) A :=
  FreeAlgebra.lift ℚ (fun t => !![0, if t = l then 1 else 0; 0, x t])

theorem probe_diag (l : Letter) (a : A) :
    probe l a 0 0 = cst a ∧ probe l a 1 0 = 0 ∧ probe l a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [probe, cst, aug, Algebra.algebraMap_eq_smul_one]
  | grade1 t => simp [probe, cst, aug]
  | add a b ha hb => simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  | mul a b ha hb =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

noncomputable def cut (l : Letter) : A →+ A where
  toFun a := probe l a 0 1
  map_zero' := by simp
  map_add' := by simp

theorem cut_mul (l : Letter) (a b : A) :
    cut l (a * b) = cst a * cut l b + cut l a * b := by
  change probe l (a * b) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (probe_diag l a).1,
    (probe_diag l b).2.2]
  rfl

theorem cut_x_mul (l t : Letter) (a : A) :
    cut l (x t * a) = if t = l then a else 0 := by
  rw [cut_mul]
  by_cases h : t = l <;> simp [cst, aug, cut, probe, h]

theorem base_inj (z : Fin 3 → A) (h : ∑ j, x (0,j) * z j = 0) : z = 0 := by
  funext j
  have e := congrArg (cut (0,j)) h
  simpa [map_sum, cut_x_mul] using e

abbrev V := A × A
abbrev Rel (w : V) : Submodule A V := Submodule.span A {w}
abbrev Q (w : V) := V ⧸ Rel w
abbrev q (w : V) : V →ₗ[A] Q w := (Rel w).mkQ
abbrev W := ∀ w : V, Q w

def cstOp : Aᵐᵒᵖ →+* A where
  toFun a := cst a.unop
  map_zero' := map_zero cst
  map_one' := map_one cst
  map_add' a b := map_add cst a.unop b.unop
  map_mul' a b := by
    change cst (b.unop * a.unop) = _
    rw [map_mul]
    exact Algebra.commutes (aug b.unop) (cst a.unop)

noncomputable instance : Module Aᵐᵒᵖ W := Module.compHom W cstOp

instance : SMulCommClass A Aᵐᵒᵖ W where
  smul_comm a b z := by
    change a • (cst b.unop • z) = cst b.unop • (a • z)
    rw [← mul_smul, ← mul_smul]
    exact congrArg (fun t : A => t • z) (Algebra.commutes (aug b.unop) a).symm

abbrev R := TrivSqZeroExt A W

noncomputable def cutV (l : Letter) : V →+ V := (cut l).prodMap (cut l)

theorem cutV_smul (l : Letter) (a : A) (v : V) :
    cutV l (a • v) = cst a • cutV l v + cut l a • v := by
  exact Prod.ext (cut_mul l a v.1) (cut_mul l a v.2)

theorem cutV_x (l t : Letter) (v : V) :
    cutV l (x t • v) = if t = l then v else 0 := by
  by_cases h : t = l <;> apply Prod.ext <;> simp [cutV, cut_x_mul, h, smul_eq_mul]

theorem q_zero (w v : V) : q w v = 0 ↔ v ∈ Rel w :=
  Submodule.Quotient.mk_eq_zero (Rel w)

theorem q_self (w : V) : q w w = 0 := (q_zero w w).mpr (Submodule.subset_span (by simp))

theorem quot_inj (w : V) (z : Fin 3 → Q w)
    (h : ∀ i : Fin 2, ∑ j, x (i,j) • z j = 0) : z = 0 := by
  classical
  have hs (j) : ∃ v, q w v = z j := (Submodule.mkQ_surjective _) _
  choose v hv using hs
  have hr (i : Fin 2) : ∃ d : A, d • w = ∑ j, x (i,j) • v j := by
    apply Submodule.mem_span_singleton.mp
    apply (q_zero w _).mp
    simpa [map_sum, hv] using h i
  choose d hd using hr
  have hc (i k : Fin 2) (j : Fin 3) :
      (if i = k then z j else 0) = cst (d i) • q w (cutV (k,j) w) := by
    have e := congrArg (fun a => q w (cutV (k,j) a)) (hd i).symm
    change q w (cutV (k,j) (∑ t, x (i,t) • v t)) = q w (cutV (k,j) (d i • w)) at e
    rw [cutV_smul, map_add, map_smul, map_smul, q_self, smul_zero, add_zero] at e
    by_cases hik : i = k
    · subst k
      simpa [map_sum, cutV_x, hv] using e
    · simpa [map_sum, cutV_x, Prod.mk.injEq, hik] using e
  funext j
  by_cases h0 : aug (d 0) = 0
  · simpa [cst, h0] using hc 0 0 j
  · have e : cst (d 0) • q w (cutV (1,j) w) = 0 := by
      simpa using (hc 0 1 j).symm
    have e' := congrArg (fun z : Q w => (algebraMap ℚ A (aug (d 0))⁻¹) • z) e
    have hz : q w (cutV (1,j) w) = 0 := by
      simpa [smul_smul, cst, ← map_mul, inv_mul_cancel₀ h0] using e'
    simpa [hz] using hc 1 1 j

theorem q_basis (w : V) : ¬ (q w (1,0) = 0 ∧ q w (0,1) = 0) := by
  rintro ⟨h0,h1⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((q_zero w _).mp h0)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ((q_zero w _).mp h1)
  have e0 : aug a * aug w.1 = 1 := by
    simpa [smul_eq_mul] using congrArg (fun v : V => aug v.1) ha
  have e1 : aug a * aug w.2 = 0 := by
    simpa [smul_eq_mul] using congrArg (fun v : V => aug v.2) ha
  have e2 : aug b * aug w.2 = 1 := by
    simpa [smul_eq_mul] using congrArg (fun v : V => aug v.2) hb
  rcases mul_eq_zero.mp e1 with h | h
  · simp [h] at e0
  · simp [h] at e2

theorem row_kernel (a b : R) : ∃ p r : R, a * p + b * r = 0 ∧ ¬ (p = 0 ∧ r = 0) := by
  classical
  let w : V := (a.fst, b.fst)
  let p : W := Pi.single w (q w (1,0))
  let r : W := Pi.single w (q w (0,1))
  refine ⟨TrivSqZeroExt.inr p, TrivSqZeroExt.inr r, ?_, ?_⟩
  · apply TrivSqZeroExt.ext
    · simp
    · change a.fst • p + cst 0 • a.snd + (b.fst • r + cst 0 • b.snd) = (0 : W)
      have zs (u : W) : cst (0 : A) • u = 0 :=
        (congrArg (fun a : A => a • u) (map_zero cst)).trans (zero_smul A u)
      rw [zs a.snd, zs b.snd, add_zero, add_zero]
      funext v
      change a.fst • p v + b.fst • r v = 0
      by_cases h : v = w
      · subst v
        have hw : a.fst • ((1,0) : V) + b.fst • ((0,1) : V) = w := by
          apply Prod.ext <;> simp [w, smul_eq_mul]
        simp only [p, r, Pi.single_eq_same]
        rw [← map_smul, ← map_smul, ← map_add, hw, q_self]
      · simp [p, r, Pi.single_eq_of_ne h]
  · rintro ⟨hp,hr⟩
    apply q_basis w
    constructor
    · simpa [p] using congrArg (fun z : R => z.snd w) hp
    · simpa [r] using congrArg (fun z : R => z.snd w) hr

noncomputable def big : (Fin 3 → R) →ₗ[Rᵐᵒᵖ] (Fin 2 → R) where
  toFun z i := ∑ j, TrivSqZeroExt.inl (x (i,j)) * z j
  map_add' a b := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    funext i
    change ∑ j, (TrivSqZeroExt.inl (x (i,j)) : R) * (b j * a.unop) =
      (∑ j, (TrivSqZeroExt.inl (x (i,j)) : R) * b j) * a.unop
    simp [Finset.sum_mul, mul_assoc]

theorem big_zero (z : Fin 3 → R) (h : big z = 0) : z = 0 := by
  have ha : (fun j => (z j).fst) = 0 := by
    apply base_inj
    have e := congrArg (fun u : Fin 2 → R => (u 0).fst) h
    simpa [big, TrivSqZeroExt.fst_sum] using e
  have hb (w : V) : (fun j => (z j).snd w) = 0 := by
    apply quot_inj
    intro i
    have e := congrArg (fun u : Fin 2 → R => (u i).snd w) h
    simpa [big, TrivSqZeroExt.snd_sum, Finset.sum_apply] using e
  funext j
  apply TrivSqZeroExt.ext
  · exact congrFun ha j
  · funext w
    exact congrFun (hb w) j

theorem big_inj : Function.Injective big := by
  intro a b h
  apply sub_eq_zero.mp
  apply big_zero
  rw [map_sub, h, sub_self]

theorem small_no : ¬ ∃ f : (Fin 2 → R) →ₗ[Rᵐᵒᵖ] R, Function.Injective f := by
  rintro ⟨f,hf⟩
  let e0 : Fin 2 → R := ![1,0]
  let e1 : Fin 2 → R := ![0,1]
  obtain ⟨p,r,hr,hn⟩ := row_kernel (f e0) (f e1)
  let v : Fin 2 → R := ![p,r]
  have hv : v = MulOpposite.op p • e0 + MulOpposite.op r • e1 := by
    funext i
    fin_cases i <;> simp [v, e0, e1, MulOpposite.smul_eq_mul_unop]
  have h : f v = 0 := by
    rw [hv, map_add, LinearMap.map_smul, LinearMap.map_smul]
    exact hr
  have hz : v = 0 := hf (h.trans f.map_zero.symm)
  apply hn
  exact ⟨congrFun hz 0, congrFun hz 1⟩

theorem not_one : ¬ OMA.S_mo_317422.RightMonoSucc R 1 := by
  rintro ⟨f, hf⟩
  apply small_no
  let g : (Fin 2 → R) →ₗ[Rᵐᵒᵖ] R :=
    { toFun := fun v => f v 0
      map_add' := fun a b => congrFun (map_add f a b) 0
      map_smul' := fun a b => congrFun (f.map_smul a b) 0 }
  refine ⟨g, ?_⟩
  intro a b h
  apply hf
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

end OMA.RankEx

theorem OMA.solution : type_of% @OMA.S_mo_317422.main := by
  exact ⟨OMA.RankEx.R, inferInstance, OMA.RankEx.not_one, 2, by omega,
    OMA.RankEx.big, OMA.RankEx.big_inj⟩
