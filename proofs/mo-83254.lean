import OMAStatements.S_mo_83254
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic

open MO83254 LinearAlgebra
namespace OMA.P_mo_83254

@[simp] lemma lift_c {E B : Type} [Ring E] [Algebra ℂ E] [Ring B] [Algebra ℂ B]
    (f : E →ₐ[ℂ] B) (t : B) (a : E) : gpLift f t (coeff E a) = f a := by
  change ((FreeProduct.lift ℂ (Factors E) (factorMaps f t)).comp (FreeProduct.ι ℂ (Factors E) false)) a = f a
  rw [FreeProduct.lift_comp_ι]
  rfl

@[simp] lemma lift_x {E B : Type} [Ring E] [Algebra ℂ E] [Ring B] [Algebra ℂ B]
    (f : E →ₐ[ℂ] B) (t : B) : gpLift f t (x E) = t := by
  unfold x scalarPoly gpLift
  change ((FreeProduct.lift ℂ (Factors E) (factorMaps f t)).comp (FreeProduct.ι ℂ (Factors E) true)) Polynomial.X = t
  rw [FreeProduct.lift_comp_ι]
  exact Polynomial.aeval_X t

@[simp] lemma eval_c {E : Type} [Ring E] [Algebra ℂ E] (t a : E) : eval t (coeff E a) = a :=
  lift_c (AlgHom.id ℂ E) t a

@[simp] lemma eval_x {E : Type} [Ring E] [Algebra ℂ E] (t : E) : eval t (x E) = t :=
  lift_x (AlgHom.id ℂ E) t

lemma c_inj (E : Type) [Ring E] [Algebra ℂ E] : Function.Injective (coeff E) := by
  intro a b h
  simpa only [eval_c] using congrArg (eval (0 : E)) h

section End
variable (W : Type) [Ring W] [Algebra ℂ W] [Nontrivial W]
abbrev V := ℕ → W
abbrev E := Module.End ℂ (V W)
noncomputable abbrev C := coeff (E W)
noncomputable abbrev X := x (E W)

noncomputable def r (i : Fin 3) : E W where
  toFun v k := v (3*k+i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def s (i : Fin 3) : E W where
  toFun v k := if k % 3 = i.val then v (k / 3) else 0
  map_add' v w := by ext k; dsimp; split <;> simp
  map_smul' z v := by ext k; dsimp; split <;> simp

lemma rs (i j : Fin 3) : r W i * s W j = if i = j then 1 else 0 := by
  classical
  have hi := i.isLt
  have hm (k : ℕ) : (3*k+i.val)%3 = i.val := by omega
  have hd (k : ℕ) : (3*k+i.val)/3 = k := by omega
  by_cases h : i = j
  · subst j; ext v k; simp [r, s, Module.End.mul_apply, hm, hd]
  · have hv : i.val ≠ j.val := fun h' => h (Fin.ext h')
    ext v k; simp [r, s, Module.End.mul_apply, hm, hd, h, hv]

lemma rn (i : Fin 3) : r W i ≠ 0 := by
  intro h; have := rs W i i; simp [h] at this

lemma sn (i : Fin 3) : s W i ≠ 0 := by
  intro h; have := rs W i i; simp [h] at this

lemma nonconst (a b c : E W) (hb : b ≠ 0) (hc : c ≠ 0) (d : E W) :
    C W a + C W b * X W * C W c ≠ C W d := by
  intro h
  have he (t : E W) : a + b*t*c = d := by simpa only [map_add,map_mul,eval_c,eval_x] using congrArg (eval t) h
  have had : a = d := by simpa using he 0
  obtain ⟨u, hu⟩ : ∃ u, b u ≠ 0 := by
    by_contra! hn; exact hb (LinearMap.ext hn)
  obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
    by_contra! hn; exact hc (LinearMap.ext hn)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have hz : b * l.smulRight u * c = 0 := by simpa [← had] using he (l.smulRight u)
  exact hu (by simpa [Module.End.mul_apply, LinearMap.smulRight_apply, hl] using LinearMap.congr_fun hz v)

def Raw (g : GP (E W)) : Prop := ∃ a b c : E W, g = C W a + C W b * X W * C W c
def Good (g : GP (E W)) : Prop := ∃ a b c : E W,
  b ≠ 0 ∧ c ≠ 0 ∧ g = C W a + C W b * X W * C W c ∧ ∀ d : E W, g ≠ C W d

def P : Submonoid (GP (E W)) where
  carrier := {f | ∃ fs : List (GP (E W)), fs.prod = f ∧ ∀ g ∈ fs, Good W g}
  one_mem' := ⟨[], by simp⟩
  mul_mem' := by
    rintro a b ⟨l, rfl, hl⟩ ⟨m, rfl, hm⟩
    exact ⟨l++m, List.prod_append, fun g hg => (List.mem_append.mp hg).elim (hl g) (hm g)⟩

lemma good_mem {g : GP (E W)} (hg : Good W g) : g ∈ P W :=
  ⟨[g], by simp, by simpa⟩

lemma c_mem (a : E W) : C W a ∈ P W := by
  let b := C W (a * r W 0) + C W 1 * X W * C W (r W 2)
  let c := C W (s W 0) + C W (s W 1) * X W * C W 1
  have hr (i j : Fin 3) : C W (r W i) * C W (s W j) = if i = j then 1 else 0 := by
    rw [← map_mul, rs]; split <;> simp
  have he : b*c = C W a := by
    have h00 : C W (r W 0) * C W (s W 0) = 1 := by rw [hr,if_pos rfl]
    have h01 : C W (r W 0) * C W (s W 1) = 0 := by rw [hr,if_neg (by decide)]
    have h20 : C W (r W 2) * C W (s W 0) = 0 := by rw [hr,if_neg (by decide)]
    have h21 : C W (r W 2) * C W (s W 1) = 0 := by rw [hr,if_neg (by decide)]
    simp only [b,c,map_mul,map_one,mul_add,add_mul,mul_assoc,one_mul,mul_one,
      ← mul_assoc (C W (r W _)) (C W (s W _)),h00,h01,h20,h21,zero_mul,mul_zero,zero_add,add_zero]
  rw [← he]
  exact (P W).mul_mem (good_mem W ⟨_,_,_,one_ne_zero,rn W 2,rfl,nonconst W _ _ _ one_ne_zero (rn W 2)⟩)
    (good_mem W ⟨_,_,_,sn W 1,one_ne_zero,rfl,nonconst W _ _ _ (sn W 1) one_ne_zero⟩)

lemma raw_mem {g : GP (E W)} (hg : Raw W g) : g ∈ P W := by
  obtain ⟨a,b,c,rfl⟩ := hg
  by_cases hb : b = 0
  · simpa [hb] using c_mem W a
  by_cases hc : c = 0
  · simpa [hc] using c_mem W a
  exact good_mem W ⟨a,b,c,hb,hc,rfl,nonconst W a b c hb hc⟩

set_option maxHeartbeats 1000000 in
lemma add_mem {f g : GP (E W)} (hf : f ∈ P W) (hg : g ∈ P W) : f+g ∈ P W := by
  classical
  let S (i : Fin 3) := C W (s W i)
  let R (i : Fin 3) := C W (r W i)
  have hr (i j : Fin 3) : R i * S j = if i = j then 1 else 0 := by
    dsimp [R,S]; rw [← map_mul, rs]; split <;> simp
  have hs (i j : Fin 3) (hij : i ≠ j) (z : GP (E W)) (hz : z ∈ P W) :
      S i*z*R i + S j*R j ∈ P W := by
    obtain ⟨l,rfl,hl⟩ := hz
    induction l with
    | nil =>
      simp only [List.prod_nil, mul_one]
      rw [← map_mul, ← map_mul, ← map_add]
      exact c_mem W _
    | cons a l ih =>
      have ha : a ∈ l.cons a := by simp
      obtain ⟨d,b,c,_,_,h,_⟩ := hl a ha
      have hm : S i*a*R i + S j*R j ∈ P W := by
        apply raw_mem W
        refine ⟨s W i*d*r W i+s W j*r W j, s W i*b,c*r W i,?_⟩
        simp only [S,R,h,map_add,map_mul,mul_add,add_mul,mul_assoc]
        rw [add_right_comm]
      have ht := ih (fun u hu => hl u (by simp [hu]))
      have he : (S i*a*R i+S j*R j)*(S i*l.prod*R i+S j*R j) =
          S i*(a*l.prod)*R i+S j*R j := by
        simp only [add_mul,mul_add,mul_assoc,← mul_assoc (R _) (S _),hr,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),one_mul,zero_mul,mul_zero,zero_add,add_zero,if_true]
      rw [List.prod_cons,← he]
      exact (P W).mul_mem hm ht
  have he : (R 0+R 1)*(S 0*f*R 0+S 1*R 1)*(S 1*g*R 1+S 0*R 0)*(S 0+S 1) = f+g := by
    simp only [add_mul,mul_add,mul_assoc,← mul_assoc (R _) (S _),hr]
    norm_num
  rw [← he]
  exact (P W).mul_mem ((P W).mul_mem ((P W).mul_mem (by
    rw [← map_add]; exact c_mem W _) (hs 0 1 (by decide) _ hf))
    (hs 1 0 (by decide) _ hg)) (by rw [← map_add]; exact c_mem W _)

set_option maxHeartbeats 1000000 in
lemma all_mem (f : GP (E W)) : f ∈ P W := by
  have hscalar (z : ℂ) : algebraMap ℂ (GP (E W)) z ∈ P W := by
    rw [← (C W).commutes]; exact c_mem W _
  have hx : X W ∈ P W := raw_mem W ⟨0,1,1,by simp⟩
  have hp (p : Polynomial ℂ) : scalarPoly (E W) p ∈ P W := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [show Polynomial.C a = algebraMap ℂ (Polynomial ℂ) a from rfl, AlgHom.commutes]
      exact hscalar a
    | add p q hp hq => rw [map_add]; exact add_mem W hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact (P W).mul_mem ih hx
  let π := FreeProduct.mkAlgHom ℂ (Factors (E W))
  have hπ : Function.Surjective π := RingCon.mkₐ_surjective _
  obtain ⟨z,rfl⟩ := hπ f
  induction z using TensorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes]; exact hscalar a
  | mul a b ha hb => rw [map_mul]; exact (P W).mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem W ha hb
  | ι z =>
    refine DirectSum.induction_on z ?_ ?_ ?_
    · rw [map_zero,map_zero]; simpa using c_mem W 0
    · intro i a
      change π (TensorAlgebra.ι ℂ (DirectSum.lof ℂ Bool (Factors (E W)) i a)) ∈ P W
      have he : π (TensorAlgebra.ι ℂ (DirectSum.lof ℂ Bool (Factors (E W)) i a)) =
          FreeProduct.ι ℂ (Factors (E W)) i a := by
        rw [FreeProduct.ι]
        rfl
      rw [he]
      cases i with
      | false => exact c_mem W a
      | true => exact hp a
    · intro a b ha hb
      rw [map_add,map_add]; exact add_mem W ha hb

end End

noncomputable def rep (n : ℕ) : GP (Mat n) →ₐ[ℂ] CoeffEnd n where
  toFun a :=
    { toFun := fun v k => a * v k
      map_add' := fun v w => by ext k; simp [mul_add]
      map_smul' := fun z v => by ext k; simp [Algebra.mul_smul_comm] }
  map_one' := by ext v k; simp
  map_mul' := fun a b => by ext v k; simp [Module.End.mul_apply,mul_assoc]
  map_zero' := by ext v k; simp
  map_add' := fun a b => by ext v k; simp [add_mul]
  commutes' := fun z => by ext v k; simp [Algebra.smul_def]

lemma rep_inj (n : ℕ) : Function.Injective (rep n) := by
  intro a b h
  simpa [rep] using congrFun (LinearMap.congr_fun h (fun _ => 1)) 0

end OMA.P_mo_83254

open OMA.P_mo_83254
theorem OMA.solution : type_of% @OMA.S_mo_83254.main := by
  intro n
  letI : Nontrivial (GP (Mat n)) := (c_inj (Mat n)).nontrivial
  let i := (rep n).comp (coeff (Mat n))
  refine ⟨i,(rep_inj n).comp (c_inj _),?_,?_,?_⟩
  · have h : (eval (rep n (x (Mat n)))).comp (gpMap i) = rep n := by
      apply (FreeProduct.lift ℂ (Factors (Mat n))).symm.injective
      funext j
      cases j with
      | false =>
        apply AlgHom.ext
        intro a
        change eval (rep n (x (Mat n))) (gpMap i (coeff (Mat n) a)) = rep n (coeff (Mat n) a)
        rw [gpMap,lift_c,AlgHom.comp_apply,eval_c]
        rfl
      | true =>
        apply Polynomial.algHom_ext
        change eval (rep n (x (Mat n))) (gpMap i (x (Mat n))) = rep n (x (Mat n))
        rw [gpMap,lift_x,eval_x]
    intro a b hab
    apply rep_inj n
    exact DFunLike.congr_fun h a ▸ DFunLike.congr_fun h b ▸ congrArg (eval (rep n (x (Mat n)))) hab
  · intro a
    constructor
    · intro h
      rw [Subring.mem_center_iff]
      intro t
      simpa only [map_mul,eval_c,eval_x] using (congrArg (eval t) h.eq).symm
    · intro h
      obtain ⟨z,hz,ha⟩ := Module.End.mem_center_iff.mp (show a ∈ Set.center (CoeffEnd n) from h)
      have he : a = algebraMap ℂ (CoeffEnd n) z := by
        rw [ha]; ext v k; rfl
      rw [he, (coeff (CoeffEnd n)).commutes]
      exact Algebra.commutes _ _
  · intro f
    exact all_mem (GP (Mat n)) f
