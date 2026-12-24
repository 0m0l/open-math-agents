import OMAStatements.S_mo_495968
import Mathlib

open OMA.S_mo_495968 MulOpposite
open scoped TensorProduct
noncomputable section
namespace WeylProof
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {x d : D}

def Gen (K : Type) [Field K] {D : Type} [Ring D] [Algebra K D] (x d : D) : Prop :=
  ∀ P : D → Prop, P 1 → (∀ a b, P a → P b → P (a+b)) →
    (∀ (c : K) a, P a → P (c • a)) →
    (∀ a, P a → P (a*x)) → (∀ a, P a → P (a*d)) → ∀ a, P a

lemma gen (e : D ≃ₐ[K] weylAlgebra K) :
    Gen K (e.symm (weylX K)) (e.symm (weylD K)) := by
  intro P one add sm X Y a
  suffices ∀ b : weylAlgebra K, ∀ t, P t → P (t * e.symm b) by
    simpa using this (e a) 1 one
  rintro ⟨b,h⟩
  change b ∈ Algebra.adjoin K ({mulXOp K, Polynomial.derivative} :
    Set (Module.End K (Polynomial K))) at h
  induction h using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with rfl | hb
    · exact X
    · obtain rfl := Set.mem_singleton_iff.mp hb
      exact Y
  | algebraMap c =>
    intro t ht
    change P (t * e.symm (algebraMap K (weylAlgebra K) c))
    simpa [Algebra.commutes, Algebra.smul_def] using sm c t ht
  | add a b ha hb ia ib =>
    intro t ht
    change P (t * e.symm (⟨a,ha⟩ + ⟨b,hb⟩))
    rw [map_add, mul_add]
    exact add _ _ (ia t ht) (ib t ht)
  | mul a b ha hb ia ib =>
    intro t ht
    change P (t * e.symm (⟨a,ha⟩ * ⟨b,hb⟩))
    rw [map_mul, ← mul_assoc]
    exact ib _ (ia t ht)

lemma rel (e : D ≃ₐ[K] weylAlgebra K) :
    e.symm (weylD K) * e.symm (weylX K) - e.symm (weylX K) * e.symm (weylD K) = 1 := by
  apply e.injective
  simp only [map_sub,map_mul,map_one,AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  change Polynomial.derivative (Polynomial.X * p) - Polynomial.X * Polynomial.derivative p = p
  simp [Polynomial.derivative_mul]

lemma move (h : d*x-x*d=1) (n : ℕ) :
    d^n*x = x*d^n + n • d^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using sub_eq_iff_eq_add'.mp h
    | succ n =>
      rw [pow_succ' d (n+1), mul_assoc, ih, mul_add, ← mul_assoc, sub_eq_iff_eq_add'.mp h]
      simp only [Nat.succ_sub_one, succ_nsmul]
      rw [add_mul, one_mul, mul_assoc x, add_assoc, add_comm (d^(n+1))]
      simp only [mul_add,mul_smul_comm,← pow_succ' d n,add_assoc]
def m (x d : D) (p : ℕ × ℕ) := x^p.1*d^p.2

lemma mx (h : d*x-x*d=1) (i j : ℕ) :
    m x d (i,j)*x = m x d (i+1,j) + j • m x d (i,j-1) := by
  simp only [m, mul_assoc, move h, mul_add, mul_smul_comm, pow_succ x]

lemma md (i j : ℕ) : m x d (i,j)*d = m x d (i,j+1) := by
  simp [m,pow_succ,mul_assoc]

lemma spanning (g : Gen K x d) (h : d*x-x*d=1) :
    Submodule.span K (Set.range (m x d)) = ⊤ := by
  let S := Submodule.span K (Set.range (m x d))
  have mem (i j) : m x d (i,j) ∈ S := Submodule.subset_span ⟨_,rfl⟩
  apply eq_top_iff.mpr
  intro a _
  refine g (· ∈ S) (by simpa [m] using mem 0 0) (fun _ _ => S.add_mem)
    (fun c _ => S.smul_mem c) ?_ ?_ a
  · intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hb
      rw [mx h]
      exact S.add_mem (mem _ _) (by rw [← Nat.cast_smul_eq_nsmul K]; exact S.smul_mem _ (mem _ _))
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact S.smul_mem c ha
  · intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hb
      rw [md]
      exact mem _ _
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact S.smul_mem c ha

lemma eig (h : d*x-x*d=1) (i j : ℕ) :
    (m x d (i,j)*x-x*m x d (i,j))*d = j • m x d (i,j) := by
  rw [mx h, show x*m x d (i,j) = m x d (i+1,j) by simp [m,pow_succ' x,mul_assoc],
    add_sub_cancel_left, smul_mul_assoc, md]
  cases j <;> simp

lemma flipRel (h : d*x-x*d=1) : op x * op d - op d * op x = 1 := by
  simpa using congrArg op h

lemma eig' (h : d*x-x*d=1) (i j : ℕ) :
    x*(d*m x d (i,j)-m x d (i,j)*d) = i • m x d (i,j) := by
  simpa [m, Nat.cast_comm] using congrArg unop (eig (flipRel h) j i)

lemma cancelN (K : Type) [Field K] [CharZero K] [Algebra K D] (n : ℕ) {a : D}
    (h : (n+1) • a = 0) : a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

include K in
lemma nz [CharZero K] [Nontrivial D] (h : d*x-x*d=1) (p : ℕ × ℕ) :
    m x d p ≠ 0 := by
  obtain ⟨i,j⟩ := p
  induction j with
  | succ j ih =>
    intro he
    have H := mx h i (j+1)
    rw [show m x d (i+1,j+1) = x*m x d (i,j+1) by simp [m,pow_succ' x,mul_assoc],
      he,mul_zero,zero_mul,zero_add] at H
    exact ih (cancelN K _ H.symm)
  | zero =>
    induction i with
    | zero => simp [m]
    | succ i ih =>
      intro he
      have H := move (flipRel h) (i+1)
      simp [m] at he ih
      rw [← op_pow, he, op_zero,zero_mul,mul_zero,zero_add] at H
      apply ih
      apply op_injective
      rw [op_zero,op_pow]
      exact cancelN K _ H.symm

lemma indep [CharZero K] [Nontrivial D] (h : d*x-x*d=1) :
    LinearIndependent K (m x d) := by
  let L : D →ₗ[K] D := LinearMap.mulLeft K x ∘ₗ
    (LinearMap.mulLeft K d - LinearMap.mulRight K d)
  let R : D →ₗ[K] D := LinearMap.mulRight K d ∘ₗ
    (LinearMap.mulRight K x - LinearMap.mulLeft K x)
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro f hf
    have aux (T : D →ₗ[K] D) (v : ℕ × ℕ → ℕ)
        (ht : ∀ q, T (m x d q) = v q • m x d q) :
        ∀ q ∈ s, f q = 0 ∨ v q = v p := by
      have hh := congrArg (T - (v p : K) • (LinearMap.id : D →ₗ[K] D)) hf
      have eq (q) : (T - (v p : K) • (LinearMap.id : D →ₗ[K] D)) (f q • m x d q) =
          (f q * ((v q : K) - v p)) • m x d q := by
        rw [map_smul,LinearMap.sub_apply,ht,LinearMap.smul_apply,LinearMap.id_apply,
          mul_smul,sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      rw [map_sum,map_zero] at hh
      simp only [eq,Finset.sum_insert hp,sub_self,mul_zero,zero_smul,zero_add] at hh
      intro q hq
      simpa [sub_eq_zero] using ih (fun q => f q * ((v q : K) - v p)) hh q hq
    have hs (q) (hq : q ∈ s) : f q = 0 := by
      by_contra hn
      have a := (aux L Prod.fst (fun ⟨i,j⟩ => eig' h i j) q hq).resolve_left hn
      have b := (aux R Prod.snd (fun ⟨i,j⟩ => eig h i j) q hq).resolve_left hn
      exact hp (Prod.ext a b ▸ hq)
    rw [Finset.sum_insert hp,Finset.sum_eq_zero (fun q hq => by rw [hs q hq,zero_smul]),add_zero] at hf
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (smul_eq_zero.mp hf).resolve_right (nz (K:=K) h _)
    · exact hs q hq

lemma anti [CharZero K] [Nontrivial D] (g : Gen K x d) (h : d*x-x*d=1) :
    ∃ f : D ≃ₐ[K] Dᵐᵒᵖ, f x = op x ∧ f d = -op d ∧
      ∀ a, (f (f a).unop).unop = a := by
  let B := Module.Basis.mk (indep (K:=K) h) (spanning g h).ge
  let X := op x
  let Y := -op d
  have H : Y*X-X*Y=1 := by
    simpa [X,Y,neg_mul,mul_neg,sub_eq_add_neg,add_comm] using flipRel h
  let f := B.constr K (m X Y)
  have fm (p) : f (m x d p) = m X Y p := by
    have E : B p = m x d p := by simp [B]
    rw [← E]
    exact B.constr_basis K _ _
  have one : f 1 = 1 := by simpa [m] using fm (0,0)
  have fx (a) : f (a*x) = f a * X := by
    suffices f ∘ₗ LinearMap.mulRight K x = LinearMap.mulRight K X ∘ₗ f from
      LinearMap.congr_fun this a
    apply B.ext
    rintro ⟨i,j⟩
    change f (B (i,j)*x) = f (B (i,j)) * X
    rw [show B (i,j) = m x d (i,j) by simp [B],mx h,map_add,map_nsmul,fm,fm,fm,mx H]
  have fd (a) : f (a*d) = f a * Y := by
    suffices f ∘ₗ LinearMap.mulRight K d = LinearMap.mulRight K Y ∘ₗ f from
      LinearMap.congr_fun this a
    apply B.ext
    rintro ⟨i,j⟩
    change f (B (i,j)*d) = f (B (i,j)) * Y
    rw [show B (i,j) = m x d (i,j) by simp [B],md,fm,fm,md]
  have mul (a b) : f (a*b) = f a * f b := by
    refine g (fun t => f (a*t) = f a * f t) (by simp [one]) ?_ ?_ ?_ ?_ b
    · intro u v hu hv; simp [mul_add,hu,hv]
    · intro c u hu; simp [hu]
    · intro u hu; rw [← mul_assoc,fx,hu,fx,mul_assoc]
    · intro u hu; rw [← mul_assoc,fd,hu,fd,mul_assoc]
  have inv (a) : (f (f a).unop).unop = a := by
    refine g (fun t => (f (f t).unop).unop = t) (by simp [one]) ?_ ?_ ?_ ?_ a
    · intro u v hu hv; simp [hu,hv]
    · intro c u hu; simp [hu]
    · intro u hu; rw [fx,unop_mul,mul,unop_mul,hu]; simp [X,show f x = X by simpa [one] using fx 1]
    · intro u hu; rw [fd,unop_mul,mul,unop_mul,hu]; simp [Y,show f d = Y by simpa [one] using fd 1]
  refine ⟨{ f with
              invFun := fun a => (f a.unop).unop
              left_inv := inv
              right_inv := fun a => unop_injective (inv a.unop)
              map_mul' := mul
              commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one,one] },
    ?_,?_,inv⟩
  · change f x = X
    simpa [one] using fx 1
  · change f d = Y
    simpa [one] using fd 1

def ad (t a : D) := t*a-a*t
def Nil (t a : D) := ∃ n : ℕ, (ad t)^[n] a = 0

lemma nilStep {t a : D} (h : Nil t (ad t a)) : Nil t a := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,hn⟩

lemma nilAdd {t a b : D} (ha : Nil t a) (hb : Nil t b) : Nil t (a+b) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have E (i : ℕ) : (ad t)^[i] 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; simp [ad]
  have F (i : ℕ) : (ad t)^[i] (a+b) = (ad t)^[i] a + (ad t)^[i] b := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',ih]; unfold ad; noncomm_ring
  refine ⟨n+m,?_⟩
  rw [F,Function.iterate_add_apply,Function.iterate_add_apply,hm,E,add_zero,
    ← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,hn,E]

lemma nilMul {t a b : D} (ha : Nil t a) (hb : Nil t b) : Nil t (a*b) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  induction n generalizing a b m with
  | zero => change a = 0 at hn; exact ⟨0,by simp [hn]⟩
  | succ n ih =>
    induction m generalizing b with
    | zero => change b = 0 at hm; exact ⟨0,by simp [hm]⟩
    | succ m im =>
      apply nilStep
      rw [show ad t (a*b) = ad t a*b+a*ad t b by unfold ad; noncomm_ring]
      exact nilAdd (ih (a:=ad t a) hn _ hm) (im (b:=ad t b) hm)

include K in
lemma regular [CharZero K] {t X P : D} (r : t*X-X*t=1) (s : t*P=P*t)
    (c : P*X=X*P) (a : D) (ha : Nil t a) (k : ℕ) (b : D)
    (e : a*X^k = b*P) : ∃ w, a=w*P := by
  obtain ⟨n,hn⟩ := ha
  induction n generalizing a k b with
  | zero => exact ⟨0,by simpa using hn⟩
  | succ n ih =>
    have step (i : ℕ) (u : D) (hu : a*X^(i+1)=u*P) :
        ad t a * X^(i+1) + (i+1) • (a*X^i) = ad t u * P := by
      have M : t*X^(i+1) = X^(i+1)*t + (i+1) • X^i := by
        simpa only [unop_mul,unop_op,unop_pow,unop_add,unop_smul,Nat.succ_sub_one] using congrArg unop (move (flipRel r) (i+1))
      unfold ad
      rw [sub_mul,mul_assoc,mul_assoc,M,mul_add,mul_smul_comm,hu,sub_mul,mul_assoc,
        mul_assoc u, s,← mul_assoc a,hu,mul_assoc u]
      abel
    induction k generalizing b with
    | zero => exact ⟨b,by simpa using e⟩
    | succ k ik =>
      have A := step k b e
      have B : ad t a * X^(k+2) = (ad t b * X - (k+1) • b)*P := by
        rw [pow_succ X (k+1),← mul_assoc, eq_sub_of_add_eq A,sub_mul,smul_mul_assoc,
          mul_assoc a,← pow_succ,e,sub_mul,smul_mul_assoc,mul_assoc,c,mul_assoc]
      obtain ⟨w,hw⟩ := ih (a:=ad t a) _ _ B hn
      rw [hw,mul_assoc, (show Commute P X from c).pow_right (k+1) |>.eq,← mul_assoc] at A
      have H := eq_sub_of_add_eq' A
      rw [← sub_mul,← Nat.cast_smul_eq_nsmul K] at H
      have h0 : ((↑(k+1) : K)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      apply ik ((↑(k+1) : K)⁻¹ • (ad t b - w * X^(k+1)))
      rw [smul_mul_assoc,← H,inv_smul_smul₀ h0]

variable (K) in
abbrev left (a : D) : D ⊗[K] Dᵐᵒᵖ := a ⊗ₜ[K] (1 : Dᵐᵒᵖ)
variable (K) in
abbrev right (a : D) : D ⊗[K] Dᵐᵒᵖ := (1 : D) ⊗ₜ[K] op a

open TensorProduct
lemma ll (a b : D) : left K a * left K b = left K (a*b) := by
  simp [left, Algebra.TensorProduct.tmul_mul_tmul]
lemma lr (a b : D) : left K a * right K b = right K b * left K a := by
  simp [left,right, Algebra.TensorProduct.tmul_mul_tmul]
lemma rr (a b : D) : right K a * right K b = right K (b*a) := by
  simp [right, Algebra.TensorProduct.tmul_mul_tmul]
lemma comm (h : d*x-x*d=1) : left K d * left K x - left K x * left K d = 1 := by
  rw [ll,ll]
  unfold left
  rw [← sub_tmul,h]
  rfl

lemma kcomm (h : d*x-x*d=1) :
    koszulElem K D d * koszulElem K D x = koszulElem K D x * koszulElem K D d := by
  have H : right K x * right K d - right K d * right K x = 1 := by
    rw [rr,rr]
    unfold right
    rw [← tmul_sub,← op_sub,h]
    rfl
  change (left K d-right K d)*(left K x-right K x) =
    (left K x-right K x)*(left K d-right K d)
  simp only [sub_mul,mul_sub,lr,sub_eq_iff_eq_add.mp H,sub_eq_iff_eq_add.mp (comm (K:=K) h)]
  abel

lemma nilTensor (g : Gen K x d) (t : D ⊗[K] Dᵐᵒᵖ)
    (ht : ∀ b, t * right K b = right K b * t)
    (hx : Nil t (left K x)) (hd : Nil t (left K d)) (a : D ⊗[K] Dᵐᵒᵖ) : Nil t a := by
  have basic (b) (h : t*b=b*t) : Nil t b := ⟨1,sub_eq_zero.mpr h⟩
  have L (b : D) : Nil t (left K b) := by
    refine g (fun z => Nil t (left K z)) (basic 1 (by simp)) ?_ ?_ ?_ ?_ b
    · intro u v hu hv; unfold left; rw [add_tmul]; exact nilAdd hu hv
    · intro c u hu
      unfold left
      rw [← smul_tmul',← one_mul (c • (u ⊗ₜ[K] (1 : Dᵐᵒᵖ))),mul_smul_comm,
        ← smul_mul_assoc]
      exact nilMul (basic _ (by simp [mul_smul_comm,smul_mul_assoc])) hu
    · intro u hu; rw [← ll]; exact nilMul hu hx
    · intro u hu; rw [← ll]; exact nilMul hu hd
  induction a using TensorProduct.induction_on with
  | zero => exact basic _ (by simp)
  | add a b ha hb => exact nilAdd ha hb
  | tmul a b =>
    simpa [left,right,Algebra.TensorProduct.tmul_mul_tmul] using nilMul (L a) (basic _ (ht b.unop))

lemma nm (a b : D ⊗[K] Dᵐᵒᵖ) : -a*b = -(a*b) := neg_mul a b
lemma mn (a b : D ⊗[K] Dᵐᵒᵖ) : a*(-b) = -(a*b) := mul_neg a b

lemma resolution [CharZero K] (g : Gen K x d) (h : d*x-x*d=1) :
    let X := koszulElem K D x
    let P := koszulElem K D d
    (∀ a, a*P=0 → a=0) ∧
    (∀ u v, u*X+v*P=0 ↔ ∃ w, u=w*P ∧ v= -(w*X)) := by
  intro X P
  have C : P*X=X*P := kcomm h
  have A : left K d * X - X * left K d = 1 := by
    change left K d * (left K x-right K x) - (left K x-right K x) * left K d = 1
    rw [mul_sub,sub_mul,lr,sub_sub_sub_cancel_right,comm h]
  have B : (-left K x) * P - P * (-left K x) = 1 := by
    change (-left K x) * (left K d-right K d) - (left K d-right K d) * (-left K x) = 1
    rw [nm,mn,neg_sub_neg,mul_sub,sub_mul,lr,sub_sub_sub_cancel_right,comm h]
  have N {a b : D ⊗[K] Dᵐᵒᵖ} (H : a*b-b*a=1) : Nil a b := by
    apply nilStep
    unfold ad
    rw [H]
    exact ⟨1,by simp [ad]⟩
  have inj (a : D ⊗[K] Dᵐᵒᵖ) (ha : a*P=0) : a=0 := by
    have na := nilTensor g (-left K x) (by intro b; rw [nm,mn,lr])
      ⟨1,by change -left K x * left K x - left K x * -left K x = 0; rw [nm,mn,sub_self]⟩ (N (by rw [nm,mn,neg_sub_neg,comm h])) a
    obtain ⟨w,hw⟩ := regular (K:=K) (P:=0) B (by simp) (by simp) a na 1 0 (by simpa using ha)
    simpa using hw
  refine ⟨inj,fun u v => ⟨fun E => ?_,?_⟩⟩
  · have nu := nilTensor g (left K d) (lr d) (N (comm h)) ⟨1,by simp [ad]⟩ u
    have S : left K d * P=P*left K d := by
      change left K d * (left K d-right K d) = (left K d-right K d)*left K d
      rw [mul_sub,sub_mul,lr]
    obtain ⟨w,hw⟩ := regular (K:=K) A S C u nu 1 (-v)
      (by rw [pow_one,nm]; exact eq_neg_of_add_eq_zero_left E)
    refine ⟨w,hw,eq_neg_of_add_eq_zero_right (inj (w*X+v) ?_)⟩
    rw [add_mul,mul_assoc,← C,← mul_assoc,← hw,E]
  · rintro ⟨w,rfl,rfl⟩
    rw [nm,mul_assoc,mul_assoc,C,add_neg_cancel]

lemma aug (g : Gen K x d) (z : D ⊗[K] Dᵐᵒᵖ) :
    envMul K D z = 0 ↔ ∃ u v, z=u*koszulElem K D x+v*koszulElem K D d := by
  let X := koszulElem K D x
  let P := koszulElem K D d
  let Q := fun a : D ⊗[K] Dᵐᵒᵖ => ∃ u v, a=u*X+v*P
  have add {a b} (ha : Q a) (hb : Q b) : Q (a+b) := by
    obtain ⟨u,v,rfl⟩ := ha
    obtain ⟨s,t,rfl⟩ := hb
    exact ⟨u+s,v+t,by rw [add_mul,add_mul]; abel⟩
  have Z : Q 0 := ⟨0,0,by simp⟩
  have shift (a b c : D) : (a*c) ⊗ₜ[K] op b - right K (a*c*b) =
      (a ⊗ₜ[K] op b)*koszulElem K D c + (a ⊗ₜ[K] op (c*b) - right K (a*(c*b))) := by
    simp [koszulElem,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]
  have pure (a b : D) : Q (a ⊗ₜ[K] op b - right K (a*b)) := by
    revert b
    refine g (fun a => ∀ b, Q (a ⊗ₜ[K] op b - right K (a*b))) ?_ ?_ ?_ ?_ ?_ a
    · intro b; simpa [right] using Z
    · intro a c ha hc b
      simpa only [add_tmul,add_mul,right,op_add,tmul_add,add_sub_add_comm] using add (ha b) (hc b)
    · intro c a ha b
      obtain ⟨u,v,H⟩ := ha b
      refine ⟨c • u,c • v,?_⟩
      rw [smul_mul_assoc c u,smul_mul_assoc c v,← smul_add,← H]
      simp only [right,smul_mul_assoc,op_smul,smul_sub,smul_tmul',tmul_smul]
    · intro a ha b; rw [shift]; exact add ⟨a ⊗ₜ[K] op b,0,by rw [zero_mul,add_zero]⟩ (ha _)
    · intro a ha b; rw [shift]; exact add ⟨0,a ⊗ₜ[K] op b,by rw [zero_mul,zero_add]⟩ (ha _)
  have normal : Q (z-right K (envMul K D z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simpa [right] using Z
    | tmul a b => exact pure a b.unop
    | add a b ha hb =>
      rw [map_add,show right K (envMul K D a+envMul K D b) =
        right K (envMul K D a)+right K (envMul K D b) by simp [right,tmul_add],add_sub_add_comm]
      exact add ha hb
  have kill (a : D ⊗[K] Dᵐᵒᵖ) (b : D) : envMul K D (a*koszulElem K D b)=0 := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [add_mul,map_add,hu,hv,add_zero]
    | tmul u v => simp [koszulElem,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,envMul,mul_assoc]
  constructor
  · intro H
    simpa [H,right] using normal
  · rintro ⟨u,v,rfl⟩
    rw [map_add,kill,kill,add_zero]

def sw : (D ⊗[K] Dᵐᵒᵖ) ≃ₗ[K] (D ⊗[K] Dᵐᵒᵖ) :=
  (TensorProduct.comm K D Dᵐᵒᵖ).trans
    (TensorProduct.congr (opLinearEquiv K).symm (opLinearEquiv K))

lemma st (a : D) (b : Dᵐᵒᵖ) : sw (a ⊗ₜ[K] b) = b.unop ⊗ₜ[K] op a := rfl
lemma sk (a : D) (z : D ⊗[K] Dᵐᵒᵖ) :
    sw (koszulElem K D a * z) = -(sw z * koszulElem K D a) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [mul_add,map_add,hu,hv,map_add,add_mul,neg_add]
  | tmul u v =>
    simp [koszulElem,sub_mul,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,st]

lemma sa (z : D ⊗[K] Dᵐᵒᵖ) : envDualAug K D z = envMul K D (sw z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add,hu,hv,map_add,map_add]
  | tmul u v => rfl

end WeylProof
open WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_495968.main := by
  intro K _ _ D _ _ e x d X P
  letI : Nontrivial D := e.symm.injective.nontrivial
  have g : Gen K x d := gen e
  have h : d*x-x*d=1 := rel e
  obtain ⟨f,fx,fd,fi⟩ := anti g h
  obtain ⟨inj,mid⟩ := resolution g h
  have S (u v : D ⊗[K] Dᵐᵒᵖ) : sw (P*u-X*v) = sw v*X + (-sw u)*P := by
    rw [map_sub,sk,sk,nm,neg_sub_neg,sub_eq_add_neg]
  refine ⟨⟨h,indep h,spanning g h⟩,
    ⟨f,fx,fd,fi,Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[K] D) f,fun _ _ => rfl⟩,
    ⟨kcomm h,fun w hw => inj w hw.1,mid,aug g,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro a
    exact ⟨left K a,by simp [left,envMul]⟩
  · intro a b c
    simp [Algebra.TensorProduct.tmul_mul_tmul,envMul]
  · intro w hw
    apply sw.injective
    rw [map_zero]
    apply inj
    have H := congrArg sw hw.2
    rw [sk,map_zero,neg_eq_zero] at H
    exact H
  · intro u v
    rw [← sw.map_eq_zero_iff,S,mid]
    constructor
    · rintro ⟨w,hv,hu⟩
      refine ⟨sw.symm (-w),sw.injective ?_,sw.injective ?_⟩
      · rw [sk,sw.apply_symm_apply,nm,neg_neg]
        exact neg_injective hu
      · rw [sk,sw.apply_symm_apply,nm,neg_neg,hv]
    · rintro ⟨w,rfl,rfl⟩
      exact ⟨-sw w,by rw [sk,nm],by rw [sk,nm]⟩
  · intro z
    rw [sa,aug g]
    constructor
    · rintro ⟨u,v,H⟩
      refine ⟨sw.symm (-v),sw.symm u,sw.injective ?_⟩
      rw [S,sw.apply_symm_apply,sw.apply_symm_apply,neg_neg,H]
    · rintro ⟨u,v,rfl⟩
      exact ⟨sw v,-sw u,S u v⟩
  · intro a
    exact ⟨left K a,by simp [left,envDualAug]⟩
  · intro z r s
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,mul_add,add_mul]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul,envDualAug,mul_assoc]
