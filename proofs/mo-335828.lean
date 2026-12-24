import OMAStatements.S_mo_335828

/-!
Source: https://mathoverflow.net/questions/335828
Credit: @Cameron-Lyons (Codex)

First prove finite inversion of the exponential by improving the error
one order at a time, in a possibly noncommutative algebra. The algorithm
respects intertwiners. Apply it to multiplication on the tensor square
to characterize derivations. The forward tensor argument follows the
method of Mathlib's Module.End.exp_mul_of_derivation, here for an arbitrary
bilinear product. Then solve the matrix equations, prove both uniqueness
claims, construct a prolongation, test the linear action on three rays
and enumerate the independent coordinates.
-/

namespace OMA.S_mo_335828
noncomputable section
open scoped Classical TensorProduct
open IsNilpotent

section Approx
variable {R : Type} [Ring R] [Algebra ℚ R]

omit [Algebra ℚ R] in
lemma filtered_mul {x a b : R} {m n : ℕ} (ha : x^m ∣ a)
    (hb : x^n ∣ b) (hc : Commute x a) : x^(m+n) ∣ a*b := by
  obtain ⟨z,rfl⟩ := hb
  obtain ⟨w,hw⟩ := ha
  refine ⟨w*z,?_⟩
  rw [← mul_assoc,← (hc.pow_left n).eq,hw,pow_add,mul_assoc (x^m),← mul_assoc (x^n),
    ← mul_assoc, ← pow_add,Nat.add_comm, pow_add, mul_assoc, mul_assoc]

lemma filtered_smul {x a : R} (c : ℚ) (ha : x ∣ a) : x ∣ c • a := by
  obtain ⟨z,rfl⟩ := ha
  exact ⟨c • z,mul_smul_comm c x z |>.symm⟩

omit [Algebra ℚ R] in
lemma filtered_power {x y : R} (h : x ∣ y) (hc : Commute x y)
    (j : ℕ) : x^j ∣ y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ y]
    exact filtered_mul ih (by simpa using h : x^1 ∣ y) (hc.pow_right _)

omit [Algebra ℚ R] in
lemma filtered_nil {x y : R} (hx : IsNilpotent x) (h : x ∣ y)
    (hc : Commute x y) : IsNilpotent y := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k, zero_dvd_iff.mp (hk ▸ filtered_power h hc k)⟩

lemma comm_exp {x a : R} (h : Commute x a) : Commute x (exp a) := by
  unfold exp
  exact Commute.sum_right _ _ _ fun j _ => (h.pow_right j).smul_right _

lemma exp_dvd {x y : R} (hy : IsNilpotent y) (h : x ∣ y) : x ∣ exp y - 1 := by
  obtain ⟨m,hm⟩ := hy
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) hm),Finset.sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ => filtered_smul _ (h.pow (Nat.succ_ne_zero i))

omit [Algebra ℚ R] in
lemma deep_difference {x a b : R} {m : ℕ} (ha : x ∣ a) (hb : x ∣ b)
    (ca : Commute x a) (cb : Commute x b) (h : x^m ∣ a-b)
    (j : ℕ) : x^(m+j) ∣ a^(j+1) - b^(j+1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show a^(j+1+1) - b^(j+1+1) =
      (a^(j+1)-b^(j+1))*a + b^(j+1)*(a-b) by noncomm_ring]
    apply dvd_add
    · rw [← Nat.add_assoc]
      exact filtered_mul ih (by simpa using ha : x^1 ∣ a)
        ((ca.pow_right _).sub_right (cb.pow_right _))
    · rw [Nat.add_comm m (j+1)]
      exact filtered_mul (filtered_power hb cb _) h (cb.pow_right _)

end Approx

section Inversion
variable {R : Type} [Ring R] [Algebra ℚ R]

def higher (m : ℕ) (y : R) : R :=
  ∑ j ∈ Finset.range m, ((j+2).factorial : ℚ)⁻¹ • y^(j+2)

lemma peel {y : R} {m : ℕ} (h : y^(m+2) = 0) : exp y = higher m y + y + 1 := by
  rw [exp_eq_sum h,Finset.sum_range_succ',Finset.sum_range_succ']
  simp [higher]

/-- On the ideal of a nilpotent element, the nonlinear remainder
of the exponential improves the order of any difference by one. -/
lemma improve {x a b : R} {m : ℕ} (hx : IsNilpotent x)
    (ha : x ∣ a) (hb : x ∣ b) (ca : Commute x a) (cb : Commute x b)
    (h : x^m ∣ a-b) : x^(m+1) ∣ exp a - exp b - (a-b) := by
  obtain ⟨k,hk⟩ := filtered_nil hx ha ca
  obtain ⟨l,hl⟩ := filtered_nil hx hb cb
  rw [peel (pow_eq_zero_of_le (show k ≤ k+l+2 by omega) hk),
    peel (pow_eq_zero_of_le (show l ≤ k+l+2 by omega) hl),
    add_sub_add_right_eq_sub,add_sub_add_comm,add_sub_cancel_right]
  unfold higher
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← smul_sub]
  exact filtered_smul _ ((pow_dvd_pow x (show m+1 ≤ m+(j+1) by omega)).trans
    (deep_difference ha hb ca cb h (j+1)))

lemma along_ideal {x U : R} (hx : IsNilpotent x)
    (hu : x ∣ U-1) (hc : Commute x U) (j : ℕ) :
    x ∣ successive U j ∧ Commute x (successive U j) := by
  induction j with
  | zero => exact ⟨dvd_zero _,Commute.zero_right _⟩
  | succ j ih =>
    have e := exp_dvd (filtered_nil hx ih.1 ih.2) ih.1
    rw [successive]
    exact ⟨dvd_add ih.1 (by simpa using dvd_sub hu e),
      ih.2.add_right (hc.sub_right (comm_exp ih.2))⟩

lemma successive_nil {U : R} (h : IsNilpotent (U-1)) (j : ℕ) :
    IsNilpotent (successive U j) := by
  have r := along_ideal h (dvd_refl _) ((Commute.refl U).sub_left (Commute.one_left _)) j
  exact filtered_nil h r.1 r.2

lemma right_error {U : R} (hu : IsNilpotent (U-1)) (j : ℕ) :
    (U-1)^(j+1) ∣ U - exp (successive U j) := by
  induction j with
  | zero => simp [successive, exp_zero]
  | succ j ih =>
    have e := along_ideal hu (dvd_refl _) ((Commute.refl U).sub_left (Commute.one_left _))
    have w := improve hu (e j).1 (e (j+1)).1 (e j).2 (e (j+1)).2
      (m := j+1) (by rw [successive,sub_add_cancel_left]; exact dvd_neg.mpr ih)
    rwa [successive, sub_add_cancel_left,sub_neg_eq_add,← add_sub_right_comm,
      add_sub_cancel] at w

lemma left_error {D : R} (hd : IsNilpotent D) (j : ℕ) :
    D^(j+1) ∣ D - successive (exp D) j := by
  induction j with
  | zero => simp [successive]
  | succ j ih =>
    have e := along_ideal hd (exp_dvd hd (dvd_refl D)) (comm_exp (Commute.refl D)) j
    have w := improve hd (dvd_refl D) e.1 (Commute.refl D) e.2 ih
    rw [successive,← sub_sub]
    exact dvd_sub_comm.mp w

lemma right_inverse {U : R} {j : ℕ} (h : (U-1)^j = 0) : exp (successive U j) = U := by
  have he := right_error (U := U) ⟨j,h⟩ j
  rw [_root_.pow_succ,h,zero_mul,zero_dvd_iff,sub_eq_zero] at he
  exact he.symm

lemma left_inverse {D : R} {j : ℕ} (h : D^j = 0) : successive (exp D) j = D := by
  have he := left_error (D := D) ⟨j,h⟩ j
  rw [_root_.pow_succ,h,zero_mul,zero_dvd_iff,sub_eq_zero] at he
  exact he.symm

end Inversion

section Transport
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [Module ℚ M] [IsScalarTower ℚ ℂ M]
  [AddCommGroup N] [Module ℂ N] [Module ℚ N] [IsScalarTower ℚ ℂ N]

lemma pull_log {U : Module.End ℂ M} {W : Module.End ℂ N} {m : M →ₗ[ℂ] N}
    (hU : IsNilpotent (U-1)) (hW : IsNilpotent (W-1)) (h : W ∘ₗ m = m ∘ₗ U) (j : ℕ) :
    successive W j ∘ₗ m = m ∘ₗ successive U j := by
  induction j with
  | zero => simp [successive]
  | succ j ih =>
    have hw := Module.End.commute_exp_left_of_commute
      (successive_nil hU j) (successive_nil hW j) ih
    rw [successive,successive,LinearMap.add_comp,LinearMap.sub_comp,ih,h,hw,
      LinearMap.comp_add,LinearMap.comp_sub]

lemma reflect_exp {A : Module.End ℂ M} {B : Module.End ℂ N} {m : M →ₗ[ℂ] N}
    (ha : IsNilpotent A) (hb : IsNilpotent B)
    (h : exp B ∘ₗ m = m ∘ₗ exp A) : B ∘ₗ m = m ∘ₗ A := by
  have hw := pull_log (isNilpotent_exp_sub_one ha) (isNilpotent_exp_sub_one hb) h
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  specialize hw (r+s)
  rwa [left_inverse (pow_eq_zero_of_le (show s ≤ r+s by omega) hs),
    left_inverse (pow_eq_zero_of_le (show r ≤ r+s by omega) hr)] at hw

end Transport

/-- For a nilpotent operator on the overlap, exponentiation is
multiplicative exactly when the generator is a derivation. -/
lemma exp_iff_aux {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℚ M]
    [IsScalarTower ℚ ℂ M] (b : M →ₗ[ℂ] M →ₗ[ℂ] M) {D : Module.End ℂ M} (hn : IsNilpotent D) :
    (∀ f g, exp D (b f g) = b (exp D f) (exp D g)) ↔
    (∀ f g, D (b f g) = b (D f) g + b f (D g)) := by
  let L : Module.End ℂ (M ⊗[ℂ] M) := D.lTensor M
  let R : Module.End ℂ (M ⊗[ℂ] M) := D.rTensor M
  have hl : IsNilpotent L := hn.map (Module.End.lTensorAlgHom ℂ M M)
  have hr : IsNilpotent R := hn.map (Module.End.rTensorAlgHom ℂ M M)
  have hc : Commute L R := by ext; simp [L,R]
  have ht := hc.isNilpotent_add hl hr
  let m := TensorProduct.lift (b)
  have el : exp L = (exp D).lTensor M :=
    (hn.map_exp (Module.End.lTensorAlgHom ℂ M M)).symm
  have er : exp R = (exp D).rTensor M :=
    (hn.map_exp (Module.End.rTensorAlgHom ℂ M M)).symm
  have he := exp_add_of_commute hc hl hr
  constructor
  · intro hu f g
    have q : exp D ∘ₗ m = m ∘ₗ exp (L+R) := by
      ext
      simp [m,he,el,er,hu]
    have e := LinearMap.congr_fun (reflect_exp ht hn q) (f ⊗ₜ[ℂ] g)
    simpa [m,L,R,add_comm] using e
  · intro hd f g
    have q : D ∘ₗ m = m ∘ₗ (L+R) := by
      ext
      simp [m,L,R,hd,add_comm]
    have e := LinearMap.congr_fun
      (Module.End.commute_exp_left_of_commute ht hn q) (f ⊗ₜ[ℂ] g)
    simpa [m,he,el,er] using e

lemma exp_iff (k : ℕ) {D : Op} (hn : IsNilpotent D) :
    (∀ f g, exp D (prod k f g) = prod k (exp D f) (exp D g)) ↔
    (∀ f g, D (prod k f g) = prod k (D f) g + prod k f (D g)) :=
  exp_iff_aux (prod k) hn

lemma split_basis (x : V) : ∑ i ∈ x.support, x i • mon i = x := by
  simpa [Finsupp.sum,mon,← Finsupp.single_smul] using Finsupp.sum_single x

lemma columns {T S : Op} (h : ∀ a b, entry T a b = entry S a b) : T = S := by
  apply Finsupp.lhom_ext
  intro a z
  have e : T (mon a) = S (mon a) := Finsupp.ext (h a)
  have eq : Finsupp.single a z = z • mon a := by
    simp [mon]
  rw [eq,map_smul,map_smul,e]

lemma middle {T S : Op} {a c : Index} (h : entry (T*S) a c ≠ 0) :
    ∃ b, entry S a b ≠ 0 ∧ entry T b c ≠ 0 := by
  by_contra! he
  apply h
  let x := S (mon a)
  change T x c = 0
  conv => lhs; rw [← split_basis x,map_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  have h0 : T (mon b) c = 0 := he b (Finsupp.mem_support_iff.mp hb)
  simp [h0]

lemma shift_mul {k r s : ℕ} {T S : Op} (ht : raises k r T) (hs : raises k s S) :
    raises k (s+r) (T*S) := by
  intro a c h
  obtain ⟨b,hb,hc⟩ := middle h
  exact ⟨by rw [← Nat.add_assoc];exact (Nat.add_le_add_right (hs _ _ hb).1 r).trans (ht _ _ hc).1,(ht _ _ hc).2⟩

lemma higher_power {k : ℕ} {T : Op} (ht : raises k 1 T) (j : ℕ) :
    raises k (j+1) (T^(j+1)) := by
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    rw [pow_succ']
    exact shift_mul ht ih

lemma vanishing {k : ℕ} {T : Op} (ht : raises k 1 T) : T^(k+1) = 0 := by
  apply columns
  intro a b
  change entry _ _ _ = 0
  by_contra h
  obtain ⟨hl,hu⟩ := higher_power ht k a b h
  omega

section Triangular
variable {n k : ℕ} {T S : Op}

lemma tri_zero : triangular n k 0 := by
  simp [triangular,raises,charts,entry]

lemma tri_add (ht : triangular n k T) (hs : triangular n k S) :
    triangular n k (T+S) := by
  have split (a b) (h : entry (T+S) a b ≠ 0) :
      entry T a b ≠ 0 ∨ entry S a b ≠ 0 := by
    change entry T a b + entry S a b ≠ 0 at h
    by_contra! e
    exact h (by rw [e.1,e.2,add_zero])
  exact ⟨fun a b h => (split a b h).elim (ht.1 a b) (hs.1 a b),
    fun a b h => (split a b h).elim (ht.2 a b) (hs.2 a b)⟩

lemma tri_neg (ht : triangular n k T) : triangular n k (-T) := by
  have h (a b) (he : entry (-T) a b ≠ 0) : entry T a b ≠ 0 :=
    neg_ne_zero.mp he
  exact ⟨fun a b he => ht.1 _ _ (h a b he),fun a b he => ht.2 _ _ (h a b he)⟩

lemma tri_scale (ht : triangular n k T) (q : ℚ) : triangular n k (q • T) := by
  have h (a b) (he : entry (q • T) a b ≠ 0) : entry T a b ≠ 0 := by
    intro eq
    exact he (show q • entry T a b = 0 from by rw [eq,smul_zero])
  exact ⟨fun a b he => ht.1 _ _ (h a b he),fun a b he => ht.2 _ _ (h a b he)⟩

lemma tri_mul (ht : triangular n k T) (hs : triangular n k S) :
    triangular n k (T*S) := by
  constructor
  · intro a c h
    obtain ⟨hl,hu⟩ := shift_mul ht.1 hs.1 a c h
    exact ⟨by omega,hu⟩
  · intro a c h
    obtain ⟨b,hb,hc⟩ := middle h
    exact ⟨(ht.2 _ _ hc).1 ∘ (hs.2 _ _ hb).1,(ht.2 _ _ hc).2 ∘ (hs.2 _ _ hb).2⟩

end Triangular

section Filtration
variable {n k : ℕ} {T U W : Op}

lemma tri_iter (h : triangular n k T) (j : ℕ) : triangular n k (T^(j+1)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [_root_.pow_succ]
    exact tri_mul ih h

lemma tri_sum {ι : Type} {s : Finset ι} {T : ι → Op} (h : ∀ a, triangular n k (T a)) :
    triangular n k (∑ a ∈ s, T a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (tri_zero (n := n) (k := k))
  | @insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact tri_add (h a) ih

lemma tri_exp (h : triangular n k T) : triangular n k (exp T-1) := by
  rw [exp_eq_sum (vanishing h.1),Finset.sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
  have eq {R : Type} [Ring R] (X : R) : X + 1 - 1 = X := add_sub_cancel_right X 1
  rw [eq (R := Op)]
  apply tri_sum
  intro j
  exact tri_scale (tri_iter h j) _

lemma tri_log (h : triangular n k (U-1)) (j : ℕ) : triangular n k (successive U j) := by
  induction j with
  | zero => exact tri_zero
  | succ j ih =>
    rw [successive]
    apply tri_add ih
    have r := tri_add h (tri_neg (tri_exp ih))
    have eq {R : Type} [Ring R] (a b : R) : a-1 + -(b-1) = a-b := by abel
    rwa [eq U (exp (successive U j))] at r

lemma normal_mul (hu : normalized n k U) (hw : normalized n k W) : normalized n k (U*W) := by
  constructor
  · have eq {R : Type} [Ring R] (a b : R) :
        a*b - 1 = (a-1)*(b-1) + ((a-1)+(b-1)) := by noncomm_ring
    rw [eq U W]
    exact tri_add (tri_mul hu.1 hw.1) (tri_add hu.1 hw.1)
  · intro f g
    change U (W (prod k f g)) = prod k (U (W f)) (U (W g))
    rw [hw.2,hu.2]

def rule (k : ℕ) (D : Op) : Prop :=
  ∀ f g, D (prod k f g) = prod k (D f) g + prod k f (D g)

lemma rule_log (hu : normalized n k U) : rule k (successive U (k+1)) := by
  have h := vanishing hu.1.1
  apply (exp_iff k (successive_nil ⟨k+1,h⟩ _)).mp
  rw [right_inverse h]
  exact hu.2

lemma normal_exp (h : triangular n k T) (hd : rule k T) :
    normalized n k (exp T) := by
  exact ⟨tri_exp h,(exp_iff k ⟨k+1,vanishing h.1⟩).mpr hd⟩

lemma normal_inverse (h : triangular n k T) (hd : rule k T) :
    ∃ W : Op, normalized n k W ∧ exp T*W = 1 ∧ W*exp T = 1 := by
  have hn : IsNilpotent T := ⟨k+1,vanishing h.1⟩
  refine ⟨exp (-T),normal_exp (tri_neg h) ?_,exp_mul_exp_neg_self hn,
    exp_neg_mul_exp_self hn⟩
  intro f g
  simp [hd f g, add_comm]

end Filtration

lemma single_eq (a : Index) (c : ℂ) : Finsupp.single a c = c • mon a := by
  simp [mon]

lemma bilinear_ext {F G : V →ₗ[ℂ] V →ₗ[ℂ] V}
    (h : ∀ a b, F (mon a) (mon b) = G (mon a) (mon b)) : F = G := by
  apply Finsupp.lhom_ext
  intro a c
  apply Finsupp.lhom_ext
  intro b d
  rw [single_eq,single_eq]
  simp only [map_smul,LinearMap.smul_apply,h]

lemma multiply (k : ℕ) (a b : Index) :
    prod k (mon a) (mon b) = clipped k (a+b) := by
  simp [prod,mon,Finsupp.linearCombination_single]

lemma symmetric (k : ℕ) (f g : V) : prod k f g = prod k g f := by
  have eq : prod k = (prod k).flip := by
    apply bilinear_ext
    intro a b
    change _ = prod k (mon b) (mon a)
    rw [multiply,multiply,add_comm a b]
  exact LinearMap.congr_fun (LinearMap.congr_fun eq f) g

lemma from_basis {D : Op} {k : ℕ}
    (h : ∀ a b, D (clipped k (a+b)) =
      prod k (D (mon a)) (mon b) + prod k (mon a) (D (mon b))) : rule k D := by
  have eq : LinearMap.compl₂ (prod k) D + (prod k).comp D =
      (LinearMap.llcomp ℂ V V V D).comp (prod k) := by
    apply bilinear_ext
    intro a b
    change prod k (mon a) (D (mon b)) + prod k (D (mon a)) (mon b) =
      D (prod k (mon a) (mon b))
    rw [multiply,h,add_comm]
  intro f g
  rw [add_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun eq.symm f) g

lemma clipping (k : ℕ) (a c : Index) :
    clipped k a c = if a = c ∧ c.1 ≤ k then 1 else 0 := by
  by_cases h : a = c
  · subst a
    by_cases hk : c.1 ≤ k <;> simp [clipped,mon,hk]
  · by_cases hk : a.1 ≤ k <;> simp [clipped,mon,hk,h]

lemma translate (k : ℕ) (f : V) (b c : Index) :
    prod k f (mon b) c =
      if b.1 ≤ c.1 ∧ c.1 ≤ k then f (c.1-b.1,c.2-b.2) else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add,LinearMap.add_apply,Finsupp.add_apply,hf,hg]
    split <;> simp
  | single a d =>
    rw [single_eq,map_smul,LinearMap.smul_apply,Finsupp.smul_apply,multiply,clipping]
    simp only [Finsupp.smul_apply,smul_eq_mul,mon,Finsupp.single_apply]
    split_ifs <;> simp
    all_goals
      rcases a with ⟨i,j⟩
      rcases b with ⟨s,t⟩
      rcases c with ⟨v,w⟩
      simp only [Prod.mk_add_mk,Prod.mk.injEq] at *
      omega

def jump (a : Index) (r : ℕ) (h : ℤ) : Index := (a.1 + r, a.2 + h)
def coeff (D : Op) (a : Index) (r : ℕ) (h : ℤ) : ℂ := entry D a (jump a r h)

def additiveShifts (k : ℕ) (D : Op) : Prop :=
  ∀ (a b : Index) (r : ℕ) (h : ℤ), 1 ≤ r → a.1 + b.1 + r ≤ k →
    coeff D (a+b) r h = coeff D a r h + coeff D b r h

lemma read_product {k : ℕ} (f : V) (a b : Index) (r : ℕ) (h : ℤ)
    (hu : a.1 + b.1 + r ≤ k) :
    prod k f (mon b) (jump (a+b) r h) = f (jump a r h) := by
  rw [translate,if_pos]
  · congr 1
    simp only [jump,Prod.fst_add,Prod.snd_add,Prod.mk.injEq]
    omega
  · simp only [jump,Prod.fst_add]
    omega

lemma read_right {k : ℕ} (f : V) (a b : Index) (r : ℕ) (h : ℤ)
    (hu : a.1 + b.1 + r ≤ k) :
    prod k (mon a) f (jump (a+b) r h) = f (jump b r h) := by
  rw [symmetric, add_comm a b]
  exact read_product f b a r h (by omega)

lemma deriv_shifts {k : ℕ} {D : Op} (hd : rule k D) : additiveShifts k D := by
  intro a b r h _ hu
  have e := congrArg (fun z : V => z (jump (a+b) r h)) (hd (mon a) (mon b))
  have hp : (a+b).1 ≤ k := by simp only [Prod.fst_add];omega
  simp only [multiply,clipped,if_pos hp,Finsupp.add_apply,read_product _ _ _ r h hu,
    read_right _ _ _ r h hu] at e
  exact e

lemma missing_shift {k : ℕ} {D : Op} (hd : raises k 1 D) (a b c : Index)
    (hc : ¬ (a.1 + b.1 < c.1 ∧ c.1 ≤ k)) :
    prod k (D (mon a)) (mon b) c = 0 := by
  rw [translate]
  split
  · rename_i hh
    by_contra ne
    have hs := hd a (c.1-b.1,c.2-b.2) ne
    dsimp at hs
    omega
  · rfl

lemma shifts_deriv {k : ℕ} {D : Op} (hd : raises k 1 D) (hs : additiveShifts k D) :
    rule k D := by
  apply from_basis
  intro a b
  apply Finsupp.ext
  intro c
  rw [Finsupp.add_apply]
  by_cases hc : a.1 + b.1 < c.1 ∧ c.1 ≤ k
  · let r := c.1 - (a.1+b.1)
    let h := c.2 - (a.2+b.2)
    have hr : 1 ≤ r := by unfold r;omega
    have hu : a.1+b.1+r ≤ k := by unfold r;omega
    have hm : (a+b).1 ≤ k := by simp only [Prod.fst_add];omega
    have e : c = jump (a+b) r h := by
      simp only [Prod.ext_iff,jump,r,h,Prod.fst_add,Prod.snd_add]
      omega
    rw [e,read_product _ _ _ r h hu,read_right _ _ _ r h hu,clipped,if_pos hm]
    exact hs a b r h hr hu
  · rw [missing_shift hd a b c hc,symmetric,
      missing_shift hd b a c (by rwa [Nat.add_comm b.1 a.1]),zero_add]
    unfold clipped
    split
    · by_contra ne
      have bad := hd (a+b) c ne
      simp only [Prod.fst_add] at bad
      omega
    · simp

/-- Columns belonging to x and t. -/
def alpha (D : Op) : Row := coeff D (0,1)
def beta (D : Op) : Row := coeff D (1,0)

section LinearFormula
variable {D : Op} {k : ℕ}

lemma zero_coeff (hd : raises k 1 D) (a : Index) (h : ℤ) : coeff D a 0 h = 0 := by
  by_contra ne
  have hl := (hd a (jump a 0 h) ne).1
  simp [jump] at hl

lemma powers_x (hs : additiveShifts k D) (r : ℕ) (h : ℤ)
    (hr : 1 ≤ r) (hk : r ≤ k) (i : ℤ) :
    coeff D (0,i) r h = (i:ℂ) * alpha D r h := by
  have step (j : ℤ) : coeff D (0,j+1) r h = coeff D (0,j) r h + alpha D r h :=
    hs (0,j) (0,1) r h hr (by simpa using hk)
  induction i using Int.induction_on with
  | zero =>
    have e := step 0
    change alpha D r h = _ + alpha D r h at e
    simpa using (add_right_cancel (e.symm.trans (zero_add _).symm))
  | succ j ih =>
    rw [step,ih]
    push_cast
    ring
  | pred j ih =>
    have e := step (-(j:ℤ)-1)
    rw [sub_add_cancel,ih] at e
    rw [eq_sub_of_add_eq e.symm]
    push_cast
    ring

lemma powers_t (hs : additiveShifts k D) (r : ℕ) (h : ℤ)
    (hr : 1 ≤ r) (j : ℕ) (hk : j+r ≤ k) :
    coeff D (j,0) r h = (j:ℂ) * beta D r h := by
  induction j with
  | zero => simpa using powers_x hs r h hr (by omega) 0
  | succ j ih =>
    have e := hs (j,0) (1,0) r h hr hk
    change coeff D (j+1,0) r h = coeff D (j,0) r h + beta D r h at e
    rw [e,ih (by omega)]
    push_cast
    ring

lemma linear_coeff (hs : additiveShifts k D) (a : Index) (r : ℕ) (h : ℤ)
    (hr : 1 ≤ r) (hk : a.1 + r ≤ k) :
    coeff D a r h = (a.2:ℂ) * alpha D r h + (a.1:ℂ) * beta D r h := by
  obtain ⟨j,i⟩ := a
  have e := hs (0,i) (j,0) r h hr (by simpa using hk)
  simpa [Prod.mk_add_mk,powers_x hs r h hr (show r ≤ k by simp at hk;omega),
    powers_t hs r h hr j hk] using e

lemma all_entries (hd : raises k 1 D) (hs : additiveShifts k D) :
    formula k (alpha D) (beta D) D := by
  intro a b hb
  by_cases e : a.1 < b.1
  · have id : jump a (b.1-a.1) (b.2-a.2) = b := by
      simp only [Prod.ext_iff,jump]
      omega
    have h := linear_coeff hs a (b.1-a.1) (b.2-a.2) (by omega) (by omega)
    rwa [coeff,id] at h
  · have he : entry D a b = 0 := by
      by_contra h
      exact e (hd _ _ h).1
    simp [he,Nat.sub_eq_zero_of_le (le_of_not_gt e),alpha,beta,zero_coeff hd]

lemma read_formula {A B : Row} (hf : formula k A B D) (a : Index)
    (r : ℕ) (h : ℤ) (hk : a.1+r ≤ k) :
    coeff D a r h = (a.2:ℂ)*A r h + (a.1:ℂ)*B r h := by
  rw [coeff,hf _ _ hk]
  simp [jump]

lemma formula_shifts {A B : Row} (hf : formula k A B D) : additiveShifts k D := by
  intro a b r h _ hk
  rw [read_formula hf _ _ _ hk,read_formula hf a _ _ (by omega),
    read_formula hf b _ _ (by omega)]
  simp only [Prod.snd_add,Prod.fst_add,Int.cast_add,Nat.cast_add]
  ring

end LinearFormula

section Bands
variable {n k : ℕ} {D : Op} {A B : Row}

lemma x_support (ht : triangular n k D) (hs : additiveShifts k D) (r : ℕ) (h : ℤ)
    (ha : alpha D r h ≠ 0) :
    1 ≤ r ∧ r ≤ k ∧ -1 ≤ h ∧ h ≤ ↑(n*r) + (1:ℤ) := by
  have e := ht.1 (0,1) (jump (0,1) r h) ha
  have low := (ht.2 (0,1) (jump (0,1) r h) ha).1 (by simp)
  simp only [jump,Nat.zero_add] at e low
  have hh : coeff D (0,-1) r h ≠ 0 := by
    rw [linear_coeff hs _ r h e.1 (by simpa using e.2)]
    simpa using ha
  have high := (ht.2 (0,-1) (jump (0,-1) r h) hh).2 (by simp)
  simp only [jump,Nat.zero_add] at high
  exact ⟨e.1,e.2,by omega,by omega⟩

lemma right_edge (ht : triangular n k D) (hs : additiveShifts k D) (r : ℕ) (h : ℤ)
    (hr : 1 ≤ r) (hk : r < k) (hh : ↑(n*r) < h) :
    beta D r h = -(n : ℂ) * alpha D r h := by
  have e : coeff D (1,n) r h = 0 := by
    by_contra he
    have high := (ht.2 (1,n) (jump (1,n) r h) he).2 (by simp)
    simp only [jump,Nat.mul_add,Nat.mul_one,Nat.cast_add] at high
    omega
  rw [linear_coeff hs _ _ _ hr (show 1+r ≤ k by omega)] at e
  simp only [Int.cast_natCast,Nat.cast_one,one_mul] at e
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

lemma exact_bands (ht : triangular n k D) (hs : additiveShifts k D) :
    bands n k (alpha D) (beta D) := by
  refine ⟨x_support ht hs,?_,fun r hr hk => right_edge ht hs r _ hr hk (by omega)⟩
  intro r h hb
  have e := ht.1 (1,0) (jump (1,0) r h) hb
  have low := (ht.2 (1,0) (jump (1,0) r h) hb).1 (by simp)
  simp only [jump,zero_add] at e low
  refine ⟨by omega,by omega,low,?_⟩
  by_contra! hh
  have z : alpha D r h = 0 := by
    by_contra he
    exact (not_lt_of_ge (x_support ht hs r h he).2.2.2) hh
  apply hb
  rw [right_edge ht hs _ _ (by omega) (by omega) (by omega),z,mul_zero]

lemma inside_left (hb : bands n k A B) (a : Index) (r : ℕ) (h : ℤ)
    (hi : 0 ≤ a.2) (hh : a.2 + h < 0) :
    (a.2:ℂ)*A r h + (a.1:ℂ)*B r h = 0 := by
  have b0 : B r h = 0 := by
    by_contra e
    have := (hb.2.1 r h e).2.2.1
    omega
  rw [b0,mul_zero,add_zero]
  by_cases e : A r h = 0
  · rw [e,mul_zero]
  have := (hb.1 r h e).2.2.1
  rw [show a.2 = 0 by omega,Int.cast_zero,zero_mul]

lemma inside_right (hb : bands n k A B) (a : Index) (r : ℕ) (h : ℤ)
    (hr : 1 ≤ r) (hk : a.1+r ≤ k)
    (hi : a.2 ≤ (n*a.1:ℕ)) (hh : ↑(n*(a.1+r)) < a.2 + h) :
    (a.2:ℂ)*A r h + (a.1:ℂ)*B r h = 0 := by
  rw [Nat.mul_add,Nat.cast_add] at hh
  by_cases e : ↑(n*r) + (1:ℤ) < h
  · have a0 : A r h = 0 := by
      by_contra he
      exact (not_lt_of_ge (hb.1 r h he).2.2.2) e
    have b0 : B r h = 0 := by
      by_contra he
      exact (not_lt_of_ge (hb.2.1 r h he).2.2.2) e
    rw [a0,b0,mul_zero,mul_zero,add_zero]
  rw [show a.2 = ↑(n*a.1) by omega]
  by_cases j : a.1 = 0
  · simp [j]
  · rw [show h = ↑(n*r)+1 by omega,hb.2.2 r hr (by omega)]
    push_cast
    ring

end Bands

section Recovery
variable {n k : ℕ} {A B : Row} {D : Op}

lemma respect (hb : bands n k A B) (hd : raises k 1 D) (hf : formula k A B D) :
    charts n D := by
  intro a b hne
  obtain ⟨hl,hu⟩ := hd a b hne
  let r := b.1-a.1
  let h := b.2-a.2
  have e : a.1+r = b.1 := by unfold r;omega
  have c : a.2+h = b.2 := by unfold h;omega
  rw [hf _ _ hu] at hne
  constructor
  · intro hi
    exact le_of_not_gt fun he => hne (inside_left hb a r h hi (by omega))
  · intro hi
    exact le_of_not_gt fun he => hne (inside_right hb a r h
      (by unfold r;omega) (by omega) hi (by rwa [e,c]))

lemma determine (hb : bands n k A B) (hd : raises k 1 D) (hf : formula k A B D) :
    A = alpha D ∧ B = beta D := by
  constructor
  · funext r h
    by_cases he : r ≤ k
    · simpa [alpha] using (read_formula hf (0,1) r h (by simpa using he)).symm
    · have z : A r h = 0 := by
        by_contra ha
        exact he (hb.1 r h ha).2.1
      rw [z,eq_comm]
      by_contra ha
      have bad := (hd (0,1) (jump (0,1) r h) ha).2
      exact he (by simpa [jump] using bad)
  · funext r h
    by_cases he : r < k
    · simpa [beta] using (read_formula hf (1,0) r h (by dsimp;omega)).symm
    · have z : B r h = 0 := by
        by_contra ha
        exact he (hb.2.1 r h ha).2.1
      rw [z,eq_comm]
      by_contra ha
      have bad := (hd (1,0) (jump (1,0) r h) ha).2
      simp only [jump] at bad
      omega

lemma unique_matrix {T : Op} (hd : raises k 1 D) (hf : formula k A B D)
    (ht : raises k 1 T) (hg : formula k A B T) : T = D := by
  apply columns
  intro a b
  by_cases h : b.1 ≤ k
  · rw [hf _ _ h,hg _ _ h]
  · have z (S : Op) (hs : raises k 1 S) : entry S a b = 0 := by
      by_contra e
      exact h (hs _ _ e).2
    rw [z T ht,z D hd]

/-- Construct finite columns directly. No finiteness is assumed about
the input rows beyond the explicitly solved band conditions. -/
lemma build (hb : bands n k A B) : ∃ T : Op, raises k 1 T ∧ formula k A B T := by
  let c (a b : Index) := if b.1 ≤ k then
    (a.2:ℂ)*A (b.1-a.1) (b.2-a.2) + (a.1:ℂ)*B (b.1-a.1) (b.2-a.2) else 0
  have box (a b : Index) (he : c a b ≠ 0) :
      a.1+1 ≤ b.1 ∧ b.1 ≤ k ∧ a.2-1 ≤ b.2 ∧ b.2 ≤ a.2 + ↑(n*k) + (1:ℤ) := by
    unfold c at he
    split at he
    · have hnk : ↑(n*(b.1-a.1)) ≤ (↑(n*k):ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_left n (by omega))
      by_cases ha : A (b.1-a.1) (b.2-a.2) = 0
      · have he' : B (b.1-a.1) (b.2-a.2) ≠ 0 := by
          intro hz
          simp [hz,ha] at he
        have := hb.2.1 _ _ he'
        omega
      · have := hb.1 _ _ ha
        omega
    · contradiction
  let v (a : Index) : V := Finsupp.onFinset
    (Finset.range (k+1) ×ˢ Finset.Icc (a.2-1) (a.2+↑(n*k)+1)) (c a) (by
      intro b he
      have hl := box a b he
      rw [Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
      omega)
  let T : Op := Finsupp.linearCombination ℂ v
  have he (a b : Index) : entry T a b = c a b := by
    unfold entry T mon
    rw [Finsupp.linearCombination_single,one_smul]
    rfl
  refine ⟨T,?_,?_⟩
  · intro a b h
    rw [he] at h
    exact ⟨(box a b h).1,(box a b h).2.1⟩
  · intro a b h
    rw [he]
    exact if_pos h

end Recovery

section Equivalence
variable {n k : ℕ}

lemma source_unique {U : Op} {p : parameters n k} (hp : represents n k p U) :
    p.val = (alpha (successive U (k+1)),beta (successive U (k+1))) := by
  obtain ⟨D,hd,hf,rfl⟩ := hp
  rw [left_inverse (vanishing hd)]
  obtain ⟨e,g⟩ := determine p.property hd hf
  exact Prod.ext e g

lemma target_unique (p : parameters n k) : ∃! U : Op, represents n k p U := by
  obtain ⟨D,hd,hf⟩ := build p.property
  refine ⟨exp D,⟨D,hd,hf,rfl⟩,?_⟩
  rintro U ⟨T,ht,hg,rfl⟩
  rw [unique_matrix hd hf ht hg]

lemma realizes (p : parameters n k) (U : Op) (h : represents n k p U) :
    normalized n k U ∧ formula k p.val.1 p.val.2 (successive U (k+1)) ∧
    ∃ W : Op, normalized n k W ∧ U*W = 1 ∧ W*U = 1 := by
  obtain ⟨D,hd,hf,rfl⟩ := h
  have ht : triangular n k D := ⟨hd,respect p.property hd hf⟩
  have hs := shifts_deriv hd (formula_shifts hf)
  rw [left_inverse (vanishing hd)]
  exact ⟨normal_exp ht hs,hf,normal_inverse ht hs⟩

lemma characterization (U : Op) :
    normalized n k U ↔ ∃! p : parameters n k, represents n k p U := by
  constructor
  · intro hu
    let D := successive U (k+1)
    have ht : triangular n k D := tri_log hu.1 _
    have hs : additiveShifts k D := deriv_shifts (rule_log hu)
    refine ⟨⟨⟨alpha D,beta D⟩,exact_bands ht hs⟩,
      ⟨D,ht.1,all_entries ht.1 hs,right_inverse (vanishing hu.1.1)⟩,?_⟩
    exact fun _ hp => Subtype.ext (source_unique hp)
  · rintro ⟨p,hp,_⟩
    exact (realizes p U hp).1

end Equivalence

section Restriction
variable {k : ℕ} {D T : Op}

/-- Equality in the output through degree k only uses input through k. -/
lemma low_apply (hd : raises k 1 D) (he : below k D T) {f g : V}
    (h : ∀ b : Index, b.1 ≤ k → f b = g b) (b : Index) (hb : b.1 ≤ k) :
    D f b = T g b := by
  have eq : D g b = T g b := by
    clear h
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add,Finsupp.add_apply,hx,hy]
    | single a z =>
      rw [single_eq,map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply]
      exact congrArg (z • ·) (he a b hb)
  rw [← eq,← sub_eq_zero,← Finsupp.sub_apply,← map_sub]
  let w := f-g
  change D w b = 0
  conv => lhs; rw [← split_basis w,map_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  have z : D (mon a) b = 0 := by
    by_contra hn
    obtain ⟨hl,_⟩ := hd a b hn
    exact (Finsupp.mem_support_iff.mp ha) (by
      unfold w
      rw [Finsupp.sub_apply,h a (by omega),sub_self])
  rw [map_smul,Finsupp.smul_apply,z,smul_zero]

lemma restrict_exp (hd : raises k 1 D) (ht : raises (k+1) 1 T)
    (he : below k D T) : below k (exp D) (exp T) := by
  have pow (j : ℕ) : below k (D^j) (T^j) := by
    induction j with
    | zero => simp [below]
    | succ j ih =>
      rw [pow_succ',pow_succ']
      intro a b hb
      exact low_apply hd he (ih a) b hb
  intro a b hb
  rw [exp_eq_sum (pow_eq_zero_of_le (show k+1 ≤ k+1+1 by omega) (vanishing hd)),
    exp_eq_sum (vanishing ht)]
  unfold entry
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : (D^j) (mon a) b = (T^j) (mon a) b := pow j a b hb
  rw [h]

end Restriction

/-- Passing from order k to k+1 reveals a new row of normal
coefficients. Its far end is forced by the last tangential row. -/
def extendB (n k : ℕ) (A B : Row) : Row := fun r h =>
  if r = k ∧ 1 ≤ r ∧ h = ↑(n*k)+1 then -(n:ℂ)*A r h else B r h

lemma extend_bands {n k : ℕ} {A B : Row} (hb : bands n k A B) :
    bands n (k+1) A (extendB n k A B) := by
  refine ⟨?_,?_,?_⟩
  · intro r h ha
    have := hb.1 r h ha
    omega
  · intro r h he
    unfold extendB at he
    split at he
    · rename_i hh
      have ha : A r h ≠ 0 := right_ne_zero_of_mul he
      have := hb.1 r h ha
      omega
    · have := hb.2.1 r h he
      omega
  · intro r hr hk
    by_cases he : r = k
    · subst r; simp [extendB,hr]
    · simpa [extendB,he] using hb.2.2 r hr (by omega)

lemma prolong {n k : ℕ} {U : Op} (hu : normalized n k U) :
    ∃ T : Op, normalized n (k+1) T ∧ below k U T := by
  obtain ⟨p,hp,_⟩ := (characterization _).mp hu
  obtain ⟨D,hd,hf,rfl⟩ := hp
  obtain ⟨W,hw,hg⟩ := build (extend_bands p.property)
  refine ⟨exp W,normal_exp ⟨hw,respect (extend_bands p.property) hw hg⟩
    (shifts_deriv hw (formula_shifts hg)),restrict_exp hd hw ?_⟩
  intro a b hb
  rw [hf a b hb,hg a b (by omega)]
  unfold extendB
  split
  · rename_i h
    rw [show a.1 = 0 by omega,Nat.cast_zero,zero_mul,zero_mul]
  · rfl

lemma three_rays (n k : ℕ) : linearQuotient n k := by
  intro M N s t
  constructor
  · intro h
    let e : Plane := (1,0)
    let f : Plane := (0,1)
    obtain ⟨a,ha,he,hscale⟩ := h e (by simp [e])
    obtain ⟨b,_,hf,_⟩ := h f (by simp [f])
    obtain ⟨c,_,hc,_⟩ := h (e+f) (by simp [e,f])
    have eq : a • e + b • f = c • (e+f) := by
      apply N.injective
      rw [map_add,map_smul,map_smul,map_smul,← he,← hf,← map_add,hc]
    have ac : a = c := by simpa [e,f] using congrArg Prod.fst eq
    have bc : b = c := by simpa [e,f] using congrArg Prod.snd eq
    rw [bc,← ac] at hf
    refine ⟨a,ha,?_,hscale⟩
    intro v
    have ev : v.1 • e + v.2 • f = v := by ext <;> simp [e,f]
    conv => lhs; rw [← ev]
    conv => rhs; rw [← ev]
    rw [map_add,map_smul,map_smul,he,hf,map_add,map_smul,map_smul,smul_add,
      smul_comm v.1 a,smul_comm v.2 a]
  · rintro ⟨r,hr,he,ht⟩ v _
    exact ⟨r,hr,he v,ht⟩

section Degrees
variable {n k : ℕ}

def fillA (f : Slots n k → ℂ) : Row := fun r h =>
  if e : 1 ≤ r ∧ r ≤ k ∧ -1 ≤ h ∧ h ≤ ↑(n*r)+1 then
    f (.inl ⟨⟨r-1,by omega⟩,⟨(h+1).toNat,by
      change (h+1).toNat < n*(r-1+1)+3
      rw [Nat.sub_add_cancel e.1]
      omega⟩⟩)
  else 0

def fillB (f : Slots n k → ℂ) : Row := fun r h =>
  if e : 1 ≤ r ∧ r < k ∧ 0 ≤ h ∧ h ≤ ↑(n*r) then
    f (.inr ⟨⟨r-1,by omega⟩,⟨h.toNat,by
      change h.toNat < n*(r-1+1)+1
      rw [Nat.sub_add_cancel e.1]
      omega⟩⟩)
  else if 1 ≤ r ∧ r < k ∧ h = ↑(n*r)+1 then
    -(n:ℂ) * fillA f r h
  else 0

lemma fill_ok (f : Slots n k → ℂ) : bands n k (fillA f) (fillB f) := by
  refine ⟨?_,?_,?_⟩
  · intro r h e
    unfold fillA at e
    split at e
    · assumption
    · contradiction
  · intro r h e
    unfold fillB at e
    split at e
    · omega
    · split at e
      · omega
      · contradiction
  · intro r hr hk
    unfold fillB
    rw [dif_neg (by omega),if_pos (by omega)]

def filled (f : Slots n k → ℂ) : parameters n k :=
  ⟨(fillA f,fillB f),fill_ok f⟩

lemma fill_free (f : Slots n k → ℂ) : free n k (filled f) = f := by
  funext c
  rcases c with ⟨j,h⟩|⟨j,h⟩
  · change fillA f (j.val+1) (↑h.val-1) = _
    unfold fillA
    rw [dif_pos (by omega)]
    simp
  · change fillB f (j.val+1) h.val = _
    unfold fillB
    rw [dif_pos (by omega)]
    simp

lemma recover_a (p : parameters n k) : fillA (free n k p) = p.val.1 := by
  funext r h
  unfold fillA
  split
  · rename_i e
    simp only [free,Nat.sub_add_cancel e.1,Int.toNat_of_nonneg (by omega : 0 ≤ h+1),
      add_sub_cancel_right]
  · rename_i e
    by_contra bad
    exact e (p.property.1 r h (Ne.symm bad))

lemma recover_b (p : parameters n k) : fillB (free n k p) = p.val.2 := by
  funext r h
  unfold fillB
  split
  · rename_i e
    simp only [free,Nat.sub_add_cancel e.1,Int.toNat_of_nonneg e.2.2.1]
  · rw [recover_a]
    split
    · rename_i e
      rw [e.2.2,p.property.2.2 r e.1 e.2.1]
    · by_contra bad
      have := p.property.2.1 r h (Ne.symm bad)
      omega

lemma free_bijective (n k : ℕ) : Function.Bijective (free n k) := by
  have e : Function.LeftInverse filled (free n k) :=
    fun p => Subtype.ext (Prod.ext (recover_a p) (recover_b p))
  exact ⟨e.injective,fun f => ⟨filled f,fill_free f⟩⟩

lemma dimension_count (n k : ℕ) (hk : 0 < k) :
    Fintype.card (Slots n k) + 4 = n*k^2 + 4*k + 3 := by
  simp only [Slots,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc,show k+1-1 = k from rfl]
    have hb : (∑ i : Fin k, (n*(i.val+1)+1)) =
        (∑ i : Fin (k-1), (n*(i.val+1)+1)) + (n*k+1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Fin.sum_univ_castSucc]
      simp
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [hb]
    nlinarith

end Degrees

theorem curve_automorphisms :
    ∀ n k : ℕ, 0 < n →
    linearQuotient n k ∧ Function.Bijective (free n k) ∧
    (0 < k → Fintype.card (Slots n k) + 4 = n*k^2 + 4*k + 3) ∧
    (∀ U : Op, normalized n k U ↔ ∃! p : parameters n k, represents n k p U) ∧
    (∀ p : parameters n k, ∃! U : Op, represents n k p U) ∧
    (∀ (p : parameters n k) (U : Op), represents n k p U →
      normalized n k U ∧ formula k p.val.1 p.val.2 (successive U (k+1)) ∧
      ∃ W : Op, normalized n k W ∧ U*W = 1 ∧ W*U = 1) ∧
    (∀ U W : Op, normalized n k U → normalized n k W → normalized n k (U*W)) ∧
    (∀ U : Op, normalized n k U →
      ∃ T : Op, normalized n (k+1) T ∧ below k U T) := by
  intro n k _
  exact ⟨three_rays n k,free_bijective n k,dimension_count n k,characterization,
    target_unique,realizes,fun _ _ => normal_mul,fun _ => prolong⟩

end
end OMA.S_mo_335828

open OMA.S_mo_335828

theorem OMA.solution : type_of% @OMA.S_mo_335828.main := by
  exact curve_automorphisms
