import OMAStatements.S_mo_512160
import Mathlib

open OMA.S_mo_512160 MvPolynomial TensorProduct
namespace K
noncomputable section
variable {n : ℕ} {A : Type} [CommRing A]

abbrev S (n : ℕ) := Finset (Fin n)

def s (J : S n) (i : Fin n) : A := (-1 : A) ^ (J.filter (· < i)).card

lemma si (J : S n) (i j : Fin n) (h : j ∉ J) :
    s (A := A) (insert j J) i = if j < i then -s J i else s J i := by
  unfold s
  rw [Finset.filter_insert]
  split <;> simp [Finset.card_insert_of_notMem, h, pow_succ]

def T (i : Fin n) (x : S n → A) (J : S n) :=
  if i ∈ J then 0 else s J i * x (insert i J)

def E (i : Fin n) (x : S n → A) (J : S n) :=
  if i ∈ J then s J i * x (J.erase i) else 0

def D (f : Fin n → A) (x : S n → A) (J : S n) :=
  ∑ i, f i * T i x J

lemma tt (x : S n → A) (J : S n) (i j : Fin n) (h : i ≠ j) :
    T i (T j x) J = -T j (T i x) J := by
  by_cases a : i ∈ J
  · simp [T, a]
  by_cases b : j ∈ J
  · simp [T, b]
  simp only [T, Finset.mem_insert, h, h.symm, a, b, or_self, if_false, si J j i a,
    si J i j b, Finset.insert_comm i j]
  rcases lt_or_gt_of_ne h with l|l <;> simp [l, l.not_gt] <;> ring

lemma te (x : S n → A) (J : S n) (i j : Fin n) :
    T j (E i x) J + E i (T j x) J = if j = i then x J else 0 := by
  by_cases a : i ∈ J
  · let L := J.erase i
    have b : i ∉ L := Finset.notMem_erase _ _
    have c : J = insert i L := (Finset.insert_erase a).symm
    rw [c]
    by_cases h : j = i
    · subst j
      simp [T, E, b, si, ← mul_assoc]
      simp [s, ← mul_pow]
    by_cases d : j ∈ L
    · simp [T, E, d, b, h]
    simp only [T, E, Finset.mem_insert, h, d, b, or_self, if_false, true_or,
      if_true, Finset.erase_insert b, Finset.erase_insert_of_ne h,
      si L j i b, si (insert i L) i j (by simp [h,d]), si L i i b, lt_self_iff_false]
    rcases lt_or_gt_of_ne h with l|l <;> simp [l, l.not_gt] <;> ring
  · by_cases h : j = i
    · subst j
      simp [T, E, a, si, ← mul_assoc]
      simp [s, ← mul_pow]
    simp [T, E, h, Ne.symm h, a]

lemma cancel (g : Fin n → Fin n → A) (diag : ∀ i, g i i = 0)
    (anti : ∀ i j, i ≠ j → g i j = -g j i) (L : S n) :
    ∑ i ∈ L, ∑ j ∈ L, g i j = 0 := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, diag, zero_add]
    simp_rw [Finset.sum_insert h]
    rw [Finset.sum_add_distrib, ih, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j hj => by
      rw [anti i j (by rintro rfl; contradiction), neg_add_cancel]

lemma dd (f : Fin n → A) (x : S n → A) (J : S n) :
    D f (D f x) J = 0 := by
  trans ∑ i, ∑ j, f i * f j * T i (T j x) J
  · unfold D
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ J
    · simp [T,h]
    simp only [T,h,if_false,Finset.mul_sum,mul_assoc]
    exact Finset.sum_congr rfl fun j _ => by ring
  apply cancel
  · intro i
    simp [T]
  · intro i j h
    rw [tt x J i j h]
    ring

abbrev R (n : ℕ) := MvPolynomial (Fin n) ℤ

lemma hom (x : S n → R n) (i : Fin n) (J : S n) :
    D X (E i x) J + E i (D X x) J = X i * x J := by
  have he : E i (D X x) J = ∑ j, X j * E i (T j x) J := by
    by_cases h : i ∈ J
    · simp only [E,h,if_true,D,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [E,h]
  rw [he,D,← Finset.sum_add_distrib]
  simp_rw [← mul_add, te]
  simp

def F (L : S n) : R n →+* R n :=
  eval₂Hom C (fun j => if j ∈ L then 0 else X j)

lemma fx (L : S n) (j : Fin n) :
    F L (X j) = if j ∈ L then 0 else X j := by simp [F]

lemma dvdF (i : Fin n) (r : R n) : X i ∣ r - F {i} r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [F]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, fx]
    by_cases h : j = i
    · subst j
      simp
    simp [h, ← sub_mul, dvd_mul_of_dvd_left hp]

def P (L : S n) (x : S n → R n) (J : S n) :=
  if Disjoint J L then F L (x J) else 0

lemma pc (L : S n) (x : S n → R n) (hx : ∀ J, D X x J = 0) :
    ∀ J, D X (P L x) J = 0 := by
  intro J
  by_cases h : Disjoint J L
  · rw [← map_zero (F L), ← hx J]
    unfold D
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ L <;> by_cases hj' : j ∈ J <;>
      simp [T,P,h,hj,hj',Finset.disjoint_insert_left,map_mul,fx,s]
  apply Finset.sum_eq_zero
  intro j _
  simp [T,P,Finset.disjoint_insert_left,h]

lemma pp (L : S n) (i : Fin n) (x : S n → R n) :
    P {i} (P L x) = P (insert i L) x := by
  have eq : (F {i}).comp (F L) = F (insert i L) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [F]
    intro j
    by_cases a : j ∈ L <;> by_cases b : j = i <;> simp [fx,a,b] <;> split <;> simp [fx]
  funext J
  simp only [P,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
  split_ifs <;> simp_all [← RingHom.comp_apply]

lemma dsub (x y : S n → R n) (J : S n) :
    D X (x - y) J = D X x J - D X y J := by
  unfold D
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : j ∈ J <;> simp [T,a,mul_sub]

lemma step (i : Fin n) (x : S n → R n) (hx : ∀ J, D X x J = 0) :
    ∃ y, ∀ J, D X y J = x J - P {i} x J := by
  let z := x - P {i} x
  have hz : D X z = 0 := by
    funext J
    simp [z,dsub,hx,pc _ x hx]
  have div : ∀ J, X i ∣ E i z J := by
    intro J
    by_cases h : i ∈ J
    · simp only [E,h,if_true,z,Pi.sub_apply,P,Finset.disjoint_singleton_right,
        Finset.notMem_erase]
      exact dvd_mul_of_dvd_right (dvdF i _) _
    simp [E,h]
  choose y hy using div
  refine ⟨y, fun J => mul_left_cancel₀ (X_ne_zero i) ?_⟩
  change _ = X i * z J
  rw [← hom z i J, hz, show E i (0 : S n → R n) J = 0 by simp [E], add_zero]
  unfold D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : j ∈ J <;> simp [T,a,hy]
  ring

lemma allSteps (x : S n → R n) (hx : ∀ J, D X x J = 0) (L : S n) :
    ∃ y, ∀ J, D X y J = x J - P L x J := by
  induction L using Finset.induction_on with
  | empty =>
    have eq : F (∅ : S n) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [F]
    exact ⟨0, fun J => by simp [D,T,P,eq]⟩
  | @insert i L _ ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨w,hw⟩ := step i _ (pc L x hx)
    refine ⟨y - (0 - w), fun J => ?_⟩
    rw [dsub,dsub,hy,hw,pp]
    simp [show D X (0 : S n → R n) J = 0 by simp [D,T]]

def pad {p : ℕ} (x : KoszulMod A n p) (J : S n) :=
  if h : J.card = p then x ⟨J,h⟩ else 0

def res (p : ℕ) (x : S n → A) : KoszulMod A n p := fun J => x J.val

lemma dr (f : Fin n → A) (p : ℕ) (x : S n → A)
    (J : {J : S n // J.card = p}) :
    koszulDiff A n f p (res (p+1) x) J = D f x J.val := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, D]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : i ∈ J.val <;> simp [a,T,res,s]
  ring

lemma rp {p : ℕ} (x : KoszulMod A n p) : res p (pad x) = x := by
  funext J
  simp [res,pad,J.property]

lemma dp (f : Fin n → A) (p : ℕ) (x : KoszulMod A n (p+1)) :
    pad (koszulDiff A n f p x) = D f (pad x) := by
  funext J
  by_cases h : J.card = p
  · rw [← dr f p (pad x) ⟨J,h⟩,rp]
    simp [pad,h]
  simp only [pad,h,dif_neg,not_false_eq_true]
  symm
  apply Finset.sum_eq_zero
  intro i _
  by_cases a : i ∈ J <;> simp [T,a,pad,Finset.card_insert_of_notMem,h]

lemma solve {p : ℕ} (x : KoszulMod (R n) n p)
    (hx : ∀ J, D X (pad x) J = 0)
    (he : eval (0 : Fin n → ℤ) (pad x ∅) = 0) :
    ∃ y, koszulDiff (R n) n X p y = x := by
  have eq : F (Finset.univ : S n) = C.comp (eval (0 : Fin n → ℤ)) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp [F]
  obtain ⟨y,hy⟩ := allSteps _ hx Finset.univ
  refine ⟨res (p+1) y, ?_⟩
  funext J
  rw [dr,hy,sub_eq_self.mpr (show P Finset.univ (pad x) J.val = 0 by
    unfold P
    split
    next h =>
        have e : J.val = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
          Finset.disjoint_left.mp h hi (Finset.mem_univ i)
        rw [e,eq,RingHom.comp_apply,he,map_zero]
    · rfl)]
  simp [pad,J.property]

abbrev Idx (n p : ℕ) := { J : S n // J.card = p }

lemma base (n : ℕ) (A : Type) [CommRing A] [Algebra (R n) A] (f : Fin n → A)
    (hf : ∀ i, algebraMap (R n) A (X i) = f i) :
    ∃ e : ∀ p : ℕ, (A ⊗[R n] KoszulMod (R n) n p) ≃ₗ[A] KoszulMod A n p,
      ∀ p z, e p (LinearMap.lTensor A (koszulDiff (R n) n X p) z) =
        koszulDiff A n f p (e (p+1) z) := by
  classical
  let e := fun p => TensorProduct.piScalarRight (R n) A A (Idx n p)
  refine ⟨e, fun p z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    rw [LinearMap.lTensor_tmul]
    funext J
    change (koszulDiff (R n) n X p x J) • a =
      koszulDiff A n f p (fun I => x I • a) J
    simp only [koszulDiff,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def,map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp [hf]
    ring

end
end K

open K in
theorem OMA.solution : type_of% @OMA.S_mo_512160.main := by
  refine ⟨?_, ?_, base⟩
  · intro A _ n f p x
    have h := dp f p (koszulDiff A n f (p+1) x)
    rw [dp f (p+1) x] at h
    apply_fun res p at h
    rw [rp] at h
    exact h.trans (funext fun J => dd f (pad x) J.val)
  intro n
  constructor
  · intro p x hx
    apply solve
    · intro J
      rw [← dp,hx]
      simp [pad]
    simp [pad]
  intro x
  constructor
  · intro hx
    apply solve
    · intro J
      apply Finset.sum_eq_zero
      intro i _
      by_cases a : i ∈ J <;> simp [T,a,pad,Finset.card_insert_of_notMem]
    simpa [pad] using hx
  · rintro ⟨y,rfl⟩
    simp [koszulDiff]
