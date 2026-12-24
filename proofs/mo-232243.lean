import OMAStatements.S_mo_232243
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_232243

theorem kmul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h
  simp only [K.add_neg, K.add_assoc] at h2
  rw [K.add_comm (K.mul a K.zero) K.zero, K.zero_add] at h2
  exact h2.symm

def kRing (K : FieldData) : CommRing K.Carrier where
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by
    show K.add a K.zero = a
    rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := fun a => by
    show K.add (K.neg a) a = K.zero
    rw [K.add_comm]; exact K.add_neg a
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c, K.mul_comm c]
  zero_mul := fun a => by
    show K.mul K.zero a = K.zero
    rw [K.mul_comm]; exact kmul_zero K a
  mul_zero := kmul_zero K
  mul_comm := K.mul_comm
  sub := fun a b => K.add a (K.neg b)
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)

def aGroup {K : FieldData} (A : AugAlg K) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  add_comm := A.add_comm
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg a
  sub := fun a b => A.add a (A.neg b)
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

section lemmas
variable {K : FieldData} (A : AugAlg K)

theorem kneg_neg (c : K.Carrier) : K.neg (K.neg c) = c := by
  letI := kRing K; exact neg_neg c
theorem kneg_zero : K.neg K.zero = K.zero := by
  letI := kRing K; exact neg_zero
theorem kmul_one (c : K.Carrier) : K.mul c K.one = c := by
  letI := kRing K; exact mul_one c
theorem kadd_zero (c : K.Carrier) : K.add c K.zero = c := by
  letI := kRing K; exact add_zero c
theorem kneg_add (a b : K.Carrier) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  letI := kRing K; exact neg_add a b
theorem kneg_mul (a b : K.Carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  letI := kRing K; exact neg_mul a b
theorem kadd_eq_zero (a b : K.Carrier) (h : K.add a b = K.zero) (hb : b = K.zero) : a = K.zero := by
  letI := kRing K
  subst hb
  have : a + 0 = 0 := h
  rwa [add_zero] at this

theorem a_add_zero (x : A.Carrier) : A.add x A.zero = x := by
  letI := aGroup A; exact add_zero x
theorem a_add_left_cancel {x y z : A.Carrier} (h : A.add x y = A.add x z) : y = z := by
  letI := aGroup A; exact add_left_cancel (a := x) h
theorem a_self_eq_add {x y : A.Carrier} (h : x = A.add x y) : y = A.zero := by
  letI := aGroup A
  have : x + y = x + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this
theorem a_mul_zero (x : A.Carrier) : A.mul x A.zero = A.zero := by
  apply a_self_eq_add A (x := A.mul x A.zero)
  rw [← A.left_distrib, A.zero_add]
theorem a_zero_mul (x : A.Carrier) : A.mul A.zero x = A.zero := by
  apply a_self_eq_add A (x := A.mul A.zero x)
  rw [← A.right_distrib, A.zero_add]
theorem a_smul_zero (c : K.Carrier) : A.smul c A.zero = A.zero := by
  apply a_self_eq_add A (x := A.smul c A.zero)
  rw [← A.smul_add, A.zero_add]
theorem a_zero_smul (x : A.Carrier) : A.smul K.zero x = A.zero := by
  apply a_self_eq_add A (x := A.smul K.zero x)
  rw [← A.add_smul, K.zero_add]
theorem a_neg_unique {x y : A.Carrier} (h : A.add x y = A.zero) : y = A.neg x := by
  letI := aGroup A
  have h' : x + y = 0 := h
  exact (neg_eq_of_add_eq_zero_right h').symm
theorem a_neg_smul (c : K.Carrier) (x : A.Carrier) :
    A.smul (K.neg c) x = A.neg (A.smul c x) := by
  apply a_neg_unique
  rw [← A.add_smul, K.add_neg, a_zero_smul]
theorem a_neg_mul (x y : A.Carrier) : A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply a_neg_unique
  rw [← A.right_distrib, A.add_neg, a_zero_mul]
theorem a_mul_neg (x y : A.Carrier) : A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply a_neg_unique
  rw [← A.left_distrib, A.add_neg, a_mul_zero]
theorem a_aug_zero : A.aug A.zero = K.zero := by
  have h := A.aug_add A.zero A.zero
  rw [A.zero_add] at h
  letI := kRing K
  have h' : A.aug A.zero = A.aug A.zero + A.aug A.zero := h
  have : A.aug A.zero + 0 = A.aug A.zero + A.aug A.zero := by rw [add_zero]; exact h'
  exact (add_left_cancel this).symm
theorem a_aug_neg (x : A.Carrier) : A.aug (A.neg x) = K.neg (A.aug x) := by
  have h := A.aug_add x (A.neg x)
  rw [A.add_neg, a_aug_zero] at h
  letI := kRing K
  have h' : (0 : K.Carrier) = A.aug x + A.aug (A.neg x) := h
  exact (neg_eq_of_add_eq_zero_right h'.symm).symm
theorem a_smul_one_aug (c : K.Carrier) : A.aug (A.smul c A.one) = c := by
  rw [A.aug_smul, A.aug_one, kmul_one]

end lemmas

end OMA.S_mo_232243

namespace OMA.S_mo_232243

section part2
variable {K : FieldData} (A : AugAlg K)

theorem g_cancel (u v : A.Carrier) : A.add u (A.add v (A.neg u)) = v := by
  letI := aGroup A
  exact (show u + (v + -u) = v by abel)

theorem iap_mono {q : Nat} {x : A.Carrier} (h : InAugPower A q x) :
    ∀ p, p ≤ q → InAugPower A p x := by
  induction h with
  | zero x => intro p hp; rw [Nat.le_zero.mp hp]; exact InAugPower.zero x
  | zero_elem q => intro p _; exact InAugPower.zero_elem p
  | prod ha hx ih =>
    intro p hp
    rcases p with _ | p
    · exact InAugPower.zero _
    · exact InAugPower.prod ha (ih p (by omega))
  | add _ _ ih1 ih2 => intro p hp; exact InAugPower.add (ih1 p hp) (ih2 p hp)
  | smul c _ ih => intro p hp; exact InAugPower.smul c (ih p hp)

theorem iap_left_any (x : A.Carrier) {q : Nat} {y : A.Carrier} (hy : InAugPower A q y) :
    InAugPower A q (A.mul x y) := by
  have ha : A.aug (A.add x (A.neg (A.smul (A.aug x) A.one))) = K.zero := by
    rw [A.aug_add, a_aug_neg, a_smul_one_aug, K.add_neg]
  have e : A.mul x y = A.add (A.smul (A.aug x) y)
      (A.mul (A.add x (A.neg (A.smul (A.aug x) A.one))) y) := by
    rw [A.right_distrib, a_neg_mul, A.smul_mul_left, A.one_mul, g_cancel]
  rw [e]
  exact InAugPower.add (InAugPower.smul _ hy) (iap_mono A (InAugPower.prod ha hy) q (by omega))

theorem iap_mul {p : Nat} {x : A.Carrier} (hx : InAugPower A p x) :
    ∀ {q : Nat} {y : A.Carrier}, InAugPower A q y → InAugPower A (p + q) (A.mul x y) := by
  induction hx with
  | zero x => intro q y hy; rw [Nat.zero_add]; exact iap_left_any A x hy
  | zero_elem p => intro q y _; rw [a_zero_mul]; exact InAugPower.zero_elem _
  | prod ha hx ih =>
    intro q y hy
    rename_i p' a x'
    rw [A.mul_assoc, show p' + 1 + q = (p' + q) + 1 by omega]
    exact InAugPower.prod ha (ih hy)
  | add _ _ ih1 ih2 =>
    intro q y hy
    rw [A.right_distrib]
    exact InAugPower.add (ih1 hy) (ih2 hy)
  | smul c _ ih =>
    intro q y hy
    rw [A.smul_mul_left]
    exact InAugPower.smul c (ih hy)

theorem iap_gr (p q : Nat) (x₁ x₂ y₁ y₂ : A.Carrier)
    (h2 : InAugPower A p x₂) (h3 : InAugPower A q y₁)
    (h5 : InAugPower A (p + 1) (A.add x₁ (A.neg x₂)))
    (h6 : InAugPower A (q + 1) (A.add y₁ (A.neg y₂))) :
    InAugPower A (p + q + 1) (A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂))) := by
  have e : A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂)) =
      A.add (A.mul (A.add x₁ (A.neg x₂)) y₁) (A.mul x₂ (A.add y₁ (A.neg y₂))) := by
    rw [A.right_distrib, A.left_distrib, a_neg_mul, a_mul_neg]
    letI := aGroup A
    exact (show A.mul x₁ y₁ + -(A.mul x₂ y₂) =
      A.mul x₁ y₁ + -(A.mul x₂ y₁) + (A.mul x₂ y₁ + -(A.mul x₂ y₂)) by abel)
  rw [e]
  have a1 := iap_mul A h5 h3
  have a2 := iap_mul A h2 h6
  rw [show p + 1 + q = p + q + 1 by omega] at a1
  rw [show p + (q + 1) = p + q + 1 by omega] at a2
  exact InAugPower.add a1 a2

end part2

theorem graded_part (K : FieldData) (G : GradedConnectedAlg K) (p : Nat) (x : G.Carrier)
    (h : InAugPower G.toAugAlg p x) : ∀ d, d < p → G.proj d x = G.zero := by
  have pz : ∀ d, G.proj d G.zero = G.zero := by
    intro d
    apply a_self_eq_add G.toAugAlg (x := G.proj d G.zero)
    show G.proj d G.zero = G.add (G.proj d G.zero) (G.proj d G.zero)
    rw [← G.proj_add, G.zero_add]
  induction h with
  | zero x => intro d hd; omega
  | zero_elem p => intro d _; exact pz d
  | prod ha hx ih =>
    intro d hd
    rename_i p a x
    refine G.proj_mul_vanish 1 p a x (fun d' hd' => ?_) ih d (by omega)
    rw [show d' = 0 by omega, G.proj_zero_eq, ha]
    exact a_zero_smul G.toAugAlg _
  | add _ _ ih1 ih2 =>
    intro d hd
    rw [G.proj_add, ih1 d hd, ih2 d hd, G.zero_add]
  | smul c _ ih =>
    intro d hd
    rw [G.proj_smul, ih d hd]
    exact a_smul_zero G.toAugAlg c

end OMA.S_mo_232243

namespace OMA.S_mo_232243

section part1
variable {K : FieldData} (A : AugAlg K)

theorem eval_append (z1 z2 : Cobar0 K A) :
    cobarEval A (z1 ++ z2) = A.add (cobarEval A z1) (cobarEval A z2) := by
  induction z1 with
  | nil => simp [cobarEval, A.zero_add]
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    simp only [List.cons_append, cobarEval, ih, A.add_assoc]

theorem eval_neg (z : Cobar0 K A) : cobarEval A (cobarNeg A z) = A.neg (cobarEval A z) := by
  induction z with
  | nil =>
    simp only [cobarNeg, cobarEval]
    letI := aGroup A
    exact (show (0 : A.Carrier) = -0 by simp)
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    simp only [cobarNeg, cobarEval, ih, a_neg_smul]
    letI := aGroup A
    exact (show -(A.smul c (wordProd A w)) + -(cobarEval A z) =
      -(A.smul c (wordProd A w) + cobarEval A z) by abel)

theorem neg_append (z1 z2 : Cobar0 K A) :
    cobarNeg A (z1 ++ z2) = cobarNeg A z1 ++ cobarNeg A z2 := by
  induction z1 with
  | nil => rfl
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    simp only [List.cons_append, cobarNeg, ih]

theorem wp_append (L R : List (AugElem A)) (x : AugElem A) :
    wordProd A (L ++ x :: R) = A.mul (wordProd A L) (A.mul x.val (wordProd A R)) := by
  induction L with
  | nil => simp [wordProd, A.one_mul]
  | cons a L ih => simp only [List.cons_append, wordProd, ih, A.mul_assoc]

theorem g_zero3 (X : A.Carrier) : A.add X (A.add (A.neg X) A.zero) = A.zero := by
  letI := aGroup A
  exact (show X + (-X + 0) = 0 by abel)

theorem sound {z : Cobar0 K A} (h : IsCobarBdry A z) : cobarEval A z = A.zero := by
  induction h with
  | nil => rfl
  | d_bar c L R a b hab =>
    simp only [cobarEval, wp_append, a_neg_smul, A.mul_assoc]
    exact g_zero3 A _
  | lin_zero w =>
    simp only [cobarEval, a_zero_smul, A.zero_add]
  | lin_add c₁ c₂ w =>
    simp only [cobarEval, a_neg_smul, A.add_smul]
    letI := aGroup A
    exact (show A.smul c₁ (wordProd A w) + (A.smul c₂ (wordProd A w) +
      (-(A.smul c₁ (wordProd A w) + A.smul c₂ (wordProd A w)) + 0)) = 0 by abel)
  | lin_zero_elem c L R hz =>
    simp only [cobarEval, wp_append, a_zero_mul, a_mul_zero, a_smul_zero, A.zero_add]
  | lin_add_elem c L R a b hab =>
    simp only [cobarEval, wp_append, A.right_distrib, A.left_distrib, A.smul_add, a_neg_smul]
    letI := aGroup A
    exact (show A.smul c (A.mul (wordProd A L) (A.mul a.val (wordProd A R))) +
      A.smul c (A.mul (wordProd A L) (A.mul b.val (wordProd A R))) +
      (-(A.smul c (A.mul (wordProd A L) (A.mul a.val (wordProd A R)))) +
      (-(A.smul c (A.mul (wordProd A L) (A.mul b.val (wordProd A R)))) + 0)) = 0 by abel)
  | lin_smul_elem c s L R a hsa =>
    simp only [cobarEval, wp_append, A.smul_mul_left, A.smul_mul_right, a_neg_smul, A.mul_smul]
    exact g_zero3 A _
  | append _ _ ih1 ih2 =>
    rw [eval_append, ih1, ih2, A.zero_add]
  | swap_mid _ ih =>
    rename_i z1 z2 z3 _
    rw [eval_append, eval_append] at ih ⊢
    rw [← ih]
    letI := aGroup A
    exact (show cobarEval A z1 + cobarEval A z3 + cobarEval A z2 =
      cobarEval A z1 + cobarEval A z2 + cobarEval A z3 by abel)
  | sub_cancel _ _ ih1 ih2 =>
    rename_i z1 z2 _ _
    rw [eval_append, eval_neg, ih2] at ih1
    letI := aGroup A
    have : cobarEval A z1 + -0 = 0 := ih1
    rw [neg_zero, add_zero] at this
    exact this

/-! Permutation closure. -/

theorem bd_sm (z1 z2 z3 z4 : Cobar0 K A) (h : IsCobarBdry A (z1 ++ z2 ++ z3 ++ z4)) :
    IsCobarBdry A (z1 ++ z3 ++ z2 ++ z4) := by
  have h1 : IsCobarBdry A (z1 ++ (z2 ++ z3) ++ z4) := by simpa only [List.append_assoc] using h
  have h2 := IsCobarBdry.swap_mid h1
  have h3 := IsCobarBdry.swap_mid (z₁ := z1 ++ z4) (z₂ := z2) (z₃ := z3)
    (by simpa only [List.append_assoc] using h2)
  have h4 := IsCobarBdry.swap_mid (z₁ := z1) (z₂ := z4) (z₃ := z3 ++ z2)
    (by simpa only [List.append_assoc] using h3)
  simpa only [List.append_assoc] using h4

theorem bd_perm_aux {l1 l2 : Cobar0 K A} (p : l1.Perm l2) :
    ∀ pre, IsCobarBdry A (pre ++ l1) → IsCobarBdry A (pre ++ l2) := by
  induction p with
  | nil => intro pre h; exact h
  | cons x _ ih =>
    intro pre h
    have := ih (pre ++ [x]) (by simpa only [List.append_assoc, List.singleton_append] using h)
    simpa only [List.append_assoc, List.singleton_append] using this
  | swap x y l =>
    intro pre h
    have := bd_sm A pre [y] [x] l (by simpa using h)
    simpa using this
  | trans _ _ ih1 ih2 => intro pre h; exact ih2 pre (ih1 pre h)

theorem bd_perm {l1 l2 : Cobar0 K A} (h : IsCobarBdry A l1) (p : l1.Perm l2) :
    IsCobarBdry A l2 := by
  simpa using bd_perm_aux A p [] (by simpa using h)

theorem bd_pair (c : K.Carrier) (w : List (AugElem A)) :
    IsCobarBdry A [(c, w), (K.neg c, w)] := by
  have h := IsCobarBdry.lin_add (A := A) c (K.neg c) w
  rw [K.add_neg] at h
  exact IsCobarBdry.sub_cancel (z₂ := [(K.zero, w)]) h (IsCobarBdry.lin_zero w)

theorem bd_refl (z : Cobar0 K A) : IsCobarBdry A (z ++ cobarNeg A z) := by
  induction z with
  | nil => exact IsCobarBdry.nil
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    have := IsCobarBdry.append (bd_pair A c w) ih
    refine bd_perm A this ?_
    simp only [cobarNeg, List.cons_append, List.nil_append]
    exact List.Perm.cons _ (List.perm_middle).symm

def Eqv (z z' : Cobar0 K A) : Prop := IsCobarBdry A (z ++ cobarNeg A z')

theorem eqv_trans {z1 z2 z3 : Cobar0 K A} (h12 : Eqv A z1 z2) (h23 : Eqv A z2 z3) :
    Eqv A z1 z3 := by
  unfold Eqv at *
  refine IsCobarBdry.sub_cancel (z₂ := z2 ++ cobarNeg A z3) ?_ h23
  have := IsCobarBdry.append h12 (bd_refl A (cobarNeg A z3))
  refine bd_perm A this ?_
  rw [neg_append]
  simp only [List.append_assoc]
  refine List.Perm.append_left z1 ?_
  exact List.perm_append_comm_assoc _ _ _

theorem eqv_append {z1 z1' z2 z2' : Cobar0 K A} (h1 : Eqv A z1 z1') (h2 : Eqv A z2 z2') :
    Eqv A (z1 ++ z2) (z1' ++ z2') := by
  unfold Eqv at *
  have := IsCobarBdry.append h1 h2
  refine bd_perm A this ?_
  rw [neg_append]
  simp only [List.append_assoc]
  refine List.Perm.append_left z1 ?_
  exact List.perm_append_comm_assoc _ _ _

theorem aug_mul_mem (a b : AugElem A) : A.aug (A.mul a.val b.val) = K.zero := by
  rw [A.aug_mul, a.2]
  letI := kRing K
  exact zero_mul (A.aug b.val)

theorem eqv_word : ∀ (n : Nat) (w : List (AugElem A)) (c : K.Carrier), w.length = n + 1 →
    ∃ a : AugElem A, Eqv A [(c, w)] [(c, [a])] := by
  intro n
  induction n with
  | zero =>
    intro w c hw
    match w, hw with
    | [a], _ => exact ⟨a, bd_pair A c [a]⟩
  | succ n ih =>
    intro w c hw
    match w, hw with
    | a1 :: a2 :: r, hw =>
      obtain ⟨a, ha⟩ := ih (⟨A.mul a1.val a2.val, aug_mul_mem A a1 a2⟩ :: r) c
        (by simp at hw ⊢; omega)
      refine ⟨a, eqv_trans A ?_ ha⟩
      have := IsCobarBdry.d_bar (K.neg c) [] r a1 a2 (aug_mul_mem A a1 a2)
      rw [kneg_neg] at this
      refine bd_perm A this ?_
      exact List.Perm.swap _ _ _

theorem eqv_single (c : K.Carrier) (w : List (AugElem A)) :
    ∃ (c0 : K.Carrier) (a : AugElem A), Eqv A [(c, w)] [(c0, []), (K.one, [a])] := by
  rcases w with _ | ⟨b, r⟩
  · refine ⟨c, ⟨A.zero, a_aug_zero A⟩, ?_⟩
    unfold Eqv
    exact IsCobarBdry.append (z₁ := [(c, []), (K.neg c, [])]) (bd_pair A c [])
      (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (a_aug_zero A))
  · obtain ⟨a, ha⟩ := eqv_word A r.length (b :: r) c (by simp)
    have hsa : A.aug (A.smul c a.val) = K.zero := by rw [A.aug_smul, a.2, kmul_zero]
    refine ⟨K.zero, ⟨A.smul c a.val, hsa⟩, eqv_trans A ha ?_⟩
    unfold Eqv
    have h1 := IsCobarBdry.lin_smul_elem (K.neg K.one) c [] [] a hsa
    have e : K.neg (K.mul (K.neg K.one) c) = c := by
      letI := kRing K; exact (show -((-1) * c) = c by ring)
    rw [e] at h1
    have h2 := IsCobarBdry.lin_zero (A := A) []
    rw [← kneg_zero] at h2
    have := IsCobarBdry.append h1 h2
    refine bd_perm A this ?_
    simp only [cobarNeg, List.cons_append, List.nil_append]
    exact List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))

theorem eqv_merge (c0 d0 : K.Carrier) (a b : AugElem A) :
    Eqv A ([(c0, []), (K.one, [a])] ++ [(d0, []), (K.one, [b])])
      [(K.add c0 d0, []), (K.one, [⟨A.add a.val b.val, by rw [A.aug_add, a.2, b.2, K.zero_add]⟩])] := by
  unfold Eqv
  have hab : A.aug (A.add a.val b.val) = K.zero := by rw [A.aug_add, a.2, b.2, K.zero_add]
  have h1 := IsCobarBdry.lin_add (A := A) c0 d0 []
  have h2 := IsCobarBdry.lin_add_elem (K.neg K.one) [] [] a b hab
  rw [kneg_neg] at h2
  have h0 := IsCobarBdry.append h1 h2
  have s1 := bd_sm A [(c0, ([] : List (AugElem A)))]
    [(d0, []), (K.neg (K.add c0 d0), []), (K.neg K.one, [⟨A.add a.val b.val, hab⟩])]
    [(K.one, [a])] [(K.one, [b])] (by simpa only [List.cons_append, List.nil_append] using h0)
  have s2 := bd_sm A [(c0, ([] : List (AugElem A))), (K.one, [a]), (d0, [])]
    [(K.neg (K.add c0 d0), []), (K.neg K.one, [⟨A.add a.val b.val, hab⟩])]
    [(K.one, [b])] [] (by simpa only [List.cons_append, List.nil_append, List.append_nil] using s1)
  simpa only [cobarNeg, List.cons_append, List.nil_append, List.append_nil] using s2

theorem reduce (z : Cobar0 K A) :
    ∃ (c0 : K.Carrier) (a : AugElem A), Eqv A z [(c0, []), (K.one, [a])] := by
  induction z with
  | nil =>
    refine ⟨K.zero, ⟨A.zero, a_aug_zero A⟩, ?_⟩
    unfold Eqv
    have h1 := IsCobarBdry.lin_zero (A := A) []
    rw [← kneg_zero] at h1
    exact IsCobarBdry.append (z₁ := [(K.neg K.zero, [])]) h1
      (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (a_aug_zero A))
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    obtain ⟨c1, a1, h1⟩ := eqv_single A c w
    obtain ⟨c2, a2, h2⟩ := ih
    exact ⟨_, _, eqv_trans A (eqv_append A (z1 := [(c, w)]) h1 h2) (eqv_merge A c1 c2 a1 a2)⟩

theorem kernel (z : Cobar0 K A) : cobarEval A z = A.zero ↔ IsCobarBdry A z := by
  refine ⟨fun hz => ?_, sound A⟩
  obtain ⟨c0, a, h⟩ := reduce A z
  have hs := sound A h
  rw [eval_append, eval_neg, hz, A.zero_add] at hs
  have hnf : cobarEval A [(c0, []), (K.one, [a])] = A.zero := by
    letI := aGroup A
    have : -(cobarEval A [(c0, []), (K.one, [a])]) = 0 := hs
    exact neg_eq_zero.mp this
  simp only [cobarEval, wordProd, A.mul_one, A.one_smul, a_add_zero] at hnf
  have hc : c0 = K.zero := by
    have := congrArg A.aug hnf
    rw [A.aug_add, a_smul_one_aug, a.2, a_aug_zero, kadd_zero] at this
    exact this
  rw [hc, a_zero_smul, A.zero_add] at hnf
  have ha : a = ⟨A.zero, a_aug_zero A⟩ := Subtype.ext hnf
  refine IsCobarBdry.sub_cancel h ?_
  rw [hc, ha]
  exact IsCobarBdry.append (z₁ := [(K.zero, [])]) (IsCobarBdry.lin_zero [])
    (IsCobarBdry.lin_zero_elem K.one [] [] (a_aug_zero A))

theorem surj (x : A.Carrier) : ∃ z : Cobar0 K A, cobarEval A z = x := by
  have ha : A.aug (A.add x (A.neg (A.smul (A.aug x) A.one))) = K.zero := by
    rw [A.aug_add, a_aug_neg, a_smul_one_aug, K.add_neg]
  refine ⟨[(A.aug x, []), (K.one, [⟨_, ha⟩])], ?_⟩
  simp only [cobarEval, wordProd, A.mul_one, A.one_smul, a_add_zero]
  letI := aGroup A
  exact (show A.smul (A.aug x) A.one + (x + -(A.smul (A.aug x) A.one)) = x by abel)

theorem wp_mem : ∀ (w : List (AugElem A)) (p : Nat), p ≤ w.length →
    InAugPower A p (wordProd A w) := by
  intro w
  induction w with
  | nil => intro p hp; simp at hp; subst hp; exact InAugPower.zero _
  | cons a w ih =>
    intro p hp
    rcases p with _ | p
    · exact InAugPower.zero _
    · exact InAugPower.prod a.2 (ih p (by simp at hp; omega))

theorem eval_mem (p : Nat) (z : Cobar0 K A) (h : InCobarFilt p z) :
    InAugPower A p (cobarEval A z) := by
  induction z with
  | nil => exact InAugPower.zero_elem p
  | cons t z ih =>
    obtain ⟨c, w⟩ := t
    exact InAugPower.add (InAugPower.smul c (wp_mem A w p (h _ (List.mem_cons_self ..))))
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem eval_map_pre (a : AugElem A) (z : Cobar0 K A) :
    cobarEval A (z.map (fun t => (t.1, a :: t.2))) = A.mul a.val (cobarEval A z) := by
  induction z with
  | nil => simp [cobarEval, a_mul_zero]
  | cons t z ih =>
    simp only [List.map_cons, cobarEval, wordProd, ih, A.left_distrib, A.smul_mul_right]

theorem eval_map_smul (c : K.Carrier) (z : Cobar0 K A) :
    cobarEval A (z.map (fun t => (K.mul c t.1, t.2))) = A.smul c (cobarEval A z) := by
  induction z with
  | nil => simp [cobarEval, a_smul_zero]
  | cons t z ih =>
    simp only [List.map_cons, cobarEval, ih, A.smul_add, A.mul_smul]

theorem filt_iff (p : Nat) (x : A.Carrier) :
    (∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x) ↔ InAugPower A p x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact eval_mem A p z hz
  · intro h
    induction h with
    | zero x =>
      obtain ⟨z, hz⟩ := surj A x
      exact ⟨z, fun _ _ => Nat.zero_le _, hz⟩
    | zero_elem p => exact ⟨[], fun _ h => by simp at h, rfl⟩
    | prod ha hx ih =>
      rename_i p a x
      obtain ⟨z, hz, rfl⟩ := ih
      refine ⟨z.map (fun t => (t.1, (⟨a, ha⟩ : AugElem A) :: t.2)), ?_, eval_map_pre A ⟨a, ha⟩ z⟩
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      have := hz t' ht'
      simp only [List.length_cons]
      omega
    | add _ _ ih1 ih2 =>
      obtain ⟨z1, h1, rfl⟩ := ih1
      obtain ⟨z2, h2, rfl⟩ := ih2
      refine ⟨z1 ++ z2, fun t ht => ?_, eval_append A z1 z2⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact h1 t ht
      · exact h2 t ht
    | smul c _ ih =>
      obtain ⟨z, hz, rfl⟩ := ih
      refine ⟨z.map (fun t => (K.mul c t.1, t.2)), ?_, eval_map_smul A c z⟩
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact hz t' ht'

end part1

end OMA.S_mo_232243

namespace OMA.S_mo_232243

section part3

def mulR {R : Type} [CommRing R] (a b : R × R × R × R × R) : R × R × R × R × R :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  (a0 * b0,
   a0 * b1 + a1 * b0,
   a0 * b2 + a2 * b0,
   a0 * b3 + a1 * b1 + a3 * b0,
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0)

def smulR {R : Type} [CommRing R] (c : R) (a : R × R × R × R × R) : R × R × R × R × R :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2.1, c * a.2.2.2.2)

def projR {R : Type} [CommRing R] (d : Nat) (a : R × R × R × R × R) : R × R × R × R × R :=
  (if d = 0 then a.1 else 0, if d = 2 then a.2.1 else 0, if d = 3 then a.2.2.1 else 0,
   if d = 4 then a.2.2.2.1 else 0, if d = 6 then a.2.2.2.2 else 0)

def oneR {R : Type} [CommRing R] : R × R × R × R × R := (1, 0, 0, 0, 0)

variable {R : Type} [CommRing R]

theorem mulR_assoc (x y z : R × R × R × R × R) : mulR (mulR x y) z = mulR x (mulR y z) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [mulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem one_mulR (x : R × R × R × R × R) : mulR oneR x = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp [mulR, oneR]

theorem mulR_one (x : R × R × R × R × R) : mulR x oneR = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp [mulR, oneR]

theorem mulR_add (x y z : R × R × R × R × R) : mulR x (y + z) = mulR x y + mulR x z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [mulR, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem add_mulR (x y z : R × R × R × R × R) : mulR (x + y) z = mulR x z + mulR y z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [mulR, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem one_smulR (x : R × R × R × R × R) : smulR 1 x = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp [smulR]

theorem mul_smulR (c d : R) (x : R × R × R × R × R) : smulR (c * d) x = smulR c (smulR d x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [smulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem smulR_add (c : R) (x y : R × R × R × R × R) : smulR c (x + y) = smulR c x + smulR c y := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [smulR, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem add_smulR (c d : R) (x : R × R × R × R × R) : smulR (c + d) x = smulR c x + smulR d x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [smulR, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem smul_mulR_left (c : R) (x y : R × R × R × R × R) :
    mulR (smulR c x) y = smulR c (mulR x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [smulR, mulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem smul_mulR_right (c : R) (x y : R × R × R × R × R) :
    mulR x (smulR c y) = smulR c (mulR x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [smulR, mulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem projR_add (d : Nat) (x y : R × R × R × R × R) :
    projR d (x + y) = projR d x + projR d y := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [projR, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp

theorem projR_smul (d : Nat) (c : R) (x : R × R × R × R × R) :
    projR d (smulR c x) = smulR c (projR d x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [projR, smulR, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp

theorem projR_zero (x : R × R × R × R × R) : projR 0 x = smulR x.1 oneR := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp [projR, smulR, oneR]

theorem tz {p q : Nat} (a b : R) (wa wb : Nat) (ha : wa < p → a = 0) (hb : wb < q → b = 0)
    (h : wa + wb < p + q) : a * b = 0 := by
  rcases Nat.lt_or_ge wa p with h1 | h1
  · rw [ha h1, zero_mul]
  · rw [hb (by omega), mul_zero]

theorem projR_mul_vanish (p q : Nat) (x y : R × R × R × R × R)
    (hx : ∀ d, d < p → projR d x = 0) (hy : ∀ d, d < q → projR d y = 0) :
    ∀ d, d < p + q → projR d (mulR x y) = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  have fa0 : 0 < p → a0 = 0 := fun h => by simpa [projR] using congrArg (·.1) (hx 0 h)
  have fa1 : 2 < p → a1 = 0 := fun h => by simpa [projR] using congrArg (·.2.1) (hx 2 h)
  have fa2 : 3 < p → a2 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.1) (hx 3 h)
  have fa3 : 4 < p → a3 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.2.1) (hx 4 h)
  have fa4 : 6 < p → a4 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.2.2) (hx 6 h)
  have fb0 : 0 < q → b0 = 0 := fun h => by simpa [projR] using congrArg (·.1) (hy 0 h)
  have fb1 : 2 < q → b1 = 0 := fun h => by simpa [projR] using congrArg (·.2.1) (hy 2 h)
  have fb2 : 3 < q → b2 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.1) (hy 3 h)
  have fb3 : 4 < q → b3 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.2.1) (hy 4 h)
  have fb4 : 6 < q → b4 = 0 := fun h => by simpa [projR] using congrArg (·.2.2.2.2) (hy 6 h)
  intro d hd
  show projR d (mulR _ _) = ((0 : R), (0 : R), (0 : R), (0 : R), (0 : R))
  simp only [projR, mulR, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · subst h; exact tz _ _ 0 0 fa0 fb0 (by omega)
    · rfl
  · split_ifs with h
    · subst h
      rw [tz _ _ 0 2 fa0 fb1 (by omega), tz _ _ 2 0 fa1 fb0 (by omega), add_zero]
    · rfl
  · split_ifs with h
    · subst h
      rw [tz _ _ 0 3 fa0 fb2 (by omega), tz _ _ 3 0 fa2 fb0 (by omega), add_zero]
    · rfl
  · split_ifs with h
    · subst h
      rw [tz _ _ 0 4 fa0 fb3 (by omega), tz _ _ 2 2 fa1 fb1 (by omega),
        tz _ _ 4 0 fa3 fb0 (by omega)]
      simp
    · rfl
  · split_ifs with h
    · subst h
      rw [tz _ _ 0 6 fa0 fb4 (by omega), tz _ _ 2 4 fa1 fb3 (by omega),
        tz _ _ 3 3 fa2 fb2 (by omega), tz _ _ 4 2 fa3 fb1 (by omega),
        tz _ _ 6 0 fa4 fb0 (by omega)]
      simp
    · rfl

abbrev F2 : FieldData where
  Carrier := Fin 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

open Fin.CommRing in
theorem w5_eq (a b : W5Carrier) : w5Mul a b = mulR a b := rfl

open Fin.CommRing in
abbrev W5 : GradedConnectedAlg F2 where
  Carrier := W5Carrier
  zero := 0
  one := oneR
  add := (· + ·)
  neg := (- ·)
  mul := w5Mul
  smul := smulR
  aug := fun a => a.1
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mulR_assoc
  one_mul := one_mulR
  mul_one := mulR_one
  left_distrib := mulR_add
  right_distrib := add_mulR
  one_smul := one_smulR
  mul_smul := mul_smulR
  smul_add := smulR_add
  add_smul := add_smulR
  smul_mul_left := smul_mulR_left
  smul_mul_right := smul_mulR_right
  aug_one := rfl
  aug_add := fun _ _ => rfl
  aug_mul := fun x y => by
    obtain ⟨a0, a1, a2, a3, a4⟩ := x
    obtain ⟨b0, b1, b2, b3, b4⟩ := y
    rfl
  aug_smul := fun _ _ => rfl
  proj := projR
  proj_add := projR_add
  proj_smul := projR_smul
  proj_zero_eq := projR_zero
  proj_mul_vanish := projR_mul_vanish

def k0 (x : W5Carrier) : Fin 2 := x.1
def k1 (x : W5Carrier) : Fin 2 := x.2.1
def k2 (x : W5Carrier) : Fin 2 := x.2.2.1

open Fin.CommRing in
theorem w5_inv (p : Nat) (x : W5.Carrier) (h : InAugPower W5.toAugAlg p x) :
    (1 ≤ p → k0 x = 0) ∧ (2 ≤ p → k0 x = 0 ∧ k1 x = 0 ∧ k2 x = 0) := by
  induction h with
  | zero x => exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  | zero_elem p => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | prod ha hx ih =>
    rename_i p a x
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨a0, a1, a2, a3, a4⟩ := a
    obtain ⟨x0, x1, x2, x3, x4⟩ := x
    change a0 = 0 at ha
    subst ha
    refine ⟨fun _ => ?_, fun hp => ?_⟩
    · show (0 : Fin 2) * x0 = 0
      simp
    · have := ih1 (by omega)
      change x0 = 0 at this
      subst this
      refine ⟨?_, ?_, ?_⟩
      · show (0 : Fin 2) * 0 = 0; simp
      · show (0 : Fin 2) * x1 + a1 * 0 = 0; simp
      · show (0 : Fin 2) * x2 + a2 * 0 = 0; simp
  | add _ _ ih1 ih2 =>
    rename_i p x y _ _
    obtain ⟨i1, i2⟩ := ih1
    obtain ⟨j1, j2⟩ := ih2
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · show k0 x + k0 y = 0
      rw [i1 hp, j1 hp, add_zero]
    · obtain ⟨u1, u2, u3⟩ := i2 hp
      obtain ⟨v1, v2, v3⟩ := j2 hp
      refine ⟨?_, ?_, ?_⟩
      · show k0 x + k0 y = 0; rw [u1, v1, add_zero]
      · show k1 x + k1 y = 0; rw [u2, v2, add_zero]
      · show k2 x + k2 y = 0; rw [u3, v3, add_zero]
  | smul c _ ih =>
    rename_i p x _
    obtain ⟨i1, i2⟩ := ih
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · show c * k0 x = 0
      rw [i1 hp, mul_zero]
    · obtain ⟨u1, u2, u3⟩ := i2 hp
      refine ⟨?_, ?_, ?_⟩
      · show c * k0 x = 0; rw [u1, mul_zero]
      · show c * k1 x = 0; rw [u2, mul_zero]
      · show c * k2 x = 0; rw [u3, mul_zero]

theorem no_bij : ¬ ∃ f : W5Carrier → W5Carrier,
        (∀ a b, f a = f b → a = b) ∧
        (∀ y, ∃ a, f a = y) ∧
        (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)) := by
  rintro ⟨f, hinj, -, hmul⟩
  have hS : (Finset.univ.image (fun a : W5Carrier => w5Mul a a)).card = 8 := by decide
  have hT : (Finset.univ.image (fun a : W5Carrier => grW5Mul a a)).card = 4 := by decide
  have := Finset.card_le_card_of_injOn f (s := Finset.univ.image (fun a : W5Carrier => w5Mul a a))
    (t := Finset.univ.image (fun a : W5Carrier => grW5Mul a a)) (by
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz ⊢
      obtain ⟨a, rfl⟩ := hz
      exact ⟨f a, (hmul a a).symm⟩) (fun a _ b _ h => hinj a b h)
  omega

theorem part3 :
    (∃ (F2 : FieldData) (hF2 : F2.Carrier = Fin 2)
       (W : GradedConnectedAlg F2) (hW : W.Carrier = W5Carrier),
      (∀ x y : W.Carrier, cast hW (W.mul x y) = w5Mul (cast hW x) (cast hW y)) ∧
      (∀ x : W.Carrier, cast hF2 (W.aug x) = (cast hW x).1) ∧
      (∃ x : W.Carrier,
        cast hW x = (0, 0, 1, 0, 0) ∧
        InAugPower W.toAugAlg 1 x ∧
        ¬ InAugPower W.toAugAlg 2 x ∧
        W.mul x x ≠ W.zero ∧
        InAugPower W.toAugAlg 3 (W.mul x x)) ∧
      (¬ ∃ f : W5Carrier → W5Carrier,
        (∀ a b, f a = f b → a = b) ∧
        (∀ y, ∃ a, f a = y) ∧
        (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)))) := by
  refine ⟨F2, rfl, W5, rfl, fun x y => rfl, fun x => rfl, ⟨(show W5.Carrier from ((0 : Fin 2),
    (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2))), rfl, ?_, ?_, ?_, ?_⟩, no_bij⟩
  · have h := InAugPower.prod (A := W5.toAugAlg) (p := 0)
      (a := (show W5.Carrier from ((0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)))) rfl
      (InAugPower.zero W5.one)
    exact h
  · intro h
    have := (w5_inv 2 _ h).2 le_rfl
    exact absurd this.2.2 (by decide)
  · decide
  · have h := InAugPower.prod (A := W5.toAugAlg) (p := 2)
      (a := (show W5.Carrier from ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)))) rfl
      (InAugPower.prod (A := W5.toAugAlg) (p := 1)
        (a := (show W5.Carrier from ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)))) rfl
        (InAugPower.prod (A := W5.toAugAlg) (p := 0)
          (a := (show W5.Carrier from ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)))) rfl
          (InAugPower.zero W5.one)))
    exact h

end part3

theorem all232 : type_of% @OMA.S_mo_232243.main :=
  ⟨fun K A => ⟨surj A, kernel A, filt_iff A⟩,
   ⟨fun K A => ⟨fun p x h => iap_mono A h p (by omega), fun p q x y hx hy => iap_mul A hx hy,
      fun p q x₁ x₂ y₁ y₂ _ h2 h3 _ h5 h6 => iap_gr A p q x₁ x₂ y₁ y₂ h2 h3 h5 h6⟩,
    graded_part⟩, part3⟩

end OMA.S_mo_232243

theorem OMA.solution : type_of% @OMA.S_mo_232243.main := OMA.S_mo_232243.all232
