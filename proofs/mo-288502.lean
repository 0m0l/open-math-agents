import OMAStatements.S_mo_288502
import Mathlib
-- Credit: @pankajarm


namespace OMA.X344W1B
open OMA.S_mo_288502

section ring
variable (R : CommRingData)
lemma R_mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2
  exact h2
end ring

section alg
variable {R : CommRingData} (C : CommAlgOps R) (hC : IsCommAlg C)
include hC
lemma C_mul_zero (a : C.Carrier) : C.mul a C.zero = C.zero := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hC
  have e1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← h14, h2, h3]
  have e2 := congrArg (C.add (C.neg (C.mul a C.zero))) e1
  rw [← h1, ← h1, h5, h2, h2] at e2
  exact e2
lemma C_zero_mul (a : C.Carrier) : C.mul C.zero a = C.zero := by
  rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact C_mul_zero C hC a
lemma C_add_neg (a : C.Carrier) : C.add a (C.neg a) = C.zero := by
  rw [hC.2.2.2.1]; exact hC.2.2.2.2.1 a
lemma C_smul_one_mul (a : C.Carrier) : C.smul R.one a = a := hC.2.2.2.2.2.2.2.2.1 a
end alg

lemma triv_reidx (R : CommRingData) (C : CommAlgOps R) {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2)
    (x : (trivHTCA R C).Carrier n1 k1) :
    reidx hn hk x = (reidx rfl hk x : (trivHTCA R C).Carrier n1 k2) := by subst hn; rfl

lemma triv_reidx0 (R : CommRingData) (C : CommAlgOps R) {n1 n2 : Nat} (hn : n1 = n2) (hk : (0:Nat) = 0)
    (x : C.Carrier) :
    (reidx (A := trivHTCA R C) (k1 := 0) (k2 := 0) hn hk x : C.Carrier) = x := by subst hn; rfl

lemma triv_dgtca (R : CommRingData) (C : CommAlgOps R) (hC : IsCommAlg C) :
    IsDgTCA (trivHTCA R C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hC
  have hmz := C_mul_zero C ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hzm := C_zero_mul C ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k _ a b c; cases k <;> first | rfl | exact h1 a b c
  · intro n k _ a; cases k <;> first | rfl | exact h2 a
  · intro n k _ a; cases k <;> first | rfl | exact h3 a
  · intro n k _ a b; cases k <;> first | rfl | exact h4 a b
  · intro n k _ a; cases k <;> first | rfl | exact h5 a
  · intro n k _ r a b; cases k <;> first | rfl | exact h6 r a b
  · intro n k _ r s a; cases k <;> first | rfl | exact h7 r s a
  · intro n k _ r s a; cases k <;> first | rfl | exact h8 r s a
  · intro n k _ a; cases k <;> first | rfl | exact h9 a
  · intro n k _ a b; cases k <;> first | rfl | exact (h2 _).symm
  · intro n k _ r a; cases k
    · show C.zero = C.smul r C.zero
      have e := h6 r C.zero C.zero
      rw [h2] at e
      have e2 := congrArg (C.add (C.neg (C.smul r C.zero))) e
      rw [← h1, h5, h2] at e2
      exact e2
    · rfl
  · intro n k _ a; cases k <;> rfl
  · intro n k _ a; rfl
  · intro n k _ σ τ a; rfl
  · intro n k _ σ a b; rfl
  · intro n k _ σ r a; rfl
  · intro n k _ σ a; rfl
  · intro m n p q _ _ a1 a2 b; cases p <;> cases q <;> first | rfl | exact (h13 _ _).trans ((h14 b a1 a2).trans (congrArg₂ C.add (h13 b a1) (h13 b a2)))
  · intro m n p q _ _ r a b; cases p <;> cases q <;> first | rfl | exact h15 r a b
  · intro m n p q _ _ a b1 b2; cases p <;> cases q <;> first | rfl | exact h14 a b1 b2
  · intro m n p q _ _ r a b; cases p <;> cases q <;> first | rfl | exact (h13 _ _).trans ((h15 r b a).trans (congrArg (C.smul r) (h13 b a)))
  · intro m n q _ _ a b; cases q <;> first | rfl | exact (hmz a).symm
  · intro m n p _ _ a b; cases p <;> first | rfl | exact (hzm b).symm
  · intro m n p q _ _ a b; cases q <;> rfl
  · intro m n p q _ _ σ τ a b; rfl
  · intro m n l p q r _ _ _ a b c; cases p <;> cases q <;> cases r <;> first | rfl | exact (triv_reidx0 R C _ _ _).trans (h10 a b c)
  · intro m n p q _ _ a b; cases p <;> cases q <;> first | rfl | (refine (triv_reidx0 R C _ _ _).trans ?_; show C.mul b a = C.smul (signPow R 0) (C.mul a b); simp only [signPow, Nat.zero_mod, if_true]; exact (h13 b a).trans (h9 _).symm)


section grp
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)

def grp (n k : Nat) (hn : 1 ≤ n) : AddCommGroup (A.Carrier n k) :=
  letI : Add (A.Carrier n k) := ⟨A.add⟩
  letI : Zero (A.Carrier n k) := ⟨A.zero n k⟩
  letI : Neg (A.Carrier n k) := ⟨A.neg⟩
  { AddGroup.ofLeftAxioms (hA.1 n k hn) (hA.2.1 n k hn) (hA.2.2.2.2.1 n k hn) with
    add_comm := hA.2.2.2.1 n k hn }

include hA

lemma add_neg' (n k : Nat) (hn : 1 ≤ n) (a : A.Carrier n k) : A.add a (A.neg a) = A.zero n k := by
  rw [hA.2.2.2.1 n k hn]; exact hA.2.2.2.2.1 n k hn a

lemma add_zero' (n k : Nat) (hn : 1 ≤ n) (a : A.Carrier n k) : A.add a (A.zero n k) = a :=
  hA.2.2.1 n k hn a

lemma additive_zero {n1 n2 k1 k2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (f : A.Carrier n1 k1 → A.Carrier n2 k2) (hf : ∀ a b, f (A.add a b) = A.add (f a) (f b)) :
    f (A.zero n1 k1) = A.zero n2 k2 := by
  have e := hf (A.zero n1 k1) (A.zero n1 k1)
  rw [hA.2.1 n1 k1 h1] at e
  letI := grp A hA n2 k2 h2
  change f (A.zero n1 k1) = f (A.zero n1 k1) + f (A.zero n1 k1) at e
  change f (A.zero n1 k1) = 0
  exact (left_eq_add.mp e)

lemma additive_neg {n1 n2 k1 k2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (f : A.Carrier n1 k1 → A.Carrier n2 k2) (hf : ∀ a b, f (A.add a b) = A.add (f a) (f b))
    (a : A.Carrier n1 k1) :
    f (A.neg a) = A.neg (f a) := by
  have e := hf (A.neg a) a
  have z := additive_zero A hA h1 h2 f hf
  rw [hA.2.2.2.2.1 n1 k1 h1 a, z] at e
  letI := grp A hA n2 k2 h2
  change (0 : A.Carrier n2 k2) = f (A.neg a) + f a at e
  change f (A.neg a) = - f a
  exact (neg_eq_of_add_eq_zero_left e.symm).symm

lemma d_zero (n k : Nat) (hn : 1 ≤ n) : A.d (A.zero n (k+1)) = A.zero n k :=
  additive_zero A hA hn hn A.d (hA.2.2.2.2.2.2.2.2.2.1 n k hn)

lemma d_neg (n k : Nat) (hn : 1 ≤ n) (a : A.Carrier n (k+1)) : A.d (A.neg a) = A.neg (A.d a) :=
  additive_neg A hA hn hn A.d (hA.2.2.2.2.2.2.2.2.2.1 n k hn) a

lemma solve_sub (n k : Nat) (hn : 1 ≤ n) (a b c : A.Carrier n k) (h : A.add a (A.neg b) = c) :
    b = A.add a (A.neg c) := by
  letI := grp A hA n k hn
  change a + -b = c at h
  change b = a + - c
  rw [← h]; abel

lemma d_sub (n k : Nat) (hn : 1 ≤ n) (a b : A.Carrier n (k+1)) :
    A.d (A.add a (A.neg b)) = A.add (A.d a) (A.neg (A.d b)) := by
  rw [hA.2.2.2.2.2.2.2.2.2.1 n k hn, d_neg A hA n k hn]

end grp

section strong
variable {R : CommRingData} (A : DgTCAData R)

lemma strong_qi (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k) (hs : IsStrongHTCA A s) :
    IsHTCA A := by
  obtain ⟨hA, hS⟩ := hs
  refine ⟨hA, fun n hn k => ?_⟩
  obtain ⟨⟨sa, ss, sd⟩, ⟨h1, h1a, h1s, h10, h1k⟩, ⟨h2, h2a, h2s, h20, h2k⟩⟩ := hS n hn
  have hn1 : 1 ≤ n + 1 := by omega
  constructor
  · intro x hx ⟨y, hy⟩
    refine ⟨A.add (s n (k+1) y) (A.neg (h1 k x)), ?_⟩
    rw [d_sub A hA n k hn, ← sd, hy]
    apply (solve_sub A hA n k hn _ _ _ _).symm
    cases k with
    | zero => exact h10 x
    | succ j =>
      rw [h1k j x]
      have hx' : A.d x = A.zero n j := hx
      rw [hx', additive_zero A hA hn hn (h1 j) (h1a j), add_zero' A hA n _ hn]
  · intro y hy
    refine ⟨s n k y, ?_, h2 k y, ?_⟩
    · cases k with
      | zero => trivial
      | succ j =>
        show A.d (s n (j+1) y) = A.zero n j
        have hy' : A.d y = A.zero (n+1) j := hy
        rw [← sd, hy', additive_zero A hA hn1 hn (s n j) (sa j)]
    · cases k with
      | zero => exact (h20 y).symm
      | succ j =>
        rw [h2k j y]
        have hy' : A.d y = A.zero (n+1) j := hy
        rw [hy', additive_zero A hA hn1 hn1 (h2 j) (h2a j), add_zero' A hA _ _ hn1]

end strong


lemma triv_htpy (R : CommRingData) (C : CommAlgOps R) (hC : IsCommAlg C) (n : Nat) :
    ChainHomotopy (trivHTCA R C) n n (fun k x => rMap (trivHTCA R C) n k x) (fun _ x => x) := by
  refine ⟨fun k _ => (trivHTCA R C).zero n (k+1), fun k a b => rfl, fun k r a => rfl, ?_, fun k x => rfl⟩
  intro x
  have := C_add_neg C hC (x : C.Carrier)
  have e := hC.2.2.2.2.2.2.2.2.2.2.2.1 (x : C.Carrier)
  exact (congrArg (fun y => C.add y (C.neg x)) e).trans this

lemma part1 (R : CommRingData) : ∀ (C : CommAlgOps R), IsCommAlg C →
        IsHTCA (trivHTCA R C) ∧
        IsStrongHTCA (trivHTCA R C) (fun _ _ x => x) := by
  intro C hC
  have hS : IsStrongHTCA (trivHTCA R C) (fun _ _ x => x) :=
    ⟨triv_dgtca R C hC, fun n _ => ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩,
      triv_htpy R C hC n, triv_htpy R C hC (n+1)⟩⟩
  exact ⟨strong_qi _ _ hS, hS⟩


lemma perm_ext {n : Nat} (σ τ : Perm n) (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  obtain ⟨f, g, l, r⟩ := σ
  obtain ⟨f', g', l', r'⟩ := τ
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := by
    funext i
    have := l' (g i)
    rw [r] at this
    exact this.symm
  subst hg
  rfl

def ofE {n : Nat} (e : Equiv.Perm (Fin n)) : Perm n where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

lemma ofE_mul {n : Nat} (e1 e2 : Equiv.Perm (Fin n)) : ofE (e1 * e2) = permComp (ofE e1) (ofE e2) :=
  perm_ext _ _ (fun _ => rfl)

lemma ofE_one {n : Nat} : ofE (1 : Equiv.Perm (Fin n)) = permId n :=
  perm_ext _ _ (fun _ => rfl)

def toE {n : Nat} (σ : Perm n) : Equiv.Perm (Fin n) where
  toFun := σ.toFun
  invFun := σ.invFun
  left_inv := σ.left_inv
  right_inv := σ.right_inv

lemma ofE_toE {n : Nat} (σ : Perm n) : ofE (toE σ) = σ := perm_ext _ _ (fun _ => rfl)

-- adjacent swaps below the last position are block sums
lemma swap_sum (m : Nat) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) :
    ofE (Equiv.swap (⟨i.1, by omega⟩ : Fin (m + 1 + 1)) ⟨i.1 + 1, by omega⟩) =
      permSum (ofE (Equiv.swap i ⟨i.1 + 1, hi⟩)) (permId 1) := by
  apply perm_ext
  intro j
  simp only [ofE, permSum, permId]
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj]
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · rw [dif_neg hj]
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

lemma swap_last (m : Nat) :
    ofE (Equiv.swap (⟨m, by omega⟩ : Fin (m + (1 + 1))) ⟨m + 1, by omega⟩) =
      permSum (permId m) (boxPerm 1 1) := by
  apply perm_ext
  intro j
  simp only [ofE, permSum, permId, boxPerm]
  by_cases hj : j.1 < m
  · rw [dif_pos hj]
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · rw [dif_neg hj]
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

section ax
variable {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
include hA
def ax_add_assoc := hA.1
def ax_zero_add := hA.2.1
def ax_add_zero := hA.2.2.1
def ax_add_comm := hA.2.2.2.1
def ax_neg_add := hA.2.2.2.2.1
def ax_smul_add := hA.2.2.2.2.2.1
def ax_add_smul := hA.2.2.2.2.2.2.1
def ax_mul_smul := hA.2.2.2.2.2.2.2.1
def ax_one_smul := hA.2.2.2.2.2.2.2.2.1
def ax_d_add := hA.2.2.2.2.2.2.2.2.2.1
def ax_d_smul := hA.2.2.2.2.2.2.2.2.2.2.1
def ax_dd := hA.2.2.2.2.2.2.2.2.2.2.2.1
def ax_act_id := hA.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_act_comp := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_act_add := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_act_smul := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_d_act := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_mul_add_l := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_mul_smul_l := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_mul_add_r := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_mul_smul_r := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_leib1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_leib2 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_leib3 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_equiv := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_assoc := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def ax_tcomm := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end ax

def T0 : Perm 3 := permSum (boxPerm 1 1) (permId 1)
def T1 : Perm 3 := permSum (permId 1) (boxPerm 1 1)

lemma braid : permComp T0 (permComp T1 T0) = permComp T1 (permComp T0 T1) := by
  apply perm_ext; intro i; fin_cases i <;> rfl

lemma T0T0 : permComp T0 T0 = permId 3 := by
  apply perm_ext; intro i; fin_cases i <;> rfl

section braid
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)
include hA

lemma box_unit : A.act (boxPerm 1 1) (A.mul A.unit A.unit) = A.mul A.unit A.unit := by
  have e := ax_tcomm hA 1 1 0 0 le_rfl le_rfl A.unit A.unit
  have e1 : signPow R (0 * 0) = R.one := rfl
  rw [e1, ax_one_smul hA _ _ (by norm_num)] at e
  exact e.symm

lemma T1_rho (k : Nat) (a : A.Carrier 1 k) :
    A.act T1 (A.mul (A.mul a A.unit) A.unit) = A.mul (A.mul a A.unit) A.unit := by
  have e := ax_assoc hA 1 1 1 k 0 0 le_rfl le_rfl le_rfl a A.unit A.unit
  have e2 : reidx (Nat.add_assoc 1 1 1) (Nat.add_assoc k 0 0) (A.mul (A.mul a A.unit) A.unit)
      = A.mul (A.mul a A.unit) A.unit := rfl
  rw [e2] at e
  rw [e]
  have q := ax_equiv hA 1 2 k 0 le_rfl (by norm_num) (permId 1) (boxPerm 1 1) a (A.mul A.unit A.unit)
  rw [ax_act_id hA 1 k le_rfl, box_unit A hA] at q
  exact q.symm

variable (inj : ∀ n k, 1 ≤ n → Function.Injective (rMap A n k))
  (sur : ∀ n k, 1 ≤ n → Function.Surjective (rMap A n k))
include inj sur

lemma T0_rho (k : Nat) (a : A.Carrier 1 k) :
    A.act T0 (A.mul (A.mul a A.unit) A.unit) =
      A.mul (A.mul (Function.surjInv (sur 1 k le_rfl) (A.act (boxPerm 1 1) (A.mul a A.unit))) A.unit) A.unit := by
  have h := Function.surjInv_eq (sur 1 k le_rfl) (A.act (boxPerm 1 1) (A.mul a A.unit))
  unfold rMap at h
  refine Eq.trans ?_ (congrArg (fun y => A.mul y A.unit) h).symm
  have q := ax_equiv hA 2 1 k 0 (by norm_num) le_rfl (boxPerm 1 1) (permId 1) (A.mul a A.unit) A.unit
  rw [ax_act_id hA 1 0 le_rfl] at q
  exact q.symm

lemma box_triv2 (k : Nat) (x : A.Carrier 2 k) : A.act (boxPerm 1 1) x = x := by
  set φ := fun a : A.Carrier 1 k => Function.surjInv (sur 1 k le_rfl) (A.act (boxPerm 1 1) (A.mul a A.unit)) with hφ
  have hinj : ∀ a b : A.Carrier 1 k, A.mul (A.mul a A.unit) A.unit = A.mul (A.mul b A.unit) A.unit → a = b := by
    intro a b h
    exact inj 1 k le_rfl (inj 2 k (by norm_num) h)
  have h0 : ∀ a, A.act T0 (A.mul (A.mul a A.unit) A.unit) = A.mul (A.mul (φ a) A.unit) A.unit :=
    fun a => T0_rho A hA inj sur k a
  have h1 : ∀ a, A.act T1 (A.mul (A.mul a A.unit) A.unit) = A.mul (A.mul a A.unit) A.unit :=
    fun a => T1_rho A hA k a
  have hb := fun (a : A.Carrier 1 k) => congrArg (fun σ => A.act σ (A.mul (A.mul a A.unit) A.unit)) braid
  have hTT := fun (a : A.Carrier 1 k) => congrArg (fun σ => A.act σ (A.mul (A.mul a A.unit) A.unit)) T0T0
  have c3 : (3:Nat) ≥ 1 := by norm_num
  have hφφ : ∀ a, φ (φ a) = φ a := by
    intro a
    have := hb a
    simp only [ax_act_comp hA 3 k c3] at this
    rw [h0, h1, h0, h1, h0, h1] at this
    exact hinj _ _ this
  have hφid : ∀ a, φ (φ a) = a := by
    intro a
    have := hTT a
    simp only [ax_act_comp hA 3 k c3, ax_act_id hA 3 k c3] at this
    rw [h0, h0] at this
    exact hinj _ _ this
  obtain ⟨a, rfl⟩ := (sur 1 k le_rfl) x
  have : φ a = a := by rw [← hφid a, hφφ]
  have h := Function.surjInv_eq (sur 1 k le_rfl) (A.act (boxPerm 1 1) (A.mul a A.unit))
  simp only [hφ] at this
  rw [this] at h
  exact h.symm


lemma triv_all_n (n : Nat) (hn : 1 ≤ n) : ∀ k (σ : Perm n) (x : A.Carrier n k), A.act σ x = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · have : n = 0 := by omega
      subst this
      intro k σ x
      have : σ = permId 1 := perm_ext _ _ (fun i => Subsingleton.elim (α := Fin 1) _ _)
      rw [this, ax_act_id hA 1 k le_rfl]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      intro k σ
      rw [← ofE_toE σ]
      have htop := Equiv.Perm.mclosure_swap_castSucc_succ (m + 1)
      have hmem : toE σ ∈ Submonoid.closure
          (Set.range fun i : Fin (m + 1) => Equiv.swap i.castSucc i.succ) := by rw [htop]; trivial
      generalize toE σ = e0 at hmem
      induction hmem using Submonoid.closure_induction with
      | mem e he =>
        obtain ⟨i, rfl⟩ := he
        intro x
        show A.act (ofE (Equiv.swap i.castSucc i.succ)) x = x
        rcases Nat.lt_or_ge (i.1 + 1) (m + 1) with hi | hi
        · have e1 : Equiv.swap i.castSucc i.succ =
              Equiv.swap (⟨i.1, by omega⟩ : Fin (m + 1 + 1)) ⟨i.1 + 1, by omega⟩ := rfl
          rw [e1, swap_sum m i hi]
          obtain ⟨y, rfl⟩ := sur (m + 1) k (by omega) x
          have q := ax_equiv hA (m+1) 1 k 0 (by omega) le_rfl
            (ofE (Equiv.swap i ⟨i.1 + 1, hi⟩)) (permId 1) y A.unit
          rw [ax_act_id hA 1 0 le_rfl, ih (by omega) k] at q
          exact q.symm
        · have hm : i.1 = m := by omega
          have e1 : Equiv.swap i.castSucc i.succ =
              Equiv.swap (⟨m, by omega⟩ : Fin (m + (1 + 1))) ⟨m + 1, by omega⟩ := by
            have a1 : i.castSucc = (⟨m, by omega⟩ : Fin (m+1+1)) := Fin.ext (by simp [hm])
            have a2 : i.succ = (⟨m + 1, by omega⟩ : Fin (m+1+1)) := Fin.ext (by simp [hm])
            rw [a1, a2]
          rw [e1, swap_last m]
          rcases Nat.lt_or_ge m 1 with hm0 | hm1
          · have : m = 0 := by omega
            subst this
            have e2 : permSum (permId 0) (boxPerm 1 1) = boxPerm 1 1 := by
              apply perm_ext; intro j; fin_cases j <;> rfl
            rw [e2]
            exact box_triv2 A hA inj sur k x
          · obtain ⟨y1, rfl⟩ := sur (m + 1) k (by omega) x
            obtain ⟨y, rfl⟩ := sur m k hm1 y1
            have e := ax_assoc hA m 1 1 k 0 0 hm1 le_rfl le_rfl y A.unit A.unit
            have e2 : reidx (Nat.add_assoc m 1 1) (Nat.add_assoc k 0 0) (A.mul (A.mul y A.unit) A.unit)
                = A.mul (A.mul y A.unit) A.unit := rfl
            rw [e2] at e
            unfold rMap
            rw [e]
            have q := ax_equiv hA m 2 k 0 hm1 (by norm_num) (permId m) (boxPerm 1 1) y (A.mul A.unit A.unit)
            rw [ax_act_id hA m k hm1, box_unit A hA] at q
            exact q.symm
      | one =>
        intro x; rw [ofE_one, ax_act_id hA _ k (by omega)]
      | mul e1 e2 _ _ ih1 ih2 =>
        intro x
        rw [ofE_mul, ax_act_comp hA _ k (by omega), ih2, ih1]

end braid


section dzero
variable {R : CommRingData} (A : DgTCAData R)

lemma eq_of_sub (hA : IsDgTCA A) (n k : Nat) (hn : 1 ≤ n) (x y : A.Carrier n k)
    (h : A.add x (A.neg y) = A.zero n k) : x = y := by
  letI := grp A hA n k hn
  change x + -y = 0 at h
  exact sub_eq_zero.mp h

lemma cyc_of_d0 (hd : ∀ n k, 1 ≤ n → ∀ x : A.Carrier n (k+1), A.d x = A.zero n k)
    (n k : Nat) (hn : 1 ≤ n) (x : A.Carrier n k) : IsCycle A x := by
  cases k with
  | zero => trivial
  | succ j => exact hd n j hn x

lemma bij_of_d0 (hH : IsHTCA A) (hd : ∀ n k, 1 ≤ n → ∀ x : A.Carrier n (k+1), A.d x = A.zero n k) :
    (∀ n k, 1 ≤ n → Function.Injective (rMap A n k)) ∧
    (∀ n k, 1 ≤ n → Function.Surjective (rMap A n k)) := by
  obtain ⟨hA, hq⟩ := hH
  constructor
  · intro n k hn x y hxy
    have hn1 : 1 ≤ n + 1 := by omega
    have hadd : ∀ a b : A.Carrier n k, rMap A n k (A.add a b) = A.add (rMap A n k a) (rMap A n k b) :=
      fun a b => ax_mul_add_l hA n 1 k 0 hn le_rfl a b A.unit
    have hz : rMap A n k (A.add x (A.neg y)) = A.zero (n+1) k := by
      rw [hadd, additive_neg A hA hn hn1 _ hadd, hxy, add_neg' A hA _ _ hn1]
    obtain ⟨w, hw⟩ := (hq n hn k).1 (A.add x (A.neg y)) (cyc_of_d0 A hd n k hn _)
      ⟨A.zero (n+1) (k+1), by rw [hz]; exact hd _ _ hn1 _⟩
    rw [hd n k hn w] at hw
    exact eq_of_sub A hA n k hn x y hw.symm
  · intro n k hn y
    have hn1 : 1 ≤ n + 1 := by omega
    obtain ⟨x, _, w, hw⟩ := (hq n hn k).2 y (cyc_of_d0 A hd _ k hn1 y)
    rw [hd _ k hn1 w] at hw
    exact ⟨x, eq_of_sub A hA _ k hn1 _ _ hw.symm⟩

end dzero

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

def rc (R : CommRingData) : CommRing R.Carrier :=
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  { add_assoc := R.add_assoc
    zero_add := R.zero_add
    add_zero := R.add_zero
    add_comm := R.add_comm
    neg_add_cancel := R.neg_add_cancel
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := R.mul_one
    mul_comm := R.mul_comm
    left_distrib := R.left_distrib
    right_distrib := fun a b c => by
      show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    zero_mul := fun a => by
      show R.mul R.zero a = R.zero
      rw [R.mul_comm]; exact R_mul_zero R a
    mul_zero := R_mul_zero R
    nsmul := nsmulRec
    zsmul := zsmulRec }

lemma signPow_succ (R : CommRingData) (k : Nat) : signPow R (k+1) = R.neg (signPow R k) := by
  letI := rc R
  unfold signPow
  by_cases h : k % 2 = 0
  · have h' : ¬ (k+1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false]
  · have h' : (k+1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false]
    show R.one = -(-R.one)
    rw [neg_neg]

lemma signPow_eq (R : CommRingData) (k : Nat) : (signPow R k : R.Carrier) = (letI := rc R; (-1 : R.Carrier) ^ k) := by
  letI := rc R
  induction k with
  | zero => rfl
  | succ k ih => rw [signPow_succ, pow_succ, ih]; show -( (-1:R.Carrier)^k) = _; ring

section lib
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)

def md (n k : Nat) (hn : 1 ≤ n) :
    @Module R.Carrier (A.Carrier n k) (rc R).toSemiring (grp A hA n k hn).toAddCommMonoid :=
  letI := rc R
  letI := grp A hA n k hn
  { smul := A.smul
    one_smul := ax_one_smul hA n k hn
    mul_smul := ax_mul_smul hA n k hn
    smul_zero := fun r => additive_zero A hA hn hn (A.smul r) (ax_smul_add hA n k hn r)
    smul_add := ax_smul_add hA n k hn
    add_smul := ax_add_smul hA n k hn
    zero_smul := fun a => by
      have e := ax_add_smul hA n k hn R.zero R.zero a
      rw [R.add_zero] at e
      change A.smul R.zero a = A.smul R.zero a + A.smul R.zero a at e
      exact (left_eq_add.mp e) }

include hA

lemma ex_pos (n : Nat) (hn : 1 ≤ n) : True := trivial

-- reidx lemmas
lemma reidx_trans {n1 n2 n3 k1 k2 k3 : Nat} (h1 : n1 = n2) (h2 : k1 = k2) (h3 : n2 = n3) (h4 : k2 = k3)
    (x : A.Carrier n1 k1) : reidx h3 h4 (reidx h1 h2 x) = reidx (h1.trans h3) (h2.trans h4) x := by
  subst h1 h2 h3 h4; rfl

omit hA in
lemma reidx_fun {n1 n2 k1 k2 : Nat} (f : ∀ k, A.Carrier n1 k → A.Carrier n2 k) (h : k1 = k2)
    (x : A.Carrier n1 k1) : reidx rfl h (f k1 x) = f k2 (reidx rfl h x) := by
  subst h; rfl

omit hA in
lemma reidx_self {n k : Nat} (h1 : n = n) (h2 : k = k) (x : A.Carrier n k) : reidx h1 h2 x = x := rfl

omit hA in
lemma reidx_cycle {n k1 k2 : Nat} (h : k1 = k2) (x : A.Carrier n k1) :
    IsCycle A (reidx rfl h x) ↔ IsCycle A x := by subst h; rfl

omit hA in
lemma reidx_hom {n k1 k2 : Nat} (h : k1 = k2) (x y : A.Carrier n k1) :
    IsHomologous A (reidx rfl h x) (reidx rfl h y) ↔ IsHomologous A x y := by subst h; rfl

omit hA in
lemma reidx_add {n k1 k2 : Nat} (h : k1 = k2) (x y : A.Carrier n k1) :
    reidx rfl h (A.add x y) = A.add (reidx rfl h x) (reidx rfl h y) := by subst h; rfl

omit hA in
lemma reidx_smul {n k1 k2 : Nat} (h : k1 = k2) (r : R.Carrier) (x : A.Carrier n k1) :
    reidx rfl h (A.smul r x) = A.smul r (reidx rfl h x) := by subst h; rfl

omit hA in
lemma reidx_act {n k1 k2 : Nat} (h : k1 = k2) (σ : Perm n) (x : A.Carrier n k1) :
    reidx rfl h (A.act σ x) = A.act σ (reidx rfl h x) := by subst h; rfl

-- homology
lemma hom_refl (n k : Nat) (hn : 1 ≤ n) (x : A.Carrier n k) : IsHomologous A x x :=
  ⟨A.zero n (k+1), by rw [d_zero A hA n k hn, add_neg' A hA n k hn]⟩

lemma hom_symm (n k : Nat) (hn : 1 ≤ n) (x y : A.Carrier n k) (h : IsHomologous A x y) :
    IsHomologous A y x := by
  obtain ⟨w, hw⟩ := h
  refine ⟨A.neg w, ?_⟩
  rw [d_neg A hA n k hn, hw]
  letI := grp A hA n k hn
  change -(x + -y) = y + -x
  abel

lemma hom_trans (n k : Nat) (hn : 1 ≤ n) (x y z : A.Carrier n k) (h1 : IsHomologous A x y)
    (h2 : IsHomologous A y z) : IsHomologous A x z := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  refine ⟨A.add w1 w2, ?_⟩
  rw [ax_d_add hA n k hn, hw1, hw2]
  letI := grp A hA n k hn
  change (x + -y) + (y + -z) = x + -z
  abel

lemma hom_of_eq (n k : Nat) (hn : 1 ≤ n) (x y : A.Carrier n k) (h : x = y) : IsHomologous A x y := by
  subst h; exact hom_refl A hA n k hn x

lemma cm_zero {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (F : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hF : IsChainMap A n1 n2 F) (k : Nat) : F k (A.zero n1 k) = A.zero n2 k :=
  additive_zero A hA h1 h2 (F k) (hF.1 k)

lemma cm_sub {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (F : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hF : IsChainMap A n1 n2 F) (k : Nat) (x y : A.Carrier n1 k) :
    F k (A.add x (A.neg y)) = A.add (F k x) (A.neg (F k y)) := by
  rw [hF.1, additive_neg A hA h1 h2 (F k) (hF.1 k)]

lemma cm_cycle {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (F : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hF : IsChainMap A n1 n2 F) (k : Nat) (x : A.Carrier n1 k) (hx : IsCycle A x) :
    IsCycle A (F k x) := by
  cases k with
  | zero => trivial
  | succ j =>
    show A.d (F (j+1) x) = A.zero n2 j
    rw [← hF.2.2, show A.d x = A.zero n1 j from hx, cm_zero A hA h1 h2 F hF]

lemma cm_hom {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (F : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hF : IsChainMap A n1 n2 F) (k : Nat) (x y : A.Carrier n1 k) (h : IsHomologous A x y) :
    IsHomologous A (F k x) (F k y) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨F (k+1) w, by rw [← hF.2.2, hw, cm_sub A hA h1 h2 F hF]⟩

lemma hom_smul (n k : Nat) (hn : 1 ≤ n) (r : R.Carrier) (x y : A.Carrier n k) (h : IsHomologous A x y) :
    IsHomologous A (A.smul r x) (A.smul r y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨A.smul r w, ?_⟩
  rw [ax_d_smul hA n k hn, hw]
  letI := rc R
  letI := grp A hA n k hn
  letI := md A hA n k hn
  change r • (x + -y) = r • x + - (r • y)
  rw [smul_add, smul_neg]

lemma hom_add (n k : Nat) (hn : 1 ≤ n) (x y x' y' : A.Carrier n k) (h : IsHomologous A x y)
    (h' : IsHomologous A x' y') : IsHomologous A (A.add x x') (A.add y y') := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨A.add w w', ?_⟩
  rw [ax_d_add hA n k hn, hw, hw']
  letI := grp A hA n k hn
  change (x + -y) + (x' + -y') = (x + x') + -(y + y')
  abel

-- chain maps
lemma cm_act (n : Nat) (hn : 1 ≤ n) (σ : Perm n) : IsChainMap A n n (fun _ x => A.act σ x) :=
  ⟨fun k a b => ax_act_add hA n k hn σ a b, fun k r a => ax_act_smul hA n k hn σ r a,
   fun k a => (ax_d_act hA n k hn σ a).symm⟩

lemma cm_r (n : Nat) (hn : 1 ≤ n) : IsChainMap A n (n+1) (rMap A n) :=
  ⟨fun k a b => ax_mul_add_l hA n 1 k 0 hn le_rfl a b A.unit,
   fun k r a => ax_mul_smul_l hA n 1 k 0 hn le_rfl r a A.unit,
   fun k a => (ax_leib2 hA n 1 k hn le_rfl a A.unit).symm⟩

lemma cm_rmul (n : Nat) (hn : 1 ≤ n) (m : Nat) (hm : 1 ≤ m) (b : A.Carrier m 0) :
    IsChainMap A n (n+m) (fun k a => A.mul a b) :=
  ⟨fun k a1 a2 => ax_mul_add_l hA n m k 0 hn hm a1 a2 b,
   fun k r a => ax_mul_smul_l hA n m k 0 hn hm r a b,
   fun k a => (ax_leib2 hA n m k hn hm a b).symm⟩

omit hA in
lemma cm_comp {n1 n2 n3 : Nat} (F : ∀ k, A.Carrier n2 k → A.Carrier n3 k) (G : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hF : IsChainMap A n2 n3 F) (hG : IsChainMap A n1 n2 G) :
    IsChainMap A n1 n3 (fun k x => F k (G k x)) :=
  ⟨fun k a b => by simp only [hG.1, hF.1], fun k r a => by simp only [hG.2.1, hF.2.1],
   fun k a => by simp only [hG.2.2, hF.2.2]⟩

omit hA in
lemma cm_id (n : Nat) : IsChainMap A n n (fun _ x => x) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

-- chain homotopies
lemma ch_refl (n1 n2 : Nat) (h2 : 1 ≤ n2) (f : ∀ k, A.Carrier n1 k → A.Carrier n2 k) :
    ChainHomotopy A n1 n2 f f := by
  refine ⟨fun k _ => A.zero n2 (k+1), fun k a b => (ax_add_zero hA n2 (k+1) h2 _).symm,
    fun k r a => (additive_zero A hA h2 h2 (A.smul r) (ax_smul_add hA n2 (k+1) h2 r)).symm, ?_, ?_⟩
  · intro x; rw [d_zero A hA n2 0 h2, add_neg' A hA _ _ h2]
  · intro k x; rw [d_zero A hA n2 _ h2, add_neg' A hA _ _ h2, ax_add_zero hA _ _ h2]

lemma ch_symm (n1 n2 : Nat) (h2 : 1 ≤ n2) (f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (H : ChainHomotopy A n1 n2 f g) : ChainHomotopy A n1 n2 g f := by
  obtain ⟨h, ha, hs, h0, hk⟩ := H
  refine ⟨fun k x => A.neg (h k x), ?_, ?_, ?_, ?_⟩
  · intro k a b
    show A.neg (h k (A.add a b)) = _
    rw [ha]
    letI := grp A hA n2 (k+1) h2
    change -(h k a + h k b) = -(h k a) + -(h k b)
    abel
  · intro k r a
    show A.neg (h k (A.smul r a)) = _
    rw [hs]
    letI := rc R
    letI := grp A hA n2 (k+1) h2
    letI := md A hA n2 (k+1) h2
    change -(r • h k a) = r • -(h k a)
    rw [smul_neg]
  · intro x
    rw [d_neg A hA _ _ h2, ← h0 x]
    letI := grp A hA n2 0 h2
    change g 0 x + - f 0 x = -(f 0 x + - g 0 x)
    abel
  · intro k x
    rw [d_neg A hA _ _ h2]
    have e := hk k x
    letI := grp A hA n2 (k+1) h2
    change g (k+1) x + - f (k+1) x = -(A.d (h (k+1) x)) + -(h k (A.d x))
    change f (k+1) x + - g (k+1) x = A.d (h (k+1) x) + h k (A.d x) at e
    have : g (k+1) x + - f (k+1) x = -(f (k+1) x + - g (k+1) x) := by abel
    rw [this, e]; abel

lemma ch_trans (n1 n2 : Nat) (h2 : 1 ≤ n2) (f g e : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (H1 : ChainHomotopy A n1 n2 f g) (H2 : ChainHomotopy A n1 n2 g e) : ChainHomotopy A n1 n2 f e := by
  obtain ⟨h, ha, hs, h0, hk⟩ := H1
  obtain ⟨h', ha', hs', h0', hk'⟩ := H2
  refine ⟨fun k x => A.add (h k x) (h' k x), ?_, ?_, ?_, ?_⟩
  · intro k a b
    beta_reduce
    rw [ha, ha']
    letI := grp A hA n2 (k+1) h2
    change (h k a + h k b) + (h' k a + h' k b) = (h k a + h' k a) + (h k b + h' k b)
    abel
  · intro k r a
    beta_reduce
    rw [hs, hs', ax_smul_add hA _ _ h2]
  · intro x
    rw [ax_d_add hA _ _ h2, ← h0 x, ← h0' x]
    letI := grp A hA n2 0 h2
    change f 0 x + - e 0 x = (f 0 x + - g 0 x) + (g 0 x + - e 0 x)
    abel
  · intro k x
    have e1 := hk k x
    have e2 := hk' k x
    rw [ax_d_add hA _ _ h2]
    letI := grp A hA n2 (k+1) h2
    change f (k+1) x + - g (k+1) x = A.d (h (k+1) x) + h k (A.d x) at e1
    change g (k+1) x + - e (k+1) x = A.d (h' (k+1) x) + h' k (A.d x) at e2
    change f (k+1) x + - e (k+1) x = (A.d (h (k+1) x) + A.d (h' (k+1) x)) + (h k (A.d x) + h' k (A.d x))
    have : f (k+1) x + - e (k+1) x = (f (k+1) x + - g (k+1) x) + (g (k+1) x + - e (k+1) x) := by abel
    rw [this, e1, e2]; abel

lemma ch_post (n1 n2 n3 : Nat) (h2 : 1 ≤ n2) (h3 : 1 ≤ n3) (f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (F : ∀ k, A.Carrier n2 k → A.Carrier n3 k) (hF : IsChainMap A n2 n3 F)
    (H : ChainHomotopy A n1 n2 f g) :
    ChainHomotopy A n1 n3 (fun k x => F k (f k x)) (fun k x => F k (g k x)) := by
  obtain ⟨h, ha, hs, h0, hk⟩ := H
  refine ⟨fun k x => F (k+1) (h k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; beta_reduce; rw [ha, hF.1]
  · intro k r a; beta_reduce; rw [hs, hF.2.1]
  · intro x
    rw [← cm_sub A hA h2 h3 F hF, h0, hF.2.2]
  · intro k x
    rw [← cm_sub A hA h2 h3 F hF, hk, hF.1, hF.2.2]

omit hA in
lemma ch_pre (n0 n1 n2 : Nat) (f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (G : ∀ k, A.Carrier n0 k → A.Carrier n1 k) (hG : IsChainMap A n0 n1 G)
    (H : ChainHomotopy A n1 n2 f g) :
    ChainHomotopy A n0 n2 (fun k x => f k (G k x)) (fun k x => g k (G k x)) := by
  obtain ⟨h, ha, hs, h0, hk⟩ := H
  refine ⟨fun k x => h k (G k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; beta_reduce; rw [hG.1, ha]
  · intro k r a; beta_reduce; rw [hG.2.1, hs]
  · intro x; exact h0 _
  · intro k x
    beta_reduce
    rw [hk, hG.2.2]

omit hA in
lemma ch_congr (n1 n2 : Nat) (f g f' g' : ∀ k, A.Carrier n1 k → A.Carrier n2 k)
    (hf : ∀ k x, f k x = f' k x) (hg : ∀ k x, g k x = g' k x)
    (H : ChainHomotopy A n1 n2 f g) : ChainHomotopy A n1 n2 f' g' := by
  have e1 : f = f' := funext fun k => funext fun x => hf k x
  have e2 : g = g' := funext fun k => funext fun x => hg k x
  subst e1 e2; exact H

end lib

lemma perm_all (m : Nat) (P : Equiv.Perm (Fin m) → Prop) (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hconj : ∀ g a, P a → P (g * a * g⁻¹))
    (x y : Fin m) (hxy : x ≠ y) (hs : P (Equiv.swap x y)) : ∀ σ, P σ := by
  intro σ
  have hmem : σ ∈ Submonoid.closure {σ : Equiv.Perm (Fin m) | σ.IsSwap} := by
    rw [Equiv.Perm.mclosure_isSwap]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem e he =>
    obtain ⟨a, b, hab, rfl⟩ := he
    obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hxy hab)
    rw [← hc]; exact hconj c _ hs
  | one => exact h1
  | mul a b _ _ ia ib => exact hmul a b ia ib

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

def tl (n : Nat) : Perm (n+1+1) := @permSum n (1+1) (permId n) (boxPerm 1 1)

lemma swap_tl (n : Nat) : ofE (Equiv.swap (⟨n, by omega⟩ : Fin (n+1+1)) ⟨n+1, by omega⟩) = tl n :=
  swap_last n

section perms
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)
include hA

lemma r_equiv (n k : Nat) (hn : 1 ≤ n) (σ : Perm n) (y : A.Carrier n k) :
    rMap A n k (A.act σ y) = A.act (permSum σ (permId 1)) (rMap A n k y) := by
  unfold rMap
  have q := ax_equiv hA n 1 k 0 hn le_rfl σ (permId 1) y A.unit
  rw [ax_act_id hA 1 0 le_rfl] at q
  exact q

lemma tlast (n k : Nat) (hn : 1 ≤ n) (y : A.Carrier n k) :
    A.act (tl n) (rMap A (n+1) k (rMap A n k y)) =
      rMap A (n+1) k (rMap A n k y) := by
  unfold tl
  have e := ax_assoc hA n 1 1 k 0 0 hn le_rfl le_rfl y A.unit A.unit
  have e2 : reidx (Nat.add_assoc n 1 1) (Nat.add_assoc k 0 0) (A.mul (A.mul y A.unit) A.unit)
      = A.mul (A.mul y A.unit) A.unit := rfl
  rw [e2] at e
  unfold rMap
  rw [e]
  have q := ax_equiv hA n 2 k 0 hn (by norm_num) (permId n) (boxPerm 1 1) y (A.mul A.unit A.unit)
  rw [ax_act_id hA n k hn, box_unit A hA] at q
  exact q.symm

lemma act_comp_e (n k : Nat) (hn : 1 ≤ n) (a b : Equiv.Perm (Fin n)) (x : A.Carrier n k) :
    A.act (ofE (a * b)) x = A.act (ofE a) (A.act (ofE b) x) := by
  rw [ofE_mul, ax_act_comp hA n k hn]

lemma act_one_e (n k : Nat) (hn : 1 ≤ n) (x : A.Carrier n k) : A.act (ofE 1) x = x := by
  rw [ofE_one, ax_act_id hA n k hn]

lemma act_inv_e (n k : Nat) (hn : 1 ≤ n) (g : Equiv.Perm (Fin n)) (x : A.Carrier n k) :
    A.act (ofE g) (A.act (ofE g⁻¹) x) = x := by
  rw [← act_comp_e A hA n k hn, mul_inv_cancel, act_one_e A hA n k hn]

lemma cyc_sub (n k : Nat) (hn : 1 ≤ n) (x y : A.Carrier n k) (hx : IsCycle A x) (hy : IsCycle A y) :
    IsCycle A (A.add x (A.neg y)) := by
  cases k with
  | zero => trivial
  | succ j =>
    show A.d _ = _
    rw [d_sub A hA n j hn, show A.d x = A.zero n j from hx, show A.d y = A.zero n j from hy,
      add_neg' A hA n j hn]

lemma rinj (n k : Nat) (hn : 1 ≤ n) (hq : IsRMapQuasiIso A n) (x y : A.Carrier n k)
    (hx : IsCycle A x) (hy : IsCycle A y) (h : IsHomologous A (rMap A n k x) (rMap A n k y)) :
    IsHomologous A x y := by
  apply (hq k).1 _ (cyc_sub A hA n k hn x y hx hy)
  unfold IsHomologous at h
  rw [cm_sub A hA hn (by omega) _ (cm_r A hA n hn)]
  exact h

lemma hom_big (hq : ∀ n, 1 ≤ n → IsRMapQuasiIso A n) (n : Nat) (hn : 1 ≤ n) :
    ∀ e : Equiv.Perm (Fin (n+1+1)), ∀ k (z : A.Carrier (n+1+1) k), IsCycle A z →
      IsHomologous A (A.act (ofE e) z) z := by
  have hn2 : 1 ≤ n + 1 + 1 := by omega
  intro e0
  refine perm_all (n+1+1) (fun e => ∀ k (z : A.Carrier (n+1+1) k), IsCycle A z →
      IsHomologous A (A.act (ofE e) z) z) ?_ ?_ ?_ (⟨n, by omega⟩ : Fin (n+1+1)) ⟨n+1, by omega⟩ (by simp) ?_ e0
  · intro k z hz
    rw [ofE_one, ax_act_id hA _ k hn2]; exact hom_refl A hA _ k hn2 z
  · intro a b ha hb k z hz
    rw [act_comp_e A hA _ k hn2]
    refine hom_trans A hA _ k hn2 _ _ _ ?_ (ha k z hz)
    exact cm_hom A hA hn2 hn2 _ (cm_act A hA _ hn2 (ofE a)) k _ _ (hb k z hz)
  · intro g a ha k z hz
    rw [act_comp_e A hA _ k hn2, act_comp_e A hA _ k hn2]
    have h1 := ha k _ (cm_cycle A hA hn2 hn2 _ (cm_act A hA _ hn2 (ofE g⁻¹)) k z hz)
    have h2 := cm_hom A hA hn2 hn2 _ (cm_act A hA _ hn2 (ofE g)) k _ _ h1
    simp only [act_inv_e A hA _ k hn2] at h2
    exact h2
  · intro k z hz
    rw [swap_tl]
    obtain ⟨y1, hy1, hy1z⟩ := (hq (n+1) (by omega) k).2 z hz
    obtain ⟨y, hy, hyy1⟩ := (hq n hn k).2 y1 hy1
    have h3 : IsHomologous A (rMap A (n+1) k (rMap A n k y)) z :=
      hom_trans A hA _ k hn2 _ _ _ (cm_hom A hA (by omega) hn2 _ (cm_r A hA (n+1) (by omega)) k _ _ hyy1) hy1z
    have h4 := cm_hom A hA hn2 hn2 _ (cm_act A hA _ hn2 (tl n)) k _ _
      (hom_symm A hA _ k hn2 _ _ h3)
    rw [tlast A hA n k hn] at h4
    exact hom_trans A hA _ k hn2 _ _ _ h4 h3

lemma part3a (hq : ∀ n, 1 ≤ n → IsRMapQuasiIso A n) :
    ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (z : A.Carrier n k),
      IsCycle A z → IsHomologous A (A.act σ z) z := by
  intro n k hn σ z hz
  have hn1 : 1 ≤ n + 1 := by omega
  have hn2 : 1 ≤ n + 1 + 1 := by omega
  have cz := cm_cycle A hA hn hn _ (cm_act A hA n hn σ) k z hz
  apply rinj A hA n k hn (hq n hn) _ _ cz hz
  apply rinj A hA (n+1) k hn1 (hq (n+1) hn1) _ _
    (cm_cycle A hA hn hn1 _ (cm_r A hA n hn) k _ cz) (cm_cycle A hA hn hn1 _ (cm_r A hA n hn) k _ hz)
  rw [r_equiv A hA n k hn, r_equiv A hA (n+1) k hn1]
  have := hom_big A hA hq n hn (toE (permSum (permSum σ (permId 1)) (permId 1))) k
    (rMap A (n+1) k (rMap A n k z))
    (cm_cycle A hA hn1 hn2 _ (cm_r A hA (n+1) hn1) k _ (cm_cycle A hA hn hn1 _ (cm_r A hA n hn) k _ hz))
  rwa [ofE_toE] at this

-- chain homotopy version
variable (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k)
  (hS : ∀ n, 1 ≤ n →
    IsChainMap A (n + 1) n (s n) ∧
    ChainHomotopy A n n (fun k x => s n k (rMap A n k x)) (fun _ x => x) ∧
    ChainHomotopy A (n + 1) (n + 1) (fun k y => rMap A n k (s n k y)) (fun _ y => y))
include hS

lemma ch_big (n : Nat) (hn : 1 ≤ n) :
    ∀ e : Equiv.Perm (Fin (n+1+1)), ChainHomotopy A (n+1+1) (n+1+1)
      (fun k x => A.act (ofE e) x) (fun _ x => x) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hn2 : 1 ≤ n + 1 + 1 := by omega
  intro e0
  refine perm_all (n+1+1) (fun e => ChainHomotopy A (n+1+1) (n+1+1)
      (fun k x => A.act (ofE e) x) (fun _ x => x)) ?_ ?_ ?_ (⟨n, by omega⟩ : Fin (n+1+1)) ⟨n+1, by omega⟩ (by simp) ?_ e0
  · exact ch_congr A _ _ _ _ _ _ (fun k x => (act_one_e A hA _ k hn2 x).symm) (fun _ _ => rfl)
      (ch_refl A hA _ _ hn2 (fun _ x => x))
  · intro a b ha hb
    have h1 := ch_post A hA _ _ _ hn2 hn2 _ _ _ (cm_act A hA _ hn2 (ofE a)) hb
    have h2 := ch_trans A hA _ _ hn2 _ _ _ h1 ha
    exact ch_congr A _ _ _ _ _ _ (fun k x => (act_comp_e A hA _ k hn2 a b x).symm) (fun _ _ => rfl) h2
  · intro g a ha
    have h1 := ch_pre A _ _ _ _ _ _ (cm_act A hA _ hn2 (ofE g⁻¹)) ha
    have h2 := ch_post A hA _ _ _ hn2 hn2 _ _ _ (cm_act A hA _ hn2 (ofE g)) h1
    refine ch_congr A _ _ _ _ _ _ ?_ (fun k x => act_inv_e A hA _ k hn2 g x) h2
    intro k x
    rw [act_comp_e A hA _ k hn2, act_comp_e A hA _ k hn2]
  · rw [swap_tl]
    obtain ⟨sc0, _, rs0⟩ := hS n hn
    obtain ⟨sc1, _, rs1⟩ := hS (n+1) hn1
    have c1 := ch_pre A _ _ _ _ _ (s (n+1)) sc1
      (ch_post A hA _ _ _ hn1 hn2 _ _ _ (cm_r A hA (n+1) hn1) rs0)
    have c2 := ch_trans A hA _ _ hn2 _ _ _ c1 rs1
    have c3 := ch_symm A hA _ _ hn2 _ _
      (ch_post A hA _ _ _ hn2 hn2 _ _ _ (cm_act A hA _ hn2 (tl n)) c2)
    have c4 := ch_congr A _ _ _ _ _ _ (fun _ _ => rfl)
      (fun k x => tlast A hA n k hn (s n k (s (n+1) k x))) c3
    exact ch_trans A hA _ _ hn2 _ _ _ c4 c2

lemma part4a : ∀ n, 1 ≤ n → ∀ (σ : Perm n),
    ChainHomotopy A n n (fun k x => A.act σ x) (fun _ x => x) := by
  intro n hn σ
  have hn1 : 1 ≤ n + 1 := by omega
  have hn2 : 1 ≤ n + 1 + 1 := by omega
  obtain ⟨sc0, sr0, _⟩ := hS n hn
  obtain ⟨sc1, sr1, _⟩ := hS (n+1) hn1
  -- ssrr ≃ id
  have c1 := ch_pre A _ _ _ _ _ _ (cm_r A hA n hn) (ch_post A hA _ _ _ hn1 hn _ _ _ sc0 sr1)
  have c2 := ch_trans A hA _ _ hn _ _ _ c1 sr0
  have c3 := ch_symm A hA _ _ hn _ _ (ch_pre A _ _ _ _ _ _ (cm_act A hA n hn σ) c2)
  have c4 := ch_big A hA s hS n hn (toE (permSum (permSum σ (permId 1)) (permId 1)))
  have c5 := ch_post A hA _ _ _ hn1 hn _ _ _ sc0
    (ch_post A hA _ _ _ hn2 hn1 _ _ _ sc1
      (ch_pre A _ _ _ _ _ _ (cm_comp A _ _ (cm_r A hA (n+1) hn1) (cm_r A hA n hn)) c4))
  have c6 := ch_congr A _ _ _ _ _ _ (fun k x => by
      rw [ofE_toE, ← r_equiv A hA (n+1) k hn1, ← r_equiv A hA n k hn]) (fun _ _ => rfl) c5
  have c7 := ch_trans A hA _ _ hn _ _ _ c3 c6
  exact ch_trans A hA _ _ hn _ _ _ c7 c2

end perms

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section mulhom
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)

omit hA in
lemma reidx_zero {n k1 k2 : Nat} (h : k1 = k2) : reidx rfl h (A.zero n k1) = A.zero n k2 := by
  subst h; rfl

omit hA in
lemma bd_reidx {n k1 k2 : Nat} (h : k1 = k2) (x : A.Carrier n k1) :
    IsBoundary A (reidx rfl h x) ↔ IsBoundary A x := by subst h; rfl

omit hA in
lemma reidx_mul_r {m n p q1 q2 : Nat} (h : q1 = q2) (x : A.Carrier m p) (y : A.Carrier n q1) :
    A.mul x (reidx rfl h y) = reidx rfl (congrArg (p + ·) h) (A.mul x y) := by subst h; rfl

omit hA in
lemma reidx_mul_l {m n p1 p2 q : Nat} (h : p1 = p2) (x : A.Carrier m p1) (y : A.Carrier n q) :
    A.mul (reidx rfl h x) y = reidx rfl (congrArg (· + q) h) (A.mul x y) := by subst h; rfl

omit hA in
lemma reidx_irr {n k1 k2 : Nat} (h h' : k1 = k2) (x : A.Carrier n k1) : reidx rfl h x = reidx rfl h' x := rfl

include hA

lemma bd_smul (n k : Nat) (hn : 1 ≤ n) (r : R.Carrier) (x : A.Carrier n k) (h : IsBoundary A x) :
    IsBoundary A (A.smul r x) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨A.smul r y, ax_d_smul hA n k hn r y⟩

lemma mul_zero_r (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) :
    A.mul a (A.zero n q) = A.zero (m+n) (p+q) :=
  additive_zero A hA hn (by omega) (A.mul a) (fun x y => ax_mul_add_r hA m n p q hm hn a x y)

lemma mul_zero_l (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (b : A.Carrier n q) :
    A.mul (A.zero m p) b = A.zero (m+n) (p+q) :=
  additive_zero A hA hm (by omega) (fun x => A.mul x b) (fun x y => ax_mul_add_l hA m n p q hm hn x y b)

lemma smul_zero' (n k : Nat) (hn : 1 ≤ n) (r : R.Carrier) : A.smul r (A.zero n k) = A.zero n k :=
  additive_zero A hA hn hn (A.smul r) (ax_smul_add hA n k hn r)

lemma sign_sq (n k : Nat) (hn : 1 ≤ n) (j : Nat) (x : A.Carrier n k) :
    A.smul (signPow R j) (A.smul (signPow R j) x) = x := by
  rw [← ax_mul_smul hA n k hn]
  have : R.mul (signPow R j) (signPow R j) = R.one := by
    letI := rc R
    rw [signPow_eq]
    show ((-1 : R.Carrier)^j) * ((-1)^j) = 1
    rw [← mul_pow]; simp
  rw [this, ax_one_smul hA n k hn]

lemma smul_cycle (n k : Nat) (hn : 1 ≤ n) (r : R.Carrier) (x : A.Carrier n k) (hx : IsCycle A x) :
    IsCycle A (A.smul r x) := by
  cases k with
  | zero => trivial
  | succ j =>
    show A.d (A.smul r x) = _
    rw [ax_d_smul hA n j hn, show A.d x = A.zero n j from hx, smul_zero' A hA n j hn]

lemma mul_cycle (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) (b : A.Carrier n q)
    (ha : IsCycle A a) (hb : IsCycle A b) : IsCycle A (A.mul a b) := by
  have hmn : 1 ≤ m + n := by omega
  cases p with
  | zero =>
    cases q with
    | zero => trivial
    | succ j =>
      rw [← reidx_cycle A (Nat.zero_add (j+1))]
      show A.d (reidx rfl (Nat.zero_add (j+1)) (A.mul a b)) = A.zero (m+n) j
      rw [ax_leib1 hA m n j hm hn a b, show A.d b = A.zero n j from hb, mul_zero_r A hA m n 0 j hm hn,
        reidx_zero]
  | succ i =>
    cases q with
    | zero =>
      show A.d (reidx rfl (Nat.add_zero (i+1)) (A.mul a b)) = A.zero (m+n) i
      have := ax_leib2 hA m n i hm hn a b
      rw [show A.d a = A.zero m i from ha, mul_zero_l A hA m n i 0 hm hn] at this
      exact this
    | succ j =>
      rw [← reidx_cycle A (show (i+1)+(j+1) = ((i+1)+j)+1 by omega)]
      show A.d (reidx rfl _ (A.mul a b)) = _
      rw [ax_leib3 hA m n i j hm hn a b, show A.d a = A.zero m i from ha,
        show A.d b = A.zero n j from hb, mul_zero_l A hA m n i (j+1) hm hn,
        mul_zero_r A hA m n (i+1) j hm hn, reidx_zero, smul_zero' A hA _ _ hmn, add_zero' A hA _ _ hmn]

lemma mul_bd_r (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (y : A.Carrier m (p+1)) (c : A.Carrier n q)
    (hc : IsCycle A c) : IsBoundary A (A.mul (A.d y) c) := by
  have hmn : 1 ≤ m + n := by omega
  cases q with
  | zero => exact ⟨reidx rfl (by omega) (A.mul y c), ax_leib2 hA m n p hm hn y c⟩
  | succ j =>
    have e := ax_leib3 hA m n p j hm hn y c
    rw [show A.d c = A.zero n j from hc, mul_zero_r A hA m n (p+1) j hm hn, smul_zero' A hA _ _ hmn,
      add_zero' A hA _ _ hmn] at e
    rw [← bd_reidx A (show p + (j+1) = (p+1)+j by omega)]
    exact ⟨_, e⟩

lemma mul_bd_l (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : A.Carrier m p) (y : A.Carrier n (q+1))
    (hc : IsCycle A c) : IsBoundary A (A.mul c (A.d y)) := by
  have hmn : 1 ≤ m + n := by omega
  cases p with
  | zero =>
    have e := ax_leib1 hA m n q hm hn c y
    rw [← bd_reidx A (Nat.zero_add q)]
    exact ⟨_, e⟩
  | succ i =>
    have e := ax_leib3 hA m n i q hm hn c y
    rw [show A.d c = A.zero m i from hc, mul_zero_l A hA m n i (q+1) hm hn, reidx_zero,
      ax_zero_add hA _ _ hmn] at e
    rw [← sign_sq A hA _ _ hmn (i+1) (A.mul c (A.d y)), ← e]
    exact bd_smul A hA _ _ hmn _ _ ⟨_, rfl⟩

lemma f_sub {n1 n2 k1 k2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (f : A.Carrier n1 k1 → A.Carrier n2 k2) (hf : ∀ a b, f (A.add a b) = A.add (f a) (f b))
    (x y : A.Carrier n1 k1) : f (A.add x (A.neg y)) = A.add (f x) (A.neg (f y)) := by
  rw [hf, additive_neg A hA h1 h2 f hf]

lemma mul_hom_r (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (x x' : A.Carrier m p) (c : A.Carrier n q)
    (hc : IsCycle A c) (h : IsHomologous A x x') : IsHomologous A (A.mul x c) (A.mul x' c) := by
  obtain ⟨y, hy⟩ := h
  unfold IsHomologous
  rw [← f_sub A hA hm (by omega) (fun x => A.mul x c) (fun a1 a2 => ax_mul_add_l hA m n p q hm hn a1 a2 c),
    ← hy]
  exact mul_bd_r A hA m n p q hm hn y c hc

lemma mul_hom_l (m n p q : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : A.Carrier m p) (x x' : A.Carrier n q)
    (hc : IsCycle A c) (h : IsHomologous A x x') : IsHomologous A (A.mul c x) (A.mul c x') := by
  obtain ⟨y, hy⟩ := h
  unfold IsHomologous
  rw [← f_sub A hA hn (by omega) (fun x => A.mul c x) (fun a1 a2 => ax_mul_add_r hA m n p q hm hn c a1 a2),
    ← hy]
  exact mul_bd_l A hA m n p q hm hn c y hc

lemma hom_reidx {n k1 k2 : Nat} (h : k1 = k2) (x y : A.Carrier n k1) (hxy : IsHomologous A x y) :
    IsHomologous A (reidx rfl h x) (reidx rfl h y) := (reidx_hom A h x y).mpr hxy

end mulhom

section part3
variable {R : CommRingData} (A : DgTCAData R) (hH : IsHTCA A)
include hH

lemma part3 :
        (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (z : A.Carrier n k),
          IsCycle A z → IsHomologous A (A.act σ z) z) ∧
        (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q),
          IsCycle A a → IsCycle A b →
          ∃ ab : A.Carrier 1 (p + q),
            IsCycle A ab ∧ IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b)) ∧
        (∀ p (a : A.Carrier 1 p),
          IsCycle A a →
          IsHomologous A (reidx rfl (Nat.zero_add p) (A.mul A.unit a)) (rMap A 1 p a)) ∧
        (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q)
          (ab : A.Carrier 1 (p + q)) (ba : A.Carrier 1 (q + p)),
          IsCycle A a → IsCycle A b → IsCycle A ab → IsCycle A ba →
          IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
          IsHomologous A (rMap A 1 (q + p) ba) (A.mul b a) →
          IsHomologous A (reidx rfl (Nat.add_comm q p) ba) (A.smul (signPow R (p * q)) ab)) ∧
        (∀ p q r (a : A.Carrier 1 p) (b : A.Carrier 1 q) (c : A.Carrier 1 r)
          (ab : A.Carrier 1 (p + q)) (bc : A.Carrier 1 (q + r))
          (ab_c : A.Carrier 1 ((p + q) + r)) (a_bc : A.Carrier 1 (p + (q + r))),
          IsCycle A a → IsCycle A b → IsCycle A c →
          IsCycle A ab → IsCycle A bc → IsCycle A ab_c → IsCycle A a_bc →
          IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
          IsHomologous A (rMap A 1 (q + r) bc) (A.mul b c) →
          IsHomologous A (rMap A 1 ((p + q) + r) ab_c) (A.mul ab c) →
          IsHomologous A (rMap A 1 (p + (q + r)) a_bc) (A.mul a bc) →
          IsHomologous A (reidx rfl (Nat.add_assoc p q r) ab_c) a_bc) := by
  obtain ⟨hA, hq⟩ := hH
  have P3a := part3a A hA hq
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 1 + 1 := by norm_num
  have l3 : (1:Nat) ≤ 1 + 1 + 1 := by norm_num
  refine ⟨P3a, ?_, ?_, ?_, ?_⟩
  · intro p q a b ha hb
    obtain ⟨x, hx, hxy⟩ := (hq 1 l1 (p+q)).2 (A.mul a b) (mul_cycle A hA 1 1 p q l1 l1 a b ha hb)
    exact ⟨x, hx, hxy⟩
  · intro p a ha
    have e := ax_tcomm hA 1 1 p 0 l1 l1 a A.unit
    have e2 : reidx (Nat.add_comm 1 1) (Nat.add_comm 0 p) (A.mul A.unit a) =
        reidx rfl (Nat.zero_add p) (A.mul A.unit a) := rfl
    have e3 : signPow R (p * 0) = R.one := rfl
    rw [e2, e3, ax_one_smul hA _ _ l2] at e
    rw [e]
    exact P3a 2 p l2 _ _ (cm_cycle A hA l1 l2 _ (cm_r A hA 1 l1) p a ha)
  · intro p q a b ab ba ha hb hab hba h1 h2
    apply rinj A hA 1 (p+q) l1 (hq 1 l1) _ _ ((reidx_cycle A _ ba).mpr hba)
      (smul_cycle A hA 1 _ l1 _ ab hab)
    rw [← reidx_fun A (rMap A 1), (cm_r A hA 1 l1).2.1]
    have e := ax_tcomm hA 1 1 p q l1 l1 a b
    have e2 : reidx (Nat.add_comm 1 1) (Nat.add_comm q p) (A.mul b a) =
        reidx rfl (Nat.add_comm q p) (A.mul b a) := rfl
    rw [e2] at e
    refine hom_trans A hA _ _ l2 _ _ _ (hom_reidx A hA _ _ _ h2) ?_
    rw [e]
    apply hom_smul A hA _ _ l2
    refine hom_trans A hA _ _ l2 _ _ _ (P3a 2 _ l2 _ _ (mul_cycle A hA 1 1 p q l1 l1 a b ha hb)) ?_
    exact hom_symm A hA _ _ l2 _ _ h1
  · intro p q r a b c ab bc ab_c a_bc ha hb hc hab hbc habc habc' h1 h2 h3 h4
    have hA3 := Nat.add_assoc p q r
    apply rinj A hA 1 _ l1 (hq 1 l1) _ _ ((reidx_cycle A _ ab_c).mpr habc) habc'
    apply rinj A hA (1+1) _ l2 (hq (1+1) l2) _ _
      (cm_cycle A hA l1 l2 _ (cm_r A hA 1 l1) _ _ ((reidx_cycle A _ ab_c).mpr habc))
      (cm_cycle A hA l1 l2 _ (cm_r A hA 1 l1) _ _ habc')
    rw [← reidx_fun A (rMap A 1), ← reidx_fun A (rMap A (1+1))]
    have hM := mul_cycle A hA 2 1 (p+q) r l2 l1 _ c (mul_cycle A hA 1 1 p q l1 l1 a b ha hb) hc
    -- right side
    have eR1 : rMap A (1+1) _ (A.mul a bc) = A.mul a (rMap A 1 _ bc) :=
      ax_assoc hA 1 1 1 p (q+r) 0 l1 l1 l1 a bc A.unit
    have eR2 : A.mul a (A.mul b c) = reidx rfl hA3 (A.mul (A.mul a b) c) :=
      (ax_assoc hA 1 1 1 p q r l1 l1 l1 a b c).symm
    have R1 := cm_hom A hA l2 l3 _ (cm_r A hA (1+1) l2) _ _ _ h4
    rw [eR1] at R1
    have R2 := mul_hom_l A hA 1 2 p _ l1 l2 a _ _ ha h2
    rw [eR2] at R2
    have RR := hom_trans A hA _ _ l3 _ _ _ R1 R2
    -- left side
    have eL1 : rMap A (1+1) ((p+q)+r) (A.mul ab c) = A.mul ab (A.mul c A.unit) :=
      ax_assoc hA 1 1 1 (p+q) r 0 l1 l1 l1 ab c A.unit
    have et := ax_tcomm hA 1 1 0 r l1 l1 A.unit c
    rw [Nat.zero_mul] at et
    have e0 : signPow R 0 = R.one := rfl
    rw [e0, ax_one_smul hA _ _ l2] at et
    have ecu : A.mul c A.unit = reidx rfl (Nat.zero_add r) (A.act (boxPerm 1 1) (A.mul A.unit c)) := by
      rw [← et, reidx_trans A hA]; rfl
    have eY : A.mul ab (A.act (boxPerm 1 1) (A.mul A.unit c)) =
        A.act (permSum (permId 1) (boxPerm 1 1)) (A.mul ab (A.mul A.unit c)) := by
      have q := ax_equiv hA 1 2 (p+q) (0+r) l1 (by norm_num) (permId 1) (boxPerm 1 1) ab (A.mul A.unit c)
      rw [ax_act_id hA 1 _ l1] at q; exact q
    have eA : A.mul ab (A.mul A.unit c) =
        reidx rfl (Nat.add_assoc (p+q) 0 r) (A.mul (rMap A 1 _ ab) c) :=
      (ax_assoc hA 1 1 1 (p+q) 0 r l1 l1 l1 ab A.unit c).symm
    have L1 := cm_hom A hA l2 l3 _ (cm_r A hA (1+1) l2) _ _ _ h3
    rw [eL1, ecu, reidx_mul_r, eY, eA] at L1
    have Z1 := hom_reidx A hA (Nat.add_assoc (p+q) 0 r) _ _ (mul_hom_r A hA 2 1 (p+q) r l2 l1 _ _ c hc h1)
    have Zc : IsCycle A (reidx rfl (Nat.add_assoc (p+q) 0 r) (A.mul (rMap A 1 _ ab) c)) :=
      (reidx_cycle A _ _).mpr (mul_cycle A hA 2 1 (p+q) r l2 l1 _ c
        (cm_cycle A hA l1 l2 _ (cm_r A hA 1 l1) _ _ hab) hc)
    have Z2 := hom_trans A hA _ _ l3 _ _ _ (P3a _ _ l3 (@permSum 1 (1+1) (permId 1) (boxPerm 1 1)) _ Zc) Z1
    have Z3 := hom_reidx A hA (congrArg ((p+q) + ·) (Nat.zero_add r)) _ _ Z2
    rw [reidx_trans A hA] at Z3
    have LL := hom_trans A hA _ _ l3 _ _ _ L1 Z3
    have LL' := hom_reidx A hA hA3 _ _ LL
    exact hom_trans A hA _ _ l3 _ _ _ LL' (hom_symm A hA _ _ l3 _ _ RR)

end part3

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

lemma T1T1 : permComp T1 T1 = permId 3 := by
  apply perm_ext; intro i; fin_cases i <;> rfl

lemma grp_fact {G : Type} [AddCommGroup G] (X a b : G) (h : 0 = a + b) : X = a + X + b := by
  rw [add_comm a X, add_assoc, ← h, add_zero]

section part4
variable {R : CommRingData} (A : DgTCAData R) (hA : IsDgTCA A)
include hA

lemma zero_smul' (n k : Nat) (hn : 1 ≤ n) (x : A.Carrier n k) : A.smul R.zero x = A.zero n k := by
  letI := rc R
  letI := grp A hA n k hn
  letI := md A hA n k hn
  exact zero_smul R.Carrier x

lemma smul_comm' (n k : Nat) (hn : 1 ≤ n) (r t : R.Carrier) (x : A.Carrier n k) :
    A.smul r (A.smul t x) = A.smul t (A.smul r x) := by
  rw [← ax_mul_smul hA n k hn, ← ax_mul_smul hA n k hn, R.mul_comm]

lemma unit_c (c : A.Carrier 1 0) : A.mul A.unit c = A.act (boxPerm 1 1) (A.mul c A.unit) := by
  have e := ax_tcomm hA 1 1 0 0 le_rfl le_rfl c A.unit
  have e0 : signPow R (0 * 0) = R.one := rfl
  rw [e0, ax_one_smul hA _ _ (by norm_num)] at e
  exact e

lemma rc_swap (k : Nat) (x : A.Carrier 1 k) (c : A.Carrier 1 0) :
    rMap A 2 k (A.mul x c) = A.act T1 (A.mul (rMap A 1 k x) c) := by
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l3 : (1:Nat) ≤ 3 := by norm_num
  have e1 : A.mul (rMap A 1 k x) c = A.mul x (A.mul A.unit c) :=
    ax_assoc hA 1 1 1 k 0 0 l1 l1 l1 x A.unit c
  have e2 : A.mul x (A.act (boxPerm 1 1) (A.mul c A.unit)) =
      A.act T1 (A.mul x (A.mul c A.unit)) := by
    have q := ax_equiv hA 1 2 k 0 l1 (by norm_num) (permId 1) (boxPerm 1 1) x (A.mul c A.unit)
    rw [ax_act_id hA 1 _ l1] at q; exact q
  have e3 : A.mul x (A.mul c A.unit) = rMap A 2 k (A.mul x c) :=
    (ax_assoc hA 1 1 1 k 0 0 l1 l1 l1 x c A.unit).symm
  rw [e1, unit_c A hA, e2, e3, ← ax_act_comp hA 3 k l3, T1T1, ax_act_id hA 3 k l3]

variable (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k)
  (hS : ∀ n, 1 ≤ n →
    IsChainMap A (n + 1) n (s n) ∧
    ChainHomotopy A n n (fun k x => s n k (rMap A n k x)) (fun _ x => x) ∧
    ChainHomotopy A (n + 1) (n + 1) (fun k y => rMap A n k (s n k y)) (fun _ y => y))
include hS

lemma stepG (c : A.Carrier 1 0) :
    ChainHomotopy A 2 2 (fun k y => A.mul (s 1 k y) c) (fun k y => s 2 k (A.mul y c)) := by
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 2 := by norm_num
  have l3 : (1:Nat) ≤ 3 := by norm_num
  obtain ⟨sc1, sr1, rs1⟩ := hS 1 l1
  obtain ⟨sc2, sr2, rs2⟩ := hS 2 l2
  have cG : IsChainMap A 2 2 (fun k y => A.mul (s 1 k y) c) := cm_comp A _ _ (cm_rmul A hA 1 l1 1 l1 c) sc1
  have g1 := ch_pre A _ _ _ _ _ _ cG sr2
  have g1' := ch_symm A hA _ _ l2 _ _ g1
  have g1'' := ch_congr A _ _ _ _ _ _ (fun _ _ => rfl)
    (fun k y => congrArg (s 2 k) (rc_swap A hA k (s 1 k y) c)) g1'
  have cH : IsChainMap A 2 3 (fun k y => A.mul (rMap A 1 k (s 1 k y)) c) :=
    cm_comp A _ _ (cm_rmul A hA 2 l2 1 l1 c) (cm_comp A _ _ (cm_r A hA 1 l1) sc1)
  have g2 := ch_post A hA _ _ _ l3 l2 _ _ _ sc2
    (ch_pre A _ _ _ _ _ _ cH (part4a A hA s hS 3 l3 T1))
  have g3 := ch_post A hA _ _ _ l3 l2 _ _ _ sc2
    (ch_post A hA _ _ _ l2 l3 _ _ _ (cm_rmul A hA 2 l2 1 l1 c) rs1)
  exact ch_trans A hA _ _ l2 _ _ _ (ch_trans A hA _ _ l2 _ _ _ g1'' g2) g3

lemma stepR1 (b c : A.Carrier 1 0) :
    ChainHomotopy A 1 3 (fun k a => A.mul a (rMap A 1 0 (s 1 0 (A.mul b c))))
      (fun k a => A.mul a (A.mul b c)) := by
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 1 + 1 := by norm_num
  have l3 : (1:Nat) ≤ 1 + (1 + 1) := by norm_num
  obtain ⟨h, _, _, h0, _⟩ := (hS 1 l1).2.2
  have hw := h0 (A.mul b c)
  set w := h 0 (A.mul b c)
  refine ⟨fun k a => A.smul (signPow R k) (A.mul a w), ?_, ?_, ?_, ?_⟩
  · intro k a1 a2
    beta_reduce
    rw [ax_mul_add_l hA 1 2 k 1 l1 l2, ax_smul_add hA _ _ l3]
  · intro k r a
    beta_reduce
    rw [ax_mul_smul_l hA 1 2 k 1 l1 l2, smul_comm' A hA _ _ l3]
  · intro x
    beta_reduce
    rw [← f_sub A hA l2 l3 (A.mul x) (fun a1 a2 => ax_mul_add_r hA 1 2 0 0 l1 l2 x a1 a2), hw]
    have e0 : signPow R 0 = R.one := rfl
    rw [e0, ax_one_smul hA _ _ l3]
    exact (ax_leib1 hA 1 2 0 l1 l2 x w).symm
  · intro k x
    beta_reduce
    rw [← f_sub A hA l2 l3 (A.mul x) (fun a1 a2 => ax_mul_add_r hA 1 2 (k+1) 0 l1 l2 x a1 a2), hw]
    rw [ax_d_smul hA _ _ l3]
    have e := ax_leib3 hA 1 2 k 0 l1 l2 x w
    have e' : A.d (A.mul x w) = A.add (@A.mul 1 2 k (0+1) (A.d x) w) (A.smul (signPow R (k + 1)) (@A.mul 1 2 (k+1) 0 x (A.d w))) := e
    rw [e', ax_smul_add hA _ _ l3, sign_sq A hA _ _ l3, signPow_succ]
    have hz := ax_add_smul hA _ _ l3 (R.neg (signPow R k)) (signPow R k) (A.mul (A.d x) w)
    rw [R.neg_add_cancel, zero_smul' A hA _ _ l3] at hz
    letI := grp A hA (1+(1+1)) (k+1) l3
    change A.mul x (A.d w) = (A.smul (R.neg (signPow R k)) (A.mul (A.d x) w) + A.mul x (A.d w)) +
      A.smul (signPow R k) (A.mul (A.d x) w)
    change 0 = A.smul (R.neg (signPow R k)) (A.mul (A.d x) w) + A.smul (signPow R k) (A.mul (A.d x) w) at hz
    exact grp_fact _ _ _ hz

lemma part4e (b c : A.Carrier 1 0) :
    ChainHomotopy A 1 1
      (fun p a => s 1 p (A.mul (s 1 p (A.mul a b)) c))
      (fun p a => s 1 p (A.mul a (s 1 0 (A.mul b c)))) := by
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 2 := by norm_num
  have l3 : (1:Nat) ≤ 3 := by norm_num
  obtain ⟨sc1, sr1, rs1⟩ := hS 1 l1
  obtain ⟨sc2, sr2, rs2⟩ := hS 2 l2
  have L := ch_post A hA _ _ _ l2 l1 _ _ _ sc1
    (ch_pre A _ _ _ _ _ _ (cm_rmul A hA 1 l1 1 l1 b) (stepG A hA s hS c))
  set e := s 1 0 (A.mul b c)
  have r1 := ch_symm A hA _ _ l2 _ _ (ch_pre A _ _ _ _ _ _ (cm_rmul A hA 1 l1 1 l1 e) sr2)
  have r1' := ch_congr A _ _ _ _ _ _ (fun _ _ => rfl)
    (fun k a => congrArg (s 2 k) (ax_assoc hA 1 1 1 k 0 0 l1 l1 l1 a e A.unit)) r1
  have r2 := ch_post A hA _ _ _ l3 l2 _ _ _ sc2 (stepR1 A hA s hS b c)
  have r3 := ch_post A hA _ _ _ l2 l1 _ _ _ sc1 (ch_trans A hA _ _ l2 _ _ _ r1' r2)
  have r3' := ch_congr A _ _ _ _ _ _ (fun _ _ => rfl)
    (fun k a => congrArg (fun z => s 1 k (s 2 k z)) (ax_assoc hA 1 1 1 k 0 0 l1 l1 l1 a b c).symm) r3
  exact ch_trans A hA _ _ l1 _ _ _ L (ch_symm A hA _ _ l1 _ _ r3')

end part4

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

lemma part4 (R : CommRingData) :
      (∀ (A : DgTCAData R) (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k),
        IsStrongHTCA A s →
        (∀ n, 1 ≤ n → ∀ (σ : Perm n),
          ChainHomotopy A n n (fun k x => A.act σ x) (fun _ x => x)) ∧
        ChainHomotopy A 1 1 (fun p a => s 1 p (A.mul a A.unit)) (fun _ a => a) ∧
        ChainHomotopy A 1 1
          (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul A.unit a)))
          (fun _ a => a) ∧
        (∀ (b : A.Carrier 1 0),
          ChainHomotopy A 1 1
            (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul b a)))
            (fun p a => s 1 p (A.mul a b))) ∧
        (∀ (b c : A.Carrier 1 0),
          ChainHomotopy A 1 1
            (fun p a => s 1 p (A.mul (s 1 p (A.mul a b)) c))
            (fun p a => s 1 p (A.mul a (s 1 0 (A.mul b c)))))) := by
  intro A s ⟨hA, hS⟩
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 1 + 1 := by norm_num
  have P4a := part4a A hA s hS
  obtain ⟨sc1, sr1, rs1⟩ := hS 1 l1
  have tc : ∀ p (a : A.Carrier 1 p) (b : A.Carrier 1 0),
      reidx rfl (Nat.zero_add p) (A.mul b a) = A.act (boxPerm 1 1) (A.mul a b) := by
    intro p a b
    have e := ax_tcomm hA 1 1 p 0 l1 l1 a b
    have e2 : reidx (Nat.add_comm 1 1) (Nat.add_comm 0 p) (A.mul b a) =
        reidx rfl (Nat.zero_add p) (A.mul b a) := rfl
    have e3 : signPow R (p * 0) = R.one := rfl
    rw [e2, e3, ax_one_smul hA _ _ l2] at e
    exact e
  refine ⟨P4a, sr1, ?_, ?_, part4e A hA s hS⟩
  · have c1 := ch_post A hA _ _ _ l2 l1 _ _ _ sc1
      (ch_pre A _ _ _ _ _ _ (cm_r A hA 1 l1) (P4a 2 l2 (boxPerm 1 1)))
    have c2 := ch_trans A hA _ _ l1 _ _ _ c1 sr1
    refine ch_congr A _ _ _ _ _ _ ?_ (fun _ _ => rfl) c2
    intro p a
    rw [reidx_fun A (s 1), tc p a A.unit]
    rfl
  · intro b
    have c1 := ch_post A hA _ _ _ l2 l1 _ _ _ sc1
      (ch_pre A _ _ _ _ _ _ (cm_rmul A hA 1 l1 1 l1 b) (P4a 2 l2 (boxPerm 1 1)))
    refine ch_congr A _ _ _ _ _ _ ?_ (fun _ _ => rfl) c1
    intro p a
    rw [reidx_fun A (s 1), tc p a b]

section part2
variable {R : CommRingData} (A : DgTCAData R)

lemma reidx_heq {n1 n2 k1 k2 : Nat} (h1 : n1 = n2) (h2 : k1 = k2) (x : A.Carrier n1 k1) :
    HEq (reidx h1 h2 x) x := by subst h1 h2; rfl

lemma rMap_heq {n1 n2 k : Nat} (h : n1 = n2) (x : A.Carrier n1 k) (y : A.Carrier n2 k) (hxy : HEq x y) :
    HEq (rMap A n1 k x) (rMap A n2 k y) := by subst h; rw [eq_of_heq hxy]

lemma part2 :
      (∀ (A : DgTCAData R), IsHTCA A →
        (∀ n k, 1 ≤ n → ∀ x : A.Carrier n (k + 1), A.d x = A.zero n k) →
        (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n k), A.act σ a = a) ∧
        ∃ (mul1 : A.Carrier 1 0 → A.Carrier 1 0 → A.Carrier 1 0),
          (∀ a b, rMap A 1 0 (mul1 a b) = A.mul a b) ∧
          IsCommAlg ⟨A.Carrier 1 0, A.zero 1 0, A.unit, A.add, A.neg, A.smul, mul1⟩ ∧
          (∀ n, IsBijective (iterRMap A n 0)) ∧
          (∀ m n (a b : A.Carrier 1 0),
            reidx (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl
              (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b)) =
              iterRMap A (m + n + 1) 0 (mul1 a b))) := by
  intro A hH hd
  obtain ⟨inj, sur⟩ := bij_of_d0 A hH hd
  have hA := hH.1
  have triv : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n k), A.act σ a = a :=
    fun n k hn σ a => triv_all_n A hA inj sur n hn k σ a
  have l1 : (1:Nat) ≤ 1 := le_rfl
  have l2 : (1:Nat) ≤ 1 + 1 := by norm_num
  have l3 : (1:Nat) ≤ 1 + 1 + 1 := by norm_num
  refine ⟨triv, ?_⟩
  set mul1 : A.Carrier 1 0 → A.Carrier 1 0 → A.Carrier 1 0 :=
    fun a b => Function.surjInv (sur 1 0 l1) (A.mul a b) with hmul1
  have hm : ∀ a b, rMap A 1 0 (mul1 a b) = A.mul a b := fun a b => Function.surjInv_eq (sur 1 0 l1) _
  have ucomm : ∀ c : A.Carrier 1 0, A.mul A.unit c = A.mul c A.unit := fun c => by
    rw [unit_c A hA c, triv 2 0 l2]
  have rstrict : ∀ (x c : A.Carrier 1 0), rMap A 2 0 (A.mul x c) = A.mul (rMap A 1 0 x) c := by
    intro x c
    rw [rc_swap A hA 0 x c, triv 3 0 l3]
  have i1 := inj 1 0 l1
  have i2 := inj 2 0 l2
  have rad := (cm_r A hA 1 l1).1 0
  have rsm := (cm_r A hA 1 l1).2.1 0
  refine ⟨mul1, hm, ?_, ?_, ?_⟩
  · refine ⟨ax_add_assoc hA 1 0 l1, ax_zero_add hA 1 0 l1, ax_add_zero hA 1 0 l1, ax_add_comm hA 1 0 l1,
      ax_neg_add hA 1 0 l1, ax_smul_add hA 1 0 l1, ax_add_smul hA 1 0 l1, ax_mul_smul hA 1 0 l1,
      ax_one_smul hA 1 0 l1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      apply i1; apply i2
      show rMap A 2 0 (rMap A 1 0 (mul1 (mul1 a b) c)) = rMap A 2 0 (rMap A 1 0 (mul1 a (mul1 b c)))
      rw [hm, hm, rstrict, hm]
      have e1 : rMap A 2 0 (A.mul a (mul1 b c)) = A.mul a (rMap A 1 0 (mul1 b c)) :=
        ax_assoc hA 1 1 1 0 0 0 l1 l1 l1 a (mul1 b c) A.unit
      rw [e1, hm]
      exact ax_assoc hA 1 1 1 0 0 0 l1 l1 l1 a b c
    · intro a
      apply i1
      show rMap A 1 0 (mul1 A.unit a) = rMap A 1 0 a
      rw [hm, ucomm]; rfl
    · intro a
      apply i1
      show rMap A 1 0 (mul1 a A.unit) = rMap A 1 0 a
      rw [hm]; rfl
    · intro a b
      apply i1
      show rMap A 1 0 (mul1 a b) = rMap A 1 0 (mul1 b a)
      rw [hm, hm]
      have e := ax_tcomm hA 1 1 0 0 l1 l1 a b
      have e0 : signPow R (0 * 0) = R.one := rfl
      rw [e0, ax_one_smul hA _ _ l2, triv 2 0 l2] at e
      exact e.symm
    · intro a b c
      apply i1
      show rMap A 1 0 (mul1 a (A.add b c)) = rMap A 1 0 (A.add (mul1 a b) (mul1 a c))
      rw [hm, rad, hm, hm]
      exact ax_mul_add_r hA 1 1 0 0 l1 l1 a b c
    · intro r a b
      apply i1
      show rMap A 1 0 (mul1 (A.smul r a) b) = rMap A 1 0 (A.smul r (mul1 a b))
      rw [hm, rsm, hm]
      exact ax_mul_smul_l hA 1 1 0 0 l1 l1 r a b
  · intro n
    induction n with
    | zero => exact ⟨fun x y h => h, fun y => ⟨y, rfl⟩⟩
    | succ n ih =>
      refine ⟨fun x y h => ih.1 x y (inj (n+1) 0 (by omega) h), fun y => ?_⟩
      obtain ⟨y1, rfl⟩ := sur (n+1) 0 (by omega) y
      obtain ⟨x, rfl⟩ := ih.2 y1
      exact ⟨x, rfl⟩
  · intro m n a b
    -- G(m)
    have G : ∀ m, HEq (A.mul (iterRMap A m 0 a) b) (iterRMap A (m+1) 0 (mul1 a b)) := by
      intro m
      induction m with
      | zero => exact heq_of_eq (hm a b).symm
      | succ m ih =>
        have hm1 : 1 ≤ m + 1 := by omega
        set X := iterRMap A m 0 a
        show HEq (A.mul (A.mul X A.unit) b) (rMap A (m+1+1) 0 (iterRMap A (m+1) 0 (mul1 a b)))
        have e1 := ax_assoc hA (m+1) 1 1 0 0 0 hm1 l1 l1 X A.unit b
        have e2 := ax_assoc hA (m+1) 1 1 0 0 0 hm1 l1 l1 X b A.unit
        rw [ucomm] at e1
        refine (reidx_heq A (Nat.add_assoc (m+1) 1 1) (Nat.add_assoc 0 0 0)
          (A.mul (A.mul X A.unit) b)).symm.trans ?_
        rw [e1, ← e2]
        refine (reidx_heq A (Nat.add_assoc (m+1) 1 1) (Nat.add_assoc 0 0 0)
          (A.mul (A.mul X b) A.unit)).trans ?_
        exact rMap_heq A (by omega) _ _ ih
    have F : ∀ n, HEq (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b)) (iterRMap A (m+n+1) 0 (mul1 a b)) := by
      intro n
      induction n with
      | zero => exact G m
      | succ n ih =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hn1 : 1 ≤ n + 1 := by omega
        set Y := iterRMap A n 0 b
        show HEq (A.mul (iterRMap A m 0 a) (A.mul Y A.unit)) (rMap A (m+n+1+1) 0 (iterRMap A (m+n+1) 0 (mul1 a b)))
        have e1 := ax_assoc hA (m+1) (n+1) 1 0 0 0 hm1 hn1 l1 (iterRMap A m 0 a) Y A.unit
        rw [← e1]
        refine (reidx_heq A (Nat.add_assoc (m+1) (n+1) 1) (Nat.add_assoc 0 0 0)
          (A.mul (A.mul (iterRMap A m 0 a) Y) A.unit)).trans ?_
        exact rMap_heq A (by omega) _ _ ih
    exact eq_of_heq ((reidx_heq A (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl _).trans (F n))

end part2

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

instance rcInst (R : CommRingData) : CommRing R.Carrier := rc R

section tb
variable {R : CommRingData}

@[simp] lemma R_add_eq (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] lemma R_mul_eq (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] lemma R_neg_eq (a : R.Carrier) : R.neg a = -a := rfl
@[simp] lemma R_zero_eq : R.zero = 0 := rfl
@[simp] lemma R_one_eq : R.one = 1 := rfl

lemma sp_eq (k : Nat) : signPow R k = (-1 : R.Carrier) ^ k := signPow_eq R k

lemma finSum_eq : ∀ {n : Nat} (f : Fin n → R.Carrier), finSum R f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, Fin.sum_univ_castSucc, finSum_eq]; rfl

lemma finCount_eq : ∀ {n : Nat} (p : Fin n → Bool), finCount p = ∑ i, if p i then 1 else 0
  | 0, p => by simp [finCount]
  | n + 1, p => by rw [finCount, Fin.sum_univ_castSucc, finCount_eq]

abbrev TB (R : CommRingData) := tensorBHTCA R

lemma tb_ext {n k : Nat} (x y : (TB R).Carrier n k) (h : ∀ w, x.1 w = y.1 w) : x = y :=
  Subtype.ext (funext h)

lemma tb_zero (n k : Nat) (w : Fin n → Fin 3) : ((TB R).zero n k).1 w = 0 := rfl
lemma tb_add {n k : Nat} (a b : (TB R).Carrier n k) (w : Fin n → Fin 3) :
    ((TB R).add a b).1 w = a.1 w + b.1 w := rfl
lemma tb_neg {n k : Nat} (a : (TB R).Carrier n k) (w : Fin n → Fin 3) :
    ((TB R).neg a).1 w = - a.1 w := rfl
lemma tb_smul {n k : Nat} (r : R.Carrier) (a : (TB R).Carrier n k) (w : Fin n → Fin 3) :
    ((TB R).smul r a).1 w = r * a.1 w := rfl
lemma tb_d {n k : Nat} (a : (TB R).Carrier n (k+1)) (w : Fin n → Fin 3) :
    ((TB R).d a).1 w = if wordDeg w = k then ∑ i, (if w i = ⟨1, by decide⟩ then
      (-1 : R.Carrier) ^ (wordDegBefore w i) * a.1 (wordSet w i ⟨2, by decide⟩) else 0) else 0 := by
  show (if wordDeg w = k then finSum R _ else R.zero) = _
  rw [finSum_eq]; simp only [sp_eq]; rfl
lemma tb_act {n k : Nat} (σ : Perm n) (a : (TB R).Carrier n k) (w : Fin n → Fin 3) :
    ((TB R).act σ a).1 w = if wordDeg w = k then
      (-1 : R.Carrier) ^ (koszulParity σ (fun i => w (σ.toFun i))) * a.1 (fun i => w (σ.toFun i)) else 0 := by
  show (if wordDeg w = k then R.mul _ _ else R.zero) = _
  simp only [sp_eq]; rfl
lemma tb_mul {m n p q : Nat} (a : (TB R).Carrier m p) (b : (TB R).Carrier n q) (w : Fin (m+n) → Fin 3) :
    ((TB R).mul a b).1 w = if wordDeg w = p + q then a.1 (wordLeft w) * b.1 (wordRight w) else 0 := rfl

lemma tb_supp {n k : Nat} (a : (TB R).Carrier n k) (w : Fin n → Fin 3) (h : wordDeg w ≠ k) : a.1 w = 0 :=
  a.2 w h

end tb
end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section words

def ind (c : Prop) [Decidable c] : ZMod 2 := if c then 1 else 0

lemma pow_eq_of_zmod {R : CommRingData} {a b : ℕ} (h : (a : ZMod 2) = b) :
    (-1 : R.Carrier) ^ a = (-1) ^ b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

lemma cast_ite_nat (c : Prop) [Decidable c] : (((if c then 1 else 0 : ℕ)) : ZMod 2) = ind c := by
  unfold ind; split_ifs <;> simp

lemma wordDeg_eq {n : Nat} (w : Fin n → Fin 3) :
    wordDeg w = ∑ i, if w i = ⟨2, by decide⟩ then 1 else 0 := by
  unfold wordDeg; rw [finCount_eq]; simp

lemma wordDegBefore_eq {n : Nat} (w : Fin n → Fin 3) (j : Fin n) :
    wordDegBefore w j = ∑ i, if (i.1 < j.1 ∧ w i = ⟨2, by decide⟩) then 1 else 0 := by
  unfold wordDegBefore; rw [finCount_eq]; simp

lemma wordDeg_z {n : Nat} (w : Fin n → Fin 3) :
    (wordDeg w : ZMod 2) = ∑ i, ind (w i = ⟨2, by decide⟩) := by
  rw [wordDeg_eq]; push_cast [cast_ite_nat]; rfl

lemma wordDegBefore_z {n : Nat} (w : Fin n → Fin 3) (j : Fin n) :
    (wordDegBefore w j : ZMod 2) = ∑ i, ind (i.1 < j.1 ∧ w i = ⟨2, by decide⟩) := by
  rw [wordDegBefore_eq]; push_cast [cast_ite_nat]; rfl

lemma mod2_cast (c : ℕ) : ((if c % 2 = 1 then 1 else 0 : ℕ) : ZMod 2) = (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> simp

def kpz {n : Nat} (σ : Perm n) (v : Fin n → Fin 3) : ZMod 2 :=
  ∑ i, ∑ j, ind (i.1 < j.1 ∧ v i = ⟨2, by decide⟩ ∧ v j = ⟨2, by decide⟩ ∧ (σ.toFun j).1 < (σ.toFun i).1)

lemma mod2_z (c : ℕ) : (if c % 2 = 1 then (1 : ZMod 2) else 0) = (c : ZMod 2) := by
  have := mod2_cast c
  push_cast at this
  exact this

lemma kp_z {n : Nat} (σ : Perm n) (v : Fin n → Fin 3) : (koszulParity σ v : ZMod 2) = kpz σ v := by
  unfold koszulParity kpz
  rw [finCount_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq, mod2_z]
  rw [finCount_eq]
  simp only [decide_eq_true_eq]
  push_cast [cast_ite_nat]
  rfl

lemma deg_perm {n : Nat} (σ : Perm n) (w : Fin n → Fin 3) :
    wordDeg (fun i => w (σ.toFun i)) = wordDeg w := by
  rw [wordDeg_eq, wordDeg_eq]
  exact Equiv.sum_comp (toE σ) (fun i => if w i = ⟨2, by decide⟩ then 1 else 0)

lemma deg_split {m n : Nat} (w : Fin (m + n) → Fin 3) :
    wordDeg w = wordDeg (wordLeft w) + wordDeg (wordRight w) := by
  rw [wordDeg_eq, wordDeg_eq, wordDeg_eq, Fin.sum_univ_add]
  rfl

lemma deg_set {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (v : Fin 3) :
    wordDeg (wordSet w i v) + (if w i = ⟨2, by decide⟩ then 1 else 0) =
      wordDeg w + (if v = ⟨2, by decide⟩ then 1 else 0) := by
  rw [wordDeg_eq, wordDeg_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, (if wordSet w i v x = ⟨2, by decide⟩ then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, (if w x = ⟨2, by decide⟩ then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have : x ≠ i := Finset.ne_of_mem_erase hx
    simp [wordSet, this]
  rw [this]
  simp only [wordSet, if_true]
  omega

lemma deg_set_e2 {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (h : w i = ⟨1, by decide⟩) :
    wordDeg (wordSet w i ⟨2, by decide⟩) = wordDeg w + 1 := by
  have := deg_set w i ⟨2, by decide⟩
  rw [h] at this
  simpa using this

lemma deg_set_2e {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (h : w i = ⟨2, by decide⟩) :
    wordDeg (wordSet w i ⟨1, by decide⟩) + 1 = wordDeg w := by
  have := deg_set w i ⟨1, by decide⟩
  rw [h] at this
  simpa using this

lemma deg_snoc {n : Nat} (v : Fin n → Fin 3) : wordDeg (wordSnoc v ⟨0, by decide⟩) = wordDeg v := by
  rw [wordDeg_eq, wordDeg_eq, Fin.sum_univ_castSucc]
  simp [wordSnoc]

end words

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section kp

lemma ind_and (a b : Prop) [Decidable a] [Decidable b] : ind (a ∧ b) = ind a * ind b := by
  unfold ind; split_ifs <;> simp_all

lemma kpz_comp {n : Nat} (σ τ : Perm n) (v : Fin n → Fin 3) :
    kpz (permComp σ τ) (fun i => v (τ.toFun i)) = kpz σ v + kpz τ (fun i => v (τ.toFun i)) := by
  unfold kpz
  have hre : ∑ a, ∑ b, ind (a.1 < b.1 ∧ v a = ⟨2, by decide⟩ ∧ v b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun a).1)
      = ∑ i, ∑ j, ind ((τ.toFun i).1 < (τ.toFun j).1 ∧ v (τ.toFun i) = ⟨2, by decide⟩ ∧
          v (τ.toFun j) = ⟨2, by decide⟩ ∧ (σ.toFun (τ.toFun j)).1 < (σ.toFun (τ.toFun i)).1) := by
    rw [← Equiv.sum_comp (toE τ)]
    apply Finset.sum_congr rfl; intro i _
    rw [← Equiv.sum_comp (toE τ)]
    rfl
  rw [hre]
  have hsplit : ∀ i j : Fin n, ind ((τ.toFun i).1 < (τ.toFun j).1 ∧ v (τ.toFun i) = ⟨2, by decide⟩ ∧
          v (τ.toFun j) = ⟨2, by decide⟩ ∧ (σ.toFun (τ.toFun j)).1 < (σ.toFun (τ.toFun i)).1) =
      ind (i.1 < j.1 ∧ (τ.toFun i).1 < (τ.toFun j).1 ∧ v (τ.toFun i) = ⟨2, by decide⟩ ∧
          v (τ.toFun j) = ⟨2, by decide⟩ ∧ (σ.toFun (τ.toFun j)).1 < (σ.toFun (τ.toFun i)).1) +
      ind (j.1 < i.1 ∧ (τ.toFun i).1 < (τ.toFun j).1 ∧ v (τ.toFun i) = ⟨2, by decide⟩ ∧
          v (τ.toFun j) = ⟨2, by decide⟩ ∧ (σ.toFun (τ.toFun j)).1 < (σ.toFun (τ.toFun i)).1) := by
    intro i j
    unfold ind
    by_cases hij : i = j
    · subst hij; simp
    · have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      split_ifs <;> first | rfl | (exfalso; omega) | simp
  simp only [hsplit, Finset.sum_add_distrib]
  conv_rhs => enter [1, 2]; rw [Finset.sum_comm]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp only [permComp]
  by_cases hij : i = j
  · subst hij; simp [ind]
  have h1 : (τ.toFun i).1 ≠ (τ.toFun j).1 := by
    intro h; apply hij; have := congrArg τ.invFun (Fin.ext h); rwa [τ.left_inv, τ.left_inv] at this
  have h2 : (σ.toFun (τ.toFun i)).1 ≠ (σ.toFun (τ.toFun j)).1 := by
    intro h; apply h1; have := congrArg σ.invFun (Fin.ext h); rw [σ.left_inv, σ.left_inv] at this
    rw [this]
  by_cases hi : v (τ.toFun i) = ⟨2, by decide⟩
  · by_cases hj : v (τ.toFun j) = ⟨2, by decide⟩
    · simp only [hi, hj, true_and, and_true]
      unfold ind
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    · simp only [ind, hj, and_false, false_and, if_false, add_zero]
  · simp only [ind, hi, and_false, false_and, if_false, add_zero]

lemma ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; simp only [h]

lemma add_zero_of {a b c : ZMod 2} (hb : b = 0) (ha : a = c) : a + b = c := by rw [hb, add_zero, ha]
lemma zero_add_of {a b c : ZMod 2} (ha : a = 0) (hb : b = c) : a + b = c := by rw [ha, zero_add, hb]

lemma psum_l {m n : Nat} (σ : Perm m) (τ : Perm n) (i : Fin m) :
    (permSum σ τ).toFun (Fin.castAdd n i) = Fin.castAdd n (σ.toFun i) := by
  apply Fin.ext; simp [permSum]

lemma psum_r {m n : Nat} (σ : Perm m) (τ : Perm n) (j : Fin n) :
    (permSum σ τ).toFun (Fin.natAdd m j) = Fin.natAdd m (τ.toFun j) := by
  apply Fin.ext; simp [permSum]

lemma box_l {m n : Nat} (i : Fin m) : ((boxPerm m n).toFun (Fin.castAdd n i)).1 = n + i.1 := by
  simp [boxPerm]

lemma box_r {m n : Nat} (j : Fin n) : ((boxPerm m n).toFun (Fin.natAdd m j)).1 = j.1 := by
  simp [boxPerm]

lemma kpz_sum {m n : Nat} (σ : Perm m) (τ : Perm n) (v : Fin (m + n) → Fin 3) :
    kpz (permSum σ τ) v = kpz σ (fun i => v (Fin.castAdd n i)) + kpz τ (fun j => v (Fin.natAdd m j)) := by
  unfold kpz
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_add]
    refine add_zero_of (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [psum_l, psum_r, ind, Fin.val_castAdd, Fin.val_natAdd]
      have := (σ.toFun i).2
      rw [if_neg]; omega
    · simp only [psum_l, Fin.val_castAdd]
  · apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_add]
    refine zero_add_of (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [ind, Fin.val_castAdd, Fin.val_natAdd]
      have := j.2
      rw [if_neg]; omega
    · simp only [psum_r, Fin.val_natAdd, add_lt_add_iff_left]

lemma kpz_box {m n : Nat} (v : Fin (m + n) → Fin 3) :
    kpz (boxPerm m n) v = (∑ i : Fin m, ind (v (Fin.castAdd n i) = ⟨2, by decide⟩)) *
      (∑ j : Fin n, ind (v (Fin.natAdd m j) = ⟨2, by decide⟩)) := by
  unfold kpz
  rw [Fin.sum_univ_add, Finset.sum_mul_sum]
  refine add_zero_of (Finset.sum_eq_zero fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.sum_univ_add]
    refine zero_add_of (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_eq_zero fun j _ => ?_)
    · simp only [ind, Fin.val_castAdd, Fin.val_natAdd]
      have := j.2
      rw [if_neg]; omega
    · simp only [ind, Fin.val_natAdd, box_r]
      rw [if_neg]; omega
  · rw [Fin.sum_univ_add]
    refine zero_add_of (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [ind, Fin.val_castAdd, box_l]
      rw [if_neg]; omega
    · simp only [Fin.val_castAdd, Fin.val_natAdd, box_l, box_r]
      have := i.2
      have := j.2
      rw [← ind_and]
      apply ind_congr
      constructor
      · rintro ⟨_, h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2, by omega⟩

end kp

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section tbax
variable {R : CommRingData}

def sgz (z : ZMod 2) : R.Carrier := (-1 : R.Carrier) ^ z.val

lemma pow_sgz (k : ℕ) : (-1 : R.Carrier) ^ k = sgz (R := R) (k : ZMod 2) := by
  unfold sgz; rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

lemma sgz_add (a b : ZMod 2) : sgz (R := R) (a + b) = sgz a * sgz b := by
  unfold sgz; rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sgz_sq (a : ZMod 2) : sgz (R := R) a * sgz a = 1 := by
  rw [← sgz_add]; unfold sgz
  have : a + a = 0 := by fin_cases a <;> decide
  rw [this]; simp

lemma sgz_zero : sgz (R := R) 0 = 1 := by simp [sgz]

lemma kp_sgz {n : Nat} (σ : Perm n) (v : Fin n → Fin 3) :
    (-1 : R.Carrier) ^ (koszulParity σ v) = sgz (kpz σ v) := by
  rw [pow_sgz, kp_z]

lemma tb_reidx {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) (x : (TB R).Carrier n1 k1)
    (w : Fin n2 → Fin 3) : (reidx hn hk x).1 w = x.1 (fun i => w (Fin.cast hn i)) := by
  subst hn hk; rfl

lemma deg_cast {n1 n2 : Nat} (hn : n1 = n2) (w : Fin n2 → Fin 3) :
    wordDeg (fun i => w (Fin.cast hn i)) = wordDeg w := by
  rw [wordDeg_eq, wordDeg_eq]
  exact Equiv.sum_comp (finCongr hn) (fun i => if w i = ⟨2, by decide⟩ then 1 else 0)

-- module axioms
lemma ta1 : ∀ n k, 1 ≤ n → ∀ a b c : (TB R).Carrier n k,
    (TB R).add ((TB R).add a b) c = (TB R).add a ((TB R).add b c) := by
  intro n k _ a b c; apply tb_ext; intro w; simp only [tb_add]; ring
lemma ta2 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n k, (TB R).add ((TB R).zero n k) a = a := by
  intro n k _ a; apply tb_ext; intro w; simp only [tb_add, tb_zero]; ring
lemma ta3 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n k, (TB R).add a ((TB R).zero n k) = a := by
  intro n k _ a; apply tb_ext; intro w; simp only [tb_add, tb_zero]; ring
lemma ta4 : ∀ n k, 1 ≤ n → ∀ a b : (TB R).Carrier n k, (TB R).add a b = (TB R).add b a := by
  intro n k _ a b; apply tb_ext; intro w; simp only [tb_add]; ring
lemma ta5 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n k, (TB R).add ((TB R).neg a) a = (TB R).zero n k := by
  intro n k _ a; apply tb_ext; intro w; simp only [tb_add, tb_neg, tb_zero]; ring
lemma ta6 : ∀ n k, 1 ≤ n → ∀ r (a b : (TB R).Carrier n k),
    (TB R).smul r ((TB R).add a b) = (TB R).add ((TB R).smul r a) ((TB R).smul r b) := by
  intro n k _ r a b; apply tb_ext; intro w; simp only [tb_add, tb_smul]; ring
lemma ta7 : ∀ n k, 1 ≤ n → ∀ r s (a : (TB R).Carrier n k),
    (TB R).smul (R.add r s) a = (TB R).add ((TB R).smul r a) ((TB R).smul s a) := by
  intro n k _ r s a; apply tb_ext; intro w; simp only [tb_add, tb_smul, R_add_eq]; ring
lemma ta8 : ∀ n k, 1 ≤ n → ∀ r s (a : (TB R).Carrier n k),
    (TB R).smul (R.mul r s) a = (TB R).smul r ((TB R).smul s a) := by
  intro n k _ r s a; apply tb_ext; intro w; simp only [tb_smul, R_mul_eq]; ring
lemma ta9 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n k, (TB R).smul R.one a = a := by
  intro n k _ a; apply tb_ext; intro w; simp only [tb_smul, R_one_eq]; ring

lemma ta10 : ∀ n k, 1 ≤ n → ∀ a b : (TB R).Carrier n (k + 1),
    (TB R).d ((TB R).add a b) = (TB R).add ((TB R).d a) ((TB R).d b) := by
  intro n k _ a b; apply tb_ext; intro w
  simp only [tb_d, tb_add]
  split_ifs
  · rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  · ring
lemma ta11 : ∀ n k, 1 ≤ n → ∀ r (a : (TB R).Carrier n (k + 1)),
    (TB R).d ((TB R).smul r a) = (TB R).smul r ((TB R).d a) := by
  intro n k _ r a; apply tb_ext; intro w
  simp only [tb_d, tb_smul]
  split_ifs
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  · ring

lemma ta13 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n k, (TB R).act (permId n) a = a := by
  intro n k _ a; apply tb_ext; intro w
  rw [tb_act, kp_sgz]
  have : kpz (permId n) (fun i => w ((permId n).toFun i)) = 0 := by
    unfold kpz
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    unfold ind; rw [if_neg]; simp only [permId]; omega
  rw [this, sgz_zero, one_mul]
  split_ifs with h
  · rfl
  · exact (tb_supp a w h).symm

lemma ta14 : ∀ n k, 1 ≤ n → ∀ (σ τ : Perm n) (a : (TB R).Carrier n k),
    (TB R).act (permComp σ τ) a = (TB R).act σ ((TB R).act τ a) := by
  intro n k _ σ τ a; apply tb_ext; intro w
  simp only [tb_act, kp_sgz, deg_perm]
  have hk := kpz_comp σ τ (fun i => w (σ.toFun i))
  have e : (fun i => w ((permComp σ τ).toFun i)) = (fun i => w (σ.toFun (τ.toFun i))) := rfl
  rw [e, hk, sgz_add]
  split_ifs <;> ring

lemma ta15 : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a b : (TB R).Carrier n k),
    (TB R).act σ ((TB R).add a b) = (TB R).add ((TB R).act σ a) ((TB R).act σ b) := by
  intro n k _ σ a b; apply tb_ext; intro w
  simp only [tb_act, tb_add]; split_ifs <;> ring
lemma ta16 : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) r (a : (TB R).Carrier n k),
    (TB R).act σ ((TB R).smul r a) = (TB R).smul r ((TB R).act σ a) := by
  intro n k _ σ r a; apply tb_ext; intro w
  simp only [tb_act, tb_smul]; split_ifs <;> ring

lemma ta18 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a1 a2 : (TB R).Carrier m p) (b : (TB R).Carrier n q),
    (TB R).mul ((TB R).add a1 a2) b = (TB R).add ((TB R).mul a1 b) ((TB R).mul a2 b) := by
  intro m n p q _ _ a1 a2 b; apply tb_ext; intro w; simp only [tb_mul, tb_add]; split_ifs <;> ring
lemma ta19 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ r (a : (TB R).Carrier m p) (b : (TB R).Carrier n q),
    (TB R).mul ((TB R).smul r a) b = (TB R).smul r ((TB R).mul a b) := by
  intro m n p q _ _ r a b; apply tb_ext; intro w; simp only [tb_mul, tb_smul]; split_ifs <;> ring
lemma ta20 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : (TB R).Carrier m p) (b1 b2 : (TB R).Carrier n q),
    (TB R).mul a ((TB R).add b1 b2) = (TB R).add ((TB R).mul a b1) ((TB R).mul a b2) := by
  intro m n p q _ _ a b1 b2; apply tb_ext; intro w; simp only [tb_mul, tb_add]; split_ifs <;> ring
lemma ta21 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ r (a : (TB R).Carrier m p) (b : (TB R).Carrier n q),
    (TB R).mul a ((TB R).smul r b) = (TB R).smul r ((TB R).mul a b) := by
  intro m n p q _ _ r a b; apply tb_ext; intro w; simp only [tb_mul, tb_smul]; split_ifs <;> ring

end tbax

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section tbax2
variable {R : CommRingData}

lemma ta25 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (σ : Perm m) (τ : Perm n) (a : (TB R).Carrier m p)
    (b : (TB R).Carrier n q),
    (TB R).mul ((TB R).act σ a) ((TB R).act τ b) = (TB R).act (permSum σ τ) ((TB R).mul a b) := by
  intro m n p q _ _ σ τ a b; apply tb_ext; intro w
  simp only [tb_mul, tb_act, kp_sgz]
  have hL : wordLeft (fun i => w ((permSum σ τ).toFun i)) = fun i => wordLeft w (σ.toFun i) := by
    funext i
    show w ((permSum σ τ).toFun (Fin.castAdd n i)) = w (Fin.castAdd n (σ.toFun i))
    rw [psum_l]
  have hR : wordRight (fun i => w ((permSum σ τ).toFun i)) = fun j => wordRight w (τ.toFun j) := by
    funext j
    show w ((permSum σ τ).toFun (Fin.natAdd m j)) = w (Fin.natAdd m (τ.toFun j))
    rw [psum_r]
  have hk : kpz (permSum σ τ) (fun i => w ((permSum σ τ).toFun i)) =
      kpz σ (fun i => wordLeft w (σ.toFun i)) + kpz τ (fun j => wordRight w (τ.toFun j)) := by
    rw [kpz_sum, ← hL, ← hR]; rfl
  rw [hk, sgz_add, deg_perm, hL, hR]
  by_cases h1 : wordDeg w = p + q
  · simp only [h1, if_true]
    by_cases h2 : wordDeg (wordLeft w) = p
    · by_cases h3 : wordDeg (wordRight w) = q
      · simp only [h2, h3, if_true]; ring
      · rw [tb_supp b (fun j => wordRight w (τ.toFun j)) (by rw [deg_perm]; exact h3)]
        simp only [h3, if_false]; ring
    · rw [tb_supp a (fun i => wordLeft w (σ.toFun i)) (by rw [deg_perm]; exact h2)]
      simp only [h2, if_false]; ring
  · simp only [h1, if_false]

lemma ta26 : ∀ m n l p q r, 1 ≤ m → 1 ≤ n → 1 ≤ l →
    ∀ (a : (TB R).Carrier m p) (b : (TB R).Carrier n q) (c : (TB R).Carrier l r),
    reidx (Nat.add_assoc m n l) (Nat.add_assoc p q r) ((TB R).mul ((TB R).mul a b) c) =
      (TB R).mul a ((TB R).mul b c) := by
  intro m n l p q r _ _ _ a b c; apply tb_ext; intro w
  rw [tb_reidx]; simp only [tb_mul]
  set w' := fun i => w (Fin.cast (Nat.add_assoc m n l) i) with hw'
  have e1 : wordLeft (wordLeft w') = wordLeft w := rfl
  have e2 : wordRight (wordLeft w') = wordLeft (wordRight w) := rfl
  have e3 : wordRight w' = wordRight (wordRight w) := by
    funext j; apply congrArg w; apply Fin.ext; simp; omega
  have d0 : wordDeg w' = wordDeg w := deg_cast _ w
  have d1 := deg_split (wordLeft w')
  have d2 := deg_split w'
  have d3 := deg_split w
  have d4 := deg_split (wordRight w)
  rw [e1, e2] at d1
  rw [e3] at d2 ⊢
  rw [e1, e2]
  by_cases ha : a.1 (wordLeft w) = 0
  · simp [ha]
  by_cases hb : b.1 (wordLeft (wordRight w)) = 0
  · simp [hb]
  by_cases hc : c.1 (wordRight (wordRight w)) = 0
  · simp [hc]
  have da : wordDeg (wordLeft w) = p := by by_contra h; exact ha (tb_supp a _ h)
  have db : wordDeg (wordLeft (wordRight w)) = q := by by_contra h; exact hb (tb_supp b _ h)
  have dc : wordDeg (wordRight (wordRight w)) = r := by by_contra h; exact hc (tb_supp c _ h)
  have c1 : wordDeg w' = p + q + r := by omega
  have c2 : wordDeg (wordLeft w') = p + q := by omega
  have c3 : wordDeg w = p + (q + r) := by omega
  have c4 : wordDeg (wordRight w) = q + r := by omega
  simp only [c1, c2, c3, c4, if_true]; ring

lemma ta27 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : (TB R).Carrier m p) (b : (TB R).Carrier n q),
    reidx (Nat.add_comm n m) (Nat.add_comm q p) ((TB R).mul b a) =
      (TB R).smul (signPow R (p * q)) ((TB R).act (boxPerm m n) ((TB R).mul a b)) := by
  intro m n p q _ _ a b; apply tb_ext; intro w
  rw [tb_reidx, tb_smul, tb_act, kp_sgz]; simp only [tb_mul]
  set w' := fun i => w (Fin.cast (Nat.add_comm n m) i) with hw'
  set v := fun i => w ((boxPerm m n).toFun i) with hv
  have e1 : wordLeft w' = wordRight v := by
    funext j; apply congrArg w; apply Fin.ext
    show j.1 = ((boxPerm m n).toFun (Fin.natAdd m j)).1
    rw [box_r]
  have e2 : wordRight w' = wordLeft v := by
    funext i; apply congrArg w; apply Fin.ext
    show n + i.1 = ((boxPerm m n).toFun (Fin.castAdd n i)).1
    rw [box_l]
  have hk : kpz (boxPerm m n) v = (wordDeg (wordLeft v) : ZMod 2) * (wordDeg (wordRight v) : ZMod 2) := by
    rw [kpz_box, wordDeg_z, wordDeg_z]; rfl
  rw [e1, e2, hk, sp_eq, pow_sgz]
  have d0 : wordDeg w' = wordDeg w := deg_cast _ w
  have d1 : wordDeg v = wordDeg w := deg_perm _ w
  have d2 := deg_split v
  rw [d0, d1]
  by_cases ha : a.1 (wordLeft v) = 0
  · simp [ha]
  by_cases hb : b.1 (wordRight v) = 0
  · simp [hb]
  have da : wordDeg (wordLeft v) = p := by by_contra h; exact ha (tb_supp a _ h)
  have db : wordDeg (wordRight v) = q := by by_contra h; exact hb (tb_supp b _ h)
  have c1 : wordDeg w = q + p := by omega
  have c2 : wordDeg w = p + q := by omega
  simp only [c1, c2, da, db, if_true]
  simp only [show q + p = p + q from Nat.add_comm q p, if_true]
  push_cast
  rw [← mul_assoc, sgz_sq]; ring

end tbax2

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section wl

lemma wset_self {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (v : Fin 3) : wordSet w i v i = v := by
  simp [wordSet]

lemma wset_ne {n : Nat} (w : Fin n → Fin 3) (i j : Fin n) (v : Fin 3) (h : j ≠ i) : wordSet w i v j = w j := by
  simp [wordSet, h]

lemma wset_comm {n : Nat} (w : Fin n → Fin 3) (i j : Fin n) (v : Fin 3) (h : i ≠ j) :
    wordSet (wordSet w i v) j v = wordSet (wordSet w j v) i v := by
  funext x; unfold wordSet; split_ifs <;> simp_all

lemma bef_set {n : Nat} (w : Fin n → Fin 3) (i j : Fin n) (hi : w i ≠ ⟨2, by decide⟩) (hij : i ≠ j) :
    wordDegBefore (wordSet w i ⟨2, by decide⟩) j = wordDegBefore w j + (if i.1 < j.1 then 1 else 0) := by
  rw [wordDegBefore_eq, wordDegBefore_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, (if x.1 < j.1 ∧ wordSet w i ⟨2, by decide⟩ x = ⟨2, by decide⟩ then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, (if x.1 < j.1 ∧ w x = ⟨2, by decide⟩ then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have : x ≠ i := Finset.ne_of_mem_erase hx
    simp [wordSet, this]
  rw [this, wset_self]
  simp only [hi, and_false, if_false, and_true]
  omega

lemma wl_setL {m n : Nat} (w : Fin (m + n) → Fin 3) (i : Fin m) (v : Fin 3) :
    wordLeft (wordSet w (Fin.castAdd n i) v) = wordSet (wordLeft w) i v := by
  funext x; simp [wordLeft, wordSet, Fin.ext_iff]

lemma wr_setL {m n : Nat} (w : Fin (m + n) → Fin 3) (i : Fin m) (v : Fin 3) :
    wordRight (wordSet w (Fin.castAdd n i) v) = wordRight w := by
  funext x; simp only [wordRight, wordSet, Fin.ext_iff, Fin.val_castAdd]
  rw [if_neg]; have := i.2; omega

lemma wl_setR {m n : Nat} (w : Fin (m + n) → Fin 3) (j : Fin n) (v : Fin 3) :
    wordLeft (wordSet w (Fin.natAdd m j) v) = wordLeft w := by
  funext x; simp only [wordLeft, wordSet, Fin.ext_iff, Fin.val_natAdd]
  rw [if_neg]; have := x.2; omega

lemma wr_setR {m n : Nat} (w : Fin (m + n) → Fin 3) (j : Fin n) (v : Fin 3) :
    wordRight (wordSet w (Fin.natAdd m j) v) = wordSet (wordRight w) j v := by
  funext x; simp [wordRight, wordSet, Fin.ext_iff]

lemma bef_L {m n : Nat} (w : Fin (m + n) → Fin 3) (i : Fin m) :
    wordDegBefore w (Fin.castAdd n i) = wordDegBefore (wordLeft w) i := by
  rw [wordDegBefore_eq, wordDegBefore_eq, Fin.sum_univ_add]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin n => if (Fin.natAdd m j).1 < (Fin.castAdd n i).1 ∧ _ then 1 else 0)]
  · simp only [add_zero, Fin.val_castAdd]; rfl
  · intro j _; rw [if_neg]; simp only [Fin.val_castAdd, Fin.val_natAdd]; have := i.2; omega

lemma bef_R {m n : Nat} (w : Fin (m + n) → Fin 3) (j : Fin n) :
    wordDegBefore w (Fin.natAdd m j) = wordDeg (wordLeft w) + wordDegBefore (wordRight w) j := by
  rw [wordDegBefore_eq, wordDegBefore_eq, wordDeg_eq, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    have := i.2
    simp only [show i.1 < m + j.1 from by omega, true_and]; rfl
  · apply Finset.sum_congr rfl; intro i _
    simp only [Fin.val_natAdd, add_lt_add_iff_left]; rfl

end wl

section dd
variable {R : CommRingData}

lemma dd_core {n k : Nat} (g : (Fin n → Fin 3) → R.Carrier) (w : Fin n → Fin 3) (hw : wordDeg w = k) :
    (∑ i, if w i = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ wordDegBefore w i *
      (if wordDeg (wordSet w i ⟨2, by decide⟩) = k + 1 then
        ∑ j, (if wordSet w i ⟨2, by decide⟩ j = ⟨1, by decide⟩ then
          (-1 : R.Carrier) ^ wordDegBefore (wordSet w i ⟨2, by decide⟩) j *
            g (wordSet (wordSet w i ⟨2, by decide⟩) j ⟨2, by decide⟩) else 0) else 0) else 0) = 0 := by
  set F : Fin n × Fin n → R.Carrier := fun x =>
    if w x.1 = ⟨1, by decide⟩ ∧ wordSet w x.1 ⟨2, by decide⟩ x.2 = ⟨1, by decide⟩ then
      (-1 : R.Carrier) ^ wordDegBefore w x.1 * ((-1 : R.Carrier) ^ wordDegBefore (wordSet w x.1 ⟨2, by decide⟩) x.2 *
        g (wordSet (wordSet w x.1 ⟨2, by decide⟩) x.2 ⟨2, by decide⟩)) else 0 with hF
  have e1 : (∑ i, if w i = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ wordDegBefore w i *
      (if wordDeg (wordSet w i ⟨2, by decide⟩) = k + 1 then
        ∑ j, (if wordSet w i ⟨2, by decide⟩ j = ⟨1, by decide⟩ then
          (-1 : R.Carrier) ^ wordDegBefore (wordSet w i ⟨2, by decide⟩) j *
            g (wordSet (wordSet w i ⟨2, by decide⟩) j ⟨2, by decide⟩) else 0) else 0) else 0) =
      ∑ x ∈ Finset.univ ×ˢ Finset.univ, F x := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : w i = ⟨1, by decide⟩
    · rw [if_pos hi, if_pos (by rw [deg_set_e2 w i hi, hw]), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [hF, hi, true_and]
      split_ifs <;> ring
    · rw [if_neg hi]
      symm; apply Finset.sum_eq_zero; intro j _
      simp only [hF, hi, false_and, if_false]
  rw [e1]
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ (fun x _ => by simp) (fun x _ => rfl)
  · intro ⟨i, j⟩ _
    simp only [hF]
    by_cases hij : i = j
    · subst hij; simp [wset_self]
    by_cases hi : w i = ⟨1, by decide⟩
    · by_cases hj : w j = ⟨1, by decide⟩
      · have hji : j ≠ i := fun h => hij h.symm
        rw [wset_ne w i j _ hji, wset_ne w j i _ hij, if_pos ⟨hi, hj⟩, if_pos ⟨hj, hi⟩,
          wset_comm w i j _ hij,
          bef_set w i j (by rw [hi]; decide) hij, bef_set w j i (by rw [hj]; decide) hji]
        have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne this with h | h
        · rw [if_pos h, if_neg (by omega)]; ring
        · rw [if_neg (by omega), if_pos h]; ring
      · have hji : j ≠ i := fun h => hij h.symm
        rw [wset_ne w i j _ hji]
        simp only [hj, and_false, false_and, if_false, add_zero]
    · simp only [hi, false_and, and_false, if_false, zero_add]
      have hji : j ≠ i := fun h => hij h.symm
      rw [wset_ne w j i _ hij]
      simp only [hi, and_false, if_false]
  · intro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, -⟩ := heq
    subst h1
    apply hne
    simp only [hF, wset_self]
    rw [if_neg]; rintro ⟨-, h⟩; exact absurd h (by decide)

end dd

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section dact
variable {R : CommRingData}

lemma ta12 : ∀ n k, 1 ≤ n → ∀ a : (TB R).Carrier n (k + 2), (TB R).d ((TB R).d a) = (TB R).zero n k := by
  intro n k _ a; apply tb_ext; intro w
  rw [tb_d, tb_zero]; simp only [tb_d]
  split_ifs with h
  · exact dd_core a.1 w h
  · rfl

lemma inj_perm {n : Nat} (σ : Perm n) (i j : Fin n) (h : σ.toFun i = σ.toFun j) : i = j := by
  have := congrArg σ.invFun h; rwa [σ.left_inv, σ.left_inv] at this

lemma kpt_pt {n : Nat} (σ : Perm n) (v : Fin n → Fin 3) (j : Fin n) (hvj : v j = ⟨1, by decide⟩) :
    ∀ a b : Fin n, ind (a.1 < b.1 ∧ wordSet v j ⟨2, by decide⟩ a = ⟨2, by decide⟩ ∧
        wordSet v j ⟨2, by decide⟩ b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun a).1) =
      ind (a.1 < b.1 ∧ v a = ⟨2, by decide⟩ ∧ v b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun a).1) +
      ind (a = j ∧ j.1 < b.1 ∧ v b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun j).1) +
      ind (b = j ∧ a.1 < j.1 ∧ v a = ⟨2, by decide⟩ ∧ (σ.toFun j).1 < (σ.toFun a).1) := by
  intro a b
  unfold ind wordSet
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · simp only [hb, if_true, if_false, true_and, hvj, false_and, and_false]
      split_ifs <;> simp_all
  · by_cases hb : b = j
    · subst hb
      simp only [ha, if_true, if_false, true_and, hvj, false_and, and_false]
      split_ifs <;> simp_all
    · simp only [hb, ha, if_false, false_and, add_zero]

lemma kpz_set {n : Nat} (σ : Perm n) (w : Fin n → Fin 3) (j : Fin n) (hj : w (σ.toFun j) = ⟨1, by decide⟩) :
    (wordDegBefore w (σ.toFun j) : ZMod 2) + kpz σ (wordSet (fun i => w (σ.toFun i)) j ⟨2, by decide⟩) =
      kpz σ (fun i => w (σ.toFun i)) + wordDegBefore (fun i => w (σ.toFun i)) j := by
  set v := fun i => w (σ.toFun i) with hv
  have hvj : v j = ⟨1, by decide⟩ := hj
  have h1 : (wordDegBefore w (σ.toFun j) : ZMod 2) =
      ∑ i, ind ((σ.toFun i).1 < (σ.toFun j).1 ∧ v i = ⟨2, by decide⟩) := by
    rw [wordDegBefore_z, ← Equiv.sum_comp (toE σ)]; rfl
  have h3 : (wordDegBefore v j : ZMod 2) = ∑ i, ind (i.1 < j.1 ∧ v i = ⟨2, by decide⟩) := wordDegBefore_z v j
  have hpt := kpt_pt σ v j hvj
  have h2 : kpz σ (wordSet v j ⟨2, by decide⟩) = kpz σ v +
      ∑ b, ind (j.1 < b.1 ∧ v b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun j).1) +
      ∑ a, ind (a.1 < j.1 ∧ v a = ⟨2, by decide⟩ ∧ (σ.toFun j).1 < (σ.toFun a).1) := by
    unfold kpz
    simp only [hpt, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl; intro b _; unfold ind; simp
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; unfold ind; simp [ha]
      · simp
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single j]
      · unfold ind; simp
      · intro b _ hb; unfold ind; simp [hb]
      · simp
  rw [h1, h2, h3]
  have hfin : ∑ i, ind ((σ.toFun i).1 < (σ.toFun j).1 ∧ v i = ⟨2, by decide⟩) +
      (∑ b, ind (j.1 < b.1 ∧ v b = ⟨2, by decide⟩ ∧ (σ.toFun b).1 < (σ.toFun j).1) +
      ∑ a, ind (a.1 < j.1 ∧ v a = ⟨2, by decide⟩ ∧ (σ.toFun j).1 < (σ.toFun a).1)) =
      ∑ i, ind (i.1 < j.1 ∧ v i = ⟨2, by decide⟩) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : v i = ⟨2, by decide⟩
    · have hij : i ≠ j := by intro h; rw [h, hvj] at hi; exact absurd hi (by decide)
      have h1 : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have h2 : (σ.toFun i).1 ≠ (σ.toFun j).1 := fun h => hij (inj_perm σ i j (Fin.ext h))
      unfold ind
      simp only [hi, and_true, true_and]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    · unfold ind; simp only [hi, and_false, false_and, if_false, add_zero]
  linear_combination hfin

lemma ta17 : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : (TB R).Carrier n (k + 1)),
    (TB R).d ((TB R).act σ a) = (TB R).act σ ((TB R).d a) := by
  intro n k _ σ a; apply tb_ext; intro w
  simp only [tb_d, tb_act]
  by_cases h : wordDeg w = k
  · simp only [h, deg_perm, if_true]
    rw [← Equiv.sum_comp (toE σ), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [show ∀ x, (toE σ) x = σ.toFun x from fun _ => rfl]
    by_cases hj : w (σ.toFun j) = ⟨1, by decide⟩
    · have hW : (fun l => wordSet w (σ.toFun j) ⟨2, by decide⟩ (σ.toFun l)) =
          wordSet (fun i => w (σ.toFun i)) j ⟨2, by decide⟩ := by
        funext l; unfold wordSet
        by_cases hl : l = j
        · subst hl; simp
        · have : σ.toFun l ≠ σ.toFun j := fun e => hl (inj_perm σ l j e)
          simp [hl, this]
      have hv : (fun i => w (σ.toFun i)) j = ⟨1, by decide⟩ := hj
      rw [if_pos hj, if_pos (by rw [deg_set_e2 w _ hj, h]), if_pos hv, hW]
      rw [kp_sgz, kp_sgz, pow_sgz, pow_sgz]
      rw [← mul_assoc, ← sgz_add, kpz_set σ w j hj, sgz_add]; ring
    · have hv : ¬ (fun i => w (σ.toFun i)) j = ⟨1, by decide⟩ := hj
      rw [if_neg hj, if_neg hv, mul_zero]
  · simp only [h, if_false]

end dact

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section leib
variable {R : CommRingData}

lemma tb_reidx0 {n k1 k2 : Nat} (hk : k1 = k2) (x : (TB R).Carrier n k1) (w : Fin n → Fin 3) :
    (reidx rfl hk x).1 w = x.1 w := by subst hk; rfl

lemma leib_core {m n P Q : Nat} (a : (TB R).Carrier m P) (b : (TB R).Carrier n Q)
    (w : Fin (m + n) → Fin 3) (hw : wordDeg w + 1 = P + Q) :
    (∑ i, if w i = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore w i) *
        ((TB R).mul a b).1 (wordSet w i ⟨2, by decide⟩) else 0) =
      (∑ i, if wordLeft w i = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore (wordLeft w) i) *
        a.1 (wordSet (wordLeft w) i ⟨2, by decide⟩) else 0) * b.1 (wordRight w) +
      (-1 : R.Carrier) ^ (wordDeg (wordLeft w)) * a.1 (wordLeft w) *
      (∑ j, if wordRight w j = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore (wordRight w) j) *
        b.1 (wordSet (wordRight w) j ⟨2, by decide⟩) else 0) := by
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    have e : wordLeft w i = w (Fin.castAdd n i) := rfl
    rw [e]
    by_cases hi : w (Fin.castAdd n i) = ⟨1, by decide⟩
    · rw [if_pos hi, if_pos hi, tb_mul, if_pos (by rw [deg_set_e2 w _ hi]; exact hw), wl_setL, wr_setL,
        bef_L]
      ring
    · rw [if_neg hi, if_neg hi, zero_mul]
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    have e : wordRight w j = w (Fin.natAdd m j) := rfl
    rw [e]
    by_cases hj : w (Fin.natAdd m j) = ⟨1, by decide⟩
    · rw [if_pos hj, if_pos hj, tb_mul, if_pos (by rw [deg_set_e2 w _ hj]; exact hw), wl_setR, wr_setR,
        bef_R, pow_add]
      ring
    · rw [if_neg hj, if_neg hj, mul_zero]

lemma ta22 : ∀ m n q, 1 ≤ m → 1 ≤ n → ∀ (a : (TB R).Carrier m 0) (b : (TB R).Carrier n (q + 1)),
    (TB R).d (reidx rfl (Nat.zero_add (q + 1)) ((TB R).mul a b)) =
      reidx rfl (Nat.zero_add q) ((TB R).mul a ((TB R).d b)) := by
  intro m n q _ _ a b; apply tb_ext; intro w
  rw [tb_d, tb_reidx0, tb_mul, tb_d]
  simp only [tb_reidx0]
  have d3 := deg_split w
  by_cases h : wordDeg w = q
  · rw [if_pos h, if_pos (by omega), leib_core a b w (by omega)]
    have hz : (∑ i, if wordLeft w i = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore (wordLeft w) i) *
        a.1 (wordSet (wordLeft w) i ⟨2, by decide⟩) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hi
      · rw [tb_supp a _ (by rw [deg_set_e2 _ _ hi]; omega), mul_zero]
      · rfl
    rw [hz, zero_mul, zero_add]
    by_cases ha : a.1 (wordLeft w) = 0
    · rw [ha]; ring
    · have da : wordDeg (wordLeft w) = 0 := by by_contra hc; exact ha (tb_supp a _ hc)
      rw [if_pos (by omega), da, pow_zero, one_mul]
  · rw [if_neg h, if_neg (by omega)]

lemma ta23 : ∀ m n p, 1 ≤ m → 1 ≤ n → ∀ (a : (TB R).Carrier m (p + 1)) (b : (TB R).Carrier n 0),
    (TB R).d (reidx rfl (Nat.add_zero (p + 1)) ((TB R).mul a b)) = (TB R).mul ((TB R).d a) b := by
  intro m n p _ _ a b; apply tb_ext; intro w
  rw [tb_d, tb_mul, tb_d]
  simp only [tb_reidx0]
  have d3 := deg_split w
  by_cases h : wordDeg w = p
  · rw [if_pos h, if_pos (by omega), leib_core a b w (by omega)]
    have hz : (∑ j, if wordRight w j = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore (wordRight w) j) *
        b.1 (wordSet (wordRight w) j ⟨2, by decide⟩) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hi
      · rw [tb_supp b _ (by rw [deg_set_e2 _ _ hi]; omega), mul_zero]
      · rfl
    rw [hz, mul_zero, add_zero]
    by_cases hb : b.1 (wordRight w) = 0
    · rw [hb]; ring
    · have db : wordDeg (wordRight w) = 0 := by by_contra hc; exact hb (tb_supp b _ hc)
      rw [if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma ta24 : ∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : (TB R).Carrier m (p + 1)) (b : (TB R).Carrier n (q + 1)),
    (TB R).d (reidx rfl (by omega : (p + 1) + (q + 1) = ((p + 1) + q) + 1) ((TB R).mul a b)) =
      (TB R).add (reidx rfl (by omega : p + (q + 1) = (p + 1) + q) ((TB R).mul ((TB R).d a) b))
            ((TB R).smul (signPow R (p + 1)) ((TB R).mul a ((TB R).d b))) := by
  intro m n p q _ _ a b; apply tb_ext; intro w
  rw [tb_d, tb_add, tb_reidx0, tb_smul, tb_mul, tb_mul, tb_d, tb_d, sp_eq]
  simp only [tb_reidx0]
  have d3 := deg_split w
  by_cases h : wordDeg w = p + 1 + q
  · have h1 : wordDeg w = p + (q + 1) := by omega
    rw [if_pos h, if_pos h1]
    rw [leib_core a b w (by omega)]
    congr 1
    · by_cases hb : b.1 (wordRight w) = 0
      · rw [hb]; ring
      · have db : wordDeg (wordRight w) = q + 1 := by by_contra hc; exact hb (tb_supp b _ hc)
        rw [if_pos (show wordDeg (wordLeft w) = p by omega)]
    · by_cases ha : a.1 (wordLeft w) = 0
      · simp [ha]
      · have da : wordDeg (wordLeft w) = p + 1 := by by_contra hc; exact ha (tb_supp a _ hc)
        rw [if_pos (show wordDeg (wordRight w) = q by omega), da]
        split_ifs with hh <;> first | ring | (exfalso; omega)
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; ring

end leib

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section strongB
variable {R : CommRingData}

lemma tb_dgtca : IsDgTCA (TB R) :=
  ⟨ta1, ta2, ta3, ta4, ta5, ta6, ta7, ta8, ta9, ta10, ta11, ta12, ta13, ta14, ta15, ta16, ta17,
    ta18, ta19, ta20, ta21, ta22, ta23, ta24, ta25, ta26, ta27⟩

lemma tb_s (n k : Nat) (g : (TB R).Carrier (n+1) k) (v : Fin n → Fin 3) :
    (tensorBInv R n k g).1 v = g.1 (wordSnoc v ⟨0, by decide⟩) := rfl

lemma tb_unit (u : Fin 1 → Fin 3) : ((TB R).unit).1 u = if u ⟨0, by decide⟩ = ⟨0, by decide⟩ then 1 else 0 := rfl

lemma snoc_cs {n : Nat} (v : Fin n → Fin 3) (x : Fin 3) (i : Fin n) : wordSnoc v x (Fin.castSucc i) = v i := by
  simp [wordSnoc]

lemma snoc_last {n : Nat} (v : Fin n → Fin 3) (x : Fin 3) : wordSnoc v x (Fin.last n) = x := by
  simp [wordSnoc]

lemma set_snoc {n : Nat} (v : Fin n → Fin 3) (x y : Fin 3) (i : Fin n) :
    wordSet (wordSnoc v x) (Fin.castSucc i) y = wordSnoc (wordSet v i y) x := by
  funext j; unfold wordSet wordSnoc
  by_cases hj : j.1 < n
  · simp only [hj, dif_pos]
    by_cases h : j = Fin.castSucc i
    · subst h; simp
    · have : (⟨j.1, hj⟩ : Fin n) ≠ i := by intro e; apply h; apply Fin.ext; simp [← e]
      simp [h, this]
  · have : j ≠ Fin.castSucc i := by intro e; apply hj; rw [e]; exact i.2
    simp [hj, this]

lemma bef_snoc {n : Nat} (v : Fin n → Fin 3) (x : Fin 3) (i : Fin n) :
    wordDegBefore (wordSnoc v x) (Fin.castSucc i) = wordDegBefore v i := by
  rw [wordDegBefore_eq, wordDegBefore_eq, Fin.sum_univ_castSucc]
  simp only [snoc_cs, snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by have := i.2; omega), add_zero]

lemma s_chain (n : Nat) : IsChainMap (TB R) (n + 1) n (tensorBInv R n) := by
  refine ⟨fun k a b => rfl, fun k r a => rfl, ?_⟩
  intro k a; apply tb_ext; intro v
  rw [tb_s, tb_d, tb_d (k := k) (tensorBInv R n (k+1) a), deg_snoc]
  split_ifs with h
  · rw [Fin.sum_univ_castSucc, snoc_last, if_neg (by decide), add_zero]
    apply Finset.sum_congr rfl; intro i _
    rw [snoc_cs, bef_snoc, set_snoc]; rfl
  · rfl

lemma left_snoc {n : Nat} (v : Fin n → Fin 3) (x : Fin 3) : wordLeft (m := n) (n := 1) (wordSnoc v x) = v := by
  funext i; simp [wordLeft, wordSnoc]

lemma right_snoc {n : Nat} (v : Fin n → Fin 3) (x : Fin 3) :
    wordRight (m := n) (n := 1) (wordSnoc v x) ⟨0, by decide⟩ = x := by
  simp [wordRight, wordSnoc]

lemma sr_id (n k : Nat) (x : (TB R).Carrier n k) : tensorBInv R n k (rMap (TB R) n k x) = x := by
  apply tb_ext; intro v
  rw [tb_s]; unfold rMap; rw [tb_mul, tb_unit, left_snoc, right_snoc, deg_snoc]
  rw [if_pos rfl, mul_one]
  split_ifs with h1
  · rfl
  · exact (tb_supp x v (by omega)).symm

end strongB

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section homot
variable {R : CommRingData}

def Hh (n k : Nat) (g : (TB R).Carrier (n+1) k) : (TB R).Carrier (n+1) (k+1) :=
  ⟨fun w => if wordDeg w = k + 1 ∧ w (Fin.last n) = ⟨2, by decide⟩ then
      -((-1 : R.Carrier) ^ (wordDeg (wordLeft (m := n) (n := 1) w)) * g.1 (wordSet w (Fin.last n) ⟨1, by decide⟩))
      else 0,
   fun w hw => by simp only [hw, false_and, if_false]; rfl⟩

lemma hh_val (n k : Nat) (g : (TB R).Carrier (n+1) k) (w : Fin (n+1) → Fin 3) :
    (Hh n k g).1 w = if wordDeg w = k + 1 ∧ w (Fin.last n) = ⟨2, by decide⟩ then
      -((-1 : R.Carrier) ^ (wordDeg (wordLeft (m := n) (n := 1) w)) * g.1 (wordSet w (Fin.last n) ⟨1, by decide⟩))
      else 0 := rfl

lemma bef_last {n : Nat} (w : Fin (n+1) → Fin 3) : wordDegBefore w (Fin.last n) = wordDeg (wordLeft (m := n) (n := 1) w) := by
  rw [wordDegBefore_eq, wordDeg_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, false_and, if_false, add_zero]
  apply Finset.sum_congr rfl; intro i _
  simp only [i.2, true_and]; rfl

lemma cs_ne_last {n : Nat} (i : Fin n) : Fin.castSucc i ≠ Fin.last n := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma wl_setCS {n : Nat} (w : Fin (n+1) → Fin 3) (i : Fin n) (v : Fin 3) :
    wordLeft (m := n) (n := 1) (wordSet w (Fin.castSucc i) v) = wordSet (wordLeft (m := n) (n := 1) w) i v :=
  wl_setL w i v

lemma wl_setLast {n : Nat} (w : Fin (n+1) → Fin 3) (v : Fin 3) :
    wordLeft (m := n) (n := 1) (wordSet w (Fin.last n) v) = wordLeft (m := n) (n := 1) w :=
  wl_setR (m := n) (n := 1) w ⟨0, by decide⟩ v

lemma bef_cs {n : Nat} (w : Fin (n+1) → Fin 3) (i : Fin n) :
    wordDegBefore w (Fin.castSucc i) = wordDegBefore (wordLeft (m := n) (n := 1) w) i :=
  bef_L (m := n) (n := 1) w i

lemma wset_set {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (a b : Fin 3) :
    wordSet (wordSet w i a) i b = wordSet w i b := by
  funext j; unfold wordSet; split_ifs <;> rfl

lemma wset_eq {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (a : Fin 3) (h : w i = a) : wordSet w i a = w := by
  funext j; unfold wordSet; split_ifs with hj
  · rw [hj, h]
  · rfl

lemma fin3_cases (x : Fin 3) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  fin_cases x <;> simp

lemma wset_comm2 {n : Nat} (w : Fin n → Fin 3) (i j : Fin n) (a b : Fin 3) (h : i ≠ j) :
    wordSet (wordSet w i a) j b = wordSet (wordSet w j b) i a := by
  funext x; unfold wordSet; split_ifs <;> simp_all

lemma neg1sq (d : ℕ) : ((-1 : R.Carrier) ^ d) * (-1) ^ d = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

lemma dHh (n K : Nat) (x : (TB R).Carrier (n+1) K) (w : Fin (n+1) → Fin 3) (hw : wordDeg w = K) :
    ((TB R).d (Hh n K x)).1 w =
      (if w (Fin.last n) = ⟨1, by decide⟩ then -x.1 w else 0) +
      (if w (Fin.last n) = ⟨2, by decide⟩ then
        ∑ i : Fin n, (if w (Fin.castSucc i) = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore w (Fin.castSucc i)) *
          ((-1 : R.Carrier) ^ (wordDeg (wordLeft (m := n) (n := 1) w)) *
            x.1 (wordSet (wordSet w (Fin.castSucc i) ⟨2, by decide⟩) (Fin.last n) ⟨1, by decide⟩)) else 0)
        else 0) := by
  rw [tb_d, if_pos hw, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · by_cases hl : w (Fin.last n) = ⟨1, by decide⟩
    · rw [if_pos hl, if_pos hl, hh_val, if_pos ⟨by rw [deg_set_e2 w _ hl, hw], wset_self _ _ _⟩,
        wset_set, wset_eq w _ _ hl, wl_setLast, bef_last]
      linear_combination (-(x.1 w)) * neg1sq (R := R) (wordDeg (wordLeft (m := n) (n := 1) w))
    · rw [if_neg hl, if_neg hl]
  · by_cases hl : w (Fin.last n) = ⟨2, by decide⟩
    · rw [if_pos hl]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : w (Fin.castSucc i) = ⟨1, by decide⟩
      · rw [if_pos hi, if_pos hi, hh_val,
          if_pos ⟨by rw [deg_set_e2 w _ hi, hw], by rw [wset_ne _ _ _ _ (cs_ne_last i).symm]; exact hl⟩,
          wl_setCS, deg_set_e2 (wordLeft (m := n) (n := 1) w) i hi, pow_succ]
        ring
      · rw [if_neg hi, if_neg hi]
    · rw [if_neg hl]
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hi
      · rw [hh_val, if_neg]
        · ring
        · rintro ⟨-, h⟩; rw [wset_ne _ _ _ _ (cs_ne_last i).symm] at h; exact hl h
      · rfl

lemma hhd (n k : Nat) (x : (TB R).Carrier (n+1) (k+1)) (w : Fin (n+1) → Fin 3) (hw : wordDeg w = k + 1) :
    (Hh n k ((TB R).d x)).1 w =
      (if w (Fin.last n) = ⟨2, by decide⟩ then
        -x.1 w - ∑ i : Fin n, (if w (Fin.castSucc i) = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore w (Fin.castSucc i)) *
          ((-1 : R.Carrier) ^ (wordDeg (wordLeft (m := n) (n := 1) w)) *
            x.1 (wordSet (wordSet w (Fin.castSucc i) ⟨2, by decide⟩) (Fin.last n) ⟨1, by decide⟩)) else 0)
        else 0) := by
  rw [hh_val]
  by_cases hl : w (Fin.last n) = ⟨2, by decide⟩
  · rw [if_pos ⟨hw, hl⟩, if_pos hl, tb_d]
    have hd : wordDeg (wordSet w (Fin.last n) ⟨1, by decide⟩) = k := by
      have := deg_set_2e w _ hl; omega
    rw [if_pos hd, Fin.sum_univ_castSucc, wset_self, if_pos rfl, wset_set, wset_eq w _ _ hl,
      bef_last, wl_setLast]
    set sg := (-1 : R.Carrier) ^ (wordDeg (wordLeft (m := n) (n := 1) w))
    have hT : (∑ i : Fin n, (if w (Fin.castSucc i) = ⟨1, by decide⟩ then (-1 : R.Carrier) ^ (wordDegBefore w (Fin.castSucc i)) *
          (sg * x.1 (wordSet (wordSet w (Fin.castSucc i) ⟨2, by decide⟩) (Fin.last n) ⟨1, by decide⟩)) else 0)) =
        sg * ∑ i : Fin n, (if wordSet w (Fin.last n) ⟨1, by decide⟩ (Fin.castSucc i) = ⟨1, by decide⟩ then
          (-1 : R.Carrier) ^ (wordDegBefore (wordSet w (Fin.last n) ⟨1, by decide⟩) (Fin.castSucc i)) *
            x.1 (wordSet (wordSet w (Fin.last n) ⟨1, by decide⟩) (Fin.castSucc i) ⟨2, by decide⟩) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [wset_ne _ _ _ _ (cs_ne_last i)]
      split_ifs with hi
      · rw [bef_cs, bef_cs, wl_setLast, wset_comm2 w _ _ _ _ (cs_ne_last i).symm]
        ring
      · ring
    rw [hT]
    linear_combination (-(x.1 w)) * neg1sq (R := R) (wordDeg (wordLeft (m := n) (n := 1) w))
  · rw [if_neg (fun h => hl h.2), if_neg hl]

end homot

end OMA.X344W1B


namespace OMA.X344W1B
open OMA.S_mo_288502

section final5
variable {R : CommRingData}

lemma snoc_left_eq {n : Nat} (w : Fin (n+1) → Fin 3) (x : Fin 3) (h : w (Fin.last n) = x) :
    wordSnoc (wordLeft (m := n) (n := 1) w) x = w := by
  funext i; unfold wordSnoc wordLeft
  by_cases hi : i.1 < n
  · rw [dif_pos hi]
  · rw [dif_neg hi, ← h]; congr 1; apply Fin.ext; simp; omega

lemma rs_val (n k : Nat) (x : (TB R).Carrier (n+1) k) (w : Fin (n+1) → Fin 3) :
    (rMap (TB R) n k (tensorBInv R n k x)).1 w =
      if wordDeg w = k then (if w (Fin.last n) = ⟨0, by decide⟩ then x.1 w else 0) else 0 := by
  unfold rMap; erw [tb_mul]; rw [tb_unit, tb_s]
  have e : wordRight (m := n) (n := 1) w ⟨0, by decide⟩ = w (Fin.last n) := rfl
  rw [e]
  show (if wordDeg w = k then _ else _) = _
  split_ifs with h1 h2
  · rw [snoc_left_eq w _ h2, mul_one]
  · rw [mul_zero]
  · rfl

lemma deg_pos_of {n : Nat} (w : Fin n → Fin 3) (i : Fin n) (h : w i = ⟨2, by decide⟩) : 1 ≤ wordDeg w := by
  have := deg_set_2e w i h; omega

lemma rs_ch (n : Nat) : ChainHomotopy (TB R) (n + 1) (n + 1)
    (fun k y => rMap (TB R) n k (tensorBInv R n k y)) (fun _ y => y) := by
  refine ⟨fun k x => Hh n k x, ?_, ?_, ?_, ?_⟩
  · intro k a b; apply tb_ext; intro w
    simp only [hh_val, tb_add]; split_ifs <;> ring
  · intro k r a; apply tb_ext; intro w
    simp only [hh_val, tb_smul]; split_ifs <;> ring
  · intro x; apply tb_ext; intro w
    simp only [tb_add, tb_neg]
    rw [rs_val]
    by_cases hw : wordDeg w = 0
    · rw [dHh n 0 x w hw, if_pos hw]
      rcases fin3_cases (w (Fin.last n)) with h | h | h
      · rw [if_pos h, h]; simp
      · rw [h]; simp
      · exact absurd hw (by have := deg_pos_of w _ h; omega)
    · rw [if_neg hw, tb_d, if_neg hw, tb_supp x w hw]; ring
  · intro k x; apply tb_ext; intro w
    simp only [tb_add, tb_neg]
    rw [rs_val]
    by_cases hw : wordDeg w = k + 1
    · rw [dHh n (k+1) x w hw, hhd n k x w hw, if_pos hw]
      rcases fin3_cases (w (Fin.last n)) with h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp only [if_true, if_false]
        rw [if_neg (by decide), if_neg (by decide)]; ring
    · rw [if_neg hw, tb_d, if_neg hw, hh_val, if_neg (fun h => hw h.1), tb_supp x w hw]; ring

lemma tb_strong : IsStrongHTCA (TB R) (tensorBInv R) := by
  refine ⟨tb_dgtca, fun n hn => ⟨s_chain n, ?_, rs_ch n⟩⟩
  exact ch_congr (TB R) _ _ _ _ _ _ (fun k x => (sr_id n k x).symm) (fun _ _ => rfl)
    (ch_refl (TB R) tb_dgtca n n hn (fun _ x => x))

lemma tb_nontriv (h : R.one ≠ R.zero) :
    ∃ x : (tensorBHTCA R).Carrier 2 0, (tensorBHTCA R).act (boxPerm 1 1) x ≠ x := by
  let wa : Fin 2 → Fin 3 := ![⟨1, by decide⟩, ⟨0, by decide⟩]
  let wb : Fin 2 → Fin 3 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
  have hda : wordDeg wa = 0 := by decide
  have hdb : wordDeg wb = 0 := by decide
  let x : (TB R).Carrier 2 0 := ⟨fun w => if w = wa then 1 else 0, fun w hw => by
    show (if w = wa then _ else _) = _
    rw [if_neg]
    · rfl
    · rintro rfl; exact hw hda⟩
  refine ⟨x, fun hx => ?_⟩
  have e := congrArg (fun y : (TB R).Carrier 2 0 => y.1 wb) hx
  rw [tb_act, if_pos hdb] at e
  have hf : (fun i => wb ((boxPerm 1 1).toFun i)) = wa := by
    funext i; fin_cases i <;> rfl
  have hk : koszulParity (boxPerm 1 1) wa = 0 := by decide
  have hne : wb ≠ wa := by
    intro h; have := congrFun h 0; exact absurd this (by decide)
  rw [hf, hk] at e
  change (-1 : R.Carrier) ^ 0 * (if wa = wa then 1 else 0) = (if wb = wa then 1 else 0) at e
  rw [if_pos rfl, if_neg hne, pow_zero, one_mul] at e
  exact h e

lemma part5 (R : CommRingData) :
      (IsStrongHTCA (tensorBHTCA R) (tensorBInv R) ∧
       IsHTCA (tensorBHTCA R) ∧
       (R.one ≠ R.zero →
         ∃ x : (tensorBHTCA R).Carrier 2 0,
           (tensorBHTCA R).act (boxPerm 1 1) x ≠ x)) :=
  ⟨tb_strong, strong_qi _ _ tb_strong, tb_nontriv⟩

end final5

theorem fullsol : type_of% @OMA.S_mo_288502.main := by
  intro R
  exact ⟨part1 R, part2, fun A hH => part3 A hH, part4 R, part5 R⟩

end OMA.X344W1B

theorem OMA.solution : type_of% @OMA.S_mo_288502.main := OMA.X344W1B.fullsol
