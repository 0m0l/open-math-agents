import OMAStatements.S_mo_446416
import Mathlib
-- Credit: @pankajarm

namespace OMA.X446

open OMA.S_mo_446416

section alg
variable (K : FieldK)

theorem K_add_zero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem K_mul_one (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

theorem K_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c, K.mul_comm c]

instance instZeroK : Zero K.Carrier := ⟨K.zero⟩
instance instAddK : Add K.Carrier := ⟨K.add⟩
instance instNegK : Neg K.Carrier := ⟨K.neg⟩

instance instAddCommGroupK : AddCommGroup K.Carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem K_zero_mul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  have h : K.mul K.zero a = K.add (K.mul K.zero a) (K.mul K.zero a) := by
    rw [← K_right_distrib, K.zero_add]
  have h2 : (K.mul K.zero a) + (K.mul K.zero a) = (K.mul K.zero a) + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem K_mul_zero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact K_zero_mul K a

instance instCommRingK : CommRing K.Carrier :=
  { instAddCommGroupK K with
    mul := K.mul
    one := K.one
    mul_assoc := K.mul_assoc
    one_mul := K.one_mul
    mul_one := K_mul_one K
    left_distrib := K.left_distrib
    right_distrib := K_right_distrib K
    zero_mul := K_zero_mul K
    mul_zero := K_mul_zero K
    mul_comm := K.mul_comm }

theorem K_mul_inv (a : K.Carrier) (h : a ≠ 0) : a * K.inv a = 1 := K.mul_inv_cancel a h

theorem K_inv_mul (a : K.Carrier) (h : a ≠ 0) : K.inv a * a = 1 := by
  rw [mul_comm]; exact K.mul_inv_cancel a h

end alg

section vec
variable {K : FieldK}

instance instZeroV (V : KVec K) : Zero V.Carrier := ⟨V.zero⟩
instance instAddV (V : KVec K) : Add V.Carrier := ⟨V.add⟩
instance instNegV (V : KVec K) : Neg V.Carrier := ⟨V.neg⟩

instance instAddCommGroupV (V : KVec K) : AddCommGroup V.Carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => by
    show V.add a V.zero = a
    rw [V.add_comm]; exact V.zero_add a
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instSMulV (V : KVec K) : SMul K.Carrier V.Carrier := ⟨V.smul⟩

instance instModuleV (V : KVec K) : Module K.Carrier V.Carrier :=
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

variable {V W : KVec K}

@[simp] theorem kl_add (e : KLinEquiv V W) (x y : V.Carrier) :
    e.toFun (x + y) = e.toFun x + e.toFun y := e.map_add x y

@[simp] theorem kl_smul (e : KLinEquiv V W) (c : K.Carrier) (x : V.Carrier) :
    e.toFun (c • x) = c • e.toFun x := e.map_smul c x

@[simp] theorem kl_zero (e : KLinEquiv V W) : e.toFun 0 = 0 := by
  have h := kl_smul e 0 0
  rw [zero_smul, zero_smul] at h
  exact h

@[simp] theorem kl_neg (e : KLinEquiv V W) (x : V.Carrier) : e.toFun (-x) = -e.toFun x := by
  have h := kl_add e (-x) x
  rw [neg_add_cancel, kl_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp] theorem kl_sub (e : KLinEquiv V W) (x y : V.Carrier) :
    e.toFun (x - y) = e.toFun x - e.toFun y := by
  rw [sub_eq_add_neg, kl_add, kl_neg, ← sub_eq_add_neg]

@[simp] theorem kl_left (e : KLinEquiv V W) (x : V.Carrier) : e.invFun (e.toFun x) = x :=
  e.left_inv x

@[simp] theorem kl_right (e : KLinEquiv V W) (x : W.Carrier) : e.toFun (e.invFun x) = x :=
  e.right_inv x

@[simp] theorem kl_comp_toFun {U : KVec K} (e₁ : KLinEquiv V W) (e₂ : KLinEquiv U V) (x) :
    (e₁.comp e₂).toFun x = e₁.toFun (e₂.toFun x) := rfl

@[simp] theorem kl_comp_invFun {U : KVec K} (e₁ : KLinEquiv V W) (e₂ : KLinEquiv U V) (x) :
    (e₁.comp e₂).invFun x = e₂.invFun (e₁.invFun x) := rfl

@[simp] theorem kl_symm_toFun (e : KLinEquiv V W) (x) : e.symm.toFun x = e.invFun x := rfl
@[simp] theorem kl_symm_invFun (e : KLinEquiv V W) (x) : e.symm.invFun x = e.toFun x := rfl
@[simp] theorem kl_id_toFun (x : V.Carrier) : (KLinEquiv.id V).toFun x = x := rfl
@[simp] theorem kl_id_invFun (x : V.Carrier) : (KLinEquiv.id V).invFun x = x := rfl

theorem kl_inj (e : KLinEquiv V W) {x y : V.Carrier} (h : e.toFun x = e.toFun y) : x = y := by
  rw [← e.left_inv x, h, e.left_inv]

theorem kl_inv_eq (e : KLinEquiv V W) {x : V.Carrier} {y : W.Carrier} (h : e.toFun x = y) :
    e.invFun y = x := by rw [← h, e.left_inv]

end vec

/-! ## compList lemmas -/

section comp
variable {K : FieldK} {V : KVec K}

theorem compList_append (l₁ l₂ : List (KLinEquiv V V)) (x : V.Carrier) :
    (compList (l₁ ++ l₂)).toFun x = (compList l₁).toFun ((compList l₂).toFun x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a t ih => exact congrArg a.toFun (ih x)

theorem compList_cons (a : KLinEquiv V V) (l : List (KLinEquiv V V)) (x : V.Carrier) :
    (compList (a :: l)).toFun x = a.toFun ((compList l).toFun x) := rfl

theorem compList_avoid {n : ℕ} (f g : Fin n → KLinEquiv V V) (P : Fin n → Prop)
    (hfg : ∀ k, ¬ P k → ∀ x, (g k).toFun x = (f k).toFun x) :
    ∀ (l : List (Fin n)), (∀ k ∈ l, ¬ P k) →
      ∀ x, (compList (l.map g)).toFun x = (compList (l.map f)).toFun x := by
  intro l
  induction l with
  | nil => intro _ x; rfl
  | cons a t ih =>
    intro hl x
    simp only [List.map_cons, compList_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem a hk)), hfg a (hl a List.mem_cons_self)]

theorem compList_swap {n : ℕ} (f g : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n)
    (hfg : ∀ k : Fin n, k.val ≠ i → k.val ≠ i + 1 → ∀ x, (g k).toFun x = (f k).toFun x)
    (hpair : ∀ x, (g ⟨i, by omega⟩).toFun ((g ⟨i + 1, hi⟩).toFun x) =
      (f ⟨i, by omega⟩).toFun ((f ⟨i + 1, hi⟩).toFun x)) :
    ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      ((⟨i, by omega⟩ : Fin n) ∈ l ↔ (⟨i + 1, hi⟩ : Fin n) ∈ l) →
      ∀ x, (compList (l.map g)).toFun x = (compList (l.map f)).toFun x := by
  have hp' : ∀ a b : Fin n, a.val = i → b.val = i + 1 → ∀ x,
      (g a).toFun ((g b).toFun x) = (f a).toFun ((f b).toFun x) := by
    intro a b ha hb x
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    simp only at ha hb
    subst ha hb
    exact hpair x
  intro l
  induction l with
  | nil => intro _ _ x; rfl
  | cons a t ih =>
    intro hp hmem x
    rw [List.pairwise_cons] at hp
    by_cases ha : a.val = i
    · -- t starts with i+1
      have hin : (⟨i + 1, hi⟩ : Fin n) ∈ a :: t := hmem.mp (by
        have : a = ⟨i, by omega⟩ := Fin.ext ha
        rw [this]; exact List.mem_cons_self)
      have hin' : (⟨i + 1, hi⟩ : Fin n) ∈ t := by
        rcases List.mem_cons.mp hin with h | h
        · exact absurd (congrArg Fin.val h) (by simp; omega)
        · exact h
      cases t with
      | nil => simp at hin'
      | cons b t' =>
        have hp2 := hp.2
        rw [List.pairwise_cons] at hp2
        have hb : b.val = i + 1 := by
          rcases List.mem_cons.mp hin' with h | h
          · rw [← h]
          · have h1 := hp2.1 _ h
            have h2 := hp.1 b List.mem_cons_self
            rw [Fin.lt_def] at h1 h2
            simp at h1
            omega
        simp only [List.map_cons, compList_cons]
        rw [compList_avoid f g (fun k => k.val = i ∨ k.val = i + 1)
          (fun k hk => hfg k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))) t' (by
            intro k hk hk'
            have h1 := hp2.1 k hk
            have h2 := hp.1 k (List.mem_cons_of_mem b hk)
            rw [Fin.lt_def] at h1 h2
            omega)]
        exact hp' a b ha hb _
    · by_cases hb : a.val = i + 1
      · exfalso
        have hin : (⟨i, by omega⟩ : Fin n) ∈ a :: t := hmem.mpr (by
          have : a = ⟨i + 1, hi⟩ := Fin.ext hb
          rw [this]; exact List.mem_cons_self)
        rcases List.mem_cons.mp hin with h | h
        · exact ha (by rw [← h])
        · have := hp.1 _ h
          rw [Fin.lt_def] at this
          simp at this
          omega
      · simp only [List.map_cons, compList_cons]
        rw [ih hp.2 (by
          constructor
          · intro h
            rcases List.mem_cons.mp (hmem.mp (List.mem_cons_of_mem a h)) with h' | h'
            · exact absurd (congrArg Fin.val h') (by simp; omega)
            · exact h'
          · intro h
            rcases List.mem_cons.mp (hmem.mpr (List.mem_cons_of_mem a h)) with h' | h'
            · exact absurd (congrArg Fin.val h') (by simp; omega)
            · exact h') x]
        rw [hfg a ha hb]

theorem compList_finRange_swap {n : ℕ} (f g : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n)
    (hfg : ∀ k : Fin n, k.val ≠ i → k.val ≠ i + 1 → ∀ x, (g k).toFun x = (f k).toFun x)
    (hpair : ∀ x, (g ⟨i, by omega⟩).toFun ((g ⟨i + 1, hi⟩).toFun x) =
      (f ⟨i, by omega⟩).toFun ((f ⟨i + 1, hi⟩).toFun x)) (x : V.Carrier) :
    (compList ((List.finRange n).map g)).toFun x = (compList ((List.finRange n).map f)).toFun x :=
  compList_swap f g i hi hfg hpair _ (List.pairwise_lt_finRange n) (by simp) x

end comp


/-! ## Conjugation machinery -/

section conj
variable {K : FieldK} {n : ℕ}

def CjOn {V W : KVec K} (P : Fin n → Prop) (e : KLinEquiv V W) (f : Fin n → KLinEquiv V V)
    (g : Fin n → KLinEquiv W W) : Prop :=
  ∀ k, P k → ∀ x, e.toFun ((f k).toFun x) = (g k).toFun (e.toFun x)

def Cj {V W : KVec K} (e : KLinEquiv V W) (f : Fin n → KLinEquiv V V)
    (g : Fin n → KLinEquiv W W) : Prop :=
  ∀ k x, e.toFun ((f k).toFun x) = (g k).toFun (e.toFun x)

variable {U V W : KVec K} {P : Fin n → Prop}

theorem Cj.on {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : Cj e f g) : CjOn P e f g := fun k _ x => h k x

theorem CjOn.toCj {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : CjOn (fun _ => True) e f g) : Cj e f g :=
  fun k x => h k trivial x

theorem CjOn.inv {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : CjOn P e f g) (k) (hk : P k) (y : V.Carrier) :
    e.toFun ((f k).invFun y) = (g k).invFun (e.toFun y) := by
  have := h k hk ((f k).invFun y)
  rw [kl_right] at this
  rw [this, kl_left]

theorem CjOn.comp {e₁ : KLinEquiv U V} {e₂ : KLinEquiv V W} {f : Fin n → KLinEquiv U U} {g : Fin n → KLinEquiv V V} {h : Fin n → KLinEquiv W W}
    (h₁ : CjOn P e₁ f g) (h₂ : CjOn P e₂ g h) : CjOn P (e₂.comp e₁) f h := by
  intro k hk x
  simp only [kl_comp_toFun]
  rw [h₁ k hk, h₂ k hk]

theorem CjOn.symm {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : CjOn P e f g) : CjOn P e.symm g f := by
  intro k hk y
  simp only [kl_symm_toFun]
  apply kl_inj e
  rw [kl_right, h k hk, kl_right]

theorem CjOn.congr_right {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} {g' : Fin n → KLinEquiv W W} (h : CjOn P e f g)
    (hg : ∀ k, P k → ∀ x, (g k).toFun x = (g' k).toFun x) : CjOn P e f g' := by
  intro k hk x; rw [h k hk, hg k hk]

theorem CjOn.congr_left {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} {f' : Fin n → KLinEquiv V V} (h : CjOn P e f g)
    (hf : ∀ k, P k → ∀ x, (f' k).toFun x = (f k).toFun x) : CjOn P e f' g := by
  intro k hk x; rw [hf k hk, h k hk]

theorem CjOn.mono {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} {Q : Fin n → Prop} (h : CjOn P e f g)
    (hPQ : ∀ k, Q k → P k) : CjOn Q e f g := fun k hk x => h k (hPQ k hk) x

theorem CjOn_id {f g : Fin n → KLinEquiv V V}
    (h : ∀ k, P k → ∀ x, (f k).toFun x = (g k).toFun x) : CjOn P (KLinEquiv.id V) f g := by
  intro k hk x; exact h k hk x

theorem Cj.comp {e₁ : KLinEquiv U V} {e₂ : KLinEquiv V W} {f : Fin n → KLinEquiv U U} {g : Fin n → KLinEquiv V V} {h : Fin n → KLinEquiv W W}
    (h₁ : Cj e₁ f g) (h₂ : Cj e₂ g h) : Cj (e₂.comp e₁) f h :=
  CjOn.toCj (CjOn.comp h₁.on h₂.on)

theorem Cj.symm {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : Cj e f g) : Cj e.symm g f :=
  CjOn.toCj (CjOn.symm h.on)

theorem Cj.congr_right {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} {g' : Fin n → KLinEquiv W W} (h : Cj e f g)
    (hg : ∀ k x, (g k).toFun x = (g' k).toFun x) : Cj e f g' := by
  intro k x; rw [h k, hg k]

theorem Cj.congr_left {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} {f' : Fin n → KLinEquiv V V} (h : Cj e f g)
    (hf : ∀ k x, (f' k).toFun x = (f k).toFun x) : Cj e f' g := by
  intro k x; rw [hf k, h k]

/-- Hurwitz update on a family. -/
def hurFam (f : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n) : Fin n → KLinEquiv V V :=
  fun k =>
  if k.val = i then
    ((f ⟨i, Nat.lt_of_succ_lt hi⟩).comp (f ⟨i + 1, hi⟩)).comp (f ⟨i, Nat.lt_of_succ_lt hi⟩).symm
  else if k.val = i + 1 then
    f ⟨i, Nat.lt_of_succ_lt hi⟩
  else
    f k

def hurInvFam (f : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n) : Fin n → KLinEquiv V V :=
  fun k =>
  if k.val = i then
    f ⟨i + 1, hi⟩
  else if k.val = i + 1 then
    ((f ⟨i + 1, hi⟩).symm.comp (f ⟨i, Nat.lt_of_succ_lt hi⟩)).comp (f ⟨i + 1, hi⟩)
  else
    f k

theorem hurwitzMono_eq (L : LocSys K n) (i : ℕ) (hi : i + 1 < n) :
    hurwitzMono L i hi = hurFam L.mono i hi := rfl

theorem hurwitzMonoInv_eq (L : LocSys K n) (i : ℕ) (hi : i + 1 < n) :
    hurwitzMonoInv L i hi = hurInvFam L.mono i hi := rfl

theorem CjOn.hur {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : CjOn P e f g) (i : ℕ) (hi : i + 1 < n)
    (h0 : P ⟨i, Nat.lt_of_succ_lt hi⟩) (h1 : P ⟨i + 1, hi⟩) :
    CjOn P e (hurFam f i hi) (hurFam g i hi) := by
  intro k hk x
  unfold hurFam
  split_ifs
  · simp only [kl_comp_toFun, kl_symm_toFun]
    rw [h _ h0, h _ h1, h.inv _ h0]
  · exact h _ h0 x
  · exact h k hk x

theorem CjOn.hurInv {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : CjOn P e f g) (i : ℕ) (hi : i + 1 < n)
    (h0 : P ⟨i, Nat.lt_of_succ_lt hi⟩) (h1 : P ⟨i + 1, hi⟩) :
    CjOn P e (hurInvFam f i hi) (hurInvFam g i hi) := by
  intro k hk x
  unfold hurInvFam
  split_ifs
  · exact h _ h1 x
  · simp only [kl_comp_toFun, kl_symm_toFun]
    rw [h.inv _ h1, h _ h0, h _ h1]
  · exact h k hk x

theorem Cj.hur {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : Cj e f g) (i : ℕ) (hi : i + 1 < n) :
    Cj e (hurFam f i hi) (hurFam g i hi) :=
  CjOn.toCj (CjOn.hur h.on i hi trivial trivial)

theorem Cj.hurInv {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W} (h : Cj e f g) (i : ℕ) (hi : i + 1 < n) :
    Cj e (hurInvFam f i hi) (hurInvFam g i hi) :=
  CjOn.toCj (CjOn.hurInv h.on i hi trivial trivial)

theorem hur_far (f : Fin n → KLinEquiv V V) (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) (k : Fin n) (x : V.Carrier) :
    (hurFam (hurFam f i hi) j hj k).toFun x = (hurFam (hurFam f j hj) i hi k).toFun x := by
  obtain ⟨k, hk⟩ := k
  simp only [hurFam]
  split_ifs <;> first | omega | rfl

theorem hur_braid (f : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n) (hi1 : i + 2 < n)
    (k : Fin n) (x : V.Carrier) :
    (hurFam (hurFam (hurFam f i hi) (i + 1) hi1) i hi k).toFun x =
      (hurFam (hurFam (hurFam f (i + 1) hi1) i hi) (i + 1) hi1 k).toFun x := by
  obtain ⟨k, hk⟩ := k
  simp only [hurFam]
  split_ifs <;> first | omega | simp

theorem hur_hurInv (f : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n) (k : Fin n)
    (x : V.Carrier) : (hurInvFam (hurFam f i hi) i hi k).toFun x = (f k).toFun x := by
  obtain ⟨k, hk⟩ := k
  simp only [hurFam, hurInvFam]
  split_ifs <;> first | omega | (subst_vars; rfl) | (simp; done) | (simp; subst_vars; rfl)

theorem hurInv_hur (f : Fin n → KLinEquiv V V) (i : ℕ) (hi : i + 1 < n) (k : Fin n)
    (x : V.Carrier) : (hurFam (hurInvFam f i hi) i hi k).toFun x = (f k).toFun x := by
  obtain ⟨k, hk⟩ := k
  simp only [hurFam, hurInvFam]
  split_ifs <;> first | omega | (subst_vars; rfl) | (simp; done) | (simp; subst_vars; rfl)

end conj

/-! ## Hurwitz local systems -/

section hurLS
variable {K : FieldK} {n : ℕ}

def hurLS (L : LocSys K n) (i : ℕ) (hi : i + 1 < n) : LocSys K n where
  V := L.V
  mono := hurFam L.mono i hi
  prod_eq_id := fun x => by
    rw [compList_finRange_swap L.mono (hurFam L.mono i hi) i hi]
    · exact L.prod_eq_id x
    · intro k h1 h2 y
      simp only [hurFam, if_neg h1, if_neg h2]
    · intro y
      simp [hurFam]

def hurInvLS (L : LocSys K n) (i : ℕ) (hi : i + 1 < n) : LocSys K n where
  V := L.V
  mono := hurInvFam L.mono i hi
  prod_eq_id := fun x => by
    rw [compList_finRange_swap L.mono (hurInvFam L.mono i hi) i hi]
    · exact L.prod_eq_id x
    · intro k h1 h2 y
      simp only [hurInvFam, if_neg h1, if_neg h2]
    · intro y
      simp [hurInvFam]

theorem isHT_iff (i : ℕ) (hi : i + 1 < n) (L L' : LocSys K n) :
    IsHurwitzTwist i hi L L' ↔ ∃ e, Cj e (hurFam L.mono i hi) L'.mono := Iff.rfl

theorem isHTI_iff (i : ℕ) (hi : i + 1 < n) (L L' : LocSys K n) :
    IsHurwitzTwistInv i hi L L' ↔ ∃ e, Cj e (hurInvFam L.mono i hi) L'.mono := Iff.rfl

theorem iso_of_Cj {L L' : LocSys K n} (e : KLinEquiv L.V L'.V) (h : Cj e L.mono L'.mono) :
    Nonempty (LocSysIso L L') := ⟨⟨e, h⟩⟩

theorem part1 :
    (∀ (K : FieldK) (n : Nat) (i : Nat) (hi : i + 1 < n),
      IsPureBraid (pureGen i hi) ∧
      (∀ L : LocSys K n, ∃ L', IsHurwitzTwist i hi L L' ∧ IsHurwitzTwistInv i hi L' L) ∧
      (∀ L : LocSys K n, ∃ L', IsHurwitzTwistInv i hi L L' ∧ IsHurwitzTwist i hi L' L)) ∧
    (∀ (K : FieldK) (n i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n),
      i + 1 < j →
      ∀ (L L₁ L₂ L₁₂ L₂₁ : LocSys K n),
        IsHurwitzTwist i hi L L₁ → IsHurwitzTwist j hj L₁ L₁₂ →
        IsHurwitzTwist j hj L L₂ → IsHurwitzTwist i hi L₂ L₂₁ →
        Nonempty (LocSysIso L₁₂ L₂₁)) ∧
    (∀ (K : FieldK) (n i : Nat) (hi : i + 1 < n) (hi1 : i + 2 < n),
      ∀ (L A₁ A₂ A₃ B₁ B₂ B₃ : LocSys K n),
        IsHurwitzTwist i hi L A₁ → IsHurwitzTwist (i + 1) hi1 A₁ A₂ →
        IsHurwitzTwist i hi A₂ A₃ →
        IsHurwitzTwist (i + 1) hi1 L B₁ → IsHurwitzTwist i hi B₁ B₂ →
        IsHurwitzTwist (i + 1) hi1 B₂ B₃ →
        Nonempty (LocSysIso A₃ B₃)) := by
  refine ⟨fun K n i hi => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k
    obtain ⟨k, hk⟩ := k
    apply Fin.ext
    rcases (show k = i ∨ k = i + 1 ∨ (k ≠ i ∧ k ≠ i + 1) by omega) with h | h | ⟨h1, h2⟩
    · subst h; simp [pureGen, braidPerm]
    · subst h; simp [pureGen, braidPerm]
    · simp [pureGen, braidPerm, h1, h2]
  · intro L
    refine ⟨hurLS L i hi, ⟨KLinEquiv.id _, fun k x => rfl⟩, ⟨KLinEquiv.id _, ?_⟩⟩
    intro k x
    exact hur_hurInv L.mono i hi k x
  · intro L
    refine ⟨hurInvLS L i hi, ⟨KLinEquiv.id _, fun k x => rfl⟩, ⟨KLinEquiv.id _, ?_⟩⟩
    intro k x
    exact hurInv_hur L.mono i hi k x
  · intro K n i j hi hj hij L L₁ L₂ L₁₂ L₂₁ h1 h2 h3 h4
    obtain ⟨e1, h1⟩ := h1
    obtain ⟨e2, h2⟩ := h2
    obtain ⟨e3, h3⟩ := h3
    obtain ⟨e4, h4⟩ := h4
    have c12 : Cj (e2.comp e1) (hurFam (hurFam L.mono i hi) j hj) L₁₂.mono :=
      Cj.comp (Cj.hur h1 j hj) h2
    have c21 : Cj (e4.comp e3) (hurFam (hurFam L.mono j hj) i hi) L₂₁.mono :=
      Cj.comp (Cj.hur h3 i hi) h4
    exact iso_of_Cj _ (Cj.comp c12.symm (Cj.congr_left c21 (fun k x => hur_far _ i j hi hj hij k x)))
  · intro K n i hi hi1 L A₁ A₂ A₃ B₁ B₂ B₃ h1 h2 h3 h4 h5 h6
    obtain ⟨e1, h1⟩ := h1
    obtain ⟨e2, h2⟩ := h2
    obtain ⟨e3, h3⟩ := h3
    obtain ⟨e4, h4⟩ := h4
    obtain ⟨e5, h5⟩ := h5
    obtain ⟨e6, h6⟩ := h6
    have cA := Cj.comp (Cj.hur (Cj.comp (Cj.hur h1 (i + 1) hi1) h2) i hi) h3
    have cB := Cj.comp (Cj.hur (Cj.comp (Cj.hur h4 i hi) h5) (i + 1) hi1) h6
    exact iso_of_Cj _ (Cj.comp cA.symm (Cj.congr_left cB (fun k x => hur_braid _ i hi hi1 k x)))

end hurLS


/-! ## Rank-one tensoring -/

section tens
variable {K : FieldK} {n : ℕ} {V W : KVec K}

@[simp] theorem kl_inv_smul (e : KLinEquiv V W) (c : K.Carrier) (x : W.Carrier) :
    e.invFun (c • x) = c • e.invFun x := e.symm.map_smul c x

@[simp] theorem scale_toFun (c : K.Carrier) (hc : c ≠ K.zero) (e : KLinEquiv V V) (x) :
    (KLinEquiv.scale c hc e).toFun x = c • e.toFun x := rfl

@[simp] theorem scale_invFun (c : K.Carrier) (hc : c ≠ K.zero) (e : KLinEquiv V V) (x) :
    (KLinEquiv.scale c hc e).invFun x = e.invFun (K.inv c • x) := rfl

theorem sc_cancel (a b : K.Carrier) (ha : a ≠ K.zero) : a * (b * K.inv a) = b := by
  rw [mul_left_comm, K_mul_inv K a ha, mul_one]

theorem sc_cancel' (a b : K.Carrier) (ha : a ≠ K.zero) : K.inv a * (b * a) = b := by
  rw [mul_left_comm, K_inv_mul K a ha, mul_one]

theorem compList_scale (c : Fin n → K.Carrier) (hc : ∀ k, c k ≠ K.zero)
    (f : Fin n → KLinEquiv V V) (l : List (Fin n)) (x : V.Carrier) :
    (compList (l.map fun k => KLinEquiv.scale (c k) (hc k) (f k))).toFun x =
      fieldProd K (l.map c) • (compList (l.map f)).toFun x := by
  induction l generalizing x with
  | nil => exact (one_smul K.Carrier x).symm
  | cons a t ih =>
    simp only [List.map_cons, compList_cons, scale_toFun]
    rw [ih, kl_smul, smul_smul]
    rfl

def tensFam (L : RankOneLocSys K n) (p : Fin n → Fin n) (f : Fin n → KLinEquiv V V) :
    Fin n → KLinEquiv V V :=
  fun k => KLinEquiv.scale (L.sc (p k)) (L.sc_ne_zero (p k)) (f k)

def tensLS (L : RankOneLocSys K n) (M : LocSys K n) : LocSys K n where
  V := M.V
  mono := fun k => KLinEquiv.scale (L.sc k) (L.sc_ne_zero k) (M.mono k)
  prod_eq_id := fun x => by
    rw [compList_scale L.sc L.sc_ne_zero M.mono, M.prod_eq_id, L.prod_eq_one]
    exact one_smul K.Carrier x

theorem Cj.tens {e : KLinEquiv V W} {f : Fin n → KLinEquiv V V} {g : Fin n → KLinEquiv W W}
    (h : Cj e f g) (L : RankOneLocSys K n) (p : Fin n → Fin n) :
    Cj e (tensFam L p f) (tensFam L p g) := by
  intro k x
  simp only [tensFam, scale_toFun, kl_smul]
  rw [h k]

def swp (i : ℕ) (hi : i + 1 < n) (k : Fin n) : Fin n :=
  if k.val = i then ⟨i + 1, hi⟩ else if k.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩ else k

theorem swp_swp (i : ℕ) (hi : i + 1 < n) (k : Fin n) : swp i hi (swp i hi k) = k := by
  obtain ⟨k, hk⟩ := k
  apply Fin.ext
  rcases (show k = i ∨ k = i + 1 ∨ (k ≠ i ∧ k ≠ i + 1) by omega) with h | h | ⟨h1, h2⟩
  · subst h; simp [swp]
  · subst h; simp [swp]
  · simp [swp, h1, h2]

def pperm : BraidWord n → Fin n → Fin n
  | .nil, k => k
  | .pos i hi w, k => pperm w (swp i hi k)
  | .neg i hi w, k => pperm w (swp i hi k)

theorem braidPerm_pos (i : ℕ) (hi : i + 1 < n) (w : BraidWord n) (k : Fin n) :
    braidPerm (.pos i hi w) k = swp i hi (braidPerm w k) := rfl

theorem braidPerm_neg (i : ℕ) (hi : i + 1 < n) (w : BraidWord n) (k : Fin n) :
    braidPerm (.neg i hi w) k = swp i hi (braidPerm w k) := rfl

theorem pperm_braidPerm (w : BraidWord n) (k : Fin n) : pperm w (braidPerm w k) = k := by
  induction w with
  | nil => rfl
  | pos i hi w ih => rw [braidPerm_pos]; show pperm w (swp i hi (swp i hi _)) = k; rw [swp_swp, ih]
  | neg i hi w ih => rw [braidPerm_neg]; show pperm w (swp i hi (swp i hi _)) = k; rw [swp_swp, ih]

theorem pperm_pure (w : BraidWord n) (hw : IsPureBraid w) (k : Fin n) : pperm w k = k := by
  have := pperm_braidPerm w k
  rwa [hw k] at this

theorem tens_hur (L : RankOneLocSys K n) (p : Fin n → Fin n) (f : Fin n → KLinEquiv V V)
    (i : ℕ) (hi : i + 1 < n) (k : Fin n) (x : V.Carrier) :
    (tensFam L (fun k => p (swp i hi k)) (hurFam f i hi) k).toFun x =
      (hurFam (tensFam L p f) i hi k).toFun x := by
  obtain ⟨k, hk⟩ := k
  rcases (show k = i ∨ k = i + 1 ∨ (k ≠ i ∧ k ≠ i + 1) by omega) with h | h | ⟨h1, h2⟩
  · subst h
    simp only [tensFam, hurFam, swp, if_true, scale_toFun, kl_comp_toFun, kl_symm_toFun,
      scale_invFun, kl_inv_smul, kl_smul, smul_smul]
    rw [sc_cancel _ _ (L.sc_ne_zero _)]
  · subst h
    simp [tensFam, hurFam, swp]
  · simp [tensFam, hurFam, swp, h1, h2]

theorem tens_hurInv (L : RankOneLocSys K n) (p : Fin n → Fin n) (f : Fin n → KLinEquiv V V)
    (i : ℕ) (hi : i + 1 < n) (k : Fin n) (x : V.Carrier) :
    (tensFam L (fun k => p (swp i hi k)) (hurInvFam f i hi) k).toFun x =
      (hurInvFam (tensFam L p f) i hi k).toFun x := by
  obtain ⟨k, hk⟩ := k
  rcases (show k = i ∨ k = i + 1 ∨ (k ≠ i ∧ k ≠ i + 1) by omega) with h | h | ⟨h1, h2⟩
  · subst h
    simp [tensFam, hurInvFam, swp]
  · subst h
    simp only [tensFam, hurInvFam, swp, if_true, scale_toFun, kl_comp_toFun, kl_symm_toFun,
      scale_invFun, kl_inv_smul, kl_smul, smul_smul, if_neg (show ¬ i + 1 = i by omega)]
    rw [sc_cancel' _ _ (L.sc_ne_zero _)]
  · simp [tensFam, hurInvFam, swp, h1, h2]

theorem tens_braid (L : RankOneLocSys K n) (w : BraidWord n) (V₀ Vw : LocSys K n)
    (h1 : BraidActionRel w V₀ Vw) :
    ∀ (Vt Vtw : LocSys K n), BraidActionRel w Vt Vtw →
      ∀ e : KLinEquiv V₀.V Vt.V, Cj e (tensFam L id V₀.mono) Vt.mono →
      ∃ e' : KLinEquiv Vw.V Vtw.V, Cj e' (tensFam L (pperm w) Vw.mono) Vtw.mono := by
  induction h1 with
  | nil hiso =>
    intro Vt Vtw h2 e he
    cases h2 with
    | nil hiso2 =>
      obtain ⟨f, hf⟩ := hiso
      obtain ⟨g, hg⟩ := hiso2
      exact ⟨_, Cj.comp (Cj.comp (Cj.tens (Cj.symm hf) L id) he) hg⟩
  | pos h ht ih =>
    intro Vt Vtw h2 e he
    cases h2 with
    | pos h2a h2b =>
      obtain ⟨e0, he0⟩ := ih _ _ h2a e he
      obtain ⟨e1, he1⟩ := ht
      obtain ⟨e2, he2⟩ := h2b
      refine ⟨_, Cj.comp (Cj.comp (Cj.congr_right (Cj.tens (Cj.symm he1) L _)
        (fun k x => tens_hur L _ _ _ _ k x)) (Cj.hur he0 _ _)) he2⟩
  | neg h ht ih =>
    intro Vt Vtw h2 e he
    cases h2 with
    | neg h2a h2b =>
      obtain ⟨e0, he0⟩ := ih _ _ h2a e he
      obtain ⟨e1, he1⟩ := ht
      obtain ⟨e2, he2⟩ := h2b
      refine ⟨_, Cj.comp (Cj.comp (Cj.congr_right (Cj.tens (Cj.symm he1) L _)
        (fun k x => tens_hurInv L _ _ _ _ k x)) (Cj.hurInv he0 _ _)) he2⟩

theorem part2ab :
    (∀ (K : FieldK) (n : Nat) (L : RankOneLocSys K n) (V : LocSys K n),
      ∃ W : LocSys K n, IsTensorRankOne L V W) ∧
    (∀ (K : FieldK) (n : Nat) (L : RankOneLocSys K n) (w : BraidWord n),
      IsPureBraid w →
      ∀ (V Vw Vt Vtw Vwt : LocSys K n),
        BraidActionRel w V Vw →
        IsTensorRankOne L Vw Vwt →
        IsTensorRankOne L V Vt →
        BraidActionRel w Vt Vtw →
        Nonempty (LocSysIso Vwt Vtw)) := by
  refine ⟨fun K n L V => ⟨tensLS L V, KLinEquiv.id _, fun k x => rfl⟩, ?_⟩
  intro K n L w hw V Vw Vt Vtw Vwt h1 h2 h3 h4
  obtain ⟨e, he⟩ := h2
  obtain ⟨et, het⟩ := h3
  obtain ⟨e', he'⟩ := tens_braid L w V Vw h1 Vt Vtw h4 et het
  have he'' : Cj e' (tensFam L id Vw.mono) Vtw.mono :=
    Cj.congr_left he' (fun k x => by simp only [tensFam, pperm_pure w hw]; rfl)
  exact iso_of_Cj _ (Cj.comp (Cj.symm (e := e) he) he'')

end tens

/-! ## Field automorphism twists -/

section twist
variable {K : FieldK} {n : ℕ}

def twE (τ : FieldAut K) {V W : KVec K} (e : KLinEquiv V W) :
    KLinEquiv (twistVec τ V) (twistVec τ W) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add := e.map_add
  map_smul := fun c x => e.map_smul (τ.invFun c) x

theorem hur_tw (τ : FieldAut K) (M : LocSys K n) (i : ℕ) (hi : i + 1 < n) (k : Fin n) (x) :
    (hurFam (twistLocSys τ M).mono i hi k).toFun x = (hurFam M.mono i hi k).toFun x := by
  unfold hurFam; split_ifs <;> rfl

theorem hurInv_tw (τ : FieldAut K) (M : LocSys K n) (i : ℕ) (hi : i + 1 < n) (k : Fin n) (x) :
    (hurInvFam (twistLocSys τ M).mono i hi k).toFun x = (hurInvFam M.mono i hi k).toFun x := by
  unfold hurInvFam; split_ifs <;> rfl

theorem part3a (τ : FieldAut K) (w : BraidWord n) (V Vw : LocSys K n)
    (h : BraidActionRel w V Vw) : BraidActionRel w (twistLocSys τ V) (twistLocSys τ Vw) := by
  induction h with
  | nil hiso =>
    obtain ⟨f, hf⟩ := hiso
    exact BraidActionRel.nil ⟨twE τ f, fun k x => hf k x⟩
  | pos h ht ih =>
    obtain ⟨e1, he1⟩ := ht
    refine BraidActionRel.pos ih ⟨twE τ e1, fun k x => ?_⟩
    show e1.toFun ((hurFam (twistLocSys τ _).mono _ _ k).toFun x) = _
    rw [hur_tw]
    exact he1 k x
  | neg h ht ih =>
    obtain ⟨e1, he1⟩ := ht
    refine BraidActionRel.neg ih ⟨twE τ e1, fun k x => ?_⟩
    show e1.toFun ((hurInvFam (twistLocSys τ _).mono _ _ k).toFun x) = _
    rw [hurInv_tw]
    exact he1 k x

end twist


/-! ## Concrete witnesses -/

section wit

abbrev fK (F : Type) [Field F] : FieldK where
  Carrier := F
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

abbrev vK (F : Type) [Field F] : KVec (fK F) where
  Carrier := F
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  one_smul := one_mul
  mul_smul := mul_assoc
  smul_add := mul_add
  add_smul := add_mul

def mulE {F : Type} [Field F] (s : F) (hs : s ≠ 0) : KLinEquiv (vK F) (vK F) where
  toFun := fun (x : F) => s * x
  invFun := fun (x : F) => s⁻¹ * x
  left_inv := fun x => inv_mul_cancel_left₀ hs x
  right_inv := fun x => mul_inv_cancel_left₀ hs x
  map_add := fun x y => mul_add s x y
  map_smul := fun c x => mul_left_comm s c x

abbrev sLS {F : Type} [Field F] (sc : Fin 3 → F) (hc : ∀ k, sc k ≠ 0)
    (hp : sc 0 * (sc 1 * sc 2) = 1) : LocSys (fK F) 3 where
  V := vK F
  mono := fun k => mulE (sc k) (hc k)
  prod_eq_id := fun x => by
    show sc 0 * (sc 1 * (sc 2 * x)) = x
    rw [← mul_assoc (sc 1), ← mul_assoc, hp, one_mul]

def scQ1 : Fin 3 → ℚ := ![1, 1, 1]
def scQ2 : Fin 3 → ℚ := ![2, 1/2, 1]
def scQ3 : Fin 3 → ℚ := ![1/2, 2, 1]

theorem scQ1_ne : ∀ k, scQ1 k ≠ 0 := by intro k; fin_cases k <;> simp [scQ1]
theorem scQ2_ne : ∀ k, scQ2 k ≠ 0 := by intro k; fin_cases k <;> norm_num [scQ2]
theorem scQ3_ne : ∀ k, scQ3 k ≠ 0 := by intro k; fin_cases k <;> norm_num [scQ3]

abbrev LQ1 : LocSys (fK ℚ) 3 := sLS scQ1 scQ1_ne (by show (1 : ℚ) * (1 * 1) = 1; norm_num)
abbrev LQ2 : LocSys (fK ℚ) 3 := sLS scQ2 scQ2_ne (by show (2 : ℚ) * (1/2 * 1) = 1; norm_num)
abbrev LQ3 : LocSys (fK ℚ) 3 := sLS scQ3 scQ3_ne (by show (1/2 : ℚ) * (2 * 1) = 1; norm_num)

def RQ : RankOneLocSys (fK ℚ) 3 where
  sc := scQ2
  sc_ne_zero := scQ2_ne
  prod_eq_one := by
    show (2 : ℚ) * ((1/2) * (1 * 1)) = 1
    norm_num

theorem part2c : ∃ (K : FieldK) (L : RankOneLocSys K 3) (V Vt Vtw Vwt : LocSys K 3),
      IsTensorRankOne L V Vt ∧
      IsHurwitzTwist 0 (by omega) Vt Vtw ∧
      (∃ Vw, IsHurwitzTwist 0 (by omega) V Vw ∧ IsTensorRankOne L Vw Vwt) ∧
      ¬ Nonempty (LocSysIso Vwt Vtw) := by
  have ht : IsTensorRankOne RQ LQ1 LQ2 := by
    refine ⟨KLinEquiv.id _, fun k x => ?_⟩
    show scQ2 k * (scQ1 k * x) = scQ2 k * x
    fin_cases k <;> simp [scQ1]
  refine ⟨fK ℚ, RQ, LQ1, LQ2, LQ3, LQ2, ht, ⟨KLinEquiv.id _, fun k x => ?_⟩,
    ⟨LQ1, ⟨KLinEquiv.id _, fun k x => ?_⟩, ht⟩, ?_⟩
  · obtain ⟨k, hk⟩ := k
    show (hurwitzMono LQ2 0 _ ⟨k, hk⟩).toFun x = scQ3 ⟨k, hk⟩ * x
    interval_cases k
    · show (2 : ℚ) * ((1/2) * ((2 : ℚ)⁻¹ * x)) = (1/2) * x
      ring
    · show (2 : ℚ) * x = 2 * x
      rfl
    · show (1 : ℚ) * x = 1 * x
      rfl
  · obtain ⟨k, hk⟩ := k
    show (hurwitzMono LQ1 0 _ ⟨k, hk⟩).toFun x = scQ1 ⟨k, hk⟩ * x
    interval_cases k
    · show (1 : ℚ) * (1 * ((1 : ℚ)⁻¹ * x)) = 1 * x
      ring
    · show (1 : ℚ) * x = 1 * x
      rfl
    · show (1 : ℚ) * x = 1 * x
      rfl
  · rintro ⟨⟨e, hcomm⟩⟩
    have h1 := hcomm 0 (e.invFun 1)
    have h2 := e.map_smul (2 : ℚ) (e.invFun 1)
    change e.toFun (2 * e.invFun 1) = (1/2 : ℚ) * e.toFun (e.invFun 1) at h1
    change e.toFun (2 * e.invFun 1) = (2 : ℚ) * e.toFun (e.invFun 1) at h2
    rw [e.right_inv] at h1 h2
    rw [h1] at h2
    norm_num at h2

noncomputable def conjAut : FieldAut (fK ℂ) where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_zero := map_zero (starRingEnd ℂ)
  map_one := map_one (starRingEnd ℂ)
  map_add := map_add (starRingEnd ℂ)
  map_mul := map_mul (starRingEnd ℂ)

def scC : Fin 3 → ℂ := ![Complex.I, -Complex.I, 1]

theorem scC_ne : ∀ k, scC k ≠ 0 := by
  intro k; fin_cases k <;> simp [scC, Complex.I_ne_zero]

noncomputable abbrev LC : LocSys (fK ℂ) 3 := sLS scC scC_ne (by
  show Complex.I * (-Complex.I * 1) = 1
  rw [mul_one, mul_neg, Complex.I_mul_I, neg_neg])

theorem part3b : ∃ (K : FieldK) (τ : FieldAut K) (V : LocSys K 3),
      ¬ Nonempty (LocSysIso (twistLocSys τ V) V) := by
  refine ⟨fK ℂ, conjAut, LC, ?_⟩
  rintro ⟨⟨e, hcomm⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, e.toFun y = 1 := ⟨e.invFun 1, e.right_inv 1⟩
  have h1 := hcomm 0 y
  have h2 := e.map_smul (-Complex.I) y
  change e.toFun (Complex.I * y) = Complex.I * e.toFun y at h1
  change e.toFun ((starRingEnd ℂ) (-Complex.I) * y) = (-Complex.I) * e.toFun y at h2
  rw [hy] at h1 h2
  rw [map_neg, Complex.conj_I, neg_neg, h1] at h2
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp [Complex.I_ne_zero] at this

end wit


/-! ## Convolution -/

section conv
variable {K : FieldK} {V W : KVec K} {m : ℕ}

def cterm (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m) (v : Fin m → V.Carrier)
    (r : Fin m) : V.Carrier :=
  if r.val < k.val then lam • ((A r).toFun (v r) + -v r)
  else if r = k then lam • (A r).toFun (v r)
  else (A r).toFun (v r) + -v r

def Sk (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m) (v : Fin m → V.Carrier) :
    V.Carrier := ∑ r, cterm lam A k v r

def Rk (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m) (v : Fin m → V.Carrier) :
    V.Carrier := ∑ r ∈ Finset.univ.erase k, cterm lam A k v r

def Gf (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m) (v : Fin m → V.Carrier) :
    Fin m → V.Carrier := fun j => if j = k then Sk lam A k v else v j

def amono (L : LocSys K (m + 1)) : Fin m → KLinEquiv L.V L.V :=
  fun r => L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩

theorem vecSum_eq (l : List V.Carrier) : vecSum V l = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.sum_cons, ← ih]; rfl

theorem conv_eq (lam : K.Carrier) (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier) :
    convStepFun lam L k v = Gf lam (amono L) k v := by
  funext j
  unfold convStepFun Gf
  split_ifs with h
  · rw [vecSum_eq, Sk, Fin.sum_univ_def]
    rfl
  · rfl

theorem cterm_self (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m)
    (v : Fin m → V.Carrier) : cterm lam A k v k = lam • (A k).toFun (v k) := by
  simp [cterm]

theorem Sk_split (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m)
    (v : Fin m → V.Carrier) : Sk lam A k v = lam • (A k).toFun (v k) + Rk lam A k v := by
  rw [Sk, Rk, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), cterm_self]

theorem Rk_congr (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m)
    (v w : Fin m → V.Carrier) (h : ∀ r, r ≠ k → v r = w r) : Rk lam A k v = Rk lam A k w := by
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.ne_of_mem_erase hr
  simp only [cterm, h r hr']

theorem cterm_add (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m)
    (v w : Fin m → V.Carrier) (r : Fin m) :
    cterm lam A k (fun r => v r + w r) r = cterm lam A k v r + cterm lam A k w r := by
  simp only [cterm, kl_add]
  split_ifs <;> module

theorem cterm_smul (lam c : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m)
    (v : Fin m → V.Carrier) (r : Fin m) :
    cterm lam A k (fun r => c • v r) r = c • cterm lam A k v r := by
  simp only [cterm, kl_smul]
  split_ifs <;> module

def Ginv (lam : K.Carrier) (A : Fin m → KLinEquiv V V) (k : Fin m) (w : Fin m → V.Carrier) :
    Fin m → V.Carrier :=
  fun j => if j = k then (A k).invFun (K.inv lam • (w k - Rk lam A k w)) else w j

def GE (lam : K.Carrier) (hlam : lam ≠ K.zero) (A : Fin m → KLinEquiv V V) (k : Fin m) :
    KLinEquiv (vecPow m V) (vecPow m V) where
  toFun := Gf lam A k
  invFun := Ginv lam A k
  left_inv := fun (v : Fin m → V.Carrier) => by
    funext j
    have hR : Rk lam A k (Gf lam A k v) = Rk lam A k v :=
      Rk_congr lam A k _ _ (fun r hr => by simp [Gf, hr])
    by_cases hj : j = k
    · subst hj
      simp only [Ginv, Gf, if_true, hR]
      rw [Sk_split, add_sub_cancel_right, smul_smul, K_inv_mul K lam hlam, one_smul, kl_left]
    · simp [Ginv, Gf, hj]
  right_inv := fun (w : Fin m → V.Carrier) => by
    funext j
    have hR : Rk lam A k (Ginv lam A k w) = Rk lam A k w :=
      Rk_congr lam A k _ _ (fun r hr => by simp [Ginv, hr])
    by_cases hj : j = k
    · subst hj
      simp only [Ginv, Gf, if_true, Sk_split, hR, kl_right, smul_smul,
        K_mul_inv K lam hlam, one_smul, sub_add_cancel]
    · simp [Ginv, Gf, hj]
  map_add := fun (v w : Fin m → V.Carrier) => by
    funext j
    show Gf lam A k (fun r => v r + w r) j = Gf lam A k v j + Gf lam A k w j
    by_cases hj : j = k
    · simp only [Gf, hj, if_true, Sk, cterm_add, Finset.sum_add_distrib]
    · simp only [Gf, hj, if_false]
  map_smul := fun c (v : Fin m → V.Carrier) => by
    funext j
    show Gf lam A k (fun r => c • v r) j = c • Gf lam A k v j
    by_cases hj : j = k
    · simp only [Gf, hj, if_true, Sk, cterm_smul, Finset.smul_sum]
    · simp only [Gf, hj, if_false]

@[simp] theorem GE_toFun (lam : K.Carrier) (hlam : lam ≠ K.zero) (A : Fin m → KLinEquiv V V)
    (k : Fin m) (v) : (GE lam hlam A k).toFun v = Gf lam A k v := rfl

/-- The convolution monodromy family on `m + 1` points. -/
def Gfam (lam : K.Carrier) (hlam : lam ≠ K.zero) (A : Fin m → KLinEquiv V V) :
    Fin (m + 1) → KLinEquiv (vecPow m V) (vecPow m V) := fun k =>
  if h : k.val < m then GE lam hlam A ⟨k.val, h⟩
  else (compList ((List.finRange m).map (GE lam hlam A))).symm

def convLS (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) : LocSys K (m + 1) where
  V := vecPow m L.V
  mono := Gfam lam hlam (amono L)
  prod_eq_id := fun x => by
    rw [List.finRange_succ_last, List.map_append, compList_append, List.map_map]
    have h1 : (Gfam lam hlam (amono L) ∘ Fin.castSucc) = GE lam hlam (amono L) := by
      funext r
      simp [Gfam]
    rw [h1]
    show (compList ((List.finRange m).map (GE lam hlam (amono L)))).toFun
      ((Gfam lam hlam (amono L) (Fin.last m)).toFun ((KLinEquiv.id _).toFun x)) = x
    simp [Gfam]

theorem conv_exists (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) :
    IsConvLocSys lam L (convLS lam hlam L) := by
  refine ⟨KLinEquiv.id _, fun k v => ?_⟩
  show convStepFun lam L k v = (Gfam lam hlam (amono L) _).toFun v
  rw [conv_eq]
  simp [Gfam]
  rfl

theorem convK_inv (lam : K.Carrier) (L : LocSys K (m + 1)) (k : Fin m)
    (v : Fin m → L.V.Carrier) (hv : convSubK L v) : convSubK L (convStepFun lam L k v) := by
  intro r
  rw [conv_eq]
  have hv' : ∀ r, (amono L r).toFun (v r) = v r := hv
  show (amono L r).toFun (Gf lam (amono L) k v r) = Gf lam (amono L) k v r
  by_cases hr : r = k
  · subst hr
    have : Sk lam (amono L) r v = lam • v r := by
      rw [Sk, Finset.sum_eq_single r]
      · rw [cterm_self, hv']
      · intro b _ hb
        simp [cterm, hb, hv']
      · simp
    simp only [Gf, if_true, this, kl_smul, hv']
  · simp only [Gf, if_neg hr]
    exact hv' r

end conv


/-! ## The braid conjugator -/

section phi
variable {K : FieldK} {V : KVec K} {m : ℕ}

def phi (A : Fin m → KLinEquiv V V) (I J : Fin m) (v : Fin m → V.Carrier) : Fin m → V.Carrier :=
  fun j => if j = I then (A I).toFun (v J) else if j = J then v I - ((A J).toFun (v J) - v J)
    else v j

def phiInv (A : Fin m → KLinEquiv V V) (I J : Fin m) (w : Fin m → V.Carrier) :
    Fin m → V.Carrier :=
  fun j => if j = I then w J + ((A J).toFun ((A I).invFun (w I)) - (A I).invFun (w I))
    else if j = J then (A I).invFun (w I) else w j

def phiE (A : Fin m → KLinEquiv V V) (I J : Fin m) (hIJ : I ≠ J) :
    KLinEquiv (vecPow m V) (vecPow m V) where
  toFun := phi A I J
  invFun := phiInv A I J
  left_inv := fun (v : Fin m → V.Carrier) => by
    funext j
    by_cases h1 : j = I
    · subst h1; simp [phi, phiInv, hIJ.symm]
    · by_cases h2 : j = J
      · subst h2; simp [phi, phiInv, hIJ, h1]
      · simp [phi, phiInv, h1, h2]
  right_inv := fun (w : Fin m → V.Carrier) => by
    funext j
    by_cases h1 : j = I
    · subst h1; simp [phi, phiInv, hIJ.symm]
    · by_cases h2 : j = J
      · subst h2; simp [phi, phiInv, hIJ, h1]
      · simp [phi, phiInv, h1, h2]
  map_add := fun (v w : Fin m → V.Carrier) => by
    funext j
    show phi A I J (fun r => v r + w r) j = phi A I J v j + phi A I J w j
    by_cases h1 : j = I
    · subst h1; simp [phi]
    · by_cases h2 : j = J
      · subst h2; simp [phi, h1]; abel
      · simp [phi, h1, h2]
  map_smul := fun c (v : Fin m → V.Carrier) => by
    funext j
    show phi A I J (fun r => c • v r) j = c • phi A I J v j
    by_cases h1 : j = I
    · subst h1; simp [phi]
    · by_cases h2 : j = J
      · subst h2; simp [phi, h1, smul_sub]
      · simp [phi, h1, h2]

@[simp] theorem phiE_toFun (A : Fin m → KLinEquiv V V) (I J : Fin m) (hIJ : I ≠ J) (v) :
    (phiE A I J hIJ).toFun v = phi A I J v := rfl

def RR (I J : Fin m) : Finset (Fin m) := (Finset.univ.erase I).erase J

theorem sum_split3 {X : Type} [AddCommMonoid X] (f : Fin m → X) (I J : Fin m) (hIJ : I ≠ J) :
    ∑ r, f r = f I + f J + ∑ r ∈ RR I J, f r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hIJ.symm, Finset.mem_univ J⟩), add_assoc]
  rfl

theorem mem_RR {I J r : Fin m} (h : r ∈ RR I J) : r ≠ I ∧ r ≠ J := by
  simp only [RR, Finset.mem_erase] at h
  exact ⟨h.2.1, h.1⟩

theorem Q_congr (lam : K.Carrier) (A B : Fin m → KLinEquiv V V) (I J k k' : Fin m)
    (u v : Fin m → V.Carrier)
    (hB : ∀ r ∈ RR I J, ∀ x, (B r).toFun x = (A r).toFun x)
    (hu : ∀ r ∈ RR I J, u r = v r)
    (hk : ∀ r ∈ RR I J, (r.val < k.val ↔ r.val < k'.val) ∧ (r = k ↔ r = k')) :
    ∑ r ∈ RR I J, cterm lam B k u r = ∑ r ∈ RR I J, cterm lam A k' v r := by
  apply Finset.sum_congr rfl
  intro r hr
  simp only [cterm, hB r hr, hu r hr, (hk r hr).1, (hk r hr).2]

variable (lam : K.Carrier) (A B : Fin m → KLinEquiv V V) (I J : Fin m)
  (hIJ : J.val = I.val + 1)
  (hBI : ∀ x, (B I).toFun x = (A I).toFun ((A J).toFun ((A I).invFun x)))
  (hBJ : ∀ x, (B J).toFun x = (A I).toFun x)
  (hBr : ∀ r ∈ RR I J, ∀ x, (B r).toFun x = (A r).toFun x)
include hIJ hBI hBJ hBr

theorem phi_a (k : Fin m) (hkI : k ≠ I) (hkJ : k ≠ J) (v : Fin m → V.Carrier) :
    phi A I J (Gf lam A k v) = Gf lam B k (phi A I J v) := by
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  have hlt : I.val < k.val ↔ J.val < k.val := by
    constructor
    · intro h
      have : k.val ≠ J.val := fun h' => hkJ (Fin.ext h')
      omega
    · intro h; omega
  funext j
  by_cases h1 : j = I
  · subst h1; simp [phi, Gf, hkI.symm, hkJ.symm]
  · by_cases h2 : j = J
    · subst h2; simp [phi, Gf, hkI.symm, hkJ.symm, h1]
    · by_cases h3 : j = k
      · subst h3
        simp only [phi, Gf, h1, h2, if_true, if_false]
        rw [Sk, Sk, sum_split3 _ I J hne, sum_split3 _ I J hne,
          Q_congr lam A B I J j j (phi A I J v) v hBr
            (fun r hr => by simp [phi, (mem_RR hr).1, (mem_RR hr).2]) (fun r _ => ⟨Iff.rfl, Iff.rfl⟩)]
        congr 1
        simp only [cterm, phi, hkI.symm, hkJ.symm, if_true, if_false, hne.symm, hne, hBI, hBJ,
          kl_left, kl_sub, kl_add, kl_neg]
        by_cases hc : I.val < j.val
        · have hc' : J.val < j.val := hlt.mp hc
          simp only [hc, hc', if_true]
          module
        · have hc' : ¬ J.val < j.val := fun h => hc (hlt.mpr h)
          simp only [hc, hc', if_false]
          abel
      · simp [phi, Gf, h1, h2, h3]

theorem phi_b (v : Fin m → V.Carrier) :
    phi A I J (Gf lam A I v) = Gf lam B J (phi A I J v) := by
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  funext j
  by_cases h1 : j = I
  · subst h1; simp [phi, Gf, hne, hne.symm]
  · by_cases h2 : j = J
    · subst h2
      simp only [phi, Gf, h1, hne, hne.symm, if_true, if_false]
      rw [Sk, Sk, sum_split3 _ I j hne, sum_split3 _ I j hne,
        Q_congr lam A B I j j I (phi A I j v) v hBr
          (fun r hr => by simp [phi, (mem_RR hr).1, (mem_RR hr).2])
          (fun r hr => by
            have := mem_RR hr
            refine ⟨?_, ⟨fun h => absurd h this.2, fun h => absurd h this.1⟩⟩
            have h5 : r.val ≠ I.val := fun h' => this.1 (Fin.ext h')
            omega)]
      have hlt : I.val < j.val := by omega
      have hlt' : ¬ j.val < I.val := by omega
      simp only [cterm, phi, hne, hne.symm, if_true, if_false, hlt, hlt', lt_irrefl, hBI, hBJ,
        kl_left, kl_sub, kl_add, kl_neg, kl_smul]
      module
    · simp [phi, Gf, h1, h2]

theorem phi_c (w : Fin m → V.Carrier) :
    phi A I J (Gf lam A I (Gf lam A J w)) = Gf lam B I (phi A I J (Gf lam A I w)) := by
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  have hlt : I.val < J.val := by omega
  have hlt' : ¬ J.val < I.val := by omega
  have hQ : ∀ (u : Fin m → V.Carrier) (C : Fin m → KLinEquiv V V),
      (∀ r ∈ RR I J, ∀ x, (C r).toFun x = (A r).toFun x) →
      (∀ r ∈ RR I J, u r = w r) → ∀ k ∈ ({I, J} : Finset (Fin m)),
      ∑ r ∈ RR I J, cterm lam C k u r = ∑ r ∈ RR I J, cterm lam A I w r := by
    intro u C hC hu k hk
    apply Q_congr lam A C I J k I u w hC hu
    intro r hr
    have := mem_RR hr
    have h5 : r.val ≠ I.val := fun h' => this.1 (Fin.ext h')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk <;> subst hk
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · refine ⟨by omega, ⟨fun h => absurd h this.2, fun h => absurd h this.1⟩⟩
  have hAr : ∀ r ∈ RR I J, ∀ x, (A r).toFun x = (A r).toFun x := fun _ _ _ => rfl
  set Q := ∑ r ∈ RR I J, cterm lam A I w r with hQdef
  have hSI : Sk lam A I w = lam • (A I).toFun (w I) + ((A J).toFun (w J) + -w J) + Q := by
    rw [Sk, sum_split3 _ I J hne, ← hQdef]
    simp only [cterm, lt_irrefl, if_true, if_false, hlt', hne.symm]
  have hSJ : Sk lam A J w = lam • ((A I).toFun (w I) + -w I) + lam • (A J).toFun (w J) + Q := by
    rw [Sk, sum_split3 _ I J hne, hQ w A hAr (fun _ _ => rfl) J (by simp)]
    simp only [cterm, lt_irrefl, if_true, if_false, hlt, hne]
  funext j
  by_cases h1 : j = I
  · subst h1
    simp only [phi, Gf, hne, hne.symm, if_true, if_false]
    rw [hSJ, Sk, sum_split3 _ j J hne, hQ _ B hBr ?hu j (by simp)]
    case hu =>
      intro r hr
      simp [phi, Gf, (mem_RR hr).1, (mem_RR hr).2]
    simp only [cterm, phi, Gf, hne, hne.symm, if_true, if_false, lt_irrefl, hlt', hBI, hBJ,
      hSI, kl_left, kl_sub, kl_add, kl_neg, kl_smul]
    module
  · by_cases h2 : j = J
    · subst h2
      simp only [phi, Gf, hne, hne.symm, h1, if_true, if_false]
      rw [Sk, sum_split3 _ I j hne, hQ _ A hAr ?hu I (by simp)]
      case hu =>
        intro r hr
        simp [Gf, (mem_RR hr).1, (mem_RR hr).2]
      simp only [cterm, Gf, hne, hne.symm, if_true, if_false, lt_irrefl, hlt', hSI, hSJ]
      abel
    · simp [phi, Gf, h1, h2]

end phi


/-! ## Assembling the convolution part -/

section final
variable {K : FieldK} {m : ℕ}

theorem compList_cj {n : ℕ} {V W : KVec K} (P : Fin n → Prop) (e : KLinEquiv V W)
    (f : Fin n → KLinEquiv V V) (g : Fin n → KLinEquiv W W) (h : CjOn P e f g) :
    ∀ (l : List (Fin n)), (∀ k ∈ l, P k) → ∀ y,
      e.toFun ((compList (l.map f)).toFun y) = (compList (l.map g)).toFun (e.toFun y) := by
  intro l
  induction l with
  | nil => intro _ y; rfl
  | cons a t ih =>
    intro hl y
    simp only [List.map_cons, compList_cons]
    rw [h a (hl a List.mem_cons_self), ih (fun k hk => hl k (List.mem_cons_of_mem a hk))]

theorem prod_last (M : LocSys K (m + 1)) (y : M.V.Carrier) :
    (compList (((List.finRange m).map Fin.castSucc).map M.mono)).toFun
      ((M.mono (Fin.last m)).toFun y) = y := by
  have := M.prod_eq_id y
  rw [List.finRange_succ_last, List.map_append, compList_append] at this
  exact this

theorem cj_last {M N : LocSys K (m + 1)} (e : KLinEquiv M.V N.V)
    (h : CjOn (fun k => k.val < m) e M.mono N.mono) : Cj e M.mono N.mono := by
  intro k x
  by_cases hk : k.val < m
  · exact h k hk x
  · have hk' : k = Fin.last m := Fin.ext (by simp; omega)
    subst hk'
    have hl : ∀ k ∈ (List.finRange m).map Fin.castSucc, (fun k : Fin (m + 1) => k.val < m) k := by
      intro k hk
      simp only [List.mem_map] at hk
      obtain ⟨a, _, rfl⟩ := hk
      simp
    apply kl_inj (compList (((List.finRange m).map Fin.castSucc).map N.mono))
    rw [prod_last N, ← compList_cj _ e M.mono N.mono h _ hl, prod_last M]

def powE {V W : KVec K} (e : KLinEquiv V W) : KLinEquiv (vecPow m V) (vecPow m W) where
  toFun := fun v j => e.toFun (v j)
  invFun := fun w j => e.invFun (w j)
  left_inv := fun v => funext fun j => e.left_inv (v j)
  right_inv := fun w => funext fun j => e.right_inv (w j)
  map_add := fun v w => funext fun j => e.map_add (v j) (w j)
  map_smul := fun c v => funext fun j => e.map_smul c (v j)

def klHom {V W : KVec K} (e : KLinEquiv V W) : V.Carrier →+ W.Carrier where
  toFun := e.toFun
  map_zero' := kl_zero e
  map_add' := kl_add e

theorem conv_tr (lam : K.Carrier) (M N : LocSys K (m + 1)) (e : KLinEquiv M.V N.V)
    (h : Cj e M.mono N.mono) (k : Fin m) (v : Fin m → M.V.Carrier) :
    (fun j => e.toFun (Gf lam (amono M) k v j)) = Gf lam (amono N) k (fun j => e.toFun (v j)) := by
  funext j
  by_cases hj : j = k
  · simp only [Gf, hj, if_true, Sk]
    rw [show e.toFun (∑ r, cterm lam (amono M) k v r) = ∑ r, e.toFun (cterm lam (amono M) k v r)
      from map_sum (klHom e) _ _]
    apply Finset.sum_congr rfl
    intro r _
    have hr : ∀ x, e.toFun ((amono M r).toFun x) = (amono N r).toFun (e.toFun x) := h _
    simp only [cterm]
    split_ifs <;> simp [hr]
  · simp [Gf, hj]

theorem Gfam_lt (lam : K.Carrier) (hlam : lam ≠ K.zero) {V : KVec K} (A : Fin m → KLinEquiv V V)
    (k : Fin (m + 1)) (h : k.val < m) : Gfam lam hlam A k = GE lam hlam A ⟨k.val, h⟩ := dif_pos h

theorem Gfam_tr (lam : K.Carrier) (hlam : lam ≠ K.zero) (M N : LocSys K (m + 1))
    (e : KLinEquiv M.V N.V) (h : Cj e M.mono N.mono) :
    CjOn (fun k => k.val < m) (powE e) (Gfam lam hlam (amono M)) (Gfam lam hlam (amono N)) := by
  intro k hk v
  rw [Gfam_lt _ _ _ k hk, Gfam_lt _ _ _ k hk]
  exact conv_tr lam M N e h _ v

theorem Gfam_conv (lam : K.Carrier) (hlam : lam ≠ K.zero) (L C : LocSys K (m + 1))
    (e : KLinEquiv (vecPow m L.V) C.V)
    (h : ∀ (k : Fin m) (v : Fin m → L.V.Carrier),
      e.toFun (convStepFun lam L k v) =
        (C.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun (e.toFun v)) :
    CjOn (fun k => k.val < m) e (Gfam lam hlam (amono L)) C.mono := by
  intro k hk (v : Fin m → L.V.Carrier)
  rw [Gfam_lt _ _ _ k hk]
  have := h ⟨k.val, hk⟩ v
  rw [conv_eq] at this
  exact this

end final


section phiIff
variable {K : FieldK} {V : KVec K} {m : ℕ}
variable (lam : K.Carrier) (A B : Fin m → KLinEquiv V V) (I J : Fin m)
  (hIJ : J.val = I.val + 1)
  (hBI : ∀ x, (B I).toFun x = (A I).toFun ((A J).toFun ((A I).invFun x)))
  (hBJ : ∀ x, (B J).toFun x = (A I).toFun x)
  (hBr : ∀ r ∈ RR I J, ∀ x, (B r).toFun x = (A r).toFun x)
include hIJ hBI hBJ hBr

theorem phi_K (v : Fin m → V.Carrier) :
    (∀ r, (B r).toFun (phi A I J v r) = phi A I J v r) ↔ (∀ r, (A r).toFun (v r) = v r) := by
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  have hR : ∀ r, r ≠ I → r ≠ J → r ∈ RR I J := fun r h1 h2 => by
    simp [RR, h1, h2]
  constructor
  · intro h
    have hJ : (A J).toFun (v J) = v J := by
      have := h I
      simp only [phi, if_true, hBI, kl_left] at this
      exact kl_inj _ this
    have hI : (A I).toFun (v I) = v I := by
      have := h J
      simp only [phi, if_true, hne.symm, if_false, hBJ, hJ, sub_self, sub_zero] at this
      exact this
    intro r
    by_cases h1 : r = I
    · subst h1; exact hI
    · by_cases h2 : r = J
      · subst h2; exact hJ
      · have := h r
        simp only [phi, h1, h2, if_false, hBr r (hR r h1 h2)] at this
        exact this
  · intro h r
    by_cases h1 : r = I
    · subst h1; simp only [phi, if_true, hBI, kl_left, h J]
    · by_cases h2 : r = J
      · subst h2
        simp only [phi, if_true, hne.symm, if_false, hBJ, h r, sub_self, sub_zero, h I]
      · simp only [phi, h1, h2, if_false, hBr r (hR r h1 h2)]
        exact h r

theorem phi_L (hlam : lam ≠ K.zero) (v : Fin m → V.Carrier) :
    (∀ k, Gf lam B k (phi A I J v) = phi A I J v) ↔ (∀ k, Gf lam A k v = v) := by
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  have pinj : ∀ x y, phi A I J x = phi A I J y → x = y := fun x y h =>
    kl_inj (phiE A I J hne) h
  have ginj : ∀ x y, Gf lam A I x = Gf lam A I y → x = y := fun x y h =>
    kl_inj (GE lam hlam A I) h
  constructor
  · intro h
    have hI : Gf lam A I v = v := by
      apply pinj
      rw [phi_b lam A B I J hIJ hBI hBJ hBr]
      exact h J
    intro k
    by_cases h1 : k = I
    · rw [h1]; exact hI
    · by_cases h2 : k = J
      · rw [h2]
        apply ginj
        rw [hI]
        apply pinj
        rw [phi_c lam A B I J hIJ hBI hBJ hBr, hI]
        exact h I
      · apply pinj
        rw [phi_a lam A B I J hIJ hBI hBJ hBr k h1 h2]
        exact h k
  · intro h k
    by_cases h1 : k = I
    · rw [h1]
      have := phi_c lam A B I J hIJ hBI hBJ hBr v
      rw [h J, h I] at this
      exact this.symm
    · by_cases h2 : k = J
      · rw [h2]
        rw [← phi_b lam A B I J hIJ hBI hBJ hBr, h I]
      · rw [← phi_a lam A B I J hIJ hBI hBJ hBr k h1 h2, h k]

end phiIff


section part4
variable {K : FieldK}

theorem part4d (m i : Nat) (hi : i + 1 < m) (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L L' C C_tw C' : LocSys K (m + 1))
    (h1 : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) L L')
    (h2 : IsConvLocSys lam L C)
    (h3 : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) C C_tw)
    (h4 : IsConvLocSys lam L' C') :
    Nonempty (LocSysIso C_tw C') ∧
        ∃ Φ : KLinEquiv (vecPow m L.V) (vecPow m L'.V),
          (∀ v, convSubK L v ↔ convSubK L' (Φ.toFun v)) ∧
          (∀ v, convSubL lam L v ↔ convSubL lam L' (Φ.toFun v)) := by
  have hi' : i + 1 < m + 1 := Nat.lt_trans hi (Nat.lt_succ_self m)
  have hi0 : i < m := by omega
  let L'' := hurLS L i hi'
  let A := amono L
  let B : Fin m → KLinEquiv L.V L.V := amono L''
  let I : Fin m := ⟨i, hi0⟩
  let J : Fin m := ⟨i + 1, hi⟩
  have hIJ : J.val = I.val + 1 := rfl
  have hne : I ≠ J := fun h => by rw [h] at hIJ; omega
  have hBI : ∀ x, (B I).toFun x = (A I).toFun ((A J).toFun ((A I).invFun x)) := by
    intro x
    simp [B, A, I, J, amono, L'', hurLS, hurFam]
  have hBJ : ∀ x, (B J).toFun x = (A I).toFun x := by
    intro x
    simp [B, A, I, J, amono, L'', hurLS, hurFam]
  have hBr : ∀ r ∈ RR I J, ∀ x, (B r).toFun x = (A r).toFun x := by
    intro r hr x
    have := mem_RR hr
    have h5 : r.val ≠ i := fun h' => this.1 (Fin.ext h')
    have h6 : r.val ≠ i + 1 := fun h' => this.2 (Fin.ext h')
    simp [B, A, amono, L'', hurLS, hurFam, h5, h6]
  obtain ⟨eL, heL⟩ := h1
  obtain ⟨eC, heC⟩ := h2
  obtain ⟨eT, heT⟩ := h3
  obtain ⟨eC', heC'⟩ := h4
  have heL' : Cj eL L''.mono L'.mono := heL
  have hphi : CjOn (fun k : Fin (m + 1) => k.val < m) (phiE A I J hne)
      (hurFam (Gfam lam hlam A) i hi') (Gfam lam hlam B) := by
    intro k hk x
    rw [Gfam_lt _ _ B k hk]
    obtain ⟨k, hk0⟩ := k
    simp only at hk
    rcases (show k = i ∨ k = i + 1 ∨ (k ≠ i ∧ k ≠ i + 1) by omega) with h | h | ⟨h1, h2⟩
    · subst h
      unfold hurFam
      simp only [if_true, kl_comp_toFun, kl_symm_toFun]
      rw [Gfam_lt _ _ _ _ hi0, Gfam_lt _ _ _ _ hi]
      have hx : Gf lam A I (Ginv lam A I x) = x := (GE lam hlam A I).right_inv x
      show phi A I J (Gf lam A I (Gf lam A J (Ginv lam A I x))) = Gf lam B I (phi A I J x)
      rw [phi_c lam A B I J hIJ hBI hBJ hBr, hx]
    · subst h
      unfold hurFam
      simp only [if_true, show ¬ (i + 1 = i) by omega, if_false]
      rw [Gfam_lt _ _ _ _ hi0]
      exact phi_b lam A B I J hIJ hBI hBJ hBr x
    · unfold hurFam
      simp only [h1, h2, if_false]
      rw [Gfam_lt _ _ _ _ hk]
      exact phi_a lam A B I J hIJ hBI hBJ hBr ⟨k, hk⟩ (fun h => h1 (congrArg Fin.val h))
        (fun h => h2 (congrArg Fin.val h)) x
  have s1 := Gfam_conv lam hlam L C eC heC
  have s2 := CjOn.hur s1 i hi' (show i < m from hi0) (show i + 1 < m from hi)
  have s3 : CjOn (fun k : Fin (m + 1) => k.val < m) eT (hurFam C.mono i hi') C_tw.mono :=
    Cj.on heT
  have s5 := Gfam_tr lam hlam L'' L' eL heL'
  have s6 := Gfam_conv lam hlam L' C' eC' heC'
  have total := CjOn.comp (CjOn.comp (CjOn.comp (CjOn.comp s3.symm s2.symm) hphi) s5) s6
  refine ⟨⟨⟨_, cj_last _ total⟩⟩, (powE eL).comp (phiE A I J hne), ?_, ?_⟩
  · intro (v : Fin m → L.V.Carrier)
    have hL' : ∀ (u : Fin m → L.V.Carrier),
        convSubK L' ((powE eL).toFun u) ↔ ∀ r, (B r).toFun (u r) = u r := by
      intro u
      constructor
      · intro h r
        apply kl_inj eL
        have := h r
        have h7 := heL' ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ (u r)
        exact h7.trans this
      · intro h r
        have h7 := heL' ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ (u r)
        exact h7.symm.trans (congrArg eL.toFun (h r))
    show convSubK L v ↔ convSubK L' ((powE eL).toFun (phi A I J v))
    rw [hL', phi_K A B I J hIJ hBI hBJ hBr]
    rfl
  · intro (v : Fin m → L.V.Carrier)
    have hS : ∀ (M : LocSys K (m + 1)) (u : Fin m → M.V.Carrier),
        convSubL lam M u ↔ ∀ k, Gf lam (amono M) k u = u := by
      intro M u
      simp only [convSubL, conv_eq]
    have hL' : ∀ (u : Fin m → L.V.Carrier),
        convSubL lam L' ((powE eL).toFun u) ↔ ∀ k, Gf lam B k u = u := by
      intro u
      have htr : ∀ k, (fun j => eL.toFun (Gf lam B k u j)) =
          Gf lam (amono L') k (fun j => eL.toFun (u j)) := fun k => conv_tr lam L'' L' eL heL' k u
      show (∀ k, convStepFun lam L' k (fun j => eL.toFun (u j)) = fun j => eL.toFun (u j)) ↔ _
      simp only [conv_eq]
      constructor
      · intro h k
        have := h k
        rw [← htr k] at this
        funext j
        exact kl_inj eL (congrFun this j)
      · intro h k
        rw [← htr k, h k]
    show convSubL lam L v ↔ convSubL lam L' ((powE eL).toFun (phi A I J v))
    rw [hL', phi_L lam A B I J hIJ hBI hBJ hBr hlam]
    exact hS L v

end part4

end OMA.X446

theorem OMA.solution : type_of% @OMA.S_mo_446416.main := by
  obtain ⟨p1a, p1b, p1c⟩ := OMA.X446.part1
  obtain ⟨p2a, p2b⟩ := OMA.X446.part2ab
  refine ⟨p1a, p1b, p1c, p2a, p2b, OMA.X446.part2c, ?_, OMA.X446.part3b, ?_, ?_⟩
  · intro K n τ w V Vw h
    exact OMA.X446.part3a τ w V Vw h
  · intro K m lam hlam L
    refine ⟨⟨OMA.X446.convLS lam hlam L, OMA.X446.conv_exists lam hlam L⟩,
      fun k v hv => OMA.X446.convK_inv lam L k v hv, ?_⟩
    intro k v hv
    rw [hv k]
    exact hv
  · intro K m i hi lam hlam L L' C C_tw C' h1 h2 h3 h4
    exact OMA.X446.part4d m i hi lam hlam L L' C C_tw C' h1 h2 h3 h4
