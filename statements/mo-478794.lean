import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_478794

/-!
# Morita Equivalence for the Hyperoctahedral Group `W_n` (mo-478794)

Over any commutative ring `R` in which `2` is invertible, the category of
`R[W_n]`-modules (where `W_n = (Z/2Z)^n ⋊ S_n` is the hyperoctahedral group
of signed permutations) is equivalent to the product category
`∏_{i=0}^n Mod(R[S_i × S_{n-i}])` (Dipper–James 1992, Theorem 4.18 at `q = 1`).

Explicitly, the image of a `W_n`-module `U` in `Mod(R[S_i × S_{n-i}])` is the
simultaneous eigenspace
  `e_{i, n-i} U = { u ∈ U | s_j · u = +u for j < i, s_j · u = -u for j ≥ i }`
equipped with the restricted action of the Young subgroup `S_i × S_{n-i} ≤ S_n ≤ W_n`.
-/

/-- Commutative unital ring. -/
structure RingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Invertibility of `2 = 1 + 1` in `R`. -/
def HasHalf (R : RingData) : Prop :=
  ∃ half : R.Carrier, R.add half half = R.one

/-- The hyperoctahedral group `W_n = (Z/2Z)^n ⋊ S_n` of signed permutations.
An element `(sgn, perm)` acts on basis vectors by `e_j ↦ (-1)^(sgn (perm j)) e_{perm j}`. -/
structure HyperOct (n : Nat) where
  sgn : Fin n → Bool
  perm : Equiv.Perm (Fin n)

def hyperOne (n : Nat) : HyperOct n :=
  ⟨fun _ => false, Equiv.refl (Fin n)⟩

def hyperMul {n : Nat} (x y : HyperOct n) : HyperOct n :=
  ⟨fun k => xor (x.sgn k) (y.sgn (x.perm.symm k)), y.perm.trans x.perm⟩

def hyperInv {n : Nat} (x : HyperOct n) : HyperOct n :=
  ⟨fun k => x.sgn (x.perm k), x.perm.symm⟩

/-- The `j`-th sign-flip generator `s_j ∈ W_n`. -/
def signGen {n : Nat} (j : Fin n) : HyperOct n :=
  ⟨fun k => decide (k = j), Equiv.refl (Fin n)⟩

/-- Embedding of `S_n` into `W_n`. -/
def permEmbed {n : Nat} (π : Equiv.Perm (Fin n)) : HyperOct n :=
  ⟨fun _ => false, π⟩

/-- The Young subgroup `S_i × S_{n-i}` for `i : Fin (n + 1)`. -/
structure YoungGroup (n : Nat) (i : Fin (n + 1)) where
  left : Equiv.Perm (Fin i.val)
  right : Equiv.Perm (Fin (n - i.val))

def youngOne (n : Nat) (i : Fin (n + 1)) : YoungGroup n i :=
  ⟨Equiv.refl _, Equiv.refl _⟩

def youngMul {n : Nat} {i : Fin (n + 1)} (x y : YoungGroup n i) : YoungGroup n i :=
  ⟨y.left.trans x.left, y.right.trans x.right⟩

def youngPermFwd {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) (j : Fin n) : Fin n :=
  if h : j.val < i.val then
    ⟨(g.left ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (g.left ⟨j.val, h⟩).isLt (Nat.le_of_lt_succ i.isLt)⟩
  else
    ⟨i.val + (g.right ⟨j.val - i.val, by omega⟩).val, by
      have hr := (g.right ⟨j.val - i.val, by omega⟩).isLt
      have hi := Nat.le_of_lt_succ i.isLt
      omega⟩

def youngPermInv {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) (j : Fin n) : Fin n :=
  youngPermFwd ⟨g.left.symm, g.right.symm⟩ j

/-- Canonical embedding `S_i × S_{n-i} ↪ S_n`. -/
def youngPerm {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) : Equiv.Perm (Fin n) where
  toFun := youngPermFwd g
  invFun := youngPermInv g
  left_inv j := by
    dsimp only [youngPermInv, youngPermFwd]
    by_cases h : j.val < i.val
    · rw [dif_pos h]
      have h1 : (g.left ⟨j.val, h⟩).val < i.val := (g.left ⟨j.val, h⟩).isLt
      rw [dif_pos h1]
      apply Fin.ext; dsimp only
      exact congrArg Fin.val (g.left.symm_apply_apply ⟨j.val, h⟩)
    · rw [dif_neg h]
      have h1 : ¬ (i.val + (g.right ⟨j.val - i.val, by omega⟩).val < i.val) := by omega
      rw [dif_neg h1]
      apply Fin.ext; dsimp only
      have hfin : (⟨i.val + (g.right ⟨j.val - i.val, by omega⟩).val - i.val, by omega⟩ : Fin (n - i.val)) =
          g.right ⟨j.val - i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hinv := congrArg Fin.val (g.right.symm_apply_apply ⟨j.val - i.val, by omega⟩)
      rw [hfin, hinv]; dsimp only; omega
  right_inv j := by
    dsimp only [youngPermInv, youngPermFwd]
    by_cases h : j.val < i.val
    · rw [dif_pos h]
      have h1 : (g.left.symm ⟨j.val, h⟩).val < i.val := (g.left.symm ⟨j.val, h⟩).isLt
      rw [dif_pos h1]
      apply Fin.ext; dsimp only
      exact congrArg Fin.val (g.left.apply_symm_apply ⟨j.val, h⟩)
    · rw [dif_neg h]
      have h1 : ¬ (i.val + (g.right.symm ⟨j.val - i.val, by omega⟩).val < i.val) := by omega
      rw [dif_neg h1]
      apply Fin.ext; dsimp only
      have hfin : (⟨i.val + (g.right.symm ⟨j.val - i.val, by omega⟩).val - i.val, by omega⟩ : Fin (n - i.val)) =
          g.right.symm ⟨j.val - i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hinv := congrArg Fin.val (g.right.apply_symm_apply ⟨j.val - i.val, by omega⟩)
      rw [hfin, hinv]; dsimp only; omega

/-- Canonical embedding `S_i × S_{n-i} ↪ W_n`. -/
def youngEmbed {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) : HyperOct n :=
  permEmbed (youngPerm g)

/-- Left `R[W_n]`-module. -/
structure WMod (R : RingData) (n : Nat) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  act : HyperOct n → Carrier → Carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_left_neg : ∀ u, add (neg u) u = zero
  smul_add : ∀ r u v, smul r (add u v) = add (smul r u) (smul r v)
  add_smul : ∀ r s u, smul (R.add r s) u = add (smul r u) (smul s u)
  mul_smul : ∀ r s u, smul (R.mul r s) u = smul r (smul s u)
  one_smul : ∀ u, smul R.one u = u
  act_one : ∀ u, act (hyperOne n) u = u
  act_mul : ∀ g h u, act (hyperMul g h) u = act g (act h u)
  act_add : ∀ g u v, act g (add u v) = add (act g u) (act g v)
  act_smul : ∀ g r u, act g (smul r u) = smul r (act g u)

/-- Morphism of `R[W_n]`-modules. -/
structure WModHom {R : RingData} {n : Nat} (U V : WMod R n) where
  toFun : U.Carrier → V.Carrier
  map_add : ∀ u v, toFun (U.add u v) = V.add (toFun u) (toFun v)
  map_smul : ∀ r u, toFun (U.smul r u) = V.smul r (toFun u)
  map_act : ∀ g u, toFun (U.act g u) = V.act g (toFun u)

def wModHomId {R : RingData} {n : Nat} (U : WMod R n) : WModHom U U where
  toFun u := u
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

def wModHomComp {R : RingData} {n : Nat} {U V W : WMod R n}
    (f : WModHom V W) (g : WModHom U V) : WModHom U W where
  toFun u := f.toFun (g.toFun u)
  map_add u v := by rw [g.map_add, f.map_add]
  map_smul r u := by rw [g.map_smul, f.map_smul]
  map_act x u := by rw [g.map_act, f.map_act]

/-- Left `R[S_i × S_{n-i}]`-module. -/
structure YoungMod (R : RingData) (n : Nat) (i : Fin (n + 1)) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  act : YoungGroup n i → Carrier → Carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_left_neg : ∀ u, add (neg u) u = zero
  smul_add : ∀ r u v, smul r (add u v) = add (smul r u) (smul r v)
  add_smul : ∀ r s u, smul (R.add r s) u = add (smul r u) (smul s u)
  mul_smul : ∀ r s u, smul (R.mul r s) u = smul r (smul s u)
  one_smul : ∀ u, smul R.one u = u
  act_one : ∀ u, act (youngOne n i) u = u
  act_mul : ∀ g h u, act (youngMul g h) u = act g (act h u)
  act_add : ∀ g u v, act g (add u v) = add (act g u) (act g v)
  act_smul : ∀ g r u, act g (smul r u) = smul r (act g u)

/-- Morphism of `R[S_i × S_{n-i}]`-modules. -/
structure YoungModHom {R : RingData} {n : Nat} {i : Fin (n + 1)}
    (U V : YoungMod R n i) where
  toFun : U.Carrier → V.Carrier
  map_add : ∀ u v, toFun (U.add u v) = V.add (toFun u) (toFun v)
  map_smul : ∀ r u, toFun (U.smul r u) = V.smul r (toFun u)
  map_act : ∀ g u, toFun (U.act g u) = V.act g (toFun u)

/-- Object of the product category `∏_{i=0}^n Mod(R[S_i × S_{n-i}])`. -/
def YoungModFamily (R : RingData) (n : Nat) : Type 1 :=
  (i : Fin (n + 1)) → YoungMod R n i

/-- Morphism in the product category `∏_{i=0}^n Mod(R[S_i × S_{n-i}])`. -/
def YoungModFamilyHom {R : RingData} {n : Nat} (U V : YoungModFamily R n) : Type :=
  (i : Fin (n + 1)) → YoungModHom (U i) (V i)

def youngFamHomId {R : RingData} {n : Nat} (U : YoungModFamily R n) : YoungModFamilyHom U U :=
  fun _ => ⟨fun u => u, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def youngFamHomComp {R : RingData} {n : Nat} {U V W : YoungModFamily R n}
    (f : YoungModFamilyHom V W) (g : YoungModFamilyHom U V) : YoungModFamilyHom U W :=
  fun i => ⟨fun u => (f i).toFun ((g i).toFun u),
    fun u v => by rw [(g i).map_add, (f i).map_add],
    fun r u => by rw [(g i).map_smul, (f i).map_smul],
    fun x u => by rw [(g i).map_act, (f i).map_act]⟩

/-- The simultaneous eigenspace predicate defining `e_{i, n-i} U`:
`s_j · u = +u` for `j < i` and `s_j · u = -u` for `j ≥ i`. -/
def IsEigenspaceElem {R : RingData} {n : Nat} (U : WMod R n) (i : Fin (n + 1))
    (u : U.Carrier) : Prop :=
  ∀ j : Fin n, U.act (signGen j) u = if j.val < i.val then u else U.neg u

/-- Predicate certifying that `Φ : WMod R n → YoungModFamily R n` is the
explicit eigenspace functor sending `U` to `(e_{i, n-i} U)_{i=0}^n` with
restricted `S_i × S_{n-i}`-action. -/
def IsEigenspaceFunctor {R : RingData} {n : Nat}
    (ΦObj : WMod R n → YoungModFamily R n)
    (ΦMap : ∀ {U V : WMod R n}, WModHom U V → YoungModFamilyHom (ΦObj U) (ΦObj V)) : Prop :=
  ∃ (incl : ∀ (U : WMod R n) (i : Fin (n + 1)), (ΦObj U i).Carrier → U.Carrier),
    (∀ U i u, IsEigenspaceElem U i (incl U i u)) ∧
    (∀ U i u v, incl U i u = incl U i v → u = v) ∧
    (∀ U i x, IsEigenspaceElem U i x → ∃ u, incl U i u = x) ∧
    (∀ U i u v, incl U i ((ΦObj U i).add u v) = U.add (incl U i u) (incl U i v)) ∧
    (∀ U i r u, incl U i ((ΦObj U i).smul r u) = U.smul r (incl U i u)) ∧
    (∀ U i g u, incl U i ((ΦObj U i).act g u) = U.act (youngEmbed g) (incl U i u)) ∧
    (∀ U V (f : WModHom U V) i u, incl V i ((ΦMap f i).toFun u) = f.toFun (incl U i u))

/-- Concrete ring `F_3` (where `2` is invertible: `2 + 2 = 1`). -/
def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

def F3Ring : RingData where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-- Natural 2-dimensional signed permutation module `F_3^2` of `W_2`. -/
def NatRepW2 : WMod F3Ring 2 where
  Carrier := Fin 2 → Fin 3
  zero := fun _ => ⟨0, by decide⟩
  add u v := fun k => f3Add (u k) (v k)
  neg u := fun k => f3Neg (u k)
  smul r u := fun k => f3Mul r (u k)
  act g u := fun k => if g.sgn k then f3Neg (u (g.perm.symm k)) else u (g.perm.symm k)
  add_assoc u v w := by funext k; exact F3Ring.add_assoc (u k) (v k) (w k)
  add_comm u v := by funext k; exact F3Ring.add_comm (u k) (v k)
  zero_add u := by funext k; exact F3Ring.zero_add (u k)
  add_left_neg u := by funext k; exact F3Ring.add_left_neg (u k)
  smul_add r u v := by funext k; exact F3Ring.left_distrib r (u k) (v k)
  add_smul r s u := by
    funext k
    have hd : ∀ a b c : Fin 3, f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by decide
    exact hd r s (u k)
  mul_smul r s u := by funext k; exact F3Ring.mul_assoc r s (u k)
  one_smul u := by funext k; exact F3Ring.one_mul (u k)
  act_one u := by funext k; rfl
  act_mul g h u := by
    funext k
    dsimp only [hyperMul, Equiv.symm_trans_apply]
    have hnn : ∀ (b1 b2 : Bool) (x : Fin 3),
        (if xor b1 b2 then f3Neg x else x) =
        if b1 then f3Neg (if b2 then f3Neg x else x) else (if b2 then f3Neg x else x) := by
      decide
    exact hnn (g.sgn k) (h.sgn (g.perm.symm k)) (u (h.perm.symm (g.perm.symm k)))
  act_add g u v := by
    funext k
    dsimp only
    have hna : ∀ x y : Fin 3, f3Neg (f3Add x y) = f3Add (f3Neg x) (f3Neg y) := by decide
    cases g.sgn k
    · rfl
    · exact hna (u (g.perm.symm k)) (v (g.perm.symm k))
  act_smul g r u := by
    funext k
    dsimp only
    have hnm : ∀ a x : Fin 3, f3Neg (f3Mul a x) = f3Mul a (f3Neg x) := by decide
    cases g.sgn k
    · rfl
    · exact hnm r (u (g.perm.symm k))

/-- Concrete ring `F_2` (characteristic 2, where `2` is not invertible). -/
def f2Add (a b : Fin 2) : Fin 2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
def f2Mul (a b : Fin 2) : Fin 2 := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩

def F2Ring : RingData where
  Carrier := Fin 2
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f2Add
  neg a := a
  mul := f2Mul
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-- Regular representation `F_2[W_1] ≅ F_2^2` of `W_1 ≅ Z/2Z` (coordinate swap). -/
def RegRepW1 : WMod F2Ring 1 where
  Carrier := Fin 2 → Fin 2
  zero := fun _ => ⟨0, by decide⟩
  add u v := fun k => f2Add (u k) (v k)
  neg u := u
  smul r u := fun k => f2Mul r (u k)
  act g u := if g.sgn ⟨0, by decide⟩ then fun k => u ⟨1 - k.val, by omega⟩ else u
  add_assoc u v w := by funext k; exact F2Ring.add_assoc (u k) (v k) (w k)
  add_comm u v := by funext k; exact F2Ring.add_comm (u k) (v k)
  zero_add u := by funext k; exact F2Ring.zero_add (u k)
  add_left_neg u := by funext k; exact F2Ring.add_left_neg (u k)
  smul_add r u v := by funext k; exact F2Ring.left_distrib r (u k) (v k)
  add_smul r s u := by
    funext k
    have hd : ∀ a b c : Fin 2, f2Mul (f2Add a b) c = f2Add (f2Mul a c) (f2Mul b c) := by decide
    exact hd r s (u k)
  mul_smul r s u := by funext k; exact F2Ring.mul_assoc r s (u k)
  one_smul u := by funext k; exact F2Ring.one_mul (u k)
  act_one u := rfl
  act_mul g h u := by
    have h0 : g.perm.symm ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      apply Fin.ext; exact Nat.lt_one_iff.mp (g.perm.symm ⟨0, by decide⟩).isLt
    simp only [hyperMul, h0]
    cases g.sgn ⟨0, by decide⟩ <;> cases h.sgn ⟨0, by decide⟩
    · rfl
    · rfl
    · rfl
    · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      funext k
      have hk : (⟨1 - (1 - k.val), by omega⟩ : Fin 2) = k := Fin.ext (by have := k.isLt; dsimp only; omega)
      rw [hk]
  act_add g u v := by
    cases g.sgn ⟨0, by decide⟩ <;> rfl
  act_smul g r u := by
    cases g.sgn ⟨0, by decide⟩ <;> rfl

/-- Main theorem (mo-478794):
1. For every commutative ring `R` in which `2` is invertible and every `n : Nat`,
   there is an equivalence of categories between `Mod(R[W_n])` and
   `∏_{i=0}^n Mod(R[S_i × S_{n-i}])` whose forward functor `Φ` sends each
   `W_n`-module `U` to the tuple of simultaneous sign eigenspaces
   `(e_{i, n-i} U)_{i=0}^n` with restricted `S_i × S_{n-i}`-action (and natural
   isomorphisms `η : Ψ ∘ Φ ≅ Id`, `ε : Id ≅ Φ ∘ Ψ`).
2. Non-degenerate positive witness (`F_3`, `n = 2`): on the natural signed
   permutation module `NatRepW2 = F_3^2` of `W_2`, the `i = 0` and `i = 2`
   eigenspaces vanish while the `i = 1` eigenspace is nontrivial.
3. Non-degenerate negative witness (`F_2`, `n = 1`): in characteristic `2`
   (`¬ HasHalf F2Ring`), the regular representation `RegRepW1 = F_2[W_1]` does
   not split into `+1` and `-1` eigenspaces. -/
theorem main :
    (∀ (R : RingData), HasHalf R → ∀ (n : Nat),
      ∃ (ΦObj : WMod R n → YoungModFamily R n)
        (ΦMap : ∀ {U V : WMod R n}, WModHom U V → YoungModFamilyHom (ΦObj U) (ΦObj V))
        (ΨObj : YoungModFamily R n → WMod R n)
        (ΨMap : ∀ {V W : YoungModFamily R n}, YoungModFamilyHom V W → WModHom (ΨObj V) (ΨObj W))
        (ηTo : ∀ U, WModHom (ΨObj (ΦObj U)) U)
        (ηInv : ∀ U, WModHom U (ΨObj (ΦObj U)))
        (εTo : ∀ V, YoungModFamilyHom V (ΦObj (ΨObj V)))
        (εInv : ∀ V, YoungModFamilyHom (ΦObj (ΨObj V)) V),
        IsEigenspaceFunctor ΦObj ΦMap ∧
        (∀ U, ΦMap (wModHomId U) = youngFamHomId (ΦObj U)) ∧
        (∀ U V W (f : WModHom V W) (g : WModHom U V),
          ΦMap (wModHomComp f g) = youngFamHomComp (ΦMap f) (ΦMap g)) ∧
        (∀ V, ΨMap (youngFamHomId V) = wModHomId (ΨObj V)) ∧
        (∀ U V W (f : YoungModFamilyHom V W) (g : YoungModFamilyHom U V),
          ΨMap (youngFamHomComp f g) = wModHomComp (ΨMap f) (ΨMap g)) ∧
        (∀ U, wModHomComp (ηInv U) (ηTo U) = wModHomId (ΨObj (ΦObj U))) ∧
        (∀ U, wModHomComp (ηTo U) (ηInv U) = wModHomId U) ∧
        (∀ U V (f : WModHom U V),
          wModHomComp f (ηTo U) = wModHomComp (ηTo V) (ΨMap (ΦMap f))) ∧
        (∀ V, youngFamHomComp (εInv V) (εTo V) = youngFamHomId V) ∧
        (∀ V, youngFamHomComp (εTo V) (εInv V) = youngFamHomId (ΦObj (ΨObj V))) ∧
        (∀ V W (g : YoungModFamilyHom V W),
          youngFamHomComp (ΦMap (ΨMap g)) (εTo V) = youngFamHomComp (εTo W) g)) ∧
    (HasHalf F3Ring ∧
      (∀ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨0, by decide⟩ u → u = NatRepW2.zero) ∧
      (∃ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨1, by decide⟩ u ∧ u ≠ NatRepW2.zero) ∧
      (∀ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨2, by decide⟩ u → u = NatRepW2.zero)) ∧
    (¬ HasHalf F2Ring ∧
      ∃ x : RegRepW1.Carrier,
        ¬ ∃ u0 u1 : RegRepW1.Carrier,
          IsEigenspaceElem RegRepW1 ⟨1, by decide⟩ u0 ∧
          IsEigenspaceElem RegRepW1 ⟨0, by decide⟩ u1 ∧
          RegRepW1.add u0 u1 = x) := by
  sorry

end OMA.S_mo_478794
