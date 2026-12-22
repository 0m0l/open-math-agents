import OMAStatements.S_mo_195079

open OMA.S_mo_195079
open Matrix

namespace OMA.P_mo_195079

abbrev F := FreeGroup (Fin 4)

def x : Fin 4 → F := FreeGroup.of

def a : F := x 0
def b : F := x 1
def c : F := x 2
def d : F := x 3

def fromSubstitutions (f g : Fin 4 → F)
    (hl : ∀ i, FreeGroup.lift g (f i) = x i)
    (hr : ∀ i, FreeGroup.lift f (g i) = x i) : MulAut F where
  toFun := FreeGroup.lift f
  invFun := FreeGroup.lift g
  left_inv y := DFunLike.congr_fun
    (FreeGroup.ext_hom ((FreeGroup.lift g).comp (FreeGroup.lift f)) (MonoidHom.id F)
      (fun i => by simpa [x] using hl i)) y
  right_inv y := DFunLike.congr_fun
    (FreeGroup.ext_hom ((FreeGroup.lift f).comp (FreeGroup.lift g)) (MonoidHom.id F)
      (fun i => by simpa [x] using hr i)) y
  map_mul' := map_mul _

def twistAB : MulAut F :=
  fromSubstitutions ![a * (a * b)⁻¹, (a * b) * b, c, d]
    ![a * (a * b), (a * b)⁻¹ * b, c, d]
    (by intro i; fin_cases i <;> simp [a, b, c, d, x] <;> group)
    (by intro i; fin_cases i <;> simp [a, b, c, d, x] <;> group)

def twistBC : MulAut F :=
  fromSubstitutions ![a, b * (b * c)⁻¹, (b * c) * c, d]
    ![a, b * (b * c), (b * c)⁻¹ * c, d]
    (by intro i; fin_cases i <;> simp [a, b, c, d, x] <;> group)
    (by intro i; fin_cases i <;> simp [a, b, c, d, x] <;> group)

/-- A substitution that exchanges the last two square factors by conjugation. -/
def swapCD : MulAut F :=
  fromSubstitutions ![a, b, c^2 * d * (c^2)⁻¹, c] ![a, b, d, (d^2)⁻¹ * c * d^2]
    (by intro i; fin_cases i <;> simp [a, b, c, d, x, pow_two] <;> group)
    (by intro i; fin_cases i <;> simp [a, b, c, d, x, pow_two] <;> group)

def phi : MulAut F := twistAB * twistBC * swapCD

def q : F := a * b^2 * c^2

lemma phi_word (i : Fin 4) :
    phi (x i) =
    ![a * b⁻¹ * a⁻¹, a * b^2 * c⁻¹ * b⁻¹^2 * a⁻¹, q^2 * d * (q^2)⁻¹, q] i := by
  fin_cases i <;>
    simp [phi, MulAut.mul_apply, twistAB, twistBC, swapCD, fromSubstitutions, a, b, c, d, x, q,
      pow_two, MulEquiv.coe_mk, Equiv.coe_fn_mk] <;> group

def squares : F := a^2 * b^2 * c^2 * d^2

lemma phi_squares : phi squares = squares := by
  unfold squares
  simp [a, b, c, d, phi_word, q, pow_two] <;> group

lemma phi_nonorientable : Geometric false phi := by
  let mark : FreeGroup (Fin (handleCount false 3 + 0)) ≃* F := MulEquiv.refl F
  refine ⟨3, 0, rfl, mark, 1, ?_⟩
  intro j
  have hj : j = Fin.last 0 := by
    apply Fin.ext
    have hj := j.isLt
    simp at hj ⊢
  subst j
  have hw : boundary false 3 0 (mark ∘ FreeGroup.of) (Fin.last 0) =
      squares⁻¹ := by
    unfold boundary
    rw [Fin.lastCases_last]
    simp [handleWord, List.ofFn_succ, mark, squares, a, b, c, d, x, mul_assoc] <;> rfl
  rw [Equiv.Perm.one_apply, hw, map_inv, phi_squares]
  exact Or.inl (IsConj.refl _)

section Boundary

variable {G : Type*} [Group G]

lemma inverse_conj {u v : G} (h : IsConj u v) : IsConj u⁻¹ v⁻¹ := by
  obtain ⟨z, hz⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨z, by simpa only [conj_inv] using congrArg Inv.inv hz⟩

lemma boundaryConj_trans {u v w : G} (h : BoundaryConj u v) (h' : BoundaryConj v w) :
    BoundaryConj u w := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (h.trans (inverse_conj h'))
  · exact Or.inl (h.trans (by simpa using inverse_conj h'))

lemma boundaryConj_map (f : G →* G) {u v : G} (h : BoundaryConj u v) :
    BoundaryConj (f u) (f v) := by
  rcases h with h | h
  · exact Or.inl (f.map_isConj h)
  · exact Or.inr (by simpa using f.map_isConj h)

lemma boundary_iterate {s : Type*} (f : MulAut G) (σ : Equiv.Perm s)
    (w : s → G) (h : ∀ j, BoundaryConj (f (w j)) (w (σ j))) (m : ℕ) (j : s) :
    BoundaryConj ((f ^ m) (w j)) (w ((σ ^ m) j)) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, MulAut.one_apply, Equiv.Perm.one_apply]
    exact Or.inl (IsConj.refl _)
  | succ m ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, Equiv.Perm.mul_apply]
    exact boundaryConj_trans (boundaryConj_map f.toMonoidHom ih) (h _)

lemma double_conjugacy (p : MulAut G) (u : G) (h : BoundaryConj (p u) u) :
    IsConj (p (p u)) u := by
  rcases h with h | h
  · exact (p.toMonoidHom.map_isConj h).trans h
  · have hp := p.toMonoidHom.map_isConj h
    change IsConj (p (p u)) (p (u⁻¹)) at hp
    rw [map_inv] at hp
    exact hp.trans (by simpa only [inv_inv] using inverse_conj h)

def iterate240 (f : MulAut G) : MulAut G := f ^ 240

lemma periodic_boundary {k : ℕ} (hk : k ≤ 4) (f : MulAut G)
    (σ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → G)
    (h : ∀ j, BoundaryConj (f (w j)) (w (σ j))) (j : Fin (k + 1)) :
    IsConj (iterate240 f (w j)) (w j) := by
  have hσ : σ ^ 120 = 1 := by
    have hs : σ ^ (k + 1).factorial = 1 := by
      simpa only [Nat.card_perm, Nat.card_fin] using (pow_card_eq_one' (x := σ))
    obtain ⟨l, hl⟩ : (k + 1).factorial ∣ 120 := by
      exact Nat.factorial_dvd_factorial (show k + 1 ≤ 5 by omega)
    rw [hl, pow_mul, hs, one_pow]
  have hh := boundary_iterate f σ w h 120 j
  rw [hσ, Equiv.Perm.one_apply] at hh
  have hp : (f ^ 120) ((f ^ 120) (w j)) = iterate240 f (w j) := by
    rw [iterate240, show 240 = 120 + 120 by decide, pow_add, MulAut.mul_apply]
  rw [← hp]
  exact double_conjugacy (f ^ 120) (w j) hh

end Boundary

abbrev K := ZMod 3
abbrev V := Fin 4 → K
abbrev Mat := Matrix (Fin 4) (Fin 4) K

def wedge (v w : V) : Mat := vecMulVec v w - vecMulVec w v

lemma wedge_zero_left (w : V) : wedge 0 w = 0 := by
  ext i j
  simp [wedge, vecMulVec]

lemma wedge_zero_right (v : V) : wedge v 0 = 0 := by
  ext i j
  simp [wedge, vecMulVec]

/-- A finite group that records the linear and commutator coordinates of a word. -/
structure Shadow where
  linear : V
  central : Mat

lemma Shadow.ext {u v : Shadow} (hl : u.linear = v.linear) (hc : u.central = v.central) :
    u = v := by
  cases u
  cases v
  cases hl
  cases hc
  rfl

instance : Group Shadow where
  one := ⟨0, 0⟩
  mul u v := ⟨u.linear + v.linear, u.central + v.central + wedge u.linear v.linear⟩
  inv u := ⟨-u.linear, -u.central⟩
  one_mul u := by
    apply Shadow.ext
    · exact zero_add _
    · change 0 + u.central + wedge 0 u.linear = u.central
      simp [wedge_zero_left]
  mul_one u := by
    apply Shadow.ext
    · exact add_zero _
    · change u.central + 0 + wedge u.linear 0 = u.central
      simp [wedge_zero_right]
  mul_assoc u v w := by
    apply Shadow.ext
    · exact add_assoc _ _ _
    · change u.central + v.central + wedge u.linear v.linear + w.central +
          wedge (u.linear + v.linear) w.linear =
        u.central + (v.central + w.central + wedge v.linear w.linear) +
          wedge u.linear (v.linear + w.linear)
      ext i j
      simp [wedge, vecMulVec]
      ring
  inv_mul_cancel u := by
    apply Shadow.ext
    · exact neg_add_cancel _
    · change -u.central + u.central + wedge (-u.linear) u.linear = 0
      ext i j
      simp [wedge, vecMulVec]

@[simp] lemma linear_one : (1 : Shadow).linear = 0 := rfl
@[simp] lemma central_one : (1 : Shadow).central = 0 := rfl
@[simp] lemma linear_mul (u v : Shadow) : (u * v).linear = u.linear + v.linear := rfl
@[simp] lemma central_mul (u v : Shadow) :
    (u * v).central = u.central + v.central + wedge u.linear v.linear := rfl
@[simp] lemma linear_inv (u : Shadow) : (u⁻¹).linear = -u.linear := rfl
@[simp] lemma central_inv (u : Shadow) : (u⁻¹).central = -u.central := rfl

def basisV (i : Fin 4) : V := Pi.single i 1

def eval : F →* Shadow := FreeGroup.lift (fun i => ⟨basisV i, 0⟩)

@[simp] lemma eval_x (i : Fin 4) : eval (x i) = ⟨basisV i, 0⟩ := by
  simp [eval, x]

def lin (f : Fin 4 → Shadow) : Mat := of (fun i j => (f j).linear i)

def shift (f : Fin 4 → Shadow) (v : V) : Mat :=
  of (fun i j => ∑ k, v k * (f k).central i j)

def change (M A : Mat) : Mat := M * A * Mᵀ

lemma change_wedge (M : Mat) (v w : V) :
    change M (wedge v w) = wedge (M *ᵥ v) (M *ᵥ w) := by
  simp [change, wedge, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

def transport (f : Fin 4 → Shadow) : Shadow →* Shadow where
  toFun u := ⟨lin f *ᵥ u.linear, change (lin f) u.central + shift f u.linear⟩
  map_one' := by
    apply Shadow.ext
    · simp
    · ext i j
      simp [change, shift]
  map_mul' u v := by
    apply Shadow.ext
    · simp [mulVec_add]
    · simp only [linear_mul, central_mul, change, Matrix.mul_add, Matrix.add_mul]
      rw [← change_wedge]
      unfold change
      have hs : shift f (u.linear + v.linear) = shift f u.linear + shift f v.linear := by
        ext i j
        simp [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hs]
      abel

lemma transport_eval (f : F →* F) (u : F) :
    eval (f u) = transport (fun i => eval (f (x i))) (eval u) := by
  have ht : eval.comp f = (transport (fun i => eval (f (x i)))).comp eval := by
    apply FreeGroup.ext_hom
    intro i
    change eval (f (x i)) = transport (fun j => eval (f (x j))) (eval (x i))
    rw [eval_x]
    apply Shadow.ext
    · funext j
      simp [transport, basisV, lin]
    · ext j k
      simp [transport, change, shift, basisV, Pi.single_apply, Finset.sum_ite_eq']
  exact DFunLike.congr_fun ht u

def induced (f : MulAut F) : Mat := lin (fun i => eval (f (x i)))

lemma linear_map (f : MulAut F) (u : F) :
    (eval (f u)).linear = induced f *ᵥ (eval u).linear :=
  congrArg Shadow.linear (transport_eval f.toMonoidHom u)

lemma central_map (f : MulAut F) (u : F) (hz : (eval u).linear = 0) :
    (eval (f u)).central = change (induced f) (eval u).central := by
  change (eval (f.toMonoidHom u)).central = _
  rw [transport_eval f.toMonoidHom u]
  change change (induced f) (eval u).central + shift _ (eval u).linear = _
  rw [hz]
  have hs (g : Fin 4 → Shadow) : shift g 0 = 0 := by
    ext i j
    simp [shift]
  rw [hs, add_zero]

lemma induced_pow (f : MulAut F) (m : ℕ) : induced (f ^ m) = induced f ^ m := by
  induction m with
  | zero =>
    ext i j
    simp [induced, lin, basisV, Pi.single_apply, Matrix.one_apply]
  | succ m ih =>
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]
    simp only [induced, mulVec_single_one]
    change (eval (f ((f ^ m) (x i)))).linear = induced f *ᵥ (eval ((f ^ m) (x i))).linear
    exact linear_map f _

def M : Mat := !![0, 0, 0, 1; 2, 0, 0, 2; 0, 2, 0, 2; 0, 0, 1, 0]

lemma induced_phi : induced phi = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [induced, lin, phi_word, M, pow_two, a, b, c, d, q, basisV] <;> decide

def S : Mat := !![2, 2, 2, 1; 1, 0, 0, 0; 2, 2, 1, 2; 1, 1, 1, 1]

lemma M_pow_240 : M ^ 240 = S := by
  let M2 : Mat := !![0, 0, 1, 0; 0, 0, 2, 2; 1, 0, 2, 1; 0, 2, 0, 2]
  let M4 : Mat := !![1, 0, 2, 1; 2, 1, 1, 0; 2, 2, 2, 1; 0, 1, 1, 2]
  let M8 : Mat := !![2, 2, 1, 2; 0, 0, 1, 0; 1, 1, 2, 0; 1, 2, 2, 2]
  let M16 : Mat := !![1, 0, 1, 2; 1, 1, 2, 0; 1, 1, 0, 2; 0, 2, 2, 0]
  let M24 : Mat := !![2, 1, 1, 0; 1, 1, 0, 2; 1, 0, 0, 0; 2, 2, 0, 0]
  have h2 : M ^ 2 = M2 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have h4 : M ^ 4 = M4 := by
    rw [show M ^ 4 = M ^ (2 + 2) by rfl, pow_add, h2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h8 : M ^ 8 = M8 := by
    rw [show M ^ 8 = M ^ (4 + 4) by rfl, pow_add, h4]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h16 : M ^ 16 = M16 := by
    rw [show M ^ 16 = M ^ (8 + 8) by rfl, pow_add, h8]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h24 : M ^ 24 = M24 := by
    rw [show M ^ 24 = M ^ (16 + 8) by rfl, pow_add, h16, h8]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h26 : M ^ 26 = 1 := by
    rw [show M ^ 26 = M ^ (24 + 2) by rfl, pow_add, h24, h2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [show 240 = 26 * 9 + 6 by decide, pow_add, pow_mul, h26, one_pow, one_mul,
    show M ^ 6 = M ^ (4 + 2) by rfl, pow_add, h4, h2]
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma fixed_vector (v : V) (h : S *ᵥ v = v) : v = fun _ => v 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have htwo : (2 : K) = -1 := by decide
  simp [S, mulVec, dotProduct, Fin.sum_univ_succ, htwo] at h0 h1 h3
  have hthree : (3 : K) = 0 := by decide
  have h2 : v 2 = v 0 := by
    linear_combination (norm := (ring_nf; simp [hthree])) h3 + h1
  have h3' : v 3 = v 0 := by
    linear_combination (norm := (ring_nf; simp [hthree])) h0 - h1 + h2
  funext i
  fin_cases i
  · rfl
  · exact h1.symm
  · exact h2
  · exact h3'

def upper (A : Mat) : Fin 6 → K := ![A 0 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 3]

def skew (v : Fin 6 → K) : Mat :=
  !![0, v 0, v 1, v 2; -v 0, 0, v 3, v 4; -v 1, -v 3, 0, v 5; -v 2, -v 4, -v 5, 0]

lemma skew_upper (A : Mat) (h : Aᵀ = -A) : skew (upper A) = A := by
  have hs (i j : Fin 4) : A j i = -A i j := congrArg (fun B : Mat => B i j) h
  have hd (i : Fin 4) : A i i = 0 := by
    have hn : (2 : K) ≠ 0 := by decide
    apply (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination hs i i
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, upper, hd] <;> first | rfl | symm; apply hs

/-- The matrix induced by congruence on the six entries above the diagonal. -/
def T : Matrix (Fin 6) (Fin 6) K :=
  !![-2, -2, -1, 0, 0, 0; 0, -2, 2, -2, 2, 3; 0, 0, 1, 0, 1, 1;
     2, 1, 2, 0, 0, 0; 1, 1, 1, 0, 0, 0; 0, 1, 0, 1, 0, -1]

lemma upper_change (v : Fin 6 → K) : upper (change S (skew v)) = T *ᵥ v := by
  funext i
  fin_cases i <;>
    simp [upper, change, S, skew, T, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

lemma fixed_skew (A : Mat) (hs : Aᵀ = -A) (h : change S A = A) : A = 0 := by
  let U : Matrix (Fin 6) (Fin 6) K :=
    !![0, 1, 0, 1, 2, 0; 2, 1, 1, 0, 0, 2; 1, 1, 1, 0, 0, 2;
       1, 2, 0, 1, 1, 0; 0, 0, 2, 1, 1, 1; 0, 0, 2, 2, 2, 2]
  have hU : U * (T - 1) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hv : T *ᵥ upper A = upper A := by
    rw [← upper_change, skew_upper A hs, h]
  have hz : (T - 1) *ᵥ upper A = 0 := by
    simp [sub_mulVec, hv]
  have hu : upper A = 0 := by
    rw [← one_mulVec (upper A), ← hU, ← mulVec_mulVec, hz, mulVec_zero]
  rw [← skew_upper A hs, hu]
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma eval_skew (u : F) : (eval u).centralᵀ = -(eval u).central := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of i => change (eval (x i)).centralᵀ = _; simp [x, eval]
  | inv_of i ih => simp [ih]
  | mul u v hu hv =>
    have hw : ∀ x y : V, (wedge x y)ᵀ = -wedge x y := by
      intro x y
      simp [wedge, transpose_sub, transpose_vecMulVec, neg_sub]
    simp only [map_mul, central_mul, transpose_add, hu, hv, hw, neg_add]

lemma conj_same_linear {u v : Shadow} (h : IsConj u v) : u.linear = v.linear := by
  obtain ⟨z, hz⟩ := isConj_iff.mp h
  rw [← hz]
  simp [add_comm]

lemma conj_eq_of_zero {u v : Shadow} (h : IsConj u v) (hz : v.linear = 0) : u = v := by
  obtain ⟨z, h⟩ := isConj_iff.mp h.symm
  rw [← h]
  have hc : Commute z v := by
    apply Shadow.ext
    · exact add_comm _ _
    · simp [hz, wedge_zero_left, wedge_zero_right, add_comm]
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

lemma periodic_linear (f : MulAut F) (hM : induced f = S) (u : F) (h : IsConj (f u) u) :
    (eval u).linear = fun _ => (eval u).linear 0 := by
  apply fixed_vector
  have hh := conj_same_linear (eval.map_isConj h)
  rwa [linear_map, hM] at hh

lemma periodic_central (f : MulAut F) (hM : induced f = S) (u : F) (h : IsConj (f u) u)
    (hz : (eval u).linear = 0) : eval u = 1 := by
  apply Shadow.ext
  · exact hz
  · change (eval u).central = 0
    apply fixed_skew _ (eval_skew u)
    have hh := congrArg Shadow.central (conj_eq_of_zero (eval.map_isConj h) hz)
    rwa [central_map _ _ hz, hM] at hh

lemma two_generators (f : MulAut F) (hM : induced f = S) (mark : MulAut F) (i j : Fin 4) (hij : i ≠ j)
    (hi : IsConj (f (mark (x i))) (mark (x i)))
    (hj : IsConj (f (mark (x j))) (mark (x j))) : False := by
  let v := (eval (mark (x i))).linear
  let w := (eval (mark (x j))).linear
  let L := induced mark.symm
  have hv : v = fun _ => v 0 := periodic_linear f hM _ hi
  have hw : w = fun _ => w 0 := periodic_linear f hM _ hj
  have hdep : v 0 • w = w 0 • v := by
    conv_lhs => rw [hw]
    conv_rhs => rw [hv]
    funext k
    exact mul_comm _ _
  have hLi : L *ᵥ v = basisV i := by
    simpa [L, v] using (linear_map mark.symm (mark (x i))).symm
  have hLj : L *ᵥ w = basisV j := by
    simpa [L, w] using (linear_map mark.symm (mark (x j))).symm
  have hL := congrArg (fun z : V => L *ᵥ z) hdep
  rw [mulVec_smul, mulVec_smul, hLj, hLi] at hL
  have hvi : v 0 = 0 := by
    have hh := congrFun hL j
    simpa [basisV, Pi.single_apply, Ne.symm hij] using hh
  have hvz : v = 0 := hv.trans (funext fun _ => hvi)
  rw [hvz, mulVec_zero] at hLi
  have hh := congrFun hLi i
  simpa [basisV] using hh

def rel : F := (commWord a b * commWord c d)⁻¹

lemma rel_linear (mark : MulAut F) : (eval (mark rel)).linear = 0 := by
  simp [rel, commWord]

lemma eval_rel_ne_one : eval rel ≠ 1 := by
  intro h
  have h' := congrArg (fun u : Shadow => u.central 0 1) h
  have hval : (eval rel).central 0 1 = 1 := by
    simp [rel, commWord, a, b, c, d, wedge, vecMulVec, basisV, Pi.single_apply] <;> decide
  change (eval rel).central 0 1 = 0 at h'
  rw [hval] at h'
  exact (by decide : (1 : K) ≠ 0) h'

lemma one_boundary (f : MulAut F) (hM : induced f = S) (mark : MulAut F)
    (h : IsConj (f (mark rel)) (mark rel)) :
    False := by
  have hz := periodic_central f hM _ h (rel_linear mark)
  have hh := transport_eval mark.symm.toMonoidHom (mark rel)
  rw [hz, map_one] at hh
  exact eval_rel_ne_one (by simpa using hh)

lemma mapped_rel (m : MulAut F) :
    (commWord (m (x 0)) (m (x 1)) * commWord (m (x 2)) (m (x 3)))⁻¹ = m rel := by
  simp [rel, commWord, a, b, c, d]

/-- Extra boundary circles give two independent linear coordinates. The single
boundary case gives a nonzero commutator coordinate. -/
lemma not_orientable (f p : MulAut F) (hp' : p = iterate240 f) (hM : induced p = S) :
    ¬ Geometric true f := by
  rintro ⟨g, k, hn, mark, σ, h⟩
  have hk : k ≤ 4 := by simp [handleCount] at hn; omega
  have hp := periodic_boundary hk f σ (boundary true g k (mark ∘ FreeGroup.of)) h
  rw [← hp'] at hp
  simp [handleCount] at hn
  have hcases : (g = 0 ∧ k = 4) ∨ (g = 1 ∧ k = 2) ∨ (g = 2 ∧ k = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply two_generators p hM mark 0 1 (by decide)
    · have hh := hp ((0 : Fin 4).castSucc)
      rwa [boundary, Fin.lastCases_castSucc] at hh
    · have hh := hp ((1 : Fin 4).castSucc)
      rwa [boundary, Fin.lastCases_castSucc] at hh
  · apply two_generators p hM mark 2 3 (by decide)
    · have hh := hp ((0 : Fin 2).castSucc)
      rwa [boundary, Fin.lastCases_castSucc] at hh
    · have hh := hp ((1 : Fin 2).castSucc)
      rwa [boundary, Fin.lastCases_castSucc] at hh
  · apply one_boundary p hM mark
    have hh := hp (Fin.last 0)
    have hb : boundary true 2 0 (mark ∘ FreeGroup.of) (Fin.last 0) = mark rel := by
      unfold boundary
      rw [Fin.lastCases_last]
      simp only [handleWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Function.comp_apply]
      change (commWord (mark (x 0)) (mark (x 1)) * commWord (mark (x 2)) (mark (x 3)))⁻¹ =
        mark rel
      exact mapped_rel mark
    rwa [hb] at hh

lemma phi_not_orientable : ¬ Geometric true phi := by
  apply not_orientable phi (iterate240 phi) rfl
  rw [iterate240, induced_pow, induced_phi, M_pow_240]

end OMA.P_mo_195079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195079.main) := by
  intro h
  exact OMA.P_mo_195079.phi_not_orientable
    (h 4 OMA.P_mo_195079.phi OMA.P_mo_195079.phi_nonorientable)
