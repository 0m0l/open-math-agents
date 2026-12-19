import OMAStatements.S_mo_416943

namespace OMA.S_mo_416943

open scoped BigOperators

variable {K : Type*} [Field K]

private theorem move_twice (u i : Plane) : move u (move u i) = i := by
  rcases u with ⟨a,b⟩
  rcases i with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem move_inj (u : Plane) : Function.Injective (move u) :=
  (show Function.LeftInverse (move u) (move u) from move_twice u).injective

private theorem xor_sign (a b : Bool) :
    scalarSign K (a ^^ b) = scalarSign K a * scalarSign K b := by
  cases a <;> cases b <;> simp [scalarSign]

private theorem sign_inj (hK : (2 : K) ≠ 0) :
    Function.Injective (scalarSign K) := by
  intro a b h
  cases a <;> cases b <;> simp [scalarSign] at h ⊢
  all_goals
    exfalso
    apply hK
    first | linear_combination h | linear_combination -h

private def Supported (M : Matrix Axis Axis K) (u : Plane) : Prop :=
  ∀ i j, i.1 ≠ move u j.1 → M i j = 0

private theorem supported_iff (hK : (2 : K) ≠ 0) (M : Matrix Axis Axis K) :
    projectivelyCentralizes M ↔ ∃ u, Supported M u := by
  constructor
  · intro h
    obtain ⟨e₁, h₁⟩ := h false
    obtain ⟨e₂, h₂⟩ := h true
    refine ⟨(e₁,e₂), ?_⟩
    intro i j hij
    by_contra hn
    have he (s e : Bool)
        (hs : M i j * scalarSign K (step s j.1) =
          scalarSign K e * scalarSign K (step s i.1) * M i j) :
        step s j.1 =(e ^^ step s i.1) := by
      apply sign_inj hK
      apply mul_right_cancel₀ hn
      rw [xor_sign, mul_comm (scalarSign K (step s j.1))]
      exact hs
    have hji : j.1 = move (e₁,e₂) i.1 :=
      Prod.ext (he false e₁ (h₁ i j)) (he true e₂ (h₂ i j))
    apply hij
    rw [hji, move_twice]
  · rintro ⟨u, hu⟩ s
    refine ⟨step s u, ?_⟩
    intro i j
    by_cases hij : i.1 = move u j.1
    · have hj : j.1 = move u i.1 := by rw [hij, move_twice]
      have hh : step s j.1 = (step s u ^^ step s i.1) := by
        rw [hj]
        cases s <;> rfl
      rw [hh, xor_sign, mul_comm (M i j)]
    · rw [hu i j hij]
      simp

private theorem form_of_support {M : Matrix Axis Axis K} {u : Plane}
    (h : Supported M u) (j k : Axis) :
    (∑ i : Axis, M i j * M (opposite i) k) =
      M (move u j.1,true) j * M (move u j.1,false) k +
      M (move u j.1,false) j * M (move u j.1,true) k := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (move u j.1)]
  · rw [Fintype.sum_bool]
    rfl
  · intro i _ hi
    simp [h (i,true) j hi, h (i,false) j hi]
  · simp

/-- Every isometry intertwining the two sign matrices has one nonzero
entry per column, with reciprocal entries on the two axes of each plane. -/
private theorem extract_monomial (hK : (2 : K) ≠ 0) {M : Matrix Axis Axis K}
    (hM : preserves M) (u : Plane) (hu : Supported M u) :
    ∃ (f : Plane → Bool) (t : Plane → K), (∀ i, t i ≠ 0) ∧ M = monomial (perm u f) t := by
  classical
  let A (i : Plane) := M (move u i,false) (i,false)
  let B (i : Plane) := M (move u i,false) (i,true)
  let C (i : Plane) := M (move u i,true) (i,false)
  let D (i : Plane) := M (move u i,true) (i,true)
  have hAC (i : Plane) : A i * C i = 0 := by
    have h := hM (i,false) (i,false)
    rw [form_of_support hu] at h
    change C i * A i + A i * C i = (if (i,true) = (i,false) then 1 else 0) at h
    simp at h
    have h' : (2 : K) * (A i * C i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hK
  have hBD (i : Plane) : B i * D i = 0 := by
    have h := hM (i,true) (i,true)
    rw [form_of_support hu] at h
    change D i * B i + B i * D i = (if (i,false) = (i,true) then 1 else 0) at h
    simp at h
    have h' : (2 : K) * (B i * D i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hK
  have hAD (i : Plane) : C i * B i + A i * D i = 1 := by
    have h := hM (i,false) (i,true)
    rw [form_of_support hu] at h
    simpa [A, B, C, D, opposite] using h
  have anti (i : Plane) (ha : A i = 0) :
      C i ≠ 0 ∧ B i = (C i)⁻¹ ∧ D i = 0 := by
    have h : C i * B i = 1 := by simpa [ha] using hAD i
    have hc : C i ≠ 0 := by
      intro h'; simp [h'] at h
    have hb : B i ≠ 0 := by
      intro h'; simp [h'] at h
    exact ⟨hc, (eq_inv_of_mul_eq_one_right h), (mul_eq_zero.mp (hBD i)).resolve_left hb⟩
  have diag (i : Plane) (ha : A i ≠ 0) :
      C i = 0 ∧ D i = (A i)⁻¹ ∧ B i = 0 := by
    have hc := (mul_eq_zero.mp (hAC i)).resolve_left ha
    have h : A i * D i = 1 := by simpa [hc] using hAD i
    have hd : D i ≠ 0 := by
      intro h'; simp [h'] at h
    exact ⟨hc, (eq_inv_of_mul_eq_one_right h), (mul_eq_zero.mp (hBD i)).resolve_right hd⟩
  let f (i : Plane) := if A i = 0 then true else false
  let t (i : Plane) := if A i = 0 then C i else A i
  refine ⟨f, t, fun i => ?_, ?_⟩
  · by_cases hi : A i = 0
    · simpa [t, hi] using (anti i hi).1
    · simp [t, hi]
  · ext ⟨r,l⟩ ⟨i,j⟩
    by_cases hr : r = move u i
    · subst r
      by_cases ha : A i = 0
      · obtain ⟨_, hb, hd⟩ := anti i ha
        cases l <;> cases j <;>
          simp [monomial, perm, scale, f, t, ha]
        all_goals first | exact ha | exact hb | exact hd | rfl
      · obtain ⟨hc, hd, hb⟩ := diag i ha
        cases l <;> cases j <;>
          simp [monomial, perm, scale, f, t, ha]
        all_goals first | exact hb | exact hc | exact hd | rfl
    · have hnone : (r,l) ≠ perm u f (i,j) :=
        fun h => hr (congrArg Prod.fst h)
      rw [hu (r,l) (i,j) hr]
      simp [monomial, hnone]

private theorem monomial_supported (u : Plane) (f : Plane → Bool) (t : Plane → K) :
    Supported (monomial (perm u f) t) u := by
  intro i j h
  have hne : i ≠ perm u f j := fun he => h (congrArg Prod.fst he)
  simp [monomial, hne]

private theorem monomial_preserves (u : Plane) (f : Plane → Bool)
    (t : Plane → K) (ht : ∀ i, t i ≠ 0) : preserves (monomial (perm u f) t) := by
  rintro ⟨i,j⟩ ⟨r,k⟩
  rw [form_of_support (monomial_supported u f t)]
  by_cases hr : r = i
  · subst r
    generalize hf : f i = b
    cases b <;> cases j <;> cases k <;>
      simp [monomial, perm, scale, opposite, hf, ht]
  · have hm : move u i ≠ move u r := fun he => hr (move_inj u he).symm
    have hm' : i ≠ r := Ne.symm hr
    simp [monomial, perm, opposite, hm, hm']

private theorem monomial_det (p : Equiv.Perm Axis) (t : Plane → K)
    (ht : ∀ i, t i ≠ 0) :
    (monomial p t).det = (((p⁻¹).sign : ℤˣ) : ℤ) := by
  have h : monomial p t = (p⁻¹).permMatrix K * torus t := by
    ext i j
    rw [torus, Matrix.mul_diagonal]
    simp [monomial, Equiv.Perm.permMatrix, Equiv.eq_symm_apply, eq_comm]
  rw [h, Matrix.det_mul, Matrix.det_permutation, torus, Matrix.det_diagonal,
    Fintype.prod_prod_type]
  simp [scale, ht]

private def table (w x y z : Bool) (i : Plane) : Bool :=
  if i.1 then (if i.2 then z else x) else if i.2 then y else w

private theorem table_values (f : Plane → Bool) :
    table (f (false,false)) (f (true,false)) (f (false,true)) (f (true,true)) = f := by
  funext ⟨i,j⟩
  cases i <;> cases j <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem table_sign (u : Plane) (w x y z : Bool) :
    (perm u (table w x y z)).sign =
      (if w ^^ x ^^ y ^^ z then -1 else 1) := by
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> cases w <;> cases x <;> cases y <;> cases z <;> decide

private theorem table_affine (w x y z : Bool) (h : (w ^^ x ^^ y ^^ z) = false) :
    table w x y z = affine (x ^^ w) (y ^^ w) w := by
  funext ⟨i,j⟩
  cases w <;> cases x <;> cases y <;> cases z <;> cases i <;> cases j <;>
    first | rfl | contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem component_sign (u : Plane) (a b c : Bool) :
    (component u a b c).sign = 1 := by
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

private theorem classify (hK : (2 : K) ≠ 0) (M : Matrix Axis Axis K) :
    (M.det = 1 ∧ preserves M ∧ projectivelyCentralizes M) ↔
      ∃ (u : Plane) (a b c : Bool) (t : Plane → K),
        (∀ i, t i ≠ 0) ∧ M = monomial (component u a b c) t := by
  constructor
  · rintro ⟨hdet, hform, hcent⟩
    obtain ⟨u, hu⟩ := (supported_iff hK M).mp hcent
    obtain ⟨f,t,ht,rfl⟩ := extract_monomial hK hform u hu
    let w := f (false,false)
    let x := f (true,false)
    let y := f (false,true)
    let z := f (true,true)
    have heq : table w x y z = f := table_values f
    have hpar : (w ^^ x ^^ y ^^ z) = false := by
      rw [monomial_det _ _ ht, Equiv.Perm.sign_inv, ← heq, table_sign] at hdet
      generalize hh : (w ^^ x ^^ y ^^ z) = q at hdet ⊢
      cases q
      · rfl
      · exfalso
        apply hK
        norm_num at hdet
        linear_combination -hdet
    exact ⟨u, x ^^ w, y ^^ w, w, t, ht, by rw [component, ← table_affine w x y z hpar, heq]⟩
  · rintro ⟨u,a,b,c,t,ht,rfl⟩
    refine ⟨?_, monomial_preserves _ _ _ ht, (supported_iff hK _).mpr
      ⟨u, monomial_supported _ _ _⟩⟩
    rw [monomial_det _ _ ht, Equiv.Perm.sign_inv, component_sign]
    simp

private theorem component_mul (u v : Plane) (a b c d e f : Bool) :
    component u a b c * component v d e f =
      component (move u v) (a ^^ d) (b ^^ e) (c ^^ f ^^ (a && v.1) ^^ (b && v.2)) := by
  apply Equiv.Perm.ext
  intro i
  change (move u (move v i.1), affine a b c (move v i.1) ^^ (affine d e f i.1 ^^ i.2)) =
    (move (move u v) i.1, affine (a ^^ d) (b ^^ e)
      (c ^^ f ^^ (a && v.1) ^^ (b && v.2)) i.1 ^^ i.2)
  apply Prod.ext
  · exact Prod.ext (Bool.xor_assoc _ _ _).symm (Bool.xor_assoc _ _ _).symm
  · cases a <;> cases b <;> cases d <;> cases e <;>
      simp [move, affine, Bool.xor_comm, Bool.xor_left_comm]

private theorem component_inj (u v : Plane) (a b c d e f : Bool)
    (h : component u a b c = component v d e f) :
    (u,a,b,c) = (v,d,e,f) := by
  have huv : u = v := by
    simpa [component, perm, move] using
      congrArg (fun (p : Equiv.Perm Axis) => (p ((false,false),false)).1) h
  have hcf : c = f := by
    simpa [component, perm, affine] using
      congrArg (fun (p : Equiv.Perm Axis) => (p ((false,false),false)).2) h
  have had : (c ^^ a) = (f ^^ d) := by
    simpa [component, perm, affine] using
      congrArg (fun (p : Equiv.Perm Axis) => (p ((true,false),false)).2) h
  have hbe : (c ^^ b) = (f ^^ e) := by
    simpa [component, perm, affine] using
      congrArg (fun (p : Equiv.Perm Axis) => (p ((false,true),false)).2) h
  subst v
  subst f
  have ha : a = d := by cases c <;> simpa using had
  have hb : b = e := by cases c <;> simpa using hbe
  subst d
  subst e
  rfl

private theorem normal_form_inj (u v : Plane) (a b c d e f : Bool) (t t' : Plane → K)
    (ht : ∀ i, t i ≠ 0)
    (h : monomial (component u a b c) t = monomial (component v d e f) t') :
    (u,a,b,c) = (v,d,e,f) := by
  apply component_inj
  apply Equiv.Perm.ext
  intro j
  by_contra hne
  have he := congrArg (fun M : Matrix Axis Axis K => M (component u a b c j) j) h
  have hzero : scale t j = 0 := by simpa [monomial, hne] using he
  rcases j with ⟨i,j⟩
  cases j <;> simp [scale, ht] at hzero

private theorem component_center (u : Plane) (a b c : Bool) :
    (∀ (v : Plane) (d e f : Bool),
      component u a b c * component v d e f = component v d e f * component u a b c) ↔
      u = (false,false) ∧ a = false ∧ b = false := by
  constructor
  · intro h
    have h₀ := h (true,false) false false false
    have h₁ := h (false,true) false false false
    have h₂ := h (false,false) true false false
    have h₃ := h (false,false) false true false
    rw [component_mul, component_mul] at h₀ h₁ h₂ h₃
    have pc (u v : Plane) (a b c d e f : Bool)
        (hh : component u a b c = component v d e f) : c = f :=
      congrArg (fun (p : Plane × Bool × Bool × Bool) => p.2.2.2)
        (component_inj _ _ _ _ _ _ _ _ hh)
    replace h₀ := pc _ _ _ _ _ _ _ _ h₀
    replace h₁ := pc _ _ _ _ _ _ _ _ h₁
    replace h₂ := pc _ _ _ _ _ _ _ _ h₂
    replace h₃ := pc _ _ _ _ _ _ _ _ h₃
    have fixed (p q : Bool) (hfixed : (p ^^ q) = p) : q = false := by
      cases p <;> cases q <;> first | rfl | contradiction
    have ha : a = false := fixed c a (by simpa using h₀)
    have hb : b = false := fixed c b (by simpa using h₁)
    have hi : u.1 = false := fixed c u.1 (by simpa using h₂.symm)
    have hj : u.2 = false := fixed c u.2 (by simpa using h₃.symm)
    exact ⟨Prod.ext hi hj, ha, hb⟩
  · rintro ⟨rfl,rfl,rfl⟩ ⟨i,j⟩ d e f
    rw [component_mul, component_mul]
    simp [move, Bool.xor_comm]

private theorem torus_action (u : Plane) (a b c : Bool) (t x : Plane → K) :
    monomial (component u a b c) t * torus x =
      torus (transported u a b c x) * monomial (component u a b c) t := by
  ext i j
  rw [torus, Matrix.mul_diagonal, torus, Matrix.diagonal_mul]
  by_cases h : i = component u a b c j
  · subst i
    have hs : scale (transported u a b c x) (component u a b c j) = scale x j := by
      rcases j with ⟨i,j⟩
      change (if (affine a b c i ^^ j) then (transported u a b c x (move u i))⁻¹
        else transported u a b c x (move u i)) = scale x (i,j)
      unfold transported
      rw [move_twice]
      cases j <;> cases affine a b c i <;> simp [scale]
    rw [hs, mul_comm]
  · simp [monomial, h]

private theorem center_action (t x : Plane → K) :
    monomial centerFlip t * torus x = torus (fun i => (x i)⁻¹) * monomial centerFlip t := by
  have h : transported (false,false) false false true x = fun i => (x i)⁻¹ := by
    funext ⟨i,j⟩
    simp [transported, move, affine]
  simpa only [centerFlip, h] using torus_action (false,false) false false true t x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem dihedral : dihedralRelations := by
  unfold dihedralRelations
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨i,j⟩ a b c
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

private theorem monomial_product (p : Equiv.Perm Axis) (v : Plane)
    (d e f : Bool) (t x : Plane → K) :
    monomial p t * monomial (component v d e f) x =
      monomial (p * component v d e f)
        (fun i => scale t (component v d e f (i,false)) * x i) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (component v d e f j)]
  · have hscale : scale t (component v d e f j) * scale x j =
        scale (fun k => scale t (component v d e f (k,false)) * x k) j := by
      rcases j with ⟨k,l⟩
      cases l
      · rfl
      · change scale t (move v k, affine d e f k ^^ true) * scale x (k,true) =
          (scale t (move v k, affine d e f k ^^ false) * x k)⁻¹
        cases affine d e f k <;> simp [scale, mul_inv_rev, mul_comm]
    by_cases h : i = p (component v d e f j)
    · simp [monomial, Equiv.Perm.mul_apply, h, hscale]
    · simp [monomial, Equiv.Perm.mul_apply, h]
  · intro k _ hk
    simp [monomial, hk]
  · simp

private theorem monomial_neg (p : Equiv.Perm Axis) (t : Plane → K) :
    -monomial p t = monomial p (fun i => -t i) := by
  ext i ⟨j,k⟩
  by_cases h : i = p (j,k) <;> cases k <;> simp [monomial, h, scale]

private theorem monomial_identity (t : Plane → K) :
    monomial (component (false,false) false false false) t = torus t := by
  have h : component (false,false) false false false = 1 := by decide
  rw [h]
  ext i j
  by_cases hij : i = j <;> simp [torus, monomial, Matrix.diagonal, hij]

private def factorDiagonal (f : Factor) (z : K) (i : Axis) : K :=
  if i.1.1 = f.1 then
    if tensorBit f.2 i then z⁻¹ else z
  else 1

set_option maxHeartbeats 2000000 in
private theorem tensor_diagonal (f : Factor) (z : K) :
    tensorFactor f (slTorus z) = Matrix.diagonal (factorDiagonal f z) := by
  ext ⟨⟨b,q⟩,r⟩ ⟨⟨d,p⟩,s⟩
  rcases f with ⟨c,e⟩
  cases b <;> cases q <;> cases r <;> cases d <;> cases p <;> cases s <;>
    cases c <;> cases e <;> simp [tensorFactor, slTorus, factorDiagonal, tensorBit,
      scalarSign, Matrix.diagonal]

private theorem square_root_facts {z : K} (hz : z * z = -1) :
    z ≠ 0 ∧ z⁻¹ = -z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨hn, (eq_inv_of_mul_eq_one_right (a := z) (b := -z) ?_).symm⟩
  simp [hz]

private theorem original_lift {z : K} (hz : z * z = -1) (b : Bool) :
    tensorFactor (b,false) (slTorus z) * tensorFactor (b,true) (slTorus z) =
      originalX K b := by
  have hinv := (square_root_facts hz).2
  ext ⟨⟨d,p⟩,r⟩ j
  rw [tensor_diagonal, tensor_diagonal, Matrix.diagonal_mul]
  by_cases h : j = ((d,p),r)
  · subst j
    cases b <;> cases d <;> cases p <;> cases r <;>
      simp [factorDiagonal, tensorBit, originalX, originalSign, signMatrix, scalarSign, hinv, hz]
  · simp [Matrix.diagonal, originalX, signMatrix, Ne.symm h]

private theorem u_square {z : K} (hz : z * z = -1) (f : Factor) :
    tensorFactor f (slTorus z) * tensorFactor f (slTorus z) = blockMinus K f.1 := by
  have hinv := (square_root_facts hz).2
  ext ⟨⟨d,p⟩,r⟩ j
  rw [tensor_diagonal, Matrix.diagonal_mul]
  by_cases h : j = ((d,p),r)
  · subst j
    rcases f with ⟨b,c⟩
    cases b <;> cases c <;> cases d <;> cases p <;> cases r <;>
      simp [factorDiagonal, tensorBit, blockMinus, signMatrix, scalarSign, hinv, hz]
  · simp [Matrix.diagonal, blockMinus, signMatrix, Ne.symm h]

private theorem sl_centralizer (hK : (2 : K) ≠ 0) {z : K} (hz : z * z = -1)
    (A : Matrix Bool Bool K) (hA : A.det = 1) :
    A * slTorus z = slTorus z * A ↔ ∃ x : K, x ≠ 0 ∧ A = slTorus x := by
  obtain ⟨hn, hi⟩ := square_root_facts hz
  have hd : z⁻¹ ≠ z := by
    rw [hi]
    intro h
    apply (mul_ne_zero hK hn)
    linear_combination -h
  constructor
  · intro h
    have off (i j : Bool) (hij : i ≠ j) : A i j = 0 := by
      have he := congrArg (fun M : Matrix Bool Bool K => M i j) h
      rw [slTorus] at he
      change (A * Matrix.diagonal (fun r : Bool => if r then z⁻¹ else z)) i j =
        (Matrix.diagonal (fun r : Bool => if r then z⁻¹ else z) * A) i j at he
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (A i j)] at he
      by_contra hzero
      have hh := mul_left_cancel₀ hzero he
      cases i <;> cases j
      · exact hij rfl
      · exact hd (by simpa only [if_true, Bool.false_eq_true, if_false] using hh)
      · exact hd (by simpa only [if_true, Bool.false_eq_true, if_false] using hh.symm)
      · exact hij rfl
    have hdiag : A = Matrix.diagonal (fun i => A i i) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [Matrix.diagonal, hij, off i j hij]
    have hh : A false false * A true true = 1 := by
      rw [hdiag, Matrix.det_diagonal, Fintype.prod_bool] at hA
      simpa [mul_comm] using hA
    have hx : A false false ≠ 0 := by intro hzero; simp [hzero] at hh
    refine ⟨_, hx, ?_⟩
    rw [hdiag, slTorus]
    congr 1
    funext r
    cases r
    · rfl
    · simpa using eq_inv_of_mul_eq_one_right hh
  · rintro ⟨x, _, rfl⟩
    ext i j
    rw [slTorus, slTorus, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst j; simp [mul_comm]
    · simp [Matrix.diagonal, hij]

private theorem tensor_torus_product (a : Factor → K) :
    slTorusProduct a = torus (factorCoordinates a) := by
  unfold slTorusProduct
  simp only [tensor_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨⟨b,q⟩,r⟩
  cases b <;> cases q <;> cases r <;>
    simp [factorDiagonal, tensorBit, scale, factorCoordinates, mul_inv_rev, mul_comm]

private theorem coordinates_surj (t : Plane → K) (ht : ∀ p, t p ≠ 0)
    (hs : ∀ x : K, ∃ y : K, y * y = x) :
    ∃ a : Factor → K, (∀ f, a f ≠ 0) ∧ factorCoordinates a = t := by
  choose a ha using fun b : Bool => hs (t (b,false) * t (b,true))
  have hna (b : Bool) : a b ≠ 0 := by
    intro h
    exact (mul_ne_zero (ht _) (ht _)) (by simpa [h] using (ha b).symm)
  refine ⟨fun f => if f.2 then t (f.1,false) / a f.1 else a f.1, ?_, ?_⟩
  · rintro ⟨b,q⟩
    cases q <;> simp [hna, ht]
  · funext ⟨b,q⟩
    cases q
    · change a b * (t (b,false) / a b) = t (b,false)
      calc
        _ = t (b,false) * (a b * (a b)⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = _ := by simp [hna b]
    · change a b * (t (b,false) / a b)⁻¹ = t (b,true)
      rw [inv_div, div_eq_mul_inv, ← mul_assoc, ha]
      field_simp [ht]

private def vImage (f : Factor) (i : Axis) : Axis :=
  if i.1.1 = f.1 then ((i.1.1,!i.1.2), if f.2 then i.2 else !i.2) else i

private theorem v_invol (f : Factor) (i : Axis) : vImage f (vImage f i) = i := by
  rcases i with ⟨⟨b,q⟩,r⟩
  rcases f with ⟨c,e⟩
  by_cases h : b = c <;> cases e <;> simp [vImage, h]

private def vPerm (f : Factor) : Equiv.Perm Axis where
  toFun := vImage f
  invFun := vImage f
  left_inv := v_invol f
  right_inv := v_invol f

private def vWeight (K : Type*) [Field K] (f : Factor) (i : Axis) : K :=
  if i.1.1 = f.1 then scalarSign K (f.2 == i.1.2) else 1

set_option maxHeartbeats 3000000 in
private theorem v_entry (f : Factor) (i j : Axis) :
    factorV K f i j = if i = vImage f j then vWeight K f j else 0 := by
  rcases f with ⟨c,e⟩
  rcases i with ⟨⟨b,q⟩,r⟩
  rcases j with ⟨⟨d,p⟩,s⟩
  cases b <;> cases q <;> cases r <;> cases d <;> cases p <;> cases s <;>
    cases c <;> cases e <;> simp [factorV, tensorFactor, quaternionV, tensorBit,
      vImage, vWeight, scalarSign]

private theorem v_det (f : Factor) : (factorV K f).det = 1 := by
  have he : factorV K f = ((vPerm f)⁻¹).permMatrix K *
      Matrix.diagonal (vWeight K f) := by
    ext i j
    rw [Matrix.mul_diagonal, v_entry]
    have hij : j = vImage f i ↔ i = vImage f j := by
      constructor <;> intro h <;> rw [h, v_invol]
    simp [Equiv.Perm.permMatrix, eq_comm, vPerm, hij]
  have hs : (vPerm f).sign = 1 := by
    rcases f with ⟨b,c⟩
    cases b <;> cases c <;> decide
  rw [he, Matrix.det_mul, Matrix.det_permutation, Equiv.Perm.sign_inv, hs, Matrix.det_diagonal]
  rcases f with ⟨b,c⟩
  cases b <;> cases c <;>
    simp [Fintype.prod_prod_type, vWeight, scalarSign]

private theorem v_opposite (f : Factor) (j : Axis) :
    vImage f (opposite j) = opposite (vImage f j) := by
  rcases j with ⟨⟨b,q⟩,r⟩
  rcases f with ⟨c,e⟩
  by_cases h : b = c <;> cases e <;> simp [vImage, opposite, h]

private theorem v_form (f : Factor) : preserves (factorV K f) := by
  intro j k
  rw [Finset.sum_eq_single (vImage f j)]
  · rw [v_entry, if_pos rfl, v_entry, ← v_opposite]
    change vWeight K f j * (if vPerm f (opposite j) = vPerm f k
      then vWeight K f k else 0) = _
    simp only [(vPerm f).injective.eq_iff]
    split_ifs with h
    · subst k
      rcases j with ⟨⟨b,q⟩,r⟩
      rcases f with ⟨c,e⟩
      by_cases hb : b = c <;> cases e <;> cases q <;>
        simp [vWeight, opposite, hb, scalarSign]
    · simp
  · intro i _ hi
    simp [v_entry, hi]
  · simp

private theorem v_square (f : Factor) : factorV K f * factorV K f = blockMinus K f.1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (vImage f j)]
  · simp only [v_entry, v_invol]
    by_cases hij : i = j
    · subst i
      rcases f with ⟨b,c⟩
      rcases j with ⟨⟨d,q⟩,r⟩
      cases b <;> cases c <;> cases d <;> cases q <;>
        simp [vWeight, vImage, blockMinus, signMatrix, scalarSign]
    · simp [blockMinus, signMatrix, Matrix.diagonal, hij]
  · intro k _ hk
    simp [v_entry, hk]
  · simp

private theorem no_block_scalar (hK : (2 : K) ≠ 0) (b : Bool) :
    ¬ adjointEq (blockMinus K b) 1 := by
  rintro (h | h)
  · have he := congrArg (fun M : Matrix Axis Axis K => M ((b,false),false) ((b,false),false)) h
    have he' : scalarSign K true = scalarSign K false := by
      simpa [blockMinus, signMatrix, scalarSign] using he
    exact Bool.noConfusion (sign_inj hK he')
  · have he := congrArg (fun M : Matrix Axis Axis K => M ((!b,false),false) ((!b,false),false)) h
    have he' : scalarSign K false = scalarSign K true := by
      cases b <;> simpa [blockMinus, signMatrix, scalarSign] using he
    exact Bool.noConfusion (sign_inj hK he')

private theorem original_sign_shift (f : Factor) (b : Bool) (j : Axis) :
    originalSign b j.1 =
      (((f.1 == b) && (j.1.1 == b)) ^^ originalSign b (vImage f j).1) := by
  rcases f with ⟨c,e⟩
  rcases j with ⟨⟨d,q⟩,r⟩
  cases b <;> cases c <;> cases d <;> cases q <;> rfl

private theorem v_intertwine (f : Factor) (b : Bool) :
    factorV K f * originalX K b =
      (if f.1 = b then blockMinus K b else 1) * (originalX K b * factorV K f) := by
  have hdiag : (if f.1 = b then blockMinus K b else 1 : Matrix Axis Axis K) =
      signMatrix K (fun p => (f.1 == b) && (p.1 == b)) := by
    rcases f with ⟨c,e⟩
    ext i j
    cases b <;> cases c <;>
      simp [blockMinus, signMatrix, scalarSign, Matrix.diagonal, Matrix.one_apply]
  ext i j
  simp only [hdiag, originalX, signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = vImage f j
  · subst i
    have hb : (vImage f j).1.1 = j.1.1 := by unfold vImage; split <;> rfl
    rw [hb, original_sign_shift f b j, xor_sign]
    ring
  · simp [v_entry, hij]

private theorem v_adjoint (hK : (2 : K) ≠ 0) (f : Factor) (b : Bool) :
    adjointEq (factorV K f * originalX K b) (originalX K b * factorV K f) ↔ f.1 ≠ b := by
  rw [v_intertwine]
  by_cases h : f.1 = b
  · simp only [h, if_true, ne_eq, not_true_eq_false, iff_false]
    have hd : (originalX K b * factorV K f).det ≠ 0 := by
      rw [Matrix.det_mul, v_det, mul_one]
      rw [originalX, signMatrix, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => by cases originalSign b i.1 <;> simp [scalarSign])
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    intro he
    apply no_block_scalar hK b
    rcases he with he | he
    · exact Or.inl (hu.mul_right_cancel (by simpa using he))
    · exact Or.inr (hu.mul_right_cancel (by simpa using he))
  · simp [h, adjointEq]

private theorem v_torus (f : Factor) (t : Plane → K) :
    factorV K f * torus t = torus (factorAction f t) * factorV K f := by
  ext i j
  simp only [torus, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = vImage f j
  · subst i
    have he : scale (factorAction f t) (vImage f j) = scale t j := by
      rcases j with ⟨⟨b,q⟩,r⟩
      rcases f with ⟨c,e⟩
      by_cases hb : b = c <;> cases e <;> cases r <;>
        simp [vImage, factorAction, hb, scale]
    rw [he, mul_comm]
  · simp [v_entry, h]

private theorem bridge (K : Type*) [Field K] :
    blockMinus K true = signMatrix K (step false) ∧
    originalX K false * originalX K true = -signMatrix K (step true) := by
  constructor
  · unfold blockMinus
    congr 1
    funext ⟨b,q⟩
    cases b <;> rfl
  · unfold originalX signMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext ⟨⟨b,q⟩,r⟩ j
    by_cases h : ((b,q),r) = j
    · subst j
      cases b <;> cases q <;> simp [originalSign, step, scalarSign]
    · simp [Matrix.diagonal, h]

private theorem signature_obstruction (e d : Bool) (h : e = true ∨ d = true) :
    ∃ p : Plane, ∀ q : Plane,
      originalSign false p ≠ (e ^^ originalSign false q) ∨
      originalSign true p ≠ (d ^^ originalSign true q) := by
  cases e <;> cases d
  · simp at h
  all_goals decide

set_option maxHeartbeats 1000000 in
private theorem original_centralizer (hK : (2 : K) ≠ 0) (M : Matrix Axis Axis K)
    (hd : M.det = 1) :
    (∀ b : Bool, adjointEq (M * originalX K b) (originalX K b * M)) ↔
      ∀ i j : Axis, (∃ b : Bool, originalSign b i.1 ≠ originalSign b j.1) → M i j = 0 := by
  constructor
  · intro h
    have hh (b : Bool) : ∃ e : Bool, M * originalX K b =
        scalarSign K e • (originalX K b * M) := by
      rcases h b with h' | h'
      · exact ⟨false, by simpa [scalarSign] using h'⟩
      · exact ⟨true, by simpa [scalarSign] using h'⟩
    obtain ⟨e, he⟩ := hh false
    obtain ⟨d, hd'⟩ := hh true
    have colors (b s : Bool) (hb : M * originalX K b = scalarSign K s • (originalX K b * M))
        (i j : Axis) (hn : M i j ≠ 0) :
        originalSign b j.1 = (s ^^ originalSign b i.1) := by
      have hc := congrArg (fun N : Matrix Axis Axis K => N i j) hb
      apply sign_inj hK
      apply mul_right_cancel₀ hn
      rw [xor_sign]
      simpa only [originalX, signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, mul_assoc,
        mul_comm (scalarSign K (originalSign b j.1)) (M i j)] using hc
    have hed : e = false ∧ d = false := by
      by_contra hbad
      have hne : e = true ∨ d = true := by
        cases e <;> cases d <;> simp at hbad ⊢
      obtain ⟨p, hp⟩ := signature_obstruction e d hne
      have hz (i : Axis) : M i (p,false) = 0 := by
        by_contra hn
        exact (hp i.1).elim (fun hc => hc (colors false e he i _ hn))
          (fun hc => hc (colors true d hd' i _ hn))
      have hdet : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (p,false) hz
      exact one_ne_zero (hd.symm.trans hdet)
    obtain ⟨rfl,rfl⟩ := hed
    rintro i j ⟨b,hb⟩
    by_contra hn
    cases b
    · exact hb (by simpa using (colors false false he i j hn).symm)
    · exact hb (by simpa using (colors true false hd' i j hn).symm)
  · intro h b
    left
    ext i j
    simp only [originalX, signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases he : originalSign b i.1 = originalSign b j.1
    · rw [he, mul_comm]
    · simp [h i j ⟨b,he⟩]

private theorem factor_action_coordinates (f : Factor) (a : Factor → K) :
    factorAction f (factorCoordinates a) =
      factorCoordinates (fun g => if g = f then (a g)⁻¹ else a g) := by
  rcases f with ⟨b,e⟩
  funext ⟨d,q⟩
  cases b <;> cases e <;> cases d <;> cases q <;>
    simp [factorAction, factorCoordinates, mul_inv_rev, mul_comm]

private theorem root_expand (c : K) :
    originalRoot c = 1 + Matrix.single ((false,true),false) ((true,true),false) c +
      Matrix.single ((true,true),true) ((false,true),true) (-c) := by
  simp [originalRoot, Matrix.transvection, Matrix.add_mul, Matrix.mul_add]

set_option maxHeartbeats 2500000 in
private theorem root_properties (c : K) :
    (originalRoot c).det = 1 ∧ preserves (originalRoot c) ∧
    (∀ b : Bool, originalRoot c * originalX K b = originalX K b * originalRoot c) ∧
    (c ≠ 0 → ∀ (p : Equiv.Perm Axis) (t : Plane → K), originalRoot c ≠ monomial p t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold originalRoot
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ (by decide),
      Matrix.det_transvection_of_ne _ _ (by decide), mul_one]
  · rw [root_expand]
    rintro ⟨⟨b,q⟩,r⟩ ⟨⟨d,p⟩,s⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply, opposite]
    cases b <;> cases q <;> cases r <;> cases d <;> cases p <;> cases s <;> simp
  · intro b
    ext ⟨⟨d,q⟩,r⟩ ⟨⟨e,p⟩,s⟩
    simp only [originalX, signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, root_expand,
      Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    cases b <;> cases d <;> cases q <;> cases r <;> cases e <;> cases p <;> cases s <;>
      simp [originalSign, scalarSign]
  · intro hc p t h
    let j : Axis := ((true,true),false)
    let i : Axis := ((false,true),false)
    have hn : ∀ k : Axis, (originalRoot c) k j ≠ 0 → k = p j := by
      intro k hk
      by_contra he
      exact hk (by simp [h, monomial, he])
    have hi : originalRoot c i j ≠ 0 := by
      simpa [root_expand, i, j, Matrix.single_apply, Matrix.one_apply] using hc
    have hj : originalRoot c j j ≠ 0 := by
      simp [root_expand, j]
    exact (show i ≠ j by decide) ((hn i hi).trans (hn j hj).symm)

private theorem paired_normal_form (b : Bool) :
    pairedV K b = monomial (component (false,false) true false (!b)) (fun _ => 1) := by
  ext i j
  rw [pairedV, Matrix.mul_apply, Finset.sum_eq_single (vImage (b,true) j)]
  · simp only [v_entry]
    rcases j with ⟨⟨d,q⟩,r⟩
    cases b <;> cases d <;> cases q <;> cases r <;>
      simp [vImage, vWeight, scalarSign, monomial, component, perm, affine, move, scale]
    all_goals split <;> simp
  · intro k _ hk
    simp [v_entry, hk]
  · simp

private theorem paired_original (b : Bool) :
    pairedV K b = monomial (component (false,false) true false (!b)) (fun _ => 1) ∧
    (∀ d : Bool, pairedV K b * originalX K d = originalX K d * pairedV K b) := by
  refine ⟨paired_normal_form b, ?_⟩
  intro d
  rw [paired_normal_form]
  ext i j
  simp only [originalX, signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = component (false,false) true false (!b) j
  · have hs : i.1 = j.1 := by
      rw [hij]
      rcases j with ⟨⟨x,y⟩,r⟩
      simp [component, perm, move]
    rw [hs, mul_comm]
  · simp [monomial, hij]

private theorem paired_center :
    pairedV K false * pairedV K true = monomial centerFlip (fun _ => 1) := by
  rw [paired_normal_form, paired_normal_form, monomial_product]
  have he : component (false,false) true false (!false) *
      component (false,false) true false (!true) = centerFlip := by decide
  rw [he]
  congr 1
  funext i
  simp [scale]

private theorem sign_matrix_torus (s : Plane → Bool) :
    signMatrix K s = torus (scalarSign K ∘ s) ∧ signMatrix K s * signMatrix K s = 1 := by
  constructor
  · unfold signMatrix torus
    congr 1
    funext ⟨p,r⟩
    change scalarSign K (s p) = (if r then (scalarSign K (s p))⁻¹ else scalarSign K (s p))
    generalize s p = z
    cases r <;> cases z <;> simp [scalarSign]
  · unfold signMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      change scalarSign K (s i.1) * scalarSign K (s i.1) = 1
      cases hz : s i.1 <;> simp [hz, scalarSign]
    · simp [Matrix.diagonal, h]

private theorem projective_signs (M : Matrix Axis Axis K) :
    projectivelyCentralizes M ↔
      ∀ b : Bool, adjointEq (M * signMatrix K (step b)) (signMatrix K (step b) * M) := by
  constructor
  · intro h b
    obtain ⟨e, he⟩ := h b
    cases e
    · left
      ext i j
      simpa [signMatrix, scalarSign, Matrix.mul_diagonal, Matrix.diagonal_mul] using he i j
    · right
      ext i j
      cases hb : step b i.1 <;>
        simpa [hb, signMatrix, scalarSign, Matrix.mul_diagonal, Matrix.diagonal_mul] using he i j
  · intro h b
    rcases h b with he | he
    · refine ⟨false, fun i j => ?_⟩
      simpa [signMatrix, scalarSign, Matrix.mul_diagonal, Matrix.diagonal_mul] using
        congrArg (fun N : Matrix Axis Axis K => N i j) he
    · refine ⟨true, fun i j => ?_⟩
      cases hb : step b i.1 <;>
        simpa [hb, signMatrix, scalarSign, Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrArg (fun N : Matrix Axis Axis K => N i j) he

private theorem quaternion_construction (hK : (2 : K) ≠ 0) : QuaternionConstruction K :=
  ⟨fun _ hz => ⟨original_lift hz, u_square hz, sl_centralizer hK hz⟩,
    tensor_torus_product, coordinates_surj, fun f => ⟨v_det f, v_form f, v_square f⟩,
    no_block_scalar hK, v_intertwine, v_adjoint hK, v_torus, original_centralizer hK, factor_action_coordinates, root_properties, paired_original, paired_center, sign_matrix_torus, projective_signs, bridge K⟩

end OMA.S_mo_416943

open OMA.S_mo_416943 in
theorem OMA.solution : type_of% @OMA.S_mo_416943.main := by
  intro K _ hK
  exact ⟨classify hK, normal_form_inj, component_mul, component_inj, component_center,
    torus_action, center_action, dihedral, fun u v a b c d e f t x =>
      monomial_product (component u a b c) v d e f t x,
    fun u a b c t => monomial_neg (component u a b c) t, monomial_identity, quaternion_construction hK⟩
