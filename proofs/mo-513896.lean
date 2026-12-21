import OMAStatements.S_mo_513896

/-!
Normalize the complete intersection by its first coordinate. On the affine
chart, eliminating T gives the original Weierstrass equation. Dependent
gradients would force a double root with y=0. Translation describes the
covering map, and the parallelogram law gives its height formula.
-/

namespace FourCovering

open OMA.S_mo_513896 WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

omit [Field K] [CharZero K] [DecidableEq K] in
private theorem vec_ext {w z : Fin 4 → K} (h0 : w 0 = z 0) (h1 : w 1 = z 1)
    (h2 : w 2 = z 2) (h3 : w 3 = z 3) : w = z := by
  funext i
  fin_cases i <;> assumption

omit [CharZero K] [DecidableEq K] in
private theorem homogeneous (A u v a : K) {w : Fin 4 → K} (h : quadrics A u v w) :
    quadrics A u v (a • w) := by
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination a^2 * h₁
  · linear_combination a^2 * h₂

omit [CharZero K] [DecidableEq K] in
private theorem unique_normal {w z : Fin 4 → K} (hw : normal w) (hz : normal z)
    (a : K) (ha : a ≠ 0) (eqn : w = a • z) : w = z := by
  have v0 : w 0 = a*z 0 := congrFun eqn 0
  have v2 : w 2 = a*z 2 := congrFun eqn 2
  have v3 : w 3 = a*z 3 := congrFun eqn 3
  rcases hw with h | rfl | rfl <;> rcases hz with k | rfl | rfl
  · have h₁ : a = 1 := by simpa [h,k] using v0.symm
    simpa [h₁] using eqn
  · simp [h, originVec] at v0
  · simp [h, markedVec] at v0
  · simp [k, originVec] at v0
    exact (ha v0.symm).elim
  · rfl
  · simp [originVec,markedVec] at v2
  · simp [k, markedVec] at v0
    exact (ha v0.symm).elim
  · simp [originVec,markedVec] at v3
  · rfl

omit [CharZero K] in
private theorem normalized (A u v : K) (w : Fin 4 → K) (hw : w ≠ 0)
    (hq : quadrics A u v w) :
    ∃! c : model A u v, ∃ a : K, a ≠ 0 ∧ w = a • c.val := by
  have existsRep : ∃ c : model A u v, ∃ a : K, a ≠ 0 ∧ w = a • c.val := by
    by_cases h0 : w 0 = 0
    · have h₁ := hq.1
      have h₂ := hq.2
      simp only [h0, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h₁ h₂
      have hX : w 1 = 0 := by
        rcases mul_eq_zero.mp h₁ with ht | hx
        · rw [ht, zero_mul] at h₂
          exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h₂.symm
        · exact hx
      rw [hX, zero_pow (by decide : 2 ≠ 0)] at h₂
      rcases mul_eq_zero.mp h₂ with ht | hy
      · have ny : w 2 ≠ 0 := fun h => hw (vec_ext h0 hX h ht)
        refine ⟨⟨originVec K, by simp [quadrics,originVec], Or.inr (Or.inl rfl)⟩, w 2, ny, ?_⟩
        apply vec_ext <;> simp [originVec, h0, hX, ht]
      · have nt : w 3 ≠ 0 := fun h => hw (vec_ext h0 hX hy h)
        refine ⟨⟨markedVec K, by simp [quadrics,markedVec], Or.inr (Or.inr rfl)⟩, w 3, nt, ?_⟩
        apply vec_ext <;> simp [markedVec, h0, hX, hy]
    · refine ⟨⟨(w 0)⁻¹ • w, homogeneous _ _ _ _ hq, Or.inl (by simp [Pi.smul_apply,h0])⟩,
        w 0, h0, ?_⟩
      simp [smul_smul,h0]
  obtain ⟨c,a,ha,eqA⟩ := existsRep
  refine ⟨c, ⟨a,ha,eqA⟩, ?_⟩
  rintro z ⟨b,hb,eqB⟩
  apply Subtype.ext
  apply unique_normal z.property.2 c.property.2 (b⁻¹*a) (mul_ne_zero (inv_ne_zero hb) ha)
  calc z.val = b⁻¹ • (b • z.val) := by simp [smul_smul,hb]
       _ = b⁻¹ • (a • c.val) := by rw [← eqB, eqA]
       _ = (b⁻¹*a) • c.val := smul_smul _ _ _

omit [CharZero K] [DecidableEq K] in
private theorem on_curve (A B x y : K) : (curve A B).Equation x y ↔ y^2 = x^3+A*x+B := by
  rw [equation_iff]
  simp [curve]

private theorem affine_chart {A B u v x y t : K} (pv : v ≠ 0)
    (point : v^2 = u^3+A*u+B) :
    (t*(x-u) = y+v ∧ t*(y-v) = x^2+u*x+u^2+A) ↔
    y^2 = x^3+A*x+B ∧
      ((x = u ∧ y = -v ∧ t = (3*u^2+A)/(-2*v)) ∨
       (x ≠ u ∧ t = (y+v)/(x-u))) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · linear_combination -(y-v)*h₁ + (x-u)*h₂ + point
    · by_cases hx : x = u
      · subst x
        have hy : y = -v := eq_neg_of_add_eq_zero_left (by simpa using h₁.symm)
        refine Or.inl ⟨rfl,hy, (eq_div_iff (mul_ne_zero (by norm_num) pv)).mpr ?_⟩
        rw [hy] at h₂
        linear_combination h₂
      · exact Or.inr ⟨hx,(eq_div_iff (sub_ne_zero.mpr hx)).mpr h₁⟩
  · rintro ⟨eqn, ⟨rfl,rfl,rfl⟩ | ⟨ne,rfl⟩⟩
    · constructor
      · ring
      · field_simp
        ring
    · have nz := sub_ne_zero.mpr ne
      constructor
      · field_simp
      · field_simp
        linear_combination eqn-point



omit [CharZero K] [DecidableEq K] in
private theorem frame (A u v x y t : K) :
    quadrics A u v ![1,x,y,t] ↔
      t*(x-u) = y+v ∧ t*(y-v) = x^2+u*x+u^2+A := by
  simp [quadrics, add_assoc]

omit [CharZero K] [DecidableEq K] in
private theorem read_chart {A u v : K} (z : model A u v) (h : z.val 0 = 1) :
    z.val 3*(z.val 1-u) = z.val 2+v ∧
    z.val 3*(z.val 2-v) = (z.val 1)^2+u*z.val 1+u^2+A := by
  simpa [quadrics, h, add_assoc] using z.property.1

omit [CharZero K] [DecidableEq K] in
private theorem pole_ne : originVec K ≠ markedVec K := by
  intro h
  have e := congrFun h 2
  simp [originVec,markedVec] at e

variable {A B u v : K} [(curve A B).IsElliptic]

omit [CharZero K] [DecidableEq K] in
private theorem marked_eq (hP : (curve A B).Nonsingular u v) :
    v^2 = u^3+A*u+B := (on_curve ..).mp (equation_iff_nonsingular.mpr hP)

private theorem regular (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0)
    (Q : (curve A B).Point) :
    quadrics A u v (coords A B u v Q) ∧ normal (coords A B u v Q) := by
  cases Q with
  | zero => simp [coords,quadrics,normal,originVec]
  | some x y h =>
    have e := marked_eq h
    by_cases xu : x = u
    · subst x
      by_cases yv : y = v
      · simp [coords,yv,quadrics,normal,markedVec]
      · have sq : y^2 = v^2 := e.trans (marked_eq hP).symm
        have hy := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left yv
        simp only [coords, if_neg yv]
        exact ⟨(frame ..).mpr ((affine_chart pv (marked_eq hP)).mpr
          ⟨e,Or.inl ⟨rfl,hy,rfl⟩⟩), Or.inl rfl⟩
    · simp only [coords, if_neg xu]
      exact ⟨(frame ..).mpr ((affine_chart pv (marked_eq hP)).mpr
        ⟨e,Or.inr ⟨xu,rfl⟩⟩), Or.inl rfl⟩

private noncomputable def embed (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0)
    (Q : (curve A B).Point) : model A u v := ⟨_, regular hP pv Q⟩

private noncomputable def decode (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0)
    (z : model A u v) : (curve A B).Point := by
  classical
  exact if hz : z.val 0 = 1 then .mk ((on_curve ..).mpr
    (((affine_chart pv (marked_eq hP)).mp (read_chart z hz)).1))
  else if z.val = markedVec K then .some u v hP else .zero

private theorem decode_embed (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0) :
    Function.LeftInverse (decode hP pv) (embed hP pv) := by
  intro Q
  cases Q with
  | zero =>
    have hz : originVec K 0 ≠ 1 := zero_ne_one
    simp [decode,embed,coords,pole_ne,hz]
  | some x y h =>
    by_cases xu : x = u
    · subst x
      by_cases yv : y = v
      · subst y
        simp [decode,embed,coords,markedVec]
      · simp [decode,embed,coords,yv,Point.mk]
    · simp [decode,embed,coords,xu,Point.mk]

private theorem embed_decode (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0) :
    Function.RightInverse (decode hP pv) (embed hP pv) := by
  intro z
  apply Subtype.ext
  change coords A B u v (decode hP pv z) = z.val
  by_cases hz : z.val 0 = 1
  · have h := (affine_chart pv (marked_eq hP)).mp (read_chart z hz)
    have representative : ![1,z.val 1,z.val 2,z.val 3] = z.val :=
      vec_ext hz.symm rfl rfl rfl
    calc coords A B u v (decode hP pv z) = ![1,z.val 1,z.val 2,z.val 3] := by
           rcases h.2 with ⟨xu,yv,t⟩ | ⟨xu,t⟩
           · have ny : z.val 2 ≠ v := by
               rw [yv]
               intro e
               have h2 : (2:K)*v = 0 := by linear_combination -e
               exact pv ((mul_eq_zero.mp h2).resolve_left (by norm_num))
             simp only [decode, dif_pos hz, Point.mk, coords, if_pos xu, if_neg ny]
             rw [t]
           · simp only [decode, dif_pos hz, Point.mk, coords, if_neg xu]
             rw [t]
         _ = z.val := representative
  · rcases z.property.2.resolve_left hz with ho | hm
    · have h0 : originVec K 0 ≠ 1 := zero_ne_one
      simp [decode,ho,pole_ne,coords,h0]
    · have h0 : markedVec K 0 ≠ 1 := zero_ne_one
      simp [decode,hm,coords,h0]


private theorem smooth (hP : (curve A B).Nonsingular u v) (pv : v ≠ 0)
    (z : model A u v) (a b : K)
    (dep : ∀ i, a*firstGradient u v z.val i+b*secondGradient A u v z.val i = 0) :
    a = 0 ∧ b = 0 := by
  rcases z.property.2 with hz | ho | hm
  · obtain ⟨h₁,h₂⟩ := read_chart z hz
    have dy := dep 2
    simp [firstGradient,secondGradient,hz] at dy
    have ab : a = b*z.val 3 := by linear_combination -dy
    by_cases bz : b = 0
    · exact ⟨by simp [ab,bz],bz⟩
    exfalso
    have dx := dep 1
    have dt := dep 3
    simp [firstGradient,secondGradient,hz,ab] at dx dt
    have tx : (z.val 3)^2 = 2*z.val 1+u := by
      have h : b*((z.val 3)^2-(2*z.val 1+u)) = 0 := by linear_combination dx
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bz)
    have hy : z.val 2 = 0 := by
      have h : b*(2*z.val 2) = 0 := by linear_combination dt-b*h₁
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bz)).resolve_left (by norm_num)
    have doubleRoot : 3*(z.val 1)^2+A = 0 := by
      rw [hy] at h₁ h₂
      linear_combination (z.val 3)*h₁-h₂-(z.val 1-u)*tx
    have onE := ((affine_chart pv (marked_eq hP)).mp (read_chart z hz)).1
    have ns := (nonsingular_iff' ..).mp (equation_iff_nonsingular.mp ((on_curve ..).mpr onE))
    simpa [curve,hy,doubleRoot] using ns.2
  · have dz := dep 0
    have dt := dep 3
    simp [ho,firstGradient,secondGradient,originVec] at dz dt
    exact ⟨dz,dt⟩
  · have dx := dep 1
    have dy := dep 2
    simp [hm,firstGradient,secondGradient,markedVec] at dx dy
    exact ⟨dx,dy⟩


omit [CharZero K] [DecidableEq K] in
private theorem to_plane_eq {A u v : K} {w : model A u v} (hz : w.val 0 = 1) :
    cubic A u v (w.val 1) (w.val 3) := by
  obtain ⟨h₁,h₂⟩ := read_chart w hz
  unfold cubic
  linear_combination w.val 3*h₁+h₂

private noncomputable def planeProj (A u v : K) (w : model A u v) : Compact (cubic A u v) := by
  classical
  exact if hz : w.val 0 = 1 then .affine _ _ (to_plane_eq hz)
    else if w.val = originVec K then .origin else .marked

private def planeBack (A u v : K) : Compact (cubic A u v) → model A u v
  | .origin => ⟨originVec K, by simp [quadrics,originVec], Or.inr (Or.inl rfl)⟩
  | .marked => ⟨markedVec K, by simp [quadrics,markedVec], Or.inr (Or.inr rfl)⟩
  | .affine x t h => ⟨![1,x,t*(x-u)-v,t], (frame ..).mpr (by
      constructor
      · ring
      · unfold cubic at h
        linear_combination h), Or.inl rfl⟩

private noncomputable def planeEquiv (A u v : K) : model A u v ≃ Compact (cubic A u v) where
  toFun := planeProj A u v
  invFun := planeBack A u v
  left_inv w := by
    apply Subtype.ext
    by_cases hz : w.val 0 = 1
    · simp only [planeProj,dif_pos hz,planeBack]
      refine vec_ext ?_ ?_ ?_ ?_
      · exact hz.symm
      · rfl
      · change w.val 3*(w.val 1-u)-v = w.val 2
        linear_combination (read_chart w hz).1
      · rfl
    · rcases w.property.2.resolve_left hz with ho | hm
      · have h0 : originVec K 0 ≠ 1 := zero_ne_one
        simp [planeProj,planeBack,ho,h0]
      · have h0 : markedVec K 0 ≠ 1 := zero_ne_one
        simp [planeProj,planeBack,hm,h0,Ne.symm pole_ne]
  right_inv c := by
    cases c with
    | affine x t h => simp [planeBack,planeProj]
    | origin =>
      have h0 : originVec K 0 ≠ 1 := zero_ne_one
      simp [planeBack,planeProj,h0]
    | marked =>
      have h0 : markedVec K 0 ≠ 1 := zero_ne_one
      simp [planeBack,planeProj,h0,Ne.symm pole_ne]

private def quarticForward (A u v : K) : Compact (cubic A u v) → Compact (quartic A u v)
  | .origin => .origin
  | .marked => .marked
  | .affine x t h => .affine t (2*x+u-t^2) (by
      unfold cubic at h
      unfold quartic
      linear_combination -4*h)

private def quarticBack (A u v : K) : Compact (quartic A u v) → Compact (cubic A u v)
  | .origin => .origin
  | .marked => .marked
  | .affine t z h => .affine ((z-u+t^2)/2) t (by
      unfold quartic at h
      unfold cubic
      linear_combination -(1/4:K)*h)

private def quarticEquiv (A u v : K) : Compact (cubic A u v) ≃ Compact (quartic A u v) where
  toFun := quarticForward A u v
  invFun := quarticBack A u v
  left_inv c := by
    cases c with
    | affine x t h => simp only [quarticForward,quarticBack,Compact.affine.injEq]; exact ⟨by ring,trivial⟩
    | origin | marked => rfl
  right_inv c := by
    cases c with
    | affine t z h => simp only [quarticForward,quarticBack,Compact.affine.injEq]; exact ⟨trivial,by ring⟩
    | origin | marked => rfl

private theorem small_models (A u v : K) :
    ∃ (e₃ : model A u v ≃ Compact (cubic A u v))
      (e₂ : Compact (cubic A u v) ≃ Compact (quartic A u v)), coordinateChanges e₃ e₂ := by
  refine ⟨planeEquiv A u v,quarticEquiv A u v,?_,?_,?_,rfl,rfl,fun _ _ _ => rfl⟩
  · intro w hz
    change affinePair (planeProj A u v w) = _
    simp [planeProj,hz,affinePair]
  · intro w ho
    have hz : originVec K 0 ≠ 1 := zero_ne_one
    change planeProj A u v w = _
    simp [planeProj,ho,hz]
  · intro w hm
    have hz : markedVec K 0 ≠ 1 := zero_ne_one
    change planeProj A u v w = _
    simp [planeProj,hm,hz,Ne.symm pole_ne]

private theorem quadratic_height {G : Type} [AddCommGroup G] (height : G → ℝ)
    (hzero : height 0 = 0)
    (para : ∀ X Y, height (X+Y)+height (X-Y) = 2*height X+2*height Y) (Q P : G) (n : ℕ) :
    height (n • Q - P) = (n : ℝ)*((n : ℝ)+1)*height Q+((n : ℝ)+1)*height P-(n : ℝ)*height (Q+P) := by
  have evenHeight : height (-P) = height P := by
    have h := para 0 P
    simp only [zero_add, zero_sub, hzero, mul_zero, zero_add] at h
    linarith only [h]
  have step (j : ℕ) :
      height ((j+2) • Q-P)+height (j • Q-P) = 2*height ((j+1) • Q-P)+2*height Q := by
    have h := para ((j+1) • Q-P) Q
    have a : (j+1) • Q - P + Q = (j+2) • Q-P := by simp only [add_nsmul,one_nsmul,two_nsmul]; abel
    have b : (j+1) • Q - P - Q = j • Q-P := by simp only [add_nsmul,one_nsmul]; abel
    rwa [a,b] at h
  induction n using Nat.twoStepInduction with
  | zero => simp [evenHeight]
  | one =>
    norm_num
    linarith only [para Q P]
  | more j ih₀ ih₁ =>
    have h := step j
    rw [ih₀,ih₁] at h
    push_cast at h ⊢
    linear_combination h

/-- Specialization to the four rational points used in the descent on 234446.a1.
The point (23,16) marks the covering. The other three points lie in its affine chart. -/
example (i : Fin 3) :
    let x := (![15,19,31] : Fin 3 → ℚ) i
    let y := (![40,4,88] : Fin 3 → ℚ) i
    let t := (![-7,-5,13] : Fin 3 → ℚ) i
    let z := (![4,36,-84] : Fin 3 → ℚ) i
    y^2 = x^3-1267*x+17230 ∧ t = (y+16)/(x-23) ∧
    quadrics (-1267) 23 16 ![1,x,y,t] ∧ cubic (-1267) 23 16 x t ∧
    z = 2*x+23-t^2 ∧ quartic (-1267) 23 16 t z := by
  fin_cases i <;> dsimp only [quadrics,cubic,quartic] <;> decide +kernel

example (x y : ℚ) :
    y^2+x*y = x^3-x^2-79*x+289 ↔
    (8*y+4*x)^2 = (4*x-1)^3-1267*(4*x-1)+17230 := by
  constructor
  · intro h
    linear_combination 64*h
  · intro h
    linear_combination (1/64:ℚ)*h

end FourCovering

open OMA.S_mo_513896 in
theorem OMA.solution : type_of% @OMA.S_mo_513896.main := by
  intro K fieldK charK decK A B u v elliptic hP pv
  refine ⟨FourCovering.normalized A u v, FourCovering.smooth hP pv, ?_⟩
  let P : (curve A B).Point := .some u v hP
  let e : (curve A B).Point ≃ model A u v :=
    ⟨FourCovering.embed hP pv, FourCovering.decode hP pv,
     FourCovering.decode_embed hP pv, FourCovering.embed_decode hP pv⟩
  let cover (z : model A u v) := (4 : ℕ) • e.symm z - P
  have image (Q : (curve A B).Point) : cover (e Q) = (4 : ℕ) • Q-P := by simp [cover]
  refine ⟨e,cover,fun _ => rfl,image,?_,?_,?_⟩
  · intro T ht Q
    rw [image, nsmul_add, ht]
    abel
  · obtain ⟨e₃,e₂,charts⟩ := FourCovering.small_models A u v
    refine ⟨e₃,e₂,fun z => (3 : ℕ) • e.symm (e₃.symm z) - P,
      fun z => (2 : ℕ) • e.symm (e₃.symm (e₂.symm z)) - P,charts,?_⟩
    intro Q
    simp [P]
  · intro height zeroHeight para n Q
    exact FourCovering.quadratic_height height zeroHeight para Q P n
