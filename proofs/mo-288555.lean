import OMAStatements.S_mo_288555

/-!
Source: https://mathoverflow.net/questions/288555
Credit: @Cameron-Lyons (Codex)

Linearizing the three quadrics on the coordinate axes makes it possible
to recover the entire projective stabilizer by cancellation. We work
on projective triples for the action and for the count of fixed points.
The last seven evaluations in the proof about quadrics implement
interpolation at 0, 1, -1, 2, -2, 3 and infinity.
-/

namespace OMA.S_mo_288555
noncomputable section
open scoped Classical
open Projectivization

theorem picard_bound (a b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : 2*b ≤ a)
    (h2 : b+c ≤ a) (hk : kSquare a b c = kSquare 1 0 0) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  unfold kSquare at hk
  omega

def e {n : ℕ} (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

theorem e_ne {n : ℕ} (i : Fin n) : e i ≠ 0 := by
  intro h
  simpa [e] using congrFun h i

theorem expand4 (A : Lin 4) (x : Vec 4) : A x =
    x 0 • A (e 0) + x 1 • A (e 1) + x 2 • A (e 2) + x 3 • A (e 3) := by
  simp only [← map_smul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [e]

theorem expand3 (A : Lin 3) (x : Vec 3) : A x =
    x 0 • A (e 0) + x 1 • A (e 1) + x 2 • A (e 2) := by
  simp only [← map_smul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [e]

def polar (u v : Vec 4) : Vec 3 := q (u+v) - q u - q v

theorem equivariant {A : Lin 4} {B C : Lin 3} (h : compatible A B C) (x y : Vec 4) :
    polar (A x) (A y) = B (polar x y) := by
  rw [polar, ← map_add, h.1, h.1, h.1, polar, map_sub, map_sub]

theorem pol0 (x y : Vec 4) :
    polar x y 0 = x 0*y 2+x 2*y 0-2*x 1*y 1 := by simp [polar, q]; ring
theorem pol1 (x y : Vec 4) :
    polar x y 1 = x 0*y 3+x 3*y 0-x 1*y 2-x 2*y 1 := by simp [polar, q]; ring
theorem pol2 (x y : Vec 4) :
    polar x y 2 = x 1*y 3+x 3*y 1-2*x 2*y 2 := by simp [polar, q]; ring

theorem zeros (x : Vec 4) : r x = 0 ↔ x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h2, h3⟩
    funext i
    fin_cases i <;> simp [r, h0, h2, h3]

theorem twoColumns {A : Lin 4} {B C : Lin 3} (h : compatible A B C) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ A (e 0) = a • e 0 ∧ A (e 1) = b • e 1 := by
  have hp : r (e 1) = 0 := (zeros _).mpr (by simp [e])
  have h1 := (zeros _).mp (show r (A (e 1)) = 0 by rw [h.2, hp, map_zero])
  let b := A (e 1) 1
  have hb : A (e 1) = b • e 1 := by
    funext i
    fin_cases i <;> simp [b, e, h1.1, h1.2.1, h1.2.2]
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_smul] at hb
    exact e_ne _ (A.map_eq_zero_iff.mp hb)
  have ht : polar (e 0) (e 1) = 0 := by
    funext i
    fin_cases i <;> simp [polar, q, e]
  have hp' : polar (A (e 0)) (b • e 1) = 0 := by
    rw [← hb, equivariant h, ht, map_zero]
  have f1 := congrFun hp' 0
  have f2 := congrFun hp' 1
  have f3 := congrFun hp' 2
  rw [pol0] at f1
  rw [pol1] at f2
  rw [pol2] at f3
  simp [e, hb0] at f1 f2 f3
  let a := A (e 0) 0
  have ha : A (e 0) = a • e 0 := by
    funext i
    fin_cases i <;> simp [a, e, f1, f2, f3]
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_smul] at ha
    exact e_ne _ (A.map_eq_zero_iff.mp ha)
  exact ⟨a,b,ha0,hb0,ha,hb⟩

theorem rels {A : Lin 4} {B C : Lin 3} (h : compatible A B C) :
    polar (A (e 0)) (A (e 2)) = -q (A (e 1)) ∧
    polar (A (e 0)) (A (e 3)) = -polar (A (e 1)) (A (e 2)) ∧
    polar (A (e 1)) (A (e 3)) = -q (A (e 2)) ∧ q (A (e 3)) = 0 := by
  have h02 : polar (e 0) (e 2) = -q (e 1) := by
    funext i
    fin_cases i <;> simp [polar, q, e]
  have h03 : polar (e 0) (e 3) = -polar (e 1) (e 2) := by
    funext i
    fin_cases i <;> simp [polar, q, e]
  have h13 : polar (e 1) (e 3) = -q (e 2) := by
    funext i
    fin_cases i <;> simp [polar, q, e]
  have h3 : q (e 3) = 0 := by
    funext i
    fin_cases i <;> simp [q, e]
  simp only [equivariant h, h.1, h02, h03, h13, h3, map_neg, map_zero, and_self]

theorem solve_columns {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (v u : Vec 4)
    (h02 : polar (a • e 0) v = -q (b • e 1))
    (h03 : polar (a • e 0) u = -polar (b • e 1) v)
    (h13 : polar (b • e 1) u = -q v) (h3 : q u = 0) :
    v = (a*(b/a)^2) • e 2 ∧ u = (a*(b/a)^3) • e 3 := by
  have v2 : a * v 2 = b^2 := by
    simpa [pol0, e, q] using congrFun h02 0
  have v3 : v 3 = 0 := by
    simpa [pol1, e, q, ha] using congrFun h02 1
  have u2 : a * u 2 = 2*b*v 1 := by
    simpa [pol0, e] using congrFun h03 0
  have u3 : a * u 3 = b*v 2 := by
    simpa [pol1, e] using congrFun h03 1
  have hv2 : v 2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at v2
    exact pow_ne_zero 2 hb v2.symm
  have hu3 : u 3 ≠ 0 := by
    intro he
    rw [he, mul_zero] at u3
    exact mul_ne_zero hb hv2 u3.symm
  have hu := congrFun h13 1
  simp [pol1, q, e, v3] at hu
  have hv1 : v 1 = 0 := by
    apply (mul_eq_zero.mp (show v 1 * (v 2 * 3) = 0 from ?_)).resolve_right
      (mul_ne_zero hv2 (by norm_num))
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination (2 * v 1) * v2 + a * (-hu) + (-b) * u2
  have hu2 : u 2 = 0 := by
    rw [hv1, mul_zero] at u2
    exact (mul_eq_zero.mp u2).resolve_left ha
  have hu1 : u 1 = 0 := by
    simpa [q,hu2] using congrFun h3 0
  have hu0 : u 0 = 0 := by
    simpa [q,hu1,hu3] using congrFun h3 1
  have hv0 : v 0 = 0 := by
    simpa [pol0, q, e, hu1, hv1, hv2] using congrFun h13 0
  have hv : v 2 = a*(b/a)^2 := by
    field_simp
    linear_combination v2
  have hw : u 3 = a*(b/a)^3 := by
    rw [hv] at u3
    apply mul_left_cancel₀ ha
    rw [u3]
    field_simp
  constructor
  · funext i
    fin_cases i <;> simp [e, hv0, hv1, hv, v3]
  · funext i
    fin_cases i <;> simp [e, hu0, hu1, hu2, hw]

theorem baseDiag {A : Lin 4} {B C : Lin 3} (h : compatible A B C) :
    ∃ (a : ℂ) (t : ℂˣ), a ≠ 0 ∧ ∀ x, A x = a • scale wx t x := by
  obtain ⟨a,b,ha,hb,h0,h1⟩ := twoColumns h
  obtain ⟨h02,h03,h13,h3⟩ := rels h
  rw [h0,h1] at h02 h03
  rw [h1] at h13
  obtain ⟨h2,h4⟩ := solve_columns ha hb _ _ h02 h03 h13 h3
  refine ⟨a, Units.mk0 (b/a) (div_ne_zero hb ha), ha, fun x => ?_⟩
  rw [expand4 A x, h0, h1, h2, h4]
  funext i
  fin_cases i <;> simp [scale, wx, e] <;> field_simp

theorem diag_eq {n : ℕ} (w : Fin n → ℕ) (t : ℂˣ) (x : Vec n) :
    diagonal w t x = scale w t x := rfl

theorem q_scale (t : ℂˣ) (a : ℂ) (x : Vec 4) :
    q (a • scale wx t x) = a^2 • scale wy t (q x) := by
  funext i
  fin_cases i <;> simp [scale, wx, wy, q] <;> ring

theorem r_scale (t : ℂˣ) (a : ℂ) (x : Vec 4) :
    r (a • scale wx t x) = a • scale wz t (r x) := by
  funext i
  fin_cases i <;> simp [scale, wx, wz, r]

theorem diagonal_works (t : ℂˣ) :
    compatible (diagonal wx t) (diagonal wy t) (diagonal wz t) :=
  ⟨fun x => by simpa only [diag_eq, one_pow, one_smul] using q_scale t 1 x,
   fun x => by simpa only [diag_eq, one_smul] using r_scale t 1 x⟩

theorem q_span {B D : Lin 3} {a : ℂ} (h : ∀ x, B (q x) = a • D (q x)) :
    ∀ y, B y = a • D y := by
  have h0 : q (e 1) = -e 0 := by funext i; fin_cases i <;> simp [q, e]
  have h1 : q (e 0 + e 3) = e 1 := by funext i; fin_cases i <;> simp [q, e]
  have h2 : q (e 2) = -e 2 := by funext i; fin_cases i <;> simp [q, e]
  have hh0 := h (e 1)
  have hh1 := h (e 0 + e 3)
  have hh2 := h (e 2)
  simp only [h0, map_neg, smul_neg, neg_inj] at hh0
  simp only [h1] at hh1
  simp only [h2, map_neg, smul_neg, neg_inj] at hh2
  intro y
  rw [expand3 B, expand3 D y, hh0, hh1, hh2, smul_add, smul_add]
  simp only [smul_comm a]

theorem fullDiag {A : Lin 4} {B C : Lin 3} (h : compatible A B C) :
    ∃ (a : ℂ) (t : ℂˣ), a ≠ 0 ∧
      (∀ x, A x = a • scale wx t x) ∧ (∀ y, B y = a^2 • scale wy t y) ∧
      (∀ z, C z = a • scale wz t z) := by
  obtain ⟨a,t,ha,he⟩ := baseDiag h
  refine ⟨a,t,ha,he,?_,?_⟩
  · apply q_span (D := diagonal wy t)
    intro x
    rw [← h.1, he, q_scale, diag_eq]
  · intro z
    let x : Vec 4 := ![z 0, 0, z 1, z 2]
    have hr : r x = z := by funext i; fin_cases i <;> simp [r,x]
    rw [← hr, ← h.2, he, r_scale]

theorem ray_mk {n : ℕ} (A : Lin n) (x : Vec n) (hx : x ≠ 0) :
    ray A (mk ℂ x hx) = mk ℂ (A x) (A.map_ne_zero_iff.mpr hx) :=
  Projectivization.map_mk A.toLinearMap A.injective x hx

theorem sameRay {n : ℕ} (A D : Lin n) (a : ℂ) (h : ∀ x, A x = a • D x) : ray A = ray D := by
  funext p
  induction p using Projectivization.ind with
  | h v hv =>
    rw [ray_mk, ray_mk, mk_eq_mk_iff']
    exact ⟨a, (h v).symm⟩

theorem projective_diag {A : Lin 4} {B C : Lin 3} (h : compatible A B C) :
    ∃ t, change A B C = act t := by
  obtain ⟨a,t,_,hx,hy,hz⟩ := fullDiag h
  refine ⟨t, ?_⟩
  unfold act change
  rw [sameRay A (diagonal wx t) a hx, sameRay B (diagonal wy t) (a^2) hy,
    sameRay C (diagonal wz t) a hz]

theorem incidence_scale {x : Vec 4} {y z : Vec 3} (h : incidence x y z) (t : ℂˣ) :
    incidence (scale wx t x) (scale wy t y) (scale wz t z) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  simp [incidence, scale, wx, wy, wz]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (t : ℂ)^4 * h0
  · linear_combination (t : ℂ)^5 * h1
  · linear_combination (t : ℂ)^2 * h2
  · linear_combination (t : ℂ)^3 * h3
  · linear_combination (t : ℂ)^5 * h4

theorem ray_one {n : ℕ} (w : Fin n → ℕ) (p : Space n) :
    ray (diagonal w 1) p = p := by
  induction p using Projectivization.ind with
  | h x hx =>
    rw [ray_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    funext i
    simp [diag_eq, scale]

theorem ray_mul {n : ℕ} (w : Fin n → ℕ) (a b : ℂˣ) (p : Space n) :
    ray (diagonal w (a*b)) p = ray (diagonal w a) (ray (diagonal w b) p) := by
  induction p using Projectivization.ind with
  | h x hx =>
    rw [ray_mk, ray_mk, ray_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    funext i
    simp [diag_eq, scale, mul_pow, mul_assoc]

theorem act_one (p : Ambient) : act 1 p = p := by simp [act, change, ray_one]

theorem act_mul (t u : ℂˣ) (p : Ambient) : act (t*u) p = act t (act u p) := by
  simp [act, change, ray_mul]

theorem act_mem (t : ℂˣ) {p : Ambient} (hp : p ∈ threefold) : act t p ∈ threefold := by
  obtain ⟨x,y,z,hx,hy,hz,rfl,hi⟩ := hp
  exact ⟨_,_,_,(diagonal wx t).map_ne_zero_iff.mpr hx,
    (diagonal wy t).map_ne_zero_iff.mpr hy,(diagonal wz t).map_ne_zero_iff.mpr hz,
    rfl,incidence_scale hi t⟩

def action : ℂˣ →* Equiv.Perm X where
  toFun t :=
    { toFun := fun p => ⟨act t p.val, act_mem t p.property⟩
      invFun := fun p => ⟨act t⁻¹ p.val, act_mem t⁻¹ p.property⟩
      left_inv := fun p => Subtype.ext (show act t⁻¹ (act t p.val) = p.val by
        rw [← act_mul, inv_mul_cancel, act_one])
      right_inv := fun p => Subtype.ext (show act t (act t⁻¹ p.val) = p.val by
        rw [← act_mul, mul_inv_cancel, act_one]) }
  map_one' := Equiv.ext fun p => Subtype.ext (act_one p.val)
  map_mul' t u := Equiv.ext fun p => Subtype.ext (act_mul t u p.val)

theorem action_aut (t : ℂˣ) : automorphism (action t) := by
  exact ⟨_,_,_,diagonal_works t,fun _ => rfl⟩

theorem aut_range (f : Equiv.Perm X) : automorphism f ↔ ∃ t, action t = f := by
  constructor
  · rintro ⟨A,B,C,h,hf⟩
    obtain ⟨t,ht⟩ := projective_diag h
    exact ⟨t, Equiv.ext fun p => Subtype.ext (show act t p.val = (f p).val by rw [hf, ht])⟩
  · rintro ⟨t,rfl⟩
    exact action_aut t

theorem faithful : Function.Injective action := by
  let x : Vec 4 := ![1,1,0,0]
  let y : Vec 3 := ![1,0,0]
  have hx : x ≠ 0 := by intro h; simpa [x] using congrFun h 0
  have hy : y ≠ 0 := by intro h; simpa [y] using congrFun h 0
  have hi : incidence x y y := by simp [incidence, x, y]
  let p : X := ⟨point hx hy hy, x,y,y,hx,hy,hy,rfl,hi⟩
  intro t u h
  have he : ray (diagonal wx t) (mk ℂ x hx) = ray (diagonal wx u) (mk ℂ x hx) :=
    congrArg (fun f : Equiv.Perm X => (f p).val.1) h
  rw [ray_mk, ray_mk, mk_eq_mk_iff'] at he
  obtain ⟨a,ha⟩ := he
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp [diag_eq, scale, wx, x] at h0 h1
  rw [h0, one_mul] at h1
  exact Units.ext h1.symm

def axis {n : ℕ} (i : Fin n) : Space n := mk ℂ (e i) (e_ne i)

def axes (i : Fin 4) (j k : Fin 3) : Ambient := (axis i,axis j,axis k)

def labels : Finset (Fin 4 × Fin 3 × Fin 3) :=
  {(0,0,0),(0,1,0),(1,0,0),(1,0,1),(1,0,2),(2,2,1),(3,1,2),(3,2,2)}

theorem axis_inj {n : ℕ} : Function.Injective (axis (n := n)) := by
  intro i j h
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℂ _ _ (e_ne i) (e_ne j)).mp h
  by_contra hn
  simpa [e, Ne.symm hn] using congrFun ha i

theorem fixed_axis {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (t : ℂˣ) :
    ray (diagonal w t) (axis i) = axis i := by
  unfold axis
  rw [ray_mk, mk_eq_mk_iff']
  refine ⟨(t : ℂ) ^ w i, ?_⟩
  funext j
  by_cases h : i = j
  · subst i
    simp [diag_eq,scale]
  · simp [diag_eq,scale,e,h]

theorem only_axes {n : ℕ} (w : Fin n → ℕ) (hw : Function.Injective w) (p : Space n)
    (h : ∀ t, ray (diagonal w t) p = p) : ∃ i, p = axis i := by
  induction p using Projectivization.ind with
  | h x hx =>
    have hu : ∃ i, x i ≠ 0 := by
      by_contra! he
      exact hx (funext he)
    obtain ⟨i,hi⟩ := hu
    let t := Units.mk0 (2 : ℂ) (by norm_num)
    have he := h t
    rw [ray_mk, mk_eq_mk_iff'] at he
    obtain ⟨a,ha⟩ := he
    have hh (j : Fin n) (hj : x j ≠ 0) : a = (2 : ℂ) ^ w j :=
      mul_right_cancel₀ hj (congrFun ha j)
    have hz (j : Fin n) (hj : x j ≠ 0) : i = j := by
      have h2 : (2 : ℕ) ^ w i = 2 ^ w j := by exact_mod_cast (hh i hi).symm.trans (hh j hj)
      exact hw ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h2)
    refine ⟨i,(mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨x i,?_⟩⟩
    funext j
    by_cases hij : i = j
    · subst j
      simp [e]
    · have h0 : x j = 0 := of_not_not (fun hj => hij (hz j hj))
      simp [e,hij,h0]

theorem inc_scalar {x : Vec 4} {y z : Vec 3} (hi : incidence x y z) (a b c : ℂ) :
    incidence (a • x) (b • y) (c • z) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hi
  simp only [incidence, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination a*b*h0
  · linear_combination a*b*h1
  · linear_combination a*c*h2
  · linear_combination a*c*h3
  · linear_combination a*c*h4

theorem axes_in (i : Fin 4) (j k : Fin 3) :
    axes i j k ∈ threefold ↔ incidence (e i) (e j) (e k) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,he,hi⟩
    have hx' := congrArg Prod.fst he
    have hy' := congrArg (fun p : Ambient => p.2.1) he
    have hz' := congrArg (fun p : Ambient => p.2.2) he
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℂ _ _ (e_ne i) hx).mp hx'
    obtain ⟨b,hb⟩ := (mk_eq_mk_iff' ℂ _ _ (e_ne j) hy).mp hy'
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℂ _ _ (e_ne k) hz).mp hz'
    rw [← ha, ← hb, ← hc]
    exact inc_scalar hi a b c
  · intro hi
    exact ⟨_,_,_,e_ne i,e_ne j,e_ne k,rfl,hi⟩

set_option maxHeartbeats 900000 in
theorem check_labels (i : Fin 4) (j k : Fin 3) :
    axes i j k ∈ threefold ↔ (i,j,k) ∈ labels := by
  rw [axes_in]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [e, incidence, labels]

theorem classification (p : X) :
    p ∈ fixedLocus ↔ ∃ w ∈ labels, p.val = axes w.1 w.2.1 w.2.2 := by
  constructor
  · intro h
    have hp (t : ℂˣ) : act t p.val = p.val :=
      congrArg Subtype.val (h (action t) (action_aut t))
    have hx : Function.Injective wx := fun _ _ he => Fin.ext he
    have hy : Function.Injective wy := fun _ _ he => Fin.ext (Nat.add_right_cancel he)
    have hz : Function.Injective wz := by
      intro i j hi
      fin_cases i <;> fin_cases j <;> simp_all only [wz] <;> trivial
    obtain ⟨i,hi⟩ := only_axes wx hx p.val.1 (fun t => congrArg Prod.fst (hp t))
    obtain ⟨j,hj⟩ := only_axes wy hy p.val.2.1
      (fun t => congrArg (fun a : Ambient => a.2.1) (hp t))
    obtain ⟨k,hk⟩ := only_axes wz hz p.val.2.2
      (fun t => congrArg (fun a : Ambient => a.2.2) (hp t))
    have he : p.val = axes i j k := Prod.ext hi (Prod.ext hj hk)
    exact ⟨(i,j,k), (check_labels i j k).mp (he ▸ p.property), he⟩
  · rintro ⟨⟨i,j,k⟩, -, he⟩ f hf
    obtain ⟨t,rfl⟩ := (aut_range f).mp hf
    apply Subtype.ext
    change act t p.val = p.val
    rw [he]
    simp [act,axes,change,fixed_axis]

theorem eight : Nonempty (Fin 8 ≃ ↥fixedLocus) := by
  let f : ↥labels → ↥fixedLocus := fun w =>
    let p : X := ⟨_,(check_labels w.val.1 w.val.2.1 w.val.2.2).mpr w.property⟩
    ⟨p,(classification p).mpr ⟨w.val,w.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      have he : axes u.val.1 u.val.2.1 u.val.2.2 = axes v.val.1 v.val.2.1 v.val.2.2 :=
        congrArg (fun z : ↥fixedLocus => z.val.val) h
      exact Subtype.ext (Prod.ext (axis_inj (congrArg Prod.fst he))
        (Prod.ext (axis_inj (congrArg (fun a : Ambient => a.2.1) he))
          (axis_inj (congrArg (fun a : Ambient => a.2.2) he))))
    · rintro ⟨p,hp⟩
      obtain ⟨u,hu,he⟩ := (classification p).mp hp
      exact ⟨⟨u,hu⟩,Subtype.ext (Subtype.ext he.symm)⟩
  have hc : Fintype.card ↥labels = 8 := by
    rw [Fintype.card_coe]
    decide
  exact ⟨(Fintype.equivFinOfCardEq hc).symm.trans (Equiv.ofBijective f hf)⟩

theorem ver_zero (s t : ℂ) : q (ver s t) = 0 := by
  funext i
  fin_cases i <;> simp [ver,q] <;> ring

theorem cubic_locus (x : Vec 4) :
    q x = 0 ↔ ∃ a s t : ℂ, x = a • ver s t := by
  constructor
  · intro h
    have hx : x 0 * x 2 = x 1^2 := sub_eq_zero.mp (congrFun h 0)
    have hy : x 0 * x 3 = x 1 * x 2 := sub_eq_zero.mp (congrFun h 1)
    have hz : x 1 * x 3 = x 2^2 := sub_eq_zero.mp (congrFun h 2)
    by_cases he : x 0 = 0
    · have h1 : x 1 = 0 := by simpa [he] using hx.symm
      have h2 : x 2 = 0 := by simpa [h1] using hz.symm
      refine ⟨x 3,0,1,?_⟩
      funext i
      fin_cases i <;> simp [ver,he,h1,h2]
    · refine ⟨x 0,1,x 1 / x 0,?_⟩
      funext i
      fin_cases i <;> simp [ver] <;> field_simp
      · linear_combination hx
      · linear_combination x 0 * hy + x 1 * hx
  · rintro ⟨a,s,t,rfl⟩
    have h := q_scale 1 a (ver s t)
    have he (n : ℕ) (w : Fin n → ℕ) (y : Vec n) : scale w 1 y = y := by
      funext i
      simp [scale]
    rw [he,he,ver_zero,smul_zero] at h
    exact h

set_option maxHeartbeats 1800000 in
theorem quadrics (c : Vec 10) :
    (∀ s t, quadratic c (ver s t) = 0) ↔
    ∃ a b d : ℂ, ∀ x, quadratic c x = a*q x 0 + b*q x 1 + d*q x 2 := by
  constructor
  swap
  · rintro ⟨a,b,d,h⟩ s t
    simp [h,ver_zero]
  intro h
  have h0 := h 1 0
  have h1 := h 1 1
  have h2 := h 1 (-1)
  have h3 := h 1 2
  have h4 := h 1 (-2)
  have h5 := h 1 3
  have h6 := h 0 1
  simp [quadratic, ver] at h0 h1 h2 h3 h4 h5 h6
  have t0 : c 0 = 0 := by
    linear_combination (1) * h0
  have t1 : c 1 = 0 := by
    linear_combination (-1/3) * h0 + (1) * h1 + (-1/2) * h2 + (-1/4) * h3 + (1/20) * h4 + (1/30) * h5 + (-12) * h6
  have t2 : c 2 + c 3 = 0 := by
    linear_combination (-5/4) * h0 + (2/3) * h1 + (2/3) * h2 + (-1/24) * h3 + (-1/24) * h4 + (4) * h6
  have t3 : c 4 + c 5 = 0 := by
    linear_combination (5/12) * h0 + (-7/12) * h1 + (-1/24) * h2 + (7/24) * h3 + (-1/24) * h4 + (-1/24) * h5 + (15) * h6
  have t4 : c 6 + c 7 = 0 := by
    linear_combination (1/4) * h0 + (-1/6) * h1 + (-1/6) * h2 + (1/24) * h3 + (1/24) * h4 + (-5) * h6
  have t5 : c 8 = 0 := by
    linear_combination (-1/12) * h0 + (1/12) * h1 + (1/24) * h2 + (-1/24) * h3 + (-1/120) * h4 + (1/120) * h5 + (-3) * h6
  refine ⟨c 2,c 4,c 6,fun x => ?_⟩
  simp [quadratic, q]
  linear_combination x 0^2*t0 + x 0*x 1*t1 + x 1^2*t2 + x 1*x 2*t3 +
    x 2^2*t4 + x 2*x 3*t5 + x 3^2*h6

theorem generic_incidence (x : Vec 4) : incidence x (q x) (r x) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [q,r] <;> ring

theorem proportional {u v : Vec 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : u 0*v 1 = u 1*v 0) (h1 : u 0*v 2 = u 2*v 0) (h2 : u 1*v 2 = u 2*v 1) :
    mk ℂ u hu = mk ℂ v hv := by
  have hh (i j : Fin 3) : u i*v j = u j*v i := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h0.symm | exact h1.symm | exact h2.symm
  have he : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨i,hi⟩ := he
  rw [mk_eq_mk_iff']
  refine ⟨u i/v i,?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  exact (hh i j).trans (mul_comm _ _)

theorem fibers {x : Vec 4} {y z : Vec 3} (hy : y ≠ 0) (hz : z ≠ 0)
    (hi : incidence x y z) :
    (∀ h : q x ≠ 0, mk ℂ (q x) h = mk ℂ y hy) ∧
    (∀ h : r x ≠ 0, mk ℂ (r x) h = mk ℂ z hz) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hi
  refine ⟨fun h => proportional h hy ?_ ?_ ?_,fun h => proportional h hz h2 h3 h4⟩
  · simp [q]
    linear_combination x 1*h0 - x 0*h1
  · simp [q]
    linear_combination x 2*h0 - x 1*h1
  · simp [q]
    linear_combination x 3*h0 - x 2*h1

theorem exclusion (f : ℂˣ × ℂˣ →* ℂˣ) : ¬ Function.Injective f := by
  intro hi
  have hh (x : ℂˣ × ℂˣ) (hx : x^2 = 1) (hne : x ≠ 1) : (f x : ℂ) = -1 := by
    have he : (f x : ℂ)^2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one]; rfl
    have hmul : ((f x : ℂ)-1)*((f x : ℂ)+1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hmul with h|h
    · exact False.elim (hne (hi (by rw [map_one]; exact Units.ext (sub_eq_zero.mp h))))
    · exact eq_neg_of_add_eq_zero_left h
  have hn : (-1 : ℂˣ) ≠ 1 := fun h => by
    have := congrArg (fun x : ℂˣ => (x : ℂ)) h
    norm_num at this
  have ht := hh (-1,1) (by ext <;> simp) (fun h => hn (congrArg Prod.fst h))
  have hu := hh (1,-1) (by ext <;> simp) (fun h => hn (congrArg Prod.snd h))
  exact hn (congrArg Prod.fst (hi (Units.ext (ht.trans hu.symm))))

theorem torus_threefold :
    (∀ a b c : ℤ, 0 ≤ b → 0 ≤ c → 2*b ≤ a → b+c ≤ a →
      kSquare a b c = kSquare 1 0 0 → a = 1 ∧ b = 0 ∧ c = 0) ∧
    (∀ x : Vec 4, q x = 0 ↔ ∃ a s t : ℂ, x = a • ver s t) ∧
    (∀ c : Vec 10, (∀ s t, quadratic c (ver s t) = 0) ↔
      ∃ a b d : ℂ, ∀ x, quadratic c x = a*q x 0 + b*q x 1 + d*q x 2) ∧
    (∀ x, incidence x (q x) (r x)) ∧
    (∀ {x : Vec 4} {y z : Vec 3} (hy : y ≠ 0) (hz : z ≠ 0), incidence x y z →
      (∀ h : q x ≠ 0, mk ℂ (q x) h = mk ℂ y hy) ∧
      (∀ h : r x ≠ 0, mk ℂ (r x) h = mk ℂ z hz)) ∧
    (∀ {A : Lin 4} {B C : Lin 3}, compatible A B C →
      ∃ (a : ℂ) (t : ℂˣ), a ≠ 0 ∧
        (∀ x, A x = a • scale wx t x) ∧ (∀ y, B y = a^2 • scale wy t y) ∧
        (∀ z, C z = a • scale wz t z)) ∧
    (∃ φ : ℂˣ →* Equiv.Perm X, Function.Injective φ ∧
      (∀ t p, (φ t p).val = act t p.val) ∧
      (∀ f, automorphism f ↔ ∃ t, φ t = f)) ∧
    Nonempty (Fin 8 ≃ ↥fixedLocus) ∧
    (∀ f : ℂˣ × ℂˣ →* ℂˣ, ¬ Function.Injective f) := by
  exact ⟨picard_bound, cubic_locus, quadrics, generic_incidence, fibers, fullDiag,
    ⟨action,faithful,fun _ _ => rfl,aut_range⟩, eight, exclusion⟩

end
end OMA.S_mo_288555

open OMA.S_mo_288555

theorem OMA.solution : type_of% @OMA.S_mo_288555.main := by
  exact torus_threefold
