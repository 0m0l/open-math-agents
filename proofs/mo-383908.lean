import OMAStatements.S_mo_383908
import Mathlib

open OMA.S_mo_383908 LieAlgebra.SpecialLinear
namespace Help
noncomputable section
variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LieRing L] [LieAlgebra K L]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma autExt {a b : LieAut K L} (h : ∀ x, a.toEquiv x = b.toEquiv x) : a = b := by
  apply congrArg LieAut.mk
  ext x
  exact h x

lemma invol {a : LieAut K L} (h : IsCartanInvolution K L a) (x : L) :
    a.toEquiv (a.toEquiv x) = x :=
  congrArg (fun t : LieAut K L => t.toEquiv x) h.1

lemma uniq {a b : LieAut K L} (ha : IsCartanInvolution K L a)
    (hb : IsCartanInvolution K L b) (hp : ∀ x, x ∈ cartanP K L a ↔ x ∈ cartanP K L b) :
    a = b := by
  apply autExt
  intro x
  let d := a.toEquiv x - b.toEquiv x
  have hd : a.toEquiv d = -d := by
    have hh : a.toEquiv (b.toEquiv x - x) = -(b.toEquiv x - x) :=
      (hp _).mpr (by change b.toEquiv (b.toEquiv x - x) = _; rw [map_sub, invol hb, neg_sub])
    unfold d
    rw [map_sub] at hh
    rw [map_sub, invol ha]
    rw [sub_eq_iff_eq_add.mp hh]
    abel
  have he : b.toEquiv d = -d := (hp d).mp hd
  apply sub_eq_zero.mp
  change d = 0
  by_contra hn
  have h := ha.2 d hn
  have u := LieAlgebra.killingForm_of_equiv_apply a.toEquiv x d
  have v := LieAlgebra.killingForm_of_equiv_apply b.toEquiv x d
  rw [hd, map_neg] at u
  rw [he, map_neg] at v
  rw [hd, map_neg, neg_neg] at h
  have w : killingForm K L d d = 0 := by
    rw [show killingForm K L d = killingForm K L (a.toEquiv x) - killingForm K L (b.toEquiv x) from map_sub _ _ _, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (neg_injective (u.trans v.symm))
  exact (ne_of_gt h) w

lemma general (a f : LieAut K L) (ha : IsCartanInvolution K L a) :
    IsCartanInvolution K L (f * a * f⁻¹) ∧
    (∀ x y, cartanMetric K L (f * a * f⁻¹) (f.toEquiv x) (f.toEquiv y) =
      cartanMetric K L a x y) ∧
    ((∀ x, x ∈ cartanP K L a ↔ f.toEquiv x ∈ cartanP K L a) ↔ f * a * f⁻¹ = a) := by
  let b := f * a * f⁻¹
  have act (x : L) : b.toEquiv (f.toEquiv x) = f.toEquiv (a.toEquiv x) := by
    change f.toEquiv (a.toEquiv (f.toEquiv.symm (f.toEquiv x))) = _
    rw [LieEquiv.symm_apply_apply]
  have met (x y : L) : cartanMetric K L b (f.toEquiv x) (f.toEquiv y) =
      cartanMetric K L a x y := by
    unfold cartanMetric
    rw [act, LieAlgebra.killingForm_of_equiv_apply]
  have hb : IsCartanInvolution K L b := by
    constructor
    · unfold b
      calc
        _ = f * (a * a) * f⁻¹ := by group
        _ = 1 := by rw [ha.1, mul_one, mul_inv_cancel]
    · intro z hz
      obtain ⟨x, rfl⟩ := f.toEquiv.surjective z
      change 0 < cartanMetric K L b (f.toEquiv x) (f.toEquiv x)
      rw [met]
      exact ha.2 x (by rintro rfl; simp at hz)
  have p (x : L) : x ∈ cartanP K L a ↔ f.toEquiv x ∈ cartanP K L b := by
    change a.toEquiv x = -x ↔ b.toEquiv _ = _
    rw [act, ← map_neg]
    exact f.toEquiv.injective.eq_iff.symm
  refine ⟨hb, met, ?_, ?_⟩
  · intro h
    apply uniq hb ha
    intro z
    obtain ⟨x, rfl⟩ := f.toEquiv.surjective z
    exact (p x).symm.trans (h x)
  · intro h
    change b = a at h
    rwa [h] at p

lemma quotient {G H : Type} [Group G] [Group H] (N : Subgroup G) [N.Normal]
    (f : G →* H) (h : Function.Surjective f) (e : N = f.ker) :
    Nonempty ((G ⧸ N) ≃* H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq e).trans
    (QuotientGroup.quotientKerEquivOfSurjective f h)⟩

lemma component {G : Type} [Group G] (N : Subgroup G) [N.Normal] (S : Subgroup G)
    (h : ∀ g : G, ∃ n ∈ N, ∃ k ∈ S, g = n * k) :
    Nonempty ((S ⧸ N.subgroupOf S) ≃* (G ⧸ N)) := by
  apply quotient _ ((QuotientGroup.mk' N).comp S.subtype)
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, hn, k, hk, rfl⟩ := h g
    refine ⟨⟨k, hk⟩, ?_⟩
    change (QuotientGroup.mk' N) k = (QuotientGroup.mk' N) (n * k)
    rw [map_mul, show (QuotientGroup.mk' N) n = 1 from (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
  · ext x
    exact (QuotientGroup.eq_one_iff (x : G)).symm

abbrev M (k : Type) := Matrix (Fin 2) (Fin 2) k
abbrev S (k : Type) [Field k] := sl (Fin 2) k
abbrev A (k : Type) [Field k] := LieAut k (S k)

def X (a b c : K) : S K :=
  ⟨!![a,b;c,-a], by change Matrix.trace !![a,b;c,-a] = (0 : K); simp [Matrix.trace, Fin.sum_univ_two]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma diag (x : S K) : x.val 1 1 = -x.val 0 0 := by
  have h : x.val.trace = 0 := x.property
  simp [Matrix.trace, Fin.sum_univ_two] at h
  exact eq_neg_of_add_eq_zero_right h

lemma expand (x : S K) : X (x.val 0 0) (x.val 0 1) (x.val 1 0) = x := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diag x).symm

def coord : S K ≃ₗ[K] (Fin 3 → K) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := X (v 0) (v 1) (v 2)
  left_inv := expand
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

lemma kill (x y : S K) :
    killingForm K (S K) x y = 4 * (x.val * y.val).trace := by
  rw [killingForm_apply_apply, ← LinearMap.trace_conj' _ coord,
    LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin 3))]
  simp [Matrix.trace, Fin.sum_univ_succ, LinearEquiv.conj_apply,
    LieAlgebra.ad_apply, coord, X, Pi.single_apply, LieSubalgebra.coe_bracket,
    Ring.lie_def, Matrix.vecMul, dotProduct, Matrix.mul_apply, diag x, diag y]
  ring

def E (k : Type) [Field k] : S k := X 0 1 0
def F (k : Type) [Field k] : S k := X 0 0 1

lemma theta : IsCartanInvolution K (S K) (sl2CartanTheta K) := by
  constructor
  · apply autExt
    intro x
    apply Subtype.ext
    change -(-x.val.transpose).transpose = x.val
    simp
  intro x hx
  rw [kill]
  change 0 < -(4 * (x.val * -x.val.transpose).trace)
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x]
  by_contra! h
  have ha := sq_nonneg (x.val 0 0)
  have hb := sq_nonneg (x.val 0 1)
  have hc := sq_nonneg (x.val 1 0)
  apply hx
  apply Subtype.ext
  ext i j
  change x.val i j = 0
  fin_cases i <;> fin_cases j <;> simp [diag x] <;> nlinarith

lemma witness : ∃ f : A K, ∃ x ∈ cartanP K (S K) (sl2CartanTheta K),
    f.toEquiv x ∉ cartanP K (S K) (sl2CartanTheta K) := by
  let g : M K := !![1,1;0,1]
  have hg : g.det ≠ 0 := by simp [g, Matrix.det_fin_two]
  refine ⟨sl2Ad K g hg, X 1 0 0, ?_, ?_⟩
  · apply Subtype.ext
    change -(X (1 : K) 0 0).val.transpose = -(X (1 : K) 0 0).val
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    let m := g * (X (1 : K) 0 0).val * g⁻¹
    have e : -m.transpose = -m := congrArg Subtype.val h
    have t := congrArg (fun z : M K => z 0 1) (neg_injective e)
    norm_num [m, g, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, X] at t

lemma trinv (f : A K) (x y : S K) :
    ((f.toEquiv x).val * (f.toEquiv y).val).trace = (x.val * y.val).trace := by
  have h := LieAlgebra.killingForm_of_equiv_apply f.toEquiv x y
  rw [kill, kill] at h
  exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) h

lemma square (x : S K) (h : (x.val * x.val).trace = 0) : x.val * x.val = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diag x] <;> nlinarith

lemma pair (x y : S K) (h : (x.val * y.val).trace = 1) :
    x.val * y.val + y.val * x.val = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y] <;> nlinarith

def frame (x y : M K) (j : Fin 2) : M K :=
  Matrix.of fun i => ![x i j, (y * x) i j]

lemma frameDet (x y : S K) (hx : x.val * x.val = 0)
    (ht : (x.val * y.val).trace = 1) :
    ∃ j, (frame x.val y.val j).det ≠ 0 := by
  have h := congrArg (fun m : M K => m 0 0) hx
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y] at h ht
  have u : (frame x.val y.val 1).det = x.val 0 1 := by
    simp [frame, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y]
    linear_combination x.val 0 1 * ht - y.val 0 1 * h
  have v : (frame x.val y.val 0).det = -x.val 1 0 := by
    simp [frame, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diag y]
    linear_combination -x.val 1 0 * ht + y.val 1 0 * h
  by_contra! hn
  rw [hn] at u v
  have w : x.val 1 0 = 0 := by simpa using v.symm
  rw [← u, w] at h ht
  have z : x.val 0 0 = 0 := by nlinarith
  rw [z] at ht
  simp at ht

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma frameAct (x y : M K) (hx : x * x = 0) (hy : y * y = 0)
    (ht : x * y + y * x = 1) (j : Fin 2) :
    x * frame x y j = frame x y j * (E K).val ∧
    y * frame x y j = frame x y j * (F K).val := by
  have hu : x * (y * x) = x := by
    rw [← mul_assoc, eq_sub_of_add_eq ht, sub_mul, one_mul, mul_assoc, hx, mul_zero, sub_zero]
  have hv : y * (y * x) = 0 := by rw [← mul_assoc, hy, zero_mul]
  constructor
  · ext i k
    fin_cases k
    · simpa [frame, E, X, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : M K => m i j) hx
    · simpa [frame, E, X, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : M K => m i j) hu
  · ext i k
    fin_cases k
    · simp [frame, F, X, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [frame, F, X, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : M K => m i j) hv

lemma generators {a b : A K} (e : a.toEquiv (E K) = b.toEquiv (E K))
    (f : a.toEquiv (F K) = b.toEquiv (F K)) : a = b := by
  apply autExt
  intro x
  have h : x = x.val 0 0 • ⁅E K, F K⁆ + x.val 0 1 • E K + x.val 1 0 • F K := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, X, LieSubalgebra.coe_bracket, Ring.lie_def, diag x]
  rw [h]
  simp only [map_add, map_smul, LieEquiv.map_lie, e, f]

lemma classify (a : A K) : ∃ (g : M K) (hg : g.det ≠ 0), a = sl2Ad K g hg := by
  let x := a.toEquiv (E K)
  let y := a.toEquiv (F K)
  have hx : x.val * x.val = 0 := square x (by
    unfold x
    rw [trinv]
    simp [E, X, Matrix.trace, Fin.sum_univ_two])
  have hy : y.val * y.val = 0 := square y (by
    unfold y
    rw [trinv]
    simp [F, X, Matrix.trace, Fin.sum_univ_two])
  have ht : (x.val * y.val).trace = 1 := by
    unfold x y
    rw [trinv]
    simp [E, F, X, Matrix.trace, Fin.sum_univ_two]
  obtain ⟨j, hj⟩ := frameDet x y hx ht
  let g := frame x.val y.val j
  obtain ⟨u,v⟩ := frameAct x.val y.val hx hy (pair x y ht) j
  have inv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hj)
  refine ⟨g, hj, generators (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change x.val = g * (E K).val * g⁻¹
    change x.val * g = g * _ at u
    rw [← u, mul_assoc, inv, mul_one]
  · change y.val = g * (F K).val * g⁻¹
    change y.val * g = g * _ at v
    rw [← v, mul_assoc, inv, mul_one]

lemma adMul (g h : M K) (u : g.det ≠ 0) (v : h.det ≠ 0) :
    sl2Ad K g u * sl2Ad K h v =
      sl2Ad K (g * h) (by rw [Matrix.det_mul]; exact mul_ne_zero u v) := by
  apply autExt
  intro x
  apply Subtype.ext
  change g * (h * x.val * h⁻¹) * g⁻¹ = (g * h) * x.val * (g * h)⁻¹
  rw [Matrix.mul_inv_rev]
  simp only [mul_assoc]

lemma adScale (g : M K) (u : g.det ≠ 0) (s : K) (v : (s • g).det ≠ 0) :
    sl2Ad K g u = sl2Ad K (s • g) v := by
  apply autExt
  intro x
  apply Subtype.ext
  let m := g * x.val * g⁻¹
  have e : m * (s • g) = (s • g) * x.val := by
    unfold m
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
      Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr u), mul_one]
  change m = (s • g) * x.val * (s • g)⁻¹
  rw [← e, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr v), mul_one]

lemma central (m : M K) (h : ∀ x : S K, m * x.val = x.val * m) :
    0 ≤ m.det := by
  have a := congrArg (fun z : M K => z 0 0) (h (E K))
  have b := congrArg (fun z : M K => z 0 1) (h (E K))
  simp [E, X, Matrix.mul_apply, Fin.sum_univ_two] at a b
  rw [Matrix.det_fin_two, ← a, b, mul_zero, sub_zero]
  exact mul_self_nonneg _

lemma same {g h : M K} {u : g.det ≠ 0} {v : h.det ≠ 0}
    (e : sl2Ad K g u = sl2Ad K h v) : 0 < g.det ↔ 0 < h.det := by
  have pos : 0 ≤ (h⁻¹ * g).det := by
    apply central
    intro x
    have q : g * x.val * g⁻¹ = h * x.val * h⁻¹ :=
      congrArg (fun a : A K => (a.toEquiv x).val) e
    calc
      _ = h⁻¹ * (g * x.val * g⁻¹) * g := by
        rw [mul_assoc h⁻¹ _ g, mul_assoc (g * x.val),
          Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr u), mul_one, mul_assoc]
      _ = _ := by
        rw [q, ← mul_assoc h⁻¹ (h * x.val), ← mul_assoc h⁻¹ h,
          Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.mpr v), one_mul, mul_assoc]
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at pos
  rcases lt_or_gt_of_ne v with hn | hp
  · exact iff_of_false (fun p => (not_lt_of_ge pos) (mul_neg_of_neg_of_pos
      (inv_lt_zero.mpr hn) p)) (not_lt_of_ge hn.le)
  · exact iff_of_true (lt_of_le_of_ne (nonneg_of_mul_nonneg_right pos (inv_pos.mpr hp))
      u.symm) hp

def rep (a : A K) : M K := (classify a).choose
lemma repUnit (a : A K) : (rep a).det ≠ 0 := (classify a).choose_spec.choose
lemma repEq (a : A K) : a = sl2Ad K (rep a) (repUnit a) :=
  (classify a).choose_spec.choose_spec

def sg (a : A K) : ℤˣ := if 0 < (rep a).det then 1 else -1

lemma sgAd (g : M K) (h : g.det ≠ 0) :
    sg (sl2Ad K g h) = if 0 < g.det then 1 else -1 := by
  unfold sg
  simp only [same (repEq (sl2Ad K g h)).symm]

lemma sgMul (a b : A K) : sg (a * b) = sg a * sg b := by
  obtain ⟨g,u,rfl⟩ := classify a
  obtain ⟨h,v,rfl⟩ := classify b
  rw [adMul, sgAd, sgAd, sgAd]
  simp only [Matrix.det_mul]
  rcases lt_or_gt_of_ne u with p|p <;> rcases lt_or_gt_of_ne v with q|q <;>
    simp [p, q, not_lt.mpr p.le, not_lt.mpr q.le, mul_pos_iff]

def signHom : A K →* ℤˣ where
  toFun := sg
  map_mul' := sgMul
  map_one' := by
    have e := sgMul (1 : A K) 1
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)

lemma onto : Function.Surjective (signHom (K := K)) := by
  intro z
  rcases Int.units_eq_one_or z with rfl | rfl
  · exact ⟨1, map_one _⟩
  let g : M K := !![1,0;0,-1]
  have h : g.det < 0 := by simp [g, Matrix.det_fin_two]
  refine ⟨sl2Ad K g h.ne, ?_⟩
  change sg _ = _
  rw [sgAd, if_neg (not_lt.mpr h.le)]

lemma kernelEq (sq : ∀ r : K, 0 < r → ∃ s : K, s * s = r) :
    sl2InnerAut K = (signHom (K := K)).ker := by
  ext a
  change _ ↔ sg a = 1
  constructor
  · rintro ⟨g,h,rfl⟩
    rw [sgAd, if_pos (by rw [h]; exact zero_lt_one)]
  · obtain ⟨g,u,rfl⟩ := classify a
    rw [sgAd]
    intro h
    have p : 0 < g.det := by
      by_contra hn
      rw [if_neg hn] at h
      have t := congrArg (fun z : ℤˣ => (z : ℤ)) h
      norm_num at t
    obtain ⟨s,hs⟩ := sq _ (inv_pos.mpr p)
    have v : (s • g).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, pow_two, hs, inv_mul_cancel₀ u]
    exact ⟨s • g, v, adScale g u s _⟩

end
end Help

open Help

theorem OMA.solution : type_of% @OMA.S_mo_383908.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ a f ha
    exact general a f ha
  · intro K _ _ _
    obtain ⟨f,h⟩ := witness (K := K)
    have t := general (sl2CartanTheta K) f theta
    exact ⟨theta, f, h, t.1, t.2.1⟩
  · intro G _ N _ S h
    exact component N S h
  · intro K _ _ _ sq
    have e := kernelEq sq
    letI n : (sl2InnerAut K).Normal := by rw [e]; infer_instance
    exact ⟨n, classify, quotient _ signHom onto e⟩
