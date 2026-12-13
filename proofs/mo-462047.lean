import OMAStatements.S_mo_462047
/- References:
David Towers, Commutator-realisable connected simply connected Lie groups, 2024, https://mathoverflow.net/q/462047
Yves Cornulier and Romain Tessera, Geometric presentations of Lie groups and their Dehn functions, 2017, https://doi.org/10.1007/s10240-016-0087-3
-/
import Mathlib

-- Problem: Commutator-realisable connected simply connected Lie groups
-- Upstream: formal-conjectures statements/mo-462047.lean:0 (declaration OMA.S_mo_462047.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)

open scoped ContDiff Manifold
open Real
namespace SolCounterexample

-- The coordinates are the height and the two translation coordinates.
def Sol := ℝ × ℝ × ℝ

def mk (t x y : ℝ) : Sol := (t, x, y)
def ht (g : Sol) : ℝ := g.1
def px (g : Sol) : ℝ := g.2.1
def py (g : Sol) : ℝ := g.2.2

theorem ext {p q : Sol} (ht' : ht p = ht q) (hx : px p = px q)
    (hy : py p = py q) : p = q :=
  Prod.ext ht' (Prod.ext hx hy)

noncomputable instance : Group Sol where
  one := mk 0 0 0
  mul p q := mk (ht p + ht q) (px p + exp (ht p) * px q) (py p + exp (-ht p) * py q)
  inv p := mk (-ht p) (-(exp (-ht p) * px p)) (-(exp (ht p) * py p))
  mul_assoc p q r := by
    apply ext
    · exact add_assoc _ _ _
    · change px p + exp (ht p) * px q + exp (ht p + ht q) * px r =
          px p + exp (ht p) * (px q + exp (ht q) * px r)
      rw [exp_add]
      ring
    · change py p + exp (-ht p) * py q + exp (-(ht p + ht q)) * py r =
          py p + exp (-ht p) * (py q + exp (-ht q) * py r)
      rw [neg_add, exp_add]
      ring
  one_mul p := by
    apply ext
    · exact zero_add _
    · change 0 + exp 0 * px p = _
      simp
    · change 0 + exp (-0) * py p = _
      simp
  mul_one p := by
    apply ext
    · exact add_zero _
    · change px p + exp _ * 0 = _
      simp
    · change py p + exp _ * 0 = _
      simp
  inv_mul_cancel p := by
    apply ext
    · exact neg_add_cancel _
    · change -(exp (-ht p) * px p) + exp (-ht p) * px p = 0
      simp
    · change -(exp (ht p) * py p) + exp (- - ht p) * py p = 0
      simp

@[simp] theorem ht_mk (t x y : ℝ) : ht (mk t x y) = t := rfl
@[simp] theorem px_mk (t x y : ℝ) : px (mk t x y) = x := rfl
@[simp] theorem py_mk (t x y : ℝ) : py (mk t x y) = y := rfl
@[simp] theorem ht_one : ht (1 : Sol) = 0 := rfl
@[simp] theorem px_one : px (1 : Sol) = 0 := rfl
@[simp] theorem py_one : py (1 : Sol) = 0 := rfl
@[simp] theorem ht_mul (p q : Sol) : ht (p * q) = ht p + ht q := rfl
@[simp] theorem px_mul (p q : Sol) : px (p * q) = px p + exp (ht p) * px q := rfl
@[simp] theorem py_mul (p q : Sol) : py (p * q) = py p + exp (-ht p) * py q := rfl
@[simp] theorem ht_inv (p : Sol) : ht p⁻¹ = -ht p := rfl
@[simp] theorem px_inv (p : Sol) : px p⁻¹ = -(exp (-ht p) * px p) := rfl
@[simp] theorem py_inv (p : Sol) : py p⁻¹ = -(exp (ht p) * py p) := rfl

def a (t : ℝ) : Sol := mk t 0 0
def u (r : ℝ) : Sol := mk 0 r 0
def w (x y : ℝ) : Sol := mk 0 x y

noncomputable def height : Sol →* Multiplicative ℝ where
  toFun := Multiplicative.ofAdd ∘ ht
  map_one' := rfl
  map_mul' _ _ := rfl

theorem u_add (x y : ℝ) : u (x + y) = u x * u y := by
  apply ext <;> simp [u]

theorem u_one_ne : u 1 ≠ 1 := by
  intro h
  have h' := congrArg px h
  norm_num [u] at h'

theorem conj_w (g : Sol) (x y : ℝ) :
    g * w x y * g⁻¹ = w (exp (ht g) * x) (exp (-ht g) * y) := by
  have hx : exp (ht g) * exp (-ht g) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hy : exp (-ht g) * exp (ht g) = 1 := by rw [mul_comm, hx]
  apply ext
  · simp [w]
  · simp [w]
    linear_combination -px g * hx
  · simp [w]
    linear_combination -py g * hy

theorem conj_u (g : Sol) (r : ℝ) : g * u r * g⁻¹ = u (exp (ht g) * r) := by
  simpa [u, w] using conj_w g r 0

theorem sol_derived : commutator Sol = height.ker := by
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨p, q, rfl⟩
    simp [commutatorElement_def]
  · intro g hg
    have hg' : ht g = 0 := hg
    let t := log 2
    have he : exp t = 2 := exp_log (by norm_num)
    have he' : exp (-t) = 1 / 2 := by rw [exp_neg, he]; norm_num
    let v := w (px g) (-2 * py g)
    have hi : a t * v * (a t)⁻¹ * v⁻¹ ∈ commutator Sol := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨_, _, rfl⟩
    have heq : a t * v * (a t)⁻¹ * v⁻¹ = g := by
      dsimp only [v]
      rw [conj_w]
      apply ext <;> simp [w, a, hg', he, he'] <;> ring
    rwa [heq] at hi

theorem aut_ht_zero (A : MulAut Sol) (g : Sol) (hg : ht g = 0) :
    ht (A g) = 0 := by
  have hmem : g ∈ commutator Sol := by rw [sol_derived]; exact hg
  clear hg
  have hmap : A g ∈ commutator Sol := by
    rw [commutator_eq_closure] at hmem ⊢
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl⟩ := hx
      apply Subgroup.subset_closure
      exact ⟨A p, A q, by simp [commutatorElement_def]⟩
    | one => simp
    | mul x y _ _ hx hy => simpa using Subgroup.mul_mem _ hx hy
    | inv x _ hx => simpa using Subgroup.inv_mem _ hx
  rwa [sol_derived] at hmap

theorem aut_doubling (A : MulAut Sol) :
    exp (ht (A (a (log 2)))) = 2 ∨ exp (-ht (A (a (log 2)))) = 2 := by
  have h0 : ht (A (u 1)) = 0 := aut_ht_zero A _ rfl
  have hx :
      A (u 1) = w (px (A (u 1))) (py (A (u 1))) := ext h0 rfl rfl
  have h : A (a (log 2)) * A (u 1) * (A (a (log 2)))⁻¹ =
      A (u 1) * A (u 1) := by
    simpa only [map_mul, map_inv] using congrArg A (show
      a (log 2) * u 1 * (a (log 2))⁻¹ = u 1 * u 1 by
        rw [← u_add, conj_u]
        simp [a, exp_log (by norm_num : (0 : ℝ) < 2)]
        ring_nf)
  rw [hx, conj_w] at h
  by_cases hX : px (A (u 1)) = 0
  · right
    have hY : py (A (u 1)) ≠ 0 := by
      intro hY
      exact u_one_ne (A.injective (by simpa using (ext h0 hX hY : A (u 1) = 1)))
    have hy := congrArg py h
    simp [w] at hy
    exact (mul_right_cancel₀ hY (show exp (-ht (A (a (log 2)))) * py (A (u 1)) =
      2 * py (A (u 1)) by linarith))
  · left
    have hx' := congrArg px h
    simp [w] at hx'
    exact (mul_right_cancel₀ hX (show exp (ht (A (a (log 2)))) * px (A (u 1)) =
      2 * px (A (u 1)) by linarith))

theorem aut_axis (A : MulAut Sol) (r : ℝ) :
    (exp (ht (A (a (log 2)))) = 2 → A (u r) = u (px (A (u r)))) ∧
    (exp (-ht (A (a (log 2)))) = 2 → px (A (u r)) = 0) := by
  have h0 : ht (A (u r)) = 0 := aut_ht_zero A _ rfl
  have hw : A (u r) = w (px (A (u r))) (py (A (u r))) := ext h0 rfl rfl
  have h : A (a (log 2)) * A (u r) * (A (a (log 2)))⁻¹ = A (u r) * A (u r) := by
    simpa only [map_mul, map_inv] using congrArg A (show
      a (log 2) * u r * (a (log 2))⁻¹ = u r * u r by
        rw [← u_add, conj_u]
        simp [a, exp_log (by norm_num : (0 : ℝ) < 2), two_mul])
  rw [hw, conj_w] at h
  constructor
  · intro he
    have hy := congrArg py h
    have he' : exp (-ht (A (a (log 2)))) = 2⁻¹ := by rw [exp_neg, he]
    simp [w, he'] at hy
    exact ext h0 rfl (by change py (A (u r)) = 0; norm_num at hy; linarith)
  · intro he
    have hx := congrArg px h
    have he' : exp (ht (A (a (log 2)))) = 2⁻¹ := by simpa only [exp_neg, inv_inv] using congrArg Inv.inv he
    simp [w, he'] at hx
    norm_num at hx
    linarith


open OMA.S_mo_462047
open Set Topology

instance : TopologicalSpace Sol := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))
instance : T2Space Sol := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))
instance : SecondCountableTopology Sol := inferInstanceAs (SecondCountableTopology (ℝ × ℝ × ℝ))
instance : SimplyConnectedSpace Sol := inferInstanceAs (SimplyConnectedSpace (ℝ × ℝ × ℝ))

abbrev R3 := ℝ × ℝ × ℝ
abbrev E3 := Euclidean 3
noncomputable abbrev I3 := model 3

noncomputable def coords : R3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [R3, E3, Module.finrank_prod, finrank_euclideanSpace])

noncomputable def solChart : OpenPartialHomeomorph Sol E3 :=
  coords.toHomeomorph.toOpenPartialHomeomorph

noncomputable instance : ChartedSpace E3 Sol := solChart.singletonChartedSpace rfl

instance : IsManifold I3 ∞ Sol := solChart.isManifold_singleton rfl

theorem smooth_unary {f : Sol → Sol} (hf : ContDiff ℝ ∞ (show R3 → R3 from f)) :
    ContMDiff I3 I3 ∞ f := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  exact (coords.contDiff.comp (hf.comp coords.symm.contDiff)).contDiffAt.contDiffWithinAt

theorem smooth_binary {f : Sol × Sol → Sol} (hf : ContDiff ℝ ∞ (show R3 × R3 → R3 from f)) :
    ContMDiff (I3.prod I3) I3 ∞ f := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  rw [extChartAt_prod]
  exact (coords.contDiff.comp (hf.comp (coords.symm.contDiff.prodMap
    coords.symm.contDiff))).contDiffAt.contDiffWithinAt

instance : ContMDiffMul I3 ∞ Sol where
  contMDiff_mul := by
    apply smooth_binary
    change ContDiff ℝ ∞ (fun p : R3 × R3 =>
      (p.1.1 + p.2.1, p.1.2.1 + exp p.1.1 * p.2.2.1, p.1.2.2 + exp (-p.1.1) * p.2.2.2))
    fun_prop

instance : LieGroup I3 ∞ Sol where
  contMDiff_inv := by
    apply smooth_unary
    change ContDiff ℝ ∞ (fun p : R3 =>
      (-p.1, -(exp (-p.1) * p.2.1), -(exp p.1 * p.2.2)))
    fun_prop

def flip (p : Sol) : Sol := mk (-ht p) (py p) (px p)

@[simp] theorem flip_flip (p : Sol) : flip (flip p) = p := by
  apply ext <;> simp [flip]

@[simp] theorem flip_one : flip (1 : Sol) = 1 := by
  apply ext <;> simp [flip]

@[simp] theorem flip_mul (p q : Sol) : flip (p * q) = flip p * flip q := by
  apply ext <;> simp [flip, add_comm]

theorem smooth_flip : ContMDiff I3 I3 ∞ flip := by
  apply smooth_unary
  change ContDiff ℝ ∞ (fun p : R3 => (-p.1, p.2.2, p.2.1))
  fun_prop

-- The involution exchanges the two translation axes and reverses the height.
def Ambient := Sol ⊕ Sol

def base : Ambient → Sol := Sum.elim id id
def side : Ambient → Bool := Sum.elim (fun _ => false) (fun _ => true)
def put (b : Bool) : Sol → Ambient := if b then Sum.inr else Sum.inl

@[simp] theorem base_put (b : Bool) (p : Sol) : base (put b p) = p := by cases b <;> rfl
@[simp] theorem side_put (b : Bool) (p : Sol) : side (put b p) = b := by cases b <;> rfl
@[simp] theorem put_side_base (g : Ambient) : put (side g) (base g) = g := by cases g <;> rfl

theorem ambient_ext {g h : Ambient} (hs : side g = side h) (hb : base g = base h) : g = h := by
  simpa only [put_side_base] using congrArg₂ put hs hb

def twist (b : Bool) (p : Sol) : Sol := if b then flip p else p

@[simp] theorem twist_false (p : Sol) : twist false p = p := rfl
@[simp] theorem twist_true (p : Sol) : twist true p = flip p := rfl
@[simp] theorem twist_one (b : Bool) : twist b 1 = 1 := by cases b <;> simp
@[simp] theorem twist_mul (b : Bool) (p q : Sol) :
    twist b (p*q) = twist b p * twist b q := by cases b <;> simp
@[simp] theorem twist_twist (b c : Bool) (p : Sol) :
    twist b (twist c p) = twist (b ^^ c) p := by cases b <;> cases c <;> simp

@[simp] theorem twist_inv (b : Bool) (p : Sol) : twist b p⁻¹ = (twist b p)⁻¹ := by
  cases b
  · rfl
  · apply ext <;> simp [flip]

noncomputable def amul (p q : Ambient) : Ambient :=
  put (side p ^^ side q) (base p * twist (side p) (base q))

noncomputable def ainv (p : Ambient) : Ambient :=
  put (side p) (twist (side p) (base p)⁻¹)

noncomputable instance : Group Ambient where
  one := put false 1
  mul := amul
  inv := ainv
  mul_assoc p q r := by
    change amul (amul p q) r = amul p (amul q r)
    apply ambient_ext
    · simp [amul]
    · simp [amul, mul_assoc]
  one_mul p := by
    change amul (put false 1) p = p
    simp [amul]
  mul_one p := by
    change amul p (put false 1) = p
    simp [amul]
  inv_mul_cancel p := by
    change amul (ainv p) p = put false 1
    simp [amul, ainv]

@[simp] theorem side_one : side (1 : Ambient) = false := rfl
@[simp] theorem base_one : base (1 : Ambient) = 1 := rfl
@[simp] theorem side_mul (g h : Ambient) : side (g*h) = (side g ^^ side h) := side_put _ _
@[simp] theorem base_mul (g h : Ambient) : base (g*h) = base g * twist (side g) (base h) := base_put _ _
@[simp] theorem side_inv (g : Ambient) : side g⁻¹ = side g := side_put _ _
@[simp] theorem base_inv (g : Ambient) : base g⁻¹ = twist (side g) (base g)⁻¹ := base_put _ _

noncomputable def incl : Sol →* Ambient where
  toFun := put false
  map_one' := rfl
  map_mul' g h := by apply ambient_ext <;> simp

theorem incl_inj : Function.Injective incl := by
  intro x y h
  exact Sum.inl.inj h

theorem ambient_derived : incl.range = commutator Ambient := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have map_derived (x : Sol) (hx : x ∈ commutator Sol) : incl x ∈ commutator Ambient := by
      rw [commutator_eq_closure] at hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨p, q, rfl⟩ := hx
        rw [commutator_eq_closure]
        apply Subgroup.subset_closure
        exact ⟨incl p, incl q, by simp [commutatorElement_def]⟩
      | one => simp
      | mul x y _ _ hx hy => simpa using Subgroup.mul_mem _ hx hy
      | inv x _ hx => simpa using Subgroup.inv_mem _ hx
    have hd := map_derived (w (px g) (py g)) (by rw [sol_derived]; rfl)
    have ht' : incl (a (ht g)) ∈ commutator Ambient := by
      let z := put true (1 : Sol)
      let q := incl (a (-(ht g / 2)))
      have hm : z * q * z⁻¹ * q⁻¹ ∈ commutator Ambient := by
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure ⟨z, q, rfl⟩
      have he : z * q * z⁻¹ * q⁻¹ = incl (a (ht g)) := by
        apply ambient_ext
        · rfl
        · change base (z*q*z⁻¹*q⁻¹) = a (ht g)
          simp [z, q, incl, flip, a]
          apply ext <;> simp
      rwa [he] at hm
    have hg : w (px g) (py g) * a (ht g) = g := by apply ext <;> simp [w, a]
    simpa [← map_mul, hg] using Subgroup.mul_mem _ hd ht'
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨p, q, rfl⟩
    have hs : side (p*q*p⁻¹*q⁻¹) = false := by
      rw [side_mul, side_mul, side_mul, side_inv, side_inv]
      cases side p <;> cases side q <;> rfl
    refine ⟨base (p*q*p⁻¹*q⁻¹), ?_⟩
    change put false _ = _
    rw [← hs, put_side_base]
    rfl

instance : TopologicalSpace Ambient := inferInstanceAs (TopologicalSpace (Sol ⊕ Sol))
instance : T2Space Ambient := inferInstanceAs (T2Space (Sol ⊕ Sol))
instance : SecondCountableTopology Ambient := inferInstanceAs (SecondCountableTopology (Sol ⊕ Sol))
noncomputable instance : ChartedSpace E3 Ambient := inferInstanceAs (ChartedSpace E3 (Sol ⊕ Sol))
instance : IsManifold I3 ∞ Ambient := inferInstanceAs (IsManifold I3 ∞ (Sol ⊕ Sol))

theorem smooth_base : ContMDiff I3 I3 ∞ base := contMDiff_id.sumElim contMDiff_id

theorem smooth_put (b : Bool) : ContMDiff I3 I3 ∞ (put b) := by
  cases b
  · exact ContMDiff.inl
  · exact ContMDiff.inr

theorem smooth_twist (b : Bool) : ContMDiff I3 I3 ∞ (twist b) := by
  cases b
  · exact contMDiff_id
  · exact smooth_flip

theorem side_locally_const (z : Ambient) : ∀ᶠ p in 𝓝 z, side p = side z := by
  cases z with
  | inl p =>
    filter_upwards [isOpen_range_inl.eventually_mem (mem_range_self p)] with x hx
    obtain ⟨y, rfl⟩ := hx
    rfl
  | inr p =>
    filter_upwards [isOpen_range_inr.eventually_mem (mem_range_self p)] with x hx
    obtain ⟨y, rfl⟩ := hx
    rfl

instance : ContMDiffMul I3 ∞ Ambient where
  contMDiff_mul := by
    intro z
    have hb₁ := smooth_base.comp (contMDiff_fst (I := I3) (J := I3) (n := ∞) (M := Ambient) (N := Ambient))
    have hb₂ := smooth_base.comp (contMDiff_snd (I := I3) (J := I3) (n := ∞) (M := Ambient) (N := Ambient))
    have hf : ContMDiff (I3.prod I3) I3 ∞ (fun p : Ambient × Ambient =>
        put (side z.1 ^^ side z.2) (base p.1 * twist (side z.1) (base p.2))) :=
      (smooth_put _).comp (hb₁.mul ((smooth_twist _).comp hb₂))
    apply hf.contMDiffAt.congr_of_eventuallyEq
    have h₁ := continuous_fst.continuousAt.preimage_mem_nhds (side_locally_const z.1)
    have h₂ := continuous_snd.continuousAt.preimage_mem_nhds (side_locally_const z.2)
    filter_upwards [h₁, h₂] with p hp hq
    change side p.1 = side z.1 at hp
    change side p.2 = side z.2 at hq
    change put (side p.1 ^^ side p.2) _ = _
    rw [hp, hq]

instance : LieGroup I3 ∞ Ambient where
  contMDiff_inv := by
    intro z
    have hf : ContMDiff I3 I3 ∞ (fun p : Ambient =>
        put (side z) (twist (side z) (base p)⁻¹)) :=
      (smooth_put _).comp ((smooth_twist _).comp smooth_base.inv)
    apply hf.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [side_locally_const z] with p hp
    change put (side p) _ = _
    rw [hp]

theorem disconnected_integral : AdmitsIntegral (d := 3) Sol false :=
  ⟨3, Ambient, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (fun h => Bool.noConfusion h), incl, incl_inj, ambient_derived, smooth_put false⟩

theorem aut_axis_scale (A : MulAut Sol)
    (hA : ∀ r, A (u r) = u (px (A (u r))))
    (hAi : ∀ r, A.symm (u r) = u (px (A.symm (u r)))) :
    ∃ c : ℝ, ∀ r, A (u r) = u (c * r) := by
  let c := px (A (u 1))
  have hc : c ≠ 0 := by
    intro h
    have hh : A (u 1) = 1 := by
      calc
        A (u 1) = u c := hA 1
        _ = 1 := by rw [h]; rfl
    exact u_one_ne (A.injective (hh.trans (map_one A).symm))
  -- Normalizing by the image of one makes the additive map positive on positive inputs.
  let F : ℝ →+ ℝ :=
    { toFun := fun r => px (A (u r)) / c
      map_zero' := by change px (A 1) / c = 0; simp
      map_add' := fun r s => by
        change px (A (u (r + s))) / c = px (A (u r)) / c + px (A (u s)) / c
        rw [u_add, map_mul, px_mul, aut_ht_zero A _ rfl, exp_zero, one_mul, add_div] }
  have Fpos (r : ℝ) (hr : 0 < r) : 0 < F r := by
    have he : a (log r) * u 1 * (a (log r))⁻¹ = u r := by
      rw [conj_u, mul_one]
      simp [a, exp_log hr]
    have h := congrArg A he
    simp only [map_mul, map_inv] at h
    rw [hA 1, conj_u] at h
    change 0 < px (A (u r)) / c
    rw [← h]
    change 0 < (exp (ht (A (a (log r)))) * c) / c
    rw [mul_div_cancel_right₀ _ hc]
    exact exp_pos _
  have Fmono : Monotone F := by
    rw [monotone_iff_forall_lt]
    intro r s hrs
    have h := Fpos (s-r) (sub_pos.mpr hrs)
    rw [map_sub] at h
    exact le_of_lt (sub_pos.mp h)
  have Fsurj : Function.Surjective F := by
    intro r
    let x := px (A.symm (u (r*c)))
    have hx : A (u x) = u (r*c) := by
      rw [← hAi, MulEquiv.apply_symm_apply]
    refine ⟨x, ?_⟩
    change px (A (u x)) / c = r
    rw [hx]
    exact mul_div_cancel_right₀ _ hc
  let L := F.toRealLinearMap (Fmono.continuous_of_surjective Fsurj)
  have Fone : F 1 = 1 := div_self hc
  refine ⟨c, fun r => ?_⟩
  have he : F r = r := calc
    F r = L (r • (1 : ℝ)) := by simp [L]
    _ = r • F 1 := L.map_smul r 1
    _ = r := by simp [Fone]
  rw [hA r]
  congr 1
  have e := (div_eq_iff hc).mp he
  exact e.trans (mul_comm r c)

theorem no_connected_ambient {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [ConnectedSpace H]
    (f : Sol →* H) (hfi : Function.Injective f) (hfr : f.range = commutator H) : False := by
  let e : Sol ≃* commutator H :=
    (MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hfr)
  have ef (g : Sol) : (e g : H) = f g := rfl
  let A (h : H) : MulAut Sol := (e.trans (MulAut.conjNormal h)).trans e.symm
  have act (h : H) (g : Sol) : f (A h g) = h * f g * h⁻¹ := by
    rw [← ef, ← ef]
    change (e (e.symm ((MulAut.conjNormal h) (e g))) : H) = _
    rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply]
  have act_inv (h : H) : (A h).symm = A h⁻¹ := by
    ext g
    apply hfi
    rw [act]
    have ha := act h ((A h).symm g)
    rw [MulEquiv.apply_symm_apply] at ha
    rw [ha]
    group

  -- These tests are closed in H even when the map to the commutator subgroup
  -- has no continuous inverse for the subspace topology.
  let t := a (log 2)
  let Y (h : H) := h * f (u 1) * h⁻¹
  let P : Set H := {h | f t * Y h * (f t)⁻¹ = Y h * Y h}
  let Q : Set H := {h | (f t)⁻¹ * Y h * f t = Y h * Y h}
  have Ycont : Continuous Y := (continuous_id.mul continuous_const).mul continuous_inv
  have Pclosed : IsClosed P :=
    isClosed_eq ((continuous_const.mul Ycont).mul continuous_const) (Ycont.mul Ycont)
  have Qclosed : IsClosed Q :=
    isClosed_eq ((continuous_const.mul Ycont).mul continuous_const) (Ycont.mul Ycont)
  have he₂ : exp (log 2) = 2 := exp_log (by norm_num)
  have hei₂ : exp (-log 2) = 2⁻¹ := by rw [exp_neg, he₂]
  have ptest (h : H) : h ∈ P ↔
      t * A h (u 1) * t⁻¹ = A h (u 1) * A h (u 1) := by
    change f t * Y h * (f t)⁻¹ = Y h * Y h ↔ _
    rw [show Y h = f (A h (u 1)) from (act h (u 1)).symm]
    simp only [← map_inv, ← map_mul, hfi.eq_iff]
  have qtest (h : H) : h ∈ Q ↔
      t⁻¹ * A h (u 1) * (t⁻¹)⁻¹ = A h (u 1) * A h (u 1) := by
    change (f t)⁻¹ * Y h * f t = Y h * Y h ↔ _
    rw [show Y h = f (A h (u 1)) from (act h (u 1)).symm]
    simp only [← map_inv, ← map_mul, hfi.eq_iff, inv_inv]
  have pos_mem (h : H) (hh : exp (ht (A h t)) = 2) : h ∈ P := by
    rw [ptest h, (aut_axis (A h) 1).1 hh, conj_u, ← u_add]
    simp [t, a, he₂, two_mul]
  have neg_not_mem (h : H) (hh : exp (-ht (A h t)) = 2) : h ∈ Q ∧ h ∉ P := by
    let y := py (A h (u 1))
    have hv : A h (u 1) = w 0 y :=
      ext (aut_ht_zero _ _ rfl) ((aut_axis (A h) 1).2 hh) rfl
    have hy : y ≠ 0 := by
      intro h0
      have h1 : A h (u 1) = 1 := hv.trans (by rw [h0]; rfl)
      exact u_one_ne ((A h).injective (h1.trans (map_one (A h)).symm))
    constructor
    · rw [qtest h, hv, conj_w]
      apply ext <;> simp [t, a, w, he₂, two_mul]
    · intro hm
      have hp := congrArg py ((ptest h).mp hm)
      rw [hv, conj_w] at hp
      simp [t, a, w, hei₂] at hp
      exact hy (by norm_num at hp; linarith)
  have pos_not_Q (h : H) (hh : exp (ht (A h t)) = 2) : h ∉ Q := by
    let x := px (A h (u 1))
    have hv : A h (u 1) = u x := (aut_axis (A h) 1).1 hh
    have hx : x ≠ 0 := by
      intro h0
      have h1 : A h (u 1) = 1 := hv.trans (by rw [h0]; rfl)
      exact u_one_ne ((A h).injective (h1.trans (map_one (A h)).symm))
    intro hm
    have hp := congrArg px ((qtest h).mp hm)
    rw [hv, conj_u] at hp
    simp [t, a, u, hei₂] at hp
    exact hx (by norm_num at hp; linarith)
  have Pc : Pᶜ = Q := by
    ext h
    rcases aut_doubling (A h) with hp | hq
    · exact iff_of_false (fun hh => hh (pos_mem h hp)) (pos_not_Q h hp)
    · exact iff_of_true (neg_not_mem h hq).2 (neg_not_mem h hq).1
  have hone : (1 : H) ∈ P := by
    change f t * Y 1 * (f t)⁻¹ = Y 1 * Y 1
    simp only [Y, one_mul, inv_one, mul_one]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [conj_u, ← u_add]
    norm_num [t, a, he₂]
  have Pfull : P = univ :=
    (show IsClopen P from ⟨Pclosed, isClosed_compl_iff.mp (Pc ▸ Qclosed)⟩).eq_univ ⟨1, hone⟩
  have positive (h : H) : exp (ht (A h t)) = 2 := by
    rcases aut_doubling (A h) with hp | hq
    · exact hp
    · exact ((neg_not_mem h hq).2 (Pfull.symm ▸ mem_univ h)).elim
  have scale (h : H) : ∃ c : ℝ, ∀ r,
        h * f (u r) * h⁻¹ = f (u (c*r)) := by
    obtain ⟨c, hc⟩ := aut_axis_scale (A h)
      (fun r => (aut_axis (A h) r).1 (positive h))
      (fun r => by rw [act_inv]; exact (aut_axis (A h⁻¹) r).1 (positive h⁻¹))
    exact ⟨c, fun r => by rw [← act, hc]⟩
  have swap (h k : H) (r : ℝ) :
      (h*k) * f (u r) * (h*k)⁻¹ = (k*h) * f (u r) * (k*h)⁻¹ := by
    obtain ⟨c, hc⟩ := scale h
    obtain ⟨d, hd⟩ := scale k
    calc
      _ = h * (k * f (u r) * k⁻¹) * h⁻¹ := by group
      _ = f (u (c * (d * r))) := by rw [hd, hc]
      _ = f (u (d * (c * r))) := by rw [← mul_assoc, mul_comm c d, mul_assoc]
      _ = k * (h * f (u r) * h⁻¹) * k⁻¹ := by rw [hc, hd]
      _ = _ := by group
  have centralizes : commutator H ≤ Subgroup.centralizer (range (fun r => f (u r))) := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨h, k, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨r, rfl⟩
    rw [commutatorElement_def]
    calc
      _ = (h*k) * ((k⁻¹*h⁻¹) * f (u r) * (k⁻¹*h⁻¹)⁻¹) * (h⁻¹*k⁻¹) := by group
      _ = (h*k) * ((h⁻¹*k⁻¹) * f (u r) * (h⁻¹*k⁻¹)⁻¹) * (h⁻¹*k⁻¹) := by
        rw [swap k⁻¹ h⁻¹]
      _ = _ := by group
  have hft : f t ∈ commutator H := hfr ▸ ⟨t, rfl⟩
  have hcomm := Subgroup.mem_centralizer_iff.mp (centralizes hft) (f (u 1)) ⟨1, rfl⟩
  have hg : u 1 * t = t * u 1 := hfi (by simpa only [map_mul] using hcomm)
  have heq : t * u 1 * t⁻¹ = u 1 := by rw [← hg, mul_assoc, mul_inv_cancel, mul_one]
  have hne : (2 : ℝ) ≠ 1 := by norm_num
  apply hne
  rw [conj_u] at heq
  simpa [t, a, u, he₂] using congrArg px heq

end SolCounterexample

open OMA.S_mo_462047 SolCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462047.main) := by
  intro claimed
  obtain ⟨e, H, hgroup, htop, hchart, hT2, _, hLie, hc, f, hfi, hfr, _⟩ :=
    claimed 3 Sol inferInstance disconnected_integral
  letI : Group H := hgroup
  letI : TopologicalSpace H := htop
  letI : ChartedSpace (Euclidean e) H := hchart
  letI : T2Space H := hT2
  letI : LieGroup (model e) ∞ H := hLie
  letI : IsTopologicalGroup H := topologicalGroup_of_lieGroup (model e) ∞
  letI : ConnectedSpace H := hc rfl
  exact no_connected_ambient f hfi hfr
