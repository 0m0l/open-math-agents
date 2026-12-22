import OMAStatements.S_mo_130537
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

namespace Helpers
open Matrix OMA.S_mo_130537
variable {K : Type} [RCLike K] {n : ℕ}
abbrev E (K : Type) (n : ℕ) := Fin n → K
abbrev U (K : Type) [RCLike K] (n : ℕ) := Matrix.unitaryGroup (Fin n) K

noncomputable section

def D (x y : E K n) : K := star x ⬝ᵥ y
def N (x : E K n) : ℝ := ∑ i, ‖x i‖ ^ 2
variable (x y z : E K n) (a : K)

lemma ds : star (D x y) = D y x := by
  simp [D, dotProduct, star_sum, mul_comm]

@[simp] lemma da : D x (y + z) = D x y + D x z := dotProduct_add _ _ _
@[simp] lemma db : D (x + y) z = D x z + D y z := by simp [D, add_dotProduct]
@[simp] lemma dc : D x (y - z) = D x y - D x z := dotProduct_sub _ _ _
@[simp] lemma dd : D (x - y) z = D x z - D y z := by simp [D, sub_dotProduct]
@[simp] lemma de : D x (a • y) = a * D x y := dotProduct_smul _ _ _
@[simp] lemma df : D (a • x) y = star a * D x y := by
  simp [D, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
@[simp] lemma dz : D x 0 = 0 := by simp [D]
@[simp] lemma dz' : D 0 x = 0 := by simp [D]

lemma dn : D x x = (N x : K) := by
  simp [D, dotProduct, N, RCLike.star_def, RCLike.conj_mul]

lemma np {x : E K n} (hx : x ≠ 0) : 0 < N x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma dne {x : E K n} (hx : x ≠ 0) : D x x ≠ 0 := by
  rw [dn]
  exact_mod_cast (np hx).ne'

lemma dU (g : U K n) : D (g.val *ᵥ x) (g.val *ᵥ y) = D x y := by
  unfold D
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp g.property, vecMul_one]

lemma um (g h : U K n) : (g*h).val *ᵥ x = g.val *ᵥ (h.val *ᵥ x) :=
  (mulVec_mulVec _ _ _).symm
@[simp] lemma uo : (1 : U K n).val *ᵥ x = x := one_mulVec _
lemma ue {g h : U K n} (he : ∀ x, g.val *ᵥ x = h.val *ᵥ x) : g = h :=
  Subtype.ext (mulVec_injective (funext he))

def M (x : E K n) (a : K) : Matrix (Fin n) (Fin n) K :=
  1 + Matrix.of fun i j => a * x i * star (x j)

lemma mv : M x a *ᵥ y = y + (a * D x y) • x := by
  rw [M, add_mulVec, one_mulVec]
  ext i
  simp [mulVec, dotProduct, D, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

lemma ms : star (M x a) = M x (star a) := by
  simp only [M, star_add, star_one]
  congr 1
  ext i j
  simp [mul_comm, mul_left_comm, mul_assoc]

def Valid (x : E K n) (a : K) := a + star a + star a * a * D x x = 0

def R (x : E K n) (a : K) (h : Valid x a) : U K n :=
  ⟨M x a, mem_unitaryGroup_iff'.mpr (by
    unfold Valid at h
    apply mulVec_injective
    funext y
    rw [ms, ← mulVec_mulVec, mv, mv, da, de, one_mulVec, add_assoc, ← add_smul,
      show a * D x y + star a * (D x y + a * D x y * D x x) =
        (a + star a + star a * a * D x x) * D x y by ring, h,
      zero_mul, zero_smul, add_zero])⟩

lemma rv (h : Valid x a) : (R x a h).val *ᵥ y = y + (a * D x y) • x := mv x y a

def F (g : U K n) := LinearMap.ker (g.val - 1).mulVecLin

lemma mf (g : U K n) : x ∈ F g ↔ g.val *ᵥ x = x := by
  simp [F, LinearMap.mem_ker, sub_eq_zero]

lemma dimE : Module.finrank K (E K n) = n := by simp [E]

lemma bound (g : U K n) : Module.finrank K (F g) ≤ n :=
  (F g).finrank_le.trans_eq dimE

lemma moved {g : U K n} (hg : g ≠ 1) : ∃ x, g.val *ᵥ x ≠ x := by
  by_contra! h
  exact hg (ue fun x => (h x).trans (uo x).symm)

lemma validInv {t : K} (ht : t ≠ 0) (e : t + star t + D x x = 0) : Valid x t⁻¹ := by
  unfold Valid
  rw [star_inv₀, show D x x = -(t + star t) by linear_combination e]
  have hs : star t ≠ 0 := by simpa
  field_simp
  ring

lemma step (g : U K n) (hx : g.val *ᵥ x ≠ x) :
    ∃ (a : K) (h : Valid (g.val *ᵥ x - x) a), a ≠ 0 ∧
      Module.finrank K (F g) < Module.finrank K (F ((R _ _ h)⁻¹ * g)) := by
  let v := g.val *ᵥ x - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hx
  have e : D v x + star (D v x) + D v v = 0 := by
    rw [ds]
    simp only [v, dd, dc, dU]
    ring
  have ht : D v x ≠ 0 := by
    intro he
    exact dne hv (by simpa [he] using e)
  let h := validInv v ht e
  let r := R v _ h
  have eq (y : E K n) (hy : g.val *ᵥ y = r.val *ᵥ y) : y ∈ F (r⁻¹ * g) := by
    rw [mf, um, hy, ← um, inv_mul_cancel, uo]
  refine ⟨_, h, inv_ne_zero ht, Submodule.finrank_lt_finrank_of_lt ⟨?_, ?_⟩⟩
  · intro y hy
    rw [mf] at hy
    have hz : D v y = 0 := by
      unfold v
      rw [dd]
      apply sub_eq_zero.mpr
      simpa only [hy] using dU x y g 
    apply eq
    simp [r, rv, hz, hy]
  · intro he
    apply hx
    apply (mf x g).mp
    apply he
    apply eq
    rw [show r = R v _ h from rfl, rv, inv_mul_cancel₀ ht, one_smul]
    unfold v
    abel

lemma rankR {v : E K n} {a : K} {h : Valid v a} (hv : v ≠ 0) (ha : a ≠ 0) :
    R v a h ≠ 1 ∧ Module.finrank K (F (R v a h)) + 1 = n := by
  let f : E K n →ₗ[K] K := { toFun := D v, map_add' := da v, map_smul' := fun c y => de v y c }
  have eq : F (R v a h) = LinearMap.ker f := by
    ext y
    rw [mf, rv, LinearMap.mem_ker]
    change _ ↔ D v y = 0
    simp [hv, ha]
  have top : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro b
    exact ⟨(b / D v v) • v, (de _ _ _).trans (div_mul_cancel₀ _ (dne hv))⟩
  constructor
  · intro he
    have hm : v ∈ F (R v a h) := (mf _ _).mpr (by rw [he, uo])
    rw [eq] at hm
    exact dne hv (LinearMap.mem_ker.mp hm)
  · rw [eq, add_comm]
    have hh := f.finrank_range_add_finrank_ker
    rw [top, finrank_top, Module.finrank_self, dimE] at hh
    exact hh

lemma generate (P : U K n → Prop)
    (hp : ∀ (v : E K n) (a : K) (h : Valid v a), v ≠ 0 → a ≠ 0 → P (R v a h))
    (g : U K n) :
    ∃ L : List (U K n), L.length + Module.finrank K (F g) ≤ n ∧
      (∀ r ∈ L, P r) ∧ L.prod = g := by
  by_cases hg : g = 1
  · exact ⟨[], by simpa using bound g, by simp, by simp [hg]⟩
  obtain ⟨x,hx⟩ := moved hg
  obtain ⟨a,h,ha,lt⟩ := step x g hx
  let r := R _ _ h
  obtain ⟨l,hl,pl,el⟩ := generate P hp (r⁻¹ * g)
  refine ⟨r :: l, ?_, List.forall_mem_cons.mpr ⟨hp _ _ _ (sub_ne_zero.mpr hx) ha, pl⟩,
    by rw [List.prod_cons, el, mul_inv_cancel_left]⟩
  rw [List.length_cons]
  change Module.finrank K (F g) < Module.finrank K (F (r⁻¹ * g)) at lt
  omega
termination_by n - Module.finrank K (F g)
decreasing_by
  have := bound (r⁻¹ * g)
  change Module.finrank K (F g) < Module.finrank K (F (r⁻¹ * g)) at lt
  omega

lemma squareR {v : E K n} {a : K} (h : Valid v a) (ha : star a = a) :
    R v a h * R v a h = 1 := by
  have e : (R v a h)⁻¹ = R v a h := Subtype.ext (show star (M v a) = _ by
    rw [ms, ha]; rfl)
  exact inv_eq_iff_mul_eq_one.mp e

lemma detM (v : E K n) (b : K) : (M v b).det = 1 + b * D v v := by
  let A : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => b * v i
  let B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j => star (v j)
  have he : M v b = 1 + A * B := by ext; simp [M, A, B, Matrix.mul_apply]
  rw [he, det_one_add_mul_comm, det_fin_one]
  simp [Matrix.mul_apply, A, B, D, dotProduct, Finset.mul_sum, mul_left_comm]

lemma realP (v : E ℝ n) (b : ℝ) (h : Valid v b) (hv : v ≠ 0) (hb : b ≠ 0) :
    IsRealReflection (R v b h) :=
  ⟨(rankR (h := h) hv hb).1, squareR h rfl, (rankR (h := h) hv hb).2⟩

lemma complexP (v : E ℂ n) (b : ℂ) (h : Valid v b) (hv : v ≠ 0) (hb : b ≠ 0) :
    IsGenReflection (R v b h) := rankR hv hb

abbrev C (n : ℕ) := E ℂ n

lemma normPhase {b : ℂ} : ‖b‖ = 1 ↔ star b * b = 1 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj]
  constructor
  · intro h
    simp [h]
  · intro h
    nlinarith [norm_nonneg b]

lemma unitD {v : C n} : N v = 1 ↔ D v v = 1 := by
  rw [dn]
  change _ ↔ (↑(N v) : ℂ) = 1
  rw [Complex.ofReal_eq_one]

lemma gM (v : C n) (b : ℂ) : genReflMat v b = M v (b-1) := by
  ext i j
  simp [genReflMat, M, Matrix.one_apply]

lemma scaleM (v : C n) (a c b : ℂ) (e : b * c * star c = a) :
    M v a = M (c • v) b := by
  subst a
  ext i j
  simp [M]
  ring

lemma normalize {v : C n} {a : ℂ} (hv : v ≠ 0) (h : Valid v a) :
    ∃ w : C n, N w = 1 ∧ w ∈ Submodule.span ℂ {v} ∧
      ∃ b : ℂ, ‖b‖ = 1 ∧ M v a = genReflMat w b := by
  let c : ℂ := ↑(Real.sqrt (N v))
  have hc : star c = c := by simp [c]
  have hc0 : c ≠ 0 := by unfold c; exact_mod_cast (Real.sqrt_pos.mpr (np hv)).ne'
  have e : D v v = c * c := by
    rw [dn]
    change (N v : ℂ) = (Real.sqrt (N v) : ℂ) * ↑(Real.sqrt (N v))
    exact_mod_cast (Real.mul_self_sqrt (np hv).le).symm
  refine ⟨c⁻¹ • v, unitD.mpr ?_, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
    1 + a * D v v, normPhase.mpr ?_, ?_⟩
  · rw [df, de, star_inv₀, hc, e]
    field_simp
  · rw [star_add, star_one, star_mul, ds]
    unfold Valid at h
    linear_combination D v v * h
  · rw [gM]
    apply scaleM
    rw [star_inv₀, hc, e]
    field_simp
    ring

lemma phaseValid {v : C n} {b : ℂ} (hv : N v = 1) (hb : ‖b‖ = 1) :
    Valid v (b-1) := by
  unfold Valid
  rw [unitD.mp hv, star_sub, star_one]
  linear_combination normPhase.mp hb

lemma fromPhase {g : U ℂ n} {v : C n} {b : ℂ} (hv : N v = 1) (hb : ‖b‖ = 1)
    (hne : b ≠ 1) (he : g.val = genReflMat v b) : IsGenReflection g := by
  have hn : v ≠ 0 := by intro e; have := unitD.mp hv; simp [e] at this
  rw [show g = R v _ (phaseValid hv hb) from Subtype.ext (he.trans (gM _ _))]
  exact complexP _ _ _ hn (sub_ne_zero.mpr hne)

lemma phaseDet {g : U ℂ n} {v : C n} {b : ℂ} (hv : N v = 1)
    (he : g.val = genReflMat v b) : g.val.det = b := by
  rw [he, gM, detM, unitD.mp hv]; ring

lemma charG (g : U ℂ n) : IsGenReflection g ↔
    ∃ v : C n, N v = 1 ∧ ∃ b : ℂ, ‖b‖ = 1 ∧ b ≠ 1 ∧ g.val = genReflMat v b := by
  constructor
  · rintro ⟨hg,hr⟩
    change Module.finrank ℂ (F g) + 1 = n at hr
    obtain ⟨x,hx⟩ := moved hg
    obtain ⟨a,h,ha,lt⟩ := step x g hx
    let r := R _ _ h
    have e : r⁻¹ * g = 1 := by
      by_contra hn
      obtain ⟨y,hy⟩ := moved hn
      obtain ⟨_,h',_,lt'⟩ := step y _ hy
      have := bound ((R _ _ h')⁻¹ * (r⁻¹ * g))
      change Module.finrank ℂ (F g) < Module.finrank ℂ (F (r⁻¹ * g)) at lt
      omega
    obtain ⟨w,hw,_,b,hb,eq⟩ := normalize (sub_ne_zero.mpr hx) h
    have er : g.val = genReflMat w b := by
      exact (congrArg Subtype.val (inv_mul_eq_one.mp e).symm).trans eq
    refine ⟨w,hw,b,hb,?_,er⟩
    intro eb
    apply hg
    apply Subtype.ext
    rw [er, eb, gM]
    change _ = (1 : Matrix _ _ ℂ)
    ext i j
    simp [M]
  · rintro ⟨v,hv,b,hb,hn,he⟩
    exact fromPhase hv hb hn he

lemma obstruction {g : U ℂ n} (hg : IsGenReflection g) : g.val.det ≠ 1 := by
  obtain ⟨v,hv,b,_,hn,he⟩ := (charG g).mp hg
  rwa [phaseDet hv he]

lemma detTwo {g : U ℂ n} (hg : IsOrderTwoReflection g) : g.val.det = -1 := by
  have e : g.val.det * g.val.det = 1 := by
    rw [← det_mul]
    change (g*g).val.det = _
    rw [hg.2]; exact det_one
  exact (sq_eq_one_iff.mp (by rw [sq]; exact e)).resolve_left (obstruction hg.1)

lemma charT (g : U ℂ n) : IsOrderTwoReflection g ↔
    ∃ v : C n, N v = 1 ∧ g.val = genReflMat v (-1) := by
  constructor
  · intro h
    obtain ⟨v,hv,b,_,_,he⟩ := (charG g).mp h.1
    rw [← phaseDet hv he, detTwo h] at he
    exact ⟨_,hv,he⟩
  · rintro ⟨v,hv,he⟩
    have hb : ‖(-1 : ℂ)‖ = 1 := by simp
    refine ⟨fromPhase hv hb (by norm_num) he, ?_⟩
    rw [show g = R v _ (phaseValid hv hb) from Subtype.ext (he.trans (gM _ _))]
    exact squareR _ (by simp)

lemma perfect (G : Subgroup (U ℂ n))
    (h : Subgroup.closure {g : U ℂ n | g ∈ G ∧ IsGenReflection g} = G)
    (hp : ⁅G,G⁆ = G) : G = ⊥ := by
  have dm (g k : U ℂ n) : (g*k).val.det = g.val.det * k.val.det := det_mul _ _
  have di (g : U ℂ n) : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← dm, mul_inv_cancel]
    exact det_one
  let H : Subgroup (U ℂ n) :=
    { carrier := {g | g.val.det = 1}
      one_mem' := det_one
      mul_mem' := fun {g k} hg hk => show (g*k).val.det = 1 by
        rw [dm, show g.val.det = 1 from hg, show k.val.det = 1 from hk, one_mul]
      inv_mem' := fun {g} hg => show (g⁻¹).val.det = 1 by
        simpa [show g.val.det = 1 from hg] using di g }
  have le : G ≤ H := by
    rw [← hp, Subgroup.commutator_le]
    intro g _ k _
    change (g * k * g⁻¹ * k⁻¹).val.det = 1
    rw [dm, dm, dm, mul_right_comm _ k.val.det, di, one_mul, di]
  apply eq_bot_iff.mpr
  rw [← h, Subgroup.closure_le]
  exact fun g hg => (obstruction hg.2 (le hg.1)).elim

variable {G : Subgroup (U ℂ n)} {u v w : C n}

def Good (G : Subgroup (U ℂ n)) (v : C n) :=
  ∀ (a : ℂ) (h : Valid v a), R v a h ∈ G

lemma Good.smul (hv : Good G v) (c : ℂ) : Good G (c • v) := by
  intro b h
  have hc : Valid v (b * c * star c) := by
    unfold Valid at *
    rw [df, de] at h
    simp only [star_mul, star_star]
    linear_combination c * star c * h
  rw [show R _ _ h = R _ _ hc from Subtype.ext (scaleM _ _ _ _ rfl).symm]
  exact hv _ _

lemma Good.act (hv : Good G v) {g : U ℂ n} (hg : g ∈ G) :
    Good G (g.val *ᵥ v) := by
  intro b h
  have hb : Valid v b := by unfold Valid at *; rwa [dU] at h
  have e : R _ _ h * g = g * R _ _ hb := by
    apply ue
    intro x
    rw [um, um, rv, rv, dU, mulVec_add, mulVec_smul]
  rw [eq_mul_inv_of_mul_eq e]
  exact G.mul_mem (G.mul_mem hg (hv _ _)) (G.inv_mem hg)

lemma Good.phase (hu : Good G u) (hu0 : u ≠ 0) (hz : D u v = 0)
    {a b : ℂ} (ha : Good G (v + a • u)) (he : ‖a‖ = ‖b‖) :
    Good G (v + b • u) := by
  by_cases ea : a = 0
  · have eb : b = 0 := norm_eq_zero.mp (he.symm.trans (by simp [ea]))
    rwa [eb, ← ea]
  let c := b / a
  have hc : star c * c = 1 := normPhase.mp (by unfold c; rw [norm_div, ← he,
    div_self (norm_ne_zero_iff.mpr ea)])
  have hD := dne hu0
  have hh : Valid u ((c-1) / D u u) := by
    unfold Valid
    rw [star_div₀, star_sub, star_one, ds]
    field_simp
    linear_combination hc
  have H := ha.act (hu _ hh)
  rw [rv, da, de, hz, zero_add, add_assoc, ← add_smul,
    show a + (c - 1) / D u u * (a * D u u) = b by unfold c; field_simp; ring] at H
  exact H

lemma Good.of_mem {S : Set (C n)} (hv : v ∈ S) (hn : N v = 1) :
    Good (reflLieSubgroup S) v := by
  intro a h
  apply Subgroup.subset_closure
  refine ⟨v,hv,hn,1+a,normPhase.mpr ?_,?_⟩
  · unfold Valid at h
    rw [unitD.mp hn] at h
    rw [star_add, star_one]
    linear_combination h
  · rw [gM, add_sub_cancel_left]; rfl

lemma circle (r : ℝ) (b : ℂ) (hr : |r| ≤ ‖b‖) :
    ∃ q : ℂ, ‖q‖ = ‖b‖ ∧ q + star q = ↑(2*r) := by
  let t := Real.sqrt (‖b‖^2 - r^2)
  have ht : t^2 = ‖b‖^2 - r^2 := Real.sq_sqrt (by nlinarith [sq_abs r, abs_nonneg r])
  refine ⟨⟨r,t⟩, ?_, ?_⟩
  · have e : ‖(⟨r,t⟩ : ℂ)‖^2 = ‖b‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change r*r + t*t = _
      nlinarith
    nlinarith [norm_nonneg b, norm_nonneg (⟨r,t⟩ : ℂ)]
  · apply Complex.ext <;> simp
    ring

lemma chart (hu : Good G u) (hu0 : u ≠ 0) (hz : D u v = 0)
    {s : ℝ} (hs : 0 < s) (ev : D v v = (s : ℂ)^2 * D u u)
    {a : ℝ} (ha : 0 < a) (H : Good G (v + (a : ℂ) • u))
    (b : ℂ) (hb : |(a^2 - s^2) / (2*a)| ≤ ‖b‖) :
    Good G (v + b • u) := by
  obtain ⟨q,hq,eq⟩ := circle _ b hb
  have ee : (q + star q) * (a : ℂ) = (a : ℂ)^2 - (s : ℂ)^2 := by
    rw [eq]
    exact_mod_cast (show 2 * ((a^2 - s^2) / (2*a)) * a = a^2 - s^2 by field_simp)
  have ne : q - (a : ℂ) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, Complex.star_def, Complex.conj_ofReal] at ee
    have e : (a+a)*a = a^2-s^2 := by exact_mod_cast ee
    nlinarith
  have hz' : D v u = 0 := by rw [← ds, hz, star_zero]
  let w := v + (a : ℂ) • u
  have ew : D w u = a * D u u := by unfold w; rw [db, df, hz', zero_add, Complex.star_def, Complex.conj_ofReal]
  have en : D w u ≠ 0 := by rw [ew]; exact mul_ne_zero (by exact_mod_cast ha.ne') (dne hu0)
  have evv : Valid w ((q - a) * D w u)⁻¹ := by
    apply validInv _ (mul_ne_zero ne en)
    rw [ew, star_mul, star_mul, ds, star_sub, Complex.star_def, Complex.conj_ofReal]
    have ww : D w w = (s : ℂ)^2 * D u u + a * (a * D u u) := by
      simp only [w,da,db,de,df,hz,hz',ev, Complex.star_def, Complex.conj_ofReal, mul_zero, add_zero, zero_add]
    rw [ww]
    rw [Complex.star_def] at ee
    linear_combination D u u * ee
  have hh := (hu.act (H _ evv)).smul (q-a)
  rw [rv, smul_add, smul_smul, show (q - a) * (((q-a) * D w u)⁻¹ * D w u) = 1 by
    field_simp, one_smul] at hh
  have e : (q-a) • u + w = v + q • u := by
    unfold w
    rw [sub_smul]
    abel
  rw [e] at hh
  exact hu.phase hu0 hz hh hq

lemma allChart (hu : Good G u) (hu0 : u ≠ 0) (hz : D u v = 0)
    {c : ℂ} (hc : c ≠ 0) (H : Good G (v + c • u)) (b : ℂ) :
    Good G (v + b • u) := by
  by_cases hv : v = 0
  · rw [hv, zero_add]
    exact hu.smul _
  let s := Real.sqrt (N v / N u)
  have hn := np hu0
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (np hv) hn)
  have ev : D v v = (s : ℂ)^2 * D u u := by
    rw [dn, dn]
    change (N v : ℂ) = (s : ℂ)^2 * ↑(N u)
    exact_mod_cast (show N v = s^2 * N u by
      rw [show s^2 = N v / N u from Real.sq_sqrt (div_pos (np hv) hn).le,
        div_mul_cancel₀ _ hn.ne'])
  have ht := hu.phase hu0 hz (b := (‖c‖ : ℂ)) H (by simp)
  have big := chart hu hu0 hz hs ev (norm_pos_iff.mpr hc) ht
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (|(‖c‖^2 - s^2) / (2*‖c‖)| / s) (show (1 : ℝ) < 2 by norm_num)
  have down (m : ℕ) : Good G (v + ((2^m * s : ℝ) : ℂ) • u) →
      Good G (v + (s : ℂ) • u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      apply ih
      apply chart hu hu0 hz hs ev (by positivity) hm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < (2:ℝ)^m * s by positivity), pow_succ (2:ℝ) m]
      have hms : s ≤ 2^m * s := le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
      rw [abs_of_nonneg (div_nonneg (show 0 ≤ ((2:ℝ)^m * 2 * s)^2 - s^2 by nlinarith) (show 0 ≤ 2*(2^m*2*s) by positivity)), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg s]
  have htop : Good G (v + ((2^k * s : ℝ) : ℂ) • u) := by
    apply big
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < (2:ℝ)^k * s by positivity)]
    exact ((div_lt_iff₀ hs).mp hk).le
  exact chart hu hu0 hz hs ev hs (down k htop) b (by simp)

lemma Good.add (hu : Good G u) (hv : Good G v) (hne : D u v ≠ 0) : Good G (u + v) := by
  have hu0 : u ≠ 0 := by intro e; simp [e] at hne
  let c := D u v / D u u
  have hz : D u (v - c • u) = 0 := by unfold c; rw [dc, de, div_mul_cancel₀ _ (dne hu0), sub_self]
  have h := allChart hu hu0 hz (div_ne_zero hne (dne hu0))
    (by rw [sub_add_cancel]; exact hv) (1+c)
  rw [add_smul, one_smul, show v - c • u + (u + c • u) = u + v by abel] at h
  exact h

abbrev Space (n : ℕ) := Submodule ℂ (C n)
variable {T V W : Space n}

def Full (G : Subgroup (U ℂ n)) (T V : Space n) :=
  V ≤ T ∧ ∀ x ∈ V, Good G x

lemma extend (hV : Maximal (Full G T) V) (hu : u ∈ V)
    (hv : v ∈ T) (gv : Good G v) (hne : D u v ≠ 0) : v ∈ V := by
  suffices hh : Full G T (V ⊔ Submodule.span ℂ {v}) from
    hV.2 hh le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  refine ⟨sup_le hV.1.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr hv), ?_⟩
  intro z hz
  obtain ⟨y,hy,t,ht,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
  by_cases hc : c = 0
  · simpa [hc] using hV.1.2 y hy
  have hn : D u (c • v) ≠ 0 := by rw [de]; exact mul_ne_zero hc hne
  have gt := gv.smul c
  have gu := hV.1.2 u hu
  by_cases he : D y (c • v) = 0
  · by_cases e : D (y-u) (u+c • v) = 0
    · have h : D (y+u) ((-1 : ℂ) • u + c • v) ≠ 0 := by
        intro e'
        rw [db, da, da, de _ _ (-1 : ℂ), de _ _ (-1 : ℂ)] at e'
        rw [dd, da, da] at e
        apply dne (x := u) (by intro eq; simp [eq] at hne)
        linear_combination -e / 2 - e' / 2 + he
      have hh := (hV.1.2 _ (V.add_mem hy hu)).add
        ((gu.smul (-1)).add gt (by rw [df]; simpa using hn)) h
      rw [neg_one_smul, ← add_assoc, add_neg_cancel_right] at hh
      exact hh
    · have hh := (hV.1.2 _ (V.sub_mem hy hu)).add (gu.add gt hn) e
      rwa [← add_assoc, sub_add_cancel] at hh
  · exact (hV.1.2 _ hy).add gt he

lemma separate (hV : Maximal (Full G T) V) (hW : Maximal (Full G T) W)
    (hd : V ≠ W) (hu : u ∈ V) (hv : v ∈ W) : D u v = 0 := by
  by_contra hn
  have inc : W ≤ V := by
    intro w hw
    by_cases hz : D u w = 0
    · have h := extend hV hu (hW.1.1 (W.add_mem hw hv)) (hW.1.2 _ (W.add_mem hw hv))
        (by rwa [da, hz, zero_add])
      exact (add_sub_cancel_right w v) ▸ V.sub_mem h (extend hV hu (hW.1.1 hv) (hW.1.2 _ hv) hn)
    · exact extend hV hu (hW.1.1 hw) (hW.1.2 _ hw) hz
  exact hd (le_antisymm (hW.2 hV.1 inc) inc)

lemma blockOf (h : Good G v) (hv : v ∈ T) :
    ∃ V, v ∈ V ∧ Maximal (Full G T) V := by
  have hs : Full G T (Submodule.span ℂ {v}) := by
    refine ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr hv, ?_⟩
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact h.smul c
  obtain ⟨V,hV,m⟩ := exists_maximal_ge_of_wellFoundedGT _ _ hs
  exact ⟨V,hV (Submodule.subset_span (by simp)),m⟩

def perp (v : C n) : Space n :=
  LinearMap.ker ({ toFun := D v, map_add' := da v, map_smul' := fun c y => de v y c } :
    C n →ₗ[ℂ] ℂ)

lemma mp' : w ∈ perp v ↔ D v w = 0 := Iff.rfl

variable {S : Set (C n)}

lemma blocks (hs : ∀ v ∈ S, N v = 1) :
    ∃ (r : ℕ) (B : Fin r → Space n),
      (∀ j, B j ≠ ⊥) ∧
      (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, D x y = 0) ∧
      (∀ v ∈ S, ∃ j, v ∈ B j) ∧
      Submodule.span ℂ S = ⨆ j, B j ∧
      (∀ j, Full (reflLieSubgroup S) (Submodule.span ℂ S) (B j)) := by
  classical
  let T := Submodule.span ℂ S
  let I := {V : Space n // V ≠ ⊥ ∧ Maximal (Full (reflLieSubgroup S) T) V}
  have sub : T ≤ ⨆ i : I, i.val := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨V,hV,m⟩ := blockOf (Good.of_mem hv (hs v hv))
      (show v ∈ T from Submodule.subset_span hv)
    have ne : V ≠ ⊥ := by
      intro e
      have hn := unitD.mp (hs v hv)
      rw [e, Submodule.mem_bot] at hV
      simp [hV] at hn
    exact (le_iSup (fun i : I => i.val) ⟨V,ne,m⟩) hV
  obtain ⟨s,h⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact T).mp (IsNoetherian.noetherian T)) _ sub
  let e := s.equivFin.symm
  let B (i : Fin s.card) := (e i).val.val
  have full (i) : Full (reflLieSubgroup S) T (B i) := (e i).val.property.2.1
  have eq : T = ⨆ i, B i := by
    apply le_antisymm (h.trans _) (iSup_le fun i => (full i).1)
    refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact le_iSup_of_le j (by unfold B; rw [hj])
  refine ⟨s.card, B, fun i => (e i).val.property.1, ?_, ?_, eq, full⟩
  · intro i j hij x hx y hy
    exact separate (e i).val.property.2 (e j).val.property.2
      (fun he => hij (e.injective (Subtype.ext (Subtype.ext he)))) hx hy
  · intro v hv
    obtain ⟨V,hV,m⟩ := blockOf (Good.of_mem hv (hs v hv))
      (show v ∈ T from Submodule.subset_span hv)
    by_contra! hn
    have le : T ≤ perp v := by
      rw [eq]
      refine iSup_le fun i y hy => mp'.mpr (separate m (e i).val.property.2 ?_ hV hy)
      intro he
      exact hn i (by unfold B; rwa [← he])
    have hh := mp'.mp (le (Submodule.subset_span hv))
    rw [unitD.mp (hs v hv)] at hh
    exact one_ne_zero hh

variable {r : ℕ} {B : Fin r → Space n}

def Pres (S : Set (C n)) (B : Fin r → Space n) (g : U ℂ n) :=
  (∀ j, ∀ x ∈ B j, g.val *ᵥ x ∈ B j) ∧
  ∀ y, (∀ v ∈ S, D v y = 0) → g.val *ᵥ y = y

lemma Pres.mul {g k : U ℂ n} (hg : Pres S B g) (hk : Pres S B k) : Pres S B (g*k) := by
  constructor
  · intro j x hx
    rw [um]
    exact hg.1 _ _ (hk.1 _ _ hx)
  · intro y hy
    rw [um, hk.2 y hy, hg.2 y hy]

lemma presM (orth : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, D x y = 0)
    {i} (hv : v ∈ B i) (ht : v ∈ Submodule.span ℂ S)
    {g : U ℂ n} {a : ℂ} (e : g.val = M v a) : Pres S B g := by
  constructor
  · intro j x hx
    rw [e, mv]
    by_cases h : i = j
    · subst j
      exact (B i).add_mem hx ((B i).smul_mem _ hv)
    · simp [orth i j h v hv x hx,hx]
  · intro y hy
    have le : Submodule.span ℂ S ≤ perp y := by
      apply Submodule.span_le.mpr
      intro z hz
      exact mp'.mpr (by rw [← ds, hy z hz, star_zero])
    have he : D v y = 0 := by rw [← ds, mp'.mp (le ht), star_zero]
    rw [e, mv, he, mul_zero, zero_smul, add_zero]

lemma presInv {g : U ℂ n} {a : ℂ} (e : g.val = M v a) :
    (g⁻¹).val = M v (star a) := by
  change star g.val = _
  rw [e, ms]

lemma forward (orth : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, D x y = 0)
    (cover : ∀ v ∈ S, ∃ j, v ∈ B j) {g : U ℂ n} (hg : g ∈ reflLieSubgroup S) :
    Pres S B g := by
  unfold reflLieSubgroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨fun _ _ h => by rwa [uo], fun _ _ => uo _⟩
  | mul_left x hx y _ ih =>
    obtain ⟨v,hv,_,b,_,he⟩ := hx
    obtain ⟨j,hj⟩ := cover v hv
    exact (presM orth hj (Submodule.subset_span hv) (he.trans (gM _ _))).mul ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨v,hv,_,b,_,he⟩ := hx
    obtain ⟨j,hj⟩ := cover v hv
    exact (presM orth hj (Submodule.subset_span hv) (presInv (he.trans (gM _ _)))).mul ih

lemma back (orth : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, D x y = 0)
    (cover : ∀ v ∈ S, ∃ j, v ∈ B j)
    (full : ∀ j, Full (reflLieSubgroup S) (Submodule.span ℂ S) (B j))
    (g : U ℂ n) (hg : Pres S B g) : g ∈ reflLieSubgroup S := by
  by_cases he : g = 1
  · rw [he]; exact Subgroup.one_mem _
  have hm : ∃ v ∈ S, g.val *ᵥ v ≠ v := by
    by_contra! fix
    obtain ⟨x,hx⟩ := moved he
    let y := g.val *ᵥ x - x
    have hy : g.val *ᵥ y = y := by
      apply hg.2
      intro v hv
      unfold y
      rw [dc, sub_eq_zero]
      simpa only [fix v hv] using dU v x g
    apply dne (sub_ne_zero.mpr hx)
    change D y (g.val *ᵥ x - x) = 0
    rw [dc, sub_eq_zero]
    simpa only [hy] using dU y x g
  obtain ⟨x,hx,m⟩ := hm
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨a,h,_,lt⟩ := step x g m
  have hv := (B i).sub_mem (hg.1 i x hi) hi
  have hr := (full i).2 _ hv a h
  have hp : Pres S B (R _ _ h)⁻¹ :=
    presM orth hv ((full i).1 hv) (presInv (g := R _ _ h) (a := a) rfl)
  have ih := back orth cover full _ (hp.mul hg)
  simpa only [mul_inv_cancel_left] using (reflLieSubgroup S).mul_mem hr ih
termination_by n - Module.finrank ℂ (F g)
decreasing_by
  have := bound ((R _ _ h)⁻¹ * g)
  omega

lemma irreducible (hs : ∀ v ∈ S, N v = 1) (sp : Submodule.span ℂ S = ⊤)
    (conn : ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty →
      ∃ u ∈ A, ∃ v ∈ S \ A, D u v ≠ 0) : reflLieSubgroup S = ⊤ := by
  apply top_unique
  intro g _
  by_cases hg : g = 1
  · rw [hg]; exact Subgroup.one_mem _
  obtain ⟨x,hx⟩ := moved hg
  have ne : S.Nonempty := by
    by_contra h
    have hm : x ∈ Submodule.span ℂ S := by rw [sp]; trivial
    rw [Set.not_nonempty_iff_eq_empty.mp h, Submodule.span_empty, Submodule.mem_bot] at hm
    simp [hm] at hx
  obtain ⟨w,hw⟩ := ne
  obtain ⟨V,hV,m⟩ := blockOf (Good.of_mem hw (hs w hw))
    (show w ∈ Submodule.span ℂ S from Submodule.subset_span hw)
  have le : Submodule.span ℂ S ≤ V := by
    apply Submodule.span_le.mpr
    intro v hv
    by_contra hn
    obtain ⟨u,hu,z,hz,e⟩ := conn (S ∩ V) Set.inter_subset_left ⟨w,hw,hV⟩
      ⟨v,hv,fun h => hn h.2⟩
    exact hz.2 ⟨hz.1,extend m hu.2 (Submodule.subset_span hz.1)
      (Good.of_mem hz.1 (hs z hz.1)) e⟩
  rw [sp] at le
  obtain ⟨l,_,hl,el⟩ := generate (fun r => r ∈ reflLieSubgroup S)
    (fun v a h _ _ => m.1.2 v (le (Submodule.mem_top)) a h) g
  rw [← el]
  exact Subgroup.list_prod_mem _ hl

end
end Helpers

open Helpers OMA.S_mo_130537

theorem OMA.solution : type_of% @OMA.S_mo_130537.main := by
  refine ⟨fun n g => ⟨charG g, obstruction, charT g, detTwo⟩,
    fun n G => perfect G, ?_, ?_, ?_, ?_⟩
  · intro n g
    obtain ⟨l,h,p,e⟩ := generate IsGenReflection complexP g
    exact ⟨l, (Nat.le_add_right _ _).trans h, p, e⟩
  · intro n g
    obtain ⟨l,h,p,e⟩ := generate IsRealReflection realP g
    exact ⟨l, (Nat.le_add_right _ _).trans h, p, e⟩
  · intro n S hs sp conn
    exact irreducible hs sp conn
  · intro n S hs
    obtain ⟨r,B,ne,orth,cover,eq,full⟩ := blocks (S := S) hs
    exact ⟨r,B,ne,orth,cover,eq,fun g =>
      ⟨forward orth cover, back orth cover full g⟩⟩
