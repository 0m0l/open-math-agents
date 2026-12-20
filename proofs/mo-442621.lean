import OMAStatements.S_mo_442621
import Mathlib

open Matrix OMA.S_mo_442621
namespace Flag
abbrev V := Fin 5 → ℝ
abbrev M := Matrix (Fin 5) (Fin 5) ℝ
abbrev B := qMatR.toBilin'

lemma bs (x y : V) : B x y = B y x := by
  simp [B, toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, qMatR, Matrix.map, qMat]
  ring

set_option maxHeartbeats 3000000 in
lemma qdet : qMatR.det ≠ 0 := by
  have h : qMatR * qMatR = diagonal (![1,4,4,36,1] : V) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_succ, qMatR, Matrix.map, qMat] <;> norm_num
  have d := congrArg Matrix.det h
  rw [det_mul, det_diagonal, Fin.prod_univ_succ] at d
  norm_num [Fin.prod_univ_succ] at d
  intro h0
  simp [h0] at d

lemma motion (e z : V) (he : B e e = 0) (hz : B e z = 0) :
    ∃ g : M, gᵀ * qMatR * g = qMatR ∧ g.det = 1 ∧
      ∀ x : V, g *ᵥ x - x =
        (2 * B e x) • z - (2 * B z x + 2 * B z z * B e x) • e := by
  let f : V →ₗ[ℝ] V :=
    { toFun := fun x => x + B e x • z - (B z x + B z z / 2 * B e x) • e
      map_add' := by intros; simp only [map_add]; module
      map_smul' := by intros; simp only [map_smul, RingHom.id_apply, smul_eq_mul]; module }
  have hf (x : V) : f x = x + B e x • z - (B z x + B z z / 2 * B e x) • e := rfl
  let A := LinearMap.toMatrix' f
  have ha (x : V) : A *ᵥ x = f x := LinearMap.toMatrix'_mulVec _ _
  have hi : Aᵀ * qMatR * A = qMatR := by
    apply Matrix.toBilin'.injective
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [toBilin'_apply', toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, ha, ha, ← toBilin'_apply', ← toBilin'_apply']
    change B (f x) (f y) = B x y
    simp only [hf, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, bs x z, bs x e, bs z e, he, hz]
    ring
  have hd := congrArg Matrix.det hi
  rw [det_mul, det_mul, det_transpose] at hd
  refine ⟨A * A, ?_, ?_, fun x => ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc _ A A,
      ← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ Aᵀ, Matrix.mul_assoc Aᵀ, hi, hi]
  · rw [det_mul]
    apply mul_right_cancel₀ qdet
    linear_combination hd
  · rw [← mulVec_mulVec, ha, ha]
    simp only [hf, map_add, map_sub, map_smul, smul_eq_mul, bs z e, he, hz]
    module

lemma recover (S D : Submodule ℝ V) (e x : V) (he : e ∈ S) (hn : e ∉ D)
    (hd : D ≤ S) (hs : Module.finrank ℝ S ≤ 2)
    (h : ∀ z ∈ B.orthogonal S,
      (2 * B e x) • z - (2 * B z x + 2 * B z z * B e x) • e ∈ D) : x ∈ S := by
  have hr : B.IsRefl := by intro a b hab; rw [bs]; exact hab
  have hx : B e x = 0 := by
    by_contra hnz
    have le : B.orthogonal S ≤ S := by
      intro z hz
      apply (S.smul_mem_iff (show 2 * B e x ≠ 0 from mul_ne_zero two_ne_zero hnz)).mp
      simpa using S.add_mem (hd (h z hz)) (S.smul_mem (2 * B z x + 2 * B z z * B e x) he)
    have t := Submodule.finrank_mono le
    have d := LinearMap.BilinForm.finrank_add_finrank_orthogonal hr S
    rw [show Module.finrank ℝ V = 5 by simp [V]] at d
    linarith
  have nd : B.Nondegenerate := (nondegenerate_of_det_ne_zero qdet).toBilin'
  rw [← LinearMap.BilinForm.orthogonal_orthogonal nd hr S,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro z hz
  have t := h z hz
  simp only [hx, mul_zero, zero_smul, add_zero, zero_sub, Submodule.neg_mem_iff] at t
  by_contra hne
  exact hn ((D.smul_mem_iff (mul_ne_zero two_ne_zero hne)).mp t)

lemma realFlag (u v : V) (li : LinearIndependent ℝ ![u,v])
    (iso : ∀ a b : ℝ, (a • u + b • v) ⬝ᵥ qMatR *ᵥ (a • u + b • v) = 0) :
    (∀ x : V, (∀ g ∈ minParabolicUnip u v, g *ᵥ x = x) ↔ ∃ c : ℝ, x = c • u) ∧
    (∀ x : V, (∀ g ∈ minParabolicUnip u v, ∃ c : ℝ, g *ᵥ x - x = c • u) ↔
      ∃ a b : ℝ, x = a • u + b • v) := by
  simp only [← toBilin'_apply'] at iso
  have hu : B u u = 0 := by simpa using iso 1 0
  have hv : B v v = 0 := by simpa using iso 0 1
  have huv : B u v = 0 := by
    have t : B (u + v) (u + v) = 0 := by simpa using iso 1 1
    simp only [map_add, LinearMap.add_apply, hu, hv, bs v u] at t
    linarith
  have hvu := (bs v u).trans huv
  let L := Submodule.span ℝ ({u} : Set V)
  let W := Submodule.span ℝ ({u,v} : Set V)
  have ul : u ∈ L := Submodule.subset_span (by simp)
  have uw : u ∈ W := Submodule.subset_span (by simp)
  have vw : v ∈ W := Submodule.subset_span (by simp)
  have vl : v ∉ L := by
    rintro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have h0 := li.ne_zero 1
    change v ≠ 0 at h0
    by_cases hc0 : c = 0
    · exact h0 (by simpa [hc0] using hc.symm)
    apply (linearIndependent_fin2.mp li).2 c⁻¹
    change c⁻¹ • v = u
    rw [← hc, inv_smul_smul₀ hc0]
  have dl : Module.finrank ℝ L ≤ 2 := by
    rw [show L = Submodule.span ℝ ({u} : Set V) from rfl, finrank_span_singleton
      (show u ≠ 0 from li.ne_zero 0)]
    decide
  have dw : Module.finrank ℝ W ≤ 2 := by
    classical
    apply le_trans (finrank_span_le_card ({u,v} : Set V))
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  unfold minParabolicUnip
  simp only [Set.mem_ofPred_eq, ← toBilin'_apply']
  constructor
  · intro x
    constructor
    · intro fixx
      suffices x ∈ L by
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp this
        exact ⟨c,hc.symm⟩
      apply recover L ⊥ u x ul (show u ≠ 0 from li.ne_zero 0) bot_le dl
      intro z hz
      have uz : B u z = 0 := hz u ul
      have zu := (bs z u).trans uz
      obtain ⟨g,hg,dg,gx⟩ := motion u z hu uz
      rw [← gx, Submodule.mem_bot, sub_eq_zero]
      apply fixx g
      refine ⟨hg,dg,sub_eq_zero.mp ?_,⟨-(2 * B z v), ?_⟩, ?_, ?_, ?_⟩
      · simp [gx,hu,zu]
      · simp [gx,huv]
      · intro w hw _
        exact ⟨-(2 * B z w),0,by simp [gx, show B u w = 0 from hw]⟩
      · intro w hw
        change B u w = 0 at hw
        simp [gx,hw,hu,hvu]
      · intro w
        rw [gx,map_sub,map_smul,map_smul]
        simp [B] at hu uz
        simp [hu,uz]
    · rintro ⟨c,rfl⟩ g hg
      rw [mulVec_smul,hg.2.2.1]
  · intro x
    constructor
    · intro fixx
      suffices x ∈ W by
        obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp this
        exact ⟨a,b,h.symm⟩
      apply recover W L v x vw vl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr uw)) dw
      intro z hz
      have uz : B u z = 0 := hz u uw
      have vz : B v z = 0 := hz v vw
      have zu := (bs z u).trans uz
      have zv := (bs z v).trans vz
      obtain ⟨g,hg,dg,gx⟩ := motion v z hv vz
      rw [← gx]
      suffices ∃ c : ℝ, g *ᵥ x - x = c • u by
        obtain ⟨c,hc⟩ := this
        rw [hc]
        exact L.smul_mem _ ul
      apply fixx g
      refine ⟨hg,dg,sub_eq_zero.mp ?_,⟨0, ?_⟩, ?_, ?_, ?_⟩
      · simp [gx,hvu,zu]
      · simp [gx,hv,zv]
      · intro w _ hw
        exact ⟨0,-(2 * B z w),by simp [gx, show B v w = 0 from hw]⟩
      · intro w _
        simp [gx, map_sub, map_smul, uz, huv, vz, hv]
      · intro w
        simp [gx, map_sub, map_smul, uz, huv]
    · rintro ⟨a,b,rfl⟩ g hg
      obtain ⟨c,hc⟩ := hg.2.2.2.1
      refine ⟨b*c, ?_⟩
      rw [mulVec_add,mulVec_smul,mulVec_smul,hg.2.2.1,sub_eq_iff_eq_add.mp hc]
      module

lemma descent (a b c : ℤ) (h : a^2 + b^2 = 3*c^2) : c = 0 := by
  by_cases hc : c = 0
  · exact hc
  have test : ∀ x y z : ZMod 4, x^2 + y^2 = 3*z^2 →
      2*x = 0 ∧ 2*y = 0 ∧ 2*z = 0 := by decide
  have hh := test a b c (by simpa using congrArg (fun n : ℤ => (n : ZMod 4)) h)
  have even (x : ℤ) (hx : 2 * (x : ZMod 4) = 0) : 2 ∣ x := by
    have d : (4 : ℤ) ∣ 2*x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hx)
    omega
  obtain ⟨i,rfl⟩ := even a hh.1
  obtain ⟨j,rfl⟩ := even b hh.2.1
  obtain ⟨k,rfl⟩ := even c hh.2.2
  have hk := descent i j k (by linarith)
  rw [hk,mul_zero]
termination_by c.natAbs
decreasing_by omega

lemma anis (x y z : ℚ) (h : x^2 + y^2 = 3*z^2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices z = 0 by
    subst z
    exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x], rfl⟩
  by_contra hz
  let a := x/z
  let b := y/z
  have eq : a^2 + b^2 = 3 := by
    dsimp [a,b]
    field_simp
    linarith
  rw [← Rat.num_div_den a, ← Rat.num_div_den b] at eq
  have ha := a.den_ne_zero
  have hb := b.den_ne_zero
  field_simp at eq
  have e : ((a.num : ℚ)*b.den)^2 + ((b.num : ℚ)*a.den)^2 = 3*((a.den : ℚ)*b.den)^2 := by
    linear_combination eq
  have d := descent (a.num*b.den) (b.num*a.den) (a.den*b.den) (by exact_mod_cast e)
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr ha) (Int.natCast_ne_zero.mpr hb)) d

def form {K : Type} [Field K] (x : Fin 5 → K) :=
  x 0 * x 4 + x 1 ^ 2 + x 2 ^ 2 - 3 * x 3 ^ 2

lemma plane {K : Type} [Field K] (u v : Fin 5 → K) (li : LinearIndependent K ![u,v])
    (iso : ∀ a b : K, form (a • u + b • v) = 0)
    (triv : ∀ a b : K, (a • u + b • v) 4 = 0 →
      ∀ i : Fin 5, i ≠ 0 → (a • u + b • v) i = 0) : False := by
  have key (a b : K) (hn : a • u + b • v ≠ 0) (hz : (a • u + b • v) 4 = 0) :
      v 4 = 0 ∧ a • u + b • v = (a • u + b • v) 0 • (![1,0,0,0,0] : Fin 5 → K) := by
    let w := a • u + b • v
    have hw : w = w 0 • (![1,0,0,0,0] : Fin 5 → K) := by
      funext i
      by_cases hi : i = 0
      · simp [hi]
      rw [show w i = 0 from triv a b hz i hi]
      fin_cases i <;> simp_all only [Fin.zero_eta, ne_eq, not_true_eq_false] <;> simp
    refine ⟨?_,hw⟩
    have h0 : w 0 ≠ 0 := by
      intro t
      apply hn
      change w = 0
      simpa [t] using hw
    have sum : form (w + v) = 0 := by simpa [w,add_smul,add_assoc] using iso a (b+1)
    have vv : form v = 0 := by simpa using iso 0 1
    rw [hw] at sum
    simp [form] at sum vv
    apply (mul_eq_zero.mp (show w 0 * v 4 = 0 by linear_combination sum - vv)).resolve_left h0
  have v0 : v ≠ 0 := li.ne_zero 1
  have u0 : u ≠ 0 := li.ne_zero 0
  have v4 : v 4 = 0 := by
    by_contra hv
    apply hv
    apply (key 1 (-(u 4 / v 4)) ?_ ?_).1
    · simp only [one_smul, neg_smul]
      intro h
      exact (linearIndependent_fin2.mp li).2 (u 4 / v 4) (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm
    · simp [div_mul_cancel₀ _ hv]
  have ve : v = v 0 • (![1,0,0,0,0] : Fin 5 → K) := by
    simpa using (key 0 1 (by simpa) (by simpa)).2
  have vn : v 0 ≠ 0 := fun h => v0 (by simpa [h] using ve)
  have uv := iso 1 1
  have uu : form u = 0 := by simpa using iso 1 0
  rw [ve] at uv
  simp [form] at uv uu
  have u4 := (mul_eq_zero.mp (show v 0 * u 4 = 0 by linear_combination uv - uu)).resolve_left vn
  have ue : u = u 0 • (![1,0,0,0,0] : Fin 5 → K) := by
    simpa using (key 1 0 (by simpa) (by simpa)).2
  apply (linearIndependent_fin2.mp li).2 (u 0 / v 0)
  change (u 0 / v 0) • v = u
  exact (congrArg ((u 0 / v 0) • ·) ve).trans (by rw [smul_smul,div_mul_cancel₀ _ vn]; exact ue.symm)

lemma ratForm (x : Fin 5 → ℚ) (hx : x ⬝ᵥ qMatQ *ᵥ x = 0) : form x = 0 := by
  simp [dotProduct, mulVec, qMatQ, Matrix.map, qMat, Fin.sum_univ_succ] at hx
  unfold form
  linear_combination hx / 2

lemma realForm (x : V) (hx : x ⬝ᵥ qMatR *ᵥ x = 0) : form x = 0 := by
  simp [dotProduct, mulVec, qMatR, Matrix.map, qMat, Fin.sum_univ_succ] at hx
  unfold form
  linear_combination hx / 2

lemma vanish (x : Fin 5 → ℚ) (hx : form x = 0) (h4 : x 4 = 0) :
    ∀ i : Fin 5, i ≠ 0 → x i = 0 := by
  unfold form at hx
  rw [h4,mul_zero,zero_add] at hx
  obtain ⟨h1,h2,h3⟩ := anis _ _ _ (sub_eq_zero.mp hx)
  intro i hi
  fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact (hi rfl).elim

noncomputable def proj (f : ℝ →ₗ[ℚ] ℚ) (x : V) : V := fun i => f (x i)

def integral (g : M) := ∃ A : Matrix (Fin 5) (Fin 5) ℤ,
  Aᵀ * qMat * A = qMat ∧ A.det = 1 ∧ A.map (Int.castRingHom ℝ) = g

lemma commute (f : ℝ →ₗ[ℚ] ℚ) (x : V) (g : M) (hg : integral g) :
    g *ᵥ proj f x - proj f x = proj f (g *ᵥ x - x) := by
  obtain ⟨A,_,_,rfl⟩ := hg
  have h (a : ℤ) (b : ℝ) : f (a*b) = a * f b := by
    simpa only [Rat.smul_def, Rat.cast_intCast, smul_eq_mul] using f.map_smul (a : ℚ) b
  funext i
  simp [proj,mulVec,dotProduct,Matrix.map,map_sum,h]

lemma obstruction (u v : V) (li : LinearIndependent ℝ ![u,v])
    (iso : ∀ a b : ℝ, (a • u + b • v) ⬝ᵥ qMatR *ᵥ (a • u + b • v) = 0) :
    ¬ ((∀ x : V, (∀ g ∈ minParabolicUnip u v, integral g → g *ᵥ x = x) ↔
        ∃ c : ℝ, x = c • u) ∧
       (∀ x : V, (∀ g ∈ minParabolicUnip u v, integral g → ∃ c : ℝ, g *ᵥ x - x = c • u) ↔
        ∃ a b : ℝ, x = a • u + b • v)) := by
  rintro ⟨L,W⟩
  have q (a b : ℝ) := realForm _ (iso a b)
  apply plane u v li q
  intro a b h4 i hi
  let x := a • u + b • v
  change x 4 = 0 at h4
  change x i = 0
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have hp : ∃ c d : ℝ, proj f x = c • u + d • v := by
    apply (W _).mp
    intro g hg ig
    rw [commute f x g ig]
    apply (L _).mp
    intro k hk ik
    apply sub_eq_zero.mp
    rw [commute f _ k ik, (L _).mpr ((W x).mpr ⟨a,b,rfl⟩ g hg ig) k hk ik, sub_self]
    ext j
    simp [proj]
  obtain ⟨c,d,he⟩ := hp
  have hy : form (proj f x) = 0 := he.symm ▸ q c d
  let y : Fin 5 → ℚ := fun j => f (x j)
  have hq : form y = 0 := by
    simp only [form,proj] at hy
    unfold form y
    exact_mod_cast hy
  have t := vanish y hq (by simp [y,h4]) i hi
  exact one_ne_zero (hf.symm.trans t)

set_option maxHeartbeats 4000000 in
lemma splitForm : ∃ P : M, P.det ≠ 0 ∧ Pᵀ * qMatR * P = stdMat := by
  let t := Real.sqrt 3
  have ht : t^2 = 3 := Real.sq_sqrt (by norm_num)
  let P : M := ![![1,0,0,0,0], ![0,1,0,1/4,0], ![0,0,1,0,0],
    ![0,t/3,0,-t/12,0], ![0,0,0,0,1]]
  have h : Pᵀ * qMatR * P = stdMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply] <;> simp [Fin.sum_univ_succ, qMatR, Matrix.map, qMat, stdMat, P] <;>
      ring_nf <;> rw [ht] <;> norm_num
  refine ⟨P, ?_, h⟩
  have s : stdMat * stdMat = diagonal (![1,1,4,1,1] : V) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply] <;> simp [Fin.sum_univ_succ, stdMat] <;> norm_num
  have d := congrArg Matrix.det s
  rw [det_mul,det_diagonal,← h,det_mul,det_mul] at d
  intro hp
  norm_num [Fin.prod_univ_succ,hp] at d

set_option maxHeartbeats 4000000 in
lemma uqProps (a b c : ℝ) :
    (uQ a b c)ᵀ * qMatR * uQ a b c = qMatR ∧ (uQ a b c).det = 1 ∧
    (uQ a b c - 1)^3 = 0 := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply] <;> simp [Fin.sum_univ_succ, uQ, qMatR, Matrix.map, qMat] <;> ring
  · rw [det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ,uQ]
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [pow_succ, pow_zero, Matrix.mul_apply, Matrix.sub_apply] <;> simp [Fin.sum_univ_succ, uQ, Matrix.one_apply]

set_option maxHeartbeats 2000000 in
lemma uqAdd (a b c d e f : ℝ) :
    uQ a b c * uQ d e f = uQ (a+d) (b+e) (c+f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply] <;> simp [Fin.sum_univ_succ,uQ] <;> ring

set_option maxHeartbeats 2000000 in
lemma uqInt (a b c : ℝ) : integral (uQ a b c) ↔
    ∃ m n k : ℤ, a = m ∧ b = n ∧ c = k := by
  constructor
  · rintro ⟨A,_,_,h⟩
    refine ⟨A 1 4,A 2 4,A 3 4,?_,?_,?_⟩
    · exact congrArg (fun g : M => g 1 4) h.symm
    · exact congrArg (fun g : M => g 2 4) h.symm
    · exact congrArg (fun g : M => g 3 4) h.symm
  · rintro ⟨m,n,k,rfl,rfl,rfl⟩
    let A : Matrix (Fin 5) (Fin 5) ℤ :=
      ![![1,-2*m,-2*n,6*k,-m^2-n^2+3*k^2], ![0,1,0,0,m], ![0,0,1,0,n],
        ![0,0,0,1,k], ![0,0,0,0,1]]
    refine ⟨A,?_,?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply] <;> simp [Fin.sum_univ_succ,A,qMat] <;> ring
    · rw [det_of_isUpperTriangular]
      · simp [Fin.prod_univ_succ,A]
      · intro i j h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.map,A,uQ]

end Flag

open Flag

theorem OMA.solution : type_of% @OMA.S_mo_442621.main := by
  refine ⟨splitForm, ?_, ?_, uqProps, uqAdd, uqInt, ?_, realFlag, obstruction⟩
  · refine ⟨![1,0,0,0,0], ?_, ?_⟩
    · intro h
      have t := congrFun h 0
      simpa using t
    · simp [dotProduct, mulVec, qMatQ, Matrix.map, qMat, Fin.sum_univ_succ]
  · rintro ⟨u,v,li,h⟩
    exact plane u v li (fun a b => ratForm _ (h a b))
      (fun a b => vanish _ (ratForm _ (h a b)))
  · intro h
    have t := congrArg (fun g : M => g 1 4) h
    simp [uQ,Matrix.one_apply] at t
