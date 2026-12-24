import OMAStatements.S_mo_488467

-- Problem: mo-488467
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Matrix
open scoped Matrix ComplexConjugate
noncomputable section
namespace SpinCover

abbrev Two (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev SL (K : Type) [RCLike K] := Matrix.SpecialLinearGroup (Fin 2) K
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Zero ι] [RCLike K]

def e (i : ι) : ι → ℝ := Pi.single i 1
def B (x y : ι → ℝ) := 2 * x 0 * y 0 - x ⬝ᵥ y

structure Model (ι K : Type) [Fintype ι] [DecidableEq ι] [Zero ι] [RCLike K] where
  H : (ι → ℝ) →ₗ[ℝ] Two K
  inj : Function.Injective H
  herm : ∀ x, (H x).IsHermitian
  onto : ∀ A : Two K, A.IsHermitian → ∃ x, H x = A
  unit : H (e 0) = 1
  tr : ∀ x, H x 0 0 + H x 1 1 = 2 * (x 0 : K)
  det : ∀ x, (H x).det = (B x x : K)

theorem center (g : SL K) : g ∈ Subgroup.center (SL K) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, he⟩
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · left; apply Subtype.ext; simpa using he.symm
    · right; apply Subtype.ext; rw [← he, map_neg, map_one]; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by rw [map_neg, map_one]; rfl⟩

namespace Model
variable (m : Model ι K)

theorem existsMat (g : SL K) : ∃ M : Matrix ι ι ℝ, ∀ x,
    m.H (M *ᵥ x) = g.val * m.H x * g.valᴴ := by
  have hex (x : ι → ℝ) := m.onto (g.val * m.H x * g.valᴴ) (by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (m.herm x).eq,
      conjTranspose_conjTranspose, Matrix.mul_assoc])
  choose f hf using hex
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := f
    map_add' := fun x y => m.inj (by simp [hf, mul_add, add_mul])
    map_smul' := fun r x => m.inj (by simp [hf, Matrix.mul_smul, Matrix.smul_mul]) }
  refine ⟨LinearMap.toMatrix' L, fun x => ?_⟩
  rw [← toLin'_apply, toLin'_toMatrix']
  exact hf x

def rep : SL K →* Matrix ι ι ℝ where
  toFun g := (m.existsMat g).choose
  map_one' := by
    apply mulVec_injective
    funext x
    apply m.inj
    rw [(m.existsMat 1).choose_spec]
    simp
  map_mul' g h := by
    apply mulVec_injective
    funext x
    apply m.inj
    rw [(m.existsMat (g*h)).choose_spec, ← mulVec_mulVec,
      (m.existsMat g).choose_spec, (m.existsMat h).choose_spec]
    simp [Matrix.mul_assoc]

theorem act (g : SL K) (x : ι → ℝ) :
    m.H (m.rep g *ᵥ x) = g.val * m.H x * g.valᴴ := (m.existsMat g).choose_spec x

theorem preserves (g : SL K) (x : ι → ℝ) :
    B (m.rep g *ᵥ x) (m.rep g *ᵥ x) = B x x := by
  apply RCLike.ofReal_injective (K := K)
  rw [← m.det, m.act, det_mul, det_mul, det_conjTranspose, g.property, m.det]
  simp

theorem oriented (g : SL K) : (m.rep g).det = 1 := by
  let f := Matrix.detMonoidHom.comp m.rep
  have h : g ∈ commutator (SL K) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : K)) (by norm_num) (by norm_num)]
    trivial
  exact congrArg Units.val (show f.toHomUnits g = 1 from Abelianization.commutator_subset_ker f.toHomUnits h)

theorem future (g : SL K) : 0 < m.rep g 0 0 := by
  have ht := m.tr (m.rep g *ᵥ e 0)
  rw [m.act, m.unit, Matrix.mul_one] at ht
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    RCLike.star_def, RCLike.mul_conj, e, mulVec_single_one, col_apply] at ht
  have hr : ‖g.val 0 0‖ ^ 2 + ‖g.val 0 1‖ ^ 2 + (‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2)
      = 2 * m.rep g 0 0 := by
    apply RCLike.ofReal_injective (K := K)
    simpa [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_ofNat] using ht
  have hn : g.val 0 0 ≠ 0 ∨ g.val 0 1 ≠ 0 := by
    by_contra! h
    have hd := g.property
    rw [det_fin_two, h.1, h.2] at hd
    simp at hd
  rcases hn with h | h <;> nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h)]

theorem kernel (g : SL K) : m.rep g = 1 ↔ g ∈ Subgroup.center (SL K) := by
  constructor
  · intro hg
    have fixH (A : Two K) (ha : A.IsHermitian) : g.val * A * g.valᴴ = A := by
      obtain ⟨x, rfl⟩ := m.onto A ha
      rw [← m.act, hg, one_mulVec]
    have hu : g.val * g.valᴴ = 1 := by simpa using fixH 1 (by simp)
    have hc (A : Two K) (ha : A.IsHermitian) : g.val * A = A * g.val := by
      calc
        _ = g.val * A * g.valᴴ * g.val := by
          rw [Matrix.mul_assoc _ g.valᴴ, mul_eq_one_comm.mp hu, Matrix.mul_one]
        _ = _ := by rw [fixH A ha]
    have hp := hc !![1,0;0,0] (by
      rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hs := hc !![0,1;1,0] (by
      rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    have h01 := congrArg (fun A : Two K => A 0 1) hp
    have h10 := congrArg (fun A : Two K => A 1 0) hp
    have h00 := congrArg (fun A : Two K => A 0 1) hs
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00
    rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
    refine ⟨g.val 1 1, ?_, ?_⟩
    · have hd := g.property
      rw [det_fin_two, h00] at hd
      simpa [h10, sq] using hd
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, eq_comm]
  · rw [center]
    rintro (rfl | rfl)
    · exact map_one _
    · apply mulVec_injective
      funext x
      apply m.inj
      rw [m.act]
      simp

end Model

theorem B_sym (x y : ι → ℝ) : B x y = B y x := by
  unfold B
  rw [dotProduct_comm]
  ring

theorem B_add (x y z : ι → ℝ) : B (x+y) z = B x z + B y z := by
  simp only [B, Pi.add_apply, add_dotProduct]; ring

theorem B_sub (x y z : ι → ℝ) : B (x-y) z = B x z - B y z := by
  simp only [B, Pi.sub_apply, sub_dotProduct]; ring

theorem B_sum (x y : ι → ℝ) : B (x+y) (x+y) = B x x + 2*B x y + B y y := by
  rw [B_add, B_sym x, B_sym y (x+y), B_add, B_add, B_sym y x]
  ring

theorem B_diff (x y : ι → ℝ) : B (x-y) (x-y) = B x x - 2*B x y + B y y := by
  rw [B_sub, B_sym x, B_sym y (x-y), B_sub, B_sub, B_sym y x]
  ring

theorem B_e (i : ι) (x : ι → ℝ) : B (e i) x = if i = 0 then x i else -x i := by
  by_cases h : i = 0
  · subst i; simp [B, e]; ring
  · simp [B, e, h, Pi.single_eq_of_ne (Ne.symm h)]

theorem B_orth {i j : ι} (h : i ≠ j) : B (e i) (e j) = 0 := by
  rw [B_e]; simp [e, Pi.single_eq_of_ne h]

theorem B_neg {x : ι → ℝ} (hx : x 0 = 0) (hn : x ≠ 0) : B x x < 0 := by
  simpa [B, hx] using (dotProduct_self_star_pos_iff.mpr hn)

def Ref (v x y : ι → ℝ) := (2 * B v x) • v = B v v • (x - y)

theorem Ref.fixed {v x : ι → ℝ} (h : B v x = 0) : Ref v x x := by
  simp [Ref, h]

theorem Ref.swap {x y : ι → ℝ} (h : B x x = B y y) : Ref (x-y) x y := by
  unfold Ref
  rw [B_sub, B_diff, B_sym y x, h]
  congr 1
  ring

namespace Model
variable (m : Model ι K)

theorem sandwich (V X : Two K) :
    V * X.adjugate * V =
    ((V+X).det - V.det - X.det) • V - V.det • X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, det_fin_two] <;> ring

theorem refl_eq {v x y : ι → ℝ} (h : Ref v x y) :
    m.H v * (m.H x).adjugate * m.H v = (-(B v v : K)) • m.H y := by
  rw [sandwich, ← map_add, m.det, m.det, m.det, B_sum]
  have hh := congrArg m.H h
  rw [map_smul, map_smul, map_sub] at hh
  rw [show ((B v v + 2 * B v x + B x x : ℝ) : K) - (B v v : K) - (B x x : K) =
        ((2 * B v x : ℝ) : K) by rw [RCLike.ofReal_add, RCLike.ofReal_add]; ring]
  change algebraMap ℝ K (2 * B v x) • m.H v - algebraMap ℝ K (B v v) • m.H x =
    -algebraMap ℝ K (B v v) • m.H y
  rw [algebraMap_smul, hh, smul_sub, neg_smul, algebraMap_smul, algebraMap_smul]
  abel

theorem refAdj {v x y : ι → ℝ} (h : Ref v x y) :
    (m.H v).adjugate * m.H x * (m.H v).adjugate =
      (-(B v v : K)) • (m.H y).adjugate := by
  have t := congrArg Matrix.adjugate (m.refl_eq h)
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_adjugate', adjugate_smul] at t
  simpa [Matrix.mul_assoc] using t

theorem pair (u v : ι → ℝ) (hp : 0 < B v v * B u u) :
    ∃ g : SL K, ∀ x y z, Ref u x y → Ref v y z → m.rep g *ᵥ x = z := by
  let c : K := ↑((Real.sqrt (B v v * B u u))⁻¹)
  have hc : c ^ 2 * ((B v v : K) * (B u u : K)) = 1 := by
    have ht : (Real.sqrt (B v v * B u u))⁻¹ ^ 2 * (B v v * B u u) = 1 := by
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    simpa [c, RCLike.algebraMap_eq_ofReal] using congrArg (RCLike.ofReal (K := K)) ht
  have hstar : star c = c := by simp [c, RCLike.star_def]
  let g : SL K := ⟨c • (m.H v * (m.H u).adjugate), by
    rw [det_smul, det_mul, det_adjugate, m.det, m.det]
    simpa using hc⟩
  refine ⟨g, fun x y z h k => m.inj ?_⟩
  rw [m.act]
  dsimp only [g]
  rw [conjTranspose_smul, hstar, conjTranspose_mul, (m.herm u).adjugate.eq,
    (m.herm v).eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc (m.H v), Matrix.mul_assoc (m.H v),
    ← Matrix.mul_assoc _ (m.H u).adjugate, m.refAdj h,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, m.refl_eq k]
  rw [smul_smul, smul_smul, smul_smul, show c * c * -(B u u : K) * -(B v v : K) =
    1 by convert hc using 1; ring, one_smul]

theorem polar {A : Matrix ι ι ℝ} (h : ∀ x, B (A *ᵥ x) (A *ᵥ x) = B x x)
    (x y : ι → ℝ) : B (A *ᵥ x) (A *ᵥ y) = B x y := by
  have t := h (x+y)
  rw [mulVec_add, B_sum, B_sum, h, h] at t
  linarith

theorem B_zero (x : ι → ℝ) : B (e 0) x = x 0 := by simp [B_e]
theorem e_self (i : ι) : e i i = 1 := Pi.single_eq_same _ _
theorem B_time : B (e (0 : ι)) (e 0) = 1 := by rw [B_zero, e_self]

theorem first (x : ι → ℝ) (hx : B x x = 1) (hp : 0 < x 0) :
    ∃ g : SL K, m.rep g *ᵥ x = e 0 := by
  have ht : 0 < B (e (0 : ι)) (e 0) * B (x + e 0) (x + e 0) := by
    rw [B_sum, B_time, hx, B_sym x, B_zero]
    linarith
  obtain ⟨g, hg⟩ := m.pair _ _ ht
  refine ⟨g, hg x (-e 0) (e 0) ?_ ?_⟩
  · rw [← sub_neg_eq_add]
    apply Ref.swap
    rw [hx]
    simp [B, e]
    <;> norm_num
  · unfold Ref
    rw [B_time]
    simp [B_zero, e_self, two_smul]
    <;> abel

theorem rotate (i l : ι) (hil : i ≠ l) (hi : i ≠ 0) (hl : l ≠ 0)
    (x : ι → ℝ) (hx : B x x = B (e i) (e i)) (hx0 : x 0 = 0) :
    ∃ g : SL K, m.rep g *ᵥ x = e i ∧
      ∀ j, j ≠ i → j ≠ l → B (e j) x = 0 → m.rep g *ᵥ e j = e j := by
  by_cases hh : x = e i
  · exact ⟨1, by simp [hh], by simp⟩
  have hv : B (x - e i) (x - e i) < 0 :=
    B_neg (by simp [hx0, e, Pi.single_eq_of_ne hi.symm]) (sub_ne_zero.mpr hh)
  have hu : B (e l) (e l) < 0 := by simp [B_e, hl, e_self]
  obtain ⟨g, hg⟩ := m.pair _ _ (mul_pos_of_neg_of_neg hu hv)
  refine ⟨g, hg x (e i) (e i) (Ref.swap hx) (Ref.fixed (B_orth hil.symm)), ?_⟩
  intro j hji hjl hj
  refine hg _ (e j) _ ?_ (Ref.fixed (B_orth hjl.symm))
  apply Ref.fixed
  rw [B_sub, B_sym x, hj, B_orth hji.symm, sub_zero]

theorem finish (A : Matrix ι ι ℝ) (l : ι)
    (hb : ∀ x y, B (A *ᵥ x) (A *ᵥ y) = B x y)
    (hd : A.det = 1) (hf : ∀ i, i ≠ l → A *ᵥ e i = e i) :
    A = 1 := by
  have off (i : ι) (hi : i ≠ l) : A i l = 0 := by
    have t := hb (e i) (e l)
    rw [hf i hi, B_orth hi, B_e] at t
    simp [e, mulVec_single_one] at t
    split at t <;> simpa using t
  let d : ι → ℝ := fun i => if i = l then A l l else 1
  have ha : A = diagonal d := by
    ext i j
    by_cases hj : j = l
    · subst j
      by_cases hi : i = l
      · subst i; simp [d]
      · simp [diagonal_apply, hi, off i hi]
    · have t := congrFun (hf j hj) i
      simp [e, Pi.single_apply] at t
      by_cases h : i = j
      · subst i; simp [d, hj, t]
      · simp [diagonal_apply, t, h]
  rw [ha, det_diagonal] at hd
  have ht : A l l = 1 := by simpa [d] using hd
  rw [ha]
  simp [d, ht]

theorem liftMat (A : Matrix ι ι ℝ) (l : ι) (hl : l ≠ 0)
    (hb : ∀ x, B (A *ᵥ x) (A *ᵥ x) = B x x)
    (hd : A.det = 1) (hp : 0 < A 0 0) : ∃ g, m.rep g = A := by
  have iso (g : SL K) (x y : ι → ℝ) :
      B ((m.rep g * A) *ᵥ x) ((m.rep g * A) *ᵥ y) = B x y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, polar (m.preserves g), polar hb]
  have align (s : Finset ι) (hs : l ∉ s) (hz : 0 ∉ s) :
      ∃ g : SL K, ∀ i ∈ insert (0 : ι) s, (m.rep g * A) *ᵥ e i = e i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := m.first (A *ᵥ e 0) (by rw [hb, B_time]) (by simpa [e] using hp)
      exact ⟨g, by simpa [← mulVec_mulVec] using hg⟩
    | @insert i s hi ih =>
      simp only [Finset.mem_insert, not_or] at hs hz
      obtain ⟨g, hg⟩ := ih hs.2 hz.2
      let x := (m.rep g * A) *ᵥ e i
      have perp (j : ι) (hj : j ∈ insert (0 : ι) s) (hji : j ≠ i) :
          B (e j) x = 0 := by
        unfold x
        rw [← hg j hj, iso, B_orth hji]
      have hx : x 0 = 0 := by rw [← B_zero x]; exact perp 0 (by simp) hz.1
      obtain ⟨h, hh, fix⟩ := m.rotate i l (Ne.symm hs.1) (Ne.symm hz.1) hl x (iso g _ _) hx
      refine ⟨h * g, fun j hj => ?_⟩
      rw [map_mul, Matrix.mul_assoc, ← mulVec_mulVec]
      by_cases hji : j = i
      · subst j; exact hh
      have hj' : j ∈ insert (0 : ι) s := by simpa [hji] using hj
      have hjl : j ≠ l := by rintro rfl; simp [hl, hs.2] at hj'
      rw [hg j hj', fix j hji hjl (perp j hj' hji)]
  obtain ⟨g, hg⟩ := align ((Finset.univ.erase l).erase 0) (by simp) (by simp)
  have he := finish (m.rep g * A) l (iso g) (by rw [det_mul, m.oriented, hd, one_mul])
    (fun i hi => hg i (by by_cases h : i = 0 <;> simp [h, hi]))
  refine ⟨g⁻¹, ?_⟩
  calc
    _ = m.rep g⁻¹ * (m.rep g * A) := by rw [he, Matrix.mul_one]
    _ = A := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

include m in
theorem quotient (S : Subgroup (Matrix.GeneralLinearGroup ι ℝ)) (l : ι) (hl : l ≠ 0)
    (hs : ∀ A : Matrix.GeneralLinearGroup ι ℝ, A ∈ S ↔
      (∀ x, B (A.val *ᵥ x) (A.val *ᵥ x) = B x x) ∧ A.val.det = 1 ∧ 0 < A.val 0 0) :
    Nonempty ((SL K ⧸ Subgroup.center (SL K)) ≃* S) := by
  let f : SL K →* S := m.rep.toHomUnits.codRestrict S fun g =>
    (hs _).mpr ⟨m.preserves g, m.oriented g, m.future g⟩
  have sur : Function.Surjective f := by
    intro A
    obtain ⟨hb, hd, hp⟩ := (hs _).mp A.property
    obtain ⟨g, hg⟩ := m.liftMat A.val.val l hl hb hd hp
    exact ⟨g, Subtype.ext (Units.ext hg)⟩
  have ker : f.ker = Subgroup.center (SL K) := by
    ext g
    rw [MonoidHom.mem_ker, ← m.kernel]
    exact ⟨fun h => congrArg (fun a : S => a.val.val) h,
      fun h => Subtype.ext (Units.ext h)⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f sur)⟩

end Model

def realH : (Fin 3 → ℝ) →ₗ[ℝ] Two ℝ where
  toFun x := !![x 0 + x 2, x 1; x 1, x 0 - x 2]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

def realModel : Model (Fin 3) ℝ where
  H := realH
  inj := by
    intro x y h
    have a := congrArg (fun A : Two ℝ => A 0 0) h
    have b := congrArg (fun A : Two ℝ => A 0 1) h
    have c := congrArg (fun A : Two ℝ => A 1 1) h
    simp [realH] at a b c
    funext i; fin_cases i <;> simp <;> linarith
  herm x := by
    rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [realH]
  onto A ha := by
    refine ⟨![(A 0 0 + A 1 1)/2, A 0 1, (A 0 0 - A 1 1)/2], ?_⟩
    have h := ha.apply 1 0
    simp at h
    ext i j; fin_cases i <;> fin_cases j <;> simp [realH, h] <;> ring
  unit := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realH, e, Pi.single_apply]
  tr x := by simp [realH]; ring
  det x := by simp [realH, det_fin_two, B, dotProduct, Fin.sum_univ_three]; ring

open Complex in
def complexH : (Fin 4 → ℝ) →ₗ[ℝ] Two ℂ where
  toFun x := !![(x 0 : ℂ) + x 3, (x 1 : ℂ) - x 2 * I;
    (x 1 : ℂ) + x 2 * I, (x 0 : ℂ) - x 3]
  map_add' x y := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r x := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

def complexModel : Model (Fin 4) ℂ where
  H := complexH
  inj := by
    intro x y h
    have a := congrArg (fun A : Two ℂ => (A 0 0).re) h
    have b := congrArg (fun A : Two ℂ => (A 1 0).re) h
    have c := congrArg (fun A : Two ℂ => (A 1 0).im) h
    have d := congrArg (fun A : Two ℂ => (A 1 1).re) h
    simp [complexH] at a b c d
    funext i; fin_cases i <;> simp <;> linarith
  herm x := by
    rw [IsHermitian]; ext i j : 1; fin_cases i <;> fin_cases j <;> simp [complexH, Complex.star_def] <;> ring
  onto A ha := by
    refine ⟨![( (A 0 0).re + (A 1 1).re)/2, (A 1 0).re, (A 1 0).im,
      ((A 0 0).re - (A 1 1).re)/2], ?_⟩
    have a := congrArg Complex.im (ha.apply 0 0)
    have b := congrArg Complex.im (ha.apply 1 1)
    have c := congrArg Complex.im (ha.apply 0 1)
    have d := congrArg Complex.re (ha.apply 0 1)
    simp [Complex.star_def] at a b c d
    ext i j : 1; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [complexH] <;> linarith
  unit := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [complexH, e, Pi.single_apply]
  tr x := by simp [complexH]; ring
  det x := by
    apply Complex.ext <;> simp [complexH, det_fin_two, B, dotProduct, Fin.sum_univ_four] <;> ring

open OMA.S_mo_488467

theorem form21 (x : Fin 3 → ℝ) : Q21 x = B x x := by
  simp only [Q21, B, dotProduct, Fin.sum_univ_three]
  ring

theorem form31 (x : Fin 4 → ℝ) : Q31 x = B x x := by
  simp only [Q31, B, dotProduct, Fin.sum_univ_four]
  ring

end SpinCover
end

open SpinCover OMA.S_mo_488467

theorem OMA.solution : type_of% @OMA.S_mo_488467.main := by
  refine ⟨SpinCover.center, realModel.quotient SOplus21 1 (by decide) ?_,
    SpinCover.center, complexModel.quotient SOplus31 1 (by decide) ?_⟩
  · intro A
    change ((∀ x, Q21 (A.val *ᵥ x) = Q21 x) ∧ A.val.det = 1 ∧ 0 < A.val 0 0) ↔ _
    simp only [form21]
  · intro A
    change ((∀ x, Q31 (A.val *ᵥ x) = Q31 x) ∧ A.val.det = 1 ∧ 0 < A.val 0 0) ↔ _
    simp only [form31]
