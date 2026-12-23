import OMAStatements.S_mo_195900

/-!
# A normal element without path connected spectrum

Problem: https://mathoverflow.net/questions/195900 (Ali Taghavi)
Statement: @AkiRA-COM-FP
Credit: @Cameron-Lyons

In any nontrivial prime unital complex C*-algebra with a nonscalar
normal element, some normal element has spectrum that is not path
connected. Apply this to the reduced group algebra of the free group
on two generators. We prove primeness directly using the left and
right translations and the infinitude of nontrivial conjugacy classes.

Assuming otherwise, positive singular elements have interval spectrum.
Use functional calculus to produce exact plateaus. Conjugating by a
localized unitary moves a piece of a plateau over to the next one.
There we can extend the spectrum with a short segment and preserve
all old marks. Alternating the supports controls the cost of a whole
column independently of the number of marks. In the limit we obtain
infinitely many strips in which the only allowed heights alternate
between zero and one. A path cannot cross them all.

The concluding discussion in Dev Singh and devsingh-lab, iis:2612.00954,
suggests a sine-curve spectrum via strict comparison and leaves the
construction open. Our staircase uses only primeness.
https://isitsolved.com/journal/2612.00954
-/

noncomputable section
namespace SpectralStairs

open Filter Topology Set OMA.S_mo_195900
open scoped Classical CStarAlgebra
/-! ## Marked spectral values and orthogonality -/

section

variable {A : Type} [CStarAlgebra A]

/-- A plateau is recorded by a nonzero right ideal on which left multiplication
has the indicated value. We retain both equations for use after perturbation. -/
structure AtLevel (a : A) (z : ℂ) (x : A) : Prop where
  val : a * x = z • x
  adj : star a * x = star z • x

def Live (a : A) (z : ℂ) : Prop := ∃ x : A, x ≠ 0 ∧ AtLevel a z x

def Off (d x : A) : Prop := d * x = 0 ∧ star d * x = 0

def LocalTo (x y d : A) : Prop :=
  ∀ t : A, star x * t = 0 → star y * t = 0 → Off d t

def Links (A : Type) [CStarAlgebra A] : Prop :=
  ∀ x y : A, x ≠ 0 → y ≠ 0 → ∃ t : A, x * t * y ≠ 0

def NormalPaths (A : Type) [CStarAlgebra A] : Prop :=
  ∀ a : A, IsStarNormal a → IsPathConnected (spectrum ℂ a)

variable {a b d x y : A} {z w : ℂ}

theorem flip_zero (h : star x * y = 0) : star y * x = 0 := by
  simpa using congrArg star h

theorem AtLevel.right (h : AtLevel a z x) (t : A) : AtLevel a z (x * t) := by
  constructor
  · rw [← mul_assoc, h.val, smul_mul_assoc]
  · rw [← mul_assoc, h.adj, smul_mul_assoc]

theorem AtLevel.sub (h : AtLevel a z x) (f : AtLevel a z y) : AtLevel a z (x-y) :=
  ⟨by rw [mul_sub, h.val, f.val, smul_sub], by rw [mul_sub, h.adj, f.adj, smul_sub]⟩

theorem AtLevel.orth (h : AtLevel a z x) (k : AtLevel a w y) (hne : z ≠ w) :
    star x * y = 0 := by
  have h' : star x * a = z • star x := by
    simpa only [star_mul, star_star, star_smul] using congrArg star h.adj
  by_contra hn
  apply hne
  apply smul_left_injective ℂ hn
  change z • (star x * y) = w • (star x * y)
  rw [← smul_mul_assoc, ← h', mul_assoc, k.val, mul_smul_comm]

theorem AtLevel.keep (h : AtLevel a z x) (hd : Off (b-a) x) : AtLevel b z x := by
  have h₁ := hd.1
  have h₂ := hd.2
  rw [sub_mul, sub_eq_zero, h.val] at h₁
  rw [star_sub, sub_mul, sub_eq_zero, h.adj] at h₂
  exact ⟨h₁,h₂⟩

theorem Live.mem (h : Live a z) : z ∈ spectrum ℂ a := by
  obtain ⟨x,hx,h⟩ := h
  rw [spectrum.mem_iff]
  intro hu
  apply hx
  apply hu.mul_left_cancel
  rw [mul_zero, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, h.val,
    sub_self]

theorem Off.zero (x : A) : Off 0 x := ⟨zero_mul _, by rw [star_zero, zero_mul]⟩

theorem Off.add (h : Off a x) (k : Off b x) : Off (a+b) x :=
  ⟨by rw [add_mul,h.1,k.1,add_zero],by rw [star_add,add_mul,h.2,k.2,add_zero]⟩

theorem Off.anti (h : Off a x) : Off (star a) x := ⟨h.2, by rw [star_star,h.1]⟩

theorem LocalTo.add (h : LocalTo x y a) (k : LocalTo x y b) : LocalTo x y (a+b) :=
  fun t f g => (h t f g).add (k t f g)

theorem LocalTo.trans {c : A} (h : LocalTo x y (b-a)) (k : LocalTo x y (c-b)) :
    LocalTo x y (c-a) := by
  rw [← sub_add_sub_cancel c b a]
  exact k.add h

theorem off_bound {K : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (h : Off b a) (k : Off b (star a)) : ‖a + b‖ ≤ K := by
  have h₁ := flip_zero h.2
  have h₂ : a * star b = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star k.1
  have h₃ : star a * a * (star b * b) = 0 := by
    rw [mul_assoc, ← mul_assoc a, h₂, zero_mul, mul_zero]
  have e : ‖a+b‖ * ‖a+b‖ = max (‖a‖*‖a‖) (‖b‖*‖b‖) := by
    rw [← CStarRing.norm_star_mul_self, star_add, add_mul, mul_add, mul_add, h.2,h₁,
      add_zero,zero_add,(IsSelfAdjoint.star_mul_self a).norm_add_eq_max
        (IsSelfAdjoint.star_mul_self b) h₃, CStarRing.norm_star_mul_self,
      CStarRing.norm_star_mul_self]
  have hk := (norm_nonneg a).trans ha
  have he := e.le.trans (max_le (mul_self_le_mul_self (norm_nonneg a) ha)
    (mul_self_le_mul_self (norm_nonneg b) hb))
  nlinarith

end

/-! ## Positive spectra and scalar cutoffs -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem spec_interval (P : NormalPaths A) {h : A} (hp : 0 ≤ h) (hu : ¬IsUnit h) :
    Icc 0 ‖h‖ ⊆ spectrum ℝ h := by
  have conn := ((P h (IsSelfAdjoint.of_nonneg hp).isStarNormal).isConnected.isPreconnected.image Complex.reCLM
    Complex.reCLM.continuous.continuousOn)
  rw [(IsSelfAdjoint.of_nonneg hp).spectrumRestricts.image] at conn
  exact conn.Icc_subset ((spectrum.zero_mem_iff ℝ).mpr hu)
    (CStarAlgebra.norm_mem_spectrum_of_nonneg hp)

/-- The scalar function is zero below 2r and is 1/√t above 3r.
We have factored out t to keep both sides in prescribed right ideals. -/
def amp (r t : ℝ) : ℝ :=
  min 1 (max 0 ((t-2*r)/r)) / (max t r * Real.sqrt (max t r))

theorem amp_cont {r : ℝ} (hr : 0 < r) : Continuous (amp r) := by
  unfold amp
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro t
  have ht : 0 < max t r := hr.trans_le (le_max_right _ _)
  exact (mul_pos ht (Real.sqrt_pos.2 ht)).ne'

theorem amp_formula {r t : ℝ} (hr : 0 < r) :
    (t * amp r t * t) * (t * amp r t) = (min 1 (max 0 ((t-2*r)/r))) ^ 2 := by
  by_cases ht : t ≤ 2*r
  · have hw : (t-2*r)/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    simp [amp, max_eq_left hw]
  have hp : 0 < t := by linarith
  have eq := Real.sq_sqrt hp.le
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hp
  unfold amp
  rw [max_eq_left (show r ≤ t by linarith)]
  field_simp
  ring_nf
  rw [eq, mul_comm]

omit [PartialOrder A] [StarOrderedRing A] in
theorem cfc_live {h : A} (hs : IsSelfAdjoint h) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ spectrum ℝ h) (hm : f t ≠ 0) : cfc f h ≠ 0 := by
  intro he
  have hw : f t ∈ spectrum ℝ (cfc f h) := by
    rw [cfc_map_spectrum f h hs hf.continuousOn]
    exact ⟨t,ht,rfl⟩
  rw [he, spectrum.zero_eq] at hw
  exact hm hw

omit [PartialOrder A] [StarOrderedRing A] in
theorem mask_test {h : A} (hs : IsSelfAdjoint h)
    {F g : ℝ → ℝ} (hF : Continuous F) (hg : Continuous g)
    {t : ℝ} (ht : t ∈ spectrum ℝ h) (ht' : t * g t ≠ 0) (pick : Bool)
    (hc : ∀ s, g s ≠ 0 → F s = if pick then 1 else 0) :
    ∃ y : A, y ≠ 0 ∧ (∃ u, y = h * u) ∧ cfc F h * y = if pick then y else 0 := by
  have ht'' : Continuous (fun u => u * g u) := continuous_id.mul hg
  refine ⟨cfc (fun u => u * g u) h, cfc_live hs ht'' ht ht', ?_, ?_⟩
  · refine ⟨cfc g h, ?_⟩
    rw [cfc_mul (fun u : ℝ => u) g h continuous_id.continuousOn hg.continuousOn,
      cfc_id' ℝ h hs]
  rw [← cfc_mul F (fun u => u * g u) h hF.continuousOn ht''.continuousOn]
  split
  · rename_i h
    apply cfc_congr
    intro s _
    by_cases e : g s = 0
    · simp [e]
    simp only [hc s e, if_pos h, one_mul]
  · rename_i hp
    rw [← cfc_zero ℝ h]
    apply cfc_congr
    intro s _
    by_cases e : g s = 0
    · simp [e]
    simp [hc s e,hp]

end

/-! ## A contraction with two exact plateaus -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

/-- Flatten the largest singular values without leaving either right ideal. -/
theorem truncate (P : NormalPaths A) {v : A} (hv : v ≠ 0) (hs : ¬IsUnit (star v * v)) :
    ∃ z : A, (∃ a, z = v * a) ∧ (∃ b, star z = star v * b) ∧
      star z * z ≤ 1 ∧
      (∃ x : A, x ≠ 0 ∧ (∃ t, x = star v * t) ∧ star z * z * x = 0) ∧
      (∃ y : A, y ≠ 0 ∧ (∃ t, y = star v * t) ∧ star z * z * y = y) := by
  let h := star v * v
  have hp : 0 ≤ h := star_mul_self_nonneg v
  have ha := IsSelfAdjoint.of_nonneg hp
  let r := ‖h‖ / 4
  have hr : 0 < r := by
    have hne : h ≠ 0 := mt (CStarRing.star_mul_self_eq_zero_iff v).mp hv
    exact div_pos (norm_pos_iff.mpr hne) (by norm_num)
  have he : 4*r = ‖h‖ := by dsimp [r]; ring
  let f (t : ℝ) := t * amp r t
  let F (t : ℝ) := (min 1 (max 0 ((t-2*r)/r))) ^ 2
  have hF : Continuous F := by unfold F; fun_prop
  have hf : Continuous f := continuous_id.mul (amp_cont hr)
  let k := cfc f h
  let z := v * k
  have hk : IsSelfAdjoint k := IsSelfAdjoint.cfc
  have eq : star z * z = cfc F h := by
    change star (v * k) * (v*k) = _
    rw [star_mul, hk.star_eq, mul_assoc, ← mul_assoc (star v)]
    change k * (h * k) = _
    rw [← mul_assoc]
    change cfc f h * h * cfc f h = _
    have e : cfc f h * h = cfc (fun t => f t * t) h := by
      rw [cfc_mul f (fun t : ℝ => t) h hf.continuousOn continuous_id.continuousOn, cfc_id' ℝ h ha]
    rw [e, ← cfc_mul (fun t => f t * t) f h (hf.mul continuous_id).continuousOn hf.continuousOn]
    apply cfc_congr
    exact fun t _ => amp_formula hr
  refine ⟨z, ⟨k,rfl⟩, ?_, ?_, ?_, ?_⟩
  · have hm : k = h * cfc (amp r) h := by
      unfold k f
      rw [cfc_mul (fun t : ℝ => t) (amp r) h continuous_id.continuousOn
        (amp_cont hr).continuousOn, cfc_id' ℝ h ha]
    refine ⟨v * cfc (amp r) h * star v, ?_⟩
    dsimp only [z]
    rw [star_mul, hk.star_eq, hm]
    unfold h
    simp only [mul_assoc]
  · rw [eq]
    apply cfc_le_one F
    intro t _
    have h₁ := min_le_left (1:ℝ) (max 0 ((t-2*r)/r))
    have h₂ := le_min (zero_le_one' ℝ) (le_max_left 0 ((t-2*r)/r))
    unfold F
    nlinarith
  · let g (t : ℝ) := max 0 (2*r-t)
    have ht := spec_interval P hp hs (show r ∈ Icc 0 ‖h‖ from ⟨hr.le, by linarith⟩)
    have hg : r * g r ≠ 0 := (mul_pos hr (lt_max_of_lt_right (by linarith : 0 < 2*r-r))).ne'
    obtain ⟨x,hx,⟨t,htx⟩,hx'⟩ :=
      mask_test ha hF (show Continuous g by unfold g; fun_prop) ht hg false (by
        intro s hgs
        have hle : s ≤ 2*r := le_of_not_gt fun hn => hgs (max_eq_left (by linarith))
        have hw := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hr.le
        simp [F,max_eq_left hw])
    exact ⟨x,hx,⟨v * t, htx.trans (mul_assoc _ _ _)⟩,by rw [eq]; exact hx'⟩
  · let g (t : ℝ) := max 0 (t-3*r)
    have ht := spec_interval P hp hs (show ‖h‖ ∈ Icc 0 ‖h‖ from ⟨norm_nonneg _, le_rfl⟩)
    have hg : ‖h‖ * g ‖h‖ ≠ 0 :=
      (mul_pos (by linarith) (lt_max_of_lt_right (by linarith : 0 < ‖h‖-3*r))).ne'
    obtain ⟨y,hy,⟨t,hty⟩,hy'⟩ :=
      mask_test ha hF (show Continuous g by unfold g; fun_prop) ht hg true (by
        intro s hgs
        have hle : 3*r ≤ s := le_of_not_gt fun hn => hgs (max_eq_left (by linarith))
        have hw : 1 ≤ max 0 ((s-2*r)/r) :=
          le_max_of_le_right ((le_div_iff₀ hr).2 (by linarith))
        simp [F,min_eq_left hw])
    exact ⟨y,hy,⟨v * t, hty.trans (mul_assoc _ _ _)⟩,by rw [eq]; exact hy'⟩

end

/-! ## A unitary acting inside two plateaus -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

/-- A localized quarter-turn. The two factorizations keep track of the
subspace on which the rotation can differ from the identity. -/
structure Turn (h u : A) : Prop where
  left : star u * u = 1
  right : u * star u = 1
  col : ∃ g, u - 1 = h * g
  row : ∃ g, star u - 1 = h * g
  tip : ∀ y, h * h * y = y → u * y = Complex.I • (h * y)

omit [Nontrivial A] in
theorem square_turn {h : A} (ha : IsSelfAdjoint h) (hb : h*h ≤ 1) :
    ∃ u, Turn h u := by
  let s := CFC.sqrt (1 - h*h)
  have hp := CFC.sqrt_nonneg (1 - h*h)
  have hs : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg hp
  have sq : s*s = 1-h*h := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hb)
  have cs : s*h = h*s := by
    dsimp only [s]
    rw [CFC.sqrt_eq_cfc]
    exact ((Commute.one_left h).sub_left
      ((Commute.refl h).mul_left (Commute.refl h))).cfc_nnreal _ |>.eq
  have hu : IsUnit (1+s) := by
    have hn : (-1:ℝ) ∉ spectrum ℝ s :=
      fun h' => (by linarith [spectrum_nonneg_of_nonneg hp h'] : False)
    rw [spectrum.notMem_iff,map_neg,map_one] at hn
    simpa [add_comm] using hn.neg
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  have hsg : s - 1 = h * (-(h*g)) := by
    calc
      s - 1 = (s-1) * (1+s) * g := by rw [mul_assoc,hg,mul_one]
      _ = h * (-(h*g)) := by rw [sub_mul,mul_add,sq]; noncomm_ring
  let u := s + Complex.I • h
  have sc : star u = s - Complex.I • h := by
    dsimp only [u]
    rw [star_add,hs.star_eq,star_smul,ha.star_eq,Complex.star_def,Complex.conj_I,
      neg_smul,sub_eq_add_neg]
  have ii : (Complex.I • h) * (Complex.I • h) = -(h*h) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · rw [sc]
    dsimp only [u]
    rw [sub_mul,mul_add,mul_add,ii,sq,smul_mul_assoc,mul_smul_comm,cs]
    abel
  · rw [sc]
    dsimp only [u]
    rw [add_mul,mul_sub,mul_sub,ii,sq,smul_mul_assoc,mul_smul_comm,cs]
    abel
  · refine ⟨-(h*g) + Complex.I • (1:A),?_⟩
    dsimp only [u]
    rw [mul_add,← hsg,mul_smul_comm,mul_one]
    abel
  · refine ⟨-(h*g) - Complex.I • (1:A),?_⟩
    rw [sc,mul_sub,← hsg,mul_smul_comm,mul_one]
    abel
  · intro y hy
    have hy' : s*y = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff (s*y), star_mul, hs.star_eq, mul_assoc,
        ← mul_assoc s, sq, sub_mul, one_mul,hy,sub_self,mul_zero]
    dsimp only [u]
    rw [add_mul,hy',zero_add,smul_mul_assoc]

omit [Nontrivial A] in
theorem off_square {z : A} (hz : z*z = 0) (hk : star z * z ≤ 1) :
    (z + star z) * (z + star z) ≤ 1 := by
  have hs : star z * star z = 0 := by simpa using congrArg star hz
  have hp : 0 ≤ z * star z := mul_star_self_nonneg z
  have hq : 0 ≤ star z * z := star_mul_self_nonneg z
  rw [add_mul,mul_add,mul_add,hz,hs,zero_add,add_zero]
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (add_nonneg hp hq),
    (IsSelfAdjoint.mul_star_self z).norm_add_eq_max (IsSelfAdjoint.star_mul_self z)
      (by rw [mul_assoc, ← mul_assoc (star z),hs,zero_mul,mul_zero]),
    CStarRing.norm_self_mul_star,← CStarRing.norm_star_mul_self, max_self]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hq).mpr hk

end

/-! ## Conjugation and support -/

section

variable {A : Type} [CStarAlgebra A]

variable {h u x y p a : A} {z w : ℂ}

def conjBy (u a : A) := u * a * star u

theorem Turn.star_conj (_T : Turn h u) (a : A) :
    star (conjBy u a) = conjBy u (star a) := by
  simp only [conjBy, star_mul, star_star, mul_assoc]

theorem Turn.comp (T : Turn h u) (a b : A) :
    conjBy u a * conjBy u b = conjBy u (a*b) := by
  simp only [conjBy,mul_assoc]
  rw [← mul_assoc (star u) u,T.left,one_mul]

theorem Turn.normal (T : Turn h u) (ha : IsStarNormal a) :
    IsStarNormal (conjBy u a) := by
  constructor
  rw [T.star_conj]
  show _ * _ = _ * _
  rw [T.comp,T.comp,ha.star_comm_self.eq]

theorem Turn.spec (T : Turn h u) (a : A) :
    spectrum ℂ (conjBy u a) = spectrum ℂ a :=
  spectrum.units_conjugate (u := ⟨u,star u,T.right,T.left⟩)

theorem Turn.move (T : Turn h u) (k : AtLevel a z x) :
    AtLevel (conjBy u a) z (u*x) := by
  constructor
  · simp only [conjBy,mul_assoc]
    rw [← mul_assoc (star u), T.left, one_mul, k.val, mul_smul_comm]
  · rw [T.star_conj]
    simp only [conjBy,mul_assoc]
    rw [← mul_assoc (star u), T.left, one_mul, k.adj, mul_smul_comm]

theorem Turn.nz (T : Turn h u) (hx : x ≠ 0) : u*x ≠ 0 := by
  intro he
  apply hx
  rw [← one_mul x, ← T.left, mul_assoc, he, mul_zero]

theorem Turn.live (T : Turn h u) (k : Live a z) : Live (conjBy u a) z := by
  obtain ⟨x,hx,he⟩ := k
  exact ⟨u*x,T.nz hx,T.move he⟩

theorem AtLevel.adjoint (k : AtLevel a z x) : AtLevel (star a) (star z) x :=
  ⟨k.adj,by rw [star_star,star_star,k.val]⟩

theorem Turn.fixed (T : Turn (p + star p) u) (kp : AtLevel a w p)
    (kq : AtLevel a z (star p)) {t : A} (hp : star p * t = 0) (hq : p * t = 0) :
    (conjBy u a - a) * t = 0 := by
  obtain ⟨g,hg⟩ := T.row
  have ht : star u * t = t := by
    obtain ⟨k,hk⟩ := T.col
    have e : star u-1 = star (u-1) := by rw [star_sub,star_one]
    have e' : (star u-1)*t = 0 := by
      rw [e,hk,star_mul,star_add,star_star,mul_assoc,add_mul,hp,hq,zero_add,mul_zero]
    simpa [sub_mul, sub_eq_zero] using e'
  have hpt : star p * (a*t) = 0 := by
    have he : star p * a = w • star p := by
      simpa only [star_mul, star_star, star_smul] using congrArg star kp.adj
    rw [← mul_assoc,he,smul_mul_assoc,hp,smul_zero]
  have hqt : p * (a*t) = 0 := by
    have he : p * a = z • p := by
      simpa only [star_mul, star_star, star_smul] using congrArg star kq.adj
    rw [← mul_assoc,he,smul_mul_assoc,hq,smul_zero]
  rw [sub_mul,conjBy,mul_assoc,ht,mul_assoc]
  have e : u-1 = star (star u - 1) := by rw [star_sub,star_star,star_one]
  have e' : (u-1)*(a*t) = 0 := by
    rw [e,hg,star_mul,star_add,star_star,mul_assoc,add_mul,hpt,hqt,zero_add,mul_zero]
  simpa [sub_mul] using e'

end

/-! ## Cost of a rotation -/

section

variable {A : Type} [CStarAlgebra A]

variable {h u x y p a : A} {z w : ℂ}

theorem left_bound (kx : AtLevel a w x) (ky : AtLevel a z y) (hv : star x * y = 0)
    {d : A} (hd : ‖d‖ ≤ 2) (he : ∃ g, d = (x + y) * g) :
    ‖a*d - z • d‖ ≤ ‖w-z‖ * 2 := by
  obtain ⟨g,rfl⟩ := he
  rw [add_mul] at hd ⊢
  have hl : ‖x*g‖ ≤ 2 := by
    by_cases hn : x*g = 0
    · rw [hn,norm_zero]; norm_num
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
    have hz : star (x*g) * (y*g) = 0 := by
      rw [star_mul,mul_assoc,← mul_assoc (star x),hv,zero_mul,mul_zero]
    calc
      _ = ‖star (x*g) * (x*g + y*g)‖ := by
        rw [mul_add,hz,add_zero,CStarRing.norm_star_mul_self]
      _ ≤ _ := (norm_mul_le _ _).trans (by rw [norm_star]; exact mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [mul_add,(kx.right g).val,(ky.right g).val,smul_add,add_sub_add_right_eq_sub,
    ← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

variable [Nontrivial A]

theorem Turn.norm_bound (T : Turn (p + star p) u) (kp : AtLevel a w p)
    (kq : AtLevel a z (star p)) (hp : p*p = 0) :
    ‖conjBy u a - a‖ ≤ 4 * ‖w-z‖ := by
  have hu : ‖u‖ = 1 := CStarRing.norm_coe_unitary ⟨u,T.left,T.right⟩
  have hd : ‖u-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hu,norm_one]; norm_num)
  have hs : ‖star u-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_star,hu,norm_one]; norm_num)
  have hv : star p * star p = 0 := by simpa using congrArg star hp
  have h₁ := left_bound kp kq hv hd T.col
  have h₂ := left_bound kp.adjoint kq.adjoint hv hs T.row
  have h₃ : ‖(u-1)*a - z • (u-1)‖ ≤ ‖w-z‖*2 := by
    rw [← norm_star,star_sub,star_mul,star_sub,star_one,star_smul,star_sub,star_one]
    rw [← star_sub, norm_star] at h₂
    exact h₂
  have he : conjBy u a - a =
      (((u-1)*a - z • (u-1)) - (a*(u-1) - z • (u-1))) * star u := by
    rw [sub_sub_sub_cancel_right, sub_mul u 1 a,one_mul,mul_sub a u 1,mul_one,
      sub_sub_sub_cancel_right,sub_mul,mul_assoc a, T.right,mul_one]
    rfl
  rw [he]
  apply (norm_mul_le _ _).trans
  rw [norm_star,hu,mul_one]
  exact (norm_sub_le _ _).trans (by linarith)

end

/-! ## Transferring part of a plateau -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

variable {a x y : A} {z w : ℂ}

/-- A piece of the z-plateau can be moved inside the old w-plateau.
The cost depends only on the distance between the two spectral values. -/
theorem transfer (P : NormalPaths A) (L : Links A) (ha : IsStarNormal a)
    (hx : x ≠ 0) (kx : AtLevel a z x) (hy : y ≠ 0) (ky : AtLevel a w y)
    (hne : z ≠ w) :
    ∃ b : A, IsStarNormal b ∧ spectrum ℂ b = spectrum ℂ a ∧
      (∀ r, Live a r → Live b r) ∧ LocalTo x y (b-a) ∧ ‖b-a‖ ≤ 4 * ‖w-z‖ ∧
      ∃ t : A, t ≠ 0 ∧ AtLevel b z t ∧ ∃ q, t = y * q := by
  obtain ⟨m,hm⟩ := L y (star x) hy (mt star_eq_zero.mp hx)
  let v := y*m*star x
  have vnil : v*v = 0 := by
    have he := kx.orth ky hne
    simp only [v,mul_assoc,← mul_assoc (star x) y,he,zero_mul,mul_zero]
  have hu : ¬ IsUnit (star v * v) := by
    intro u
    apply hm
    change v = 0
    apply u.mul_left_cancel
    rw [mul_assoc,vnil,mul_zero,mul_zero]
  obtain ⟨p,⟨c,hc⟩,⟨d,hd⟩,hp,_,s,hs,⟨e,he⟩,hr⟩ := truncate P hm hu
  have py : ∃ f, p = y*f := ⟨m*(star x*c), by rw [hc]; simp only [mul_assoc]⟩
  have px : ∃ f, star p = x*f :=
    ⟨star m*(star y*d), by rw [hd,star_mul,star_mul,star_star];simp only [mul_assoc]⟩
  obtain ⟨l,hl⟩ := py
  obtain ⟨k,hk⟩ := px
  have kp : AtLevel a w p := hl.symm ▸ ky.right l
  have kq : AtLevel a z (star p) := by rw [hk]; exact kx.right k
  have pp : p*p = 0 := by
    have hd' := kq.orth kp hne
    rwa [star_star] at hd'
  obtain ⟨u,T⟩ := square_turn (show IsSelfAdjoint (p + star p) by
    rw [IsSelfAdjoint,star_add,star_star,add_comm]) (off_square pp hp)
  have sx : ∃ f, s = x*f :=
    ⟨star m*(star y*e), by rw [he,star_mul,star_mul,star_star];simp only [mul_assoc]⟩
  obtain ⟨n,hn⟩ := sx
  have ks : AtLevel a z s := by rw [hn]; exact kx.right n
  have hps := kp.orth ks hne.symm
  have ht : (p+star p)*(p+star p)*s = s := by
    rw [mul_assoc,add_mul p (star p) s,hps,add_zero,add_mul,← mul_assoc,pp,zero_mul,zero_add,
      ← mul_assoc,hr]
  refine ⟨conjBy u a,T.normal ha,T.spec a,fun _ => T.live,?_, T.norm_bound kp kq pp,
    u*s,T.nz hs,T.move ks, Complex.I • (l*s),?_⟩
  · intro t h₁ h₂
    have hpt : star p * t = 0 := by rw [hl,star_mul,mul_assoc,h₂,mul_zero]
    have hqt : p*t = 0 := by
      have hh : star (star p) * t = 0 := by rw [hk,star_mul,mul_assoc,h₁,mul_zero]
      rwa [star_star] at hh
    refine ⟨T.fixed kp kq hpt hqt,?_⟩
    rw [star_sub,T.star_conj]
    exact T.fixed kp.adjoint kq.adjoint hpt hqt
  · rw [T.tip s ht,add_mul,hps,add_zero,hl,mul_assoc,mul_smul_comm]

end

/-! ## Extending a spectrum by a segment -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

def wire (z w : ℂ) : Set ℂ :=
  {l | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ l = z + (w-z) * s}

def shove (a p : A) (z w : ℂ) := a + (w-z) • p

variable {a p x : A} {z w : ℂ}

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
theorem shove_normal (ha : IsStarNormal a) (hp : IsSelfAdjoint p)
    (hl : AtLevel a z p) (w : ℂ) : IsStarNormal (shove a p z w) := by
  have he : p*a = z • p := by
    simpa only [star_mul,star_star,star_smul,hp.star_eq] using congrArg star hl.adj
  have he' : p*star a = star z • p := by
    simpa only [star_mul,star_smul,hp.star_eq] using congrArg star hl.val
  constructor
  unfold shove
  rw [star_add]
  apply Commute.add_left
  · apply Commute.add_right ha.star_comm_self
    show star a * _ = _ * star a
    rw [mul_smul_comm, smul_mul_assoc,hl.adj,he']
  · rw [star_smul,hp.star_eq]
    apply Commute.add_right
    · show _ * a = a * _
      rw [mul_smul_comm,smul_mul_assoc,hl.val,he]
    · show _ * _ = _ * _
      rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_comm]

/-- The scalar factor at z gives a two-factor resolvent formula. -/
theorem shove_spec (hp : 0 ≤ p) (hb : p ≤ 1) (hl : AtLevel a z p)
    (hz : Live a z) (w : ℂ) : spectrum ℂ (shove a p z w) ⊆ spectrum ℂ a ∪ wire z w := by
  intro l h
  by_cases ha : l ∈ spectrum ℂ a
  · exact Or.inl ha
  right
  have hne : l ≠ z := fun e => ha (e.symm ▸ hz.mem)
  by_cases hw : w = z
  · exfalso
    apply ha
    simpa [shove,hw] using h
  let t := (l-z) / (w-z)
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hw)
  have he : t*(w-z) = l-z := div_mul_cancel₀ _ (sub_ne_zero.mpr hw)
  have ht' : t ∈ spectrum ℂ p := by
    rw [spectrum.mem_iff] at h ⊢
    rw [spectrum.notMem_iff] at ha
    intro hu
    have heq : (algebraMap ℂ A l - a) * (algebraMap ℂ A t - p) =
        t • (algebraMap ℂ A l - shove a p z w) := by
      rw [mul_sub,Algebra.algebraMap_eq_smul_one t,mul_smul_comm,mul_one,
        sub_mul,Algebra.algebraMap_eq_smul_one l,smul_mul_assoc,one_mul,hl.val,← sub_smul,
        shove,← sub_sub,smul_sub t _ ((w-z) • p),smul_smul t (w-z) p,he]
    have hi := ha.mul hu
    rw [heq,Algebra.smul_def] at hi
    apply h
    have hu' := (isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map (algebraMap ℂ A)
    have hm := hu'.mul hi
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at hm
  rw [← (IsSelfAdjoint.of_nonneg hp).spectrumRestricts.algebraMap_image] at ht'
  obtain ⟨s,hs,hs'⟩ := ht'
  change (s : ℂ) = t at hs'
  refine ⟨s,spectrum_nonneg_of_nonneg hp hs,?_,?_⟩
  · exact (Real.le_norm_self s).trans ((spectrum.norm_le_norm_of_mem hs).trans
      ((CStarAlgebra.norm_le_one_iff_of_nonneg p hp).mpr hb))
  · rw [hs',mul_comm (w-z),he]
    ring

end

/-! ## Keeping all the old marks -/

section

variable {A : Type} [CStarAlgebra A]

/-- A move keeps all marked spectral values and creates no spectrum off
the prescribed set of connecting segments. -/
structure Step (a b : A) (K : Set ℂ) : Prop where
  normal : IsStarNormal b
  live : ∀ r, Live a r → Live b r
  bound : spectrum ℂ b ⊆ spectrum ℂ a ∪ K

variable {a b c p x y : A} {z w : ℂ} {K : Set ℂ}

theorem Step.trans (h : Step a b K) (k : Step b c K) : Step a c K := by
  refine ⟨k.normal, fun r l => k.live r (h.live r l), ?_⟩
  intro t ht
  rcases k.bound ht with u|u
  · exact h.bound u
  · exact Or.inr u

theorem Step.refl (h : IsStarNormal a) (K : Set ℂ) : Step a a K :=
  ⟨h,fun _ => id,subset_union_left⟩

theorem AtLevel.singular (h : AtLevel a z x) (k : Live a w) (hne : z ≠ w) :
    ¬ IsUnit (x * star x) := by
  obtain ⟨y,hy,ky⟩ := k
  intro hu
  apply hy
  apply hu.mul_left_cancel
  rw [mul_assoc,h.orth ky hne,mul_zero,mul_zero]

theorem shove_off (hp : IsSelfAdjoint p) {t : A} (ht : star x * t = 0)
    (hx : ∃ g, p = x*g) (a : A) (z w : ℂ) : Off (shove a p z w - a) t := by
  obtain ⟨g,hg⟩ := hx
  have hh : p*t = 0 := by rw [← hp.star_eq,hg,star_mul,mul_assoc,ht,mul_zero]
  rw [shove,add_sub_cancel_left]
  exact ⟨by rw [smul_mul_assoc,hh,smul_zero],
    by rw [star_smul,hp.star_eq,smul_mul_assoc,hh,smul_zero]⟩

theorem shove_end (hp : IsSelfAdjoint p) (h : AtLevel a z x) (he : p*x = x) (w : ℂ) :
    AtLevel (shove a p z w) w x := by
  unfold shove
  constructor
  · rw [add_mul,h.val,smul_mul_assoc,he,← add_smul,add_sub_cancel]
  · rw [star_add,star_smul,hp.star_eq,add_mul,h.adj,smul_mul_assoc,he,
      ← add_smul,star_sub,add_sub_cancel]

variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem paint (P : NormalPaths A) (ha : IsStarNormal a) (hx : x ≠ 0) (kx : AtLevel a z x)
    (hk : ¬IsUnit (x * star x)) (w : ℂ) (hw : wire z w ⊆ K) :
    ∃ b : A, Step a b K ∧ (∀ t, star x * t = 0 → Off (b-a) t) ∧ ‖b-a‖ ≤ ‖w-z‖ ∧
      ∃ y : A, y ≠ 0 ∧ AtLevel b w y ∧ ∃ r, y = x*r := by
  obtain ⟨u,_,⟨f,hf⟩,hu,⟨s,hs,⟨d,hd⟩,hs'⟩,⟨y,hy,⟨g,hg⟩,hy'⟩⟩ :=
    truncate P (v := star x) (mt star_eq_zero.mp hx) (by rwa [star_star])
  rw [star_star] at hf hd hg
  let p := star u * u
  have hp : 0 ≤ p := star_mul_self_nonneg u
  have hsa : IsSelfAdjoint p := IsSelfAdjoint.of_nonneg hp
  have hpe : p = x*(f*u) := by unfold p; rw [hf,mul_assoc]
  have kp : AtLevel a z p := by rw [hpe]; exact kx.right _
  have hoff := fun t (ht : star x * t = 0) => shove_off hsa ht ⟨f*u,hpe⟩ a z w
  refine ⟨shove a p z w, ⟨shove_normal ha hsa kp w, ?_, ?_⟩, hoff, ?_,
    y,hy,shove_end hsa (by rw [hg]; exact kx.right _) hy' w, g,hg⟩
  · intro r l
    by_cases hr : z = r
    · subst r
      have ho : Off (shove a p z w - a) s := by
        change p*s = 0 at hs'
        rw [shove,add_sub_cancel_left]
        exact ⟨by rw [smul_mul_assoc,hs',smul_zero],
          by rw [star_smul,hsa.star_eq,smul_mul_assoc,hs',smul_zero]⟩
      exact ⟨s,hs,(show AtLevel a z s by rw [hd]; exact kx.right d).keep ho⟩
    obtain ⟨t,ht,kt⟩ := l
    exact ⟨t,ht,kt.keep (hoff t (kx.orth kt hr))⟩
  · exact (shove_spec hp hu kp ⟨x,hx,kx⟩ w).trans (union_subset_union_right _ hw)
  · rw [shove,add_sub_cancel_left,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((CStarAlgebra.norm_le_one_iff_of_nonneg p hp).2 hu)

end

/-! ## Two half steps after a transfer -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

variable {a b x y : A} {z w p q : ℂ} {K : Set ℂ}

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
theorem child_local {v : A} (hk : ∃ r, v = y*r)
    (hoff : ∀ t : A, star v * t = 0 → Off (b-a) t) : LocalTo x y (b-a) := by
  obtain ⟨r,rfl⟩ := hk
  intro t _ ht
  apply hoff
  rw [star_mul,mul_assoc,ht,mul_zero]

/-- One old level supplies the next two marked points. Only two consecutive
old levels are touched by the entire move. -/
theorem double_step (P : NormalPaths A) (L : Links A) (ha : IsStarNormal a)
    (hx : x ≠ 0) (kx : AtLevel a z x) (hy : y ≠ 0) (ky : AtLevel a w y) (hne : z ≠ w)
    (hp : p ≠ w) (h₁ : wire z p ⊆ K) (h₂ : wire p q ⊆ K) :
    ∃ b : A, Step a b K ∧ LocalTo x y (b-a) ∧
      ‖b-a‖ ≤ 4 * ‖w-z‖ + ‖p-z‖ + ‖q-p‖ ∧ Live b p ∧
      ∃ s : A, s ≠ 0 ∧ AtLevel b q s ∧ ∃ r, s = y*r := by
  obtain ⟨b,hb,hbe,hbl,hl,hn,t,ht,kt,⟨g,hg⟩⟩ :=
    transfer P L ha hx kx hy ky hne
  have ab : Step a b K := ⟨hb,hbl,by rw [hbe];exact subset_union_left⟩
  have hw := hbl w ⟨y,hy,ky⟩
  obtain ⟨c,bc,hc,hcn,u,hu,ku,⟨j,hj⟩⟩ :=
    paint P hb ht kt (kt.singular hw hne) p h₁
  obtain ⟨d,cd,hd,hdn,s,hs,ks,⟨k,hk⟩⟩ :=
    paint P bc.normal hu ku (ku.singular (bc.live w hw) hp) q h₂
  have ueq : u = y * (g*j) := by rw [hj,hg,mul_assoc]
  have lc : LocalTo x y (c-b) := child_local ⟨g,hg⟩ hc
  have ld : LocalTo x y (d-c) := child_local ⟨g*j,ueq⟩ hd
  refine ⟨d,(ab.trans bc).trans cd,(hl.trans lc).trans ld,?_,cd.live p ⟨u,hu,ku⟩,
    s,hs,ks,(g*j)*k,by rw [hk,ueq,mul_assoc]⟩
  rw [← sub_add_sub_cancel d c a,← sub_add_sub_cancel c b a]
  exact (norm_add_le _ _).trans (by
    have h := norm_add_le (c-b) (b-a)
    linarith)

end

/-! ## Norm control by alternating supports -/

section

variable {A : Type} [CStarAlgebra A]

/-- Separate successive perturbations into two sums. The older sum avoids
level j at stage j. The more recent one avoids every level above j. -/
def Quiet (a : A) (old : ℕ → ℂ) (m j : ℕ) (d : A) : Prop :=
  ∀ i, j ≤ i → i ≤ m → ∀ t, AtLevel a (old i) t → Off d t

def Budget (a b : A) (old : ℕ → ℂ) (m j : ℕ) (B : ℝ) : Prop :=
  ∃ e f : A, b-a = e+f ∧ ‖e‖ ≤ B ∧ ‖f‖ ≤ B ∧ Quiet a old m j e ∧ Quiet a old m (j+1) f

variable {a b c x y : A} {old : ℕ → ℂ} {m i j : ℕ} {B : ℝ}

theorem Budget.total (H : Budget a b old m j B) : ‖b-a‖ ≤ 2*B := by
  obtain ⟨e,f,h,h₁,h₂,_⟩ := H
  rw [h]
  exact (norm_add_le _ _).trans (by linarith)

theorem Budget.next (H : Budget a b old m j B) (hj : j < m)
    (ky : AtLevel a (old (j+1)) y) : AtLevel b (old (j+1)) y := by
  obtain ⟨e,f,h,_,_,q,r⟩ := H
  apply ky.keep
  rw [h]
  exact (q _ (by omega) hj y ky).add (r _ le_rfl hj y ky)

theorem Budget.advance (H : Budget a b old m j B) (hj : j < m)
    (hinj : ∀ i k, i < k → k ≤ m → old i ≠ old k)
    (kx : AtLevel a (old j) x) (ky : AtLevel a (old (j+1)) y)
    (hc : LocalTo x y (c-b)) (hn : ‖c-b‖ ≤ B) :
    Budget a c old m (j+1) B := by
  obtain ⟨e,f,h,he,hf,q,r⟩ := H
  have hx := q _ le_rfl hj.le x kx
  have hy := q _ (Nat.le_succ j) hj y ky
  have ha : Off (c-b) e := hc _ (flip_zero hx.2) (flip_zero hy.2)
  have hb : Off (c-b) (star e) :=
    hc _ (flip_zero hx.anti.2) (flip_zero hy.anti.2)
  refine ⟨f,e+(c-b),?_,hf,off_bound he hn ha hb,r,?_⟩
  · rw [← sub_add_sub_cancel c b a,h]
    abel
  · intro i hi him t kt
    apply (q i (by omega) him t kt).add
    exact hc t (kx.orth kt (hinj _ _ (by omega) him)) (ky.orth kt (hinj _ _ hi him))

theorem start_budget (hinj : ∀ i k, i < k → k ≤ m → old i ≠ old k)
    (kx : AtLevel a (old 0) x) (h : ∀ t, star x * t = 0 → Off (b-a) t)
    (hn : ‖b-a‖ ≤ B) : Budget a b old m 0 B := by
  refine ⟨0,b-a,(zero_add _).symm,by rw [norm_zero];exact (norm_nonneg _).trans hn,
    hn,fun _ _ _ _ _ => Off.zero _,?_⟩
  intro i hi him t kt
  exact h _ (kx.orth kt (hinj _ _ hi him))

end

/-! ## A whole column at bounded cost -/

section

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

/-- Travel along the new line in half steps, reusing one old marked point
for every two new ones. The norm bound is independent of the number of steps. -/
theorem sweep (P : NormalPaths A) (L : Links A) {a : A} (ha : IsStarNormal a)
    (m : ℕ) (hm : 0 < m) (old fresh : ℕ → ℂ) (B : ℝ) (K : Set ℂ)
    (stock : ∀ i, i ≤ m → Live a (old i))
    (inj : ∀ i k, i < k → k ≤ m → old i ≠ old k)
    (diff : ∀ i j, fresh i ≠ old j)
    (first : wire (old 0) (fresh 0) ⊆ K)
    (bound : ‖fresh 0 - old 0‖ ≤ B)
    (next : ∀ i, i < 2*m → wire (fresh i) (fresh (i+1)) ⊆ K)
    (cost : ∀ j, j < m → 4 * ‖old (j+1) - fresh (2*j)‖ +
        ‖fresh (2*j+1) - fresh (2*j)‖ + ‖fresh (2*(j+1)) - fresh (2*j+1)‖ ≤ B) :
    ∃ b : A, Step a b K ∧ ‖b-a‖ ≤ 2*B ∧ ∀ i, i ≤ 2*m → Live b (fresh i) := by
  have H (j : ℕ) (hj : j ≤ m) : ∃ b : A, Step a b K ∧ Budget a b old m j B ∧
      (∀ i, i ≤ 2*j → Live b (fresh i)) ∧
      ∃ x : A, x ≠ 0 ∧ AtLevel a (old j) x ∧ AtLevel b (fresh (2*j)) x := by
    induction j with
    | zero =>
      obtain ⟨x,hx,kx⟩ := stock 0 (by omega)
      have hsing := kx.singular (stock 1 hm) (inj 0 1 (by decide) hm)
      obtain ⟨b,ab,ho,hn,y,hy,ky,⟨k,hk⟩⟩ := paint P ha hx kx hsing (fresh 0) first
      have hold : AtLevel a (old 0) y := by rw [hk]; exact kx.right k
      refine ⟨b,ab,start_budget inj kx ho (hn.trans bound),?_,y,hy,hold,ky⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨y,hy,ky⟩
    | succ j ih =>
      obtain ⟨b,ab,hb,earlier,x,hx,kx,lx⟩ := ih (by omega)
      obtain ⟨y,hy,ky⟩ := stock (j+1) hj
      have ly := hb.next hj ky
      have hw : wire (fresh (2*j+1)) (fresh (2*(j+1))) ⊆ K := by
        rw [show 2*(j+1) = 2*j+1+1 by omega]
        exact next _ (by omega)
      obtain ⟨c,bc,hc,hn,mid,s,hs,ks,⟨g,hg⟩⟩ :=
        double_step P L ab.normal hx lx hy ly (diff _ _) (diff _ _)
          (next (2*j) (by omega)) hw
      have he : AtLevel a (old (j+1)) s := by rw [hg];exact ky.right _
      refine ⟨c,ab.trans bc,hb.advance hj inj kx ky hc (hn.trans (cost _ hj)),?_,s,hs,he,ks⟩
      intro i hi
      by_cases h : i ≤ 2*j
      · exact bc.live _ (earlier i h)
      by_cases e : i = 2*j+1
      · rwa [e]
      rw [show i = 2*(j+1) by omega]
      exact ⟨s,hs,ks⟩
  obtain ⟨b,ab,hb,hf,_⟩ := H m le_rfl
  exact ⟨b,ab,hb.total,hf⟩

end

/-! ## The dyadic staircase -/

section

/-- At stage n the marked line is at x = 2^(-n). Its points are listed
in the direction of travel along the *next* line. -/
def gap (n : ℕ) : ℝ := (1/2:ℝ)^n
def side (n : ℕ) : ℝ := if Even n then 0 else 1
def slope (n : ℕ) : ℝ := 1 - 2 * side n
def mesh (n : ℕ) : ℕ := 2^n

def mark (n i : ℕ) : ℂ :=
  ⟨gap n, side n + slope n * (gap n * i)⟩

def fresh (n i : ℕ) : ℂ :=
  ⟨gap (n+1), side n + slope n * (gap (n+1) * i)⟩

/-- Permitted locations for the new part of the spectrum. -/
def limb (n : ℕ) : Set ℂ := {z | z.re = gap (n+1) ∨
  gap (n+1) ≤ z.re ∧ z.re ≤ gap n ∧ z.im = side n}

def rails : Set ℂ :=
  {z | ∀ n, gap (n+1) < z.re → z.re < gap n → z.im = side n}

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

theorem gap_succ (n : ℕ) : gap (n+1) = gap n / 2 := by
  unfold gap
  rw [pow_succ]
  ring

theorem gap_lt (n : ℕ) : gap (n+1) < gap n := by
  rw [gap_succ];linarith [gap_pos n]

theorem gap_anti : Antitone gap := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem mesh_succ (n : ℕ) : mesh (n+1) = 2 * mesh n := by
  unfold mesh
  rw [pow_succ,mul_comm]

theorem gap_mesh (n : ℕ) : gap n * mesh n = 1 := by
  unfold gap mesh
  rw [Nat.cast_pow, Nat.cast_ofNat,← mul_pow]
  norm_num

theorem side_succ (n : ℕ) : side (n+1) = 1-side n := by
  unfold side
  simp only [Nat.even_add_one]
  by_cases e : Even n <;> simp [e]

theorem slope_abs (n : ℕ) : |slope n| = 1 := by
  unfold slope side
  split <;> norm_num

theorem turn_back (n i : ℕ) (hi : i ≤ mesh (n+1)) :
    mark (n+1) i = fresh n (mesh (n+1) - i) := by
  apply Complex.ext
  · rfl
  change side (n+1) + slope (n+1) * (gap (n+1) * i) =
    side n + slope n * (gap (n+1) * ↑(mesh (n+1) - i))
  rw [Nat.cast_sub hi,mul_sub,gap_mesh]
  unfold slope
  rw [side_succ]
  ring

theorem mark_inj (n : ℕ) : Function.Injective (mark n) := by
  have h : slope n ≠ 0 := by
    intro e
    have := slope_abs n
    rw [e,abs_zero] at this
    norm_num at this
  intro i j he
  have hh := congrArg Complex.im he
  simp only [mark, add_right_inj, mul_right_inj' h, mul_right_inj' (gap_pos n).ne'] at hh
  exact_mod_cast hh

theorem mark_ne (n i j : ℕ) : fresh n i ≠ mark n j :=
  fun e => (gap_lt n).ne (congrArg Complex.re e)

theorem on_line {z : ℂ} {m : ℕ} (he : z.re = gap m) : z ∈ rails := by
  intro n hl hu
  rw [he] at hl hu
  rcases le_or_gt m n with h|h
  · exact (hu.not_ge (gap_anti h)).elim
  · exact (hl.not_ge (gap_anti h)).elim

theorem limb_ok (m : ℕ) : limb m ⊆ rails := by
  rintro z (hz|⟨hl,hu,hi⟩)
  · exact on_line hz
  intro n h k
  rcases lt_trichotomy m n with d|rfl|d
  · exact (k.not_ge ((gap_anti d).trans hl)).elim
  · exact hi
  · exact (h.not_ge (hu.trans (gap_anti d))).elim

theorem bridge (n : ℕ) : wire (mark n 0) (fresh n 0) ⊆ limb n := by
  rintro z ⟨s,hs,hs',rfl⟩
  right
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re, Complex.mul_im, fresh, mark,
    Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_self,and_true]
  constructor
  · nlinarith [gap_lt n]
  · nlinarith [gap_lt n]

theorem along (n i : ℕ) : wire (fresh n i) (fresh n (i+1)) ⊆ limb n := by
  rintro z ⟨s,_,_,rfl⟩
  left
  simp [fresh]

end

/-! ## From one column to the next -/

section

theorem start_cost (n : ℕ) : ‖fresh n 0 - mark n 0‖ ≤ 10 * gap n := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,fresh,mark,Nat.cast_zero,mul_zero,add_zero,
    sub_self,abs_zero, abs_of_neg (sub_neg.mpr (gap_lt n))]
  linarith [gap_pos n, gap_pos (n+1)]

theorem level_cost (n j : ℕ) : ‖mark n (j+1) - fresh n (2*j)‖ ≤ 2 * gap n := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,fresh,mark,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat,add_sub_add_left_eq_sub,← mul_sub,abs_mul,slope_abs,
    one_mul,abs_of_pos (sub_pos.mpr (gap_lt n))]
  rw [gap_succ]
  have h : gap n * (↑j+1) - gap n/2 * (2*↑j) = gap n := by ring
  rw [h, abs_of_pos (gap_pos n)]
  linarith [gap_pos n]

theorem short_cost (n i : ℕ) : ‖fresh n (i+1) - fresh n i‖ ≤ gap n := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,fresh,Nat.cast_add,Nat.cast_one,sub_self,
    abs_zero,zero_add,add_sub_add_left_eq_sub,← mul_sub,add_sub_cancel_left,mul_one,
    abs_mul,slope_abs,one_mul,abs_of_pos (gap_pos (n+1))]
  exact (gap_lt n).le

structure Stage {A : Type} [CStarAlgebra A] (n : ℕ) (a : A) : Prop where
  normal : IsStarNormal a
  anchor : Live a 1
  stock : ∀ i, i ≤ mesh n → Live a (mark n i)
  safe : spectrum ℂ a ⊆ rails

variable {A : Type} [CStarAlgebra A]
variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem next_stage (P : NormalPaths A) (L : Links A) {a : A} {n : ℕ} (H : Stage n a) :
    ∃ b : A, Stage (n+1) b ∧ ‖b-a‖ ≤ 20 * gap n := by
  have hm : 0 < mesh n := by unfold mesh; positivity
  obtain ⟨b,hb,hc,hf⟩ := sweep P L H.normal (mesh n) hm
    (mark n) (fresh n) (10*gap n) (limb n) H.stock
    (fun _ _ hij _ => fun eq => hij.ne (mark_inj n eq)) (mark_ne n) (bridge n)
    (start_cost n) (fun i _ => along n i) (by
      intro j _
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      linarith [level_cost n j, short_cost n (2*j), short_cost n (2*j+1)])
  refine ⟨b,⟨hb.normal,hb.live _ H.anchor,?_,hb.bound.trans (union_subset H.safe (limb_ok n))⟩,by
    linarith⟩
  intro i hi
  rw [turn_back n i hi]
  apply hf
  rw [← mesh_succ]
  exact Nat.sub_le _ _

end

/-! ## Initializing and iterating the construction -/

section

variable {A : Type} [CStarAlgebra A]

def Rich (A : Type) [CStarAlgebra A] : Prop :=
  ∃ a : A, IsStarNormal a ∧ ∀ z : ℂ, a ≠ algebraMap ℂ A z

variable [Nontrivial A]

theorem seed (R : Rich A) : ∃ x : A, x ≠ 0 ∧ ¬ IsUnit (x * star x) := by
  obtain ⟨a,ha,h⟩ := R
  obtain ⟨z,hz⟩ := spectrum.nonempty a
  let x := algebraMap ℂ A z - a
  have eq : star (algebraMap ℂ A z) = algebraMap ℂ A (star z) := by
    simp only [Algebra.algebraMap_eq_smul_one,star_smul,star_one]
  have comm : Commute x (star x) := by
    unfold x
    rw [star_sub,eq]
    apply Commute.sub_left
    · exact Algebra.commutes _ _
    apply Commute.sub_right _ ha.star_comm_self.symm
    exact (Algebra.commutes _ _).symm
  refine ⟨x,sub_ne_zero.mpr (h z).symm,fun hu => ?_⟩
  exact spectrum.mem_iff.mp hz (comm.isUnit_mul_iff.mp hu).1

variable [PartialOrder A] [StarOrderedRing A]

theorem begin_stage (P : NormalPaths A) (R : Rich A) : ∃ a : A, Stage 0 a := by
  obtain ⟨x,hx,h⟩ := seed R
  have kx : AtLevel (1:A) 1 x := ⟨by simp,by simp⟩
  have hw : wire 1 (mark 0 1) ⊆ rails := by
    rintro z ⟨s,_,_,rfl⟩
    apply on_line (m := 0)
    simp [mark,gap]
  obtain ⟨b,hb,_,_,y,hy,ky,_⟩ := paint P IsStarNormal.one hx kx h _ hw
  have h1 := hb.live _ ⟨x,hx,kx⟩
  refine ⟨b,hb.normal,h1,?_,hb.bound.trans (union_subset ?_ Subset.rfl)⟩
  · intro i hi
    change i ≤ 1 at hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
    · have hm : mark 0 0 = 1 := by apply Complex.ext <;> simp [mark,gap,side]
      rwa [hm]
    · exact ⟨y,hy,ky⟩
  · rw [spectrum.one_eq]
    exact singleton_subset_iff.mpr (on_line (m := 0) (by simp [gap]))

theorem stages (P : NormalPaths A) (L : Links A) (R : Rich A) :
    ∃ f : ℕ → A, (∀ n, Stage n (f n)) ∧ (∀ n, ‖f (n+1) - f n‖ ≤ 20 * gap n) := by
  obtain ⟨x,hx⟩ := begin_stage P R
  let run : (n : ℕ) → {a : A // Stage n a} :=
    Nat.rec (motive := fun n => {a : A // Stage n a}) ⟨x,hx⟩
      (fun _ a => ⟨(next_stage P L a.property).choose,
        (next_stage P L a.property).choose_spec.1⟩)
  exact ⟨fun n => (run n).val, fun n => (run n).property,
    fun n => (next_stage P L (run n).property).choose_spec.2⟩

end

/-! ## The spectral constraint at the limit -/

section

variable {A : Type} [CStarAlgebra A]

theorem gap_lim : Tendsto gap atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {a : A} {f : ℕ → A}

theorem spec_limit (hf : Tendsto f atTop (𝓝 a)) {u : ℕ → ℂ} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 z)) (hm : ∀ n, u n ∈ spectrum ℂ (f n)) : z ∈ spectrum ℂ a := by
  rw [spectrum.mem_iff]
  intro hi
  have hc : Continuous (algebraMap ℂ A) := by
    change Continuous (fun z : ℂ => algebraMap ℂ A z)
    simp only [Algebra.algebraMap_eq_smul_one]
    fun_prop
  have h := ((hc.continuousAt.tendsto.comp hu).sub hf).eventually (Units.isOpen.eventually_mem hi)
  obtain ⟨n,hn⟩ := h.exists
  exact spectrum.mem_iff.mp (hm n) hn

theorem normal_limit (hf : Tendsto f atTop (𝓝 a)) (hn : ∀ n, IsStarNormal (f n)) :
    IsStarNormal a := by
  constructor
  exact tendsto_nhds_unique_of_eventuallyEq (hf.star.mul hf) (hf.mul hf.star)
    (Eventually.of_forall fun n => (hn n).star_comm_self.eq)

variable [Nontrivial A]

/-- Closed spectral constraints persist at the limit of normal elements.
Here they are recorded by scalar test functions. -/
theorem keep_zero (hf : Tendsto f atTop (𝓝 a)) (hn : ∀ n, IsStarNormal (f n))
    (g : ℂ → ℂ) (hg : Continuous g)
    (h : ∀ n, ∀ z ∈ spectrum ℂ (f n), g z = 0) : ∀ z ∈ spectrum ℂ a, g z = 0 := by
  have ha := normal_limit hf hn
  let K := Metric.closedBall (0 : ℂ) (‖a‖ + 1)
  have sub (x : A) (hx : ‖x‖ < ‖a‖ + 1) : spectrum ℂ x ⊆ K := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hz).trans hx.le
  have ev := hf.norm.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖ + 1 by linarith))
  have hc := hf.cfc (isCompact_closedBall (0:ℂ) (‖a‖+1)) g
    (ev.mono fun n h' => sub _ h') (Eventually.of_forall hn)
    (sub a (by linarith)) ha hg.continuousOn
  have he : cfc g a = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds
    apply Eventually.of_forall
    intro n
    change cfc g (f n) = 0
    rw [← cfc_zero ℂ (f n)]
    exact cfc_congr (h n)
  intro z hz
  have hz' : g z ∈ spectrum ℂ (cfc g a) := by
    rw [cfc_map_spectrum g a ha hg.continuousOn]
    exact ⟨z,hz,rfl⟩
  rw [he,spectrum.zero_eq] at hz'
  exact hz'

theorem rail_limit (hf : Tendsto f atTop (𝓝 a)) (h : ∀ n, Stage n (f n)) :
    spectrum ℂ a ⊆ rails := by
  intro z hz k hlo hhi
  let g (w : ℂ) : ℂ :=
    ↑(max 0 (w.re-gap (k+1)) * max 0 (gap k-w.re) * (w.im-side k))
  have hg : Continuous g := by unfold g; fun_prop
  have hh : ∀ n, ∀ w ∈ spectrum ℂ (f n), g w = 0 := by
    intro n w hw
    by_cases h₁ : gap (k+1) < w.re
    · by_cases h₂ : w.re < gap k
      · simp [g,(h n).safe hw k h₁ h₂]
      · simp [g,max_eq_left (sub_nonpos.mpr (le_of_not_gt h₂))]
    · simp [g,max_eq_left (sub_nonpos.mpr (le_of_not_gt h₁))]
  have h0 := keep_zero hf (fun n => (h n).normal) g hg hh z hz
  have hpos : 0 < max 0 (z.re-gap (k+1)) * max 0 (gap k-z.re) :=
    mul_pos (lt_max_of_lt_right (sub_pos.mpr hlo)) (lt_max_of_lt_right (sub_pos.mpr hhi))
  dsimp only [g] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)).resolve_left hpos.ne')

end

/-! ## The path obstruction -/

section

/-- Just to the right of the path's last encounter with the left axis,
it must cross two adjacent gaps, at heights a unit apart. -/
theorem no_crossing (γ : Path (0:ℂ) 1) (h : ∀ t, γ t ∈ rails) : False := by
  have hr : Continuous (fun u => (γ u).re) := Complex.continuous_re.comp γ.continuous
  have hi : Continuous (fun u => (γ u).im) := Complex.continuous_im.comp γ.continuous
  have hcl := isClosed_le hr (continuous_const (y := (0:ℝ)))
  obtain ⟨t,ht,hmax⟩ := hcl.isCompact.exists_isGreatest ⟨0,by
    change (γ 0).re ≤ 0
    simp⟩
  change (γ t).re ≤ 0 at ht
  have hlt : (t:ℝ) < 1 := by
    apply lt_of_le_of_ne t.property.2
    intro he
    have h₁ : t = 1 := Subtype.ext he
    rw [h₁,γ.target,Complex.one_re] at ht
    norm_num at ht
  obtain ⟨δ,hδ,he⟩ := Metric.continuous_iff.mp hi t (1/3) (by norm_num)
  obtain ⟨y,hy,hy'⟩ := exists_between (show (t:ℝ) < min 1 (↑t + δ) from
    lt_min hlt (by linarith))
  let s : unitInterval := ⟨y,t.property.1.trans hy.le,(lt_min_iff.mp hy').1.le⟩
  have hs : t < s := hy
  have hs' : 0 < (γ s).re := lt_of_not_ge (fun hn => hs.not_ge (hmax hn))
  obtain ⟨n,hn⟩ := (gap_lim.eventually (gt_mem_nhds hs')).exists
  change gap n < (γ s).re at hn
  have key (k : ℕ) (hk : n ≤ k) : |side k - (γ t).im| < 1/3 := by
    obtain ⟨v,hv,hv'⟩ := exists_between (gap_lt k)
    have in_range := (@isPreconnected_Icc _ _ _ _ _ t s).intermediate_value
      (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hr.continuousOn
      (show v ∈ Icc (γ t).re (γ s).re from
        ⟨ht.trans ((gap_pos _).le.trans hv.le),hv'.le.trans ((gap_anti hk).trans hn.le)⟩)
    obtain ⟨u,hu,hu'⟩ := in_range
    change (γ u).re = v at hu'
    have heq := h u k (hu'.symm ▸ hv) (hu'.symm ▸ hv')
    have hdist : dist u t < δ := by
      rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ (u:ℝ) from hu.1))]
      have hyu : (u:ℝ) ≤ y := hu.2
      linarith [(lt_min_iff.mp hy').2]
    rw [← heq,← Real.dist_eq]
    exact he u hdist
  have h₁ := abs_lt.mp (key n le_rfl)
  have h₂ := abs_lt.mp (key (n+1) (Nat.le_succ n))
  rw [side_succ] at h₂
  unfold side at h₁ h₂
  by_cases e : Even n <;> simp [e] at h₁ h₂ <;> linarith

theorem Stage.base_point {A : Type} [CStarAlgebra A] {n : ℕ} {a : A}
    (h : Stage n a) : (gap n : ℂ) ∈ spectrum ℂ a := by
  by_cases hn : Even n
  · have he : mark n 0 = (gap n : ℂ) := by
      apply Complex.ext <;> simp [mark,side,hn]
    rw [← he]
    exact (h.stock 0 (Nat.zero_le _)).mem
  · have he : mark n (mesh n) = (gap n : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [mark,slope,gap_mesh,side,if_neg hn,Complex.ofReal_im]
        norm_num
    rw [← he]
    exact (h.stock _ le_rfl).mem

/-- A nontrivial prime unital C*-algebra with a nonscalar normal element
cannot have path connected spectrum for every normal element. -/
theorem obstruction {A : Type} [CStarAlgebra A] [Nontrivial A]
    (L : Links A) (R : Rich A) : ¬NormalPaths A := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  intro P
  obtain ⟨f,hf,hstep⟩ := stages P L R
  have hc : CauchySeq f := cauchySeq_of_le_geometric (1/2) 20 (by norm_num) (by
    intro n
    rw [dist_comm,dist_eq_norm]
    exact hstep n)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : (0:ℂ) ∈ spectrum ℂ a := by
    have hl : Tendsto (fun n => (gap n : ℂ)) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp gap_lim
    exact spec_limit ha hl fun n => (hf n).base_point
  have h1 : (1:ℂ) ∈ spectrum ℂ a := spec_limit ha tendsto_const_nhds fun n => (hf n).anchor.mem
  obtain ⟨γ,hγ⟩ := (P a (normal_limit ha fun n => (hf n).normal)).joinedIn 0 h0 1 h1
  exact no_crossing γ (fun t => rail_limit ha hf (hγ t))

end

/-! ## The concrete reduced algebra -/

section

abbrev G := FreeGroupTwo
abbrev H := OMA.S_mo_195900.HilbertSpace
abbrev D := ReducedFreeGroupAlgebra

theorem d_closed : IsClosed (D : Set Operators) := isClosed_closure

abbrev dStar : CStarAlgebra D :=
  StarSubalgebra.cstarAlgebra D (h_closed := d_closed)

theorem dNontrivial : Nontrivial D := by
  refine ⟨⟨1,0,fun he => ?_⟩⟩
  have h : (1 : Operators) = 0 := congrArg Subtype.val he
  let v : H := lp.single 2 (1 : G) (1:ℂ)
  have h' : v = 0 := congrArg (fun f : Operators => f v) h
  have he' : v 1 = 0 := congrArg (fun u : H => u 1) h'
  simp [v] at he'

end

/-! ## Nonidentity conjugacy classes are infinite -/

section

open FreeGroup

/-- Add a generator at the left, avoiding cancellation there. Choose its
sign so the inverse at the right does not cancel either. -/
theorem longer (g : G) (hg : g ≠ 1) :
    ∃ b : G, g.toWord.length < (b*g*b⁻¹).toWord.length := by
  obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.mp hg)
  have hr : FreeGroup.IsReduced (a :: l) := e ▸ (isReduced_toWord (x := g))
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ a.1 := exists_ne _
  let d := l.getLast?.getD a
  let v := (j,!d.2)
  have ha : FreeGroup.IsReduced ((a :: l) ++ [(j,d.2)]) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨hr, List.isChain_singleton _, ?_⟩
    simp [d,List.getLast?_cons]
  have hh : FreeGroup.IsReduced (([v] ++ (a :: l)) ++ invRev [v]) := by
    have eq : invRev [v] = [(j,d.2)] := by simp [invRev,v]
    rw [eq,List.append_assoc]
    change FreeGroup.IsReduced (v :: a :: (l ++ [(j,d.2)]))
    exact isReduced_cons_cons.mpr ⟨fun f => (hj f).elim,ha⟩
  refine ⟨FreeGroup.mk [v], ?_⟩
  have eg : g = FreeGroup.mk (a :: l) := by rw [← e,mk_toWord]
  have em : (FreeGroup.mk [v]*g*(FreeGroup.mk [v])⁻¹).toWord =
      ([v] ++ (a :: l)) ++ invRev [v] := by
    rw [eg,inv_mk,mul_mk,mul_mk,toWord_mk,isReduced_iff_reduce_eq.mp hh]
  rw [em,e]
  simp only [List.length_append,invRev_length,List.length_cons,List.length_nil]
  omega

theorem finite_fiber (ξ : H) {t : ℂ} (ht : t ≠ 0) : {g : G | ξ g = t}.Finite := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := (lp.memℓp ξ).summable hp
  have hl := h.tendsto_cofinite_zero
  have hl' := hl.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht)
    (2:ENNReal).toReal))
  refine (mem_cofinite.mp hl').subset ?_
  intro g hg
  change ¬ ‖ξ g‖ ^ (2:ENNReal).toReal < ‖t‖ ^ (2:ENNReal).toReal
  change ξ g = t at hg
  rw [hg]
  exact lt_irrefl _

theorem central_point (ξ : H) (hc : ∀ b g : G, ξ (b*g*b⁻¹) = ξ g) (g : G)
    (hg : g ≠ 1) : ξ g = 0 := by
  by_contra hn
  let f := finite_fiber ξ hn
  have hm : g ∈ f.toFinset := f.mem_toFinset.mpr rfl
  obtain ⟨x,hx,hmax⟩ := f.toFinset.exists_max_image (fun a => a.toWord.length) ⟨g,hm⟩
  have hx' : x ≠ 1 := by
    intro e
    have hl := hmax g hm
    rw [e,toWord_one,List.length_nil] at hl
    exact hg (toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)))
  obtain ⟨b,hb⟩ := longer x hx'
  have hy : b*x*b⁻¹ ∈ f.toFinset := by
    apply f.mem_toFinset.mpr
    change ξ (b*x*b⁻¹) = ξ g
    rw [hc]
    exact f.mem_toFinset.mp hx
  exact hb.not_ge (hmax _ hy)

end

/-! ## Translations of the Hilbert space -/

section

/-- Permuting the coordinates of ℓ². -/
def permute (e : Equiv.Perm G) : H →ₗᵢ[ℂ] H where
  toFun ξ := ⟨fun g => ξ (e g), memℓp_gen (e.summable_iff.mpr
    ((lp.memℓp ξ).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ξ := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp ξ]
    congr 1
    exact e.tsum_eq (fun g => ‖ξ g‖ ^ (2 : ENNReal).toReal)

def shiftL (g : G) : Operators :=
  (permute (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

def shiftR (g : G) : Operators :=
  (permute (Equiv.mulRight g)).toContinuousLinearMap

theorem shiftL_at (g : G) (ξ : H) (t : G) : (shiftL g ξ) t = ξ (g⁻¹ * t) := rfl
theorem shiftR_at (g : G) (ξ : H) (t : G) : (shiftR g ξ) t = ξ (t*g) := rfl

theorem shiftL_mul (g b : G) : shiftL g * shiftL b = shiftL (g*b) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext t
  rw [mul_apply_eq_comp, shiftL_at,shiftL_at,shiftL_at,mul_inv_rev,mul_assoc]

theorem shiftL_one : shiftL 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext t
  change ξ ((1:G)⁻¹*t) = ξ t
  rw [inv_one,one_mul]

theorem shiftL_star (g : G) : star (shiftL g) = shiftL g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_right ℂ
  intro η
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have e : shiftL g (shiftL g⁻¹ ξ) = ξ := by
    rw [← mul_apply_eq_comp, shiftL_mul,mul_inv_cancel,shiftL_one]
    rfl
  have h := (permute (Equiv.mulLeft g⁻¹)).inner_map_map (shiftL g⁻¹ ξ) η
  change inner ℂ (shiftL g (shiftL g⁻¹ ξ)) (shiftL g η) = _ at h
  rwa [e] at h

theorem shiftL_R (g b : G) : Commute (shiftL g) (shiftR b) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext t
  change ξ (g⁻¹ * t * b) = ξ (g⁻¹ * (t*b))
  rw [mul_assoc]

end

/-! ## A nonscalar unitary and the commuting right action -/

section

def generators : Set Operators :=
  {T | ∃ g : G, ∀ ξ : H, ∀ t : G, (T ξ) t = ξ (g⁻¹*t)}

def leftD (g : G) : D :=
  ⟨shiftL g, (StarAlgebra.adjoin ℂ generators).le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ generators ⟨g, fun _ _ => rfl⟩)⟩

theorem right_comm (x : D) (b : G) : Commute (x : Operators) (shiftR b) := by
  have aux : (StarAlgebra.adjoin ℂ generators : Set Operators) ⊆
      {T | T * shiftR b = shiftR b * T} := by
    intro T hT
    suffices Commute T (shiftR b) ∧ Commute (star T) (shiftR b) from this.1
    refine StarAlgebra.adjoin_induction (p := fun T _ =>
      Commute T (shiftR b) ∧ Commute (star T) (shiftR b)) ?_ ?_ ?_ ?_ ?_ hT
    · rintro T ⟨g,hg⟩
      have he : T = shiftL g := ContinuousLinearMap.ext fun ξ => lp.ext (funext (hg ξ))
      rw [he,shiftL_star]
      exact ⟨shiftL_R ..,shiftL_R ..⟩
    · intro z
      refine ⟨Algebra.commutes z _, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one,← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes _ _
    · intro r s _ _ hr hs
      rw [star_add]
      exact ⟨hr.1.add_left hs.1,hr.2.add_left hs.2⟩
    · intro r s _ _ hr hs
      rw [star_mul]
      exact ⟨hr.1.mul_left hs.1,hs.2.mul_left hr.2⟩
    · intro r _ hr
      rw [star_star]
      exact ⟨hr.2,hr.1⟩
  exact closure_minimal aux
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    x.property

def mass : H := lp.single 2 (1:G) (1:ℂ)

theorem d_rich : @Rich D dStar := by
  let g : G := FreeGroup.of 0
  have hg : g ≠ 1 := FreeGroup.of_ne_one _
  refine ⟨leftD g, IsStarNormal.mk ?_, ?_⟩
  · apply Subtype.ext
    change star (shiftL g) * shiftL g = shiftL g * star (shiftL g)
    rw [shiftL_star, shiftL_mul, shiftL_mul, inv_mul_cancel, mul_inv_cancel]
  · intro z he
    have h := congrArg (fun T : D => ((T : Operators) mass) g) he
    change (shiftL g mass) g = (z • mass : H) g at h
    simp [shiftL_at, mass, hg] at h

end

/-! ## A vector of least norm -/

section

/-- Among the vectors annihilated by x after every left translation,
look at those with their identity coefficient normalized to one. -/
def slice (x : Operators) : Set H :=
  {ξ | ξ 1 = 1 ∧ ∀ g : G, x (shiftL g ξ) = 0}

theorem slice_closed (x : Operators) : IsClosed (slice x) := by
  have e : slice x = {ξ : H | ξ 1 = 1} ∩ ⋂ g : G, {ξ : H | x (shiftL g ξ) = 0} := by
    ext ξ
    simp [slice]
  rw [e]
  exact (isClosed_eq (lp.evalCLM ℂ (fun _ : G => ℂ) 2 1).continuous continuous_const).inter
    (isClosed_iInter fun g => isClosed_eq (x.continuous.comp (shiftL g).continuous)
      continuous_const)

theorem slice_convex (x : Operators) : Convex ℝ (slice x) := by
  rintro ξ ⟨hξ,fξ⟩ η ⟨hη,fη⟩ a b _ _ hab
  constructor
  · change a • ξ 1 + b • η 1 = (1 : ℂ)
    rw [hξ,hη,← add_smul,hab,one_smul]
  · intro g
    simp only [map_add, ContinuousLinearMap.map_smul_of_tower, fξ, fη, smul_zero, add_zero]

theorem minimum {x : Operators} (ne : (slice x).Nonempty) :
    ∃ ξ ∈ slice x, ∀ η ∈ slice x, ‖η‖ = ‖ξ‖ → η = ξ := by
  have cv := slice_convex x
  obtain ⟨ξ,hξ,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne
    (slice_closed x).isComplete cv (0:H)
  refine ⟨ξ,hξ,?_⟩
  intro η hη he
  have hmin' : ‖(0:H) - η‖ = ⨅ w : slice x, ‖(0:H) - (w : H)‖ := by
    rw [← hmin,zero_sub,zero_sub,norm_neg,norm_neg,he]
  have h := (norm_eq_iInf_iff_real_inner_le_zero cv hξ).mp hmin η hη
  have h' := (norm_eq_iInf_iff_real_inner_le_zero cv hη).mp hmin' ξ hξ
  rw [zero_sub,inner_neg_left] at h h'
  rw [← neg_sub,inner_neg_right] at h'
  have hh : inner ℝ (η-ξ) (η-ξ) ≤ 0 := by
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hh real_inner_self_nonneg))

end

/-! ## The minimizing vector is the identity mass -/

section

theorem slice_invariant {x : D} {ξ : H} (hξ : ξ ∈ slice (x : Operators)) (b : G) :
    shiftR b⁻¹ (shiftL b⁻¹ ξ) ∈ slice (x : Operators) := by
  constructor
  · rw [shiftR_at,shiftL_at,inv_inv,one_mul,mul_inv_cancel]
    exact hξ.1
  · intro g
    rw [← mul_apply_eq_comp (shiftL g), (shiftL_R g b⁻¹).eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp, (right_comm x b⁻¹).eq, mul_apply_eq_comp,
      ← mul_apply_eq_comp (shiftL g),shiftL_mul,hξ.2, map_zero]

theorem mass_mem {x : D} (hne : (slice (x : Operators)).Nonempty) :
    mass ∈ slice (x : Operators) := by
  obtain ⟨ξ,hξ,unique⟩ := minimum hne
  have hc (b g : G) : ξ (b*g*b⁻¹) = ξ g := by
    have h : shiftR b⁻¹ (shiftL b⁻¹ ξ) = ξ := unique _ (slice_invariant hξ b) (by
      exact ((permute (Equiv.mulRight b⁻¹)).norm_map (shiftL b⁻¹ ξ)).trans
        ((permute (Equiv.mulLeft (b⁻¹)⁻¹)).norm_map ξ))
    have e := congrArg (fun v : H => v g) h
    change (shiftR b⁻¹ (shiftL b⁻¹ ξ)) g = ξ g at e
    rwa [shiftR_at,shiftL_at,inv_inv,← mul_assoc] at e
  have em : ξ = mass := by
    apply lp.ext
    funext g
    by_cases hg : g = 1
    · rw [hg, hξ.1]
      simp [mass]
    · rw [central_point ξ hc g hg]
      simp [mass, hg]
  exact em ▸ hξ

theorem zero_of_mass {x : Operators} (hx : mass ∈ slice x) : x = 0 := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hsum := x.hasSum (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) ξ)
  have vanish (g : G) : x (lp.single 2 g (ξ g)) = 0 := by
    have e : (lp.single 2 g (ξ g) : H) = ξ g • (shiftL g mass) := by
      apply lp.ext
      funext t
      change (lp.single 2 g (ξ g) : H) t = ξ g * (shiftL g mass) t
      by_cases ht : t = g
      · simp [ht,shiftL_at,mass]
      · have ht' : g⁻¹ * t ≠ 1 := mt inv_mul_eq_one.mp (Ne.symm ht)
        simp [ht,ht',shiftL_at,mass]
    rw [e,map_smul,hx.2,smul_zero]
  change x ξ = (0:H)
  simp only [vanish] at hsum
  exact hsum.unique hasSum_zero

end

/-! ## Primeness and the conclusion -/

section

theorem hit {y : D} (hy : y ≠ 0) : ∃ η : H, ∃ a : G, ((y : Operators) η) a ≠ 0 := by
  by_contra! he
  apply hy
  exact Subtype.ext (ContinuousLinearMap.ext fun η => lp.ext (funext (he η)))

/-- The right translations, together with infinite nonidentity conjugacy
classes, force a nonzero two-sided ideal to act nondegenerately. -/
theorem d_links : @Links D dStar := by
  intro x y hx hy
  by_contra! hz
  obtain ⟨η,a,ha⟩ := hit hy
  let v := (y : Operators) η
  have eq (g : G) : (x : Operators) (shiftL g v) = 0 :=
    congrArg (fun T : D => (T : Operators) η) (hz (leftD g))
  have ne : (slice (x : Operators)).Nonempty := by
    refine ⟨(v a)⁻¹ • shiftL a⁻¹ v, ?_, ?_⟩
    · change (v a)⁻¹ * (shiftL a⁻¹ v) 1 = 1
      rw [shiftL_at,inv_inv,mul_one,inv_mul_cancel₀ (show v a ≠ 0 from ha)]
    · intro b
      rw [map_smul, map_smul, ← mul_apply_eq_comp (shiftL b),shiftL_mul,eq,smul_zero]
  exact hx (Subtype.ext (zero_of_mass (mass_mem ne)))

theorem free_group_obstruction : ¬ ∀ a : D, IsPathConnected (spectrum ℂ a) :=
  fun P => @obstruction D dStar dNontrivial d_links d_rich (fun a _ => P a)

end

end SpectralStairs

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195900.main) := by
  exact SpectralStairs.free_group_obstruction
