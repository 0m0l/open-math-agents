import OMAStatements.S_mo_160322

open unitInterval OMA.S_mo_160322
namespace OMA.CylinderProof
abbrev Q := Quaternion ℝ
abbrev J := ↑unitInterval
abbrev R3 := ℝ × ℝ × ℝ
noncomputable def qmk (a b c d : ℝ) : Q := ⟨a,b,c,d⟩
noncomputable def ii : Q := qmk 0 1 0 0
noncomputable def jj : Q := qmk 0 0 1 0
noncomputable def kk : Q := qmk 0 0 0 1
noncomputable def pureQ (v : R3) : Q := qmk 0 v.1 v.2.1 v.2.2
noncomputable def coords (v : Q) : R3 := (v.imI,v.imJ,v.imK)
noncomputable def spin (a : ℝ) : Q := qmk (Real.cos a) 0 0 (Real.sin a)

lemma contQ {A : Type*} [TopologicalSpace A] {a b c d : A → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => qmk (a x) (b x) (c x) (d x)) := by
  have he : (fun x => qmk (a x) (b x) (c x) (d x)) =
      (fun x => a x • (1 : Q) + b x • ii + c x • jj + d x • kk) := by
    funext x
    apply Quaternion.ext
    · change a x = a x * 1 + b x * 0 + c x * 0 + d x * 0; ring
    · change b x = a x * 0 + b x * 1 + c x * 0 + d x * 0; ring
    · change c x = a x * 0 + b x * 0 + c x * 1 + d x * 0; ring
    · change d x = a x * 0 + b x * 0 + c x * 0 + d x * 1; ring
  rw [he]
  fun_prop
lemma cont_pureQ : Continuous pureQ :=
  contQ continuous_const continuous_fst continuous_snd.fst continuous_snd.snd
lemma cont_spin : Continuous spin :=
  contQ Real.continuous_cos continuous_const continuous_const Real.continuous_sin
lemma spin_zero : spin 0 = 1 := by
  apply Quaternion.ext <;> first | exact Real.cos_zero | exact Real.sin_zero | rfl
lemma spin_pi : spin Real.pi = -1 := by
  apply Quaternion.ext <;> simp [spin,qmk,Quaternion.re_neg,Quaternion.imI_neg,
    Quaternion.imJ_neg,Quaternion.imK_neg,Quaternion.re_one,Quaternion.imI_one,
    Quaternion.imJ_one,Quaternion.imK_one]
lemma spin_half : spin (Real.pi / 2) = kk := by
  apply Quaternion.ext <;> simp [spin,kk,qmk]
lemma spin_add (a b : ℝ) : spin (a + b) = spin a * spin b := by
  apply Quaternion.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    simp [spin,qmk, Real.cos_add, Real.sin_add] <;> ring
lemma spin_neg (a : ℝ) : spin (-a) = (spin a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← spin_add, neg_add_cancel, spin_zero]
lemma spin_ne (a : ℝ) : spin a ≠ 0 := by
  have h : spin (-a) * spin a = 1 := by rw [← spin_add, neg_add_cancel, spin_zero]
  intro he
  simp [he] at h
lemma spin_npi (n : ℕ) : spin (Real.pi * n) = (-1 : Q)^n := by
  induction n with
  | zero => simp [spin_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, spin_add, ih, spin_pi, pow_succ]
lemma rotate (a : ℝ) (v : R3) :
    spin a * pureQ v * (spin a)⁻¹ =
      pureQ (Real.cos (a+a) * v.1 - Real.sin (a+a) * v.2.1,
        Real.sin (a+a) * v.1 + Real.cos (a+a) * v.2.1, v.2.2) := by
  rw [← spin_neg]
  have h := Real.sin_sq_add_cos_sq a
  apply Quaternion.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    simp [spin, pureQ, qmk, Real.cos_add, Real.sin_add] <;>
    first | ring1 | linear_combination v.2.2 * h
lemma pureQ_normSq (v : R3) : Quaternion.normSq (pureQ v) = v.1^2 + v.2.1^2 + v.2.2^2 := by
  rw [Quaternion.normSq_def']
  simp [pureQ, qmk, pow_two]
noncomputable def emb (z : Circle) (r : ℝ) : Q := pureQ ((z : ℂ).re,(z : ℂ).im,r)
lemma rotate_emb (a : ℝ) (z : Circle) (r : ℝ) :
    spin a * emb z r * (spin a)⁻¹ = emb (z * Circle.exp (a+a)) r := by
  unfold emb
  rw [rotate]
  simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  congr 2 <;> ring
lemma emb_normSq (z : Circle) (r : ℝ) : Quaternion.normSq (emb z r) = 1 + r^2 := by
  rw [emb, pureQ_normSq]
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith
lemma norm_emb (z : Circle) : ‖emb z 0‖ = 1 := by
  have h := emb_normSq z 0
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (emb z 0)]
lemma emb_one : emb 1 0 = ii := by
  apply Quaternion.ext <;> simp [emb,pureQ,ii,qmk,Circle.coe_one]
lemma coords_pure (v : R3) : coords (pureQ v) = v := by cases v; rfl
lemma conj_normSq (q v : Q) (hq : q ≠ 0) :
    Quaternion.normSq (q * v * q⁻¹) = Quaternion.normSq v := by
  rw [map_mul, map_mul, map_inv₀]
  have h := Quaternion.normSq_ne_zero.mpr hq
  field_simp
lemma conj_re (q v : Q) (hq : q ≠ 0) : (q * v * q⁻¹).re = v.re := by
  have cyclic (x y : Q) : (x*y).re = (y*x).re := by simp only [Quaternion.re_mul]; ring
  rw [cyclic, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

noncomputable def ang (n : ℕ) (t : J) : ℝ := Real.pi * n * (t : ℝ)
noncomputable def liftPt (v : R3) : Q := pureQ (v.1,v.2.1,v.2.2+1)
noncomputable def dropPt (q : Q) : R3 := (q.imI,q.imJ,q.imK-1)
lemma cont_liftPt : Continuous liftPt := cont_pureQ.comp (by fun_prop)
lemma cont_dropPt : Continuous dropPt :=
  Quaternion.continuous_imI.prodMk (Quaternion.continuous_imJ.prodMk
    (Quaternion.continuous_imK.sub continuous_const))
lemma drop_lift (p : R3) : dropPt (liftPt p) = p := by
  ext <;> simp [dropPt, liftPt, pureQ, qmk]
lemma lift_drop (q : Q) (hq : q.re = 0) : liftPt (dropPt q) = q := by
  apply Quaternion.ext <;> simp [dropPt, liftPt, pureQ, qmk, hq]
lemma f0 (x : X) : f 0 x = ((x.1 : ℂ).re,(x.1 : ℂ).im,(x.2 : ℝ)) := by simp [f]
lemma cont_f0 : Continuous (f 0) := by
  rw [show f 0 = _ from funext f0]
  exact (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    ((Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
lemma act_f (n : ℕ) (x : X) :
    spin (ang n x.2) * liftPt (f 0 x) * (spin (ang n x.2))⁻¹ = liftPt (f n x) := by
  rw [f0]
  change spin (ang n x.2) * emb x.1 ((x.2 : ℝ)+1) * (spin (ang n x.2))⁻¹ = _
  rw [rotate_emb]
  rw [show ang n x.2 + ang n x.2 = 2 * Real.pi * (n : ℝ) * (x.2 : ℝ) by unfold ang; ring]
  rfl
lemma fn_base (n : ℕ) (x : X) (hx : x ∈ K) : f n x = f 0 x := by
  rcases hx with h | h
  · simp [f, h]
  · have he : Circle.exp (2 * Real.pi * (n : ℝ)) = 1 := by
      simpa only [Int.cast_natCast] using Circle.exp_two_pi_mul_int (n : ℤ)
    simp [f, h, he]

-- Nonzero conjugating quaternions contract the even spin path relative to its ends.
noncomputable def deform (n : ℕ) (t s : J) : Q :=
  (1-(s : ℝ)) • spin (ang n t) + (s : ℝ) • (1 : Q) +
    ((s : ℝ) * (1-(s : ℝ)) * (t : ℝ) * (1-(t : ℝ))) • ii
lemma deform_zero (n : ℕ) (t : J) : deform n t 0 = spin (ang n t) := by simp [deform]
lemma deform_one (n : ℕ) (t : J) : deform n t 1 = 1 := by simp [deform]
lemma deform_base (n : ℕ) (hn : Even n) (t s : J) (ht : t = 0 ∨ t = 1) : deform n t s = 1 := by
  have hh : spin (ang n t) = 1 := by
    rcases ht with h | h
    · simp [h,ang,spin_zero]
    · simpa [h,ang,spin_npi] using (hn.neg_one_pow (α := Q))
  have hh2 : ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by rcases ht with h | h <;> simp [h]
  have hs : ((s : ℝ) * (1-(s : ℝ)) * (t : ℝ) * (1-(t : ℝ))) = 0 := by
    rcases hh2 with h | h <;> simp [h]
  simp only [deform, hh, hs, zero_smul, add_zero, ← add_smul, sub_add_cancel, one_smul]
lemma deform_ne (n : ℕ) (hn : Even n) (t s : J) : deform n t s ≠ 0 := by
  by_cases ht : t = 0 ∨ t = 1
  · rw [deform_base n hn t s ht]; exact one_ne_zero
  by_cases hs : s = 0 ∨ s = 1
  · rcases hs with h | h
    · rw [h, deform_zero]; exact spin_ne _
    · rw [h, deform_one]; exact one_ne_zero
  have pos (a : J) (ha : ¬(a = 0 ∨ a = 1)) : 0 < (a : ℝ) ∧ (a : ℝ) < 1 :=
    ⟨lt_of_le_of_ne a.2.1 (fun h => ha (Or.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne a.2.2 (fun h => ha (Or.inr (Subtype.ext h)))⟩
  obtain ⟨h1,h2⟩ := pos t ht
  obtain ⟨h3,h4⟩ := pos s hs
  intro hz
  have hz' := congrArg (fun q : Q => q.imI) hz
  change (1-(s : ℝ))*0 + (s : ℝ)*0 + ((s : ℝ) * (1-(s : ℝ)) * (t : ℝ) * (1-(t : ℝ)))*1 = 0 at hz'
  have : 0 < ((s : ℝ) * (1-(s : ℝ)) * (t : ℝ) * (1-(t : ℝ))) := by positivity
  linarith

lemma even_iso (n : ℕ) (hn : Even n) : IsotopicRelBases (f n) (f 0) := by
  let q : X × J → Q := fun p => deform n p.1.2 p.2
  let w : X × J → Q := fun p => liftPt (f 0 p.1)
  have hq : Continuous q := by
    have hs : Continuous fun p : X × J => spin (ang n p.1.2) := cont_spin.comp (by unfold ang; fun_prop)
    dsimp only [q,deform]
    fun_prop
  have hw : Continuous w := cont_liftPt.comp (cont_f0.comp continuous_fst)
  have hqn (p : X × J) : q p ≠ 0 := deform_ne n hn p.1.2 p.2
  have hi : Continuous fun p => (q p)⁻¹ := hq.inv₀ hqn
  let H : ContinuousMap (X × J) R3 := ⟨fun p => dropPt (q p * w p * (q p)⁻¹),
    cont_dropPt.comp ((hq.mul hw).mul hi)⟩
  use H
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    change dropPt (deform n x.2 0 * liftPt (f 0 x) * (deform n x.2 0)⁻¹) = f n x
    rw [deform_zero, act_f, drop_lift]
  · intro x
    change dropPt (deform n x.2 1 * liftPt (f 0 x) * (deform n x.2 1)⁻¹) = f 0 x
    simp [deform_one, drop_lift]
  · intro s
    have hc : Continuous fun x : X => H (x,s) := H.continuous.comp (continuous_id.prodMk continuous_const)
    refine (hc.isClosedEmbedding ?_).isEmbedding
    intro x y h
    change dropPt (q (x,s) * w (x,s) * (q (x,s))⁻¹) = dropPt (q (y,s) * w (y,s) * (q (y,s))⁻¹) at h
    have hh := congrArg liftPt h
    rw [lift_drop _ (conj_re _ _ (hqn _) |>.trans rfl), lift_drop _ (conj_re _ _ (hqn _) |>.trans rfl)] at hh
    have hN : Quaternion.normSq (q (x,s) * w (x,s) * (q (x,s))⁻¹) =
        Quaternion.normSq (q (y,s) * w (y,s) * (q (y,s))⁻¹) := congrArg (fun p : Q => Quaternion.normSq p) hh
    rw [conj_normSq _ _ (hqn _),conj_normSq _ _ (hqn _)] at hN
    have hwN (z : X) : Quaternion.normSq (w (z,s)) = 1 + ((z.2 : ℝ)+1)^2 := by
      change Quaternion.normSq (liftPt (f 0 z)) = _
      rw [f0]
      exact emb_normSq _ _
    rw [hwN, hwN] at hN
    have ht : x.2 = y.2 := by
      apply Subtype.ext
      nlinarith [x.2.2.1, y.2.2.1]
    have hqeq : q (x,s) = q (y,s) := congrArg (fun t => deform n t s) ht
    rw [hqeq] at hh
    have hv := (mul_right_cancel₀ (inv_ne_zero (hqn (y,s)))) hh
    have hv' := (mul_left_cancel₀ (hqn (y,s))) hv
    have hxy : f 0 x = f 0 y := by simpa [w, drop_lift] using congrArg dropPt hv'
    refine Prod.ext (Circle.coe_injective ?_) ht
    rw [f0,f0] at hxy
    exact Complex.ext (congrArg Prod.fst hxy) (congrArg (fun p : R3 => p.2.1) hxy)
  · intro s x hx
    change dropPt (deform n x.2 s * liftPt (f 0 x) * (deform n x.2 s)⁻¹) = f n x
    rw [deform_base n hn x.2 s hx, fn_base n x hx]
    simp [drop_lift]

noncomputable def normedV (q : Q) : Q := ‖q‖⁻¹ • q
lemma normedV_norm (q : Q) (hq : q ≠ 0) : ‖normedV q‖ = 1 := by
  rw [normedV, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
lemma normedV_re (q : Q) (h : q.re = 0) : (normedV q).re = 0 := by
  change ‖q‖⁻¹ * q.re = 0
  rw [h,mul_zero]
lemma pure_sq (q : Q) (hr : q.re = 0) (hn : ‖q‖ = 1) : q * q = -1 := by
  have hi : Quaternion.im q = q := by simpa [hr] using Quaternion.re_add_im q
  have hs := Quaternion.im_sq q
  rw [hi, Quaternion.normSq_eq_norm_mul_self, hn, mul_one] at hs
  simpa [pow_two] using hs
lemma normedV_neg (q : Q) : normedV (-q) = -normedV q := by simp [normedV]
lemma normedV_two (q : Q) (hq : ‖q‖ = 1) : normedV ((2 : ℝ) • q) = q := by
  rw [normedV, norm_smul, hq, mul_one, smul_smul]
  norm_num
noncomputable def rotor (u v : Q) : Q := (1/2 : ℝ) • (1-v*u)
lemma rotor_cont : Continuous fun p : Q × Q => rotor p.1 p.2 := by unfold rotor; fun_prop
lemma rotor_diag (u : Q) (hu : u*u = -1) : rotor u u = 1 := by
  rw [rotor, hu, sub_neg_eq_add, ← two_smul ℝ (1 : Q), smul_smul]
  norm_num
lemma rotor_neg (u v : Q) : rotor (-u) (-v) = rotor u v := by simp [rotor]
lemma rotor_ne (u v : Q) (hu : u*u = -1) (hn : ‖u‖ = 1) (hh : dist u v < 1) : rotor u v ≠ 0 := by
  intro h
  have h' : 1-v*u = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  have he : v*u = 1 := (sub_eq_zero.mp h').symm
  have hne : u ≠ 0 := by intro hh; simp [hh] at hu
  have hev : v = -u := by
    apply mul_right_cancel₀ hne
    rw [he, neg_mul,hu,neg_neg]
  rw [hev, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hn] at hh
  norm_num at hh
lemma rotor_inter (u v : Q) (hu : u*u = -1) (hv : v*v = -1) : rotor u v * u = v * rotor u v := by
  rw [rotor, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [sub_mul, one_mul, mul_assoc v, hu, mul_sub, mul_one, ← mul_assoc v, hv]
  simp [add_comm]
lemma existM {A : Type*} [MetricSpace A] [CompactSpace A] (F : A × J → Q) (hF : Continuous F) :
    ∃ m : ℕ, ∀ a : A, ∀ t u : J, dist t u < 1 / ((m : ℝ) + 1) → dist (F (a,t)) (F (a,u)) < 1 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) 1 zero_lt_one
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  refine ⟨m, fun a t u h => hd ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
  refine h.trans_le ?_
  apply (div_le_iff₀ (by positivity : 0 < (m : ℝ)+1)).mpr
  have hh := (div_lt_iff₀ hδ).mp hm
  nlinarith
lemma discretize (m : ℕ) : ∃ (N : ℕ) (τ : ℕ → J), τ 0 = 0 ∧ τ N = 1 ∧
    ∀ i < N, dist (τ i) (τ (i+1)) < 1 / ((m : ℝ) + 1) := by
  let B : ℝ := 2 * ((m : ℝ) + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  let τ (i : ℕ) : J := ⟨min 1 ((i : ℝ) / B), le_min zero_le_one (by positivity), min_le_left ..⟩
  refine ⟨2*(m+1), τ, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [τ]
  · apply Subtype.ext
    change min 1 (((2*(m+1) : ℕ) : ℝ) / B) = 1
    push_cast
    change min 1 (B / B) = 1
    simp [ne_of_gt hB]
  · intro i hi
    have hle : ((i+1 : ℕ) : ℝ) ≤ B := by
      dsimp [B]
      exact_mod_cast (show i+1 ≤ 2*(m+1) by omega)
    have hle' : (i : ℝ) ≤ B := by push_cast at hle; linarith
    change dist (min 1 ((i : ℝ)/B)) (min 1 (((i+1 : ℕ) : ℝ)/B)) < _
    rw [min_eq_right ((div_le_one hB).mpr hle'),min_eq_right ((div_le_one hB).mpr hle),Real.dist_eq]
    push_cast
    have he : (i : ℝ)/B - ((i : ℝ)+1)/B = -(1/B) := by ring
    rw [he, abs_neg, abs_of_pos (one_div_pos.mpr hB)]
    apply (div_lt_div_iff_of_pos_left zero_lt_one hB (by positivity)).mpr
    dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m]

-- Uniformly short time steps transport secant directions, respecting sign reversal.
lemma transport {A : Type*} [MetricSpace A] [CompactSpace A] (F : A × J → Q) (hF : Continuous F)
    (hn : ∀ a s, ‖F (a,s)‖ = 1) (hs : ∀ a s, F (a,s) * F (a,s) = -1) :
    ∃ P : A → Q, Continuous P ∧ (∀ a, P a ≠ 0) ∧
      (∀ a, P a * F (a,0) = F (a,1) * P a) ∧
      (∀ a, (∀ s, F (a,s) = F (a,0)) → P a = 1) ∧
      (∀ a b, (∀ s, F (a,s) = -F (b,s)) → P a = P b) := by
  obtain ⟨m,hm⟩ := existM F hF
  obtain ⟨N,τ,h0,h1,hτ⟩ := discretize m
  have ind (i : ℕ) (hi : i ≤ N) : ∃ P : A → Q, Continuous P ∧ (∀ a, P a ≠ 0) ∧
      (∀ a, P a * F (a,0) = F (a,τ i) * P a) ∧
      (∀ a, (∀ s, F (a,s) = F (a,0)) → P a = 1) ∧
      (∀ a b, (∀ s, F (a,s) = -F (b,s)) → P a = P b) := by
    induction i with
    | zero => exact ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero,
        by simp [h0], by simp, by simp⟩
    | succ i ih =>
      obtain ⟨P,hc,hne,hint,hbase,hneg⟩ := ih (by omega)
      let R : A → Q := fun a => rotor (F (a,τ i)) (F (a,τ (i+1)))
      have hR : Continuous R := rotor_cont.comp ((hF.comp (continuous_id.prodMk continuous_const)).prodMk
        (hF.comp (continuous_id.prodMk continuous_const)))
      refine ⟨fun a => R a * P a, hR.mul hc, fun a => mul_ne_zero ?_ (hne a), ?_, ?_, ?_⟩
      · exact rotor_ne _ _ (hs a _) (hn a _) (hm a _ _ (hτ i (by omega)))
      · intro a
        rw [mul_assoc, hint, ← mul_assoc, rotor_inter _ _ (hs a _) (hs a _), mul_assoc]
      · intro a ha
        simp [R, ha, hbase a ha, rotor_diag _ (hs a 0)]
      · intro a b hab
        simp [R, hab, hneg a b hab, rotor_neg]
  simpa only [h1] using ind N le_rfl

lemma unique_lift {γ : ContinuousMap J Circle} {F G : J → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hFp : ∀ t, Circle.exp (F t) = γ t) (hGp : ∀ t, Circle.exp (G t) = γ t)
    (h0 : F 0 = G 0) : F = G := by
  have hγ := hFp 0
  exact ((Circle.isCoveringMap_exp.eq_liftPath_iff hγ.symm).mpr ⟨hF, funext hFp, rfl⟩).trans
    ((Circle.isCoveringMap_exp.eq_liftPath_iff hγ.symm).mpr ⟨hG, funext hGp, h0.symm⟩).symm
lemma notwist (C : ContinuousMap (J × J) Circle) (b : Circle)
    (h0 : ∀ u, C (0,u) = 1) (h1 : ∀ u, C (1,u) = b)
    (hinv : ∀ t, C (t,1) = (C (t,0))⁻¹) : b = 1 := by
  let c : ContinuousMap J ℝ := ContinuousMap.const J 0
  have hinit (u : J) : C (0,u) = Circle.exp (c u) := by simpa [c] using h0 u
  let L := Circle.isCoveringMap_exp.liftHomotopy C c hinit
  have hL (t u : J) : Circle.exp (L (t,u)) = C (t,u) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts C c hinit) (t,u)
  have hL0 (u : J) : L (0,u) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero C c hinit u
  have hend : (fun u : J => L (1,u)) = (fun _ => L (1,0)) := by
    apply unique_lift (γ := ContinuousMap.const J b)
    · exact L.continuous.comp (continuous_const.prodMk continuous_id)
    · exact continuous_const
    · intro t; exact (hL 1 t).trans (h1 t)
    · intro t; exact (hL 1 0).trans (h1 0)
    · rfl
  have hinvL : (fun t : J => L (t,1)) = (fun t => -L (t,0)) := by
    apply unique_lift (γ := C.comp ((ContinuousMap.id J).prodMk (ContinuousMap.const J 1)))
    · exact L.continuous.comp (continuous_id.prodMk continuous_const)
    · exact (L.continuous.comp (continuous_id.prodMk continuous_const)).neg
    · intro t; exact hL t 1
    · intro t; change Circle.exp (-L (t,0)) = C (t,1); rw [Circle.exp_neg, hL, hinv]
    · rw [hL0, hL0, neg_zero]
  have hz : L (1,0) = 0 := by
    have hA : L (1,1) = L (1,0) := congrFun hend (1 : J)
    have hB : L (1,1) = -L (1,0) := congrFun hinvL (1 : J)
    linarith
  simpa [hz, h1 0] using hL 1 0 |>.symm
lemma kk_inv : kk⁻¹ = -kk := by
  have h : kk * kk = -1 := by rw [← spin_half, ← spin_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, spin_pi]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [neg_mul, h, neg_neg]
noncomputable def projC (q : Q) : ℂ := ⟨q.re, q.imI⟩
lemma proj_cont : Continuous projC :=
  Complex.equivRealProdCLM.symm.continuous.comp (Quaternion.continuous_re.prodMk Quaternion.continuous_imI)
lemma proj_ne (q : Q) (hn : q ≠ 0) (hc : q * ii = ii * q) : projC q ≠ 0 := by
  intro h
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  change q.re = 0 at hR
  change q.imI = 0 at hI
  have hJ : (q * ii).imJ = (ii * q).imJ := congrArg (fun x : Q => x.imJ) hc
  have hK : (q * ii).imK = (ii * q).imK := congrArg (fun x : Q => x.imK) hc
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at hJ hK
  simp [ii, qmk] at hJ hK
  apply hn
  apply Quaternion.ext
  · exact hR
  · exact hI
  · change q.imJ = 0; linarith
  · change q.imK = 0; linarith
lemma proj_kk (q : Q) : projC (kk⁻¹ * q * kk) = star (projC q) := by
  rw [kk_inv, neg_mul, neg_mul]
  apply Complex.ext
  · change (-(kk*q*kk)).re = q.re
    rw [Quaternion.re_neg]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
    simp [kk,qmk]
  · change (-(kk*q*kk)).imI = -q.imI
    rw [Quaternion.imI_neg]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
    simp [kk,qmk]
noncomputable def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩
lemma phase_cont {A : Type*} [TopologicalSpace A] {z : A → ℂ}
    (hz : Continuous z) (hn : ∀ a, z a ≠ 0) : Continuous fun a => phase (z a) (hn a) := by
  apply Continuous.subtype_mk
  exact hz.div (Complex.continuous_ofReal.comp hz.norm) (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn a)))
lemma phase_one : phase 1 one_ne_zero = 1 := by
  apply Circle.coe_injective
  change (1 : ℂ) / (‖(1 : ℂ)‖ : ℂ) = (1 : ℂ)
  simp
lemma phase_negone : phase (-1) (neg_ne_zero.mpr one_ne_zero) = -1 := by
  apply Circle.coe_injective
  change (-1 : ℂ) / (‖(-1 : ℂ)‖ : ℂ) = ((-1 : Circle) : ℂ)
  simp
lemma phase_conj (z : ℂ) (hz : z ≠ 0) (hc : star z ≠ 0) : phase (star z) hc = (phase z hz)⁻¹ := by
  apply Circle.coe_injective
  rw [Circle.coe_inv_eq_conj]
  change star z / (‖star z‖ : ℂ) = star (z / (‖z‖ : ℂ))
  simp [star_div₀]
lemma phase_eq {x y : ℂ} (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) : phase x hx = phase y hy := by subst y; rfl
lemma odd_obstr (q : J × J → Q) (hq : Continuous q) (hqne : ∀ a, q a ≠ 0)
    (hc : ∀ a, q a * ii = ii * q a) (h0 : ∀ u, q (0,u) = 1) (h1 : ∀ u, q (1,u) = -1)
    (hrel : ∀ t, q (t,1) = kk⁻¹ * q (t,0) * kk) : False := by
  have hne (a : J × J) := proj_ne (q a) (hqne a) (hc a)
  let C : ContinuousMap (J × J) Circle := ⟨fun a => phase (projC (q a)) (hne a),
    phase_cont (proj_cont.comp hq) hne⟩
  apply Circle.neg_ne_self (1 : Circle)
  apply notwist C (-1)
  · intro u
    change phase (projC (q (0,u))) (hne (0,u)) = 1
    rw [← phase_one]
    apply phase_eq
    exact (congrArg projC (h0 u)).trans (by apply Complex.ext <;> rfl)
  · intro u
    change phase (projC (q (1,u))) (hne (1,u)) = -1
    rw [← phase_negone]
    apply phase_eq
    rw [h1]
    apply Complex.ext <;> simp [projC,Quaternion.re_neg,Quaternion.imI_neg,Quaternion.re_one,Quaternion.imI_one]
  · intro t
    change phase (projC (q (t,1))) (hne (t,1)) = (phase (projC (q (t,0))) (hne (t,0)))⁻¹
    have he := (congrArg projC (hrel t)).trans (proj_kk _)
    rw [← phase_conj _ _ (he ▸ hne (t,1))]
    exact phase_eq he _ _
lemma transport_comm (d p e : Q) (hd : d ≠ 0) (he : e ≠ 0)
    (h : p * (e * ii * e⁻¹) = (d * ii * d⁻¹) * p) :
    (d⁻¹ * p * e) * ii = ii * (d⁻¹ * p * e) := by
  have h' := congrArg (fun x : Q => d⁻¹ * x * e) h
  simp only [mul_assoc, inv_mul_cancel₀ he, mul_one, inv_mul_cancel_left₀ hd] at h' ⊢
  exact h'
noncomputable def sec (H : ContinuousMap (X × J) R3) (p : X × J) : Q :=
  pureQ (H p) - pureQ (H ((-p.1.1,p.1.2),p.2))
lemma sec_neg (H : ContinuousMap (X × J) R3) (z : Circle) (t s : J) :
    sec H ((-z,t),s) = -sec H ((z,t),s) := by simp [sec]
lemma sec_ne (H : ContinuousMap (X × J) R3) (hH : ∀ s : J, Function.Injective (fun x : X => H (x,s))) (p : X × J) : sec H p ≠ 0 := by
  intro h
  have he : H p = H ((-p.1.1,p.1.2),p.2) := congrArg coords (sub_eq_zero.mp h)
  have hz := congrArg Prod.fst (hH p.2 he)
  exact Circle.neg_ne_self p.1.1 hz.symm
lemma sec_fn (H : ContinuousMap (X × J) R3) (n : ℕ) (s : J) (h : ∀ x, H (x,s) = f n x) (z : Circle) (t : J) :
    sec H ((z,t),s) = (2 : ℝ) • emb (z * Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ))) 0 := by
  unfold sec
  simp only [h]
  let wz : Circle := z * Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ))
  let w : ℂ := ↑wz
  have hw : ((-z * Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ)) : Circle) : ℂ) = -w := by simp [w,wz]
  have hf : f n (z,t) = (w.re,w.im,(t : ℝ)) := rfl
  have hg : f n (-z,t) = ((-w).re,(-w).im,(t : ℝ)) := by unfold f; rw [← hw]
  change pureQ (f n (z,t)) - pureQ (f n (-z,t)) = (2 : ℝ) • emb wz 0
  rw [hf,hg]
  apply Quaternion.ext
  · change (0 : ℝ) - 0 = 2 * 0; ring
  · change w.re - -w.re = 2 * w.re; ring
  · change w.im - -w.im = 2 * w.im; ring
  · change (t : ℝ) - (t : ℝ) = 2 * 0; ring

lemma iso_even (n : ℕ) (his : IsotopicRelBases (f n) (f 0)) : Even n := by
  by_contra hn
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  obtain ⟨H,h0,h1,hE,hB⟩ := his
  let F : X × J → Q := fun p => normedV (sec H p)
  have hsC : Continuous (sec H) := by
    unfold sec
    exact (cont_pureQ.comp H.continuous).sub
      (cont_pureQ.comp (H.continuous.comp (by fun_prop)))
  have hsN (p : X × J) : sec H p ≠ 0 := sec_ne H (fun s => (hE s).injective) p
  have hF : Continuous F := (hsC.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hsN p))).smul hsC
  have hNorm (a : X) (s : J) : ‖F (a,s)‖ = 1 := normedV_norm _ (hsN _)
  have hSquare (a : X) (s : J) : F (a,s) * F (a,s) = -1 := by
    apply pure_sq _ _ (hNorm a s)
    apply normedV_re
    change (0 : ℝ) - 0 = 0
    simp
  obtain ⟨P,hP,hPn,hInt,hFix,hNeg⟩ := transport F hF hNorm hSquare
  let z (u : J) := Circle.exp (Real.pi * (u : ℝ))
  let d (u : J) := spin (Real.pi * (u : ℝ) / 2)
  let e (u t : J) := spin (Real.pi * (u : ℝ) / 2 + ang n t)
  have hzC : Continuous z := Circle.exp.continuous.comp (by fun_prop)
  have hdC : Continuous d := cont_spin.comp (by fun_prop)
  have heC : Continuous (fun a : J × J => e a.2 a.1) := cont_spin.comp (by unfold ang; fun_prop)
  have hdN (u : J) : d u ≠ 0 := spin_ne _
  have heN (u t : J) : e u t ≠ 0 := spin_ne _
  have heD (u t : J) : e u t = d u * spin (ang n t) := spin_add _ _
  have hz0 : z 0 = 1 := by simp [z]
  have hz1 : z 1 = -1 := by
    change Circle.exp (Real.pi * 1) = -1
    rw [mul_one]
    apply Circle.coe_injective
    rw [Circle.coe_exp,Circle.coe_neg,Circle.coe_one]
    apply Complex.ext <;> simp
  have hd0 : d 0 = 1 := by simp [d,spin_zero]
  have hd1 : d 1 = kk := by simp [d,spin_half]
  have he1 (t : J) : e 1 t = e 0 t * kk := by
    change spin (Real.pi * 1 / 2 + ang n t) = spin (Real.pi * 0 / 2 + ang n t) * kk
    simp only [mul_one,mul_zero,zero_div,zero_add]
    rw [add_comm (Real.pi / 2) (ang n t),spin_add,spin_half]
  have hu0 (u t : J) : F ((z u,t),0) = e u t * ii * (e u t)⁻¹ := by
    change normedV (sec H ((z u,t),0)) = _
    rw [sec_fn H n 0 h0, normedV_two _ (norm_emb _), ← emb_one]
    dsimp [e]
    rw [rotate_emb,one_mul]
    rw [show Real.pi * (u : ℝ) / 2 + ang n t + (Real.pi * (u : ℝ) / 2 + ang n t) =
      Real.pi * (u : ℝ) + 2 * Real.pi * (n : ℝ) * (t : ℝ) by unfold ang; ring, Circle.exp_add]
  have hu1 (u t : J) : F ((z u,t),1) = d u * ii * (d u)⁻¹ := by
    change normedV (sec H ((z u,t),1)) = _
    rw [sec_fn H 0 1 h1, normedV_two _ (norm_emb _), ← emb_one]
    dsimp [d]
    rw [rotate_emb, one_mul]
    rw [show Real.pi * (u : ℝ) / 2 + Real.pi * (u : ℝ) / 2 = Real.pi * (u : ℝ) by ring]
    simp [z]
  have hPF (u t : J) (ht : t = 0 ∨ t = 1) : P (z u,t) = 1 := by
    apply hFix
    intro s
    have hp : H ((z u,t),s) = f n (z u,t) := hB s (show (z u,t) ∈ K from ht)
    have hm : H ((-z u,t),s) = f n (-z u,t) := hB s (show (-z u,t) ∈ K from ht)
    change normedV (pureQ (H ((z u,t),s)) - pureQ (H ((-z u,t),s))) =
      normedV (pureQ (H ((z u,t),0)) - pureQ (H ((-z u,t),0)))
    rw [hp,hm,h0,h0]
  have hPN (t : J) : P (z 1,t) = P (z 0,t) := by
    apply hNeg
    intro s
    rw [hz1,hz0]
    change normedV (sec H ((-(1 : Circle),t),s)) = -normedV (sec H ((1,t),s))
    rw [sec_neg,normedV_neg]
  let q : J × J → Q := fun a => (d a.2)⁻¹ * P (z a.2,a.1) * e a.2 a.1
  have hq : Continuous q := ((hdC.comp continuous_snd).inv₀ (fun a : J × J => hdN a.2)).mul
    (hP.comp ((hzC.comp continuous_snd).prodMk continuous_fst)) |>.mul heC
  apply odd_obstr q hq
  · intro a
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hdN _)) (hPn _)) (heN _ _)
  · intro a
    apply transport_comm _ _ _ (hdN _) (heN _ _)
    rw [← hu0, ← hu1]
    exact hInt _
  · intro u
    change (d u)⁻¹ * P (z u,0) * e u 0 = 1
    rw [hPF u 0 (Or.inl rfl),mul_one,heD]
    simp [ang,spin_zero,inv_mul_cancel₀ (hdN u)]
  · intro u
    change (d u)⁻¹ * P (z u,1) * e u 1 = -1
    rw [hPF u 1 (Or.inr rfl),mul_one,heD,inv_mul_cancel_left₀ (hdN u)]
    simpa [ang,spin_npi] using (ho.neg_one_pow (α := Q))
  · intro t
    change (d 1)⁻¹ * P (z 1,t) * e 1 t = kk⁻¹ * ((d 0)⁻¹ * P (z 0,t) * e 0 t) * kk
    rw [hd1,hd0,hPN,he1]
    simp [mul_assoc]
end OMA.CylinderProof

theorem OMA.solution : type_of% @OMA.S_mo_160322.main := by
  intro n
  exact ⟨OMA.CylinderProof.iso_even n, OMA.CylinderProof.even_iso n⟩
