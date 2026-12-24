import OMAStatements.S_mo_387360
import Mathlib

open OMA.S_mo_387360 Complex

namespace OMA_Helpers

def HasW {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (a b : ℂ) : Prop :=
  HasDerivAt (fun t : ℝ => f (Function.update z i (⟨t, (z i).im⟩ : ℂ))) (a + b) (z i).re ∧
  HasDerivAt (fun t : ℝ => f (Function.update z i (⟨(z i).re, t⟩ : ℂ))) (I * (a - b)) (z i).im

variable {n : ℕ} {i : Fin n} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {a b c d : ℂ}

lemma HasW.w (h : HasW i f z a b) : wDeriv i f z = a := by
  unfold wDeriv pRe pIm
  rw [h.1.deriv, h.2.deriv]
  linear_combination (-(a - b) / 2) * I_mul_I

lemma HasW.wb (h : HasW i f z a b) : wBarDeriv i f z = b := by
  unfold wBarDeriv pRe pIm
  rw [h.1.deriv, h.2.deriv]
  linear_combination ((a - b) / 2) * I_mul_I

lemma HasW.congr (h : HasW i f z a b) (h1 : a = c) (h2 : b = d) : HasW i f z c d := by
  subst h1 h2; exact h

lemma upd_re : Function.update z i (⟨(z i).re, (z i).im⟩ : ℂ) = z := by
  simp

lemma HasW.const (k : ℂ) : HasW i (fun _ => k) z 0 0 := by
  constructor
  · simpa using hasDerivAt_const _ _
  · simpa using hasDerivAt_const _ _

lemma HasW.add (hf : HasW i f z a b) (hg : HasW i g z c d) :
    HasW i (fun w => f w + g w) z (a + c) (b + d) := by
  constructor
  · exact (hf.1.add hg.1).congr_deriv (by ring)
  · exact (hf.2.add hg.2).congr_deriv (by ring)

lemma HasW.neg (hf : HasW i f z a b) : HasW i (fun w => - f w) z (-a) (-b) := by
  constructor
  · exact (hf.1.neg).congr_deriv (by ring)
  · exact (hf.2.neg).congr_deriv (by ring)

lemma HasW.mul (hf : HasW i f z a b) (hg : HasW i g z c d) :
    HasW i (fun w => f w * g w) z (a * g z + f z * c) (b * g z + f z * d) := by
  constructor
  · exact (hf.1.mul hg.1).congr_deriv (by simp only [upd_re]; ring)
  · exact (hf.2.mul hg.2).congr_deriv (by simp only [upd_re]; ring)

lemma HasW.inv (hf : HasW i f z a b) (h0 : f z ≠ 0) :
    HasW i (fun w => (f w)⁻¹) z (-a / f z ^ 2) (-b / f z ^ 2) := by
  constructor
  · exact (hf.1.inv (by simpa only [upd_re] using h0)).congr_deriv (by simp only [upd_re]; ring)
  · exact (hf.2.inv (by simpa only [upd_re] using h0)).congr_deriv (by simp only [upd_re]; ring)

lemma mk_re (y x : ℝ) : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
  have h : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + y * I := by
    funext t; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _

lemma mk_im (y x : ℝ) : HasDerivAt (fun t : ℝ => (⟨y, t⟩ : ℂ)) I x := by
  have h : (fun t : ℝ => (⟨y, t⟩ : ℂ)) = fun t : ℝ => (y : ℂ) + t * I := by
    funext t; apply Complex.ext <;> simp
  rw [h]
  exact (((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const I).const_add _).congr_deriv (by simp)

lemma HasW.coord (j : Fin n) : HasW i (fun w => w j) z (if i = j then 1 else 0) 0 := by
  by_cases h : i = j
  · subst h
    constructor
    · simpa using mk_re _ _
    · simpa using mk_im _ _
  · have h' : j ≠ i := fun e => h e.symm
    constructor
    · simpa [h, h'] using hasDerivAt_const _ _
    · simpa [h, h'] using hasDerivAt_const _ _

lemma HasW.conj (hf : HasW i f z a b) :
    HasW i (fun w => starRingEnd ℂ (f w)) z (starRingEnd ℂ b) (starRingEnd ℂ a) := by
  constructor
  · exact (hf.1.star).congr_deriv (by simp [add_comm])
  · exact (hf.2.star).congr_deriv (by simp; ring)

lemma HasW.sum {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℂ) → ℂ) (A B : ι → ℂ)
    (h : ∀ k ∈ s, HasW i (F k) z (A k) (B k)) :
    HasW i (fun w => ∑ k ∈ s, F k w) z (∑ k ∈ s, A k) (∑ k ∈ s, B k) := by
  constructor
  · exact (HasDerivAt.fun_sum fun k hk => (h k hk).1).congr_deriv (by rw [Finset.sum_add_distrib])
  · exact (HasDerivAt.fun_sum fun k hk => (h k hk).2).congr_deriv
      (by rw [← Finset.mul_sum, Finset.sum_sub_distrib])

lemma HasW.comp {u : (Fin n → ℂ) → ℝ} {φ : ℝ → ℝ} {φ' : ℝ}
    (hu : HasW i (fun w => (u w : ℂ)) z a b) (hφ : HasDerivAt φ φ' (u z)) :
    HasW i (fun w => (φ (u w) : ℂ)) z (φ' * a) (φ' * b) := by
  have key : ∀ (γ : ℝ → ℝ) (x : ℝ) (e : ℂ), HasDerivAt (fun t => (γ t : ℂ)) e x →
      HasDerivAt φ φ' (γ x) → HasDerivAt (fun t => (φ (γ t) : ℂ)) (φ' * e) x := by
    intro γ x e h1 h2
    have h3 : HasDerivAt γ e.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    have h4 : (e.re : ℂ) = e := h3.ofReal_comp.unique h1
    have := (h2.comp x h3).ofReal_comp
    rw [← h4]
    simpa using this
  constructor
  · exact (key _ _ _ hu.1 (by simpa only [upd_re] using hφ)).congr_deriv (by ring)
  · exact (key _ _ _ hu.2 (by simpa only [upd_re] using hφ)).congr_deriv (by ring)

lemma curve (γ : ℝ → ℂ) (e : ℂ) (x : ℝ) (h : HasDerivAt γ e x) :
    HasDerivAt (fun t => Function.update z i (γ t)) (Pi.single i e) x := by
  rw [hasDerivAt_pi]
  intro j
  by_cases h' : j = i
  · subst h'; simpa using h
  · simpa [h'] using hasDerivAt_const _ _

lemma HasW.of_diff (h : DifferentiableAt ℝ f z) :
    HasW i f z (1 / 2 * (fderiv ℝ f z (Pi.single i 1) - I * fderiv ℝ f z (Pi.single i I)))
      (1 / 2 * (fderiv ℝ f z (Pi.single i 1) + I * fderiv ℝ f z (Pi.single i I))) := by
  constructor
  · have := HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f z) (z i).re
      (by rw [upd_re]; exact h.hasFDerivAt) (curve (z := z) (i := i) _ _ _ (mk_re (z i).im (z i).re))
    exact this.congr_deriv (by ring)
  · have := HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f z) (z i).im
      (by rw [upd_re]; exact h.hasFDerivAt) (curve (z := z) (i := i) _ _ _ (mk_im (z i).re (z i).im))
    exact this.congr_deriv (by linear_combination (fderiv ℝ f z (Pi.single i I)) * I_mul_I)

lemma HasW.of_diff' (h : DifferentiableAt ℝ f z) :
    HasW i f z (wDeriv i f z) (wBarDeriv i f z) :=
  (HasW.of_diff h).congr (HasW.of_diff h).w.symm (HasW.of_diff h).wb.symm

lemma wb_diff (h : ContDiff ℝ 2 f) : Differentiable ℝ (wBarDeriv i f) := by
  have e : wBarDeriv i f = fun z =>
      (1 / 2 * (fderiv ℝ f z (Pi.single i 1) + I * fderiv ℝ f z (Pi.single i I))) := by
    funext z
    exact (HasW.of_diff (h.differentiable (by norm_num) z)).wb
  rw [e]
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : ∀ v, Differentiable ℝ (fun z => fderiv ℝ f z v) := fun v =>
    h1.clm_apply (differentiable_const v)
  exact ((h2 _).add ((h2 _).const_mul I)).const_mul _

lemma contr {G H : Fin n → Fin n → ℂ}
    (h : ∀ a b, (∑ p : Fin n, G a p * H p b) = if a = b then 1 else 0) (a b : Fin n) :
    ∑ p : Fin n, ∑ q : Fin n, H q p * G a q * G p b = G a b := by
  have : ∀ p, ∑ q : Fin n, H q p * G a q * G p b = (if a = p then 1 else 0) * G p b := by
    intro p
    rw [← h a p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp [this]

theorem conf (f : (Fin n → ℂ) → ℝ) (g ginv : Fin n → Fin n → (Fin n → ℂ) → ℂ)
    (i j k l : Fin n) (z : Fin n → ℂ) (hf : ContDiff ℝ 2 f) (hg : ∀ a b, ContDiff ℝ 2 (g a b))
    (h : ∀ a b w, (∑ p : Fin n, g a p w * ginv p b w) = if a = b then 1 else 0) :
    chernR n (confG n f g) (confInv n f ginv) i j k l z = (Real.exp (f z) : ℂ) *
      (chernR n g ginv i j k l z - g i j z * wDeriv k (wBarDeriv l (fun w => (f w : ℂ))) z) := by
  have hF : ContDiff ℝ 2 (fun w => (f w : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have WF : ∀ (m : Fin n) w, HasW m (fun w => (f w : ℂ)) w _ _ := fun m w =>
    HasW.of_diff' (hF.differentiable (by norm_num) w)
  have WG : ∀ (m a b : Fin n) w, HasW m (g a b) w _ _ := fun m a b w =>
    HasW.of_diff' ((hg a b).differentiable (by norm_num) w)
  have WE : ∀ (m : Fin n) w, HasW m (fun w => (Real.exp (f w) : ℂ)) w _ _ := fun m w =>
    (WF m w).comp (Real.hasDerivAt_exp (f w))
  have WC : ∀ (m a b : Fin n) w, HasW m (confG n f g a b) w _ _ := fun m a b w =>
    (WE m w).mul (WG m a b w)
  have e1 : wBarDeriv l (confG n f g i j) = fun w =>
      (Real.exp (f w) : ℂ) * wBarDeriv l (fun w => (f w : ℂ)) w * g i j w
        + (Real.exp (f w) : ℂ) * wBarDeriv l (g i j) w := by
    funext w; exact (WC l i j w).wb
  have W2F := HasW.of_diff' (i := k) (wb_diff (i := l) hF z)
  have W2G := HasW.of_diff' (i := k) (wb_diff (i := l) (hg i j) z)
  have e2 := ((((WE k z).mul W2F).mul (WG k i j z)).add ((WE k z).mul W2G)).w
  have hE : (Real.exp (-f z) : ℂ) * (Real.exp (f z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  unfold chernR
  rw [e1, e2]
  have c1 : ∑ p, ∑ q, ginv q p z * g i q z * g p j z = g i j z :=
    contr (G := fun a b => g a b z) (H := fun a b => ginv a b z) (fun a b => h a b z) i j
  have c2 : ∀ X : Fin n → ℂ, ∑ p, ∑ q, ginv q p z * g i q z * X p = X i := by
    intro X
    have : ∀ p, ∑ q, ginv q p z * g i q z * X p = (if i = p then 1 else 0) * X p := by
      intro p
      rw [← h i p z, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp [this]
  have h' : ∀ a b, (∑ p : Fin n, ginv a p z * g p b z) = if a = b then 1 else 0 := by
    have m1 : (Matrix.of fun a b => g a b z) * (Matrix.of fun a b => ginv a b z) = 1 := by
      ext a b; simp [Matrix.mul_apply, Matrix.one_apply, h]
    have m2 := mul_eq_one_comm.mp m1
    intro a b
    have := congrFun (congrFun m2 a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have c3 : ∀ X : Fin n → ℂ, ∑ p, ∑ q, ginv q p z * X q * g p j z = X j := by
    intro X
    rw [Finset.sum_comm]
    have : ∀ q, ∑ p, ginv q p z * X q * g p j z = (if q = j then 1 else 0) * X q := by
      intro p
      rw [← h' p j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp [this]
  have e3 : ∑ p, ∑ q, confInv n f ginv q p z * wDeriv k (confG n f g i q) z *
      wBarDeriv l (confG n f g p j) z = (Real.exp (f z) : ℂ) *
      (wDeriv k (fun w => (f w : ℂ)) z * wBarDeriv l (fun w => (f w : ℂ)) z *
        (∑ p, ∑ q, ginv q p z * g i q z * g p j z)
      + wDeriv k (fun w => (f w : ℂ)) z *
        (∑ p, ∑ q, ginv q p z * g i q z * wBarDeriv l (g p j) z)
      + wBarDeriv l (fun w => (f w : ℂ)) z *
        (∑ p, ∑ q, ginv q p z * wDeriv k (g i q) z * g p j z)
      + ∑ p, ∑ q, ginv q p z * wDeriv k (g i q) z * wBarDeriv l (g p j) z) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(WC k i q z).w, (WC l p j z).wb]
    unfold confInv
    linear_combination (ginv q p z * (Real.exp (f z) : ℂ) *
      (wDeriv k (fun w => (f w : ℂ)) z * g i q z + wDeriv k (g i q) z) *
      (wBarDeriv l (fun w => (f w : ℂ)) z * g p j z + wBarDeriv l (g p j) z)) * hE
  rw [e3, c1, c2 (fun p => wBarDeriv l (g p j) z), c3 (fun q => wDeriv k (g i q) z)]
  ring

lemma sC (z : Fin n → ℂ) : (fsS n z : ℂ) = 1 + ∑ k, z k * starRingEnd ℂ (z k) := by
  unfold fsS
  push_cast
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sPos (z : Fin n → ℂ) : 0 < fsS n z := by
  unfold fsS; positivity

lemma sNe (z : Fin n → ℂ) : (fsS n z : ℂ) ≠ 0 := by
  exact_mod_cast (sPos z).ne'

lemma gE (i j : Fin n) (z : Fin n → ℂ) : fsG n i j z = (if i = j then 1 else 0) * (fsS n z : ℂ)⁻¹
      - starRingEnd ℂ (z i) * z j * (fsS n z : ℂ)⁻¹ ^ 2 := by
  have h0 := sNe z
  unfold fsG
  split_ifs <;> field_simp <;> ring

lemma WS (i : Fin n) (z : Fin n → ℂ) :
    HasW i (fun w => (fsS n w : ℂ)) z (starRingEnd ℂ (z i)) (z i) := by
  have e : (fun w : Fin n → ℂ => (fsS n w : ℂ)) =
      fun w => 1 + ∑ k, w k * starRingEnd ℂ (w k) := funext sC
  rw [e]
  refine ((HasW.const 1).add (HasW.sum _ _ _ _ fun k _ =>
    (HasW.coord k).mul (HasW.coord k).conj)).congr ?_ ?_
  · simp
  · simp

lemma WG (k i j : Fin n) (z : Fin n → ℂ) : HasW k (fsG n i j) z
    (-(starRingEnd ℂ (z k) * fsG n i j z + starRingEnd ℂ (z i) * fsG n k j z) * (fsS n z : ℂ)⁻¹)
    (-(z k * fsG n i j z + z j * fsG n i k z) * (fsS n z : ℂ)⁻¹) := by
  have h0 := sNe z
  have e : fsG n i j = fun w => (if i = j then (1:ℂ) else 0) * (fsS n w : ℂ)⁻¹ +
      -(starRingEnd ℂ (w i) * w j) * ((fsS n w : ℂ)⁻¹ * (fsS n w : ℂ)⁻¹) := by
    funext w
    rw [gE]; ring
  have hi := (WS k z).inv h0
  have := ((HasW.const (if i = j then (1:ℂ) else 0)).mul hi).add
    (((HasW.coord i).conj.mul (HasW.coord j)).neg.mul (hi.mul hi))
  have hs : (if i = k then (1:ℂ) else 0) = starRingEnd ℂ (if k = i then 1 else 0) := by
    by_cases h : k = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [gE i j z, gE k j z, gE i k z, hs, e]
  refine this.congr ?_ ?_
  · rw [map_zero]; ring
  · ring

lemma WL (i : Fin n) (z : Fin n → ℂ) : HasW i (fun w => (Real.log (fsS n w) : ℂ)) z
    ((fsS n z : ℂ)⁻¹ * starRingEnd ℂ (z i)) ((fsS n z : ℂ)⁻¹ * z i) :=
  ((WS i z).comp (Real.hasDerivAt_log (sPos z).ne')).congr (by push_cast; rfl) (by push_cast; rfl)

lemma GI (i k : Fin n) (z : Fin n → ℂ) :
    (∑ p : Fin n, fsG n i p z * fsInv n p k z) = (if i = k then (1 : ℂ) else 0) := by
  have h0 := sNe z
  have e : ∀ p, fsG n i p z * fsInv n p k z =
     (if i = p then (if p = k then (1:ℂ) else 0) + starRingEnd ℂ (z p) * z k else 0)
      - (fsS n z : ℂ)⁻¹ * starRingEnd ℂ (z i) * (if p = k then z p else 0)
      - (fsS n z : ℂ)⁻¹ * starRingEnd ℂ (z i) * z k * (z p * starRingEnd ℂ (z p)) := by
    intro p
    unfold fsG fsInv
    split_ifs <;> field_simp <;> ring
  have h1 : ∑ p, z p * starRingEnd ℂ (z p) = (fsS n z : ℂ) - 1 := by rw [sC]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  simp
  field_simp
  ring

theorem fsR (i j k l : Fin n) (z : Fin n → ℂ) : chernR n (fsG n) (fsInv n) i j k l z =
    fsG n i j z * fsG n k l z + fsG n i l z * fsG n k j z := by
  have h0 := sNe z
  have e1 : wBarDeriv l (fsG n i j) = fun w =>
      -(w l * fsG n i j w + w j * fsG n i l w) * (fsS n w : ℂ)⁻¹ :=
    funext fun w => (WG l i j w).wb
  have e2 := ((((HasW.coord l).mul (WG k i j z)).add
    ((HasW.coord j).mul (WG k i l z))).neg.mul ((WS k z).inv h0)).w
  have c := contr (G := fun a b => fsG n a b z) (H := fun a b => fsInv n a b z)
    (fun a b => GI a b z)
  unfold chernR
  rw [e1, e2]
  have e3 : ∑ p, ∑ q, fsInv n q p z * wDeriv k (fsG n i q) z * wBarDeriv l (fsG n p j) z =
      (fsS n z : ℂ)⁻¹ ^ 2 * (starRingEnd ℂ (z k) * z l *
          (∑ p, ∑ q, fsInv n q p z * fsG n i q z * fsG n p j z)
        + starRingEnd ℂ (z k) * z j * (∑ p, ∑ q, fsInv n q p z * fsG n i q z * fsG n p l z)
        + starRingEnd ℂ (z i) * z l * (∑ p, ∑ q, fsInv n q p z * fsG n k q z * fsG n p j z)
        + starRingEnd ℂ (z i) * z j * (∑ p, ∑ q, fsInv n q p z * fsG n k q z * fsG n p l z)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(WG k i q z).w, (WG l p j z).wb]
    ring
  rw [e3, c, c, c, c]
  linear_combination (-fsG n i j z) * gE k l z - fsG n i l z * gE k j z

lemma cS : ContDiff ℝ 2 (fsS n) := by
  unfold fsS
  exact contDiff_const.add (ContDiff.sum fun k _ => (contDiff_apply ℝ ℂ k).norm_sq ℝ)

lemma cG (i j : Fin n) : ContDiff ℝ 2 (fsG n i j) := by
  have h : ContDiff ℝ 2 (fun w => (fsS n w : ℂ)) := Complex.ofRealCLM.contDiff.comp cS
  have hc : ∀ k : Fin n, ContDiff ℝ 2 (fun w : Fin n → ℂ => w k) := fun k => contDiff_apply ℝ ℂ k
  have hcc : ∀ k : Fin n, ContDiff ℝ 2 (fun w : Fin n → ℂ => starRingEnd ℂ (w k)) :=
    fun k => Complex.conjCLE.contDiff.comp (hc k)
  have hi : ContDiff ℝ 2 (fun w => (fsS n w : ℂ)⁻¹) := h.inv sNe
  rw [show fsG n i j = _ from funext (gE i j)]
  exact (contDiff_const.mul hi).sub (((hcc i).mul (hc j)).mul (hi.pow 2))

theorem famR (c : ℝ) (i j k l : Fin n) (z : Fin n → ℂ) :
    chernR n (confG n (fun w => c * Real.log (fsS n w)) (fsG n))
      (confInv n (fun w => c * Real.log (fsS n w)) (fsInv n)) i j k l z =
    ((fsS n z ^ c : ℝ) : ℂ) * (((1 - c : ℝ) : ℂ) * fsG n i j z * fsG n k l z
      + fsG n i l z * fsG n k j z) := by
  have h0 := sNe z
  rw [conf _ _ _ i j k l z (contDiff_const.mul (cS.log fun w => (sPos w).ne')) cG
    (fun a b w => GI a b w), fsR]
  have e1 : wBarDeriv l (fun w : Fin n → ℂ => ((c * Real.log (fsS n w) : ℝ) : ℂ)) =
      fun w => (c : ℂ) * ((fsS n w : ℂ)⁻¹ * w l) := by
    funext w
    have := ((HasW.const (c:ℂ)).mul (WL l w)).wb
    simpa using this
  have e2 := ((HasW.const (c:ℂ)).mul (((WS k z).inv h0).mul (HasW.coord l))).w
  rw [e1, e2, Real.rpow_def_of_pos (sPos z), mul_comm (Real.log _) c]
  generalize Real.exp (c * Real.log (fsS n z)) = E
  push_cast
  linear_combination ((E : ℂ) * c * fsG n i j z) * gE k l z

lemma expS (z : Fin n → ℂ) : (Real.exp (2 * Real.log (fsS n z)) : ℂ) = (fsS n z : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow]
  congr 1
  rw [two_mul, Real.exp_add, Real.exp_log (sPos z)]; ring

theorem ccnR (i j k l : Fin n) (z : Fin n → ℂ) : chernR n (ccnG n) (ccnInv n) i j k l z =
    (fsS n z : ℂ) ^ 2 * (fsG n i l z * fsG n k j z - fsG n i j z * fsG n k l z) := by
  have e1 : ccnG n = confG n (fun w => 2 * Real.log (fsS n w)) (fsG n) := by
    funext i j z; unfold ccnG confG; rw [expS]
  have e2 : ccnInv n = confInv n (fun w => 2 * Real.log (fsS n w)) (fsInv n) := by
    funext i j z; unfold ccnInv confInv; rw [Real.exp_neg, Complex.ofReal_inv, expS]
  rw [e1, e2, famR]
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  ring

lemma ccnE (i j : Fin n) (z : Fin n → ℂ) : ccnG n i j z =
    (if i = j then 1 else 0) * (fsS n z : ℂ) - starRingEnd ℂ (z i) * z j := by
  have h0 := sNe z
  unfold ccnG fsG
  split_ifs <;> field_simp <;> ring

lemma ccnSum (z v : Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, ccnG n a b z * v a * starRingEnd ℂ (v b)) =
    (fsS n z : ℂ) * (∑ a, v a * starRingEnd ℂ (v a)) -
     (∑ a, starRingEnd ℂ (z a) * v a) * starRingEnd ℂ (∑ a, starRingEnd ℂ (z a) * v a) := by
  rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (fsS n z : ℂ) * (v a * starRingEnd ℂ (v a)) =
      ∑ b, (if a = b then 1 else 0) * (fsS n z : ℂ) * v a * starRingEnd ℂ (v b) := by
    simp [mul_assoc]
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ccnE, map_mul, Complex.conj_conj]
  ring

lemma sq (v : Fin n → ℂ) : ∑ a, v a * starRingEnd ℂ (v a) = ((∑ a : Fin n, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma lower (z v : Fin n → ℂ) : (∑ a : Fin n, ‖v a‖ ^ 2) ≤
    (∑ a : Fin n, ∑ b : Fin n, ccnG n a b z * v a * starRingEnd ℂ (v b)).re := by
  rw [ccnSum, sq, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ a, starRingEnd ℂ (z a) * v a‖ ≤ ∑ a, ‖z a‖ * ‖v a‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖z a‖) (fun a => ‖v a‖)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold fsS
  nlinarith

lemma radial (z : Fin n → ℂ) : (∑ a : Fin n, ∑ b : Fin n, ccnG n a b z * z a * starRingEnd ℂ (z b))
    = ((∑ a : Fin n, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
  have : ∑ a, starRingEnd ℂ (z a) * z a = ((∑ a : Fin n, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sq]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [ccnSum, sq, this, Complex.conj_ofReal]
  unfold fsS
  push_cast
  ring

lemma holo (z v : Fin n → ℂ) : (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
    chernR n (ccnG n) (ccnInv n) a b p q z * v a * starRingEnd ℂ (v b) * v p *
      starRingEnd ℂ (v q)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← self_eq_neg]
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ccnR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  ring

lemma ric (k l : Fin n) (z : Fin n → ℂ) : chernRic n (ccnG n) (ccnInv n) k l z =
    ((1 - (n : ℝ) : ℝ) : ℂ) * fsG n k l z := by
  have h0 := sNe z
  have c := contr (G := fun a b => fsG n a b z) (H := fun a b => fsInv n a b z)
    (fun a b => GI a b z) k l
  have t : ∑ i : Fin n, ∑ j : Fin n, fsG n i j z * fsInv n j i z = n := by
    simp [GI]
  have : chernRic n (ccnG n) (ccnInv n) k l z =
      (∑ p, ∑ q, fsInv n q p z * fsG n k q z * fsG n p l z) -
      (∑ i : Fin n, ∑ j : Fin n, fsG n i j z * fsInv n j i z) * fsG n k l z := by
    unfold chernRic
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [ccnR]
    unfold ccnInv
    have h2 : ((fsS n z : ℂ) ^ 2)⁻¹ * (fsS n z : ℂ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h0)
    linear_combination (fsInv n q p z *
      (fsG n p l z * fsG n k q z - fsG n p q z * fsG n k l z)) * h2
  rw [this, c, t]
  push_cast
  ring

lemma nonK (i j k : Fin n) (z : Fin n → ℂ) :
    wDeriv k (ccnG n i j) z - wDeriv i (ccnG n k j) z = 2 * (fsS n z : ℂ) *
      (starRingEnd ℂ (z k) * fsG n i j z - starRingEnd ℂ (z i) * fsG n k j z) := by
  have h0 := sNe z
  have W : ∀ i j k : Fin n, wDeriv k (ccnG n i j) z =
      (if i = j then 1 else 0) * starRingEnd ℂ (z k)
        - starRingEnd ℂ (z i) * (if k = j then 1 else 0) := by
    intro i j k
    have e : ccnG n i j = fun w => (if i = j then 1 else 0) * (fsS n w : ℂ) +
      -(starRingEnd ℂ (w i) * w j) := by
      funext w; rw [ccnE]; ring
    rw [e, (((HasW.const _).mul (WS k z)).add ((HasW.coord i).conj.mul (HasW.coord j)).neg).w,
      map_zero]
    ring
  rw [W, W]
  unfold fsG
  split_ifs <;> field_simp <;> ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_387360.main := by
  refine ⟨fun n i j k z v => ⟨?_, GI i k z, ?_, lower z v, radial z⟩,
    fun n f g ginv i j k l z hf hg h => conf f g ginv i j k l z hf hg h,
    fun n c i j k l z => ⟨fsR i j k l z, famR c i j k l z⟩,
    fun n i j k l z v => ⟨ccnR i j k l z, holo z v, ric k l z⟩,
    fun n hn => ⟨?_, ?_, nonK, ?_⟩, ?_⟩
  · have h0 := sNe z
    have e : wDeriv i (fun w => (Real.log (fsS n w) : ℂ)) =
        fun w => (fsS n w : ℂ)⁻¹ * starRingEnd ℂ (w i) := funext fun w => (WL i w).w
    rw [e, (((WS j z).inv h0).mul (HasW.coord i).conj).wb, gE]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h, Ne.symm h]; ring
  · unfold fsG
    by_cases h : i = j
    · simp [h, mul_comm]
    · simp [h, Ne.symm h, mul_comm]
  · rw [ccnR]; simp [fsG, fsS]
  · rw [ccnR, ccnR]; simp [fsG, fsS]; try norm_num
  · rw [nonK]
    have h0 := sNe (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ))
    have h1 : (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) ⟨0, by omega⟩ = 0 := by
      simp [Pi.single_apply]
    rw [h1, gE, h1]
    simp [h0]
  · intro i j k l z
    rw [ccnR, Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim k 0,
      Subsingleton.elim l 0]
    ring
