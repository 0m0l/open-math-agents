import OMAStatements.S_mo_223384
import Mathlib

open Set Matrix
open scoped unitInterval

noncomputable section

namespace DiskMatrices

private abbrev Disk := ↥(Metric.ball (0 : ℂ) 1)
private abbrev X := StoneCech Disk
private abbrev A := ContinuousMap X ℂ

private theorem avoidZero (f : ContinuousMap X (ℝ × ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ContinuousMap X (ℝ × ℂ), (∀ x, g x ≠ 0) ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  let e : ℂ ≃ₜ Disk := Homeomorph.unitBall
  let F : ℂ → ℝ × ℂ := fun z => f (stoneCechUnit (e z))
  have hF : Continuous F :=
    f.continuous.comp (continuous_stoneCechUnit.comp e.continuous)
  let r : ℝ := ε / 3
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨s, hs, hsf, -⟩ :=
    hF.exists_contDiff_approx 1 (ε := fun _ => r) continuous_const (fun _ => hr)
  have hd : Dense (range s)ᶜ := hs.dense_compl_range_of_finrank_lt_finrank (by
    simp [Module.finrank_prod, Complex.finrank_real_complex])
  obtain ⟨v, hv, hvb⟩ := hd.inter_open_nonempty (Metric.ball 0 r) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hr⟩
  have hvn : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv' : v ∉ range s := hvb
  let w : Disk → ℝ × ℂ := fun z => s (e.symm z) - v
  have hwc : Continuous w := (hs.continuous.comp e.symm.continuous).sub continuous_const
  have hwp (z : Disk) : 0 < ‖w z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hv' ⟨e.symm z, h⟩))
  let G : Disk → ℝ × ℂ := fun z => (max 1 (r / ‖w z‖)) • w z
  have hG : Continuous G :=
    (continuous_const.max (continuous_const.div hwc.norm fun z => (hwp z).ne')).smul hwc
  have hgn (z : Disk) : r ≤ ‖G z‖ := by
    have hm : 0 ≤ max 1 (r / ‖w z‖) := zero_le_one.trans (le_max_left _ _)
    change r ≤ ‖max 1 (r / ‖w z‖) • w z‖
    rw [norm_smul, Real.norm_of_nonneg hm]
    calc
      r = r / ‖w z‖ * ‖w z‖ := (div_mul_cancel₀ _ (hwp z).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hgw (z : Disk) : dist (G z) (w z) ≤ r := by
    rw [dist_eq_norm]
    change ‖max 1 (r / ‖w z‖) • w z - w z‖ ≤ r
    have he : max 1 (r / ‖w z‖) • w z - w z = (max 1 (r / ‖w z‖) - 1) • w z := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    by_cases h : r / ‖w z‖ ≤ 1
    · simp [max_eq_left h, hr.le]
    · rw [max_eq_right (le_of_not_ge h), sub_mul, div_mul_cancel₀ _ (hwp z).ne', one_mul]
      linarith [norm_nonneg (w z)]
  have hwf (z : Disk) : dist (w z) (f (stoneCechUnit z)) ≤ r + r := by
    have h := hsf (e.symm z)
    change dist (s (e.symm z)) (f (stoneCechUnit (e (e.symm z)))) < r at h
    rw [e.apply_symm_apply] at h
    apply (dist_triangle _ (s (e.symm z)) _).trans
    have hh : dist (w z) (s (e.symm z)) = ‖v‖ := by
      rw [dist_eq_norm]
      change ‖s (e.symm z) - v - s (e.symm z)‖ = ‖v‖
      rw [sub_sub_cancel_left, norm_neg]
    rw [hh]
    linarith
  let E : Disk → ℝ × ℂ := fun z => G z - f (stoneCechUnit z)
  have hE (z : Disk) : E z ∈ Metric.closedBall 0 ε := by
    change dist (E z) 0 ≤ ε
    rw [dist_zero_right]
    change ‖G z - f (stoneCechUnit z)‖ ≤ ε
    rw [← dist_eq_norm]
    have h := (dist_triangle (G z) (w z) (f (stoneCechUnit z))).trans
      (add_le_add (hgw z) (hwf z))
    dsimp [r] at h
    linarith
  let B := ↥(Metric.closedBall (0 : ℝ × ℂ) ε)
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let E' : Disk → B := fun z => ⟨E z, hE z⟩
  have hE' : Continuous E' :=
    (hG.sub (f.continuous.comp continuous_stoneCechUnit)).subtype_mk _
  let d : X → B := stoneCechExtend hE'
  have hc : Continuous d := continuous_stoneCechExtend hE'
  let g : ContinuousMap X (ℝ × ℂ) :=
    ⟨fun x => f x + (d x : ℝ × ℂ), f.continuous.add (continuous_subtype_val.comp hc)⟩
  have hgd (z : Disk) : g (stoneCechUnit z) = G z := by
    change f (stoneCechUnit z) + (d (stoneCechUnit z) : ℝ × ℂ) = G z
    dsimp only [d]
    rw [stoneCechExtend_stoneCechUnit]
    change f (stoneCechUnit z) + (G z - f (stoneCechUnit z)) = G z
    abel
  have hclosed : IsClosed {x : X | r ≤ ‖g x‖} :=
    isClosed_le continuous_const g.continuous.norm
  have hall : ∀ x : X, x ∈ {x : X | r ≤ ‖g x‖} := by
    have hsub : range (stoneCechUnit : Disk → X) ⊆ {x : X | r ≤ ‖g x‖} := by
      rintro _ ⟨z, rfl⟩
      change r ≤ ‖g (stoneCechUnit z)‖
      rw [hgd]
      exact hgn z
    have h := closure_minimal hsub hclosed
    rw [denseRange_stoneCechUnit.closure_range] at h
    exact fun x => h (mem_univ x)
  refine ⟨g, fun x hz => ?_, fun x => ?_⟩
  · have hh : r ≤ ‖g x‖ := hall x
    rw [hz, norm_zero] at hh
    exact hr.not_ge hh
  · rw [dist_eq_norm]
    change ‖f x + (d x : ℝ × ℂ) - f x‖ ≤ ε
    have he := (d x).property
    rw [Metric.mem_closedBall, dist_zero_right] at he
    simpa using he

private abbrev J {R : Type*} [Monoid R] [TopologicalSpace R] (a b : R) : Prop :=
  JoinedIn {x | IsUnit x} a b

private theorem joinedMap {R S : Type*} [Monoid R] [Monoid S]
    [TopologicalSpace R] [TopologicalSpace S] {a b : R} (h : J a b)
    {f : R → S} (hf : Continuous f) (hu : ∀ x, IsUnit x → IsUnit (f x)) :
    J (f a) (f b) := by
  apply (h.map hf).mono
  rintro _ ⟨x, hx, rfl⟩
  exact hu x hx

private theorem joinedMul {R : Type*} [Monoid R] [TopologicalSpace R] [ContinuousMul R]
    {a b c d : R} (h : J a b) (k : J c d) : J (a * c) (b * d) :=
  ⟨h.somePath.mul k.somePath, fun t => (h.somePath_mem t : IsUnit _).mul (k.somePath_mem t)⟩

private theorem perturbMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (hM : IsUnit M) {p q : ι} (hpq : p ≠ q) :
    ∃ N : Matrix ι ι A, J M N ∧ ∀ x : X, ((N q q x).im, N p q x) ≠ (0 : ℝ × ℂ) := by
  let R : A := ⟨fun x => ((M q q x).re : ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (M q q).continuous)⟩
  let imPart : ContinuousMap (ℝ × ℂ) ℂ :=
    ⟨fun z => (z.1 : ℂ) * Complex.I,
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const⟩
  let offPart : ContinuousMap (ℝ × ℂ) ℂ := ⟨Prod.snd, continuous_snd⟩
  let f : ContinuousMap X (ℝ × ℂ) :=
    ⟨fun x => ((M q q x).im, M p q x),
      (Complex.continuous_im.comp (M q q).continuous).prodMk (M p q).continuous⟩
  let H (g : ContinuousMap X (ℝ × ℂ)) : Matrix ι ι A :=
    Matrix.of fun i j =>
      if i = q ∧ j = q then R + imPart.comp g
      else if i = p ∧ j = q then offPart.comp g else M i j
  have hc : Continuous H := by
    apply continuous_matrix
    intro i j
    by_cases h : i = q ∧ j = q
    · simp only [H, of_apply, if_pos h]
      have hR : Continuous (fun z : A => R + z) := continuous_const.add continuous_id
      exact hR.comp (ContinuousMap.continuous_postcomp (X := X) imPart)
    · by_cases k : i = p ∧ j = q
      · simpa only [H, of_apply, if_neg h, if_pos k] using
          ContinuousMap.continuous_postcomp (X := X) offPart
      · simpa only [H, of_apply, if_neg h, if_neg k] using
          (continuous_const : Continuous fun _ : ContinuousMap X (ℝ × ℂ) => M i j)
  have hH : H f = M := by
    ext i j x
    by_cases h : i = q ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [H, of_apply, and_self, if_true]
      change _ + _ * Complex.I = _
      exact Complex.re_add_im (M j j x)
    · by_cases k : i = p ∧ j = q
      · obtain ⟨rfl, rfl⟩ := k
        simp [H, hpq, offPart, f]
      · simp [H, h, k]
  have hopen : IsOpen {g : ContinuousMap X (ℝ × ℂ) | IsUnit (H g)} := by
    simpa only [Set.preimage_ofPred_eq, ← Matrix.isUnit_iff_isUnit_det] using
      (Units.isOpen (R := A)).preimage hc.matrix_det
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (show IsUnit (H f) by rwa [hH]))
  obtain ⟨g, hg, hdist⟩ := avoidZero f (show 0 < δ / 2 by positivity)
  have hdist' : ‖g - f‖ ≤ δ / 2 := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_le (by positivity)).2 hdist
  let line := fun t : ℝ => f + t • (g - f)
  have hl : J (H f) (H g) := by
    apply JoinedIn.ofLine (f := fun t => H (line t))
    · exact (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    · apply congrArg H
      apply ContinuousMap.ext
      intro x
      simp [line, ContinuousMap.smul_apply]
    · simp [line]
    · rintro _ ⟨t, ht, rfl⟩
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖f + t • (g - f) - f‖ < δ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc
        t * ‖g - f‖ ≤ 1 * (δ / 2) :=
          mul_le_mul ht.2 hdist' (norm_nonneg _) zero_le_one
        _ < δ := by linarith
  refine ⟨H g, hH ▸ hl, fun x => ?_⟩
  have hdiag : H g q q x = ((M q q x).re : ℂ) + ((g x).1 : ℂ) * Complex.I := by
    simp [H, R, imPart]
  have hoff : H g p q x = (g x).2 := by simp [H, hpq, offPart]
  rw [hdiag, hoff]
  simpa [Complex.mul_im, Complex.add_im] using hg x

private theorem pivot (a b : A) (h : ∀ x : X, ((a x).im, b x) ≠ (0 : ℝ × ℂ)) :
    ∃ c : A, J (a + c * b) 1 := by
  let d : X → ℝ := fun x => Complex.normSq (b x) + (a x).im ^ 2
  have hd : Continuous d := (Complex.continuous_normSq.comp b.continuous).add
    ((Complex.continuous_im.comp a.continuous).pow 2)
  have hdp (x : X) : 0 < d x := by
    by_cases hi : (a x).im = 0
    · have hb : b x ≠ 0 := fun hb => h x (by simp [hi, hb])
      exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hb) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_ne_zero hi)
  let r : X → ℝ := fun x => (1 - (a x).re) / d x
  have hr : Continuous r := (continuous_const.sub (Complex.continuous_re.comp a.continuous)).div
    hd (fun x => (hdp x).ne')
  let c : A := ⟨fun x => (r x : ℂ) * (starRingEnd ℂ) (b x),
    (Complex.continuous_ofReal.comp hr).mul (Complex.continuous_conj.comp b.continuous)⟩
  let u := a + c * b
  have hu (x : X) : u x = a x + ((r x * Complex.normSq (b x) : ℝ) : ℂ) := by
    change a x + ((r x : ℂ) * (starRingEnd ℂ) (b x)) * b x = _
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) (b x)), Complex.mul_conj, Complex.ofReal_mul]
  have hui (x : X) : (u x).im = (a x).im := by rw [hu]; simp
  have hu1 (x : X) (hi : (a x).im = 0) : u x = 1 := by
    have hh : r x * Complex.normSq (b x) = 1 - (a x).re := by
      have he : d x = Complex.normSq (b x) := by simp [d, hi]
      change (1 - (a x).re) / d x * Complex.normSq (b x) = _
      rw [← he, div_mul_cancel₀ _ (hdp x).ne']
    apply Complex.ext
    · rw [hu, hh]
      simp
    · simpa [hui] using hi
  refine ⟨c, ?_⟩
  apply JoinedIn.ofLine (f := fun t : ℝ => (1 - t) • u + t • (1 : A))
  · exact ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).continuousOn
  · simp [u]
  · simp
  · rintro _ ⟨t, -, rfl⟩
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).2
    intro x hz
    change (1 - t) • u x + t • (1 : ℂ) = 0 at hz
    by_cases ht : 1 - t = 0
    · have ht' : t = 1 := by linarith
      simp [ht'] at hz
    · have hi : (1 - t) * (a x).im = 0 := by
        simpa [Complex.smul_im, hui, smul_eq_mul] using congrArg Complex.im hz
      have he : u x = 1 := hu1 x ((mul_eq_zero.mp hi).resolve_left ht)
      rw [he, ← add_smul] at hz
      simp at hz

private theorem continuousBlocks {Y m n : Type*} [TopologicalSpace Y]
    {a : Y → Matrix m m A} {b : Y → Matrix m n A}
    {c : Y → Matrix n m A} {d : Y → Matrix n n A}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => fromBlocks (a t) (b t) (c t) (d t)) := by
  apply continuous_matrix
  rintro (i | i) (j | j)
  · exact ha.matrix_elem i j
  · exact hb.matrix_elem i j
  · exact hc.matrix_elem i j
  · exact hd.matrix_elem i j

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem lowerJoin (C : Matrix n m A) :
    J (1 : Matrix (m ⊕ n) (m ⊕ n) A) (fromBlocks 1 0 C 1) := by
  apply JoinedIn.ofLine (f := fun t : ℝ => fromBlocks 1 0 (t • C) 1)
  · exact (continuousBlocks continuous_const continuous_const
      (continuous_id.smul continuous_const) continuous_const).continuousOn
  · simp [zero_smul ℝ, fromBlocks_one]
  · simp
  · rintro _ ⟨t, -, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp)

private theorem upperJoin (B : Matrix m n A) :
    J (1 : Matrix (m ⊕ n) (m ⊕ n) A) (fromBlocks 1 B 0 1) := by
  apply JoinedIn.ofLine (f := fun t : ℝ => fromBlocks 1 (t • B) 0 1)
  · exact (continuousBlocks continuous_const (continuous_id.smul continuous_const)
      continuous_const continuous_const).continuousOn
  · simp [zero_smul ℝ, fromBlocks_one]
  · simp
  · rintro _ ⟨t, -, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp)

private theorem blockJoin {M M' : Matrix m m A} {N N' : Matrix n n A}
    (hM : J M M') (hN : J N N') :
    J (fromBlocks M 0 0 N) (fromBlocks M' 0 0 N') := by
  let f (z : Matrix m m A × Matrix n n A) := fromBlocks z.1 0 0 z.2
  have hc : Continuous f :=
    continuousBlocks continuous_fst continuous_const continuous_const continuous_snd
  apply ((hM.prod hN).map hc).mono
  rintro _ ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hP).mul ((Matrix.isUnit_iff_isUnit_det _).1 hQ)

private theorem schurJoin (P : Matrix m m A) (B : Matrix m n A)
    (C : Matrix n m A) (D : Matrix n n A) (h : IsUnit (fromBlocks P B C D))
    (hD : J D 1) :
    ∃ S : Matrix m m A, IsUnit S ∧ J (fromBlocks P B C D) (fromBlocks S 0 0 1) := by
  let : Invertible D := Classical.choice (IsUnit.nonempty_invertible hD.source_mem)
  let S := P - B * ⅟D * C
  have hs : IsUnit S := by
    have hh := (Matrix.isUnit_iff_isUnit_det _).1 h
    rw [det_fromBlocks₂₂] at hh
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hh)
  refine ⟨S, hs, ?_⟩
  rw [fromBlocks_eq_of_invertible₂₂]
  have hmid := blockJoin (JoinedIn.refl (show S ∈ {x | IsUnit x} from hs)) hD
  simpa only [one_mul, mul_one] using
    joinedMul (joinedMul (upperJoin (B * ⅟D)).symm hmid) (lowerJoin (⅟D * C)).symm

end Blocks

private def singletonMatrix (a : A) : Matrix (Fin 1) (Fin 1) A :=
  diagonal fun _ => a

private theorem scaleDown {m : Type*} [Fintype m] [DecidableEq m]
    (i : m) (M : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) A) (hM : IsUnit M) :
    ∃ S : Matrix m m A, IsUnit S ∧ J M (fromBlocks S 0 0 (1 : Matrix (Fin 1) (Fin 1) A)) := by
  let p : m ⊕ Fin 1 := Sum.inl i
  let q : m ⊕ Fin 1 := Sum.inr 0
  obtain ⟨N, hMN, hn⟩ := perturbMatrix M hM (p := p) (q := q) (by simp [p, q])
  obtain ⟨c, hc⟩ := pivot (N q q) (N p q) hn
  let C : Matrix (Fin 1) m A := Matrix.of fun _ j => if j = i then c else 0
  let Q := fromBlocks 1 0 C 1 * N
  have hNQ : J N Q := by
    simpa only [one_mul] using joinedMul (lowerJoin C) (JoinedIn.refl hMN.target_mem)
  have he : Q q q = N q q + c * N p q := by
    simp [Q, p, q, C, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
  have hd : J Q.toBlocks₂₂ (1 : Matrix (Fin 1) (Fin 1) A) := by
    have h := joinedMap hc (f := singletonMatrix)
      (continuous_id.matrix_diagonal.comp (continuous_pi fun _ => continuous_id))
      (fun a ha => (Matrix.isUnit_iff_isUnit_det _).2 (by simpa [singletonMatrix, det_fin_one]))
    have ha : singletonMatrix (N q q + c * N p q) = Q.toBlocks₂₂ := by
      apply Matrix.ext
      intro j k
      have hj : j = 0 := Subsingleton.elim _ _
      have hk : k = 0 := Subsingleton.elim _ _
      subst j
      subst k
      simpa [singletonMatrix, Matrix.toBlocks₂₂, q] using he.symm
    rw [ha] at h
    exact h
  obtain ⟨S, hS, hQS⟩ := schurJoin Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂
    (by simpa only [fromBlocks_toBlocks] using (show IsUnit Q from hNQ.target_mem)) hd
  rw [fromBlocks_toBlocks] at hQS
  exact ⟨S, hS, hMN.trans (hNQ.trans hQS)⟩

private def diagAt {n : Type*} [DecidableEq n] (i : n) (u : A) : Matrix n n A :=
  diagonal fun j => if j = i then u else 1

private theorem blockDiagAt {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (u : A) :
    fromBlocks (diagAt i u) 0 0 (1 : Matrix n n A) = diagAt (Sum.inl i : m ⊕ n) u := by
  apply Matrix.ext
  rintro (j | j) (k | k) <;> simp [diagAt, diagonal_apply, Matrix.one_apply]

private theorem reindexDiag {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (i : m) (u : A) :
    reindexRingEquiv A e (diagAt i u) = diagAt (e i) u := by
  apply Matrix.ext
  intro j k
  change diagAt i u (e.symm j) (e.symm k) = diagAt (e i) u j k
  simp [diagAt, diagonal_apply, Equiv.symm_apply_eq]

private theorem joinedReindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    {M N : Matrix m m A} (h : J M N) :
    J (reindexRingEquiv A e M) (reindexRingEquiv A e N) :=
  joinedMap h (continuous_matrix fun i j => continuous_id.matrix_elem (e.symm i) (e.symm j))
    (fun _ hm => hm.map (reindexRingEquiv A e).toMonoidHom)

private theorem reduceToScalar (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hM : IsUnit M) : ∃ u : Aˣ, J M (diagAt 0 (u : A)) := by
  induction n with
  | zero =>
    change Matrix (Fin 1) (Fin 1) A at M
    have hu : IsUnit (M 0 0) := by
      simpa only [det_fin_one] using (Matrix.isUnit_iff_isUnit_det M).1 hM
    obtain ⟨u, hu⟩ := hu
    have he : M = diagAt 0 (u : A) := by
      apply Matrix.ext
      intro i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      simpa [diagAt] using hu.symm
    refine ⟨u, ?_⟩
    rw [← he]
    exact JoinedIn.refl hM
  | succ n ih =>
    let e : (Fin (n + 1) ⊕ Fin 1) ≃ Fin (n + 2) := finSumFinEquiv
    let N := reindexRingEquiv A e.symm M
    obtain ⟨S, hS, hNS⟩ := scaleDown 0 N (hM.map (reindexRingEquiv A e.symm).toMonoidHom)
    obtain ⟨u, hu⟩ := ih S hS
    have hDiag : J N (diagAt (Sum.inl (0 : Fin (n + 1)) : Fin (n + 1) ⊕ Fin 1) (u : A)) := by
      rw [← blockDiagAt]
      exact hNS.trans (blockJoin hu (JoinedIn.refl (show IsUnit (1 : Matrix (Fin 1) (Fin 1) A)
        from isUnit_one)))
    have hz : e (Sum.inl (0 : Fin (n + 1))) = 0 := by
      apply Fin.ext
      rfl
    have hr := joinedReindex e hDiag
    rw [reindexDiag, hz] at hr
    change J (reindexRingEquiv A e (reindexRingEquiv A e.symm M)) _ at hr
    rw [← symm_reindexRingEquiv, RingEquiv.apply_symm_apply] at hr
    exact ⟨u, hr⟩

end DiskMatrices

open DiskMatrices in
theorem OMA.solution : type_of% @OMA.S_mo_223384.main := by
  change ∀ (n : ℕ) (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) A)ˣ), _
  intro n g
  obtain ⟨u, hu⟩ := reduceToScalar n g.val g.isUnit
  refine ⟨u, 0, ?_⟩
  have h := blockJoin hu (JoinedIn.refl (show IsUnit (1 : Matrix (Fin 0) (Fin 0) A)
    from isUnit_one))
  rw [blockDiagAt] at h
  let p := h.symm.somePath
  exact (isConnected_range p.continuous).isPreconnected.subset_connectedComponentIn
    ⟨0, p.source⟩ (by rintro _ ⟨t, rfl⟩; exact h.symm.somePath_mem t) ⟨1, p.target⟩
