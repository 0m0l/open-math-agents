import OMAStatements.S_mo_97747
import Mathlib
open Set Metric Filter Topology
open OMA.S_mo_97747
namespace OMA_Helpers
noncomputable section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]

lemma extendH (e : OpenPartialHomeomorph M (Model n)) (h : Model n ≃ₜ Model n)
    (K : Set (Model n)) (hc : IsCompact K) (hk : K ⊆ e.target)
    (hf : ∀ y ∉ K, h y = y) :
    ∃ H : M ≃ₜ M, (∀ x ∈ e.source, H x = e.symm (h (e x))) ∧
      ∀ x ∉ e.symm '' K, H x = x := by
  classical
  have maps (y) (hy : y ∈ e.target) : h y ∈ e.target := by
    by_contra hn
    have := h.injective (hf (h y) (mt (@hk _) hn))
    exact hn (this.symm ▸ hy)
  let g := fun x => if x ∈ e.source then e.symm (h (e x)) else x
  have fixed (x) (hx : x ∉ e.symm '' K) : g x = x := by
    unfold g
    split
    next hs => rw [hf _ (fun he => hx ⟨_, he, e.left_inv hs⟩), e.left_inv hs]
    next => rfl
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ e.source
    · apply ((e.symm.continuousAt (maps _ (e.map_source hx))).comp (f := h ∘ e)
        (h.continuous.continuousAt.comp (f := e) (e.continuousAt hx))).congr
      filter_upwards [e.open_source.mem_nhds hx] with y hy using (if_pos hy).symm
    · apply continuousAt_id.congr
      have ho := (hc.image_of_continuousOn (e.symm.continuousOn.mono hk)).isClosed.isOpen_compl
      filter_upwards [ho.mem_nhds (show x ∉ e.symm '' K from by
        rintro ⟨y, hy, rfl⟩
        exact hx (e.map_target (hk hy)))] with y hy using (fixed y hy).symm
  have gs (x) (hx : x ∈ e.source) : g x ∈ e.source := by
    simpa [g, hx] using e.map_target (maps _ (e.map_source hx))
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      by_cases hx : x ∈ e.source
      · have hy : y ∈ e.source := by
          by_contra hn
          have := gs x hx
          rw [he, show g y = y from if_neg hn] at this
          contradiction
        exact e.injOn hx hy (h.injective (e.symm.injOn (maps _ (e.map_source hx))
          (maps _ (e.map_source hy)) (by simpa only [g, if_pos hx, if_pos hy] using he)))
      · by_cases hy : y ∈ e.source
        · have := gs y hy
          rw [← he, show g x = x from if_neg hx] at this
          contradiction
        simpa [g, hx, hy] using he
    · intro x
      by_cases hx : x ∈ e.source
      · have hy : h.symm (e x) ∈ e.target := by
          by_contra hn
          have hh := hf _ (mt (@hk _) hn)
          rw [h.apply_symm_apply] at hh
          exact hn (hh ▸ e.map_source hx)
        exact ⟨e.symm (h.symm (e x)), by
          simp only [g, if_pos (e.map_target hy), e.right_inv hy, h.apply_symm_apply, e.left_inv hx]⟩
      exact ⟨x, if_neg hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cg,
    fun x hx => if_pos hx, fixed⟩

lemma bump (z v : Model n) (hv : ‖v‖ < 1) (r : ℝ) :
    ∃ h : Model n ≃ₜ Model n, ∀ y, h y = y + max (r - dist y z) 0 • v := by
  let g := fun y => y + max (r - dist y z) 0 • v
  let L := ContinuousLinearEquiv.refl ℝ (Model n)
  have ha : ApproximatesLinearOn g L.toContinuousLinearMap univ ‖v‖₊ := by
    intro x _ y _
    change ‖g x - g y - (x - y)‖ ≤ ‖v‖ * ‖x - y‖
    unfold g
    rw [show ∀ a b : Model n, x + a - (y + b) - (x - y) = a - b from
      fun a b => by abel, ← sub_smul, norm_smul, mul_comm, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    have := abs_dist_sub_le x y z
    cases le_total 0 (r - dist x z) <;> cases le_total 0 (r - dist y z) <;> grind
  have hl : Subsingleton (Model n) ∨ ‖v‖₊ < ‖L.symm.toContinuousLinearMap‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (Model n)
    · exact Or.inl ‹_›
    · right
      simpa [L, ← NNReal.coe_lt_coe] using hv
  exact ⟨ha.toHomeomorph g hl, fun _ => rfl⟩

variable {X : Type*} [TopologicalSpace X]

def Good (f : X → ℝ) (U : Set X) (g : X ≃ₜ X) :=
  (∀ x ∉ U, g x = x) ∧ ∀ x, g x = x ∨ f (g x) < f x

lemma Good.le {f : X → ℝ} {U} {g} (h : Good f U g) (x) : f (g x) ≤ f x :=
  (h.2 x).elim (fun e => le_of_eq (congrArg f e)) le_of_lt

lemma descend (f : X → ℝ) (cf : Continuous f) (U : Set X) (a b : ℝ)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (h : ∀ x ∈ f ⁻¹' Icc a b, ∃ g, Good f U g ∧ f (g x) < f x) :
    ∃ g : X ≃ₜ X, (∀ x ∉ U, g x = x) ∧ ∀ x, f x ≤ b → f (g x) < a := by
  let P := fun s : Set X => ∃ g, Good f U g ∧ ∀ x ∈ s, f (g x) < f x
  have hp : P (f ⁻¹' Icc a b) := by
    refine hc.induction_on (p := P) ⟨Homeomorph.refl X,
      ⟨fun _ _ => rfl, fun _ => .inl rfl⟩, by simp⟩ ?_ ?_ ?_
    · rintro s t st ⟨g, hg, ht⟩
      exact ⟨g, hg, fun x hx => ht x (st hx)⟩
    · rintro s t ⟨g,hg,gs⟩ ⟨k,hk,kt⟩
      refine ⟨g.trans k, ⟨fun x hx => by simp [hg.1 x hx, hk.1 x hx], fun x => ?_⟩, fun x hx => ?_⟩
      · change k (g x) = x ∨ f (k (g x)) < f x
        rcases hg.2 x with e|lt
        · rw [e]
          exact hk.2 x
        exact .inr ((hk.le _).trans_lt lt)
      · change f (k (g x)) < f x
        rcases hg.2 x with e|lt
        · rw [e]
          exact kt x (hx.resolve_left fun hs => (gs x hs).ne (congrArg f e))
        exact (hk.le _).trans_lt lt
    · intro x hx
      obtain ⟨g,hg,lt⟩ := h x hx
      exact ⟨{y | f (g y) < f y}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (cf.comp g.continuous) cf).mem_nhds lt), g,hg,fun _ hy => hy⟩
  obtain ⟨g,hg,hd⟩ := hp
  by_cases hn : (f ⁻¹' Icc a b).Nonempty
  · obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn (cf.sub (cf.comp g.continuous)).continuousOn
    let d := f z - f (g z)
    have dp : 0 < d := sub_pos.mpr (hd z hz)
    obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/d)
    rw [div_lt_iff₀ dp] at hm
    suffices ∀ i : ℕ, ∃ k : X ≃ₜ X, (∀ x ∉ U, k x = x) ∧
        ∀ x, f x ≤ b → f x < a + i*d → f (k x) < a by
      obtain ⟨k,hk,hl⟩ := this m
      exact ⟨k,hk,fun x hx => hl x hx (by linarith)⟩
    intro i
    induction i with
    | zero => exact ⟨Homeomorph.refl X, fun _ _ => rfl, fun x _ hx => by simpa using hx⟩
    | succ i ih =>
      obtain ⟨k,hk,hl⟩ := ih
      refine ⟨g.trans k, fun x hx => by simp [hg.1 x hx, hk x hx], fun x hx hi =>
        hl (g x) ((hg.le x).trans hx) ?_⟩
      push_cast at hi
      by_cases ha : a ≤ f x
      · have he : d ≤ f x - f (g x) := hmin (show x ∈ f ⁻¹' Icc a b from ⟨ha,hx⟩)
        linarith
      nlinarith [hg.le x, Nat.cast_nonneg (α := ℝ) i]
  exact ⟨Homeomorph.refl X, fun _ _ => rfl, fun x hx =>
    lt_of_not_ge fun ha => hn ⟨x,ha,hx⟩⟩

lemma shrink (r R : ℝ) (hr : 0 < r) :
    ∃ h : Model n ≃ₜ Model n, (∀ y ∉ closedBall 0 (R+1), h y = y) ∧
      ∀ y, ‖y‖ ≤ R → ‖h y‖ < r := by
  have hc : IsCompact ((fun y : Model n => ‖y‖) ⁻¹' Icc r R) :=
    (isCompact_closedBall (0 : Model n) R).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun y hy => by simpa using hy.2
  refine descend (fun y : Model n => ‖y‖) continuous_norm _ r R hc ?_
  intro z hz
  obtain ⟨hl,hu⟩ : r ≤ ‖z‖ ∧ ‖z‖ ≤ R := hz
  have zp := hr.trans_le hl
  let a := (2 * ‖z‖)⁻¹
  have ap : 0 < a := by unfold a; positivity
  have eq : a * ‖z‖ = 1/2 := by unfold a; field_simp
  let s := min (‖z‖ / 3) 1
  have sp : 0 < s := by unfold s; positivity
  obtain ⟨g,hg⟩ := bump z (-(a • z)) (by
    rw [norm_neg,norm_smul,Real.norm_of_nonneg ap.le,eq]; norm_num) s
  have dec (y) (hy : dist y z < s) : ‖g y‖ < ‖y‖ := by
    let c := (s - dist y z)*a
    have cp : 0 < c := mul_pos (sub_pos.mpr hy) ap
    have cs : c < 1 := by
      have := mul_lt_mul_of_pos_right (show s - dist y z < ‖z‖ by
        linarith [show s ≤ ‖z‖/3 from min_le_left _ _, dist_nonneg (x := y) (y := z)]) ap
      unfold c
      nlinarith
    have yz : ‖y-z‖ < ‖y‖ := by
      rw [← dist_eq_norm]
      linarith [norm_sub_norm_le z y, dist_eq_norm y z, norm_sub_rev z y,
        show s ≤ ‖z‖/3 from min_le_left _ _]
    rw [hg, max_eq_left (sub_nonneg.mpr hy.le), smul_neg, smul_smul,
      show y + -(c • z) = (1-c) • y + c • (y-z) by rw [sub_smul,one_smul,smul_sub]; abel]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul, Real.norm_of_nonneg cp.le,Real.norm_of_nonneg (sub_nonneg.mpr cs.le)]
    nlinarith
  have fix (y) (hy : ¬ dist y z < s) : g y = y := by
    rw [hg, max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)),zero_smul,add_zero]
  refine ⟨g, ⟨fun y hy => fix y (fun h => hy ?_), fun y =>
    (lt_or_ge (dist y z) s).imp (fun h => dec y h) (fun h => fix y (not_lt.mpr h)) |>.symm⟩,
    dec z (by simpa)⟩
  rw [mem_closedBall,dist_zero_right]
  linarith [norm_sub_norm_le y z, dist_eq_norm y z, show s ≤ 1 from min_le_right _ _]

lemma down {f : C(M, ℝ)} {x : M} (hx : TopologicallyRegularAt (n := n) f x)
    {U : Set M} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ g, Good f U g ∧ f (g x) < f x := by
  obtain ⟨e,he,i,hi⟩ := hx
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
        (ho.mem_nhds (by simpa [e.left_inv he])))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let v : Model n := EuclideanSpace.single i (-(1/2 : ℝ))
  obtain ⟨h,hh⟩ := bump (e x) v (by norm_num [v]) r
  let K := closedBall (e x) r
  have fix (y) (hy : y ∉ K) : h y = y := by
    rw [hh, max_eq_right (sub_nonpos.mpr (lt_of_not_ge (show ¬ dist y (e x) ≤ r from hy)).le),zero_smul,add_zero]
  have maps (y) (hy : y ∈ K) : h y ∈ K := by
    by_contra hn
    exact hn ((h.injective (fix _ hn)).symm ▸ hy)
  obtain ⟨g,hg,gf⟩ := extendH e h K (isCompact_closedBall _ _) (fun _ hy => (hb hy).1) fix
  have val (y) (hy : y ∈ K) :
      f (g (e.symm y)) = f (e.symm y) - max (r - dist y (e x)) 0 / 2 := by
    have ht := (hb hy).1
    have ht' := (hb (maps y hy)).1
    rw [hg _ (e.map_target ht), e.right_inv ht, hi _ (e.map_target ht'),
      hi _ (e.map_target ht), e.right_inv ht, e.right_inv ht', hh]
    simp [v]
    ring
  refine ⟨g, ⟨fun y hy => gf y ?_, fun y => ?_⟩, ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact hy (hb hz).2
  · by_cases hy : y ∈ e.symm '' K
    · obtain ⟨z,hz,rfl⟩ := hy
      by_cases hl : dist z (e x) < r
      · right
        rw [val _ hz]
        exact sub_lt_self _ (by have := sub_pos.mpr hl; positivity)
      left
      rw [hg _ (e.map_target (hb hz).1), e.right_inv (hb hz).1, hh,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hl)),zero_smul,add_zero]
    exact .inl (gf y hy)
  have := val (e x) (mem_closedBall_self hr.le)
  rw [e.left_inv he, dist_self, sub_zero, max_eq_left hr.le] at this
  linarith

abbrev Patch (n : ℕ) (p q : M) := {e : Model n → M // IsOpenEmbedding e ∧ e 0 = p ∧ q ∉ range e}

lemma initial [ChartedSpace (Model n) M] (p q : M) (hpq : p ≠ q) :
    Nonempty (Patch n p q) := by
  let e := chartAt (Model n) p
  have he : p ∈ e.source := mem_chart_source _ _
  have hn : e.target ∩ e.symm ⁻¹' {q}ᶜ ∈ 𝓝 (e p) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (by simpa [e.left_inv he])))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  let d := OpenPartialHomeomorph.univBall (e p) r
  have ds : d.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have dm (x) := hb (show d x ∈ ball (e p) r by
    rw [← OpenPartialHomeomorph.univBall_target (e p) hr]
    exact d.map_source (show x ∈ d.source by rw [ds]; trivial))
  refine ⟨⟨d.trans e.symm, (d.trans e.symm).isOpenEmbedding ?_, ?_, ?_⟩⟩
  · exact eq_univ_of_forall fun x => ⟨show x ∈ d.source by rw [ds]; trivial, (dm x).1⟩
  · change e.symm (d 0) = p
    rw [show d 0 = e p from OpenPartialHomeomorph.univBall_apply_zero _ _, e.left_inv he]
  · rintro ⟨x,hx⟩
    exact (dm x).2 hx

lemma expand (f : C(M, ℝ)) (p q : M)
    (lo : ∀ x, x ≠ p → f p < f x) (hi : ∀ x, x ≠ q → f x < f q)
    (reg : ∀ x, x ≠ p → x ≠ q → TopologicallyRegularAt (n := n) f x)
    (E : Patch n p q) (R : ℝ) (hR : 0 ≤ R) (K : Set M) (hc : IsCompact K) (hn : K.Nonempty)
    (hq : q ∉ K) :
    ∃ D : Patch n p q, EqOn D.val E.val (closedBall 0 R) ∧ K ⊆ range D.val := by
  obtain ⟨e,he,hp,heq⟩ := E
  obtain ⟨z,hz,hmin⟩ := he.isOpen_range.isClosed_compl.isCompact.exists_isMinOn
    ⟨q,heq⟩ f.continuous.continuousOn
  have zp : z ≠ p := fun h => hz ⟨0,hp.trans h.symm⟩
  obtain ⟨a,pa,az⟩ := exists_between (lo z zp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt (f.continuous.comp he.continuous) (continuous_const (y := a))).mem_nhds
      (show f (e 0) < a by rwa [hp]))
  obtain ⟨h,hf,hs⟩ := shrink (n := n) r R hr
  let c := he.toOpenPartialHomeomorph e
  have cs : c.source = univ := he.toOpenPartialHomeomorph_source e
  obtain ⟨H,hH,hF⟩ := extendH c.symm h _ (isCompact_closedBall _ _)
    (show closedBall 0 (R+1) ⊆ c.source by rw [cs]; exact subset_univ _) hf
  have Hq : H q = q := hF q (fun ⟨y,_,hy⟩ => heq ⟨y,hy⟩)
  have He (y) : H (e y) = e (h y) := by
    have hy : y ∈ c.source := cs.symm ▸ mem_univ y
    have := hH _ (c.map_source hy)
    rw [c.left_inv hy] at this
    exact this
  obtain ⟨w,hw,hmax⟩ := (hc.image H.continuous).exists_isMaxOn (hn.image H)
    f.continuous.continuousOn
  have wq : w ≠ q := by
    obtain ⟨x,hx,rfl⟩ := hw
    exact fun h => hq ((H.injective (h.trans Hq.symm)) ▸ hx)
  let U := {x | a < f x} ∩ {q}ᶜ
  obtain ⟨g,gf,gs⟩ := descend f f.continuous U (f z) (f w)
    (isClosed_Icc.preimage f.continuous).isCompact (by
      intro x hx
      obtain ⟨l,u⟩ : f z ≤ f x ∧ f x ≤ f w := hx
      have nq : x ≠ q := fun h => (u.trans_lt (hi w wq)).ne (congrArg f h)
      exact down (reg x (fun h => (pa.trans (az.trans_le l)).ne (congrArg f h.symm)) nq)
        ((isOpen_lt continuous_const f.continuous).inter isClosed_singleton.isOpen_compl)
        ⟨az.trans_le l,nq⟩)
  let T := H.trans (g.symm.trans H.symm)
  have fix (y) (hy : ‖y‖ ≤ R) : T (e y) = e y := by
    have lt : f (H (e y)) < a := by
      rw [He]
      exact hb (by simpa using hs y hy)
    change H.symm (g.symm (H (e y))) = e y
    rw [g.symm_apply_eq.mpr (gf _ (fun h => lt.not_gt h.1)).symm, H.symm_apply_apply]
  have tq : T.symm q = q := by
    change H.symm (g (H q)) = q
    rw [Hq,gf _ (fun h => h.2 rfl),H.symm_apply_eq.mpr Hq.symm]
  have F : ∀ y ∈ closedBall (0 : Model n) R, T (e y) = e y :=
    fun y hy => fix y (by simpa using hy)
  · refine ⟨⟨T ∘ e, T.isOpenEmbedding.comp he, (F 0 (mem_closedBall_self hR)).trans hp,
      ?_⟩, fun y hy => F y hy, ?_⟩
    · rintro ⟨y,hy⟩
      exact heq ⟨y,(T.eq_symm_apply.mpr hy).trans tq⟩
    intro x hx
    have lt := gs (H x) (hmax (mem_image_of_mem H hx))
    have mem : g (H x) ∈ range e := by
      by_contra h
      exact lt.not_ge (hmin h)
    obtain ⟨y,hy⟩ := mem
    exact ⟨h.symm y, show H.symm (g.symm (H (e (h.symm y)))) = x by
      rw [He,h.apply_symm_apply,hy,g.symm_apply_apply,H.symm_apply_apply]⟩

lemma limit (q : M) (D : ℕ → Model n → M) (R : ℕ → ℝ) (emb : ∀ k, IsOpenEmbedding (D k))
    (hR : ∀ k : ℕ, (k : ℝ) ≤ R k) (mono : Monotone R)
    (heq : ∀ k, EqOn (D (k+1)) (D k) (closedBall 0 (R k)))
    (hq : ∀ k, q ∉ range (D k)) (K : ℕ → Set M)
    (hK : ∀ k, K k ⊆ D (k+1) '' closedBall 0 (R (k+1))) (cov : ∀ x, x ≠ q → ∃ k, x ∈ K k) :
    ∃ F : Model n → M, IsOpenEmbedding F ∧ range F = {q}ᶜ := by
  have agree (k m : ℕ) (hkm : k ≤ m) (x) (hx : ‖x‖ ≤ R k) : D m x = D k x := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (heq m (by simpa using hx.trans (mono hm))).trans ih
  let F := fun x : Model n => D ⌈‖x‖⌉₊ x
  have key (k : ℕ) (x) (hx : ‖x‖ ≤ R k) : F x = D k x := by
    rcases le_total ⌈‖x‖⌉₊ k with h | h
    · exact (agree _ _ h x ((Nat.le_ceil _).trans (hR _))).symm
    · exact agree _ _ h x hx
  have loc (x : Model n) : ∃ k, F =ᶠ[𝓝 x] D k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    refine ⟨k, ?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with y hy
    exact key k y ((le_of_lt hy).trans (hR k))
  refine ⟨F, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨k, hk⟩ := loc x
    exact (emb k).continuous.continuousAt.congr hk.symm
  · intro x y hxy
    let k := max ⌈‖x‖⌉₊ ⌈‖y‖⌉₊
    have hx : ‖x‖ ≤ R k := ((Nat.le_ceil _).trans (hR _)).trans (mono (le_max_left _ _))
    have hy : ‖y‖ ≤ R k := ((Nat.le_ceil _).trans (hR _)).trans (mono (le_max_right _ _))
    rw [key k x hx, key k y hy] at hxy
    exact (emb k).injective hxy
  · refine isOpenMap_iff_nhds_le.mpr fun x => ?_
    obtain ⟨k, hk⟩ := loc x
    rw [Filter.map_congr hk, hk.eq_of_nhds, (emb k).map_nhds_eq]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩ h
      exact hq _ ⟨y, h⟩
    · intro hx
      obtain ⟨k, hk⟩ := cov x hx
      obtain ⟨y, hy, rfl⟩ := hK k hk
      exact ⟨y, key _ y (by simpa using hy)⟩

lemma core [ChartedSpace (Model n) M] (f : C(M, ℝ)) (p q : M) (hpq : p ≠ q)
    (lo : ∀ x, x ≠ p → f p < f x) (hi : ∀ x, x ≠ q → f x < f q)
    (reg : ∀ x, x ≠ p → x ≠ q → TopologicallyRegularAt (n := n) f x) :
    ∃ F : Model n → M, IsOpenEmbedding F ∧ range F = {q}ᶜ := by
  have hd : 0 < f q - f p := sub_pos.mpr (hi p hpq)
  let K := fun k : ℕ => {x | f x ≤ f q - (f q - f p) / (k + 1)}
  have step (k : ℕ) (s : Patch n p q × NNReal) : ∃ t : Patch n p q × NNReal,
      s.2 + 1 ≤ t.2 ∧ EqOn t.1.val s.1.val (closedBall 0 s.2) ∧
        K k ⊆ t.1.val '' closedBall 0 t.2 := by
    have hc : IsCompact (K k) := (isClosed_le f.continuous continuous_const).isCompact
    obtain ⟨D, h1, h2⟩ := expand f p q lo hi reg s.1 s.2 s.2.2 (K k) hc
      ⟨p, by
        have : (f q - f p) / (k + 1) ≤ f q - f p :=
          div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        change f p ≤ _
        linarith⟩
      (fun h => by
        have h' : f q ≤ f q - (f q - f p) / (k + 1) := h
        have : 0 < (f q - f p) / (k + 1) := by positivity
        linarith)
    obtain ⟨r, hr⟩ := (D.2.1.isInducing.isCompact_preimage' hc h2).isBounded.subset_closedBall 0
    refine ⟨(D, max (s.2 + 1) r.toNNReal), le_max_left _ _, h1, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := h2 hx
    refine ⟨y, closedBall_subset_closedBall ?_ (hr hx), rfl⟩
    exact (Real.le_coe_toNNReal r).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  choose nx n1 n2 n3 using step
  obtain ⟨E⟩ := initial (n := n) p q hpq
  let S : ℕ → Patch n p q × NNReal := fun k => Nat.rec (E, 0) nx k
  have hS (k) : S (k+1) = nx k (S k) := rfl
  refine limit q (fun k => (S k).1.val) (fun k => (S k).2) (fun k => (S k).1.2.1) ?_ ?_ ?_
    (fun k => (S k).1.2.2.2) K ?_ ?_
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := NNReal.coe_le_coe.mpr (n1 k (S k))
      rw [← hS] at this
      push_cast at this ⊢
      linarith
  · refine monotone_nat_of_le_succ fun k => ?_
    have := NNReal.coe_le_coe.mpr (n1 k (S k))
    rw [← hS] at this
    push_cast at this
    linarith
  · exact fun k => n2 k (S k)
  · exact fun k => n3 k (S k)
  · intro x hx
    have h := sub_pos.mpr (hi x hx)
    obtain ⟨k, hk⟩ := exists_nat_gt ((f q - f p) / (f q - f x))
    refine ⟨k, ?_⟩
    change f x ≤ f q - (f q - f p) / (k + 1)
    have : (f q - f p) / (k + 1) ≤ f q - f x := by
      rw [div_lt_iff₀ h] at hk
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

lemma sphere_of (q : M) (F : Model n → M) (hF : IsOpenEmbedding F) (hr : range F = {q}ᶜ) :
    Nonempty (M ≃ₜ Sphere n) :=
  ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq q F hF.isEmbedding hr).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))⟩

lemma regNeg {f : C(M, ℝ)} {x : M} (h : TopologicallyRegularAt (n := n) f x) :
    TopologicallyRegularAt (n := n) (-f : C(M, ℝ)) x := by
  obtain ⟨e, he, i, hi⟩ := h
  refine ⟨e.transHomeomorph (Homeomorph.neg _), he, i, fun y hy => ?_⟩
  have := hi y hy
  simp [this]

lemma all [ChartedSpace (Model n) M] (f : C(M, ℝ)) (p q : M) (hpq : p ≠ q)
    (h : ∀ x : M, ¬ TopologicallyRegularAt (n := n) f x ↔ x = p ∨ x = q) :
    Nonempty (M ≃ₜ Sphere n) := by
  have low (x) (hx : ∀ y, f x ≤ f y) : x = p ∨ x = q := (h x).mp fun hr => by
    obtain ⟨g, -, hg⟩ := down hr isOpen_univ (mem_univ x)
    exact (hx _).not_gt hg
  have high (x) (hx : ∀ y, f y ≤ f x) : x = p ∨ x = q := (h x).mp fun hr => by
    obtain ⟨g, -, hg⟩ := down (regNeg hr) isOpen_univ (mem_univ x)
    exact (hx (g x)).not_gt (neg_lt_neg_iff.mp hg)
  haveI : Nonempty M := ⟨p⟩
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  replace ha : ∀ y, f a ≤ f y := fun y => ha (mem_univ y)
  replace hb : ∀ y, f y ≤ f b := fun y => hb (mem_univ y)
  by_cases hab : f a = f b
  · have two (x) : x = p ∨ x = q := low x fun y => (hb x).trans (hab.symm.le.trans (ha y))
    obtain ⟨E, hE, h0, hq⟩ := initial (n := n) p q hpq
    refine sphere_of q E hE (Subset.antisymm ?_ ?_)
    · rintro x hx rfl
      exact hq hx
    · intro x hx
      exact ⟨0, h0.trans ((two x).resolve_right hx).symm⟩
  · have ne : a ≠ b := fun e => hab (congrArg f e)
    have pa := low a ha
    have pb := high b hb
    have two (x) (hx : x = p ∨ x = q) : x = a ∨ x = b := by grind
    obtain ⟨F, hF, hr⟩ := core (n := n) f a b ne
      (fun x hx => (ha x).lt_of_ne fun e => by
        rcases two x (low x fun y => e ▸ ha y) with r | r
        · exact hx r
        · exact hab (e.trans (congrArg f r)))
      (fun x hx => (hb x).lt_of_ne fun e => by
        rcases two x (high x fun y => e ▸ hb y) with r | r
        · exact hab ((congrArg f r).symm.trans e)
        · exact hx r)
      (fun x h1 h2 => by
        by_contra hn
        exact (two x ((h x).mp hn)).elim h1 h2)
    exact sphere_of b F hF hr

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_97747.main := by
  intro n M _ _ _ _ _ f ⟨p, q, hpq, h⟩
  exact OMA_Helpers.all f p q hpq h
