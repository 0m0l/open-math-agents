import OMAStatements.S_mo_79126

section PartP5

open Set Metric Topology

namespace MO

/-- A finite decomposition into cells such that every closed cell is a cone over its boundary. -/
structure ConeDec {X C : Type} [TopologicalSpace X] (lt : C → C → Prop) where
  idx : X → C
  ctr : C → X
  cone : C → X → ℝ → X
  idx_ctr : ∀ c, idx (ctr c) = c
  closed : ∀ c, IsClosed {x | idx x = c ∨ lt (idx x) c}
  cont : ∀ c, ContinuousOn (fun p : X × ℝ => cone c p.1 p.2) ({y | lt (idx y) c} ×ˢ Icc (0:ℝ) 1)
  cone_zero : ∀ c y, lt (idx y) c → cone c y 0 = ctr c
  cone_one : ∀ c y, lt (idx y) c → cone c y 1 = y
  idx_cone : ∀ c y t, lt (idx y) c → 0 ≤ t → t < 1 → idx (cone c y t) = c
  cone_inj : ∀ c y y' t t', lt (idx y) c → lt (idx y') c → 0 < t → t < 1 → 0 < t' → t' < 1 →
    cone c y t = cone c y' t' → y = y' ∧ t = t'
  cone_ne : ∀ c y t, lt (idx y) c → 0 < t → t < 1 → cone c y t ≠ ctr c
  cover : ∀ x, x = ctr (idx x) ∨
    ∃ y t, lt (idx y) (idx x) ∧ 0 < t ∧ t < 1 ∧ x = cone (idx x) y t

theorem ConeDec.exists_map {X X' C : Type} [MetricSpace X] [CompactSpace X] [MetricSpace X']
    [Finite C] {lt : C → C → Prop} (hirr : ∀ c, ¬ lt c c)
    (htr : ∀ a b c, lt a b → lt b c → lt a c)
    (A : ConeDec (X := X) lt) (B : ConeDec (X := X') lt) :
    ∃ h : C(X, X'), Function.Injective h ∧ ∀ x, B.idx (h x) = A.idx x := by
  classical
  have wf : WellFounded lt := by
    have : IsTrans C lt := ⟨htr⟩
    have : Std.Irrefl lt := ⟨hirr⟩
    exact Finite.wellFounded_of_trans_of_irrefl lt
  have hcov : ∀ x, ∃ q : X × ℝ, x ≠ A.ctr (A.idx x) →
      lt (A.idx q.1) (A.idx x) ∧ 0 < q.2 ∧ q.2 < 1 ∧ x = A.cone (A.idx x) q.1 q.2 := by
    intro x
    rcases A.cover x with h | ⟨y, t, h1, h2, h3, h4⟩
    · exact ⟨(x, 0), fun h' => absurd h h'⟩
    · exact ⟨(y, t), fun _ => ⟨h1, h2, h3, h4⟩⟩
  choose q hq using hcov
  have wfX : WellFounded (fun x y : X => lt (A.idx x) (A.idx y)) := InvImage.wf _ wf
  let F : (x : X) → ((y : X) → lt (A.idx y) (A.idx x) → X') → X' := fun x ih =>
    if hx : x = A.ctr (A.idx x) then B.ctr (A.idx x)
    else B.cone (A.idx x) (ih (q x).1 (hq x hx).1) (q x).2
  obtain ⟨h, h_eq⟩ : ∃ h : X → X', ∀ x, h x = F x (fun y _ => h y) :=
    ⟨wfX.fix F, fun x => wfX.fix_eq F x⟩
  have h_ctr : ∀ c, h (A.ctr c) = B.ctr c := by
    intro c
    rw [h_eq]
    have : A.ctr c = A.ctr (A.idx (A.ctr c)) := by rw [A.idx_ctr]
    simp only [F]
    rw [dif_pos this, A.idx_ctr]
  have h_idx : ∀ x, B.idx (h x) = A.idx x := by
    intro x
    induction x using wfX.induction with
    | _ x ih =>
      by_cases hx : x = A.ctr (A.idx x)
      · rw [hx, h_ctr, B.idx_ctr, A.idx_ctr]
      · obtain ⟨h1, h2, h3, h4⟩ := hq x hx
        rw [h_eq]
        simp only [F]
        rw [dif_neg hx]
        apply B.idx_cone _ _ _ _ h2.le h3
        rw [ih _ h1]; exact h1
  have h_cone : ∀ c y t, lt (A.idx y) c → 0 ≤ t → t ≤ 1 →
      h (A.cone c y t) = B.cone c (h y) t := by
    intro c y t hy ht0 ht1
    have hy' : lt (B.idx (h y)) c := by rw [h_idx]; exact hy
    rcases eq_or_lt_of_le ht0 with rfl | ht0
    · rw [A.cone_zero c y hy, B.cone_zero c _ hy', h_ctr]
    rcases eq_or_lt_of_le ht1 with rfl | ht1
    · rw [A.cone_one c y hy, B.cone_one c _ hy']
    set x := A.cone c y t with hxdef
    have hxc : A.idx x = c := A.idx_cone c y t hy ht0.le ht1
    have hx : x ≠ A.ctr (A.idx x) := by
      rw [hxc]; exact A.cone_ne c y t hy ht0 ht1
    obtain ⟨h1, h2, h3, h4⟩ := hq x hx
    rw [hxc] at h1
    have h4' : A.cone c y t = A.cone c (q x).1 (q x).2 := by
      rw [← hxdef]
      have := h4
      rw [hxc] at this
      exact this
    obtain ⟨e1, e2⟩ := A.cone_inj c y (q x).1 t (q x).2 hy h1 ht0 ht1 h2 h3 h4'
    rw [h_eq]
    simp only [F]
    rw [dif_neg hx, hxc, ← e1, ← e2]
  have h_inj : ∀ x x', h x = h x' → x = x' := by
    intro x
    induction x using wfX.induction with
    | _ x ih =>
      intro x' hxx'
      have hidx : A.idx x' = A.idx x := by rw [← h_idx, ← h_idx, hxx']
      rcases A.cover x with hx | ⟨y, t, h1, h2, h3, h4⟩
      · rcases A.cover x' with hx' | ⟨y', t', h1', h2', h3', h4'⟩
        · rw [hx, hx', hidx]
        · exfalso
          rw [hidx] at h1' h4'
          rw [h4', h_cone _ _ _ h1' h2'.le h3'.le, hx, h_ctr, A.idx_ctr] at hxx'
          exact B.cone_ne _ _ _ (by rw [h_idx]; exact h1') h2' h3' hxx'.symm
      · rcases A.cover x' with hx' | ⟨y', t', h1', h2', h3', h4'⟩
        · exfalso
          rw [h4, h_cone _ _ _ h1 h2.le h3.le, hx', h_ctr, hidx] at hxx'
          exact B.cone_ne _ _ _ (by rw [h_idx]; exact h1) h2 h3 hxx'
        · rw [hidx] at h1' h4'
          have := hxx'
          rw [h4, h4', h_cone _ _ _ h1 h2.le h3.le, h_cone _ _ _ h1' h2'.le h3'.le] at this
          obtain ⟨e1, e2⟩ := B.cone_inj _ _ _ _ _ (by rw [h_idx]; exact h1)
            (by rw [h_idx]; exact h1') h2 h3 h2' h3' this
          have := ih y h1 y' e1
          rw [h4, h4', this, e2]
  have h_cont : ∀ c, ContinuousOn h {x | A.idx x = c ∨ lt (A.idx x) c} := by
    intro c
    induction c using wf.induction with
    | _ c ih =>
      have hlt : {x | lt (A.idx x) c} = ⋃ c' : {c' // lt c' c}, {x | A.idx x = c'.1 ∨ lt (A.idx x) c'.1} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
        constructor
        · intro hx; exact ⟨_, hx, Or.inl rfl⟩
        · rintro ⟨c', hc', hx | hx⟩
          · rw [hx]; exact hc'
          · exact htr _ _ _ hx hc'
      have hclosed : IsClosed {x | lt (A.idx x) c} := by
        rw [hlt]
        exact isClosed_iUnion_of_finite (fun c' => A.closed _)
      have hcontlt : ContinuousOn h {x | lt (A.idx x) c} := by
        rw [hlt]
        apply LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
        · intro c'; exact A.closed _
        · intro c'; exact ih _ c'.2
      by_cases hne : ∃ y, lt (A.idx y) c
      · -- quotient argument
        obtain ⟨y0, hy0⟩ := hne
        let Z : Set (X × ℝ) := {y | lt (A.idx y) c} ×ˢ Icc (0:ℝ) 1
        have hZ : IsCompact Z := hclosed.isCompact.prod isCompact_Icc
        have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        let π : Z → {x | A.idx x = c ∨ lt (A.idx x) c} := fun z =>
          ⟨A.cone c z.1.1 z.1.2, by
            obtain ⟨⟨y, t⟩, hy, ht⟩ := z
            simp only [mem_ofPred_eq] at hy ⊢
            rcases eq_or_lt_of_le ht.2 with h1 | h1
            · right
              simp only at h1
              rw [h1, A.cone_one c y hy]; exact hy
            · left; exact A.idx_cone c y t hy ht.1 h1⟩
        have hπc : Continuous π := by
          apply Continuous.subtype_mk
          exact continuousOn_iff_continuous_domRestrict.mp (A.cont c)
        have hπs : Function.Surjective π := by
          rintro ⟨x, hx⟩
          rcases hx with hx | hx
          · rcases A.cover x with h | ⟨y, t, h1, h2, h3, h4⟩
            · refine ⟨⟨(y0, 0), hy0, by simp⟩, ?_⟩
              apply Subtype.ext
              simp only [π]
              rw [A.cone_zero c y0 hy0, h, hx]
            · rw [hx] at h1 h4
              exact ⟨⟨(y, t), h1, h2.le, h3.le⟩, Subtype.ext h4.symm⟩
          · exact ⟨⟨(x, 1), hx, by simp⟩, Subtype.ext (A.cone_one c x hx)⟩
        have hπq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
        rw [continuousOn_iff_continuous_domRestrict, hπq.continuous_iff]
        have hcomp : (({x | A.idx x = c ∨ lt (A.idx x) c}).domRestrict h) ∘ π =
            fun z : Z => B.cone c (h z.1.1) z.1.2 := by
          funext z
          obtain ⟨⟨y, t⟩, hy, ht⟩ := z
          exact h_cone c y t hy ht.1 ht.2
        rw [hcomp]
        have hB := B.cont c
        have h2 : ContinuousOn (fun p : X × ℝ => (h p.1, p.2)) Z := by
          apply ContinuousOn.prodMk
          · exact hcontlt.comp continuousOn_fst (fun p hp => hp.1)
          · exact continuousOn_snd
        have h3 := hB.comp h2 (fun p hp => ⟨by
          show lt (B.idx (h p.1)) c
          rw [h_idx]; exact hp.1, hp.2⟩)
        exact continuousOn_iff_continuous_domRestrict.mp h3
      · push Not at hne
        have : {x | A.idx x = c ∨ lt (A.idx x) c} ⊆ {A.ctr c} := by
          intro x hx
          rcases hx with hx | hx
          · rcases A.cover x with h | ⟨y, t, h1, h2, h3, h4⟩
            · rw [h, hx]; rfl
            · rw [hx] at h1; exact absurd h1 (hne y)
          · exact absurd hx (hne x)
        exact (continuousOn_singleton h _).mono this
  have hC : Continuous h := by
    apply LocallyFinite.continuous (f := fun c => {x | A.idx x = c ∨ lt (A.idx x) c})
      (locallyFinite_of_finite _)
    · ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨A.idx x, Or.inl rfl⟩
    · exact fun c => A.closed c
    · exact h_cont
  exact ⟨⟨h, hC⟩, fun x x' => h_inj x x', h_idx⟩

end MO

end PartP5

section PartP6

open Set Metric Topology
open scoped NNReal unitInterval

namespace MO

/-- f can be deformed to g with tracks of length at most B. -/
def Short {X Y : Type} [TopologicalSpace X] [MetricSpace Y] (B : ℝ≥0) (f g : C(X, Y)) : Prop :=
  ∃ H : f.Homotopy g, ∀ p, eVariationOn (fun t : I => H (t, p)) univ ≤ B

lemma Short.trans {X Y : Type} [TopologicalSpace X] [MetricSpace Y] {B₁ B₂ : ℝ≥0}
    {f g h : C(X, Y)} (h₁ : Short B₁ f g) (h₂ : Short B₂ g h) : Short (B₁ + B₂) f h := by
  obtain ⟨H, hH⟩ := h₁
  obtain ⟨K, hK⟩ := h₂
  refine ⟨H.trans K, fun p => ?_⟩
  let hf : I := ⟨1/2, by constructor <;> norm_num⟩
  have huniv : (univ : Set I) = Iic hf ∪ Ici hf := by
    ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total _ _
  rw [huniv, eVariationOn.union _ (isGreatest_Iic) (isLeast_Ici)]
  push_cast
  apply add_le_add
  · let φ : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t:ℝ))
    have hφ : Monotone φ := fun a b hab => monotone_projIcc _ (by
      have : (a:ℝ) ≤ b := hab
      linarith)
    have e : EqOn (fun t : I => (H.trans K) (t, p)) ((fun t : I => H (t, p)) ∘ φ) (Iic hf) := by
      intro t ht
      have ht' : (t:ℝ) ≤ 1/2 := ht
      simp only [Function.comp]
      rw [ContinuousMap.Homotopy.trans_apply, dif_pos ht']
      congr 2
      apply Subtype.ext
      simp only [φ]
      rw [projIcc_of_mem zero_le_one (show 2 * (t:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by linarith [t.2.1], by linarith⟩)]
    rw [eVariationOn.eq_of_eqOn e]
    exact (eVariationOn.comp_le_of_monotoneOn _ φ (hφ.monotoneOn _) (mapsTo_univ _ _)).trans (hH p)
  · let φ : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1)
    have hφ : Monotone φ := fun a b hab => monotone_projIcc _ (by
      have : (a:ℝ) ≤ b := hab
      linarith)
    have e : EqOn (fun t : I => (H.trans K) (t, p)) ((fun t : I => K (t, p)) ∘ φ) (Ici hf) := by
      intro t ht
      have ht' : 1/2 ≤ (t:ℝ) := ht
      simp only [Function.comp]
      rw [ContinuousMap.Homotopy.trans_apply]
      by_cases h1 : (t:ℝ) ≤ 1/2
      · have h2 : (t:ℝ) = 1/2 := le_antisymm h1 ht'
        rw [dif_pos h1]
        have e1 : (⟨2 * (t:ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h1⟩⟩ : I) = 1 := by
          apply Subtype.ext; simp [h2]
        have e2 : φ t = 0 := by
          simp only [φ, h2]; norm_num
        rw [e2]
        simp only [e1]
        rw [H.apply_one, K.apply_zero]
      · rw [dif_neg h1]
        congr 2
        apply Subtype.ext
        simp only [φ]
        rw [projIcc_of_mem zero_le_one (show 2 * (t:ℝ) - 1 ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith [t.2.2]⟩)]
    rw [eVariationOn.eq_of_eqOn e]
    exact (eVariationOn.comp_le_of_monotoneOn _ φ (hφ.monotoneOn _) (mapsTo_univ _ _)).trans (hK p)

/-- Geodesic interpolation between points at distance less than R. -/
def GeoHom (T : Type) [MetricSpace T] (R : ℝ) : Prop :=
  ∃ sg : T → T → ℝ → T,
    ContinuousOn (fun p : (T × T) × ℝ => sg p.1.1 p.1.2 p.2) ({p | dist p.1 p.2 < R} ×ˢ Icc (0:ℝ) 1) ∧
    ∀ x y, dist x y < R → sg x y 0 = x ∧ sg x y 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (sg x y s) (sg x y t) = |s - t| * dist x y

lemma GeoHom.short {X T : Type} [TopologicalSpace X] [MetricSpace T] {R : ℝ} (hG : GeoHom T R)
    (f g : C(X, T)) (r : ℝ≥0) (hr : (r:ℝ) < R) (hd : ∀ x, dist (f x) (g x) ≤ r) : Short r f g := by
  obtain ⟨sg, hsg, hsg'⟩ := hG
  have hlt : ∀ x, dist (f x) (g x) < R := fun x => (hd x).trans_lt hr
  refine ⟨⟨⟨fun q => sg (f q.2) (g q.2) q.1, ?_⟩, ?_, ?_⟩, ?_⟩
  · have h1 : Continuous (fun q : I × X => ((f q.2, g q.2), (q.1:ℝ))) := by fun_prop
    exact hsg.comp_continuous h1 (fun q => ⟨hlt _, q.1.2⟩)
  · intro x; exact (hsg' _ _ (hlt x)).1
  · intro x; exact (hsg' _ _ (hlt x)).2.1
  · intro p
    have h3 := (hsg' _ _ (hlt p)).2.2
    have h4 : eVariationOn (fun t : I => sg (f p) (g p) t) univ ≤ eVariationOn (fun t : I => (t:ℝ) * dist (f p) (g p)) univ := by
      apply iSup_mono
      intro q
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist, edist_dist, h3 _ (q.2.1 _).2 _ (q.2.1 _).2, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := f p) (y := g p))]
    refine h4.trans ?_
    have hmono : MonotoneOn (fun t : I => (t:ℝ) * dist (f p) (g p)) univ := by
      intro a _ b _ hab
      exact mul_le_mul_of_nonneg_right hab dist_nonneg
    have h5 := (hmono.eVariationOn_eq (mem_univ (0:I)) (mem_univ (1:I))).le
    have h6 : (univ : Set I) ∩ Icc 0 1 = univ := by
      ext t; simpa using (unitInterval.le_one' (t := t))
    rw [h6] at h5
    refine h5.trans ?_
    simp only [Icc.coe_one, one_mul, Icc.coe_zero, zero_mul, sub_zero]
    rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
    simpa using hd p

/-- Nearby points have a common face. -/
lemma ConeDec.near {X C : Type} [MetricSpace X] [CompactSpace X] [Finite C] {lt : C → C → Prop}
    (A : ConeDec (X := X) lt) : ∃ r > 0, ∀ z z' : X, dist z z' < r →
      ∃ m, (A.idx m = A.idx z ∨ lt (A.idx m) (A.idx z)) ∧
        (A.idx m = A.idx z' ∨ lt (A.idx m) (A.idx z')) := by
  let U : X → Set X := fun m => ⋂ c : {c // ¬ (A.idx m = c ∨ lt (A.idx m) c)},
    {x | A.idx x = c.1 ∨ lt (A.idx x) c.1}ᶜ
  have hU : ∀ m, IsOpen (U m) := fun m =>
    isOpen_iInter_of_finite (fun c => (A.closed _).isOpen_compl)
  have hm : ∀ m, m ∈ U m := by
    intro m
    simp only [U, mem_iInter]
    intro c; exact c.2
  have hz : ∀ m z, z ∈ U m → (A.idx m = A.idx z ∨ lt (A.idx m) (A.idx z)) := by
    intro m z hz
    by_contra hcon
    simp only [U, mem_iInter] at hz
    exact hz ⟨_, hcon⟩ (Or.inl rfl)
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X)) hU
    (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  refine ⟨r, hr, fun z z' hzz' => ?_⟩
  obtain ⟨m, hm⟩ := h z (mem_univ z)
  exact ⟨m, hz m z (hm (mem_ball_self hr)), hz m z' (hm (by rw [mem_ball, dist_comm]; exact hzz'))⟩

/-- Closed cells have diameter at most δ. -/
def ConeDec.Small {X C : Type} [MetricSpace X] {lt : C → C → Prop} (A : ConeDec (X := X) lt)
    (δ : ℝ) : Prop :=
  ∀ x y, (A.idx x = A.idx y ∨ lt (A.idx x) (A.idx y)) → dist x y ≤ δ

lemma Short.mono {X Y : Type} [TopologicalSpace X] [MetricSpace Y] {B₁ B₂ : ℝ≥0}
    {f g : C(X, Y)} (h : Short B₁ f g) (hB : B₁ ≤ B₂) : Short B₂ f g := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H, fun p => (hH p).trans (by exact_mod_cast hB)⟩

/-- Combinatorial data of a map between two decomposed spaces. -/
def Code (M : ℕ) : Type :=
  Σ n : Fin (M + 1), Σ n' : Fin (M + 1),
    (Fin n → Fin n → Prop) × (Fin n' → Fin n' → Prop) × Set (Fin n × Fin n')

instance (M : ℕ) : Finite (Code M) := by unfold Code; infer_instance

def Code.Real {M : ℕ} (c : Code M) (δ : ℝ) {S T : Type} [MetricSpace S] [MetricSpace T]
    (f : C(S, T)) : Prop :=
  (∀ i, ¬ c.2.2.1 i i) ∧ (∀ i j k, c.2.2.1 i j → c.2.2.1 j k → c.2.2.1 i k) ∧
  (∀ i, ¬ c.2.2.2.1 i i) ∧ (∀ i j k, c.2.2.2.1 i j → c.2.2.2.1 j k → c.2.2.2.1 i k) ∧
  ∃ (A : ConeDec (X := S) c.2.2.1) (A' : ConeDec (X := T) c.2.2.2.1), A.Small δ ∧ A'.Small δ ∧
    (∀ x, (A.idx x, A'.idx (f x)) ∈ c.2.2.2.2) ∧
    (∀ p ∈ c.2.2.2.2, ∃ x, A.idx x = p.1 ∧ A'.idx (f x) = p.2)

theorem assembly (P : ∀ (S : Type) [MetricSpace S], Prop) (L : ℝ≥0) (R : ℝ) (δ : ℝ≥0)
    (hR : (((L + 1) * δ : ℝ≥0) : ℝ) < R) (hR' : ((2 * δ : ℝ≥0) : ℝ) < R) (M : ℕ)
    (hcpt : ∀ (S : Type) [MetricSpace S], P S → CompactSpace S)
    (hgeo : ∀ (S : Type) [MetricSpace S], P S → GeoHom S R)
    (hcell : ∀ (S : Type) [MetricSpace S], P S → ∃ n : Fin (M + 1), ∃ lt : Fin n → Fin n → Prop,
       (∀ c, ¬ lt c c) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
         ∃ A : ConeDec (X := S) lt, A.Small δ) :
    ∃ B : ℝ≥0, ∀ (S T : Type) [MetricSpace S] [MetricSpace T], P S → P T →
      ∀ f : C(S, T), LipschitzWith L f → (∃ g : C(S, T), IsEmbedding g ∧ f.Homotopic g) →
        ∃ g : C(S, T), IsEmbedding g ∧ Short B f g := by
  have key : ∀ c : Code M, ∃ B : ℝ≥0, ∀ (S T : Type) [MetricSpace S] [MetricSpace T], P S → P T →
      ∀ f : C(S, T), LipschitzWith L f → c.Real δ f →
        ∃ g : C(S, T), (∃ g : C(S, T), IsEmbedding g ∧ f.Homotopic g) →
          (IsEmbedding g ∧ Short B f g) := by
    intro c
    by_cases hc : ∃ (S₀ T₀ : Type) (_ : MetricSpace S₀) (_ : MetricSpace T₀) (f₀ : C(S₀, T₀)),
        P S₀ ∧ P T₀ ∧ (∃ g₀ : C(S₀, T₀), IsEmbedding g₀ ∧ f₀.Homotopic g₀) ∧ c.Real δ f₀
    · obtain ⟨S₀, T₀, _, _, f₀, hS₀, hT₀, ⟨g₀, hg₀, ⟨H₀⟩⟩, hreal₀⟩ := hc
      obtain ⟨irr, tr, irr', tr', A₀, A₀', hA₀, hA₀', hρ₀, hρ₀'⟩ := hreal₀
      have : CompactSpace S₀ := hcpt S₀ hS₀
      have : CompactSpace T₀ := hcpt T₀ hT₀
      obtain ⟨r, hr, hnear⟩ := A₀'.near
      have hHc : Continuous (fun q : I × S₀ => H₀ q) := H₀.continuous
      have huc := CompactSpace.uniformContinuous_of_continuous hHc
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨η, hη, huc⟩ := huc r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨(L + 1) * δ + (N + 1 : ℕ) * (2 * δ), ?_⟩
      intro S T _ _ hS hT f hf hreal
      obtain ⟨-, -, -, -, A, A', hA, hA', hρ, hρ'⟩ := hreal
      have : CompactSpace S := hcpt S hS
      have : CompactSpace T := hcpt T hT
      obtain ⟨h, hinj, hidx⟩ := ConeDec.exists_map irr tr A A₀
      obtain ⟨k, kinj, kidx⟩ := ConeDec.exists_map irr' tr' A₀' A'
      let φ : I → C(S, T) := fun t => k.comp ((H₀.toContinuousMap.curry t).comp h)
      have hφ : ∀ t x, φ t x = k (H₀ (t, h x)) := fun t x => rfl
      refine ⟨φ 1, fun _ => ⟨?_, ?_⟩⟩
      · have hinj1 : Function.Injective (φ 1) := by
          intro x y hxy
          rw [hφ, hφ, H₀.apply_one, H₀.apply_one] at hxy
          exact hinj (hg₀.injective (kinj hxy))
        exact ((φ 1).continuous.isClosedEmbedding hinj1).isEmbedding
      · let pt : ℕ → I := fun j => projIcc 0 1 zero_le_one ((j:ℝ) / (N + 1))
        have hstep : ∀ j : ℕ, Short ((L + 1) * δ + j * (2 * δ)) f (φ (pt j)) := by
          intro j
          induction j with
          | zero =>
            have h0 : pt 0 = 0 := by simp [pt]
            rw [h0]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            refine (hgeo T hT).short _ _ _ hR (fun x => ?_)
            rw [hφ, H₀.apply_zero]
            obtain ⟨x', hx1, hx2⟩ := hρ' _ (hρ₀ (h x))
            simp only at hx1 hx2
            rw [hidx] at hx1
            have d1 : dist x x' ≤ δ := hA _ _ (Or.inl hx1.symm)
            have d2 : dist (f x) (f x') ≤ L * δ :=
              (hf.dist_le_mul x x').trans (mul_le_mul_of_nonneg_left d1 L.2)
            have d3 : dist (f x') (k (f₀ (h x))) ≤ δ := hA' _ _ (Or.inl (by rw [hx2, kidx]))
            calc dist (f x) (k (f₀ (h x))) ≤ dist (f x) (f x') + dist (f x') (k (f₀ (h x))) :=
                  dist_triangle _ _ _
              _ ≤ L * δ + δ := add_le_add d2 d3
              _ = (((L + 1) * δ : ℝ≥0) : ℝ) := by push_cast; ring
          | succ j ih =>
            have e : (L + 1) * δ + ((j + 1 : ℕ) : ℝ≥0) * (2 * δ) =
                ((L + 1) * δ + j * (2 * δ)) + 2 * δ := by push_cast; ring
            rw [e]
            refine ih.trans ((hgeo T hT).short _ _ _ hR' (fun x => ?_))
            rw [hφ, hφ]
            have hN1 : (0:ℝ) < N + 1 := by positivity
            have hpt : dist (pt j) (pt (j + 1)) < η := by
              have h1 : dist (pt j) (pt (j+1)) ≤ |((j:ℝ) / (N + 1)) - (((j+1 : ℕ):ℝ) / (N + 1))| := by
                rw [Subtype.dist_eq, Real.dist_eq]
                exact abs_projIcc_sub_projIcc zero_le_one
              refine h1.trans_lt ?_
              have h2 : ((j:ℝ) / (N + 1)) - (((j+1 : ℕ):ℝ) / (N + 1)) = - (1 / (N + 1)) := by
                push_cast; field_simp; ring
              rw [h2, abs_neg, abs_of_pos (by positivity)]
              exact hN
            have hd : dist (H₀ (pt j, h x)) (H₀ (pt (j+1), h x)) < r := by
              apply huc
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact hpt
            obtain ⟨m, hm1, hm2⟩ := hnear _ _ hd
            have d1 : dist (k m) (k (H₀ (pt j, h x))) ≤ δ := hA' _ _ (by rw [kidx, kidx]; exact hm1)
            have d2 : dist (k m) (k (H₀ (pt (j+1), h x))) ≤ δ := hA' _ _ (by rw [kidx, kidx]; exact hm2)
            calc _ ≤ dist (k m) (k (H₀ (pt j, h x))) + dist (k m) (k (H₀ (pt (j+1), h x))) :=
                  dist_triangle_left _ _ _
              _ ≤ δ + δ := add_le_add d1 d2
              _ = ((2 * δ : ℝ≥0) : ℝ) := by push_cast; ring
        have h1 : pt (N + 1) = 1 := by
          simp only [pt]
          have : (((N + 1 : ℕ) : ℝ) / (N + 1)) = 1 := by push_cast; field_simp
          rw [this]; simp
        have := hstep (N + 1)
        rwa [h1] at this
    · refine ⟨0, ?_⟩
      intro S T _ _ hS hT f hf hreal
      refine ⟨f, fun hg => ?_⟩
      exact absurd ⟨S, T, _, _, f, hS, hT, hg, hreal⟩ hc
  choose B hB using key
  obtain ⟨Bm, hBm⟩ := (Set.finite_range B).bddAbove
  refine ⟨Bm, ?_⟩
  intro S T _ _ hS hT f hf hg
  obtain ⟨n, lt, irr, tr, A, hA⟩ := hcell S hS
  obtain ⟨n', lt', irr', tr', A', hA'⟩ := hcell T hT
  let c : Code M := ⟨n, n', lt, lt', range (fun x => (A.idx x, A'.idx (f x)))⟩
  have hreal : c.Real δ f := by
    refine ⟨irr, tr, irr', tr', A, A', hA, hA', fun x => ⟨x, rfl⟩, ?_⟩
    rintro p ⟨x, rfl⟩
    exact ⟨x, rfl, rfl⟩
  obtain ⟨g, hg'⟩ := hB c S T hS hT f hf hreal
  obtain ⟨h1, h2⟩ := hg' hg
  exact ⟨g, h1, h2.mono (hBm ⟨c, rfl⟩)⟩

end MO

end PartP6

section PartP1

open Set Metric Topology

namespace MO

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- c is isometric on the interval from a to b. -/
def IsoOn {S : Type} [MetricSpace S] (c : ℝ → S) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (c s) (c t) = |s - t|

/-- Geodesic polar coordinates at p, valid at scale R. -/
structure Polar {S : Type} [MetricSpace S] (R : ℝ) (p : S) (Φ : E2 → S) : Prop where
  zero : Φ 0 = p
  line : ∀ u : E2, ‖u‖ = 1 → ∀ s t : ℝ, |s - t| < R → dist (Φ (s • u)) (Φ (t • u)) = |s - t|
  cont : ContinuousOn Φ (ball 0 R)
  inj : InjOn Φ (ball 0 R)
  surj : ∀ y, dist p y < R → ∃ v, ‖v‖ = dist p y ∧ Φ v = y
  geod : ∀ (a b : ℝ) (c : ℝ → S), a ≤ 0 → 0 ≤ b → b - a < R → IsoOn c a b → c 0 = p →
    ∃ u : E2, ‖u‖ = 1 ∧ ∀ t ∈ Icc a b, c t = Φ (t • u)

def Geo (S : Type) [MetricSpace S] (R : ℝ) : Prop := ∀ p : S, ∃ Φ : E2 → S, Polar R p Φ

section
variable {S : Type} [MetricSpace S] {R : ℝ}

lemma IsoOn.mono {c : ℝ → S} {a b a' b' : ℝ} (h : IsoOn c a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsoOn c a' b' := fun s hs t ht => h s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩

lemma IsoOn.comp_add {c : ℝ → S} {a b : ℝ} (h : IsoOn c a b) (t₀ : ℝ) :
    IsoOn (fun t => c (t₀ + t)) (a - t₀) (b - t₀) := by
  intro s hs t ht
  rw [h _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  congr 1; ring

lemma IsoOn.comp_neg {c : ℝ → S} {a b : ℝ} (h : IsoOn c a b) :
    IsoOn (fun t => c (-t)) (-b) (-a) := by
  intro s hs t ht
  rw [h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  rw [show -s - -t = -(s - t) by ring, abs_neg]

lemma IsoOn.continuousOn {c : ℝ → S} {a b : ℝ} (h : IsoOn c a b) : ContinuousOn c (Icc a b) := by
  have : LipschitzOnWith 1 c (Icc a b) := LipschitzOnWith.of_dist_le_mul (fun s hs t ht => by
    rw [h s hs t ht, Real.dist_eq]; simp)
  exact this.continuousOn

lemma IsoOn.concat {c₁ c₂ : ℝ → S} {a b e : ℝ} (h₁ : IsoOn c₁ a b) (h₂ : IsoOn c₂ b e)
    (hab : a ≤ b) (hbe : b ≤ e) (hb : c₁ b = c₂ b) (hd : dist (c₁ a) (c₂ e) = e - a) :
    IsoOn (fun t => if t ≤ b then c₁ t else c₂ t) a e := by
  -- mixed case
  have mix : ∀ s ∈ Icc a b, ∀ t ∈ Icc b e, dist (c₁ s) (c₂ t) = t - s := by
    intro s hs t ht
    have hs' : s ∈ Icc a b := hs
    have e1 : dist (c₁ a) (c₁ s) = s - a := by
      rw [h₁ a ⟨le_rfl, hab⟩ s hs, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
    have e2 : dist (c₁ s) (c₁ b) = b - s := by
      rw [h₁ s hs b ⟨hab, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    have e3 : dist (c₂ b) (c₂ t) = t - b := by
      rw [h₂ b ⟨le_rfl, hbe⟩ t ht, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    have e4 : dist (c₂ t) (c₂ e) = e - t := by
      rw [h₂ t ht e ⟨hbe, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    apply le_antisymm
    · calc dist (c₁ s) (c₂ t) ≤ dist (c₁ s) (c₁ b) + dist (c₁ b) (c₂ t) := dist_triangle _ _ _
        _ = t - s := by rw [e2, hb, e3]; ring
    · have := dist_triangle4 (c₁ a) (c₁ s) (c₂ t) (c₂ e)
      rw [hd, e1, e4] at this
      linarith
  intro s hs t ht
  simp only
  by_cases h1 : s ≤ b <;> by_cases h2 : t ≤ b
  · rw [if_pos h1, if_pos h2]; exact h₁ s ⟨hs.1, h1⟩ t ⟨ht.1, h2⟩
  · rw [if_pos h1, if_neg h2, mix s ⟨hs.1, h1⟩ t ⟨by linarith, ht.2⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  · rw [if_neg h1, if_pos h2, dist_comm, mix t ⟨ht.1, h2⟩ s ⟨by linarith, hs.2⟩,
      abs_of_nonneg (by linarith)]
  · rw [if_neg h1, if_neg h2]; exact h₂ s ⟨by linarith, hs.2⟩ t ⟨by linarith, ht.2⟩

lemma Polar.norm_eq {p : S} {Φ : E2 → S} (h : Polar R p Φ) {v : E2} (hv : ‖v‖ < R) :
    dist p (Φ v) = ‖v‖ := by
  by_cases h0 : v = 0
  · subst h0; rw [h.zero]; simp
  have hv0 : ‖v‖ ≠ 0 := by simpa using h0
  have := h.line (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]) 0 ‖v‖
    (by rw [zero_sub, abs_neg, abs_norm]; exact hv)
  rw [zero_smul, h.zero, smul_smul, mul_inv_cancel₀ hv0, one_smul, zero_sub, abs_neg, abs_norm] at this
  exact this

lemma Polar.isoOn {p : S} {Φ : E2 → S} (h : Polar R p Φ) {u : E2} (hu : ‖u‖ = 1) {a b : ℝ}
    (hab : b - a < R) : IsoOn (fun t => Φ (t • u)) a b := by
  intro s hs t ht
  apply h.line u hu
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

lemma Geo.unique (hG : Geo S R) {c c' : ℝ → S} {a b t₁ t₂ : ℝ} (h : IsoOn c a b)
    (h' : IsoOn c' a b) (hab : b - a < R) (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂)
    (e₁ : c t₁ = c' t₁) (e₂ : c t₂ = c' t₂) : ∀ t ∈ Icc a b, c t = c' t := by
  obtain ⟨Φ, hΦ⟩ := hG (c t₁)
  obtain ⟨u, hu, hcu⟩ := hΦ.geod (a - t₁) (b - t₁) _ (by linarith [h₁.1]) (by linarith [h₁.2])
    (by linarith) (h.comp_add t₁) (by simp)
  obtain ⟨u', hu', hcu'⟩ := hΦ.geod (a - t₁) (b - t₁) _ (by linarith [h₁.1]) (by linarith [h₁.2])
    (by linarith) (h'.comp_add t₁) (by simp [e₁])
  have k1 := hcu (t₂ - t₁) ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have k2 := hcu' (t₂ - t₁) ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  simp only [add_sub_cancel] at k1 k2
  have hlt : |t₂ - t₁| < R := by
    rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have huu : u = u' := by
    have := hΦ.inj (x₁ := (t₂ - t₁) • u) (x₂ := (t₂ - t₁) • u')
      (by rw [mem_ball_zero_iff, norm_smul, hu, mul_one]; exact hlt)
      (by rw [mem_ball_zero_iff, norm_smul, hu', mul_one]; exact hlt)
      (by rw [← k1, ← k2, e₂])
    exact smul_right_injective _ (sub_ne_zero.mpr hne.symm) this
  intro t ht
  have k3 := hcu (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have k4 := hcu' (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [add_sub_cancel] at k3 k4
  rw [k3, k4, huu]

lemma Geo.extend (hG : Geo S R) {c : ℝ → S} {a b : ℝ} (h : IsoOn c a b) (hab : a ≤ b)
    {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (hR : b' - a' < R) :
    ∃ c', IsoOn c' a' b' ∧ ∀ t ∈ Icc a b, c' t = c t := by
  obtain ⟨Φ, hΦ⟩ := hG (c a)
  obtain ⟨u, hu, hcu⟩ := hΦ.geod (a - a) (b - a) _ (by linarith) (by linarith)
    (by linarith) (h.comp_add a) (by simp)
  refine ⟨fun t => Φ ((t - a) • u), ?_, ?_⟩
  · intro s hs t ht
    simp only
    rw [hΦ.line u hu]
    · congr 1; ring
    · rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · intro t ht
    have := hcu (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [add_sub_cancel] at this
    exact this.symm

lemma Polar.exists_dir {p : S} {Φ : E2 → S} (h : Polar R p Φ) {y : S} (hy : dist p y < R) :
    ∃ u : E2, ‖u‖ = 1 ∧ Φ (dist p y • u) = y := by
  obtain ⟨v, hv, hvy⟩ := h.surj y hy
  by_cases h0 : v = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [← hv, h0]; simp only [norm_zero, zero_smul]; rw [← h0]; exact hvy
  · have hv0 : ‖v‖ ≠ 0 := by simpa using h0
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0], ?_⟩
    rw [← hv, smul_smul, mul_inv_cancel₀ hv0, one_smul]; exact hvy

lemma Geo.exists_geod (hG : Geo S R) {x y : S} (hxy : dist x y < R) :
    ∃ c : ℝ → S, IsoOn c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y := by
  obtain ⟨Φ, hΦ⟩ := hG x
  obtain ⟨u, hu, huy⟩ := hΦ.exists_dir hxy
  exact ⟨fun t => Φ (t • u), hΦ.isoOn hu (by linarith), by simp [hΦ.zero], huy⟩

/-- A point is determined by its distances to the endpoints of a segment. -/
lemma Geo.point_unique (hG : Geo S R) {c : ℝ → S} {d a : ℝ} (hc : IsoOn c 0 d) (hd : d < R)
    (ha : a ∈ Icc 0 d) {m : S} (h1 : dist (c 0) m = a) (h2 : dist m (c d) = d - a) : m = c a := by
  have hR : 0 < R := by linarith [ha.1, ha.2]
  obtain ⟨c₁, hc₁, e1, e2⟩ := hG.exists_geod (x := c 0) (y := m) (by rw [h1]; linarith [ha.2])
  obtain ⟨c₂, hc₂, e3, e4⟩ := hG.exists_geod (x := m) (y := c d) (by rw [h2]; linarith [ha.1])
  rw [h1] at hc₁ e2
  rw [h2] at hc₂ e4
  have hc₂' : IsoOn (fun t => c₂ (-a + t)) a d := by
    have := hc₂.comp_add (-a)
    simpa using this
  have hcat := hc₁.concat hc₂' ha.1 ha.2 (by simp [e2, e3]) (by
    simp only [e1]
    rw [show -a + d = d - a by ring, e4, hc 0 ⟨le_rfl, ha.1.trans ha.2⟩ d ⟨ha.1.trans ha.2, le_rfl⟩]
    rw [zero_sub, abs_neg, sub_zero, abs_of_nonneg (ha.1.trans ha.2)])
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h0 | h0
  · have ha0 : a = 0 := by linarith [ha.1, ha.2]
    rw [ha0] at h1 ⊢
    exact (dist_eq_zero.mp h1).symm
  have := hG.unique hcat hc (by linarith) (t₁ := 0) (t₂ := d) ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.ne
    (by rw [if_pos ha.1, e1]) (by
      split_ifs with h
      · have : a = d := le_antisymm ha.2 h
        rw [← this, e2]
        rw [this, sub_self] at h2
        rw [this]; exact dist_eq_zero.mp h2
      · rw [show -a + d = d - a by ring, e4]) a ha
  simp only [le_refl, if_true, e2] at this
  exact this

end

end MO

end PartP1

section PartP2

open Set Metric Topology Filter

namespace MO

variable {S : Type} [MetricSpace S] {R : ℝ}

lemma Geo.geoHom [CompactSpace S] (hG : Geo S R) : GeoHom S R := by
  classical
  choose Φ hΦ using hG
  have hv : ∀ x y : S, ∃ v : E2, dist x y < R → ‖v‖ = dist x y ∧ Φ x v = y := by
    intro x y
    by_cases h : dist x y < R
    · obtain ⟨v, h1, h2⟩ := (hΦ x).surj y h
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v hv using hv
  let F : (S × S) × ℝ → S := fun p => Φ p.1.1 (p.2 • v p.1.1 p.1.2)
  have h0 : ∀ x y, F ((x, y), 0) = x := by
    intro x y; simp only [F, zero_smul]; exact (hΦ x).zero
  have h1 : ∀ x y, dist x y < R → F ((x, y), 1) = y := by
    intro x y h; simp only [F, one_smul]; exact (hv x y h).2
  have hd : ∀ x y, dist x y < R → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (F ((x, y), s)) (F ((x, y), t)) = |s - t| * dist x y := by
    intro x y h s hs t ht
    obtain ⟨e1, e2⟩ := hv x y h
    simp only [F]
    by_cases hz : v x y = 0
    · rw [hz, smul_zero, smul_zero, dist_self, ← e1, hz, norm_zero, mul_zero]
    have hz' : ‖v x y‖ ≠ 0 := by simpa using hz
    have hu : ‖(‖v x y‖⁻¹ • v x y)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz']
    have e3 : ∀ r : ℝ, r • v x y = (r * ‖v x y‖) • (‖v x y‖⁻¹ • v x y) := by
      intro r; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hz', mul_one]
    have hst : |s - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [e3 s, e3 t, (hΦ x).line _ hu, ← sub_mul, abs_mul, abs_norm, e1]
    rw [← sub_mul, abs_mul, abs_norm, e1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg hst) h
  have hG : Geo S R := fun p => ⟨Φ p, hΦ p⟩
  have huniq : ∀ x y, dist x y < R → ∀ t ∈ Icc (0:ℝ) 1, ∀ m, dist x m = t * dist x y →
      dist m y = (1 - t) * dist x y → m = F ((x, y), t) := by
    intro x y h t ht m m1 m2
    by_cases hz : dist x y = 0
    · rw [hz, mul_zero] at m1 m2
      have e : x = m := dist_eq_zero.mp m1
      have := hd x y h 0 ⟨le_rfl, zero_le_one⟩ t ht
      rw [hz, mul_zero, h0, dist_eq_zero] at this
      rw [← this, e]
    have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    have hiso : IsoOn (fun τ => F ((x, y), τ / dist x y)) 0 (dist x y) := by
      intro s hs s' hs'
      rw [hd x y h _ ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩ _
        ⟨div_nonneg hs'.1 hpos.le, (div_le_one hpos).mpr hs'.2⟩, ← sub_div, abs_div,
        abs_of_pos hpos, div_mul_cancel₀ _ hz]
    have := hG.point_unique hiso h (a := t * dist x y)
      ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩ (m := m)
      (by rw [zero_div, h0, m1]) (by rw [div_self hz, h1 x y h, m2]; ring)
    rw [this, mul_div_cancel_right₀ _ hz]
  refine ⟨fun x y t => F ((x, y), t), ?_, fun x y h => ⟨h0 x y, h1 x y h, hd x y h⟩⟩
  rintro ⟨⟨x₀, y₀⟩, t₀⟩ ⟨hxy, ht₀⟩
  simp only [mem_ofPred_eq] at hxy
  apply isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => mem_univ _)
  intro m _ hm
  rw [mapClusterPt_iff_ultrafilter] at hm
  obtain ⟨U, hU, hm⟩ := hm
  have hUn : Tendsto id (U : Filter ((S × S) × ℝ)) (𝓝 ((x₀, y₀), t₀)) :=
    (hU.trans nhdsWithin_le_nhds)
  have hUK : ∀ᶠ q in (U : Filter ((S × S) × ℝ)), q ∈ ({p : S × S | dist p.1 p.2 < R} ×ˢ Icc (0:ℝ) 1) :=
    hU self_mem_nhdsWithin
  have tx : Tendsto (fun q : (S × S) × ℝ => q.1.1) U (𝓝 x₀) :=
    (((continuous_fst.comp continuous_fst).tendsto _).comp hUn)
  have ty : Tendsto (fun q : (S × S) × ℝ => q.1.2) U (𝓝 y₀) :=
    (((continuous_snd.comp continuous_fst).tendsto _).comp hUn)
  have tt : Tendsto (fun q : (S × S) × ℝ => q.2) U (𝓝 t₀) :=
    ((continuous_snd.tendsto _).comp hUn)
  apply huniq x₀ y₀ hxy t₀ ht₀ m
  · refine tendsto_nhds_unique (tx.dist hm) ?_
    refine Tendsto.congr' ?_ (tt.mul (tx.dist ty))
    filter_upwards [hUK] with q hq
    have := hd q.1.1 q.1.2 hq.1 0 ⟨le_rfl, zero_le_one⟩ q.2 hq.2
    rw [h0, zero_sub, abs_neg, abs_of_nonneg hq.2.1] at this
    exact this.symm
  · refine tendsto_nhds_unique (hm.dist ty) ?_
    refine Tendsto.congr' ?_ ((tendsto_const_nhds.sub tt).mul (tx.dist ty))
    filter_upwards [hUK] with q hq
    have := hd q.1.1 q.1.2 hq.1 q.2 hq.2 1 ⟨zero_le_one, le_rfl⟩
    rw [h1 _ _ hq.1, abs_sub_comm, abs_of_nonneg (by linarith [hq.2.2])] at this
    exact this.symm

end MO

end PartP2

section PartP3

open Set Metric Topology Filter

namespace MO

variable {S : Type} [MetricSpace S] {R : ℝ}

theorem coneDec_of_le [CompactSpace S] (hG : Geo S R) {Sig : Type} [Finite Sig] (sig : S → Sig)
    (Le : S → S → Prop) (hrefl : ∀ x, Le x x) (htrans : ∀ x y z, Le x y → Le y z → Le x z)
    (hsig : ∀ x y, sig x = sig y ↔ (Le x y ∧ Le y x))
    (hclosed : ∀ x, IsClosed {y | Le y x})
    {δ : ℝ} (hδ : δ < R) (hsmall : ∀ x y, Le y x → dist x y ≤ δ)
    (hstar : ∀ (c : ℝ → S) (d : ℝ), 0 < d → d < R → IsoOn c 0 d → Le (c d) (c 0) →
      ∀ t ∈ Ico 0 d, Le (c t) (c 0) ∧ Le (c 0) (c t))
    (hray : ∀ o x, x ≠ o → Le x o → Le o x → ∃ (c : ℝ → S) (T : ℝ), IsoOn c 0 T ∧
      dist o x < T ∧ T < R ∧ c 0 = o ∧ c (dist o x) = x ∧ Le (c T) o ∧ ¬ Le o (c T)) :
    ∃ n : Fin (Nat.card Sig + 1), ∃ lt : Fin n → Fin n → Prop,
      (∀ c, ¬ lt c c) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
        ∃ A : ConeDec (X := S) lt, A.Small δ := by
  classical
  obtain ⟨sg, hsgc, hsg⟩ := hG.geoHom
  let C := range sig
  let e : C ≃ Fin (Nat.card C) := Finite.equivFin C
  have hcard : Nat.card C ≤ Nat.card Sig :=
    Nat.card_le_card_of_injective (Subtype.val : C → Sig) Subtype.val_injective
  refine ⟨⟨Nat.card C, Nat.lt_succ_of_le hcard⟩, ?_⟩
  simp only
  let ctr : Fin (Nat.card C) → S := fun c => (e.symm c).2.choose
  have hctr : ∀ c, sig (ctr c) = (e.symm c).1 := fun c => (e.symm c).2.choose_spec
  let idx : S → Fin (Nat.card C) := fun x => e ⟨sig x, x, rfl⟩
  have hidx : ∀ x, sig (ctr (idx x)) = sig x := by
    intro x; rw [hctr]; simp only [idx]; rw [e.symm_apply_apply]
  have hidc : ∀ c, idx (ctr c) = c := by
    intro c
    have : (⟨sig (ctr c), ctr c, rfl⟩ : C) = e.symm c := Subtype.ext (hctr c)
    simp only [idx]; rw [this]; exact e.apply_symm_apply c
  have hidxeq : ∀ x y, idx x = idx y ↔ (Le x y ∧ Le y x) := by
    intro x y
    rw [← hsig]
    exact ⟨fun h => congrArg Subtype.val (e.injective h), fun h => congrArg e (Subtype.ext h)⟩
  let lt : Fin (Nat.card C) → Fin (Nat.card C) → Prop :=
    fun a b => Le (ctr a) (ctr b) ∧ ¬ Le (ctr b) (ctr a)
  have hE : ∀ x, Le x (ctr (idx x)) ∧ Le (ctr (idx x)) x := fun x =>
    (hsig _ _).mp (hidx x).symm
  have hltc : ∀ y c, lt (idx y) c ↔ (Le y (ctr c) ∧ ¬ Le (ctr c) y) := by
    intro y c
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨htrans _ _ _ (hE y).1 h1, fun h => h2 (htrans _ _ _ h (hE y).1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨htrans _ _ _ (hE y).2 h1, fun h => h2 (htrans _ _ _ h (hE y).2)⟩
  have hlec : ∀ y c, (idx y = c ∨ lt (idx y) c) ↔ Le y (ctr c) := by
    intro y c
    rw [hltc]
    constructor
    · rintro (h | h)
      · rw [← h]; exact (hE y).1
      · exact h.1
    · intro h
      by_cases h' : Le (ctr c) y
      · left
        have := (hidxeq y (ctr c)).mpr ⟨h, h'⟩
        rw [this, hidc]
      · right; exact ⟨h, h'⟩
  -- basic facts on segments
  have hdlt : ∀ y c, lt (idx y) c → dist (ctr c) y < R := by
    intro y c h
    exact (hsmall _ _ ((hltc y c).mp h).1).trans_lt hδ
  have hdpos : ∀ y c, lt (idx y) c → 0 < dist (ctr c) y := by
    intro y c h
    apply dist_pos.mpr
    rintro heq
    apply ((hltc y c).mp h).2
    rw [heq]; exact hrefl _
  have hiso : ∀ x y, dist x y < R → 0 < dist x y →
      IsoOn (fun τ => sg x y (τ / dist x y)) 0 (dist x y) := by
    intro x y h hpos s hs s' hs'
    rw [(hsg x y h).2.2 _ ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩ _
      ⟨div_nonneg hs'.1 hpos.le, (div_le_one hpos).mpr hs'.2⟩, ← sub_div, abs_div,
      abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  have hdist : ∀ x y, dist x y < R → ∀ t ∈ Icc (0:ℝ) 1, dist x (sg x y t) = t * dist x y := by
    intro x y h t ht
    have := (hsg x y h).2.2 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [(hsg x y h).1, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
    exact this
  have hinj1 : ∀ c y y' t t', lt (idx y) c → lt (idx y') c → 0 < t → t < 1 → 0 < t' → t' < 1 →
      sg (ctr c) y t = sg (ctr c) y' t' → dist (ctr c) y ≤ dist (ctr c) y' → y = y' ∧ t = t' := by
    intro c y y' t t' hy hy' ht0 ht1 ht0' ht1' heq hle
    have r1 := hdlt y c hy
    have r2 := hdlt y' c hy'
    have p1 := hdpos y c hy
    have p2 := hdpos y' c hy'
    have d1 := hdist _ _ r1 t ⟨ht0.le, ht1.le⟩
    have d2 := hdist _ _ r2 t' ⟨ht0'.le, ht1'.le⟩
    rw [heq, d2] at d1
    have i1 := hiso _ _ r1 p1
    have i2 := (hiso _ _ r2 p2).mono le_rfl hle
    have hu := hG.unique i1 i2 (by linarith) (t₁ := 0) (t₂ := t * dist (ctr c) y)
      ⟨le_rfl, p1.le⟩ ⟨by positivity, mul_le_of_le_one_left p1.le ht1.le⟩ (by positivity)
      (by simp only [zero_div]; rw [(hsg _ _ r1).1, (hsg _ _ r2).1])
      (by rw [mul_div_cancel_right₀ _ p1.ne', ← d1, mul_div_cancel_right₀ _ p2.ne', heq])
      (dist (ctr c) y) ⟨p1.le, le_rfl⟩
    simp only [div_self p1.ne'] at hu
    rw [(hsg _ _ r1).2.1] at hu
    rcases eq_or_lt_of_le hle with h | h
    · rw [h, div_self p2.ne', (hsg _ _ r2).2.1] at hu
      refine ⟨hu, ?_⟩
      rw [h] at d1
      exact (mul_right_cancel₀ p2.ne' d1).symm
    · exfalso
      have hs := hstar _ _ p2 r2 (hiso _ _ r2 p2) (by
        simp only [zero_div, div_self p2.ne']
        rw [(hsg _ _ r2).1, (hsg _ _ r2).2.1]; exact ((hltc y' c).mp hy').1)
        (dist (ctr c) y) ⟨p1.le, h⟩
      simp only [zero_div] at hs
      rw [← hu, (hsg _ _ r2).1] at hs
      exact ((hltc y c).mp hy).2 hs.2
  have hA : ∃ A : ConeDec (X := S) lt, A.idx = idx := by
    refine ⟨{ idx := idx, ctr := ctr, cone := fun c y t => sg (ctr c) y t, idx_ctr := hidc,
              closed := ?_, cont := ?_, cone_zero := ?_, cone_one := ?_, idx_cone := ?_,
              cone_inj := ?_, cone_ne := ?_, cover := ?_ }, rfl⟩
    · intro c
      have : {x | idx x = c ∨ lt (idx x) c} = {x | Le x (ctr c)} := by
        ext x; exact hlec x c
      rw [this]; exact hclosed _
    · intro c
      have h1 : ContinuousOn (fun p : S × ℝ => ((ctr c, p.1), p.2)) ({y | lt (idx y) c} ×ˢ Icc (0:ℝ) 1) := by
        fun_prop
      exact hsgc.comp h1 (fun p hp => ⟨hdlt _ _ hp.1, hp.2⟩)
    · intro c y hy; exact (hsg _ _ (hdlt y c hy)).1
    · intro c y hy; exact (hsg _ _ (hdlt y c hy)).2.1
    · intro c y t hy ht0 ht1
      have r1 := hdlt y c hy
      have p1 := hdpos y c hy
      have hs := hstar _ _ p1 r1 (hiso _ _ r1 p1) (by
        simp only [zero_div, div_self p1.ne']
        rw [(hsg _ _ r1).1, (hsg _ _ r1).2.1]; exact ((hltc y c).mp hy).1)
        (t * dist (ctr c) y) ⟨by positivity, by nlinarith⟩
      simp only [zero_div, mul_div_cancel_right₀ _ p1.ne'] at hs
      rw [(hsg _ _ r1).1] at hs
      rw [← hidc c, hidxeq]
      rw [hidc]
      exact hs
    · intro c y y' t t' hy hy' ht0 ht1 ht0' ht1' heq
      rcases le_total (dist (ctr c) y) (dist (ctr c) y') with h | h
      · exact hinj1 c y y' t t' hy hy' ht0 ht1 ht0' ht1' heq h
      · obtain ⟨a, b⟩ := hinj1 c y' y t' t hy' hy ht0' ht1' ht0 ht1 heq.symm h
        exact ⟨a.symm, b.symm⟩
    · intro c y t hy ht0 ht1 heq
      have r1 := hdlt y c hy
      have p1 := hdpos y c hy
      have d1 := hdist _ _ r1 t ⟨ht0.le, ht1.le⟩
      rw [heq, dist_self] at d1
      have : 0 < t * dist (ctr c) y := by positivity
      linarith
    · intro x
      by_cases hx : x = ctr (idx x)
      · left; exact hx
      right
      obtain ⟨c, T, hc, hT1, hT2, c0, cx, l1, l2⟩ := hray (ctr (idx x)) x hx (hE x).1 (hE x).2
      have hpos : 0 < dist (ctr (idx x)) x := dist_pos.mpr (Ne.symm hx)
      have hTpos : 0 < T := hpos.trans hT1
      have hlt : lt (idx (c T)) (idx x) := (hltc _ _).mpr ⟨l1, l2⟩
      have r1 := hdlt _ _ hlt
      have p1 := hdpos _ _ hlt
      have hdT : dist (ctr (idx x)) (c T) = T := by
        rw [← c0, hc 0 ⟨le_rfl, hTpos.le⟩ T ⟨hTpos.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos hTpos]
      refine ⟨c T, dist (ctr (idx x)) x / T, hlt, by positivity, (div_lt_one hTpos).mpr hT1, ?_⟩
      have i1 := hiso _ _ r1 p1
      rw [hdT] at i1
      have := hG.unique hc i1 (by linarith) (t₁ := 0) (t₂ := T) ⟨le_rfl, hTpos.le⟩ ⟨hTpos.le, le_rfl⟩
        hTpos.ne (by simp only [zero_div]; rw [(hsg _ _ r1).1, c0])
        (by simp only [div_self hTpos.ne']; rw [(hsg _ _ r1).2.1])
        (dist (ctr (idx x)) x) ⟨hpos.le, hT1.le⟩
      rw [cx] at this
      exact this
  obtain ⟨A, hAi⟩ := hA
  refine ⟨lt, fun c h => h.2 h.1, ?_, A, ?_⟩
  · intro a b c h1 h2
    exact ⟨htrans _ _ _ h1.1 h2.1, fun h => h1.2 (htrans _ _ _ h2.1 h)⟩
  · intro x y h
    rw [hAi] at h
    rw [dist_comm]
    apply hsmall
    exact htrans _ _ _ ((hlec x (idx y)).mp h) (hE y).2

end MO

end PartP3

section PartP4

open Set Metric Topology Filter

namespace MO

/-- A cover by small convex polygons together with the lines that are used to cut them. -/
structure Patches (S : Type) [MetricSpace S] (δ : ℝ) (I K : Type) where
  f : I → S → ℝ
  V : K → Set S
  P : K → Set S
  J : K → Set I
  N : K → Set I
  τ : K → I → SignType
  hP : ∀ k y, y ∈ P k ↔ (y ∈ V k ∧ ∀ i ∈ J k, SignType.sign (f i y) = 0 ∨ SignType.sign (f i y) = τ k i)
  closed : ∀ k, IsClosed (P k)
  cover : ∀ x, ∃ k, x ∈ P k
  compat : ∀ k k' z, z ∈ P k → z ∈ P k' → J k' ⊆ N k ∧ P k ⊆ V k'
  inV : ∀ k x y, x ∈ P k → dist x y ≤ 2 * δ → y ∈ V k
  small : ∀ k x y, x ∈ P k → y ∈ P k → dist x y ≤ δ
  cont : ∀ k, ∀ i ∈ N k, ContinuousOn (f i) (V k)
  hp1 : ∀ k, ∀ i ∈ N k, ∀ (c : ℝ → S) (d : ℝ), 0 < d → d ≤ 2 * δ → IsoOn c 0 d →
    (∀ t ∈ Icc 0 d, c t ∈ V k) →
    (SignType.sign (f i (c d)) = 0 ∨ SignType.sign (f i (c d)) = SignType.sign (f i (c 0))) →
    ∀ t ∈ Ico 0 d, SignType.sign (f i (c t)) = SignType.sign (f i (c 0))
  hp2 : ∀ k, ∀ i ∈ N k, ∀ (c : ℝ → S) (d t₁ : ℝ), 0 < t₁ → t₁ ≤ d → d ≤ 2 * δ → IsoOn c 0 d →
    (∀ t ∈ Icc 0 d, c t ∈ V k) → f i (c 0) = 0 → f i (c t₁) = 0 → ∀ t ∈ Icc 0 d, f i (c t) = 0

lemma isClosed_sign (s : SignType) :
    IsClosed {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = s} := by
  cases s with
  | zero =>
    have : {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = SignType.zero} = {0} := by
      ext r
      simp only [mem_ofPred_eq, mem_singleton_iff, sign_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact sign_eq_zero_iff.mp h
      · intro h; left; exact h
    rw [this]; exact isClosed_singleton
  | pos =>
    have : {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = SignType.pos} = Ici 0 := by
      ext r
      simp only [mem_ofPred_eq, mem_Ici, sign_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exact h.ge
        · exact (sign_eq_one_iff.mp h).le
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · left; exact h.symm
        · right; exact sign_eq_one_iff.mpr h
    rw [this]; exact isClosed_Ici
  | neg =>
    have : {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = SignType.neg} = Iic 0 := by
      ext r
      simp only [mem_ofPred_eq, mem_Iic, sign_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exact h.le
        · exact (sign_eq_neg_one_iff.mp h).le
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · left; exact h
        · right; exact sign_eq_neg_one_iff.mpr h
    rw [this]; exact isClosed_Iic

variable {S : Type} [MetricSpace S] {R δ : ℝ} {I K : Type}

/-- y lies in the closed cell of x. -/
def Patches.Le (A : Patches S δ I K) (y x : S) : Prop :=
  ∀ k, x ∈ A.P k → (y ∈ A.P k ∧ ∀ i ∈ A.N k, SignType.sign (A.f i y) = 0 ∨
    SignType.sign (A.f i y) = SignType.sign (A.f i x))

theorem Patches.cells [CompactSpace S] (hG : Geo S R) (A : Patches S δ I K) [Finite I] [Finite K]
    (hδ0 : 0 < δ) (hδ : 2 * δ < R) :
    ∃ n : Fin (Nat.card (K → Prop × (I → SignType)) + 1), ∃ lt : Fin n → Fin n → Prop,
      (∀ c, ¬ lt c c) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
        ∃ D : ConeDec (X := S) lt, D.Small δ := by
  classical
  let sig : S → (K → Prop × (I → SignType)) := fun x k =>
    (x ∈ A.P k, fun i => if x ∈ A.P k ∧ i ∈ A.N k then SignType.sign (A.f i x) else 0)
  have hrefl : ∀ x, A.Le x x := fun x k hk => ⟨hk, fun i _ => Or.inr rfl⟩
  have htrans : ∀ x y z, A.Le x y → A.Le y z → A.Le x z := by
    intro x y z h1 h2 k hk
    obtain ⟨h3, h4⟩ := h2 k hk
    obtain ⟨h5, h6⟩ := h1 k h3
    refine ⟨h5, fun i hi => ?_⟩
    rcases h6 i hi with h | h
    · exact Or.inl h
    · rw [h]; exact h4 i hi
  have hsig : ∀ x y, sig x = sig y ↔ (A.Le x y ∧ A.Le y x) := by
    intro x y
    constructor
    · intro h
      have h1 : ∀ k, (x ∈ A.P k ↔ y ∈ A.P k) := fun k => by
        have := congrArg Prod.fst (congrFun h k)
        exact iff_of_eq this
      have h2 : ∀ k, x ∈ A.P k → ∀ i ∈ A.N k, SignType.sign (A.f i x) = SignType.sign (A.f i y) := by
        intro k hk i hi
        have := congrFun (congrArg Prod.snd (congrFun h k)) i
        simp only [sig] at this
        rwa [if_pos ⟨hk, hi⟩, if_pos ⟨(h1 k).mp hk, hi⟩] at this
      exact ⟨fun k hk => ⟨(h1 k).mpr hk, fun i hi => Or.inr (h2 k ((h1 k).mpr hk) i hi)⟩,
        fun k hk => ⟨(h1 k).mp hk, fun i hi => Or.inr (h2 k hk i hi).symm⟩⟩
    · rintro ⟨h1, h2⟩
      funext k
      have h3 : x ∈ A.P k ↔ y ∈ A.P k := ⟨fun h => (h2 k h).1, fun h => (h1 k h).1⟩
      simp only [sig]
      refine Prod.ext (propext h3) ?_
      funext i
      simp only
      by_cases hk : x ∈ A.P k ∧ i ∈ A.N k
      · rw [if_pos hk, if_pos ⟨h3.mp hk.1, hk.2⟩]
        rcases (h2 k hk.1).2 i hk.2 with h | h
        · rcases (h1 k (h3.mp hk.1)).2 i hk.2 with h' | h'
          · rw [h, h']
          · exact h'
        · exact h.symm
      · rw [if_neg hk, if_neg (fun h => hk ⟨h3.mpr h.1, h.2⟩)]
  have hPV : ∀ k, A.P k ⊆ A.V k := fun k y hy => ((A.hP k y).mp hy).1
  have hJN : ∀ k x, x ∈ A.P k → A.J k ⊆ A.N k := fun k x hx => (A.compat k k x hx hx).1
  have hclosed : ∀ x, IsClosed {y | A.Le y x} := by
    intro x
    have : {y | A.Le y x} = ⋂ k, ⋂ (_ : x ∈ A.P k), (A.P k ∩ ⋂ i, ⋂ (_ : i ∈ A.N k),
        (A.P k ∩ (A.f i) ⁻¹' {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = SignType.sign (A.f i x)})) := by
      ext y
      simp only [Patches.Le, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
      constructor
      · intro h k hk; exact ⟨(h k hk).1, fun i hi => ⟨(h k hk).1, (h k hk).2 i hi⟩⟩
      · intro h k hk; exact ⟨(h k hk).1, fun i hi => ((h k hk).2 i hi).2⟩
    rw [this]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => (A.closed k).inter
      (isClosed_iInter fun i => isClosed_iInter fun hi => ?_)
    exact ((A.cont k i hi).mono (hPV k)).preimage_isClosed_of_isClosed (A.closed k) (isClosed_sign _)
  have hsmall : ∀ x y, A.Le y x → dist x y ≤ δ := by
    intro x y h
    obtain ⟨k, hk⟩ := A.cover x
    exact A.small k x y hk (h k hk).1
  refine coneDec_of_le hG sig A.Le hrefl htrans hsig hclosed (by linarith) hsmall ?_ ?_
  · -- star property
    intro c d hd0 hdR hc hle t ht
    have hdist : ∀ t ∈ Icc 0 d, dist (c 0) (c t) = t := by
      intro t ht
      rw [hc 0 ⟨le_rfl, hd0.le⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have hdδ : d ≤ δ := by
      rw [← hdist d ⟨hd0.le, le_rfl⟩]; exact hsmall _ _ hle
    have hsgn : ∀ k, c 0 ∈ A.P k → ∀ i ∈ A.N k,
        SignType.sign (A.f i (c t)) = SignType.sign (A.f i (c 0)) := by
      intro k hk i hi
      refine A.hp1 k i hi c d hd0 (by linarith) hc ?_ ((hle k hk).2 i hi) t ht
      intro t' ht'
      apply A.inV k (c 0) _ hk
      rw [hdist t' ht']; linarith [ht'.2]
    have hin : ∀ k, c 0 ∈ A.P k → c t ∈ A.P k := by
      intro k hk
      rw [A.hP]
      refine ⟨A.inV k (c 0) _ hk (by rw [hdist t ⟨ht.1, ht.2.le⟩]; linarith [ht.2]), fun i hi => ?_⟩
      rw [hsgn k hk i (hJN k _ hk hi)]
      exact ((A.hP k _).mp hk).2 i hi
    refine ⟨fun k hk => ⟨hin k hk, fun i hi => Or.inr (hsgn k hk i hi)⟩, fun k hk => ?_⟩
    obtain ⟨k₀, hk₀⟩ := A.cover (c 0)
    obtain ⟨h1, h2⟩ := A.compat k₀ k (c t) (hin k₀ hk₀) hk
    have h3 : c 0 ∈ A.P k := by
      rw [A.hP]
      refine ⟨h2 hk₀, fun i hi => ?_⟩
      rw [← hsgn k₀ hk₀ i (h1 hi)]
      exact ((A.hP k _).mp hk).2 i hi
    exact ⟨h3, fun i hi => Or.inr (hsgn k h3 i hi).symm⟩
  · -- ray property
    intro o x hxo h1 h2
    have hd0 : 0 < dist o x := dist_pos.mpr (Ne.symm hxo)
    have hdδ : dist o x ≤ δ := hsmall _ _ h1
    obtain ⟨c₀, hc₀, c00, c01⟩ := hG.exists_geod (x := o) (y := x) (by linarith)
    obtain ⟨c, hc, hcc⟩ := hG.extend hc₀ hd0.le (a' := 0) (b' := 2 * δ) le_rfl (by linarith) (by linarith)
    have c0 : c 0 = o := by rw [hcc 0 ⟨le_rfl, hd0.le⟩, c00]
    have cx : c (dist o x) = x := by rw [hcc _ ⟨hd0.le, le_rfl⟩, c01]
    have hdist : ∀ t ∈ Icc 0 (2 * δ), dist o (c t) = t := by
      intro t ht
      rw [← c0, hc 0 ⟨le_rfl, by linarith⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    let B : Set ℝ := Icc 0 (2 * δ) ∩ c ⁻¹' {y | A.Le y o}
    have hBc : IsCompact B := by
      apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
      exact hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (hclosed o)
    have hdB : dist o x ∈ B := ⟨⟨hd0.le, by linarith⟩, by
      show A.Le (c (dist o x)) o
      rw [cx]; exact h1⟩
    have hTB : sSup B ∈ B := hBc.sSup_mem ⟨_, hdB⟩
    set T := sSup B with hT
    have hdT : dist o x ≤ T := le_csSup hBc.bddAbove hdB
    have hT0 : 0 < T := hd0.trans_le hdT
    have hTδ : T ≤ δ := by
      rw [← hdist T hTB.1]; exact hsmall _ _ hTB.2
    have hnot : ¬ A.Le o (c T) := by
      intro hcon
      have hTle : A.Le (c T) o := hTB.2
      have hcV : ∀ k, o ∈ A.P k → ∀ t ∈ Icc 0 (2 * δ), c t ∈ A.V k := by
        intro k hk t ht
        apply A.inV k o _ hk
        rw [hdist t ht]; exact ht.2
      have hsT : ∀ k, o ∈ A.P k → ∀ i ∈ A.N k,
          SignType.sign (A.f i (c T)) = SignType.sign (A.f i o) := by
        intro k hk i hi
        rcases (hTle k hk).2 i hi with h | h
        · rcases (hcon k (hTle k hk).1).2 i hi with h' | h'
          · rw [h, h']
          · exact h'.symm
        · exact h
      have hev : ∀ᶠ t in 𝓝[Icc 0 (2 * δ)] T, ∀ k, ∀ i, o ∈ A.P k → i ∈ A.N k →
          SignType.sign (A.f i (c t)) = SignType.sign (A.f i o) := by
        rw [eventually_all]; intro k
        rw [eventually_all]; intro i
        by_cases hk : o ∈ A.P k
        swap
        · exact Eventually.of_forall fun _ h => absurd h hk
        by_cases hi : i ∈ A.N k
        swap
        · exact Eventually.of_forall fun _ _ h => absurd h hi
        by_cases hz : A.f i o = 0
        · have hzT : A.f i (c T) = 0 := by
            rw [← sign_eq_zero_iff, hsT k hk i hi, sign_eq_zero_iff]; exact hz
          have hall := A.hp2 k i hi c (2 * δ) T hT0 (by linarith) le_rfl hc (hcV k hk) (by rw [c0]; exact hz) hzT
          filter_upwards [self_mem_nhdsWithin] with t ht _ _
          rw [hall t ht, hz]
        · have hzT : A.f i (c T) ≠ 0 := by
            rw [← sign_ne_zero, hsT k hk i hi, sign_ne_zero]; exact hz
          have hcts : ContinuousWithinAt (fun t => A.f i (c t)) (Icc 0 (2 * δ)) T :=
            ((A.cont k i hi).comp hc.continuousOn (hcV k hk)) T hTB.1
          rcases lt_or_gt_of_ne hzT with hneg | hpos
          · filter_upwards [hcts.eventually (Iio_mem_nhds hneg)] with t ht _ _
            rw [← hsT k hk i hi, sign_neg hneg, sign_neg ht]
          · filter_upwards [hcts.eventually (Ioi_mem_nhds hpos)] with t ht _ _
            rw [← hsT k hk i hi, sign_pos hpos, sign_pos ht]
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨η, hη, hev⟩ := hev
      let t := T + min (η / 2) δ
      have ht1 : T < t := by simp only [t]; have : 0 < min (η/2) δ := lt_min (by linarith) hδ0; linarith
      have ht2 : t ∈ Icc 0 (2 * δ) := ⟨by linarith, by
        simp only [t]; have := min_le_right (η/2) δ; linarith⟩
      have ht3 : dist t T < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        simp only [t]; have := min_le_left (η/2) δ; linarith
      have hev' := hev ht3 ht2
      have : t ∈ B := by
        refine ⟨ht2, fun k hk => ⟨?_, fun i hi => Or.inr (hev' k i hk hi)⟩⟩
        rw [A.hP]
        refine ⟨hcV k hk t ht2, fun i hi => ?_⟩
        rw [hev' k i hk (hJN k _ hk hi)]
        exact ((A.hP k _).mp hk).2 i hi
      have := le_csSup hBc.bddAbove this
      linarith
    refine ⟨c, T, hc.mono le_rfl (by linarith), ?_, by linarith, c0, cx, hTB.2, hnot⟩
    apply lt_of_le_of_ne hdT
    intro heq
    apply hnot
    rw [← heq, cx]; exact h2

end MO

end PartP4

section PartL1

open Set Metric Topology Filter

namespace MO

/-- Oriented area in the plane. -/
def om (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma om_smul (u v : E2) (t : ℝ) : om u (t • v) = t * om u v := by
  simp only [om, PiLp.smul_apply, smul_eq_mul]; ring

lemma om_neg_left (u v : E2) : om (-u) v = - om u v := by
  simp only [om, PiLp.neg_apply]; ring

lemma om_neg (u v : E2) : om u (-v) = - om u v := by
  simp only [om, PiLp.neg_apply]; ring

lemma om_add (u v w : E2) : om u (v + w) = om u v + om u w := by
  simp only [om, PiLp.add_apply]; ring

lemma om_self (u : E2) : om u u = 0 := by simp only [om]; ring

lemma om_continuous (u : E2) : Continuous (om u) := by
  unfold om; fun_prop

lemma om_linear (u : E2) : IsLinearMap ℝ (om u) :=
  ⟨om_add u, fun c x => by rw [om_smul, smul_eq_mul]⟩

lemma norm_one_iff (u : E2) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp

lemma eq_smul_of_om {u v : E2} (hu : ‖u‖ = 1) (h : om u v = 0) : v = (u 0 * v 0 + u 1 * v 1) • u := by
  rw [norm_one_iff] at hu
  simp only [om] at h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    linear_combination (- v 0) * hu - u 1 * h
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination (- v 1) * hu + u 0 * h

/-- Rotation by a right angle. -/
def rot (u : E2) : E2 := !₂[- u 1, u 0]

lemma om_rot {u : E2} (hu : ‖u‖ = 1) : om u (rot u) = 1 := by
  rw [norm_one_iff] at hu
  simp only [om, rot]
  simp
  linarith

lemma norm_rot {u : E2} (hu : ‖u‖ = 1) : ‖rot u‖ = 1 := by
  rw [norm_one_iff] at hu ⊢
  simp only [rot]
  simp
  linarith

variable {S : Type} [MetricSpace S] {R : ℝ}

lemma Polar.exists_inv {p : S} {Φ : E2 → S} (h : Polar R p Φ) :
    ∃ Ψ : S → E2, (∀ v, ‖v‖ < R → Ψ (Φ v) = v) ∧
      (∀ y, dist p y < R → ‖Ψ y‖ = dist p y ∧ Φ (Ψ y) = y) ∧ ContinuousOn Ψ (ball p R) := by
  classical
  have hv : ∀ y : S, ∃ v : E2, dist p y < R → ‖v‖ = dist p y ∧ Φ v = y := by
    intro y
    by_cases hy : dist p y < R
    · obtain ⟨v, h1, h2⟩ := h.surj y hy
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hy⟩
  choose Ψ hΨ using hv
  refine ⟨Ψ, ?_, hΨ, ?_⟩
  · intro v hv
    have h1 : dist p (Φ v) < R := by rw [h.norm_eq hv]; exact hv
    obtain ⟨h2, h3⟩ := hΨ _ h1
    exact h.inj (by rw [mem_ball_zero_iff, h2]; exact h1) (by rw [mem_ball_zero_iff]; exact hv) h3
  · intro y₀ hy₀
    rw [mem_ball, dist_comm] at hy₀
    obtain ⟨r, hr1, hr2⟩ := exists_between hy₀
    have hev : ∀ᶠ y in 𝓝[ball p R] y₀, Ψ y ∈ closedBall (0:E2) r := by
      have : ∀ᶠ y in 𝓝 y₀, dist p y < r :=
        (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hr1
      filter_upwards [nhdsWithin_le_nhds this] with y hy
      rw [mem_closedBall_zero_iff, (hΨ y (hy.trans hr2)).1]; exact hy.le
    apply (isCompact_closedBall (0:E2) r).tendsto_nhds_of_unique_mapClusterPt hev
    intro v hvr hv
    rw [mem_closedBall_zero_iff] at hvr
    rw [mapClusterPt_iff_ultrafilter] at hv
    obtain ⟨U, hU, hv⟩ := hv
    have h1 : ContinuousAt Φ v :=
      h.cont.continuousAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
    have h2 : Tendsto (fun y => Φ (Ψ y)) U (𝓝 (Φ v)) := h1.tendsto.comp hv
    have h3 : Tendsto (fun y => Φ (Ψ y)) U (𝓝 y₀) := by
      have : Tendsto (fun y : S => y) U (𝓝 y₀) := hU.trans nhdsWithin_le_nhds
      refine this.congr' ?_
      have hm : ∀ᶠ y in (U : Filter S), y ∈ ball p R := hU self_mem_nhdsWithin
      filter_upwards [hm] with y hy
      rw [mem_ball, dist_comm] at hy
      exact (hΨ y hy).2.symm
    have h4 := tendsto_nhds_unique h2 h3
    obtain ⟨h5, h6⟩ := hΨ y₀ hy₀
    exact h.inj (by rw [mem_ball_zero_iff]; linarith) (by rw [mem_ball_zero_iff, h5]; exact hy₀)
      (by rw [h4, h6])

/-- g measures the side of the line through p in direction u. -/
structure LineAt (R : ℝ) (p : S) (Φ : E2 → S) (u : E2) (g : S → ℝ) : Prop where
  cont : ContinuousOn g (ball p R)
  val : ∀ v, ‖v‖ < R → g (Φ v) = om u v

lemma Polar.exists_line {p : S} {Φ : E2 → S} (h : Polar R p Φ) (u : E2) :
    ∃ g, LineAt R p Φ u g := by
  obtain ⟨Ψ, h1, -, h3⟩ := h.exists_inv
  exact ⟨fun y => om u (Ψ y), (om_continuous u).comp_continuousOn h3, fun v hv => by rw [h1 v hv]⟩

lemma LineAt.neg {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ} (h : LineAt R p Φ u g) :
    LineAt R p Φ (-u) (fun y => - g y) :=
  ⟨h.cont.neg, fun v hv => by rw [h.val v hv, om_neg_left]⟩

lemma LineAt.smul_zero {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ} (h : LineAt R p Φ u g)
    (hu : ‖u‖ = 1) {t : ℝ} (ht : |t| < R) : g (Φ (t • u)) = 0 := by
  rw [h.val _ (by rw [norm_smul, hu, mul_one]; exact ht), om_smul, om_self, mul_zero]

lemma LineAt.of_zero {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ} (h : LineAt R p Φ u g)
    (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {y : S} (hy : dist p y < R) (h0 : g y = 0) :
    ∃ t : ℝ, |t| = dist p y ∧ Φ (t • u) = y := by
  obtain ⟨v, hv, hvy⟩ := hΦ.surj y hy
  rw [← hvy, h.val v (by rw [hv]; exact hy)] at h0
  have := eq_smul_of_om hu h0
  refine ⟨u 0 * v 0 + u 1 * v 1, ?_, by rw [← this, hvy]⟩
  rw [← hv]
  conv_rhs => rw [this, norm_smul, hu, mul_one, Real.norm_eq_abs]

lemma LineAt.two_zeros (hG : Geo S R) {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ}
    (h : LineAt R p Φ u g) (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {e : ℝ → S} {a b t₁ t₂ : ℝ}
    (he : IsoOn e a b) (hin : ∀ t ∈ Icc a b, dist p (e t) < R / 4) (hab : b - a < R / 4)
    (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂) (z₁ : g (e t₁) = 0)
    (z₂ : g (e t₂) = 0) : ∀ t ∈ Icc a b, g (e t) = 0 := by
  have hR : 0 < R := by linarith [h₁.1, h₁.2]
  obtain ⟨s₁, hs₁, hs₁'⟩ := h.of_zero hΦ hu (by linarith [hin t₁ h₁]) z₁
  obtain ⟨s₂, hs₂, hs₂'⟩ := h.of_zero hΦ hu (by linarith [hin t₂ h₂]) z₂
  have k1 := hin t₁ h₁
  have k2 := hin t₂ h₂
  rw [← hs₁, abs_lt] at k1
  rw [← hs₂, abs_lt] at k2
  have hd : |s₁ - s₂| = |t₁ - t₂| := by
    rw [← he t₁ h₁ t₂ h₂, ← hs₁', ← hs₂', hΦ.line u hu]
    rw [abs_lt]; constructor <;> linarith
  have hex : ∃ ϵ : ℝ, (ϵ = 1 ∨ ϵ = -1) ∧ s₂ - s₁ = ϵ * (t₂ - t₁) := by
    rcases abs_eq_abs.mp hd with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨ϵ, hϵ, hϵ'⟩ := hex
  have hϵa : |ϵ| = 1 := by rcases hϵ with h | h <;> rw [h] <;> simp
  have hiso : IsoOn (fun t => Φ ((s₁ + ϵ * (t - t₁)) • u)) a b := by
    intro s hs t ht
    have e1 : s₁ + ϵ * (s - t₁) - (s₁ + ϵ * (t - t₁)) = ϵ * (s - t) := by ring
    simp only
    rw [hΦ.line u hu, e1, abs_mul, hϵa, one_mul]
    rw [e1, abs_mul, hϵa, one_mul, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hu' := hG.unique he hiso (by linarith) h₁ h₂ hne (by simp [hs₁'])
    (by rw [← hϵ', add_sub_cancel, hs₂'])
  intro t ht
  rw [hu' t ht]
  apply h.smul_zero hu
  calc |s₁ + ϵ * (t - t₁)| ≤ |s₁| + |ϵ * (t - t₁)| := abs_add_le _ _
    _ = |s₁| + |t - t₁| := by rw [abs_mul, hϵa, one_mul]
    _ < R / 4 + R / 4 := by
        apply add_lt_add
        · rw [abs_lt]; exact k1
        · rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, ht.1, ht.2]
    _ < R := by linarith

lemma sign_const {D : Set E2} (hD : IsPreconnected D) {f : E2 → ℝ} (hf : ContinuousOn f D)
    (hne : ∀ v ∈ D, f v ≠ 0) {v w : E2} (hv : v ∈ D) (hw : w ∈ D) (h : 0 < f v) : 0 < f w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ := hD.intermediate_value hw hv hf (show (0:ℝ) ∈ Icc (f w) (f v) from ⟨hcon, h.le⟩)
  exact hne x hx hx0

lemma LineAt.crossing (hG : Geo S R) {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ}
    (h : LineAt R p Φ u g) (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {e : ℝ → S} {a : ℝ}
    (ha : 0 < a) (haR : a < R / 4) (he : IsoOn e (-a) a) (hp : dist p (e 0) < R / 4)
    (hz : g (e 0) = 0) (hnn : ∀ t ∈ Icc (-a) a, 0 ≤ g (e t)) : ∀ t ∈ Icc (-a) a, g (e t) = 0 := by
  have hR : 0 < R := by linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hne⟩ := hcon
  have hpos : 0 < g (e t₁) := lt_of_le_of_ne (hnn t₁ ht₁) (Ne.symm hne)
  obtain ⟨Φz, hΦz⟩ := hG (e 0)
  obtain ⟨w, hw, hew⟩ := hΦz.geod (-a) a e (by linarith) ha.le (by linarith) he rfl
  obtain ⟨s₀, hs₀, hs₀'⟩ := h.of_zero hΦ hu (by linarith) hz
  rw [← hs₀] at hp
  have hp' := abs_lt.mp hp
  obtain ⟨w', hw', hlw⟩ := hΦz.geod (-(R/4)) (R/4) (fun t => Φ ((s₀ + t) • u)) (by linarith)
    (by linarith) (by linarith) (by
      intro s hs t ht
      simp only
      rw [hΦ.line u hu]
      · congr 1; ring
      · rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]) (by simp [hs₀'])
  have hdist : ∀ v, ‖v‖ < R / 4 → dist p (Φz v) < R / 2 := by
    intro v hv
    have h1 := hΦz.norm_eq (v := v) (by linarith)
    have h2 := dist_triangle p (e 0) (Φz v)
    rw [← hs₀, h1] at h2
    linarith
  -- zeros of g in the disc lie on the line of direction w'
  have hA : ∀ v, ‖v‖ < R / 4 → g (Φz v) = 0 → om w' v = 0 := by
    intro v hv hv0
    obtain ⟨t, ht, ht'⟩ := h.of_zero hΦ hu (by linarith [hdist v hv]) hv0
    have htR := hdist v hv
    rw [← ht, abs_lt] at htR
    have h1 : |t - s₀| = ‖v‖ := by
      rw [← hΦz.norm_eq (v := v) (by linarith), ← hΦ.line u hu t s₀ (by
        rw [abs_lt]; constructor <;> linarith), ht', hs₀', dist_comm]
    have h2 : |t - s₀| < R / 4 := by rw [h1]; exact hv
    have h3 := hlw (t - s₀) ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    simp only [add_sub_cancel] at h3
    rw [ht'] at h3
    have h4 := hΦz.inj (by rw [mem_ball_zero_iff]; linarith)
      (by rw [mem_ball_zero_iff, norm_smul, hw', mul_one, Real.norm_eq_abs]; linarith) h3
    rw [h4, om_smul, om_self, mul_zero]
  have hA' : ∀ v, ‖v‖ < R / 4 → om w' v = 0 → g (Φz v) = 0 := by
    intro v hv hv0
    have h1 := eq_smul_of_om hw' hv0
    set t := w' 0 * v 0 + w' 1 * v 1
    have h2 : |t| = ‖v‖ := by rw [h1, norm_smul, hw', mul_one, Real.norm_eq_abs]
    have h3 : |t| < R / 4 := by rw [h2]; exact hv
    have h4 := hlw t ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h3).2]⟩
    rw [h1, ← h4]
    apply h.smul_zero hu
    calc |s₀ + t| ≤ |s₀| + |t| := abs_add_le _ _
      _ < R := by linarith
  have hgc : ContinuousOn (fun v => g (Φz v)) (ball 0 (R/4)) := by
    apply h.cont.comp (hΦz.cont.mono (ball_subset_ball (by linarith)))
    intro v hv
    rw [mem_ball_zero_iff] at hv
    rw [mem_ball, dist_comm]; linarith [hdist v hv]
  have hD1 : IsPreconnected (ball (0:E2) (R/4) ∩ {v | 0 < om w' v}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt (om_linear w') 0)).isPreconnected
  have hD2 : IsPreconnected (ball (0:E2) (R/4) ∩ {v | om w' v < 0}) :=
    ((convex_ball _ _).inter (convex_halfSpace_lt (om_linear w') 0)).isPreconnected
  have ht₁a : |t₁| < R / 4 := lt_of_le_of_lt (abs_le.mpr ht₁) haR
  have hnv : ∀ t : ℝ, |t| < R / 4 → ‖t • w‖ < R / 4 := by
    intro t ht; rw [norm_smul, hw, mul_one]; exact ht
  have htn : -t₁ ∈ Icc (-a) a := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
  have g1 : 0 < g (Φz (t₁ • w)) := by rw [← hew t₁ ht₁]; exact hpos
  have o1 : om w' (t₁ • w) ≠ 0 := fun h0 => g1.ne' (hA' _ (hnv _ ht₁a) h0)
  have o2 : om w' ((-t₁) • w) = - om w' (t₁ • w) := by rw [om_smul, om_smul]; ring
  have g2 : 0 < g (Φz ((-t₁) • w)) := by
    rw [← hew _ htn]
    apply lt_of_le_of_ne (hnn _ htn)
    intro h0
    rw [hew _ htn] at h0
    have := hA _ (hnv _ (by rw [abs_neg]; exact ht₁a)) h0.symm
    rw [o2, neg_eq_zero] at this
    exact o1 this
  have m1 : t₁ • w ∈ ball (0:E2) (R/4) := by rw [mem_ball_zero_iff]; exact hnv _ ht₁a
  have m2 : (-t₁) • w ∈ ball (0:E2) (R/4) := by
    rw [mem_ball_zero_iff]; exact hnv _ (by rw [abs_neg]; exact ht₁a)
  have hall : ∀ v, ‖v‖ < R / 4 → 0 ≤ g (Φz v) := by
    intro v hv
    have mv : v ∈ ball (0:E2) (R/4) := by rw [mem_ball_zero_iff]; exact hv
    rcases lt_trichotomy (om w' v) 0 with h0 | h0 | h0
    · have hne' : ∀ v ∈ ball (0:E2) (R/4) ∩ {v | om w' v < 0}, g (Φz v) ≠ 0 := by
        intro v hv h1
        exact (ne_of_lt hv.2) (hA v (by simpa using hv.1) h1)
      rcases lt_or_gt_of_ne o1 with h1 | h1
      · exact (sign_const hD2 (hgc.mono inter_subset_left) hne' ⟨m1, h1⟩ ⟨mv, h0⟩ g1).le
      · exact (sign_const hD2 (hgc.mono inter_subset_left) hne' ⟨m2, by
          show om w' ((-t₁) • w) < 0
          rw [o2]; linarith⟩ ⟨mv, h0⟩ g2).le
    · rw [hA' v hv h0]
    · have hne' : ∀ v ∈ ball (0:E2) (R/4) ∩ {v | 0 < om w' v}, g (Φz v) ≠ 0 := by
        intro v hv h1
        exact (ne_of_gt hv.2) (hA v (by simpa using hv.1) h1)
      rcases lt_or_gt_of_ne o1 with h1 | h1
      · exact (sign_const hD1 (hgc.mono inter_subset_left) hne' ⟨m2, by
          show 0 < om w' ((-t₁) • w)
          rw [o2]; linarith⟩ ⟨mv, h0⟩ g2).le
      · exact (sign_const hD1 (hgc.mono inter_subset_left) hne' ⟨m1, h1⟩ ⟨mv, h0⟩ g1).le
  -- but there are points on the other side near z
  have hcz : ContinuousAt (fun η : ℝ => Φ (s₀ • u + (-η) • rot u)) 0 := by
    have h1 : ContinuousAt Φ (s₀ • u + (-(0:ℝ)) • rot u) := by
      apply hΦ.cont.continuousAt (isOpen_ball.mem_nhds _)
      rw [mem_ball_zero_iff, neg_zero, zero_smul, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs]
      linarith
    exact ContinuousAt.comp (f := fun η : ℝ => s₀ • u + (-η) • rot u) h1 (by fun_prop)
  have hnorm : ContinuousAt (fun η : ℝ => ‖s₀ • u + (-η) • rot u‖) 0 := by fun_prop
  have e0 : Φ (s₀ • u + (-(0:ℝ)) • rot u) = e 0 := by
    rw [neg_zero, zero_smul, add_zero, hs₀']
  have ev1 : ∀ᶠ η in 𝓝 (0:ℝ), dist (e 0) (Φ (s₀ • u + (-η) • rot u)) < R / 4 := by
    have := (continuousAt_const (y := e 0)).dist hcz
    apply this.eventually_lt continuousAt_const
    simp only
    rw [e0, dist_self]; linarith
  have ev2 : ∀ᶠ η in 𝓝 (0:ℝ), ‖s₀ • u + (-η) • rot u‖ < R := by
    apply hnorm.eventually_lt continuousAt_const
    rw [neg_zero, zero_smul, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs]
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (ev1.and ev2)
  obtain ⟨d1, d2⟩ := hδ' (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  obtain ⟨v, hv, hv'⟩ := hΦz.surj _ (d1.trans (by linarith))
  have := hall v (by rw [hv]; exact d1)
  rw [hv', h.val _ d2, om_add, om_smul, om_self, om_smul, om_rot hu] at this
  linarith

lemma LineAt.pos_of_pos (hG : Geo S R) {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ}
    (h : LineAt R p Φ u g) (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {e : ℝ → S} {d : ℝ}
    (hdR : d < R / 4) (he : IsoOn e 0 d) (hin : ∀ t ∈ Icc 0 d, dist p (e t) < R / 4)
    (h0 : 0 < g (e 0)) (h1 : 0 ≤ g (e d)) : ∀ t ∈ Ico 0 d, 0 < g (e t) := by
  intro t ht
  have hd0 : 0 < d := ht.1.trans_lt ht.2
  have hgc : ContinuousOn (fun t => g (e t)) (Icc 0 d) := by
    apply h.cont.comp he.continuousOn
    intro t ht; rw [mem_ball, dist_comm]; linarith [hin t ht]
  have m0 : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl, hd0.le⟩
  have hnn : ∀ t ∈ Icc 0 d, 0 ≤ g (e t) := by
    intro t' ht'
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc' ht'.1 (hgc.mono (Icc_subset_Icc le_rfl ht'.2))
      (show (0:ℝ) ∈ Icc (g (e t')) (g (e 0)) from ⟨hcon.le, h0.le⟩)
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc ht'.2 (hgc.mono (Icc_subset_Icc ht'.1 le_rfl))
      (show (0:ℝ) ∈ Icc (g (e t')) (g (e d)) from ⟨hcon.le, h1⟩)
    simp only at ha0 hb0
    have hane : a ≠ t' := fun hh => by rw [hh] at ha0; linarith
    have hab : a < b := lt_of_lt_of_le (lt_of_le_of_ne ha.2 hane) hb.1
    have := h.two_zeros hG hΦ hu he hin (by linarith) ⟨ha.1, ha.2.trans ht'.2⟩ ⟨ht'.1.trans hb.1, hb.2⟩
      hab.ne ha0 hb0 0 m0
    linarith
  apply lt_of_le_of_ne (hnn t ⟨ht.1, ht.2.le⟩)
  intro hzero
  have ht0 : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro hh; rw [← hh] at hzero; linarith
  let a := min t (d - t)
  have ha : 0 < a := lt_min ht0 (by linarith [ht.2])
  have ha1 : a ≤ t := min_le_left _ _
  have ha2 : a ≤ d - t := min_le_right _ _
  have he' : IsoOn (fun s => e (t + s)) (-a) a :=
    (he.comp_add t).mono (by linarith) (by linarith)
  have hc := h.crossing hG hΦ hu ha (by linarith) he' (by simpa using hin t ⟨ht.1, ht.2.le⟩)
    (by simpa using hzero.symm) (fun s hs => hnn _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have h2 := hc a ⟨by linarith, le_rfl⟩
  have := h.two_zeros hG hΦ hu he hin (by linarith) (t₁ := t) (t₂ := t + a) ⟨ht.1, ht.2.le⟩
    ⟨by linarith, by linarith⟩ (by linarith) hzero.symm h2 0 m0
  linarith

/-- Half planes are convex. -/
lemma LineAt.sign_eq (hG : Geo S R) {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ}
    (h : LineAt R p Φ u g) (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {e : ℝ → S} {d : ℝ}
    (hdR : d < R / 4) (he : IsoOn e 0 d) (hin : ∀ t ∈ Icc 0 d, dist p (e t) < R / 4)
    (h1 : SignType.sign (g (e d)) = 0 ∨ SignType.sign (g (e d)) = SignType.sign (g (e 0))) :
    ∀ t ∈ Ico 0 d, SignType.sign (g (e t)) = SignType.sign (g (e 0)) := by
  intro t ht
  have hd0 : 0 < d := ht.1.trans_lt ht.2
  rcases lt_trichotomy (g (e 0)) 0 with h0 | h0 | h0
  · have h2 : g (e d) ≤ 0 := by
      rcases h1 with h1 | h1
      · exact (sign_eq_zero_iff.mp h1).le
      · rw [sign_neg h0] at h1; exact (sign_eq_neg_one_iff.mp h1).le
    have := h.neg.pos_of_pos hG hΦ (by rw [norm_neg]; exact hu) hdR he hin
      (by simpa using h0) (by simpa using h2) t ht
    rw [sign_neg h0, sign_neg (by simpa using this)]
  · have h2 : g (e d) = 0 := by
      rcases h1 with h1 | h1
      · exact sign_eq_zero_iff.mp h1
      · rw [h0, sign_zero] at h1; exact sign_eq_zero_iff.mp h1
    rw [h.two_zeros hG hΦ hu he hin (by linarith) ⟨le_rfl, hd0.le⟩ ⟨hd0.le, le_rfl⟩ hd0.ne h0 h2 t
      ⟨ht.1, ht.2.le⟩, h0]
  · have h2 : 0 ≤ g (e d) := by
      rcases h1 with h1 | h1
      · exact (sign_eq_zero_iff.mp h1).ge
      · rw [sign_pos h0] at h1; exact (sign_eq_one_iff.mp h1).le
    rw [sign_pos h0, sign_pos (h.pos_of_pos hG hΦ hu hdR he hin h0 h2 t ht)]

end MO

end PartL1

section PartN1

open Set Metric Topology Filter

namespace MO

variable {S : Type} [MetricSpace S] {R : ℝ}

/-- On each side of a line there are points far from the line. -/
lemma LineAt.exists_side (hG : Geo S R) {p : S} {Φ : E2 → S} {u : E2} {g : S → ℝ}
    (h : LineAt R p Φ u g) (hΦ : Polar R p Φ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    (hsR : 20 * s ≤ R) {ϵ : ℝ} (hϵ : ϵ = 1 ∨ ϵ = -1) :
    ∃ z, dist z (Φ ((5 * s) • u)) = s ∧ dist p z = 5 * s ∧ ∀ y, dist z y < s / 2 → 0 < ϵ * g y := by
  have hϵ2 : ϵ ^ 2 = 1 := by rcases hϵ with h | h <;> rw [h] <;> norm_num
  let dir : ℝ → E2 := fun θ => Real.cos θ • u + (ϵ * Real.sin θ) • rot u
  have hdir : ∀ θ, ‖dir θ‖ = 1 := by
    intro θ
    rw [norm_one_iff] at hu ⊢
    simp only [dir, rot]
    simp
    linear_combination (Real.cos θ ^ 2 + ϵ ^ 2 * Real.sin θ ^ 2) * hu + (Real.sin θ ^ 2) * hϵ2 +
      Real.sin_sq_add_cos_sq θ
  have hdc : Continuous dir := by
    simp only [dir]
    fun_prop
  have h5 : |5 * s| < R := by rw [abs_of_pos (by linarith)]; linarith
  set x := Φ ((5 * s) • u) with hx
  have hhc : Continuous (fun θ => Φ ((5 * s) • dir θ)) := by
    apply hΦ.cont.comp_continuous (by fun_prop)
    intro θ
    rw [mem_ball_zero_iff, norm_smul, hdir, mul_one, Real.norm_eq_abs]; exact h5
  have hkc : Continuous (fun θ => dist (Φ ((5 * s) • dir θ)) x) := hhc.dist continuous_const
  have k0 : dist (Φ ((5 * s) • dir 0)) x = 0 := by
    simp [dir, hx]
  have kπ : dist (Φ ((5 * s) • dir Real.pi)) x = 10 * s := by
    have : (5 * s) • dir Real.pi = (-(5 * s)) • u := by
      simp [dir]
    rw [this, hx, hΦ.line u hu]
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨θ, hθ, hθs⟩ := intermediate_value_Icc Real.pi_pos.le hkc.continuousOn
    (show s ∈ Icc _ _ from ⟨by rw [k0]; exact hs.le, by rw [kπ]; linarith⟩)
  simp only at hθs
  have hθ0 : θ ≠ 0 := fun hh => by rw [hh, k0] at hθs; linarith
  have hθπ : θ ≠ Real.pi := fun hh => by rw [hh, kπ] at hθs; linarith
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hθ0))
    (lt_of_le_of_ne hθ.2 hθπ)
  have hnz : ‖(5 * s) • dir θ‖ < R := by
    rw [norm_smul, hdir, mul_one, Real.norm_eq_abs]; exact h5
  have hpz : dist p (Φ ((5 * s) • dir θ)) = 5 * s := by
    rw [hΦ.norm_eq hnz, norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  set z := Φ ((5 * s) • dir θ) with hz
  have hgz : g z = 5 * s * (ϵ * Real.sin θ) := by
    rw [hz, h.val _ hnz, om_smul]
    simp only [dir]
    rw [om_add, om_smul, om_self, om_smul, om_rot hu]; ring
  -- distance to the line
  have hfar : ∀ t : ℝ, |t| < 6 * s → s / 2 ≤ dist z (Φ (t • u)) := by
    intro t ht
    have ht' := abs_lt.mp ht
    have e1 : dist (Φ (t • u)) x = |t - 5 * s| := by
      rw [hx, hΦ.line u hu]
      rw [abs_lt]; constructor <;> linarith
    have e2 : dist p (Φ (t • u)) = |t| := by
      rw [hΦ.norm_eq (by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; linarith), norm_smul, hu,
        mul_one, Real.norm_eq_abs]
    have t1 := dist_triangle z (Φ (t • u)) x
    rw [hθs, e1] at t1
    have t2 := dist_triangle p z (Φ (t • u))
    rw [hpz, e2] at t2
    have t3 := dist_triangle_right p z (Φ (t • u))
    rw [hpz, e2] at t3
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at t2 t3
      rcases le_total t (5 * s) with h1 | h1
      · rw [abs_of_nonpos (by linarith)] at t1; linarith
      · rw [abs_of_nonneg (by linarith)] at t1; linarith
    · have t4 := dist_triangle_left (Φ (t • u)) x z
      rw [hθs, e1, abs_of_nonpos (by linarith)] at t4
      linarith
  refine ⟨z, hθs, hpz, fun y hy => ?_⟩
  obtain ⟨e, he, e0, e1⟩ := hG.exists_geod (x := z) (y := y) (by linarith)
  have hed : ∀ t ∈ Icc 0 (dist z y), dist z (e t) = t := by
    intro t ht
    rw [← e0, he 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hpe : ∀ t ∈ Icc 0 (dist z y), dist p (e t) < 6 * s := by
    intro t ht
    have := dist_triangle p z (e t)
    rw [hpz, hed t ht] at this
    linarith [ht.2]
  have hec : ContinuousOn (fun t => ϵ * g (e t)) (Icc 0 (dist z y)) := by
    apply continuousOn_const.mul
    apply h.cont.comp he.continuousOn
    intro t ht; rw [mem_ball, dist_comm]; linarith [hpe t ht]
  have hz0 : 0 < ϵ * g (e 0) := by
    rw [e0, hgz]
    have : ϵ * (5 * s * (ϵ * Real.sin θ)) = 5 * s * Real.sin θ := by linear_combination (5 * s * Real.sin θ) * hϵ2
    rw [this]; positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (dist_nonneg (x := z) (y := y)) hec
    (show (0:ℝ) ∈ Icc _ _ from ⟨by rw [e1]; exact hcon, hz0.le⟩)
  simp only at ht0
  have hϵ0 : ϵ ≠ 0 := by rcases hϵ with h | h <;> rw [h] <;> norm_num
  have hg0 : g (e t) = 0 := by
    rcases mul_eq_zero.mp ht0 with h1 | h1
    · exact absurd h1 hϵ0
    · exact h1
  obtain ⟨r, hr, hr'⟩ := h.of_zero hΦ hu (by linarith [hpe t ht]) hg0
  have := hfar r (by rw [hr]; exact hpe t ht)
  rw [hr', hed t ht] at this
  linarith [ht.2]

/-- Lines through pairs of nearby points of a net. -/
def PairLine (R s : ℝ) (x y : S) (f : S → ℝ) : Prop :=
  x ≠ y → dist x y ≤ 3 * s → ∃ Φ u, Polar R x Φ ∧ ‖u‖ = 1 ∧ Φ (dist x y • u) = y ∧ LineAt R x Φ u f

lemma Geo.exists_pairLine (hG : Geo S R) (s : ℝ) (hsR : 3 * s < R) (x y : S) :
    ∃ f, PairLine R s x y f := by
  by_cases h : dist x y ≤ 3 * s
  · obtain ⟨Φ, hΦ⟩ := hG x
    obtain ⟨u, hu, huy⟩ := hΦ.exists_dir (y := y) (by linarith)
    obtain ⟨g, hg⟩ := hΦ.exists_line u
    exact ⟨g, fun _ _ => ⟨Φ, u, hΦ, hu, huy, hg⟩⟩
  · exact ⟨0, fun _ h' => absurd h' h⟩

/-- The cells cut out by the lines through pairs of net points are small. -/
lemma small_face (hG : Geo S R) {s : ℝ} (hs : 0 < s) (hR : 500 * s ≤ R) {ι : Type} (q : ι → S)
    (hq : ∀ x, ∃ j, dist x (q j) < s / 2) (f : ι × ι → S → ℝ)
    (hf : ∀ i, PairLine R s (q i.1) (q i.2) (f i)) {p y : S} (hy : dist p y < 61 * s)
    (hsgn : ∀ i : ι × ι, q i.1 ≠ q i.2 → dist (q i.1) (q i.2) ≤ 3 * s → dist (q i.1) p ≤ 10 * s →
      (SignType.sign (f i y) = 0 ∨ SignType.sign (f i y) = SignType.sign (f i p))) :
    dist p y ≤ 10 * s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Φ, hΦ⟩ := hG p
  obtain ⟨u, hu, huy⟩ := hΦ.exists_dir (y := y) (by linarith)
  obtain ⟨g, hg⟩ := hΦ.exists_line u
  obtain ⟨z₁, hz₁, hpz₁, hz₁'⟩ := hg.exists_side hG hΦ hu hs (by linarith) (Or.inl rfl)
  obtain ⟨z₂, hz₂, hpz₂, hz₂'⟩ := hg.exists_side hG hΦ hu hs (by linarith) (Or.inr rfl)
  obtain ⟨j₁, hj₁⟩ := hq z₁
  obtain ⟨j₂, hj₂⟩ := hq z₂
  have g1 : 0 < g (q j₁) := by have := hz₁' _ hj₁; linarith
  have g2 : g (q j₂) < 0 := by have := hz₂' _ hj₂; linarith
  set x := Φ ((5 * s) • u) with hx
  have hne : q j₁ ≠ q j₂ := fun h => by rw [h] at g1; linarith
  have d1 : dist (q j₁) x < 3 / 2 * s := by
    have := dist_triangle_left (q j₁) x z₁
    linarith
  have d2 : dist (q j₂) x < 3 / 2 * s := by
    have := dist_triangle_left (q j₂) x z₂
    linarith
  have d3 : dist (q j₁) (q j₂) ≤ 3 * s := by
    have := dist_triangle_right (q j₁) (q j₂) x
    linarith
  have d4 : dist (q j₁) p < 11 / 2 * s := by
    have := dist_triangle_left (q j₁) p z₁
    rw [dist_comm z₁ p, hpz₁] at this
    linarith
  obtain ⟨Ψ, v, hΨ, hv, hv2, hfi⟩ := hf (j₁, j₂) hne d3
  simp only at hΨ hv2 hfi
  set D := dist (q j₁) (q j₂) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have he : IsoOn (fun t => Ψ (t • v)) (-(20 * s)) (20 * s) := hΨ.isoOn hv (by linarith)
  have hpe : ∀ t ∈ Icc (-(20 * s)) (20 * s), dist p (Ψ (t • v)) < R / 4 := by
    intro t ht
    have h1 : dist (q j₁) (Ψ (t • v)) = |t| := by
      rw [hΨ.norm_eq, norm_smul, hv, mul_one, Real.norm_eq_abs]
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
      linarith [abs_le.mpr ht]
    have h2 := dist_triangle_left p (Ψ (t • v)) (q j₁)
    rw [h1] at h2
    linarith [abs_le.mpr ht]
  have hgc : ContinuousOn (fun t => g (Ψ (t • v))) (Icc 0 D) := by
    have : ContinuousOn (fun t => g (Ψ (t • v))) (Icc (-(20 * s)) (20 * s)) := by
      apply hg.cont.comp he.continuousOn
      intro t ht; rw [mem_ball, dist_comm]; linarith [hpe t ht]
    exact this.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨t₀, ht₀, ht₀'⟩ := intermediate_value_Icc' hD0 hgc
    (show (0:ℝ) ∈ Icc _ _ from ⟨by rw [hv2]; exact g2.le, by rw [zero_smul, hΨ.zero]; exact g1.le⟩)
  simp only at ht₀'
  set w := Ψ (t₀ • v) with hw
  have w1 : dist (q j₁) w = t₀ := by
    rw [hw, hΨ.norm_eq, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht₀.1]
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht₀.1]; linarith [ht₀.2]
  have w2 : dist w x < 9 / 2 * s := by
    have := dist_triangle_left w x (q j₁)
    linarith [ht₀.2]
  have px : dist p x = 5 * s := by
    rw [hx, hΦ.norm_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have w3 : dist p w < 10 * s := by
    have := dist_triangle_right p w x
    linarith
  obtain ⟨t, ht, htw⟩ := hg.of_zero hΦ hu (by linarith) ht₀'
  have ht1 := w3
  rw [← ht, abs_lt] at ht1
  have w4 : |t - 5 * s| < 9 / 2 * s := by
    rw [← hΦ.line u hu t (5 * s) (by rw [abs_lt]; constructor <;> linarith), htw]; exact w2
  have w4' := abs_lt.mp w4
  have ht0 : 0 < t := by linarith
  -- the segment from p to y
  have hc : IsoOn (fun t => Φ (t • u)) 0 (dist p y) := hΦ.isoOn hu (by linarith)
  have hcin : ∀ t ∈ Icc 0 (dist p y), dist (q j₁) (Φ (t • u)) < R / 4 := by
    intro t ht
    have h1 : dist p (Φ (t • u)) = t := by
      rw [hΦ.norm_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
    have := dist_triangle (q j₁) p (Φ (t • u))
    linarith [ht.2]
  have hsg := hfi.sign_eq hG hΨ hv (by linarith) hc hcin (by
    simp only [zero_smul]
    rw [huy, hΦ.zero]
    exact hsgn (j₁, j₂) hne d3 (by simp only; linarith)) t ⟨ht0.le, by linarith⟩
  simp only [zero_smul] at hsg
  rw [htw, hΦ.zero, hw, hfi.smul_zero hv (by rw [abs_of_nonneg ht₀.1]; linarith [ht₀.2]), sign_zero] at hsg
  have hp0 : f (j₁, j₂) p = 0 := sign_eq_zero_iff.mp hsg.symm
  obtain ⟨t₁, ht₁, ht₁'⟩ := hfi.of_zero hΨ hv (by linarith) hp0
  have ht₁2 : |t₁| < 11 / 2 * s := by rw [ht₁]; exact d4
  have ht₁3 := abs_lt.mp ht₁2
  have hne' : t₁ ≠ t₀ := by
    intro h
    rw [h, ← hw] at ht₁'
    rw [ht₁', dist_self, abs_eq_zero] at ht
    linarith
  have hgp : g p = 0 := by
    have := hg.smul_zero hu (t := 0) (by rw [abs_zero]; linarith)
    rwa [zero_smul, hΦ.zero] at this
  have := hg.two_zeros hG hΦ hu he hpe (by linarith) (t₁ := t₁) (t₂ := t₀)
    ⟨by linarith, by linarith⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hne'
    (by rw [ht₁']; exact hgp) ht₀' 0 ⟨by linarith, by linarith⟩
  simp only [zero_smul] at this
  rw [hΨ.zero] at this
  linarith

/-- The patches defined by a finite net. -/
theorem exists_patches (hG : Geo S R) {s : ℝ} (hs : 0 < s) (hR : 500 * s ≤ R) {ι : Type}
    [Finite ι] (q : ι → S) (hq : ∀ x, ∃ j, dist x (q j) < s / 2) :
    Nonempty (Patches S (20 * s) (ι × ι) (ι × (ι × ι → SignType))) := by
  classical
  have hf : ∀ i : ι × ι, ∃ f, PairLine R s (q i.1) (q i.2) f := fun i =>
    hG.exists_pairLine s (by linarith) _ _
  choose f hf using hf
  let pr : ι × ι → Prop := fun i => q i.1 ≠ q i.2 ∧ dist (q i.1) (q i.2) ≤ 3 * s
  let J : ι × (ι × ι → SignType) → Set (ι × ι) := fun k => {i | pr i ∧ dist (q i.1) (q k.1) ≤ 12 * s}
  let N : ι × (ι × ι → SignType) → Set (ι × ι) := fun k => {i | pr i ∧ dist (q i.1) (q k.1) ≤ 40 * s}
  let good : ι × (ι × ι → SignType) → Prop := fun k =>
    ∃ p, dist p (q k.1) < s ∧ ∀ i ∈ J k, SignType.sign (f i p) = k.2 i
  let V : ι × (ι × ι → SignType) → Set S := fun k => {y | good k ∧ dist y (q k.1) < 60 * s}
  let P : ι × (ι × ι → SignType) → Set S := fun k => {y | y ∈ V k ∧ ∀ i ∈ J k,
    SignType.sign (f i y) = 0 ∨ SignType.sign (f i y) = k.2 i}
  have hsmall : ∀ k y, y ∈ P k → ∀ p, dist p (q k.1) < s → (∀ i ∈ J k, SignType.sign (f i p) = k.2 i) →
      dist p y ≤ 10 * s := by
    intro k y hy p hp hp'
    apply small_face hG hs hR q hq f hf
    · have := dist_triangle_right p y (q k.1)
      linarith [hy.1.2]
    · intro i h1 h2 h3
      have hi : i ∈ J k := ⟨⟨h1, h2⟩, by
        have := dist_triangle (q i.1) p (q k.1)
        linarith⟩
      rw [hp' i hi]; exact hy.2 i hi
  have hPq : ∀ k y, y ∈ P k → dist y (q k.1) < 11 * s := by
    intro k y hy
    obtain ⟨p, hp, hp'⟩ := hy.1.1
    have h1 := hsmall k y hy p hp hp'
    have h2 := dist_triangle_left y (q k.1) p
    linarith
  have hNc : ∀ k, ∀ i ∈ N k, ∀ y, dist y (q k.1) < 60 * s → dist (q i.1) y < 100 * s := by
    intro k i hi y hy
    have := dist_triangle_right (q i.1) y (q k.1)
    linarith [hi.2]
  have hcont : ∀ k, ∀ i ∈ N k, ContinuousOn (f i) (ball (q k.1) (60 * s)) := by
    intro k i hi
    obtain ⟨Φ, u, h1, h2, h3, h4⟩ := hf i hi.1.1 hi.1.2
    apply h4.cont.mono
    intro y hy
    rw [mem_ball] at hy
    rw [mem_ball, dist_comm]
    linarith [hNc k i hi y hy]
  have hJN : ∀ k, J k ⊆ N k := fun k i hi => ⟨hi.1, by linarith [hi.2]⟩
  refine ⟨{ f := f, V := V, P := P, J := J, N := N, τ := fun k i => k.2 i, hP := fun k y => Iff.rfl,
            closed := ?_, cover := ?_, compat := ?_, inV := ?_, small := ?_, cont := ?_,
            hp1 := ?_, hp2 := ?_ }⟩
  · intro k
    by_cases hg : good k
    · have : P k = closedBall (q k.1) (11 * s) ∩ ⋂ i, ⋂ (_ : i ∈ J k),
          (closedBall (q k.1) (11 * s) ∩ (f i) ⁻¹' {r : ℝ | SignType.sign r = 0 ∨ SignType.sign r = k.2 i}) := by
        ext y
        simp only [mem_inter_iff, mem_iInter, mem_closedBall, mem_preimage, mem_ofPred_eq]
        constructor
        · intro hy
          have := (hPq k y hy).le
          exact ⟨this, fun i hi => ⟨this, hy.2 i hi⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨hg, by linarith⟩, fun i hi => (h2 i hi).2⟩
      rw [this]
      refine isClosed_closedBall.inter (isClosed_iInter fun i => isClosed_iInter fun hi => ?_)
      apply ((hcont k i (hJN k hi)).mono _).preimage_isClosed_of_isClosed isClosed_closedBall
        (isClosed_sign _)
      exact closedBall_subset_ball (by linarith)
    · have : P k = ∅ := by
        ext y; simp only [mem_empty_iff_false, iff_false]; exact fun hy => hg hy.1.1
      rw [this]; exact isClosed_empty
  · intro x
    obtain ⟨j, hj⟩ := hq x
    refine ⟨(j, fun i => SignType.sign (f i x)), ⟨⟨x, by simp only; linarith, fun i _ => rfl⟩, ?_⟩,
      fun i _ => Or.inr rfl⟩
    simp only; linarith
  · intro k k' z hz hz'
    have h1 := hPq k z hz
    have h2 := hPq k' z hz'
    have h3 : dist (q k.1) (q k'.1) < 22 * s := by
      have := dist_triangle_left (q k.1) (q k'.1) z
      linarith
    constructor
    · intro i hi
      refine ⟨hi.1, ?_⟩
      have := dist_triangle_right (q i.1) (q k.1) (q k'.1)
      linarith [hi.2]
    · intro y hy
      refine ⟨hz'.1.1, ?_⟩
      have := dist_triangle y (q k.1) (q k'.1)
      linarith [hPq k y hy]
  · intro k x y hx hxy
    refine ⟨hx.1.1, ?_⟩
    have := dist_triangle_left y (q k.1) x
    linarith [hPq k x hx]
  · intro k x y hx hy
    obtain ⟨p, hp, hp'⟩ := hx.1.1
    have h1 := hsmall k x hx p hp hp'
    have h2 := hsmall k y hy p hp hp'
    have := dist_triangle_left x y p
    linarith
  · intro k i hi
    exact (hcont k i hi).mono fun y hy => hy.2
  · intro k i hi c d hd0 hd hc hcV hsg
    obtain ⟨Φ, u, h1, h2, h3, h4⟩ := hf i hi.1.1 hi.1.2
    apply h4.sign_eq hG h1 h2 (by linarith) hc _ hsg
    intro t ht
    linarith [hNc k i hi _ (hcV t ht).2]
  · intro k i hi c d t₁ ht₁ ht₁d hd hc hcV z0 z1
    obtain ⟨Φ, u, h1, h2, h3, h4⟩ := hf i hi.1.1 hi.1.2
    apply h4.two_zeros hG h1 h2 hc _ (by linarith) ⟨le_rfl, by linarith⟩ ⟨ht₁.le, ht₁d⟩ ht₁.ne z0 z1
    intro t ht
    linarith [hNc k i hi _ (hcV t ht).2]

/-- Cell decompositions with a bounded number of cells. -/
theorem Geo.cells [CompactSpace S] (hG : Geo S R) {s : ℝ} (hs : 0 < s) (hR : 500 * s ≤ R) {ι : Type}
    [Finite ι] (q : ι → S) (hq : ∀ x, ∃ j, dist x (q j) < s / 2) :
    ∃ n : Fin (Nat.card (ι × (ι × ι → SignType) → Prop × (ι × ι → SignType)) + 1),
      ∃ lt : Fin n → Fin n → Prop,
      (∀ c, ¬ lt c c) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
        ∃ D : ConeDec (X := S) lt, D.Small (20 * s) := by
  obtain ⟨A⟩ := exists_patches hG hs hR q hq
  exact A.cells hG (by linarith) (by linarith)

end MO

end PartN1

section PartA1

open Set Metric Topology Filter MeasureTheory

namespace MO

lemma ball_measure {S : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {R : ℝ}
    (hG : Geo S R) (p : S) {ρ : ℝ} (hρ : 0 < ρ) (hρR : 2 * ρ < R) :
    ENNReal.ofReal (ρ ^ 2 / 2) ≤ Measure.hausdorffMeasure 2 (ball p ρ) := by
  obtain ⟨Φ, hΦ⟩ := hG p
  let u : E2 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  let a := Φ (ρ • u)
  let f : S → ℝ × ℝ := fun y => (dist p y, dist a y)
  have hf : LipschitzWith 1 f := by
    have := (LipschitzWith.dist_right p).prodMk (LipschitzWith.dist_right a)
    simpa using this
  have h1 : Ico (ρ/2) ρ ×ˢ Icc (ρ/2) (3 * ρ / 2) ⊆ f '' (ball p ρ) := by
    rintro ⟨r, τ⟩ ⟨hr, hτ⟩
    simp only at hr hτ
    have hr0 : 0 < r := by linarith [hr.1]
    let dir : ℝ → E2 := fun θ => Real.cos θ • u + Real.sin θ • rot u
    have hdir : ∀ θ, ‖dir θ‖ = 1 := by
      intro θ
      rw [norm_one_iff] at hu ⊢
      simp only [dir, rot]
      simp
      linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hu + Real.sin_sq_add_cos_sq θ
    have hdc : Continuous dir := by simp only [dir]; fun_prop
    have hn : ∀ θ, ‖r • dir θ‖ = r := by
      intro θ; rw [norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    have hhc : Continuous (fun θ => Φ (r • dir θ)) := by
      apply hΦ.cont.comp_continuous (by fun_prop)
      intro θ
      rw [mem_ball_zero_iff, hn]; linarith [hr.2]
    have hkc : Continuous (fun θ => dist a (Φ (r • dir θ))) := continuous_const.dist hhc
    have k0 : dist a (Φ (r • dir 0)) = ρ - r := by
      have : dir 0 = u := by simp [dir]
      rw [this, hΦ.line u hu, abs_of_pos (by linarith [hr.2])]
      rw [abs_of_pos (by linarith [hr.2])]; linarith
    have kπ : dist a (Φ (r • dir Real.pi)) = ρ + r := by
      have : r • dir Real.pi = (-r) • u := by simp [dir]
      rw [this, hΦ.line u hu, abs_of_pos (by linarith)]
      · ring
      · rw [abs_of_pos (by linarith)]; linarith [hr.2]
    obtain ⟨θ, hθ, hθs⟩ := intermediate_value_Icc Real.pi_pos.le hkc.continuousOn
      (show τ ∈ Icc _ _ from ⟨by rw [k0]; linarith [hr.1, hτ.1], by rw [kπ]; linarith [hr.1, hτ.2]⟩)
    simp only at hθs
    have hpd : dist p (Φ (r • dir θ)) = r := by
      rw [hΦ.norm_eq (by rw [hn]; linarith [hr.2]), hn]
    refine ⟨Φ (r • dir θ), ?_, ?_⟩
    · rw [mem_ball, dist_comm, hpd]; exact hr.2
    · simp only [f]; rw [hpd, hθs]
  have h2 := hf.lipschitzOnWith (s := ball p ρ) |>.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hausdorffMeasure_prod_real] at h2
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h2
  refine le_trans ?_ ((measure_mono h1).trans h2)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem exists_net (D s : ℝ) (hD : 0 < D) (hs : 0 < s) : ∃ N : ℕ, ∀ (S : Type) [MetricSpace S]
    [Nonempty S] [MeasurableSpace S] [BorelSpace S] (R : ℝ), s ≤ R → Geo S R →
    ENNReal.ofReal (Real.pi / 4) * Measure.hausdorffMeasure 2 (univ : Set S) ≤ ENNReal.ofReal D →
    ∃ q : Fin N → S, ∀ x, ∃ j, dist x (q j) < s / 2 := by
  classical
  set κ : ℝ := Real.pi / 4 * ((s / 4) ^ 2 / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (D / κ)
  rw [div_lt_iff₀ hκ0] at hN
  refine ⟨N, ?_⟩
  intro S _ _ _ _ R hsR hG hμ
  have hcard : ∀ t : Finset S, (∀ x ∈ t, ∀ y ∈ t, x ≠ y → s / 2 ≤ dist x y) → t.card < N := by
    intro t ht
    have hdisj : (t : Set S).PairwiseDisjoint (fun x => ball x (s / 4)) := by
      intro x hx y hy hxy
      apply ball_disjoint_ball
      linarith [ht x hx y hy hxy]
    have h1 := measure_biUnion_finset (μ := Measure.hausdorffMeasure 2) hdisj
      (fun x _ => measurableSet_ball)
    have h2 : (t.card : ENNReal) * ENNReal.ofReal ((s / 4) ^ 2 / 2) ≤ Measure.hausdorffMeasure 2 (univ : Set S) := by
      calc (t.card : ENNReal) * ENNReal.ofReal ((s / 4) ^ 2 / 2)
          = ∑ x ∈ t, ENNReal.ofReal ((s / 4) ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ t, Measure.hausdorffMeasure 2 (ball x (s / 4)) :=
            Finset.sum_le_sum fun x _ => ball_measure hG x (by linarith) (by linarith)
        _ = _ := h1.symm
        _ ≤ _ := measure_mono (subset_univ _)
    have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.pi / 4))).trans hμ
    have h4 : ENNReal.ofReal (Real.pi / 4) * ((t.card : ENNReal) * ENNReal.ofReal ((s / 4) ^ 2 / 2)) =
        ENNReal.ofReal (t.card * κ) := by
      rw [hκ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      ring
    rw [h4, ENNReal.ofReal_le_ofReal_iff hD.le] at h3
    have h5 : (t.card : ℝ) * κ < N * κ := h3.trans_lt hN
    exact_mod_cast lt_of_mul_lt_mul_right h5 hκ0.le
  by_contra hcon
  push Not at hcon
  have hstep : ∀ n : ℕ, ∃ t : Finset S, t.card = n ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s / 2 ≤ dist x y := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hsep⟩ := ih
      have hlt := hcard t hsep
      obtain ⟨x₀⟩ := ‹Nonempty S›
      let q : Fin N → S := fun j => if h : j.1 < t.card then (t.equivFin.symm ⟨j.1, h⟩).1 else x₀
      obtain ⟨x, hx⟩ := hcon q
      have hx' : ∀ y ∈ t, s / 2 ≤ dist x y := by
        intro y hy
        have h1 := hx ⟨(t.equivFin ⟨y, hy⟩).1, (t.equivFin ⟨y, hy⟩).2.trans hlt⟩
        simp only [q] at h1
        rw [dif_pos (t.equivFin ⟨y, hy⟩).2] at h1
        simpa using h1
      have hxt : x ∉ t := by
        intro hh; have := hx' x hh; rw [dist_self] at this; linarith
      refine ⟨insert x t, by rw [Finset.card_insert_of_notMem hxt, ht], ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hx' b hb
      · rw [dist_comm]; exact hx' a ha
      · exact hsep a ha b hb hab
  obtain ⟨t, ht, hsep⟩ := hstep N
  have := hcard t hsep
  omega

end MO

end PartA1

section PartG1

open Set Metric Topology Filter

namespace MO

/-- Geodesic polar coordinates at p on a small ball. -/
structure LPolar {S : Type} [MetricSpace S] (r : ℝ) (p : S) (Φ : E2 → S) : Prop where
  zero : Φ 0 = p
  line : ∀ u : E2, ‖u‖ = 1 → ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → dist (Φ (s • u)) (Φ (t • u)) = |s - t|
  cont : ContinuousOn Φ (closedBall 0 r)
  inj : InjOn Φ (closedBall 0 r)
  surj : ∀ y, dist p y ≤ r → ∃ v, ‖v‖ = dist p y ∧ Φ v = y
  geod : ∀ (a b : ℝ) (c : ℝ → S), -r ≤ a → a ≤ 0 → 0 ≤ b → b ≤ r → IsoOn c a b → c 0 = p →
    ∃ u : E2, ‖u‖ = 1 ∧ ∀ t ∈ Icc a b, c t = Φ (t • u)

def LocIso {S : Type} [MetricSpace S] (r : ℝ) (c : ℝ → S) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| ≤ r → dist (c s) (c t) = |s - t|

variable {S : Type} [MetricSpace S] {r : ℝ}

lemma LocIso.mono {c : ℝ → S} {a b a' b' : ℝ} (h : LocIso r c a b) (ha : a ≤ a') (hb : b' ≤ b) :
    LocIso r c a' b' := fun s hs t ht => h s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩

lemma LocIso.comp_neg {c : ℝ → S} {a b : ℝ} (h : LocIso r c a b) :
    LocIso r (fun t => c (-t)) (-b) (-a) := by
  intro s hs t ht hst
  have e : -s - -t = -(s - t) := by ring
  rw [h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (by rw [e, abs_neg]; exact hst), e, abs_neg]

lemma IsoOn.locIso {c : ℝ → S} {a b : ℝ} (h : IsoOn c a b) : LocIso r c a b :=
  fun s hs t ht _ => h s hs t ht

lemma LocIso.isoOn {c : ℝ → S} {a b : ℝ} (h : LocIso r c a b) (hab : b - a ≤ r) : IsoOn c a b :=
  fun s hs t ht => h s hs t ht (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])

lemma forward_step (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {c c' : ℝ → S} {a b b₀ η : ℝ}
    (h : LocIso r c a b) (h' : LocIso r c' a b) (hη : 0 < η) (hη' : η ≤ r / 2) (ha : a ≤ b₀ - η)
    (hb : b₀ ≤ b) (e₁ : c (b₀ - η) = c' (b₀ - η)) (e₀ : c b₀ = c' b₀) :
    ∀ t ∈ Icc (b₀ - η) b, t ≤ b₀ + r / 2 → c t = c' t := by
  intro t ht ht'
  obtain ⟨Φ, hΦ⟩ := hloc (c b₀)
  let e := min (r / 2) (b - b₀)
  have he0 : 0 ≤ e := le_min (by linarith) (by linarith)
  have he1 : e ≤ r / 2 := min_le_left _ _
  have he2 : e ≤ b - b₀ := min_le_right _ _
  have i1 : IsoOn (fun s => c (b₀ + s)) (-η) e := by
    have := ((h.mono (a' := b₀ - η) (b' := b₀ + e) ha (by linarith)).isoOn (by linarith)).comp_add b₀
    exact this.mono (by linarith) (by linarith)
  have i2 : IsoOn (fun s => c' (b₀ + s)) (-η) e := by
    have := ((h'.mono (a' := b₀ - η) (b' := b₀ + e) ha (by linarith)).isoOn (by linarith)).comp_add b₀
    exact this.mono (by linarith) (by linarith)
  obtain ⟨u, hu, hcu⟩ := hΦ.geod (-η) e _ (by linarith) (by linarith) he0 (by linarith) i1 (by simp)
  obtain ⟨u', hu', hcu'⟩ := hΦ.geod (-η) e _ (by linarith) (by linarith) he0 (by linarith) i2 (by simp [e₀])
  have k1 := hcu (-η) ⟨le_rfl, by linarith⟩
  have k2 := hcu' (-η) ⟨le_rfl, by linarith⟩
  rw [← sub_eq_add_neg] at k1 k2
  have hmem : ∀ w : E2, ‖w‖ = 1 → (-η) • w ∈ closedBall (0:E2) r := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hη]
    linarith
  have huu : u = u' := by
    have := hΦ.inj (hmem u hu) (hmem u' hu') (by rw [← k1, ← k2, e₁])
    exact smul_right_injective _ (by linarith : (-η) ≠ 0) this
  have hte : t - b₀ ∈ Icc (-η) e := ⟨by linarith [ht.1], le_min (by linarith) (by linarith [ht.2])⟩
  have k3 := hcu _ hte
  have k4 := hcu' _ hte
  simp only [add_sub_cancel] at k3 k4
  rw [k3, k4, huu]

lemma forward (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {c c' : ℝ → S} {a b a₀ b₀ : ℝ}
    (h : LocIso r c a b) (h' : LocIso r c' a b) (ha : a ≤ a₀) (hab : a₀ < b₀) (hb : b₀ ≤ b)
    (hag : ∀ t ∈ Icc a₀ b₀, c t = c' t) : ∀ t ∈ Icc a₀ b, c t = c' t := by
  have key : ∀ n : ℕ, ∀ t ∈ Icc a₀ b, t ≤ b₀ + n * (r / 2) → c t = c' t := by
    intro n
    induction n with
    | zero => intro t ht ht'; exact hag t ⟨ht.1, by simpa using ht'⟩
    | succ n ih =>
      intro t ht ht'
      have hn : (0:ℝ) ≤ n * (r / 2) := by positivity
      let b₁ := min b (b₀ + n * (r / 2))
      have hb₁ : b₁ ≤ b := min_le_left _ _
      have hb₁' : b₁ ≤ b₀ + n * (r / 2) := min_le_right _ _
      have hb₁'' : b₀ ≤ b₁ := le_min hb (by linarith)
      by_cases htb : t ≤ b₁
      · exact ih t ht (htb.trans hb₁')
      push Not at htb
      let η := min (b₀ - a₀) (r / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hη1 : η ≤ b₀ - a₀ := min_le_left _ _
      have hη2 : η ≤ r / 2 := min_le_right _ _
      have e1 := ih (b₁ - η) ⟨by linarith, by linarith⟩ (by linarith)
      have e2 := ih b₁ ⟨by linarith, hb₁⟩ hb₁'
      apply forward_step hloc h h' hη hη2 (by linarith) hb₁ e1 e2 t ⟨by linarith, ht.2⟩
      have hb₁3 : b₁ = b₀ + n * (r / 2) := by
        rcases min_choice b (b₀ + n * (r / 2)) with hh | hh
        · exfalso; have : b₁ = b := hh; linarith [ht.2]
        · exact hh
      rw [hb₁3]; push_cast at ht'; linarith
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - b₀) / (r / 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  exact key n t ht (by linarith)

/-- Geodesics do not branch. -/
lemma agree (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {c c' : ℝ → S} {a b a₀ b₀ : ℝ}
    (h : LocIso r c a b) (h' : LocIso r c' a b) (ha : a ≤ a₀) (hab : a₀ < b₀) (hb : b₀ ≤ b)
    (hag : ∀ t ∈ Icc a₀ b₀, c t = c' t) : ∀ t ∈ Icc a b, c t = c' t := by
  have h1 := forward hr hloc h h' ha hab hb hag
  have h2 := forward hr hloc h.comp_neg h'.comp_neg (a₀ := -b₀) (b₀ := -a₀) (by linarith) (by linarith)
    (by linarith) (fun t ht => hag (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  intro t ht
  rcases le_total a₀ t with h3 | h3
  · exact h1 t ⟨h3, ht.2⟩
  · have := h2 (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using this

lemma extend_fwd (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {c : ℝ → S} {a b : ℝ}
    (h : LocIso r c a b) (hab : r ≤ b - a) :
    ∃ c', LocIso r c' a (b + r) ∧ ∀ t ∈ Icc a b, c' t = c t := by
  obtain ⟨Φ, hΦ⟩ := hloc (c b)
  have i1 : IsoOn (fun s => c (b + s)) (-r) 0 := by
    have := ((h.mono (a' := b - r) (b' := b) (by linarith) le_rfl).isoOn (by linarith)).comp_add b
    exact this.mono (by linarith) (by linarith)
  obtain ⟨u, hu, hcu⟩ := hΦ.geod (-r) 0 _ le_rfl (by linarith) le_rfl hr.le i1 (by simp)
  have hcu' : ∀ s, b - r ≤ s → s ≤ b → c s = Φ ((s - b) • u) := by
    intro s h1 h2
    have := hcu (s - b) ⟨by linarith, by linarith⟩
    simpa using this
  refine ⟨fun t => if t ≤ b then c t else Φ ((t - b) • u), ?_, ?_⟩
  · have mix : ∀ s t, a ≤ s → s ≤ b → b < t → t ≤ b + r → |s - t| ≤ r →
        dist (c s) (Φ ((t - b) • u)) = |s - t| := by
      intro s t hs1 hs2 ht1 ht2 hst
      rw [abs_le] at hst
      rw [hcu' s (by linarith) hs2, hΦ.line u hu]
      · congr 1; ring
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    intro s hs t ht hst
    simp only
    by_cases h1 : s ≤ b <;> by_cases h2 : t ≤ b
    · rw [if_pos h1, if_pos h2]; exact h s ⟨hs.1, h1⟩ t ⟨ht.1, h2⟩ hst
    · rw [if_pos h1, if_neg h2]; exact mix s t hs.1 h1 (by linarith) ht.2 hst
    · rw [if_neg h1, if_pos h2, dist_comm, abs_sub_comm]
      exact mix t s ht.1 h2 (by linarith) hs.2 (by rw [abs_sub_comm]; exact hst)
    · rw [if_neg h1, if_neg h2, hΦ.line u hu]
      · congr 1; ring
      · rw [abs_le]; constructor <;> linarith [hs.2]
      · rw [abs_le]; constructor <;> linarith [ht.2]
  · intro t ht; simp only; rw [if_pos ht.2]

lemma extend_both (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {c : ℝ → S} {T : ℝ}
    (h : LocIso r c (-T) T) (hT : r ≤ T) :
    ∃ c', LocIso r c' (-(T + r)) (T + r) ∧ ∀ t ∈ Icc (-T) T, c' t = c t := by
  obtain ⟨c₁, h1, e1⟩ := extend_fwd hr hloc h (by linarith)
  obtain ⟨c₂, h2, e2⟩ := extend_fwd hr hloc h1.comp_neg (by linarith)
  refine ⟨fun t => c₂ (-t), ?_, ?_⟩
  · have := h2.comp_neg
    simpa [neg_add] using this
  · intro t ht
    simp only
    rw [e2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg, e1 t ht]

lemma exists_ray (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ) {p : S} {Φ : E2 → S}
    (hΦ : LPolar r p Φ) {u : E2} (hu : ‖u‖ = 1) :
    ∃ Γ : ℝ → S, (∀ a b, LocIso r Γ a b) ∧ ∀ t, |t| ≤ r → Γ t = Φ (t • u) := by
  have hex : ∀ n : ℕ, ∃ c : ℝ → S, LocIso r c (-((n + 1) * r)) ((n + 1) * r) ∧
      ∀ t, |t| ≤ r → c t = Φ (t • u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t => Φ (t • u), ?_, fun t _ => rfl⟩
      intro s hs t ht _
      simp only [Nat.cast_zero, zero_add, one_mul] at hs ht
      exact hΦ.line u hu s t (abs_le.mpr hs) (abs_le.mpr ht)
    | succ n ih =>
      obtain ⟨c, hc, hcu⟩ := ih
      have hn : (0:ℝ) ≤ n * r := by positivity
      obtain ⟨c', hc', e⟩ := extend_both hr hloc hc (by linarith)
      refine ⟨c', ?_, ?_⟩
      · have : ((n + 1 : ℕ) + 1 : ℝ) * r = (n + 1) * r + r := by push_cast; ring
        rw [this]; exact hc'
      · intro t ht
        have ht' := abs_le.mp ht
        rw [e t ⟨by linarith, by linarith⟩, hcu t ht]
  choose c hc hcu using hex
  have hcons : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (-((n + 1) * r)) ((n + 1) * r), c m t = c n t := by
    intro n m hnm t ht
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have hn : (0:ℝ) ≤ n * r := by positivity
    have h1 : ((n:ℝ) + 1) * r ≤ (m + 1) * r := by nlinarith
    refine agree hr hloc ((hc m).mono (by linarith) h1) (hc n) (a₀ := -r) (b₀ := r) (by linarith)
      (by linarith) (by linarith) ?_ t ht
    intro s hs
    rw [hcu m s (abs_le.mpr hs), hcu n s (abs_le.mpr hs)]
  let Γ : ℝ → S := fun t => c ⌈|t| / r⌉₊ t
  have hΓ : ∀ (n : ℕ) t, |t| ≤ (n + 1) * r → Γ t = c n t := by
    intro n t ht
    have h1 : |t| / r ≤ ⌈|t| / r⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hr] at h1
    have h2 : |t| ≤ (⌈|t| / r⌉₊ + 1) * r := by linarith
    simp only [Γ]
    rcases le_total ⌈|t| / r⌉₊ n with h | h
    · exact (hcons _ _ h t (abs_le.mp h2)).symm
    · exact hcons _ _ h t (abs_le.mp ht)
  refine ⟨Γ, ?_, ?_⟩
  · intro a b s hs t ht hst
    obtain ⟨n, hn⟩ := exists_nat_gt ((|s| + |t|) / r)
    rw [div_lt_iff₀ hr] at hn
    have hs' : |s| ≤ (n + 1) * r := by linarith [abs_nonneg t]
    have ht' : |t| ≤ (n + 1) * r := by linarith [abs_nonneg s]
    rw [hΓ n s hs', hΓ n t ht']
    exact hc n s (abs_le.mp hs') t (abs_le.mp ht') hst
  · intro t ht
    rw [hΓ 0 t (by simpa using ht), hcu 0 t ht]

lemma exists_segment (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ)
    (hlen : ∀ x y : S, ∀ t ∈ Icc 0 (dist x y), ∃ m, dist x m = t ∧ dist m y = dist x y - t)
    (x y : S) : ∃ c : ℝ → S, IsoOn c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y := by
  have key : ∀ n : ℕ, ∀ x y : S, dist x y ≤ n * r → ∃ c : ℝ → S, IsoOn c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y := by
    intro n
    induction n with
    | zero =>
      intro x y h
      have h0 : dist x y = 0 := le_antisymm (by simpa using h) dist_nonneg
      refine ⟨fun _ => x, ?_, rfl, dist_eq_zero.mp h0⟩
      intro s hs t ht
      rw [h0] at hs ht
      have e1 : s = 0 := le_antisymm hs.2 hs.1
      have e2 : t = 0 := le_antisymm ht.2 ht.1
      rw [e1, e2]; simp
    | succ n ih =>
      intro x y h
      have base : ∀ x y : S, dist x y ≤ r → ∃ c : ℝ → S, IsoOn c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y := by
        intro x y hxy
        obtain ⟨Φ, hΦ⟩ := hloc x
        obtain ⟨v, hv, hvy⟩ := hΦ.surj y hxy
        by_cases h0 : v = 0
        · have h1 : dist x y = 0 := by rw [← hv, h0, norm_zero]
          refine ⟨fun _ => x, ?_, rfl, dist_eq_zero.mp h1⟩
          intro s hs t ht
          rw [h1] at hs ht
          have e1 : s = 0 := le_antisymm hs.2 hs.1
          have e2 : t = 0 := le_antisymm ht.2 ht.1
          rw [e1, e2]; simp
        · have hv0 : ‖v‖ ≠ 0 := by simpa using h0
          have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
          refine ⟨fun t => Φ (t • (‖v‖⁻¹ • v)), ?_, by simp [hΦ.zero], ?_⟩
          · intro s hs t ht
            exact hΦ.line _ hu s t (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hxy)
              (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hxy)
          · simp only; rw [← hv, smul_smul, mul_inv_cancel₀ hv0, one_smul, hvy]
      by_cases hle : dist x y ≤ r
      · exact base x y hle
      push Not at hle
      obtain ⟨m, hm1, hm2⟩ := hlen x y r ⟨hr.le, hle.le⟩
      obtain ⟨c₁, i1, a1, b1⟩ := base x m hm1.le
      obtain ⟨c₂, i2, a2, b2⟩ := ih m y (by rw [hm2]; push_cast at h; linarith)
      rw [hm1] at i1 b1
      rw [hm2] at i2 b2
      have i2' : IsoOn (fun t => c₂ (-r + t)) r (dist x y) := by
        have := i2.comp_add (-r)
        simpa using this
      have hcat := i1.concat i2' hr.le hle.le (by simp [b1, a2]) (by
        rw [a1, show -r + dist x y = dist x y - r by ring, b2]; ring)
      refine ⟨_, hcat, ?_, ?_⟩
      · rw [if_pos hr.le, a1]
      · rw [if_neg (by linarith), show -r + dist x y = dist x y - r by ring, b2]
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / r)
  rw [div_lt_iff₀ hr] at hn
  exact key n x y hn.le

end MO

end PartG1

section PartG2

open Set Metric Topology Filter

namespace MO

variable {S : Type} [MetricSpace S] {r : ℝ}

theorem geo_of_local [CompactSpace S] {ε : ℝ} (hr : 0 < r) (hloc : ∀ p : S, ∃ Φ, LPolar r p Φ)
    (hlen : ∀ x y : S, ∀ t ∈ Icc 0 (dist x y), ∃ m, dist x m = t ∧ dist m y = dist x y - t)
    (hε : 0 < ε)
    (hinj : ∀ γ : ℝ → S, (∀ t : ℝ, ∃ U ∈ 𝓝 t, Isometry (U.domRestrict γ)) →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε → dist (γ 0) (γ ρ) = ρ) : Geo S ε := by
  classical
  intro p
  obtain ⟨Φ, hΦ⟩ := hloc p
  have hray : ∀ u : E2, ∃ Γ : ℝ → S, ‖u‖ = 1 → (∀ a b, LocIso r Γ a b) ∧ ∀ t, |t| ≤ r → Γ t = Φ (t • u) := by
    intro u
    by_cases hu : ‖u‖ = 1
    · obtain ⟨Γ, h1, h2⟩ := exists_ray hr hloc hΦ hu
      exact ⟨Γ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => p, fun h => absurd h hu⟩
  choose Γ hΓ using hray
  have hiso1 : ∀ u, ‖u‖ = 1 → ∀ s t, s < t → t - s < ε → dist (Γ u s) (Γ u t) = t - s := by
    intro u hu s t hst hlt
    have := hinj (fun x => Γ u (s + x)) (by
      intro x
      refine ⟨ball x (r / 2), ball_mem_nhds _ (by linarith), ?_⟩
      apply Isometry.of_dist_eq
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.domRestrict_apply]
      rw [mem_ball, Real.dist_eq] at ha hb
      rw [abs_lt] at ha hb
      rw [(hΓ u hu).1 (min (s + a) (s + b)) (max (s + a) (s + b)) (s + a) ⟨min_le_left _ _, le_max_left _ _⟩
        (s + b) ⟨min_le_right _ _, le_max_right _ _⟩]
      · rw [Subtype.dist_eq, Real.dist_eq]; congr 1; ring
      · rw [abs_le]; constructor <;> linarith) (t - s) (by linarith) hlt
    simpa using this
  have hiso : ∀ u, ‖u‖ = 1 → ∀ s t, |s - t| < ε → dist (Γ u s) (Γ u t) = |s - t| := by
    intro u hu s t hst
    rcases lt_trichotomy s t with h | h | h
    · rw [abs_of_neg (by linarith)] at hst ⊢
      rw [hiso1 u hu s t h (by linarith)]; ring
    · rw [h]; simp
    · rw [abs_of_pos (by linarith)] at hst ⊢
      rw [dist_comm, hiso1 u hu t s h (by linarith)]
  have hΓ0 : ∀ u, ‖u‖ = 1 → Γ u 0 = p := by
    intro u hu
    rw [(hΓ u hu).2 0 (by simpa using hr.le), zero_smul, hΦ.zero]
  have hneg : ∀ u, ‖u‖ = 1 → ∀ t, Γ (-u) t = Γ u (-t) := by
    intro u hu t
    have hu' : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
    have hT : r ≤ max |t| r := le_max_right _ _
    refine agree hr hloc (c := Γ (-u)) (c' := fun t => Γ u (-t)) (a := -(max |t| r)) (b := max |t| r)
      (a₀ := -r) (b₀ := r) ((hΓ _ hu').1 _ _) ?_ (by linarith) (by linarith) hT ?_ t
      (abs_le.mp (le_max_left _ _))
    · have := ((hΓ u hu).1 (-(max |t| r)) (max |t| r)).comp_neg
      simpa using this
    · intro s hs
      have hs' : |s| ≤ r := abs_le.mpr hs
      rw [(hΓ _ hu').2 s hs', (hΓ u hu).2 (-s) (by rw [abs_neg]; exact hs'), smul_neg, neg_smul]
  let Φ' : E2 → S := fun v => if v = 0 then p else Γ (‖v‖⁻¹ • v) ‖v‖
  have hunit : ∀ v : E2, v ≠ 0 → ‖(‖v‖⁻¹ • v)‖ = 1 := by
    intro v hv
    have hv0 : ‖v‖ ≠ 0 := by simpa using hv
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  have hΦ' : ∀ u, ‖u‖ = 1 → ∀ t : ℝ, Φ' (t • u) = Γ u t := by
    intro u hu t
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    simp only [Φ']
    rcases lt_trichotomy t 0 with h | h | h
    · rw [if_neg (smul_ne_zero h.ne hu0), norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_neg h, smul_smul]
      have : (-t)⁻¹ * t = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
      rw [this, neg_one_smul, hneg u hu, neg_neg]
    · rw [h, zero_smul, if_pos rfl, hΓ0 u hu]
    · rw [if_neg (smul_ne_zero h.ne' hu0), norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos h, smul_smul,
        inv_mul_cancel₀ h.ne', one_smul]
  have hΦv : ∀ v, v ≠ 0 → Φ' v = Γ (‖v‖⁻¹ • v) ‖v‖ := fun v hv => by simp only [Φ']; rw [if_neg hv]
  have hΦz : Φ' 0 = p := if_pos rfl
  have hnorm : ∀ v, ‖v‖ < ε → dist p (Φ' v) = ‖v‖ := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0, hΦz]; simp
    · rw [hΦv v h0]
      conv_lhs => rw [← hΓ0 _ (hunit v h0)]
      rw [hiso _ (hunit v h0) _ _ (by rw [zero_sub, abs_neg, abs_norm]; exact hv), zero_sub, abs_neg, abs_norm]
  -- a segment starting at p is a ray
  have hseg : ∀ (a b : ℝ) (c : ℝ → S), a ≤ 0 → 0 ≤ b → LocIso r c a b → c 0 = p →
      ∃ u : E2, ‖u‖ = 1 ∧ ∀ t ∈ Icc a b, c t = Γ u t := by
    intro a b c ha hb hc hc0
    let a' := max a (-(r/2))
    let b' := min b (r/2)
    have ha1 : a ≤ a' := le_max_left _ _
    have ha2 : -(r/2) ≤ a' := le_max_right _ _
    have ha3 : a' ≤ 0 := max_le ha (by linarith)
    have hb1 : b' ≤ b := min_le_left _ _
    have hb2 : b' ≤ r/2 := min_le_right _ _
    have hb3 : 0 ≤ b' := le_min hb (by linarith)
    obtain ⟨u, hu, hcu⟩ := hΦ.geod a' b' c (by linarith) ha3 hb3 (by linarith)
      ((hc.mono ha1 hb1).isoOn (by linarith)) hc0
    refine ⟨u, hu, ?_⟩
    have hag : ∀ t ∈ Icc a' b', c t = Γ u t := by
      intro t ht
      rw [hcu t ht, (hΓ u hu).2 t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])]
    rcases eq_or_lt_of_le (ha3.trans hb3) with h | h
    · -- trivial interval
      have e1 : a' = 0 := le_antisymm ha3 (by linarith)
      have e2 : b' = 0 := by linarith
      have e3 : a = 0 := by
        by_contra hne
        have : a < 0 := lt_of_le_of_ne ha hne
        have : a' < 0 := max_lt this (by linarith)
        linarith
      have e4 : b = 0 := by
        by_contra hne
        have : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
        have : 0 < b' := lt_min this (by linarith)
        linarith
      intro t ht
      rw [e3, e4] at ht
      have : t = 0 := le_antisymm ht.2 ht.1
      rw [this, hc0, hΓ0 u hu]
    · exact agree hr hloc hc ((hΓ u hu).1 a b) ha1 h hb1 hag
  refine ⟨Φ', ⟨hΦz, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu s t hst
    rw [hΦ' u hu, hΦ' u hu]; exact hiso u hu s t hst
  · -- continuity
    intro v₀ hv₀
    rw [mem_ball_zero_iff] at hv₀
    apply ContinuousAt.continuousWithinAt
    apply isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => mem_univ _)
    intro m _ hm
    rw [mapClusterPt_iff_ultrafilter] at hm
    obtain ⟨U, hU, hm⟩ := hm
    have hUn : Tendsto (fun v : E2 => ‖v‖) U (𝓝 ‖v₀‖) := (continuous_norm.tendsto v₀).mono_left hU
    have hlt : ∀ᶠ v in (U : Filter E2), ‖v‖ < ε := hUn.eventually_lt_const hv₀
    by_cases h0 : v₀ = 0
    · have h1 : Tendsto (fun v => dist p (Φ' v)) U (𝓝 (dist p m)) := tendsto_const_nhds.dist hm
      have h2 : Tendsto (fun v => dist p (Φ' v)) U (𝓝 ‖v₀‖) := by
        refine hUn.congr' ?_
        filter_upwards [hlt] with v hv
        exact (hnorm v hv).symm
      have h3 := tendsto_nhds_unique h1 h2
      rw [h0, norm_zero] at h3
      rw [h0, hΦz]; exact (dist_eq_zero.mp h3).symm
    · have hd0 : 0 < ‖v₀‖ := norm_pos_iff.mpr h0
      set d₀ := ‖v₀‖ with hd₀
      set u₀ := ‖v₀‖⁻¹ • v₀ with hu₀
      have hu₀1 : ‖u₀‖ = 1 := hunit v₀ h0
      obtain ⟨d₁, hd1, hd2⟩ := exists_between hv₀
      have hne : ∀ᶠ v in (U : Filter E2), v ≠ 0 := hU (isOpen_ne.mem_nhds h0)
      have huu : Tendsto (fun v : E2 => ‖v‖⁻¹ • v) U (𝓝 u₀) := by
        have : ContinuousAt (fun v : E2 => ‖v‖⁻¹ • v) v₀ :=
          (continuous_norm.continuousAt.inv₀ hd0.ne').smul continuousAt_id
        exact this.tendsto.mono_left hU
      have hC : ∀ t : ℝ, ∃ x, Tendsto (fun v : E2 => Γ (‖v‖⁻¹ • v) t) U (𝓝 x) := fun t =>
        ⟨(U.map fun v : E2 => Γ (‖v‖⁻¹ • v) t).lim, (U.map fun v : E2 => Γ (‖v‖⁻¹ • v) t).le_nhds_lim⟩
      choose C hC using hC
      have hCi : IsoOn C 0 d₁ := by
        intro s hs t ht
        refine tendsto_nhds_unique ((hC s).dist (hC t)) ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hne] with v hv
        exact (hiso _ (hunit v hv) s t (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])).symm
      have hC0 : ∀ t ∈ Icc 0 r, C t = Γ u₀ t := by
        intro t ht
        have ht' : |t| ≤ r := by rw [abs_of_nonneg ht.1]; exact ht.2
        rw [(hΓ u₀ hu₀1).2 t ht']
        refine tendsto_nhds_unique (hC t) ?_
        have h1 : ContinuousWithinAt Φ (closedBall 0 r) (t • u₀) := hΦ.cont _ (by
          rw [mem_closedBall_zero_iff, norm_smul, hu₀1, mul_one]; exact ht')
        have h2 : Tendsto (fun v : E2 => t • (‖v‖⁻¹ • v)) U (𝓝[closedBall 0 r] (t • u₀)) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          · exact huu.const_smul t
          · filter_upwards [hne] with v hv
            rw [mem_closedBall_zero_iff, norm_smul, hunit v hv, mul_one]; exact ht'
        refine (h1.tendsto.comp h2).congr' ?_
        filter_upwards [hne] with v hv
        exact ((hΓ _ (hunit v hv)).2 t ht').symm
      have hCall : ∀ t ∈ Icc 0 d₁, C t = Γ u₀ t := by
        refine agree hr hloc hCi.locIso ((hΓ u₀ hu₀1).1 0 d₁) (a₀ := 0) (b₀ := min d₁ r) le_rfl
          (lt_min (by linarith) hr) (min_le_left _ _) ?_
        intro t ht
        exact hC0 t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      have h1 : Tendsto (fun v => dist (Φ' v) (Γ (‖v‖⁻¹ • v) d₀)) U (𝓝 (dist m (C d₀))) := hm.dist (hC d₀)
      have h2 : Tendsto (fun v => dist (Φ' v) (Γ (‖v‖⁻¹ • v) d₀)) U (𝓝 0) := by
        have h3 : Tendsto (fun v : E2 => |‖v‖ - d₀|) U (𝓝 0) := by
          have := (hUn.sub_const d₀).abs
          simpa using this
        refine h3.congr' ?_
        filter_upwards [hne, h3.eventually_lt_const hε] with v hv hv'
        rw [hΦv v hv, hiso _ (hunit v hv) _ _ hv']
      have h4 := dist_eq_zero.mp (tendsto_nhds_unique h1 h2)
      rw [h4, hΦv v₀ h0, hCall d₀ ⟨hd0.le, hd1.le⟩]
  · -- injectivity
    intro v hv v' hv' heq
    rw [mem_ball_zero_iff] at hv hv'
    have hnn : ‖v‖ = ‖v'‖ := by rw [← hnorm v hv, ← hnorm v' hv', heq]
    by_cases h0 : v = 0
    · rw [h0, norm_zero] at hnn
      rw [h0, norm_eq_zero.mp hnn.symm]
    have h0' : v' ≠ 0 := by
      intro h; rw [h, norm_zero, norm_eq_zero] at hnn; exact h0 hnn
    have hd0 : 0 < ‖v‖ := norm_pos_iff.mpr h0
    rw [hΦv v h0, hΦv v' h0', ← hnn] at heq
    have hu := hunit v h0
    have hu' := hunit v' h0'
    rw [← hnn] at hu'
    set d := ‖v‖ with hd
    set u := d⁻¹ • v with hudef
    set u' := d⁻¹ • v' with hudef'
    obtain ⟨d₁, hd1, hd2⟩ := exists_between hv
    have i1 : IsoOn (Γ u') 0 d := fun s hs t ht => hiso u' hu' s t (by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    have i2 : IsoOn (Γ u) d d₁ := fun s hs t ht => hiso u hu s t (by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    have hcat := i1.concat i2 hd0.le hd1.le heq.symm (by
      rw [hΓ0 u' hu', ← hΓ0 u hu, hiso u hu 0 d₁ (by rw [zero_sub, abs_neg, abs_of_pos] <;> linarith),
        zero_sub, abs_neg, abs_of_pos (by linarith), sub_zero])
    have hag := agree hr hloc hcat.locIso ((hΓ u hu).1 0 d₁) (a₀ := d) (b₀ := d₁) hd0.le hd1 le_rfl (by
      intro t ht
      split_ifs with h
      · have : t = d := le_antisymm h ht.1
        rw [this, heq]
      · rfl)
    have hη : 0 < min d r := lt_min hd0 hr
    have h1 := hag (min d r) ⟨hη.le, (min_le_left _ _).trans hd1.le⟩
    simp only [min_le_left, if_true] at h1
    have hη' : |min d r| ≤ r := by rw [abs_of_pos hη]; exact min_le_right _ _
    rw [(hΓ u' hu').2 _ hη', (hΓ u hu).2 _ hη'] at h1
    have h2 := hΦ.inj (by rw [mem_closedBall_zero_iff, norm_smul, hu', mul_one]; exact hη')
      (by rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one]; exact hη') h1
    have h3 := smul_right_injective _ hη.ne' h2
    rw [hudef, hudef'] at h3
    exact (smul_right_injective _ (inv_ne_zero hd0.ne') h3).symm
  · -- surjectivity
    intro y hy
    obtain ⟨c, hc, c0, c1⟩ := exists_segment hr hloc hlen p y
    obtain ⟨u, hu, hcu⟩ := hseg 0 (dist p y) c le_rfl dist_nonneg hc.locIso c0
    refine ⟨dist p y • u, ?_, ?_⟩
    · rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    · rw [hΦ' u hu, ← hcu _ ⟨dist_nonneg, le_rfl⟩, c1]
  · intro a b c ha hb hab hc hc0
    obtain ⟨u, hu, hcu⟩ := hseg a b c ha hb hc.locIso hc0
    exact ⟨u, hu, fun t ht => by rw [hΦ' u hu, hcu t ht]⟩

end MO

end PartG2

section PartR0

open Set Metric Topology Filter

namespace MO

section Inst
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable instance bilAddGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable instance bilSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable instance triAddGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

noncomputable instance triSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

end Inst

end MO

end PartR0

section PartR1

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace MO

section Rie
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounds for a metric tensor on a convex set. -/
structure MBound (K : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (lam C1 C2 : ℝ) : Prop where
  conv : Convex ℝ K
  deriv : ∀ x ∈ K, HasFDerivAt G (G' x) x
  bound : ∀ x ∈ K, ‖G' x‖ ≤ C1
  lip : ∀ x ∈ K, ∀ y ∈ K, ‖G' y - G' x‖ ≤ C2 * ‖y - x‖
  symm : ∀ x ∈ K, ∀ v w, G x v w = G x w v
  lam_pos : 0 < lam
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  pos : ∀ x ∈ K, ∀ v, lam * ‖v‖ ^ 2 ≤ G x v v

variable {K : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {lam C1 C2 : ℝ}

lemma MBound.taylor1 (h : MBound K G G' lam C1 C2) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖G y - G x‖ ≤ C1 * ‖y - x‖ :=
  h.conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (h.deriv z hz).hasFDerivWithinAt) h.bound hx hy

lemma MBound.taylor2 (h : MBound K G G' lam C1 C2) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖G y - G x - G' x (y - x)‖ ≤ C2 * ‖y - x‖ * ‖y - x‖ := by
  have hc : Convex ℝ (K ∩ closedBall x ‖y - x‖) := h.conv.inter (convex_closedBall _ _)
  refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := G')
    (fun z hz => (h.deriv z hz.1).hasFDerivWithinAt) ?_ ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy, by rw [mem_closedBall, dist_eq_norm]⟩
  intro z hz
  refine (h.lip x hx z hz.1).trans ?_
  have := hz.2
  rw [mem_closedBall, dist_eq_norm] at this
  exact mul_le_mul_of_nonneg_left this h.C2_nonneg

lemma MBound.key (h : MBound K G G' lam C1 C2) {x y p v : E} (hx : x ∈ K) (hy : y ∈ K)
    {M κ A : ℝ} (hM : ‖p‖ ≤ M) (hκ : |κ| ≤ M) (hA : ((C1 + 1) ^ 2 / lam + C2 + 1) * M ^ 2 ≤ A) :
    G x p p + G' x (y - x) p p + 2 * G x p (v - p) - A * ‖y - x‖ ^ 2 - 2 * κ * ⟪y - x, v - p⟫
      + M ^ 2 * ‖y - x‖ ^ 2 ≤ G y v v := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set w := y - x with hw
  set u := v - p with hu
  have hv : v = p + u := by rw [hu]; abel
  have e1 : G y v v = G y p p + 2 * G y p u + G y u u := by
    rw [hv]
    simp only [map_add, add_apply]
    rw [h.symm y hy u p]; ring
  have t1 : |G y p u - G x p u| ≤ C1 * ‖w‖ * ‖p‖ * ‖u‖ := by
    have : G y p u - G x p u = (G y - G x) p u := by simp
    rw [this, ← Real.norm_eq_abs]
    refine ((G y - G x).le_opNorm₂ p u).trans ?_
    gcongr
    exact h.taylor1 hx hy
  have t2 : |G y p p - G x p p - G' x w p p| ≤ C2 * ‖w‖ * ‖w‖ * ‖p‖ * ‖p‖ := by
    have : G y p p - G x p p - G' x w p p = (G y - G x - G' x w) p p := by simp
    rw [this, ← Real.norm_eq_abs]
    refine ((G y - G x - G' x w).le_opNorm₂ p p).trans ?_
    gcongr
    exact h.taylor2 hx hy
  have t3 := h.pos y hy u
  have t4 : |κ * ⟪w, u⟫| ≤ M * (‖w‖ * ‖u‖) := by
    rw [abs_mul]
    exact mul_le_mul hκ (abs_real_inner_le_norm w u) (abs_nonneg _) hM0
  have hl := h.lam_pos
  have hC1 := h.C1_nonneg
  have hC2 := h.C2_nonneg
  have nw := norm_nonneg w
  have nu := norm_nonneg u
  have np := norm_nonneg p
  have q1 : C1 * ‖w‖ * ‖p‖ * ‖u‖ ≤ C1 * M * (‖w‖ * ‖u‖) := by
    have : C1 * ‖w‖ * ‖p‖ * ‖u‖ = C1 * ‖p‖ * (‖w‖ * ‖u‖) := by ring
    rw [this]; gcongr
  have q2 : C2 * ‖w‖ * ‖w‖ * ‖p‖ * ‖p‖ ≤ C2 * M ^ 2 * ‖w‖ ^ 2 := by
    have : C2 * ‖w‖ * ‖w‖ * ‖p‖ * ‖p‖ = C2 * ‖p‖ ^ 2 * ‖w‖ ^ 2 := by ring
    rw [this]; gcongr
  have q3 : 2 * ((C1 + 1) * M) * (‖w‖ * ‖u‖) ≤ lam * ‖u‖ ^ 2 + ((C1 + 1) ^ 2 / lam) * M ^ 2 * ‖w‖ ^ 2 := by
    have e : lam * ‖u‖ ^ 2 + ((C1 + 1) ^ 2 / lam) * M ^ 2 * ‖w‖ ^ 2 - 2 * ((C1 + 1) * M) * (‖w‖ * ‖u‖)
        = (lam * ‖u‖ - (C1 + 1) * M * ‖w‖) ^ 2 / lam := by field_simp; ring
    have : 0 ≤ (lam * ‖u‖ - (C1 + 1) * M * ‖w‖) ^ 2 / lam := by positivity
    linarith
  have q4 : ((C1 + 1) ^ 2 / lam + C2 + 1) * M ^ 2 * ‖w‖ ^ 2 ≤ A * ‖w‖ ^ 2 := by gcongr
  rw [abs_le] at t1 t2 t4
  have q5 : 2 * κ * ⟪w, u⟫ = 2 * (κ * ⟪w, u⟫) := by ring
  rw [e1, q5]
  nlinarith [t1.1, t2.1, t4.1, t4.2]

/-- A solution of the geodesic equation on the unit interval. -/
structure Geod (K : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → E) : Prop where
  mem : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ K
  d1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t
  d2 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ' (γ'' t) (Icc 0 1) t
  eq : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, G (γ t) (γ'' t) w =
    1 / 2 * G' (γ t) w (γ' t) (γ' t) - G' (γ t) (γ' t) (γ' t) w

/-- Derivative of the metric pairing along a curve. -/
lemma MBound.hasDerivWithinAt_pair (h : MBound K G G' lam C1 C2) {s : Set ℝ} {τ : ℝ}
    {c u v : ℝ → E} {c' u' v' : E} (hK : c τ ∈ K) (hc : HasDerivWithinAt c c' s τ)
    (hu : HasDerivWithinAt u u' s τ) (hv : HasDerivWithinAt v v' s τ) :
    HasDerivWithinAt (fun t => G (c t) (u t) (v t))
      (G' (c τ) c' (u τ) (v τ) + G (c τ) u' (v τ) + G (c τ) (u τ) v') s τ := by
  have h1 : HasDerivWithinAt (fun t => G (c t)) (G' (c τ) c') s τ :=
    (h.deriv _ hK).comp_hasDerivWithinAt τ hc
  have h2 := (h1.clm_apply hu).clm_apply hv
  simpa using h2

lemma Geod.speed (h : MBound K G G' lam C1 C2) {γ γ' γ'' : ℝ → E} (g : Geod K G G' γ γ' γ'') :
    ∀ t ∈ Icc (0:ℝ) 1, G (γ t) (γ' t) (γ' t) = G (γ 0) (γ' 0) (γ' 0) := by
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => G (γ t) (γ' t) (γ' t)) 0 (Icc 0 1) t := by
    intro t ht
    have h1 := h.hasDerivWithinAt_pair (g.mem t ht) (g.d1 t ht) (g.d2 t ht) (g.d2 t ht)
    convert h1 using 1
    rw [h.symm _ (g.mem t ht) (γ' t) (γ'' t), g.eq t ht]; ring
  intro t ht
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by simp) (left_mem_Icc.2 zero_le_one) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

end Rie

end MO

end PartR1

section PartR2

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace MO

section Cmp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {lam C1 C2 : ℝ}

/-- The comparison constant. -/
noncomputable def cc (lam C1 C2 : ℝ) : ℝ := (C1 + 1) ^ 2 / lam + C2 + 1

/-- The comparison function. -/
noncomputable def cmpF (G : E → E →L[ℝ] E →L[ℝ] ℝ) (A : ℝ) (γ γ' : ℝ → E) (T : ℝ → ℝ) (z : ℝ → E) (τ : ℝ) : ℝ :=
  2 * G (γ (T τ)) (γ' (T τ)) (z τ - γ (T τ)) - A * T τ * ‖z τ - γ (T τ)‖ ^ 2

lemma MBound.compare (h : MBound K G G' lam C1 C2) {γ γ' γ'' : ℝ → E} (g : Geod K G G' γ γ' γ'')
    {M : ℝ} (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ ≤ M) (hCM : cc lam C1 C2 * M ≤ 1)
    {a b : ℝ} {z z' : ℝ → E} {T N : ℝ → ℝ}
    (hz : ∀ τ ∈ Icc a b, HasDerivWithinAt z (z' τ) (Icc a b) τ) (hzK : ∀ τ ∈ Icc a b, z τ ∈ K)
    (hT : ∀ τ ∈ Icc a b, HasDerivWithinAt T (N τ) (Icc a b) τ)
    (hT01 : ∀ τ ∈ Icc a b, T τ ∈ Icc (0:ℝ) 1) (hN : ∀ τ ∈ Icc a b, 0 < N τ)
    {l : ℝ} (hl : ∀ τ ∈ Icc a b, G (z τ) (z' τ) (z' τ) ≤ (l * N τ) ^ 2) :
    ∀ τ ∈ Icc a b, ∃ h', HasDerivWithinAt (cmpF G (cc lam C1 C2 * M ^ 2) γ γ' T z) h' (Icc a b) τ ∧
      h' ≤ N τ * (l ^ 2 - G (γ 0) (γ' 0) (γ' 0) - M ^ 2 * ‖z τ - γ (T τ)‖ ^ 2) := by
  intro τ hτ
  have hMaps : MapsTo T (Icc a b) (Icc 0 1) := hT01
  have hTτ := hT01 τ hτ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hTτ)
  have hNτ := hN τ hτ
  have d1 : HasDerivWithinAt (fun s => γ (T s)) (N τ • γ' (T τ)) (Icc a b) τ :=
    (g.d1 _ hTτ).scomp τ (hT τ hτ) hMaps
  have d2 : HasDerivWithinAt (fun s => γ' (T s)) (N τ • γ'' (T τ)) (Icc a b) τ :=
    (g.d2 _ hTτ).scomp τ (hT τ hτ) hMaps
  have d3 : HasDerivWithinAt (fun s => z s - γ (T s)) (z' τ - N τ • γ' (T τ)) (Icc a b) τ :=
    (hz τ hτ).sub d1
  have d4 := (h.hasDerivWithinAt_pair (c := fun s => γ (T s)) (g.mem _ hTτ) d1 d2 d3).const_mul 2
  have d5 : HasDerivWithinAt (fun s => ‖z s - γ (T s)‖ ^ 2)
      (2 * ⟪z τ - γ (T τ), z' τ - N τ • γ' (T τ)⟫) (Icc a b) τ := d3.norm_sq
  have d6 := (((hT τ hτ).const_mul (cc lam C1 C2 * M ^ 2)).mul d5)
  have d7 := d4.sub d6
  refine ⟨_, d7, ?_⟩
  clear d7 d6 d5 d4 d3 d2 d1
  set x := γ (T τ) with hx
  set p := γ' (T τ) with hp
  set y := z τ with hy
  set v := (N τ)⁻¹ • z' τ with hv
  have hz' : z' τ = N τ • v := by rw [hv, smul_smul, mul_inv_cancel₀ hNτ.ne', one_smul]
  have hxK : x ∈ K := g.mem _ hTτ
  have hyK : y ∈ K := hzK τ hτ
  have hCC : 0 ≤ cc lam C1 C2 := by
    have := h.lam_pos; have := h.C1_nonneg; have := h.C2_nonneg
    unfold cc; positivity
  have hκ : |-(cc lam C1 C2 * M ^ 2 * T τ) * (-1)| ≤ M := by
    have e : -(cc lam C1 C2 * M ^ 2 * T τ) * (-1) = (cc lam C1 C2 * M) * (M * T τ) := by ring
    rw [e, abs_of_nonneg (by have := hTτ.1; positivity)]
    calc (cc lam C1 C2 * M) * (M * T τ) ≤ 1 * (M * 1) := by
          gcongr
          · have := hTτ.1; positivity
          · exact hTτ.2
      _ = M := by ring
  have key := h.key hxK hyK (hM _ hTτ) hκ (A := cc lam C1 C2 * M ^ 2) (v := v) le_rfl
  have hsp : G x p p = G (γ 0) (γ' 0) (γ' 0) := g.speed h _ hTτ
  have hGv : G y v v ≤ l ^ 2 := by
    have h1 := hl τ hτ
    rw [hz'] at h1
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    have h2 : N τ * (N τ * G y v v) = N τ ^ 2 * G y v v := by ring
    have h3 : (l * N τ) ^ 2 = N τ ^ 2 * l ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have e1 : z' τ - N τ • p = N τ • (v - p) := by rw [hz', smul_sub]
  have e2 := g.eq _ hTτ (y - x)
  rw [← hx, ← hp] at e2
  rw [e1]
  simp only [map_smul, smul_apply, smul_eq_mul, inner_smul_right]
  rw [e2]
  have fin : N τ * (G' x (y - x) p p + 2 * G x p (v - p) - cc lam C1 C2 * M ^ 2 * ‖y - x‖ ^ 2
      - 2 * (cc lam C1 C2 * M ^ 2 * T τ) * ⟪y - x, v - p⟫) ≤
      N τ * (l ^ 2 - G (γ 0) (γ' 0) (γ' 0) - M ^ 2 * ‖y - x‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hNτ.le
    rw [← hsp]
    have e3 : -(cc lam C1 C2 * M ^ 2 * T τ) * (-1) = cc lam C1 C2 * M ^ 2 * T τ := by ring
    rw [e3] at key
    linarith
  refine le_trans (le_of_eq ?_) fin
  ring

end Cmp

end MO

end PartR2

section PartR3

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace MO

section Cmp2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {lam C1 C2 : ℝ}

lemma antitone_of {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ τ ∈ Icc a b, ∃ f', HasDerivWithinAt f f' (Icc a b) τ ∧ f' ≤ 0) : AntitoneOn f (Icc a b) := by
  choose! f' hf' hn using h
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
    (fun τ hτ => (hf' τ hτ).continuousWithinAt) ?_ ?_
  · intro τ hτ
    exact (hf' τ (interior_subset hτ)).mono interior_subset
  · intro τ hτ
    exact hn τ (interior_subset hτ)

lemma cc_nonneg (h : MBound K G G' lam C1 C2) : 0 ≤ cc lam C1 C2 := by
  have := h.lam_pos; have := h.C1_nonneg; have := h.C2_nonneg
  unfold cc; positivity

/-- Geodesics are not longer than other chart paths. -/
lemma MBound.min_le (h : MBound K G G' lam C1 C2) {γ γ' γ'' : ℝ → E} (g : Geod K G G' γ γ' γ'')
    {M : ℝ} (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ ≤ M) (hCM : cc lam C1 C2 * M ≤ 1)
    {z z' : ℝ → E} {T N : ℝ → ℝ}
    (hz : ∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' τ) (Icc 0 1) τ) (hzK : ∀ τ ∈ Icc (0:ℝ) 1, z τ ∈ K)
    (hT : ∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt T (N τ) (Icc 0 1) τ)
    (hT0 : T 0 = 0) (hT1 : T 1 = 1) (hN : ∀ τ ∈ Icc (0:ℝ) 1, 0 < N τ)
    {l : ℝ} (hl : ∀ τ ∈ Icc (0:ℝ) 1, G (z τ) (z' τ) (z' τ) ≤ (l * N τ) ^ 2)
    (hz0 : z 0 = γ 0) (hz1 : z 1 = γ 1) :
    G (γ 0) (γ' 0) (γ' 0) ≤ l ^ 2 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono : MonotoneOn T (Icc 0 1) := by
    have := antitone_of (f := fun τ => - T τ) (a := 0) (b := 1)
      (fun τ hτ => ⟨_, (hT τ hτ).neg, by linarith [hN τ hτ]⟩)
    intro s hs t ht hst
    have := this hs ht hst
    simp only at this
    linarith
  have hT01 : ∀ τ ∈ Icc (0:ℝ) 1, T τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨by rw [← hT0]; exact hmono h0 hτ hτ.1, by rw [← hT1]; exact hmono hτ h1 hτ.2⟩
  have hc := h.compare g hM hCM hz hzK hT hT01 hN hl
  set D := G (γ 0) (γ' 0) (γ' 0) with hD
  have hanti := antitone_of (f := fun τ => cmpF G (cc lam C1 C2 * M ^ 2) γ γ' T z τ - (l ^ 2 - D) * T τ)
    (a := 0) (b := 1) (by
      intro τ hτ
      obtain ⟨h', hh', hle⟩ := hc τ hτ
      refine ⟨_, hh'.sub ((hT τ hτ).const_mul (l ^ 2 - D)), ?_⟩
      have h3 : 0 ≤ N τ * (M ^ 2 * ‖z τ - γ (T τ)‖ ^ 2) := by have := hN τ hτ; positivity
      nlinarith)
  have := hanti h0 h1 zero_le_one
  simp only [cmpF, hT0, hT1, hz0, hz1, sub_self, map_zero, norm_zero] at this
  norm_num at this
  linarith

/-- A broken geodesic with the same length coincides with the geodesic. -/
lemma MBound.broken (h : MBound K G G' lam C1 C2) {γ γ' γ'' : ℝ → E} (g : Geod K G G' γ γ' γ'')
    {M : ℝ} (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ ≤ M) (hM0 : 0 < M) (hCM : cc lam C1 C2 * M ≤ 1)
    {γ1 γ1' γ1'' γ2 γ2' γ2'' : ℝ → E} (g1 : Geod K G G' γ1 γ1' γ1'') (g2 : Geod K G G' γ2 γ2' γ2'')
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (e : G (γ 0) (γ' 0) (γ' 0) = (d1 + d2) ^ 2) (e1 : G (γ1 0) (γ1' 0) (γ1' 0) = d1 ^ 2)
    (e2 : G (γ2 0) (γ2' 0) (γ2' 0) = d2 ^ 2) (h01 : γ1 0 = γ 0) (h12 : γ1 1 = γ2 0) (h2 : γ2 1 = γ 1) :
    (∀ t ∈ Icc (0:ℝ) 1, γ1 t = γ (t * (d1 / (d1 + d2)))) ∧
    (∀ t ∈ Icc (0:ℝ) 1, γ2 t = γ (d1 / (d1 + d2) + t * (d2 / (d1 + d2)))) ∧
    d1⁻¹ • γ1' 1 = d2⁻¹ • γ2' 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : 0 < d1 + d2 := by linarith
  set n1 := d1 / (d1 + d2) with hn1
  set n2 := d2 / (d1 + d2) with hn2
  have hn1p : 0 < n1 := by positivity
  have hn2p : 0 < n2 := by positivity
  have hnn : n1 + n2 = 1 := by rw [hn1, hn2]; field_simp
  have hT1 : ∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => t * n1) n1 (Icc 0 1) τ := by
    intro τ _
    simpa using (hasDerivWithinAt_id τ (Icc (0:ℝ) 1)).mul_const n1
  have hT2 : ∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => n1 + t * n2) n2 (Icc 0 1) τ := by
    intro τ _
    simpa using ((hasDerivWithinAt_id τ (Icc (0:ℝ) 1)).mul_const n2).const_add n1
  have hm1 : ∀ τ ∈ Icc (0:ℝ) 1, τ * n1 ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨by have := hτ.1; positivity, by nlinarith [hτ.1, hτ.2]⟩
  have hm2 : ∀ τ ∈ Icc (0:ℝ) 1, n1 + τ * n2 ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨by have := hτ.1; positivity, by nlinarith [hτ.1, hτ.2]⟩
  have c1 := h.compare g hM hCM g1.d1 g1.mem hT1 hm1 (fun _ _ => hn1p) (l := d1 + d2) (by
    intro τ hτ
    rw [g1.speed h τ hτ, e1]
    apply le_of_eq; rw [hn1]; field_simp)
  have c2 := h.compare g hM hCM g2.d1 g2.mem hT2 hm2 (fun _ _ => hn2p) (l := d1 + d2) (by
    intro τ hτ
    rw [g2.speed h τ hτ, e2]
    apply le_of_eq; rw [hn2]; field_simp)
  rw [e] at c1 c2
  have a1 := antitone_of (fun τ hτ => by
    obtain ⟨h', hh', hle⟩ := c1 τ hτ
    refine ⟨h', hh', hle.trans ?_⟩
    have : 0 ≤ n1 * (M ^ 2 * ‖γ1 τ - γ (τ * n1)‖ ^ 2) := by positivity
    nlinarith)
  have a2 := antitone_of (fun τ hτ => by
    obtain ⟨h', hh', hle⟩ := c2 τ hτ
    refine ⟨h', hh', hle.trans ?_⟩
    have : 0 ≤ n2 * (M ^ 2 * ‖γ2 τ - γ (n1 + τ * n2)‖ ^ 2) := by positivity
    nlinarith)
  have v10 : cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => t * n1) γ1 0 = 0 := by
    simp [cmpF, h01]
  have v21 : cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => n1 + t * n2) γ2 1 = 0 := by
    simp [cmpF, h2, hnn]
  have v12 : cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => t * n1) γ1 1 =
      cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => n1 + t * n2) γ2 0 := by
    simp [cmpF, h12]
  have b1 := a1 h0 h1 zero_le_one
  have b2 := a2 h0 h1 zero_le_one
  rw [v10] at b1
  rw [v21] at b2
  have z1 : ∀ t ∈ Icc (0:ℝ) 1, cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => t * n1) γ1 t = 0 := by
    intro t ht
    have p1 := a1 h0 ht ht.1
    have p2 := a1 ht h1 ht.2
    rw [v10] at p1
    linarith
  have z2 : ∀ t ∈ Icc (0:ℝ) 1, cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => n1 + t * n2) γ2 t = 0 := by
    intro t ht
    have p1 := a2 h0 ht ht.1
    have p2 := a2 ht h1 ht.2
    rw [v21] at p2
    linarith
  have ud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have w1 : ∀ t ∈ Icc (0:ℝ) 1, γ1 t = γ (t * n1) := by
    intro t ht
    obtain ⟨h', hh', hle⟩ := c1 t ht
    have hc0 : HasDerivWithinAt (cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => t * n1) γ1) 0 (Icc 0 1) t :=
      (hasDerivWithinAt_const t (Icc (0:ℝ) 1) (0:ℝ)).congr z1 (z1 t ht)
    have := (ud t ht).eq_deriv _ hh' hc0
    subst this
    have h5 : M ^ 2 * ‖γ1 t - γ (t * n1)‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < n1 * (M ^ 2 * ‖γ1 t - γ (t * n1)‖ ^ 2) := by positivity
      nlinarith
    have h6 : ‖γ1 t - γ (t * n1)‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < M ^ 2 * ‖γ1 t - γ (t * n1)‖ ^ 2 := by positivity
      linarith
    have h7 : ‖γ1 t - γ (t * n1)‖ = 0 := by
      have := le_antisymm h6 (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 (norm_eq_zero.1 h7)
  have w2 : ∀ t ∈ Icc (0:ℝ) 1, γ2 t = γ (n1 + t * n2) := by
    intro t ht
    obtain ⟨h', hh', hle⟩ := c2 t ht
    have hc0 : HasDerivWithinAt (cmpF G (cc lam C1 C2 * M ^ 2) γ γ' (fun t : ℝ => n1 + t * n2) γ2) 0 (Icc 0 1) t :=
      (hasDerivWithinAt_const t (Icc (0:ℝ) 1) (0:ℝ)).congr z2 (z2 t ht)
    have := (ud t ht).eq_deriv _ hh' hc0
    subst this
    have h5 : M ^ 2 * ‖γ2 t - γ (n1 + t * n2)‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < n2 * (M ^ 2 * ‖γ2 t - γ (n1 + t * n2)‖ ^ 2) := by positivity
      nlinarith
    have h6 : ‖γ2 t - γ (n1 + t * n2)‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < M ^ 2 * ‖γ2 t - γ (n1 + t * n2)‖ ^ 2 := by positivity
      linarith
    have h7 : ‖γ2 t - γ (n1 + t * n2)‖ = 0 := by
      have := le_antisymm h6 (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 (norm_eq_zero.1 h7)
  refine ⟨w1, w2, ?_⟩
  have hmid1 : (1:ℝ) * n1 ∈ Icc (0:ℝ) 1 := hm1 1 h1
  have hmid2 : n1 + (0:ℝ) * n2 ∈ Icc (0:ℝ) 1 := hm2 0 h0
  have k1 : HasDerivWithinAt γ1 (n1 • γ' (1 * n1)) (Icc 0 1) 1 :=
    ((g.d1 _ hmid1).scomp (1:ℝ) (hT1 1 h1) hm1).congr w1 (w1 1 h1)
  have k2 : HasDerivWithinAt γ2 (n2 • γ' (n1 + 0 * n2)) (Icc 0 1) 0 :=
    ((g.d1 _ hmid2).scomp (0:ℝ) (hT2 0 h0) hm2).congr w2 (w2 0 h0)
  have q1 := (ud 1 h1).eq_deriv _ (g1.d1 1 h1) k1
  have q2 := (ud 0 h0).eq_deriv _ (g2.d1 0 h0) k2
  rw [q1, q2, one_mul, zero_mul, add_zero, smul_smul, smul_smul]
  congr 1
  rw [hn1, hn2]; field_simp

end Cmp2

end MO

end PartR3

section PartR4

open Set Metric Topology Filter
open scoped NNReal

namespace MO

section Flow

lemma flow_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, α x t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (fun x => α x t) (closedBall x₀ r) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := ODE.FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α', fun x hx ↦ ⟨?_, fun t _ => ?_, fun t ht ↦ ?_⟩, ?_⟩
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dif_pos hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, ODE.FunSpace.compProj_apply]
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · obtain ⟨L', h⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dif_pos hx, dif_pos hy, ODE.FunSpace.compProj_apply, ODE.FunSpace.compProj_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply, ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flow of a second order equation, normalized to the time interval from -1 to 1. -/
structure GFlow (U : Set E) (F : E → E → E) (ξ : E) (ρ : ℝ) (g g' : E → E → ℝ → E) : Prop where
  init : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, g x v 0 = x ∧ g' x v 0 = v
  mem : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ t ∈ Icc (-1:ℝ) 1, g x v t ∈ U
  d1 : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ t ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (g x v) (g' x v t) (Icc (-1) 1) t
  d2 : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ t ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (g' x v) (F (g x v t) (g' x v t)) (Icc (-1) 1) t
  near1 : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ w ∈ closedBall (0:E) ρ,
    ∀ t ∈ Icc (-1:ℝ) 1, ‖g' x v t - g' x w t - (v - w)‖ ≤ 1 / 3 * ‖v - w‖
  near0 : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ w ∈ closedBall (0:E) ρ,
    ∀ t ∈ Icc (-1:ℝ) 1, ‖g x v t - g x w t - t • (v - w)‖ ≤ 1 / 3 * ‖v - w‖
  hom : ∀ x ∈ closedBall ξ ρ, ∀ v ∈ closedBall (0:E) ρ, ∀ c ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc (-1:ℝ) 1,
    g x (c • v) t = g x v (c * t) ∧ g' x (c • v) t = c • g' x v (c * t)

theorem exists_flow [CompleteSpace E] {F : E → E → E} {ξ : E}
    (hF : ContDiffAt ℝ 1 (fun q : E × E => F q.1 q.2) (ξ, 0))
    (hom : ∀ x v (c : ℝ), F x (c • v) = c ^ 2 • F x v) {U : Set E} (hU : U ∈ 𝓝 ξ) :
    ∃ ρ > 0, ∃ g g' : E → E → ℝ → E, GFlow U F ξ ρ g g' := by
  let f : E × E → E × E := fun q => (q.2, F q.1 q.2)
  have hf : ContDiffAt ℝ 1 f (ξ, 0) := contDiffAt_snd.prodMk hF
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf
  have hPL0 := hPL 0
  have ha : 0 < a := by
    have h1 := hPL0.mul_max_le
    have h2 : (0:ℝ) ≤ L * max (0 + ε - 0) (0 - (0 - ε)) := by
      have : (0:ℝ) ≤ max (0 + ε - 0) (0 - (0 - ε)) := le_max_of_le_left (by linarith)
      positivity
    have h3 : (0:ℝ) ≤ a - r := h2.trans h1
    have h4 : (0:ℝ) < r := hr
    have : (0:ℝ) < a := by linarith
    exact this
  obtain ⟨a₀, ha₀, haU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let a' : ℝ≥0 := min a ⟨a₀, ha₀.le⟩
  have ha' : 0 < a' := lt_min ha ha₀
  have ha'0 : (a' : ℝ) ≤ a₀ := by
    have : a' ≤ ⟨a₀, ha₀.le⟩ := min_le_right _ _
    exact this
  obtain ⟨ε', hε', hP⟩ := hPL0.exists_shrink_radius hε (a' := a') (r' := a' / 2) (min_le_left _ _)
    (NNReal.half_lt_self ha'.ne')
  have hP' := hP.shrink_time (tmin' := -ε') (tmax' := ε') ⟨0, by constructor <;> linarith⟩ rfl
    (by linarith) (by linarith)
  obtain ⟨α, hα, L', hL'⟩ := flow_mem hP'
  have hLip := hP'.lipschitzOnWith 0 ⟨by linarith, hε'.le⟩
  clear hP hPL0 hPL hf
  set T := min ε' (min 1 (1 / (3 * (K * L' + 1)))) with hT
  have hT0 : 0 < T := by
    refine lt_min hε' (lt_min one_pos ?_)
    positivity
  have hTε : T ≤ ε' := min_le_left _ _
  have hT1 : T ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hTK : T * (K * L') ≤ 1 / 3 := by
    have h1 : T ≤ 1 / (3 * (K * L' + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (0:ℝ) ≤ K * L' := by positivity
    calc T * (K * L') ≤ 1 / (3 * (K * L' + 1)) * (K * L' + 1) := by
          gcongr; linarith
      _ = 1 / 3 := by field_simp
  set r' : ℝ := ((a' / 2 : ℝ≥0) : ℝ) with hr'
  have hr'0 : 0 < r' := by
    have : (0 : ℝ≥0) < a' / 2 := half_pos ha'
    exact this
  have hinit : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'),
      (x, T⁻¹ • v) ∈ closedBall ((ξ, 0) : E × E) r' := by
    intro x hx v hv
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · refine (mem_closedBall.1 hx).trans ?_
      nlinarith
    · rw [mem_closedBall_zero_iff] at hv
      simp only [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT0]
      rw [inv_mul_le_iff₀ hT0]; exact hv
  have hmaps : MapsTo (fun t : ℝ => T * t) (Icc (-1) 1) (Icc (-ε') ε') := by
    intro t ht
    constructor
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
  let g : E → E → ℝ → E := fun x v t => (α (x, T⁻¹ • v) (T * t)).1
  let g' : E → E → ℝ → E := fun x v t => T • (α (x, T⁻¹ • v) (T * t)).2
  have hbase : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), ∀ t ∈ Icc (-1:ℝ) 1,
      HasDerivWithinAt (fun t => α (x, T⁻¹ • v) (T * t)) (T • f (α (x, T⁻¹ • v) (T * t))) (Icc (-1) 1) t := by
    intro x hx v hv t ht
    have h1 := (hα _ (hinit x hx v hv)).2.2 _ (hmaps ht)
    have h2 : HasDerivWithinAt (fun t : ℝ => T * t) T (Icc (-1) 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc (-1:ℝ) 1)).const_mul T
    exact h1.scomp t h2 hmaps
  have hd1 : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), ∀ t ∈ Icc (-1:ℝ) 1,
      HasDerivWithinAt (g x v) (g' x v t) (Icc (-1) 1) t := by
    intro x hx v hv t ht
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hbase x hx v hv t ht)
  have hd2 : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), ∀ t ∈ Icc (-1:ℝ) 1,
      HasDerivWithinAt (g' x v) (F (g x v t) (g' x v t)) (Icc (-1) 1) t := by
    intro x hx v hv t ht
    have h1 := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (hbase x hx v hv t ht)).const_smul T
    have e : F (g x v t) (g' x v t) = T • (ContinuousLinearMap.snd ℝ E E) (T • f (α (x, T⁻¹ • v) (T * t))) := by
      simp only [g, g', f, hom, ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_smul]
      ring_nf
    rw [e]
    exact h1
  have hmem : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), ∀ t ∈ Icc (-1:ℝ) 1,
      ∀ c : ℝ, |c| ≤ 1 → (g x v t, c • g' x v t) ∈ closedBall ((ξ, 0) : E × E) a' := by
    intro x hx v hv t ht c hc
    have h1 := (hα _ (hinit x hx v hv)).2.1 _ (hmaps ht)
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    simp only [dist_zero_right] at h2 ⊢
    simp only [g', norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
    calc |c| * (T * ‖(α (x, T⁻¹ • v) (T * t)).2‖) ≤ 1 * (1 * a') := by gcongr
      _ = a' := by ring
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hi : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), g x v 0 = x ∧ g' x v 0 = v := by
    intro x hx v hv
    have h1 := (hα _ (hinit x hx v hv)).1
    simp only at h1
    simp only [g, g', mul_zero, h1, smul_smul, mul_inv_cancel₀ hT0.ne', one_smul, and_self]
  have hn1 : ∀ x ∈ closedBall ξ (T * r'), ∀ v ∈ closedBall (0:E) (T * r'), ∀ w ∈ closedBall (0:E) (T * r'),
      ∀ t ∈ Icc (-1:ℝ) 1, ‖g' x v t - g' x w t - (v - w)‖ ≤ 1 / 3 * ‖v - w‖ := by
    intro x hx v hv w hw t ht
    have h1 : ∀ s ∈ Icc (-1:ℝ) 1, ‖F (g x v s) (g' x v s) - F (g x w s) (g' x w s)‖ ≤ 1 / 3 * ‖v - w‖ := by
      intro s hs
      have hs' := hmaps hs
      set p := α (x, T⁻¹ • v) (T * s) with hp
      set q := α (x, T⁻¹ • w) (T * s) with hq
      have e1 : F (g x v s) (g' x v s) - F (g x w s) (g' x w s) = T ^ 2 • (F p.1 p.2 - F q.1 q.2) := by
        simp only [g, g', hom, smul_sub, ← hp, ← hq]
      have e2 : ‖F p.1 p.2 - F q.1 q.2‖ ≤ ‖f p - f q‖ := by
        have : F p.1 p.2 - F q.1 q.2 = (f p - f q).2 := rfl
        rw [this]; exact norm_snd_le _
      have e3 : ‖f p - f q‖ ≤ K * ‖p - q‖ :=
        hLip.norm_sub_le ((hα _ (hinit x hx v hv)).2.1 _ hs') ((hα _ (hinit x hx w hw)).2.1 _ hs')
      have e4 : ‖p - q‖ ≤ L' * ‖((x, T⁻¹ • v) : E × E) - (x, T⁻¹ • w)‖ :=
        (hL' _ hs').norm_sub_le (hinit x hx v hv) (hinit x hx w hw)
      have e5 : ‖((x, T⁻¹ • v) : E × E) - (x, T⁻¹ • w)‖ = T⁻¹ * ‖v - w‖ := by
        rw [Prod.mk_sub_mk, sub_self, ← smul_sub, Prod.norm_mk, norm_zero, norm_smul, norm_inv,
          Real.norm_eq_abs, abs_of_pos hT0]
        exact max_eq_right (by positivity)
      rw [e1, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hT0]
      calc T ^ 2 * ‖F p.1 p.2 - F q.1 q.2‖ ≤ T ^ 2 * (K * (L' * (T⁻¹ * ‖v - w‖))) := by
            gcongr
            refine e2.trans (e3.trans ?_)
            gcongr
            rw [← e5]; exact e4
        _ = T * (K * L') * ‖v - w‖ := by field_simp
        _ ≤ 1 / 3 * ‖v - w‖ := by gcongr
    have h2 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hd2 x hx v hv s hs).sub (hd2 x hx w hw s hs)) h1 h0 ht
    simp only [Pi.sub_apply, (hi x hx v hv).2, (hi x hx w hw).2] at h2
    refine h2.trans ?_
    rw [sub_zero]
    have : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ht
    calc 1 / 3 * ‖v - w‖ * ‖t‖ ≤ 1 / 3 * ‖v - w‖ * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨T * r', by positivity, g, g', ⟨hi, ?_, hd1, hd2, hn1, ?_, ?_⟩⟩
  · intro x hx v hv t ht
    have := hmem x hx v hv t ht 1 (by simp)
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at this
    exact haU (mem_closedBall.2 (this.1.trans ha'0))
  · intro x hx v hv w hw t ht
    have h1 : ∀ s ∈ Icc (-1:ℝ) 1, HasDerivWithinAt (fun s => g x v s - g x w s - s • (v - w))
        (g' x v s - g' x w s - (v - w)) (Icc (-1) 1) s := by
      intro s hs
      have := (hasDerivWithinAt_id s (Icc (-1:ℝ) 1)).smul_const (v - w)
      rw [one_smul] at this
      exact ((hd1 x hx v hv s hs).sub (hd1 x hx w hw s hs)).sub this
    have h2 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h1
      (fun s hs => hn1 x hx v hv w hw s hs) h0 ht
    simp only [(hi x hx v hv).1, (hi x hx w hw).1, sub_self, zero_smul, sub_zero] at h2
    refine h2.trans ?_
    have : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ht
    calc 1 / 3 * ‖v - w‖ * ‖t‖ ≤ 1 / 3 * ‖v - w‖ * 1 := by gcongr
      _ = _ := mul_one _
  · intro x hx v hv c hc
    have hcabs : |c| ≤ 1 := abs_le.2 hc
    have hcv : c • v ∈ closedBall (0:E) (T * r') := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs]
      calc |c| * ‖v‖ ≤ 1 * (T * r') := by gcongr
        _ = _ := one_mul _
    have hmc : MapsTo (fun t : ℝ => c * t) (Icc (-1) 1) (Icc (-1) 1) := by
      intro t ht
      have : |c * t| ≤ 1 := by
        rw [abs_mul]
        calc |c| * |t| ≤ 1 * 1 := by gcongr; exact abs_le.2 ht
          _ = 1 := one_mul _
      exact abs_le.1 this
    have hdc : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => c * t) c (Icc (-1) 1) t := by
      intro t; simpa using (hasDerivWithinAt_id t (Icc (-1:ℝ) 1)).const_mul c
    let u1 : ℝ → E × E := fun t => (g x (c • v) t, g' x (c • v) t)
    let u2 : ℝ → E × E := fun t => (g x v (c * t), c • g' x v (c * t))
    have hu1 : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivWithinAt u1 (f (u1 t)) (Icc (-1) 1) t := fun t ht =>
      (hd1 x hx _ hcv t ht).prodMk (hd2 x hx _ hcv t ht)
    have hu2 : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivWithinAt u2 (f (u2 t)) (Icc (-1) 1) t := by
      intro t ht
      have k1 := (hd1 x hx _ hv _ (hmc ht)).scomp t (hdc t) hmc
      have k2 := ((hd2 x hx _ hv _ (hmc ht)).scomp t (hdc t) hmc).const_smul c
      have e : f (u2 t) = (c • g' x v (c * t), c • c • F (g x v (c * t)) (g' x v (c * t))) := by
        simp only [f, u2, hom, smul_smul, sq]
      rw [e]
      exact k1.prodMk k2
    have hEq : EqOn u1 u2 (Icc (-1) 1) := by
      refine ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => closedBall ((ξ, 0) : E × E) a')
        (K := K) (t₀ := 0) (fun _ _ => hLip) (by constructor <;> norm_num)
        (fun t ht => (hu1 t ht).continuousWithinAt)
        (fun t ht => (hu1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) ?_
        (fun t ht => (hu2 t ht).continuousWithinAt)
        (fun t ht => (hu2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) ?_ ?_
      · intro t ht
        have := hmem x hx _ hcv t (Ioo_subset_Icc_self ht) 1 (by simp)
        rw [one_smul] at this
        exact this
      · intro t ht
        exact hmem x hx _ hv _ (hmc (Ioo_subset_Icc_self ht)) c hcabs
      · simp only [u1, u2, mul_zero, (hi x hx _ hcv).1, (hi x hx _ hcv).2, (hi x hx _ hv).1, (hi x hx _ hv).2]
    intro t ht
    have := hEq ht
    simp only [u1, u2, Prod.mk.injEq] at this
    exact this

end Flow

end MO

end PartR4

section PartR5

open Set Metric Topology Filter
open scoped RealInnerProductSpace NNReal

namespace MO

section Tensor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_mbound {Ω : Set E} (hΩ : IsOpen Ω) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ 2 G Ω) (hs : ∀ x ∈ Ω, ∀ v w, G x v w = G x w v)
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v v) {ξ : E} (hξ : ξ ∈ Ω) :
    ∃ R > 0, closedBall ξ R ⊆ Ω ∧ ∃ lam C1 C2, MBound (closedBall ξ R) G (fderiv ℝ G) lam C1 C2 := by
  have hGξ : ContDiffAt ℝ 2 G ξ := hG.contDiffAt (hΩ.mem_nhds hξ)
  have hG' : ContDiffAt ℝ 1 (fderiv ℝ G) ξ := hGξ.fderiv_right (by norm_num)
  obtain ⟨C, t, ht, hL⟩ := hG'.exists_lipschitzOnWith
  obtain ⟨R, hR, hRt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem ht (hΩ.mem_nhds hξ))
  have hRΩ : closedBall ξ R ⊆ Ω := fun x hx => (hRt hx).2
  have hRt' : closedBall ξ R ⊆ t := fun x hx => (hRt hx).1
  have hself : ξ ∈ closedBall ξ R := mem_closedBall_self hR.le
  obtain ⟨lam, hlam, hlb⟩ : ∃ lam > 0, ∀ x ∈ closedBall ξ R, ∀ v : E, ‖v‖ = 1 → lam ≤ G x v v := by
    by_cases hne : (closedBall ξ R ×ˢ sphere (0:E) 1).Nonempty
    · have hcpt : IsCompact (closedBall ξ R ×ˢ sphere (0:E) 1) :=
        (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
      have hcont : ContinuousOn (fun q : E × E => G q.1 q.2 q.2) (closedBall ξ R ×ˢ sphere (0:E) 1) := by
        have h1 : ContinuousOn (fun q : E × E => G q.1) (closedBall ξ R ×ˢ sphere (0:E) 1) :=
          (hG.continuousOn.mono hRΩ).comp continuousOn_fst (fun q hq => hq.1)
        exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
      obtain ⟨q, hq, hmin⟩ := hcpt.exists_isMinOn hne hcont
      refine ⟨G q.1 q.2 q.2, hpos _ (hRΩ hq.1) _ ?_, fun x hx v hv => ?_⟩
      · intro h0
        have := hq.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
        exact zero_ne_one this
      · exact hmin (show (x, v) ∈ _ from ⟨hx, mem_sphere_zero_iff_norm.2 hv⟩)
    · refine ⟨1, one_pos, fun x hx v hv => (hne ⟨(x, v), hx, mem_sphere_zero_iff_norm.2 hv⟩).elim⟩
  refine ⟨R, hR, hRΩ, lam, ‖fderiv ℝ G ξ‖ + C * R, C, ?_⟩
  refine ⟨convex_closedBall _ _, ?_, ?_, ?_, fun x hx => hs x (hRΩ hx), hlam, by positivity, C.2, ?_⟩
  · intro x hx
    exact ((hG.contDiffAt (hΩ.mem_nhds (hRΩ hx))).differentiableAt (by norm_num)).hasFDerivAt
  · intro x hx
    have h1 := hL.norm_sub_le (hRt' hx) (hRt' hself)
    have h2 : ‖x - ξ‖ ≤ R := by rw [← dist_eq_norm]; exact hx
    calc ‖fderiv ℝ G x‖ ≤ ‖fderiv ℝ G ξ‖ + ‖fderiv ℝ G x - fderiv ℝ G ξ‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖fderiv ℝ G ξ‖ + C * R := by
          gcongr
          refine h1.trans ?_
          gcongr
  · intro x hx y hy
    exact hL.norm_sub_le (hRt' hy) (hRt' hx)
  · intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 := hlb x hx (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      simp only [map_smul, smul_apply, smul_eq_mul] at h1
      have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * G x v v) = G x v v / ‖v‖ ^ 2 := by field_simp
      rw [h2, le_div_iff₀ (by positivity)] at h1
      exact h1

/-- The covector on the right hand side of the geodesic equation. -/
noncomputable def geoB (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x v : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((fderiv ℝ G x).flip v).flip v - fderiv ℝ G x v v

/-- The right hand side of the geodesic equation. -/
noncomputable def geoF (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x v : E) : E :=
  ContinuousLinearMap.inverse (G x) (geoB G x v)

omit [FiniteDimensional ℝ E] in
lemma geoF_hom (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x v : E) (c : ℝ) :
    geoF G x (c • v) = c ^ 2 • geoF G x v := by
  have : geoB G x (c • v) = c ^ 2 • geoB G x v := by
    ext w
    simp only [geoB, map_smul, smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  rw [geoF, this, map_smul, geoF]

lemma exists_equiv {B : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] (E →L[ℝ] ℝ)) = B := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h1 := hpos v hne
    have h2 : B v = 0 := hv
    rw [h2] at h1
    simp at h1
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    have h1 : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ (E →ₗ[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm
    rw [h1]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  let e0 := LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) hinj hfr
  refine ⟨e0.toContinuousLinearEquiv, ?_⟩
  ext v w
  rfl

lemma geoF_eq {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hpos : ∀ v, v ≠ 0 → 0 < G x v v) (v w : E) :
    G x (geoF G x v) w = 1 / 2 * fderiv ℝ G x w v v - fderiv ℝ G x v v w := by
  obtain ⟨e, he⟩ := exists_equiv hpos
  have h1 : G x (geoF G x v) = geoB G x v := by
    rw [geoF, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  rw [h1]
  simp [geoB]

omit [FiniteDimensional ℝ E] in
lemma flip_contDiffAt {X F1 F2 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F1]
    [NormedSpace ℝ F1] [NormedAddCommGroup F2] [NormedSpace ℝ F2] {x : X}
    {φ : X → E →L[ℝ] F1 →L[ℝ] F2} (hφ : ContDiffAt ℝ 1 φ x) : ContDiffAt ℝ 1 (fun q => (φ q).flip) x := by
  let i1 : NormedAddCommGroup (E →L[ℝ] F1 →L[ℝ] F2) := ContinuousLinearMap.toNormedAddCommGroup
  let i2 : NormedAddCommGroup (F1 →L[ℝ] E →L[ℝ] F2) := ContinuousLinearMap.toNormedAddCommGroup
  let i3 : NormedSpace ℝ (E →L[ℝ] F1 →L[ℝ] F2) := ContinuousLinearMap.toNormedSpace
  let i4 : NormedSpace ℝ (F1 →L[ℝ] E →L[ℝ] F2) := ContinuousLinearMap.toNormedSpace
  exact (LinearIsometryEquiv.contDiff (ContinuousLinearMap.flipₗᵢ ℝ E F1 F2)).contDiffAt.comp x hφ

lemma geoF_contDiffAt {Ω : Set E} (hΩ : IsOpen Ω) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ 2 G Ω) (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v v) {ξ : E} (hξ : ξ ∈ Ω) :
    ContDiffAt ℝ 1 (fun q : E × E => geoF G q.1 q.2) (ξ, 0) := by
  have hGξ : ContDiffAt ℝ 2 G ξ := hG.contDiffAt (hΩ.mem_nhds hξ)
  have hG' : ContDiffAt ℝ 1 (fderiv ℝ G) ξ := hGξ.fderiv_right (by norm_num)
  obtain ⟨e, he⟩ := exists_equiv (hpos ξ hξ)
  have h1 : ContDiffAt ℝ 1 (fun q : E × E => ContinuousLinearMap.inverse (G q.1)) (ξ, 0) := by
    have h2 : ContDiffAt ℝ 1 (ContinuousLinearMap.inverse : (E →L[ℝ] (E →L[ℝ] ℝ)) → _) (G ξ) := by
      rw [← he]; exact contDiffAt_map_inverse e
    have h3 : ContDiffAt ℝ 1 (fun q : E × E => G q.1) (ξ, 0) :=
      (hGξ.of_le (by norm_num)).comp (ξ, (0:E)) contDiffAt_fst
    exact h2.comp (ξ, (0:E)) h3
  have h4 : ContDiffAt ℝ 1 (fun q : E × E => fderiv ℝ G q.1) (ξ, 0) := hG'.comp (ξ, (0:E)) contDiffAt_fst
  have h5 : ContDiffAt ℝ 1 (fun q : E × E => ((fderiv ℝ G q.1).flip q.2).flip q.2) (ξ, 0) :=
    (flip_contDiffAt ((flip_contDiffAt h4).clm_apply contDiffAt_snd)).clm_apply contDiffAt_snd
  have h6 : ContDiffAt ℝ 1 (fun q : E × E => fderiv ℝ G q.1 q.2 q.2) (ξ, 0) :=
    (h4.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  have h7 : ContDiffAt ℝ 1 (fun q : E × E => geoB G q.1 q.2) (ξ, 0) :=
    (h5.const_smul (1 / 2 : ℝ)).sub h6
  exact h1.clm_apply h7

end Tensor

end MO

end PartR5

section PartR6

open Set Metric Topology Filter
open scoped RealInnerProductSpace NNReal

namespace MO

section FlowFacts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {F : E → E → E} {ξ : E} {ρ : ℝ} {g g' : E → E → ℝ → E}

lemma GFlow.zero_vel (h : GFlow U F ξ ρ g g') {x : E} (hx : x ∈ closedBall ξ ρ) (hρ : 0 ≤ ρ) {t : ℝ}
    (ht : t ∈ Icc (-1:ℝ) 1) : g x 0 t = x ∧ g' x 0 t = 0 := by
  have h0 : (0:E) ∈ closedBall (0:E) ρ := mem_closedBall_self hρ
  have h1 := h.hom x hx 0 h0 0 (by constructor <;> norm_num) t ht
  rw [smul_zero, zero_mul, zero_smul, (h.init x hx 0 h0).1] at h1
  exact h1

lemma GFlow.norm_vel (h : GFlow U F ξ ρ g g') {x v : E} (hx : x ∈ closedBall ξ ρ) (hv : v ∈ closedBall (0:E) ρ)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : ‖g' x v t‖ ≤ 4 / 3 * ‖v‖ := by
  have hρ : 0 ≤ ρ := nonempty_closedBall.1 ⟨_, hx⟩
  have h0 : (0:E) ∈ closedBall (0:E) ρ := mem_closedBall_self hρ
  have h1 := h.near1 x hx v hv 0 h0 t ht
  rw [(h.zero_vel hx hρ ht).2, sub_zero, sub_zero] at h1
  calc ‖g' x v t‖ ≤ ‖v‖ + ‖g' x v t - v‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖v‖ + 1 / 3 * ‖v‖ := by gcongr
    _ = 4 / 3 * ‖v‖ := by ring

lemma GFlow.dist_base (h : GFlow U F ξ ρ g g') {x v : E} (hx : x ∈ closedBall ξ ρ) (hv : v ∈ closedBall (0:E) ρ)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : ‖g x v t - x‖ ≤ 4 / 3 * ‖v‖ := by
  have hρ : 0 ≤ ρ := nonempty_closedBall.1 ⟨_, hx⟩
  have h0 : (0:E) ∈ closedBall (0:E) ρ := mem_closedBall_self hρ
  have h1 := h.near0 x hx v hv 0 h0 t ht
  rw [(h.zero_vel hx hρ ht).1, sub_zero] at h1
  have h2 : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ht)
  calc ‖g x v t - x‖ ≤ ‖t • v‖ + ‖g x v t - x - t • v‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖v‖ + 1 / 3 * ‖v‖ := by gcongr
    _ = 4 / 3 * ‖v‖ := by ring

lemma GFlow.surj [CompleteSpace E] (h : GFlow U F ξ ρ g g') {δ : ℝ} (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ) {x y : E}
    (hx : x ∈ closedBall ξ ρ) (hy : ‖y - x‖ ≤ δ / 2) : ∃ v ∈ closedBall (0:E) δ, g x v 1 = y := by
  have h1' : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hsub : closedBall (0:E) δ ⊆ closedBall 0 ρ := closedBall_subset_closedBall hδρ
  have h00 : (0:E) ∈ closedBall (0:E) δ := mem_closedBall_self hδ
  let θ : E → E := fun v => v - (g x v 1 - y)
  have hlip : ∀ v ∈ closedBall (0:E) δ, ∀ w ∈ closedBall (0:E) δ, ‖θ v - θ w‖ ≤ 1 / 3 * ‖v - w‖ := by
    intro v hv w hw
    have := h.near0 x hx v (hsub hv) w (hsub hw) 1 h1'
    rw [one_smul] at this
    have e : θ v - θ w = -(g x v 1 - g x w 1 - (v - w)) := by simp only [θ]; abel
    rw [e, norm_neg]; exact this
  have hθ0 : ‖θ 0‖ ≤ δ / 2 := by
    have e : θ 0 = y - x := by
      simp only [θ, (h.zero_vel hx (hδ.trans hδρ) h1').1]; abel
    rw [e]; exact hy
  have hmaps : MapsTo θ (closedBall 0 δ) (closedBall 0 δ) := by
    intro v hv
    have h1 := hlip v hv 0 h00
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [sub_zero] at h1
    calc ‖θ v‖ ≤ ‖θ 0‖ + ‖θ v - θ 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ δ / 2 + 1 / 3 * ‖v‖ := by gcongr
      _ ≤ δ / 2 + 1 / 3 * δ := by gcongr
      _ ≤ δ := by linarith
  have hc : ContractingWith (1 / 3 : ℝ≥0) (hmaps.restrict θ (closedBall 0 δ) (closedBall 0 δ)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    have := hlip v hv w hw
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    exact_mod_cast this
  obtain ⟨v, hv, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps h00 (edist_ne_top _ _)
  refine ⟨v, hv, ?_⟩
  have h2 : v - (g x v 1 - y) = v := hfix
  exact sub_eq_zero.1 (sub_eq_self.1 h2)

variable [FiniteDimensional ℝ E]
variable {K : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {lam C1 C2 : ℝ}

omit [FiniteDimensional ℝ E] in
lemma MBound.pos' {G' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} (h : MBound K G G' lam C1 C2) {x : E} (hx : x ∈ K)
    (v : E) (hv : v ≠ 0) : 0 < G x v v := by
  have h1 := h.pos x hx v
  have h2 := h.lam_pos
  have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : 0 < lam * ‖v‖ ^ 2 := by positivity
  linarith

/-- Restriction of a flow line to the segment from s to t. -/
lemma GFlow.geod (h : GFlow K (geoF G) ξ ρ g g') (hB : MBound K G (fderiv ℝ G) lam C1 C2) {x v : E}
    (hx : x ∈ closedBall ξ ρ) (hv : v ∈ closedBall (0:E) ρ) {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    Geod K G (fderiv ℝ G) (fun τ => g x v (s + τ * (t - s))) (fun τ => (t - s) • g' x v (s + τ * (t - s)))
      (fun τ => (t - s) • (t - s) • geoF G (g x v (s + τ * (t - s))) (g' x v (s + τ * (t - s)))) := by
  have hmaps : MapsTo (fun τ : ℝ => s + τ * (t - s)) (Icc 0 1) (Icc (-1) 1) := by
    intro τ hτ
    have e : s + τ * (t - s) = (1 - τ) • s + τ • t := by simp only [smul_eq_mul]; ring
    simp only [e]
    exact convex_Icc (-1:ℝ) 1 hs ht (by linarith [hτ.2]) hτ.1 (by ring)
  have hd : ∀ τ : ℝ, HasDerivWithinAt (fun τ : ℝ => s + τ * (t - s)) (t - s) (Icc 0 1) τ := by
    intro τ
    simpa using ((hasDerivWithinAt_id τ (Icc (0:ℝ) 1)).mul_const (t - s)).const_add s
  refine ⟨fun τ hτ => h.mem x hx v hv _ (hmaps hτ), fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ w => ?_⟩
  · exact (h.d1 x hx v hv _ (hmaps hτ)).scomp τ (hd τ) hmaps
  · exact ((h.d2 x hx v hv _ (hmaps hτ)).scomp τ (hd τ) hmaps).const_smul (t - s)
  · have h1 := geoF_eq (hB.pos' (h.mem x hx v hv _ (hmaps hτ))) (g' x v (s + τ * (t - s))) w
    simp only [map_smul, smul_apply, smul_eq_mul, h1]
    ring

lemma GFlow.speed (h : GFlow K (geoF G) ξ ρ g g') (hB : MBound K G (fderiv ℝ G) lam C1 C2) {x v : E}
    (hx : x ∈ closedBall ξ ρ) (hv : v ∈ closedBall (0:E) ρ) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    G (g x v s) (g' x v s) (g' x v s) = G x v v := by
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  by_cases h00 : s = 0
  · rw [h00, (h.init x hx v hv).1, (h.init x hx v hv).2]
  · have h1 := (h.geod hB hx hv h0 hs).speed hB 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_zero, one_mul, zero_add, zero_mul, (h.init x hx v hv).1, (h.init x hx v hv).2, map_smul,
      smul_apply, smul_eq_mul] at h1
    have h2 : s * (s * (G (g x v s) (g' x v s) (g' x v s) - G x v v)) = 0 := by linear_combination h1
    simp only [mul_eq_zero, h00, false_or] at h2
    linarith

lemma GFlow.speed' (h : GFlow K (geoF G) ξ ρ g g') (hB : MBound K G (fderiv ℝ G) lam C1 C2) {x v : E}
    (hx : x ∈ closedBall ξ ρ) (hv : v ∈ closedBall (0:E) ρ) {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    G (g x v (s + 0 * (t - s))) ((t - s) • g' x v (s + 0 * (t - s))) ((t - s) • g' x v (s + 0 * (t - s))) =
      (t - s) ^ 2 * G x v v := by
  simp only [zero_mul, add_zero, map_smul, smul_apply, smul_eq_mul, h.speed hB hx hv hs]
  ring

end FlowFacts

section Chart
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A chart in which the distance is the length distance of a smooth metric tensor. -/
structure RChart {S : Type} [MetricSpace S] (x0 : S) (φ : S → E) (ψ : E → S) (Ω : Set E)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen Ω
  mem : φ x0 ∈ Ω
  smooth : ContDiffOn ℝ 2 G Ω
  symm : ∀ x ∈ Ω, ∀ v w, G x v w = G x w v
  pos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v v
  cont_φ : ContinuousAt φ x0
  right : ∀ᶠ p in 𝓝 x0, ψ (φ p) = p
  left : ∀ x ∈ Ω, φ (ψ x) = x
  cont_ψ : ContinuousOn ψ Ω
  upper : ∀ (z z' : ℝ → E) (d : ℝ), 0 ≤ d →
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t) → ContinuousOn z' (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, z t ∈ Ω ∧ G (z t) (z' t) (z' t) ≤ d ^ 2) → dist (ψ (z 0)) (ψ (z 1)) ≤ d
  lower : ∀ W ∈ 𝓝 (φ x0), ∃ r > 0, ∀ (p q : S) (l : ℝ), dist x0 p < r → dist p q < l → l < r →
    ∃ (z z' : ℝ → E) (T N : ℝ → ℝ), (∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' τ) (Icc 0 1) τ) ∧
      (∀ τ ∈ Icc (0:ℝ) 1, z τ ∈ W) ∧ (∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt T (N τ) (Icc 0 1) τ) ∧
      T 0 = 0 ∧ T 1 = 1 ∧ (∀ τ ∈ Icc (0:ℝ) 1, 0 < N τ) ∧
      (∀ τ ∈ Icc (0:ℝ) 1, G (z τ) (z' τ) (z' τ) ≤ (l * N τ) ^ 2) ∧ z 0 = φ p ∧ z 1 = φ q

/-- Everything we need about geodesics near a point of a Riemannian chart. -/
structure LocGeo {S : Type} [MetricSpace S] (x0 : S) (φ : S → E) (ψ : E → S) (K : Set E)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (g g' : E → E → ℝ → E) (lam C1 C2 ρ δ r0 : ℝ) : Prop where
  flow : GFlow K (geoF G) (φ x0) ρ g g'
  bd : MBound K G (fderiv ℝ G) lam C1 C2
  δ_pos : 0 < δ
  δ_le : δ ≤ ρ
  small : cc lam C1 C2 * (3 * δ) ≤ 1
  r0_pos : 0 < r0
  dist_eq : ∀ x ∈ closedBall (φ x0) δ, ∀ v ∈ closedBall (0:E) δ, ∀ s ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc (-1:ℝ) 1,
    dist (ψ (g x v s)) (ψ (g x v t)) = |s - t| * √(G x v v)
  near : ∀ y, dist x0 y < r0 → ψ (φ y) = y ∧ φ y ∈ closedBall (φ x0) (δ / 4)
  left : ∀ x ∈ K, φ (ψ x) = x
  cont : ContinuousOn ψ K

variable [FiniteDimensional ℝ E]

theorem RChart.exists_locGeo {S : Type} [MetricSpace S] {x0 : S} {φ : S → E} {ψ : E → S} {Ω : Set E}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (h : RChart x0 φ ψ Ω G) :
    ∃ K g g' lam C1 C2 ρ δ r0, LocGeo x0 φ ψ K G g g' lam C1 C2 ρ δ r0 := by
  obtain ⟨R, hR, hRΩ, lam, C1, C2, hB⟩ := exists_mbound h.isOpen h.smooth h.symm h.pos h.mem
  have hKn : closedBall (φ x0) R ∈ 𝓝 (φ x0) := closedBall_mem_nhds _ hR
  obtain ⟨ρ, hρ, g, g', hfl⟩ := exists_flow (geoF_contDiffAt h.isOpen h.smooth h.pos h.mem) (geoF_hom G) hKn
  obtain ⟨rL, hrL, hlow⟩ := h.lower _ hKn
  have hψx0 : ψ (φ x0) = x0 := h.right.self_of_nhds
  have hψc : ContinuousAt ψ (φ x0) := h.cont_ψ.continuousAt (h.isOpen.mem_nhds h.mem)
  obtain ⟨δ2, hδ2, hball⟩ := Metric.continuousAt_iff.1 hψc (rL / 4) (by positivity)
  rw [hψx0] at hball
  have hCC := cc_nonneg hB
  set δ := min ρ (min (δ2 / 3) (1 / (3 * (cc lam C1 C2 + 1)))) with hδ
  have hδ0 : 0 < δ := by refine lt_min hρ (lt_min (by positivity) (by positivity))
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδδ2 : δ ≤ δ2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ 1 / (3 * (cc lam C1 C2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : cc lam C1 C2 * (3 * δ) ≤ 1 := by
    calc cc lam C1 C2 * (3 * δ) ≤ (cc lam C1 C2 + 1) * (3 * (1 / (3 * (cc lam C1 C2 + 1)))) := by
          gcongr; linarith
      _ = 1 := by field_simp
  have hnear : ∀ᶠ y in 𝓝 x0, ψ (φ y) = y ∧ φ y ∈ closedBall (φ x0) (δ / 4) :=
    h.right.and (h.cont_φ (closedBall_mem_nhds _ (by positivity)))
  obtain ⟨r0, hr0, hnear0⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨closedBall (φ x0) R, g, g', lam, C1, C2, ρ, δ, r0, hfl, hB, hδ0, hδρ, hsmall, hr0, ?_,
    fun y hy => hnear0 (by rw [dist_comm]; exact hy), fun x hx => h.left x (hRΩ hx), h.cont_ψ.mono hRΩ⟩
  intro x hx v hv s hs t ht
  have hx' : x ∈ closedBall (φ x0) ρ := closedBall_subset_closedBall hδρ hx
  have hv' : v ∈ closedBall (0:E) ρ := closedBall_subset_closedBall hδρ hv
  have hvn : ‖v‖ ≤ δ := mem_closedBall_zero_iff.1 hv
  have hclose : ∀ u ∈ Icc (-1:ℝ) 1, dist (ψ (g x v u)) x0 < rL / 4 := by
    intro u hu
    apply hball
    have h1 := hfl.dist_base hx' hv' hu
    have h2 := mem_closedBall.1 hx
    calc dist (g x v u) (φ x0) ≤ dist (g x v u) x + dist x (φ x0) := dist_triangle _ _ _
      _ ≤ 4 / 3 * ‖v‖ + δ := by rw [dist_eq_norm (g x v u)]; gcongr
      _ ≤ 4 / 3 * δ + δ := by gcongr
      _ < δ2 := by linarith
  have hge := hfl.geod hB hx' hv' hs ht
  have hsp := hfl.speed' hB hx' hv' (t := t) hs
  have hG0 : 0 ≤ G x v v := by
    have hxK : x ∈ closedBall (φ x0) R := by
      have := hfl.mem x hx' v hv' 0 ⟨by norm_num, zero_le_one⟩
      rwa [(hfl.init x hx' v hv').1] at this
    have := hB.pos x hxK v
    have h3 := hB.lam_pos
    have : 0 ≤ lam * ‖v‖ ^ 2 := by positivity
    linarith
  have hd2 : (t - s) ^ 2 * G x v v = (|s - t| * √(G x v v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG0, sq_abs]; ring
  have hvel : ∀ τ ∈ Icc (0:ℝ) 1, ‖(t - s) • g' x v (s + τ * (t - s))‖ ≤ 3 * δ := by
    intro τ hτ
    have hτ' : s + τ * (t - s) ∈ Icc (-1:ℝ) 1 := by
      have e : s + τ * (t - s) = (1 - τ) • s + τ • t := by simp only [smul_eq_mul]; ring
      rw [e]
      exact convex_Icc (-1:ℝ) 1 hs ht (by linarith [hτ.2]) hτ.1 (by ring)
    have h1 := hfl.norm_vel hx' hv' hτ'
    have h2 : |t - s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [norm_smul, Real.norm_eq_abs]
    calc |t - s| * ‖g' x v (s + τ * (t - s))‖ ≤ 2 * (4 / 3 * δ) := by
          gcongr
          exact h1.trans (by gcongr)
      _ ≤ 3 * δ := by linarith
  have e0 : s + 0 * (t - s) = s := by ring
  have e1 : s + 1 * (t - s) = t := by ring
  apply le_antisymm
  · have := h.upper _ _ (|s - t| * √(G x v v)) (by positivity) hge.d1
      (fun τ hτ => (hge.d2 τ hτ).continuousWithinAt) (fun τ hτ => ⟨hRΩ (hge.mem τ hτ), by
        rw [hge.speed hB τ hτ, hsp, hd2]⟩)
    simpa only [e0, e1] using this
  · have hpq : dist (ψ (g x v s)) (ψ (g x v t)) < rL := by
      have h1 := hclose s hs
      have h2 := hclose t ht
      have h3 := dist_triangle_right (ψ (g x v s)) (ψ (g x v t)) x0
      linarith
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro l hl
    by_cases hll : l < rL
    · obtain ⟨z, z', T, N, hz, hzK, hT, hT0, hT1, hN, hlz, hz0, hz1⟩ := hlow _ _ l
        (by rw [dist_comm]; linarith [hclose s hs]) hl hll
      have hl0 : 0 ≤ l := dist_nonneg.trans hl.le
      rw [h.left _ (hRΩ (hfl.mem x hx' v hv' s hs))] at hz0
      rw [h.left _ (hRΩ (hfl.mem x hx' v hv' t ht))] at hz1
      have := hB.min_le hge hvel hsmall hz hzK hT hT0 hT1 hN hlz (by simp only [e0]; exact hz0)
        (by simp only [e1]; exact hz1)
      rw [hsp, hd2] at this
      exact le_of_sq_le_sq this hl0
    · push Not at hll
      -- use an intermediate length
      obtain ⟨l', hl1, hl2⟩ := exists_between hpq
      obtain ⟨z, z', T, N, hz, hzK, hT, hT0, hT1, hN, hlz, hz0, hz1⟩ := hlow _ _ l'
        (by rw [dist_comm]; linarith [hclose s hs]) hl1 hl2
      have hl0 : 0 ≤ l' := dist_nonneg.trans hl1.le
      rw [h.left _ (hRΩ (hfl.mem x hx' v hv' s hs))] at hz0
      rw [h.left _ (hRΩ (hfl.mem x hx' v hv' t ht))] at hz1
      have := hB.min_le hge hvel hsmall hz hzK hT hT0 hT1 hN hlz (by simp only [e0]; exact hz0)
        (by simp only [e1]; exact hz1)
      rw [hsp, hd2] at this
      exact (le_of_sq_le_sq this hl0).trans (hl2.le.trans hll)

end Chart

end MO

end PartR6

section PartR7

open Set Metric Topology Filter
open scoped RealInnerProductSpace NNReal

namespace MO

section LP

lemma e2_norm_sq (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma exists_frame {B : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ A : E2 →L[ℝ] E2, (∀ u, B (A u) (A u) = ‖u‖ ^ 2) ∧ Function.Surjective A := by
  let e1 : E2 := EuclideanSpace.single 0 1
  let e2 : E2 := EuclideanSpace.single 1 1
  have he1 : e1 ≠ 0 := by
    intro h
    have := congrArg (fun v : E2 => v 0) h
    simp [e1] at this
  have ha := hpos e1 he1
  set a := B e1 e1 with hadef
  set f := e2 - (B e2 e1 / a) • e1 with hf
  have hf0 : f ≠ 0 := by
    intro h
    have := congrArg (fun v : E2 => v 1) h
    simp [f, e1, e2] at this
  have hb := hpos f hf0
  set b := B f f with hbdef
  have hfe : B f e1 = 0 := by
    simp only [hf, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← hadef]
    field_simp
    ring
  have hef : B e1 f = 0 := by rw [hs]; exact hfe
  let π0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let A : E2 →L[ℝ] E2 := π0.smulRight ((√a)⁻¹ • e1) + π1.smulRight ((√b)⁻¹ • f)
  have hA : ∀ u : E2, A u = u 0 • ((√a)⁻¹ • e1) + u 1 • ((√b)⁻¹ • f) := by
    intro u
    simp [A, π0, π1]
  have key : ∀ u, B (A u) (A u) = ‖u‖ ^ 2 := by
    intro u
    rw [hA, e2_norm_sq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hfe, hef, ← hadef, ← hbdef]
    have h1 : (√a)⁻¹ * ((√a)⁻¹ * a) = 1 := by
      have := Real.mul_self_sqrt ha.le
      have h0 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
      field_simp
      rw [sq]; exact this.symm
    have h2 : (√b)⁻¹ * ((√b)⁻¹ * b) = 1 := by
      have := Real.mul_self_sqrt hb.le
      have h0 : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
      field_simp
      rw [sq]; exact this.symm
    linear_combination (u 0) ^ 2 * h1 + (u 1) ^ 2 * h2
  refine ⟨A, key, ?_⟩
  have hinj : Function.Injective (A : E2 →ₗ[ℝ] E2) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := key v
    have h2 : A v = 0 := hv
    rw [h2, map_zero] at h1
    have h3 : ‖v‖ ^ 2 = 0 := h1.symm
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  exact LinearMap.injective_iff_surjective.1 hinj

variable {S : Type} [MetricSpace S] {x0 : S} {φ : S → E2} {ψ : E2 → S} {K : Set E2}
  {G : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ} {g g' : E2 → E2 → ℝ → E2} {lam C1 C2 ρ δ r0 : ℝ}

lemma LocGeo.exists_vec (h : LocGeo x0 φ ψ K G g g' lam C1 C2 ρ δ r0) {p q : S} (hp : dist x0 p < r0)
    (hq : dist x0 q < r0) : ∃ v ∈ closedBall (0:E2) δ, g (φ p) v 1 = φ q ∧ √(G (φ p) v v) = dist p q := by
  obtain ⟨hp1, hp2⟩ := h.near p hp
  obtain ⟨hq1, hq2⟩ := h.near q hq
  have hδ := h.δ_pos
  have hpδ : φ p ∈ closedBall (φ x0) δ := closedBall_subset_closedBall (by linarith) hp2
  have hpρ : φ p ∈ closedBall (φ x0) ρ := closedBall_subset_closedBall h.δ_le hpδ
  have hd : ‖φ q - φ p‖ ≤ δ / 2 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right (φ q) (φ p) (φ x0)
    rw [mem_closedBall] at hp2 hq2
    linarith
  obtain ⟨v, hv, hgv⟩ := h.flow.surj hδ.le h.δ_le hpρ hd
  refine ⟨v, hv, hgv, ?_⟩
  have h1 := h.dist_eq _ hpδ v hv 0 ⟨by norm_num, zero_le_one⟩ 1 ⟨by norm_num, le_rfl⟩
  rw [hgv, (h.flow.init _ hpρ v (closedBall_subset_closedBall h.δ_le hv)).1, hp1, hq1] at h1
  rw [h1]; simp

lemma LocGeo.G_nonneg (h : LocGeo x0 φ ψ K G g g' lam C1 C2 ρ δ r0) {p : S} (hp : dist x0 p < r0) (v : E2) :
    0 ≤ G (φ p) v v := by
  have hpρ : φ p ∈ closedBall (φ x0) ρ :=
    closedBall_subset_closedBall (by linarith [h.δ_pos, h.δ_le]) (h.near p hp).2
  have h0 : (0:E2) ∈ closedBall (0:E2) ρ := mem_closedBall_self (h.δ_pos.le.trans h.δ_le)
  have hxK : φ p ∈ K := by
    have := h.flow.mem _ hpρ 0 h0 0 ⟨by norm_num, zero_le_one⟩
    rwa [(h.flow.init _ hpρ 0 h0).1] at this
  have := h.bd.pos _ hxK v
  have h3 := h.bd.lam_pos
  have : 0 ≤ lam * ‖v‖ ^ 2 := by positivity
  linarith

/-- The broken geodesic lemma for flow lines. -/
lemma LocGeo.broken (h : LocGeo x0 φ ψ K G g g' lam C1 C2 ρ δ r0) {p q : S} (hp : dist x0 p < r0)
    (hq : dist x0 q < r0) {γ1 γ1' γ1'' γ2 γ2' γ2'' : ℝ → E2}
    (g1 : Geod K G (fderiv ℝ G) γ1 γ1' γ1'') (g2 : Geod K G (fderiv ℝ G) γ2 γ2' γ2'')
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd : dist p q = d1 + d2)
    (e1 : G (γ1 0) (γ1' 0) (γ1' 0) = d1 ^ 2)
    (e2 : G (γ2 0) (γ2' 0) (γ2' 0) = d2 ^ 2) (h01 : γ1 0 = φ p) (h12 : γ1 1 = γ2 0) (h2 : γ2 1 = φ q)
    {v : E2} (hv : v ∈ closedBall (0:E2) δ) (hgv : g (φ p) v 1 = φ q) :
    γ1 1 = g (φ p) v (d1 / (d1 + d2)) ∧ d1⁻¹ • γ1' 1 = d2⁻¹ • γ2' 0 := by
  obtain ⟨hp1, hp2⟩ := h.near p hp
  obtain ⟨hq1, hq2⟩ := h.near q hq
  have hδ := h.δ_pos
  have hpδ : φ p ∈ closedBall (φ x0) δ := closedBall_subset_closedBall (by linarith) hp2
  have hpρ : φ p ∈ closedBall (φ x0) ρ := closedBall_subset_closedBall h.δ_le hpδ
  have hvρ : v ∈ closedBall (0:E2) ρ := closedBall_subset_closedBall h.δ_le hv
  have hvn : ‖v‖ ≤ δ := mem_closedBall_zero_iff.1 hv
  have h0' : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h1' : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hge := h.flow.geod h.bd hpρ hvρ h0' h1'
  have hsp := h.flow.speed' h.bd hpρ hvρ (t := 1) h0'
  have hv2 : G (φ p) v v = (d1 + d2) ^ 2 := by
    have k1 := h.dist_eq _ hpδ v hv 0 h0' 1 h1'
    rw [hgv, (h.flow.init _ hpρ v hvρ).1, hp1, hq1, hd] at k1
    have k2 : d1 + d2 = √(G (φ p) v v) := by rw [k1]; simp
    rw [k2, Real.sq_sqrt (h.G_nonneg hp v)]
  have hvel : ∀ τ ∈ Icc (0:ℝ) 1, ‖((1:ℝ) - 0) • g' (φ p) v (0 + τ * (1 - 0))‖ ≤ 3 * δ := by
    intro τ hτ
    have hτ' : 0 + τ * (1 - 0) ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hτ.1, hτ.2]
    have k1 := h.flow.norm_vel hpρ hvρ hτ'
    rw [sub_zero, one_smul]
    simp only [sub_zero] at k1
    linarith
  have hb := h.bd.broken hge hvel (by positivity) h.small g1 g2 hd1 hd2
    (by rw [hsp, hv2]; ring) e1 e2
    (by rw [h01]; simp only [zero_mul, add_zero]; exact (h.flow.init _ hpρ v hvρ).1.symm) h12
    (by rw [h2]; simp only [sub_zero, mul_one, zero_add]; exact hgv.symm)
  refine ⟨?_, hb.2.2⟩
  have := hb.1 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

end LP

end MO

end PartR7

section PartR8

open Set Metric Topology Filter
open scoped RealInnerProductSpace NNReal

namespace MO

section LP2

variable {S : Type} [MetricSpace S] {x0 : S} {φ : S → E2} {ψ : E2 → S} {K : Set E2}
  {G : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ} {g g' : E2 → E2 → ℝ → E2} {lam C1 C2 ρ δ r0 : ℝ}

theorem LocGeo.lpolar (h : LocGeo x0 φ ψ K G g g' lam C1 C2 ρ δ r0) :
    ∃ r > 0, ∀ p, dist x0 p < r → ∃ Φ : E2 → S, LPolar r p Φ := by
  have hδ := h.δ_pos
  have hr0 := h.r0_pos
  have hlam := h.bd.lam_pos
  have hsl : 0 < √lam := Real.sqrt_pos.2 hlam
  set r := min (r0 / 4) (δ * √lam) with hr
  have hrp : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ r0 / 4 := min_le_left _ _
  have hr2 : r ≤ δ * √lam := min_le_right _ _
  refine ⟨r, hrp, fun p hpr => ?_⟩
  have hp : dist x0 p < r0 := by linarith
  obtain ⟨hp1, hp2⟩ := h.near p hp
  set x := φ p with hx
  have hxδ : x ∈ closedBall (φ x0) δ := closedBall_subset_closedBall (by linarith) hp2
  have hxρ : x ∈ closedBall (φ x0) ρ := closedBall_subset_closedBall h.δ_le hxδ
  have hδρ : ∀ {v : E2}, v ∈ closedBall (0:E2) δ → v ∈ closedBall (0:E2) ρ :=
    fun hv => closedBall_subset_closedBall h.δ_le hv
  have i0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hxK : x ∈ K := by
    have h0 : (0:E2) ∈ closedBall (0:E2) ρ := mem_closedBall_self (hδ.le.trans h.δ_le)
    have := h.flow.mem _ hxρ 0 h0 0 i0
    rwa [(h.flow.init _ hxρ 0 h0).1] at this
  obtain ⟨A, hA, hAs⟩ := exists_frame (h.bd.symm x hxK) (h.bd.pos' hxK)
  have hAinj : ∀ u w : E2, A u = A w → u = w := by
    intro u w huw
    have h1 := hA (u - w)
    rw [map_sub, huw, sub_self, map_zero] at h1
    have h3 : ‖u - w‖ ^ 2 = 0 := h1.symm
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  have hAδ : ∀ u : E2, ‖u‖ ≤ r → A u ∈ closedBall (0:E2) δ := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    have h1 := h.bd.pos x hxK (A u)
    rw [hA] at h1
    have h2 : ‖u‖ ^ 2 ≤ (δ * √lam) ^ 2 := by gcongr; exact hu.trans hr2
    rw [mul_pow, Real.sq_sqrt hlam.le] at h2
    have h3 : lam * ‖A u‖ ^ 2 ≤ lam * δ ^ 2 := by linarith
    have h4 : ‖A u‖ ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left h3 hlam
    exact le_of_sq_le_sq h4 hδ.le
  let Φ : E2 → S := fun u => ψ (g x (A u) 1)
  have hφΦ : ∀ u : E2, ‖u‖ ≤ r → φ (Φ u) = g x (A u) 1 := fun u hu =>
    h.left _ (h.flow.mem x hxρ _ (hδρ (hAδ u hu)) 1 i1)
  have hrA : ∀ u : E2, ‖u‖ = 1 → r • A u ∈ closedBall (0:E2) δ := by
    intro u hu
    rw [← map_smul]
    exact hAδ _ (by rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hrp, mul_one])
  have hdivr : ∀ s : ℝ, |s| ≤ r → s / r ∈ Icc (-1:ℝ) 1 := by
    intro s hs
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hrp]
    exact (div_le_one hrp).2 hs
  have hline : ∀ u : E2, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ r → g x (A (s • u)) 1 = g x (r • A u) (s / r) := by
    intro u hu s hs
    have h1 := (h.flow.hom x hxρ _ (hδρ (hrA u hu)) (s / r) (hdivr s hs) 1 i1).1
    rw [mul_one, smul_smul, div_mul_cancel₀ _ hrp.ne', ← map_smul] at h1
    exact h1
  have hnormline : ∀ u : E2, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ r → ‖s • u‖ ≤ r := by
    intro u hu s hs; rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; exact hs
  have hzero : Φ 0 = p := by
    simp only [Φ, map_zero, (h.flow.zero_vel hxρ (hδ.le.trans h.δ_le) i1).1]
    exact hp1
  have hdist : ∀ u : E2, ‖u‖ = 1 → ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → dist (Φ (s • u)) (Φ (t • u)) = |s - t| := by
    intro u hu s t hs ht
    simp only [Φ]
    rw [hline u hu s hs, hline u hu t ht, h.dist_eq x hxδ _ (hrA u hu) _ (hdivr s hs) _ (hdivr t ht)]
    have e1 : G x (r • A u) (r • A u) = r ^ 2 := by
      rw [← map_smul, hA, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hrp]
    rw [e1, Real.sqrt_sq hrp.le, ← sub_div, abs_div, abs_of_pos hrp, div_mul_cancel₀ _ hrp.ne']
  have hdist0 : ∀ u : E2, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ r → dist p (Φ (s • u)) = |s| := by
    intro u hu s hs
    have := hdist u hu 0 s (by simpa using hrp.le) hs
    rw [zero_smul, hzero, zero_sub, abs_neg] at this
    exact this
  have hclose : ∀ q, dist p q ≤ r → dist x0 q < r0 := by
    intro q hq
    have := dist_triangle x0 p q
    linarith
  have hsurj : ∀ y, dist p y ≤ r → ∃ v, ‖v‖ = dist p y ∧ Φ v = y := by
    intro y hy
    obtain ⟨v, hv, hgv, hvd⟩ := h.exists_vec hp (hclose y hy)
    obtain ⟨u, hu⟩ := hAs v
    refine ⟨u, ?_, ?_⟩
    · rw [← hvd, ← hu, ← hx, hA, Real.sqrt_sq (norm_nonneg _)]
    · simp only [Φ, hu]
      rw [hgv]; exact (h.near y (hclose y hy)).1
  have hsurj1 : ∀ y, 0 < dist p y → dist p y ≤ r → ∃ u : E2, ‖u‖ = 1 ∧ Φ (dist p y • u) = y := by
    intro y hy0 hy
    obtain ⟨v, hv1, hv2⟩ := hsurj y hy
    refine ⟨(dist p y)⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, hv1, norm_inv, Real.norm_eq_abs, abs_of_pos hy0, inv_mul_cancel₀ hy0.ne']
    · rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]; exact hv2
  -- between
  have hBT : ∀ u : E2, ‖u‖ = 1 → ∀ (b t : ℝ) (m : S), 0 < t → t < b → b ≤ r → dist p m = t →
      dist m (Φ (b • u)) = b - t → m = Φ (t • u) := by
    intro u hu b t m ht htb hb hm1 hm2
    have hb0 : 0 < b := ht.trans htb
    have habs : |b| ≤ r := by rwa [abs_of_pos hb0]
    have hbn := hnormline u hu b habs
    have hpq : dist p (Φ (b • u)) = b := by rw [hdist0 u hu b habs, abs_of_pos hb0]
    have hq : dist x0 (Φ (b • u)) < r0 := hclose _ (by rw [hpq]; exact hb)
    have hm : dist x0 m < r0 := hclose _ (by rw [hm1]; linarith)
    obtain ⟨v1, hv1, hgv1, hvd1⟩ := h.exists_vec hp hm
    obtain ⟨v2, hv2, hgv2, hvd2⟩ := h.exists_vec hm hq
    have hmρ : φ m ∈ closedBall (φ x0) ρ :=
      closedBall_subset_closedBall (by linarith [h.δ_le]) (h.near m hm).2
    have g1 := h.flow.geod h.bd hxρ (hδρ hv1) i0 i1
    have g2 := h.flow.geod h.bd hmρ (hδρ hv2) i0 i1
    have s1 := h.flow.speed' h.bd hxρ (hδρ hv1) (t := 1) i0
    have s2 := h.flow.speed' h.bd hmρ (hδρ hv2) (t := 1) i0
    have hG1 : G x v1 v1 = t ^ 2 := by
      rw [← hm1, ← hvd1, Real.sq_sqrt (h.G_nonneg hp v1)]
    have hG2 : G (φ m) v2 v2 = (b - t) ^ 2 := by
      rw [← hm2, ← hvd2, Real.sq_sqrt (h.G_nonneg hm v2)]
    have hb1 := (h.broken hp hq g1 g2 ht (sub_pos.2 htb) (by rw [hpq]; ring)
      (by rw [s1, hG1]; ring) (by rw [s2, hG2]; ring)
      (by simp only [zero_mul, add_zero]; exact (h.flow.init x hxρ v1 (hδρ hv1)).1)
      (by simp only [zero_mul, add_zero, sub_zero, one_mul, zero_add]
          rw [hgv1]; exact (h.flow.init _ hmρ v2 (hδρ hv2)).1.symm)
      (by simp only [sub_zero, one_mul, zero_add]; exact hgv2)
      (hAδ _ hbn) (hφΦ _ hbn).symm).1
    simp only [sub_zero, one_mul, zero_add] at hb1
    rw [hgv1] at hb1
    have e1 : t / (t + (b - t)) = t / b * 1 := by rw [mul_one]; congr 1; ring
    have htb' : t / b ∈ Icc (-1:ℝ) 1 := by
      constructor
      · have : 0 ≤ t / b := by positivity
        linarith
      · exact (div_le_one hb0).2 htb.le
    rw [e1, ← (h.flow.hom x hxρ _ (hδρ (hAδ _ hbn)) (t / b) htb' 1 i1).1, ← map_smul, smul_smul,
      div_mul_cancel₀ _ hb0.ne'] at hb1
    have := (h.near m hm).1
    rw [hb1] at this
    exact this.symm
  -- smoothness at p
  have hBR : ∀ u u' : E2, ‖u‖ = 1 → ‖u'‖ = 1 → ∀ a b : ℝ, -r ≤ a → a < 0 → 0 < b → b ≤ r →
      dist (Φ (a • u')) (Φ (b • u)) = b - a → u' = u := by
    intro u u' hu hu' a b har ha hb hbr hd
    have habs : |b| ≤ r := by rwa [abs_of_pos hb]
    have haabs : |a| ≤ r := by rw [abs_of_neg ha]; linarith
    have hbn := hnormline u hu b habs
    have han := hnormline u' hu' a haabs
    have hq1 : dist x0 (Φ (a • u')) < r0 := hclose _ (by rw [hdist0 u' hu' a haabs]; exact haabs)
    have hq2 : dist x0 (Φ (b • u)) < r0 := hclose _ (by rw [hdist0 u hu b habs]; exact habs)
    obtain ⟨v, hv, hgv, hvd⟩ := h.exists_vec hq1 hq2
    have g1 := h.flow.geod h.bd hxρ (hδρ (hrA u' hu')) (hdivr a haabs) i0
    have g2 := h.flow.geod h.bd hxρ (hδρ (hrA u hu)) i0 (hdivr b habs)
    have s1 := h.flow.speed' h.bd hxρ (hδρ (hrA u' hu')) (t := 0) (hdivr a haabs)
    have s2 := h.flow.speed' h.bd hxρ (hδρ (hrA u hu)) (t := b / r) i0
    have eG : ∀ w : E2, ‖w‖ = 1 → G x (r • A w) (r • A w) = r ^ 2 := by
      intro w hw
      rw [← map_smul, hA, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hrp]
    have hi := h.flow.init x hxρ _ (hδρ (hrA u hu))
    have hi' := h.flow.init x hxρ _ (hδρ (hrA u' hu'))
    have e01 : a / r + 1 * (0 - a / r) = 0 := by ring
    have hb1 := (h.broken hq1 hq2 g1 g2 (d1 := -a) (d2 := b) (by linarith) hb (by rw [hd]; ring)
      (by rw [s1, eG u' hu']; field_simp; ring) (by rw [s2, eG u hu]; field_simp; ring)
      (by simp only [zero_mul, add_zero]; rw [hφΦ _ han, hline u' hu' a haabs])
      (by simp only [e01, zero_mul, add_zero]; rw [hi.1, hi'.1])
      (by simp only [sub_zero, one_mul, zero_add]; rw [hφΦ _ hbn, hline u hu b habs])
      hv hgv).2
    simp only [e01, zero_mul, add_zero] at hb1
    rw [hi.2, hi'.2, smul_smul, smul_smul, smul_smul, smul_smul] at hb1
    have c1 : (-a)⁻¹ * (0 - a / r) * r = 1 := by
      have h1 : a ≠ 0 := ha.ne
      have h2 : r ≠ 0 := hrp.ne'
      rw [zero_sub, inv_neg, neg_mul_neg, mul_assoc, div_mul_cancel₀ _ h2, inv_mul_cancel₀ h1]
    have c2 : b⁻¹ * (b / r - 0) * r = 1 := by field_simp; ring
    rw [c1, c2, one_smul, one_smul] at hb1
    exact hAinj _ _ hb1
  refine ⟨Φ, hzero, fun u hu s t hs ht => hdist u hu s t hs ht, ?_, ?_, hsurj, ?_⟩
  · -- continuity
    have hc1 : ContinuousOn (fun v : E2 => g x v 1) (closedBall 0 δ) := by
      have : LipschitzOnWith (4 / 3 : ℝ≥0) (fun v : E2 => g x v 1) (closedBall 0 δ) := by
        refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
        have k1 := h.flow.near0 x hxρ v (hδρ hv) w (hδρ hw) 1 i1
        rw [one_smul] at k1
        rw [dist_eq_norm, dist_eq_norm]
        have k2 := norm_le_norm_add_norm_sub' (g x v 1 - g x w 1) (v - w)
        have : ((4 / 3 : ℝ≥0) : ℝ) = 4 / 3 := by norm_num
        rw [this]
        linarith
      exact this.continuousOn
    have hm1 : MapsTo A (closedBall (0:E2) r) (closedBall 0 δ) := fun u hu =>
      hAδ u (mem_closedBall_zero_iff.1 hu)
    have hc2 := hc1.comp A.continuous.continuousOn hm1
    exact h.cont.comp hc2 (fun u hu => h.flow.mem x hxρ _ (hδρ (hm1 hu)) 1 i1)
  · -- injectivity
    intro u hu w hw huw
    rw [mem_closedBall_zero_iff] at hu hw
    have k0 : g x (A u) 1 = g x (A w) 1 := by rw [← hφΦ u hu, ← hφΦ w hw, huw]
    have k1 := h.flow.near0 x hxρ _ (hδρ (hAδ u hu)) _ (hδρ (hAδ w hw)) 1 i1
    rw [k0, sub_self, one_smul, zero_sub, norm_neg] at k1
    have k2 : ‖A u - A w‖ = 0 := by linarith [norm_nonneg (A u - A w)]
    exact hAinj _ _ (sub_eq_zero.1 (norm_eq_zero.1 k2))
  · -- geodesics
    intro a b c ha ha0 hb0 hb hc hc0
    have m0 : (0:ℝ) ∈ Icc a b := ⟨ha0, hb0⟩
    have hd0 : ∀ t ∈ Icc a b, dist p (c t) = |t| := by
      intro t ht
      have := hc 0 m0 t ht
      rw [hc0, zero_sub, abs_neg] at this
      exact this
    rcases hb0.lt_or_eq with hbpos | hbz
    · have mb : b ∈ Icc a b := ⟨ha0.trans hb0, le_rfl⟩
      have hdb : dist p (c b) = b := by rw [hd0 b mb, abs_of_pos hbpos]
      obtain ⟨u, hu, hub⟩ := hsurj1 (c b) (by rw [hdb]; exact hbpos) (by rw [hdb]; exact hb)
      rw [hdb] at hub
      refine ⟨u, hu, fun t ht => ?_⟩
      rcases lt_trichotomy t 0 with htn | htz | htp
      · have hdt : dist p (c t) = -t := by rw [hd0 t ht, abs_of_neg htn]
        obtain ⟨w, hw, hwt⟩ := hsurj1 (c t) (by rw [hdt]; linarith) (by rw [hdt]; linarith [ht.1])
        rw [hdt] at hwt
        have hwt' : Φ (t • (-w)) = c t := by rw [← hwt]; congr 1; rw [smul_neg, neg_smul]
        have := hBR u (-w) hu (by rw [norm_neg, hw]) t b (by linarith [ht.1]) htn hbpos hb (by
          rw [hwt', hub, hc t ht b mb, abs_of_neg (by linarith)]; ring)
        rw [← hwt', this]
      · rw [htz, hc0, zero_smul, hzero]
      · rcases ht.2.lt_or_eq with htb | htb
        · exact hBT u hu b t (c t) htp htb hb (by rw [hd0 t ht, abs_of_pos htp]) (by
            rw [hub, hc t ht b mb, abs_of_neg (by linarith)]; ring)
        · rw [htb, hub]
    · rcases ha0.lt_or_eq with haneg | haz
      · have ma : a ∈ Icc a b := ⟨le_rfl, ha0.trans hb0⟩
        have hda : dist p (c a) = -a := by rw [hd0 a ma, abs_of_neg haneg]
        obtain ⟨w, hw, hwa⟩ := hsurj1 (c a) (by rw [hda]; linarith) (by rw [hda]; linarith)
        rw [hda] at hwa
        refine ⟨-w, by rw [norm_neg, hw], fun t ht => ?_⟩
        have e : t • (-w) = (-t) • w := by rw [smul_neg, neg_smul]
        rw [e]
        have ht0 : t ≤ 0 := by rw [hbz]; exact ht.2
        rcases ht0.lt_or_eq with htn | htz
        · rcases ht.1.lt_or_eq with hta | hta
          · exact hBT w hw (-a) (-t) (c t) (by linarith) (by linarith) (by linarith)
              (by rw [hd0 t ht, abs_of_neg htn]) (by
                rw [hwa, hc t ht a ma, abs_of_pos (by linarith)]; ring)
          · rw [← hta, hwa]
        · rw [htz, hc0, neg_zero, zero_smul, hzero]
      · refine ⟨EuclideanSpace.single 0 1, by simp, fun t ht => ?_⟩
        have : t = 0 := le_antisymm (by rw [hbz]; exact ht.2) (by rw [← haz]; exact ht.1)
        rw [this, hc0, zero_smul, hzero]

end LP2

end MO

end PartR8

section PartR9a

open Set Filter Topology Manifold Bundle MeasureTheory Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MO

section

variable {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]

noncomputable def chD (x0 : S) (y : E2) :
    E2 →L[ℝ] TangentSpace 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x0).symm y) :=
  (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).symmL ℝ ((extChartAt 𝓘(ℝ, E2) x0).symm y)

noncomputable def chG (x0 : S) (y : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := TangentSpace 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x0).symm y))).bilinearComp
    (chD x0 y) (chD x0 y)

theorem chG_apply (x0 : S) (y v w : E2) : chG x0 y v w = ⟪chD x0 y v, chD x0 y w⟫ := rfl

theorem chG_symm (x0 : S) (y v w : E2) : chG x0 y v w = chG x0 y w v := by
  rw [chG_apply, chG_apply, real_inner_comm]

theorem chG_self (x0 : S) (y v : E2) : chG x0 y v v = ‖chD x0 y v‖ ^ 2 := by
  rw [chG_apply, real_inner_self_eq_norm_sq]

omit [IsManifold 𝓘(ℝ, E2) ∞ S] [RiemannianBundle fun p : S => TangentSpace 𝓘(ℝ, E2) p] in
theorem mem_src {x0 : S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x0).target) :
    (extChartAt 𝓘(ℝ, E2) x0).symm y ∈ (chartAt E2 x0).source := by
  have := (extChartAt 𝓘(ℝ, E2) x0).map_target hy
  rwa [extChartAt_source] at this

omit [RiemannianBundle fun p : S => TangentSpace 𝓘(ℝ, E2) p] in
theorem mem_bse {x0 : S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x0).target) :
    (extChartAt 𝓘(ℝ, E2) x0).symm y ∈
      (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).baseSet := by
  simpa using mem_src hy

omit [RiemannianBundle fun p : S => TangentSpace 𝓘(ℝ, E2) p] in
theorem chD_ne {x0 : S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x0).target) {v : E2}
    (hv : v ≠ 0) : chD x0 y v ≠ 0 := by
  intro h
  apply hv
  have := (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).continuousLinearMapAt_symmL
    (R := ℝ) (mem_bse hy) v
  rw [← this]
  change _ = (0 : E2)
  have h2 : (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).symmL ℝ
    ((extChartAt 𝓘(ℝ, E2) x0).symm y) v = 0 := h
  rw [h2, map_zero]

theorem chG_pos {x0 : S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x0).target) {v : E2}
    (hv : v ≠ 0) : 0 < chG x0 y v v := by
  rw [chG_self]
  have := norm_pos_iff.2 (chD_ne hy hv)
  positivity

theorem chG_smooth [IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2
      (fun p : S => TangentSpace 𝓘(ℝ, E2) p)] (x0 : S) :
    ContDiffOn ℝ 2 (chG x0) (extChartAt 𝓘(ℝ, E2) x0).target := by
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  have hs : ∀ v : E2, ContMDiffOn 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 2
      (fun m : S => TotalSpace.mk' E2 m
        ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).symmL ℝ m v))
      (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).baseSet := by
    intro v
    have h1 := (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).contMDiffOn_symm
      (IB := 𝓘(ℝ, E2)) (n := 2)
    have h2 : ContMDiffOn 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 2 (fun m : S => (m, v))
      (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x0).baseSet :=
      contMDiffOn_id.prodMk contMDiffOn_const
    refine (h1.comp h2 ?_).congr ?_
    · intro m hm
      rw [mem_preimage, Trivialization.mem_target]
      exact hm
    · intro m hm
      simp only [Function.comp]
      rw [← Trivialization.mk_symm _ hm, Trivialization.symmL_apply _ hm]
  have hR : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) 2 E2
      (fun p : S => TangentSpace 𝓘(ℝ, E2) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) ENat.LEInfty.out
  have h3 := (hs v).inner_bundle (hs w)
  have h4 : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) 2 (extChartAt 𝓘(ℝ, E2) x0).symm
    (extChartAt 𝓘(ℝ, E2) x0).target := contMDiffOn_extChartAt_symm x0
  have h5 := h3.comp h4 (fun y hy => mem_bse hy)
  exact h5.contDiffOn

end

end MO

end PartR9a

section PartR9b

open Set Filter Topology Manifold Bundle MeasureTheory Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MO

section

variable {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]

omit [RiemannianBundle fun p : S => TangentSpace 𝓘(ℝ, E2) p] in
theorem chart_mfderivWithin {x0 : S} {z : ℝ → E2} {v : E2} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hz : HasDerivWithinAt z v (Icc 0 1) t) (hm : z t ∈ (extChartAt 𝓘(ℝ, E2) x0).target) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x0).symm ∘ z) (Icc (0:ℝ) 1) t (1:ℝ)
      = chD x0 (z t) v := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) z (Icc (0:ℝ) 1) t :=
    hz.differentiableWithinAt.mdifferentiableWithinAt
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x0).symm ∘ z) (Icc (0:ℝ) 1) t =
      (mfderivWithin 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x0).symm (range 𝓘(ℝ, E2)) (z t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) z (Icc (0:ℝ) 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm hm
    · exact h1
    · intro x _
      simp
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have h3 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) z (Icc (0:ℝ) 1) t (1:ℝ) = v := by
    rw [mfderivWithin_eq_fderivWithin]
    have := hz.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [← fderivWithin_derivWithin] at this
    exact this
  have h4 : chD x0 (z t) =
      mfderivWithin 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x0).symm (range 𝓘(ℝ, E2)) (z t) := by
    have h5 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E2)) (mem_src hm)
    rw [(extChartAt 𝓘(ℝ, E2) x0).right_inv hm] at h5
    exact h5
  rw [h4, h2]
  exact congrArg _ h3

end

end MO

end PartR9b

section PartR9c

open Set Filter Topology Manifold Bundle MeasureTheory Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MO

section

variable {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]
  [IsRiemannianManifold 𝓘(ℝ, E2) S]

omit [IsRiemannianManifold 𝓘(ℝ, E2) S] in
theorem chart_length {x0 : S} {z z' : ℝ → E2}
    (hz : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ (extChartAt 𝓘(ℝ, E2) x0).target) :
    pathELength 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x0).symm ∘ z) 0 1 =
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (√(chG x0 (z t) (z' t) (z' t))) := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h1 := chart_mfderivWithin ht (hz t ht) (hm t ht)
  have h2 : √(chG x0 (z t) (z' t) (z' t)) = ‖chD x0 (z t) (z' t)‖ := by
    rw [chG_self, Real.sqrt_sq (norm_nonneg _)]
  simp only
  rw [h2, ofReal_norm]
  exact congrArg _ h1

theorem chart_upper (x0 : S) (z z' : ℝ → E2) (d : ℝ) (hd : 0 ≤ d)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hc : ContinuousOn z' (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ (extChartAt 𝓘(ℝ, E2) x0).target ∧
      chG x0 (z t) (z' t) (z' t) ≤ d ^ 2) :
    dist ((extChartAt 𝓘(ℝ, E2) x0).symm (z 0)) ((extChartAt 𝓘(ℝ, E2) x0).symm (z 1)) ≤ d := by
  have hz1 : ContDiffOn ℝ 1 z (Icc 0 1) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t ht => (hz t ht).differentiableWithinAt, hc.congr ?_⟩
    intro t ht
    exact (hz t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have h4 : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) x0).symm
    (extChartAt 𝓘(ℝ, E2) x0).target := by
    have : IsManifold 𝓘(ℝ, E2) 1 S := IsManifold.of_le (n := ∞) ENat.LEInfty.out
    exact contMDiffOn_extChartAt_symm x0
  have h5 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 ((extChartAt 𝓘(ℝ, E2) x0).symm ∘ z) (Icc 0 1) :=
    h4.comp hz1.contMDiffOn (fun t ht => (h t ht).1)
  have h6 := riemannianEDist_le_pathELength h5 rfl rfl zero_le_one
  rw [chart_length hz (fun t ht => (h t ht).1)] at h6
  have h7 : ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (√(chG x0 (z t) (z' t) (z' t))) ≤
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal d := by
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply ENNReal.ofReal_le_ofReal
    exact Real.sqrt_le_iff.2 ⟨hd, (h t ht).2⟩
  have h8 : ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal d = ENNReal.ofReal d := by
    simp
  rw [h8] at h7
  have h9 := h6.trans h7
  rw [← IsRiemannianManifold.out, edist_dist] at h9
  exact (ENNReal.ofReal_le_ofReal_iff hd).1 h9

end

end MO

end PartR9c

section PartR9d

open Set Filter Topology Manifold Bundle MeasureTheory Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MO

section

variable {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]
  [IsRiemannianManifold 𝓘(ℝ, E2) S]

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem exists_path {p q : S} {l : ℝ} (h : dist p q < l) :
    ∃ γ : ℝ → S, γ 0 = p ∧ γ 1 = q ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 γ (Icc 0 1) ∧
      pathELength 𝓘(ℝ, E2) γ 0 1 < ENNReal.ofReal l := by
  have h1 : riemannianEDist 𝓘(ℝ, E2) p q < ENNReal.ofReal l := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg h)).2 h
  exact exists_lt_of_riemannianEDist_lt h1

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem path_dist {γ : ℝ → S} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 γ (Icc 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ENNReal.ofReal (dist (γ a) (γ b)) ≤ pathELength 𝓘(ℝ, E2) γ a b := by
  rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E2))]
  exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ha hb)) rfl rfl hab

theorem chart_lower [IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2
      (fun p : S => TangentSpace 𝓘(ℝ, E2) p)] (x0 : S) :
    ∀ W ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) x0 x0), ∃ r > 0, ∀ (p q : S) (l : ℝ), dist x0 p < r →
      dist p q < l → l < r →
    ∃ (z z' : ℝ → E2) (T N : ℝ → ℝ),
      (∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' τ) (Icc 0 1) τ) ∧
      (∀ τ ∈ Icc (0:ℝ) 1, z τ ∈ W) ∧ (∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt T (N τ) (Icc 0 1) τ) ∧
      T 0 = 0 ∧ T 1 = 1 ∧ (∀ τ ∈ Icc (0:ℝ) 1, 0 < N τ) ∧
      (∀ τ ∈ Icc (0:ℝ) 1, chG x0 (z τ) (z' τ) (z' τ) ≤ (l * N τ) ^ 2) ∧
      z 0 = extChartAt 𝓘(ℝ, E2) x0 p ∧ z 1 = extChartAt 𝓘(ℝ, E2) x0 q := by
  intro W hW
  have h1 : (extChartAt 𝓘(ℝ, E2) x0) ⁻¹' W ∈ 𝓝 x0 := continuousAt_extChartAt x0 hW
  have h2 := inter_mem h1 (chart_source_mem_nhds E2 x0)
  obtain ⟨r2, hr2, hsub⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨r2 / 2, by positivity, ?_⟩
  intro p q l hp hpq hl
  have hl0 : 0 < l := lt_of_le_of_lt dist_nonneg hpq
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_path hpq
  have hin : ∀ τ ∈ Icc (0:ℝ) 1, γ τ ∈ (extChartAt 𝓘(ℝ, E2) x0) ⁻¹' W ∩ (chartAt E2 x0).source := by
    intro τ hτ
    apply hsub
    have h3 := path_dist hγ le_rfl hτ.1 hτ.2
    have h4 := (h3.trans (pathELength_mono le_rfl hτ.2)).trans_lt hlen
    rw [ENNReal.ofReal_lt_ofReal_iff hl0, hγ0] at h4
    rw [mem_ball, dist_comm]
    have := dist_triangle x0 p (γ τ)
    linarith
  have hI1 : IsManifold 𝓘(ℝ, E2) 1 S := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have hz : ContDiffOn ℝ 1 (extChartAt 𝓘(ℝ, E2) x0 ∘ γ) (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (x := x0)).comp hγ (fun τ hτ => (hin τ hτ).2)
  have hU := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  obtain ⟨hzd, hzc⟩ := (contDiffOn_one_iff_derivWithin hU).1 hz
  set z : ℝ → E2 := extChartAt 𝓘(ℝ, E2) x0 ∘ γ with hzdef
  set z' : ℝ → E2 := derivWithin z (Icc 0 1) with hz'def
  have hzz : ∀ τ ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (z' τ) (Icc 0 1) τ :=
    fun τ hτ => (hzd τ hτ).hasDerivWithinAt
  have hzt : ∀ τ ∈ Icc (0:ℝ) 1, z τ ∈ (extChartAt 𝓘(ℝ, E2) x0).target := by
    intro τ hτ
    apply (extChartAt 𝓘(ℝ, E2) x0).map_source
    rw [extChartAt_source]
    exact (hin τ hτ).2
  have hback : ∀ τ ∈ Icc (0:ℝ) 1, (extChartAt 𝓘(ℝ, E2) x0).symm (z τ) = γ τ := by
    intro τ hτ
    apply (extChartAt 𝓘(ℝ, E2) x0).left_inv
    rw [extChartAt_source]
    exact (hin τ hτ).2
  have hlen2 : ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (√(chG x0 (z t) (z' t) (z' t))) <
      ENNReal.ofReal l := by
    rw [← chart_length hzz hzt]
    refine lt_of_eq_of_lt ?_ hlen
    exact pathELength_congr (fun τ hτ => hback τ hτ)
  have hN0 : ContinuousOn (fun t => √(chG x0 (z t) (z' t) (z' t))) (Icc (0:ℝ) 1) := by
    apply ContinuousOn.sqrt
    have h5 : ContinuousOn (fun t => chG x0 (z t)) (Icc (0:ℝ) 1) :=
      (chG_smooth x0).continuousOn.comp hz.continuousOn hzt
    exact (h5.clm_apply hzc).clm_apply hzc
  set N0 : ℝ → ℝ := fun t => √(chG x0 (z t) (z' t) (z' t)) with hN0def
  set NE : ℝ → ℝ := fun t => N0 (projIcc (0:ℝ) 1 zero_le_one t) with hNEdef
  have hNEc : Continuous NE :=
    hN0.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc (0:ℝ) 1 zero_le_one t).2)
  have hNEe : ∀ t ∈ Icc (0:ℝ) 1, NE t = N0 t := by
    intro t ht
    simp only [hNEdef]
    rw [projIcc_of_mem zero_le_one ht]
  have hNE0 : ∀ t, 0 ≤ NE t := fun t => Real.sqrt_nonneg _
  have hint : ∫ t in (0:ℝ)..1, NE t < l := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have h6 : ENNReal.ofReal (∫ t in Icc (0:ℝ) 1, NE t) =
        ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (NE t) :=
      ofReal_integral_eq_lintegral_ofReal
        (hNEc.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall hNE0)
    have h7 : ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (NE t) =
        ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (√(chG x0 (z t) (z' t) (z' t))) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only
      rw [hNEe t ht]
    rw [← h7, ← h6] at hlen2
    exact (ENNReal.ofReal_lt_ofReal_iff hl0).1 hlen2
  set I0 : ℝ := ∫ t in (0:ℝ)..1, NE t with hI0
  set N : ℝ → ℝ := fun t => (NE t + (l - I0)) / l with hNdef
  have hNc : Continuous N := (hNEc.add continuous_const).div_const _
  have hNpos : ∀ t, 0 < N t := by
    intro t
    have := hNE0 t
    apply div_pos _ hl0
    linarith
  refine ⟨z, z', fun τ => ∫ t in (0:ℝ)..τ, N t, N, hzz, fun τ hτ => (hin τ hτ).1, ?_, ?_, ?_,
    fun τ _ => hNpos τ, ?_, ?_, ?_⟩
  · intro τ _
    exact (hNc.integral_hasStrictDerivAt 0 τ).hasDerivAt.hasDerivWithinAt
  · simp
  · simp only [hNdef]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (hNEc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    rw [← hI0]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    field_simp
    ring
  · intro τ hτ
    have h8 : l * N τ = N0 τ + (l - I0) := by
      simp only [hNdef]
      rw [hNEe τ hτ]
      field_simp
    have h9 : 0 ≤ chG x0 (z τ) (z' τ) (z' τ) := by
      rw [chG_self]
      positivity
    have h10 : chG x0 (z τ) (z' τ) (z' τ) = N0 τ ^ 2 := by
      simp only [hN0def]
      rw [Real.sq_sqrt h9]
    rw [h8, h10]
    have h11 : 0 ≤ N0 τ := Real.sqrt_nonneg _
    apply pow_le_pow_left₀ h11
    linarith
  · simp only [hzdef, Function.comp]
    rw [hγ0]
  · simp only [hzdef, Function.comp]
    rw [hγ1]

end

end MO

end PartR9d

section PartR9

open Set Filter Topology Manifold Bundle MeasureTheory Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MO

section

variable {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]
  [IsRiemannianManifold 𝓘(ℝ, E2) S]

theorem exists_rchart [IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2
      (fun p : S => TangentSpace 𝓘(ℝ, E2) p)] (x0 : S) :
    RChart x0 (extChartAt 𝓘(ℝ, E2) x0) (extChartAt 𝓘(ℝ, E2) x0).symm
      (extChartAt 𝓘(ℝ, E2) x0).target (chG x0) where
  isOpen := isOpen_extChartAt_target x0
  mem := mem_extChartAt_target x0
  smooth := chG_smooth x0
  symm := fun x _ v w => chG_symm x0 x v w
  pos := fun x hx v hv => chG_pos hx hv
  cont_φ := continuousAt_extChartAt x0
  right := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x0] with p hp
    exact (extChartAt 𝓘(ℝ, E2) x0).left_inv hp
  left := fun x hx => (extChartAt 𝓘(ℝ, E2) x0).right_inv hx
  cont_ψ := continuousOn_extChartAt_symm x0
  upper := chart_upper x0
  lower := chart_lower x0

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem near_between (x y : S) {t η : ℝ} (ht : t ∈ Icc 0 (dist x y)) (hη : 0 < η) :
    ∃ m, dist x m = t ∧ dist m y < dist x y - t + η := by
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_path (p := x) (q := y) (l := dist x y + η) (by linarith)
  have hc : ContinuousOn (fun τ => dist x (γ τ)) (Icc (0:ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have h2 := intermediate_value_Icc (zero_le_one' ℝ) hc
  have h3 : t ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [h0, h1, dist_self]
    exact ht
  obtain ⟨τ, hτ, hτ2⟩ := h2 h3
  simp only at hτ2
  refine ⟨γ τ, hτ2, ?_⟩
  have h4 := path_dist hγ le_rfl hτ.1 hτ.2
  have h5 := path_dist hγ hτ.1 hτ.2 le_rfl
  have h6 := add_le_add h4 h5
  rw [pathELength_add hτ.1 hτ.2, h0, h1, hτ2, ← ENNReal.ofReal_add ht.1 dist_nonneg] at h6
  have h7 := h6.trans_lt hlen
  have h8 : 0 < dist x y + η := by
    have := dist_nonneg (x := x) (y := y)
    linarith
  rw [ENNReal.ofReal_lt_ofReal_iff h8] at h7
  linarith

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem exact_between [CompactSpace S] (x y : S) (t : ℝ) (ht : t ∈ Icc 0 (dist x y)) :
    ∃ m, dist x m = t ∧ dist m y = dist x y - t := by
  have hK : IsCompact {m : S | dist x m = t} :=
    (isClosed_eq (continuous_const.dist continuous_id) continuous_const).isCompact
  obtain ⟨m1, hm1, _⟩ := near_between x y ht zero_lt_one
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨m1, hm1⟩
    (f := fun m => dist m y) (continuous_id.dist continuous_const).continuousOn
  have hm' : dist x m = t := hm
  refine ⟨m, hm', le_antisymm ?_ ?_⟩
  · apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m2, hm2, h2⟩ := near_between x y ht hη
    have h3 : dist m y ≤ dist m2 y := hmin hm2
    linarith
  · have := dist_triangle x m y
    linarith

end

theorem LPolar.mono {S : Type} [MetricSpace S] {r r' : ℝ} {p : S} {Φ : E2 → S}
    (h : LPolar r p Φ) (hr : r' ≤ r) : LPolar r' p Φ where
  zero := h.zero
  line := fun u hu s t hs ht => h.line u hu s t (hs.trans hr) (ht.trans hr)
  cont := h.cont.mono (closedBall_subset_closedBall hr)
  inj := h.inj.mono (closedBall_subset_closedBall hr)
  surj := fun y hy => h.surj y (hy.trans hr)
  geod := fun a b c ha ha0 hb0 hb hc hp =>
    h.geod a b c (by linarith) ha0 hb0 (hb.trans hr) hc hp

theorem uniform_lpolar {S : Type} [MetricSpace S] [CompactSpace S]
    (h : ∀ x0 : S, ∃ r > 0, ∀ p, dist x0 p < r → ∃ Φ : E2 → S, LPolar r p Φ) :
    ∃ r > 0, ∀ p : S, ∃ Φ : E2 → S, LPolar r p Φ := by
  choose r hr hp using h
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : S => ball x (r x))
    (fun x _ => ball_mem_nhds x (hr x))
  have h1 : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ x ∈ t, ρ ≤ r x := by
    rw [Finset.eventually_all]
    intro x _
    filter_upwards [Ioo_mem_nhdsGT (hr x)] with ρ hρ using hρ.2.le
  obtain ⟨ρ, hρ, hρ0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ0, fun p => ?_⟩
  have h2 := ht (mem_univ p)
  simp only [mem_iUnion, mem_ball] at h2
  obtain ⟨x, hx, hpx⟩ := h2
  rw [dist_comm] at hpx
  obtain ⟨Φ, hΦ⟩ := hp x p hpx
  exact ⟨Φ, hΦ.mono (hρ x hx)⟩

theorem geo_of_riemannian {S : Type} [MetricSpace S] [CompactSpace S] [ChartedSpace E2 S]
    [IsManifold 𝓘(ℝ, E2) ∞ S] [RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun p : S => TangentSpace 𝓘(ℝ, E2) p)]
    [IsRiemannianManifold 𝓘(ℝ, E2) S] {ε : ℝ} (hε : 0 < ε)
    (hinj : ∀ γ : ℝ → S, (∀ t : ℝ, ∃ U ∈ 𝓝 t, Isometry (U.domRestrict γ)) →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε → dist (γ 0) (γ ρ) = ρ) : Geo S ε := by
  have h1 : ∀ x0 : S, ∃ r > 0, ∀ p, dist x0 p < r → ∃ Φ : E2 → S, LPolar r p Φ := by
    intro x0
    obtain ⟨K, g, g', lam, C1, C2, ρ, δ, r0, h⟩ := (exists_rchart x0).exists_locGeo
    exact h.lpolar
  obtain ⟨r, hr, hloc⟩ := uniform_lpolar h1
  exact geo_of_local hr hloc exact_between hε hinj

end MO

end PartR9

section PartF1

open Set Metric Topology Filter MeasureTheory
open scoped NNReal

namespace MO

theorem final_of (hI : ∀ (S : Type) [MetricSpace S] (ε : ℝ), 0 < ε →
      OMA.S_mo_79126.ClosedOrientableSurface S → OMA.S_mo_79126.InjectivityRadiusAtLeast S ε → Geo S ε) :
    type_of% @OMA.S_mo_79126.main := by
  intro D ε hD hε L
  let s : ℝ := ε / (500 * (L + 1))
  have hL : (0:ℝ) ≤ L := L.2
  have hs : 0 < s := by positivity
  have hs1 : 500 * s ≤ ε := by
    have : 500 * s = ε / (L + 1) := by simp only [s]; field_simp
    rw [this]; exact div_le_self hε.le (by linarith)
  have hs2 : (L + 1) * (20 * s) < ε := by
    have : (L + 1) * (20 * s) = ε * (20 / 500) := by simp only [s]; field_simp
    rw [this]; nlinarith
  obtain ⟨N, hN⟩ := exists_net D s hD hs
  let P : ∀ (S : Type) [MetricSpace S], Prop := fun S _ => OMA.S_mo_79126.BoundedSurface S D ε
  have hgeo : ∀ (S : Type) [MetricSpace S], P S → Geo S ε := fun S _ hS => hI S ε hε hS.1 hS.2.2.2
  have hcpt : ∀ (S : Type) [MetricSpace S], P S → CompactSpace S := fun S _ hS => hS.1.1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ:ℝ) = 20 * s := ⟨Real.toNNReal (20 * s), Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨B, hB⟩ := assembly P L ε δ (by push_cast; rw [hδ]; exact hs2)
    (by push_cast; rw [hδ]; linarith)
    (Nat.card (Fin N × (Fin N × Fin N → SignType) → Prop × (Fin N × Fin N → SignType)))
    hcpt
    (fun S _ hS => by
      have := hcpt S hS
      exact (hgeo S hS).geoHom)
    (fun S _ hS => by
      have := hcpt S hS
      have hconn : ConnectedSpace S := hS.1.2.1
      have hne : Nonempty S := hconn.toNonempty
      have hG := hgeo S hS
      let i1 : MeasurableSpace S := borel S
      have i2 : BorelSpace S := ⟨rfl⟩
      obtain ⟨q, hq⟩ := hN S ε (by linarith) hG hS.2.2.1
      rw [hδ]
      exact hG.cells hs hs1 q hq)
  refine ⟨B, ?_⟩
  intro S T _ _ hS hT f hf hg
  obtain ⟨g, hg1, H, hH⟩ := hB S T hS hT f hf hg
  exact ⟨g, hg1, H, hH⟩

end MO

end PartF1

section PartF2

namespace MO

theorem hI_holds (S : Type) [MetricSpace S] (ε : ℝ) (hε : 0 < ε)
    (h : OMA.S_mo_79126.ClosedOrientableSurface S)
    (hinj : OMA.S_mo_79126.InjectivityRadiusAtLeast S ε) : Geo S ε := by
  obtain ⟨hc, _, _, cs, hm, hb, hR, hM⟩ := h
  exact geo_of_riemannian hε hinj

end MO

theorem OMA.solution : type_of% @OMA.S_mo_79126.main :=
  MO.final_of MO.hI_holds

end PartF2
