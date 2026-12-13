import OMAStatements.S_mo_254858
import Mathlib

namespace OMA.Aux254858
section comb
variable {P : Type*} [PartialOrder P]
def Cp (x y : P) : Prop := ∃ z, z ≤ x ∧ z ≤ y
theorem Cp.symm {x y : P} (h : Cp x y) : Cp y x := by
  obtain ⟨z, a, b⟩ := h; exact ⟨z, b, a⟩
theorem Cp.mono {x y x' y' : P} (h : Cp x y) (hx : x ≤ x') (hy : y ≤ y') : Cp x' y' := by
  obtain ⟨z, a, b⟩ := h; exact ⟨z, a.trans hx, b.trans hy⟩
theorem Cp.rfl' (x : P) : Cp x x := ⟨x, le_rfl, le_rfl⟩

def Anti (A : Set P) : Prop := ∀ x ∈ A, ∀ y ∈ A, Cp x y → x = y

/-- a maximal antichain inside a set `F`. -/
theorem exists_max (F : Set P) : ∃ B ⊆ F, Anti B ∧ ∀ x ∈ F, ∃ b ∈ B, Cp b x := by
  obtain ⟨B, hB⟩ := zorn_subset {B : Set P | B ⊆ F ∧ Anti B} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 x (h hx) y hy hxy
    · exact (hc hs).2 x hx y (h hy) hxy)
  refine ⟨B, hB.prop.1, hB.prop.2, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert x B ⊆ F ∧ Anti (insert x B) := by
    refine ⟨Set.insert_subset hx hB.prop.1, ?_⟩
    rintro u (rfl | hu) v (rfl | hv) huv
    · rfl
    · exact absurd huv.symm (hcon v hv)
    · exact absurd huv (hcon u hu)
    · exact hB.prop.2 u hu v hv huv
  have : x ∈ B := hB.le_of_ge hins (Set.subset_insert x B) (Set.mem_insert x B)
  exact hcon x this (Cp.rfl' x)

theorem children {K : Type*} (e : K ≃ ℝ) (g : P → ℝ) (hg : Function.Injective g)
    (Z : Set P) (hZ : Anti Z) (a : P)
    (Y : ℝ → P) (hYa : ∀ r, Y r ≤ a) (hY : ∀ r r', Cp (Y r) (Y r') → r = r') :
    ∃ f : K → P, (∀ k, f k ≤ a) ∧ (∀ k k', Cp (f k) (f k') → k = k') ∧
      (∀ x ≤ a, ∃ k, Cp (f k) x) ∧ (∀ z ∈ Z, Cp z a → ∃ k, f k ≤ z) := by
  classical
  let F : Set P := {b | b ≤ a ∧ (∀ z ∈ Z, Cp b z → b ≤ z) ∧ ∀ r, Cp b (Y r) → b ≤ Y r}
  have ref : ∀ (W : Set P), Anti W → ∀ x : P, ∃ b ≤ x, ∀ z ∈ W, Cp b z → b ≤ z := by
    intro W hW x
    by_cases h : ∃ z ∈ W, Cp x z
    · obtain ⟨z, hz, w, hwx, hwz⟩ := h
      refine ⟨w, hwx, fun z' hz' hc => ?_⟩
      have : z = z' := hW z hz z' hz' (hc.mono hwz le_rfl)
      exact this ▸ hwz
    · push Not at h
      exact ⟨x, le_rfl, fun z hz hc => absurd hc (h z hz)⟩
  have hF : ∀ x ≤ a, ∃ b ∈ F, b ≤ x := by
    intro x hx
    obtain ⟨b, hb, hbz⟩ := ref Z hZ x
    obtain ⟨b', hb', hbz'⟩ := ref (Set.range Y) (by
      rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
      rw [hY r r' h]) b
    refine ⟨b', ⟨hb'.trans (hb.trans hx), fun z hz hc => hb'.trans (hbz z hz (hc.mono hb' le_rfl)),
      fun r hc => hbz' _ ⟨r, rfl⟩ hc⟩, hb'.trans hb⟩
  obtain ⟨B, hBF, hBA, hBm⟩ := exists_max F
  have hmax : ∀ x ≤ a, ∃ b ∈ B, Cp b x := by
    intro x hx
    obtain ⟨b, hb, hbx⟩ := hF x hx
    obtain ⟨c, hc, hcb⟩ := hBm b hb
    exact ⟨c, hc, hcb.mono le_rfl hbx⟩
  have hin : ∀ r, ∃ b ∈ B, b ≤ Y r := by
    intro r
    obtain ⟨b, hb, hbr⟩ := hmax (Y r) (hYa r)
    exact ⟨b, hb, (hBF hb).2.2 r hbr⟩
  choose i hiB hiY using hin
  have hi : Function.Injective (fun r => (⟨i r, hiB r⟩ : B)) := by
    intro r r' h
    have h' : i r = i r' := congrArg Subtype.val h
    exact hY r r' ⟨i r, hiY r, h' ▸ hiY r'⟩
  obtain ⟨q, hq⟩ := Function.Embedding.schroeder_bernstein hi
    (hg.comp Subtype.val_injective : Function.Injective (fun b : B => g b.1))
  let E : K ≃ B := e.trans (Equiv.ofBijective q hq)
  refine ⟨fun k => (E k).1, fun k => (hBF (E k).2).1, ?_, ?_, ?_⟩
  · intro k k' h
    exact E.injective (Subtype.ext (hBA _ (E k).2 _ (E k').2 h))
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := hmax x hx
    exact ⟨E.symm ⟨b, hb⟩, by simpa using hbx⟩
  · rintro z hz ⟨w, hwz, hwa⟩
    obtain ⟨b, hb, hbw⟩ := hmax w hwa
    refine ⟨E.symm ⟨b, hb⟩, ?_⟩
    simpa using (hBF hb).2.1 z hz (hbw.mono le_rfl hwz)

theorem tree {K : Type*} (e : K ≃ ℝ) (g : P → ℝ) (hg : Function.Injective g)
    (top : P) (htop : ∀ x, x ≤ top) (U : ℕ → ℝ → P → Prop)
    (hU : ∀ n r r' y y', U n r y → U n r' y' → Cp y y' → r = r')
    (hex : ∀ x, ∃ n, ∀ r, ∃ y ≤ x, U n r y) :
    ∃ R : List K → P, (∀ s t, R t ≤ R s ↔ s <+: t) ∧ ∀ x, ∃ s, R s ≤ x := by
  choose n hn using hex
  choose y hyx hyU using hn
  let Z : ℕ → Set P := fun m => {z | ∃ x, n x = m ∧ z = y x (g x)}
  have hZ : ∀ m, Anti (Z m) := by
    rintro m _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    have h1 := hyU x (g x)
    have h2 := hyU x' (g x')
    rw [hx] at h1
    rw [hx'] at h2
    have := hg (hU m _ _ _ _ h1 h2 h)
    rw [this]
  have hch := fun (m : ℕ) (a : P) => children e g hg (Z m) (hZ m) a (y a) (hyx a)
    (fun r r' h => hU _ _ _ _ _ (hyU a r) (hyU a r') h)
  choose f hfa hfi hfm hfz using hch
  let R : List K → P := fun s => s.rec top (fun k s a => f s.length a k)
  have hRc : ∀ k s, R (k :: s) = f s.length (R s) k := fun k s => rfl
  have mono : ∀ l s, R (l ++ s) ≤ R s := by
    intro l s
    induction l with
    | nil => exact le_rfl
    | cons k l ih => rw [List.cons_append, hRc]; exact (hfa _ _ _).trans ih
  have comp : ∀ s t, Cp (R s) (R t) → s <:+ t ∨ t <:+ s := by
    intro s
    induction s with
    | nil => intro t _; exact Or.inl (List.nil_suffix)
    | cons k s ih =>
      intro t h
      rcases ih t (h.mono (hfa _ _ _) le_rfl) with ⟨l, rfl⟩ | h'
      · rcases List.eq_nil_or_concat l with rfl | ⟨l', k', rfl⟩
        · right; simp
        · left
          have e1 : l' ++ [k'] ++ s = l' ++ k' :: s := by simp
          rw [List.concat_eq_append, e1] at h ⊢
          have h3 : Cp (R (k :: s)) (R (k' :: s)) := h.mono le_rfl (mono l' (k' :: s))
          have := hfi _ _ _ _ h3
          rw [this]
          exact List.suffix_append _ _
      · right; exact h'.trans (List.suffix_cons k s)
  have strict : ∀ k s, ¬ R s ≤ R (k :: s) := by
    intro k s h
    have hk : ∃ k', k' ≠ k := by
      refine ⟨e.symm (e k + 1), fun hh => ?_⟩
      have := congrArg e hh
      simp at this
    obtain ⟨k', hk'⟩ := hk
    exact hk' (hfi _ _ _ _ ⟨R (k' :: s), le_rfl, (hfa _ _ _).trans h⟩)
  have lev : ∀ m x, ∃ s : List K, s.length = m ∧ Cp (R s) x := by
    intro m
    induction m with
    | zero => intro x; exact ⟨[], rfl, x, htop x, le_rfl⟩
    | succ m ih =>
      intro x
      obtain ⟨s, hs, w, hw, hwx⟩ := ih x
      obtain ⟨k, hk⟩ := hfm s.length (R s) w hw
      exact ⟨k :: s, by simp [hs], hk.mono le_rfl hwx⟩
  refine ⟨fun s => R s.reverse, fun s t => ?_, fun x => ?_⟩
  · show R t.reverse ≤ R s.reverse ↔ _
    rw [← List.reverse_suffix]
    constructor
    · intro h
      rcases comp s.reverse t.reverse ⟨_, h, le_rfl⟩ with h' | ⟨l, hl⟩
      · exact h'
      · rcases List.eq_nil_or_concat l with rfl | ⟨l', k', rfl⟩
        · rw [← hl]; simp
        · exfalso
          rw [← hl, List.concat_eq_append, List.append_assoc] at h
          exact strict _ _ (h.trans (mono l' ([k'] ++ t.reverse)))
    · rintro ⟨l, hl⟩
      rw [← hl]
      exact mono _ _
  · obtain ⟨s, hs, hc⟩ := lev (n x) (y x (g x))
    obtain ⟨k, hk⟩ := hfz s.length (R s) _ ⟨x, hs.symm, rfl⟩ hc.symm
    exact ⟨(k :: s).reverse, by show R (k :: s).reverse.reverse ≤ x; rw [List.reverse_reverse]; exact hk.trans (hyx _ _)⟩
end comb

theorem graph_iff {α : Type*} (s t : List α) :
    ({p : ℕ × α | s[p.1]? = some p.2} ⊆ {p | t[p.1]? = some p.2}) ↔ s <+: t := by
  rw [List.prefix_iff_getElem?]
  constructor
  · intro h i hi
    exact h (show (i, s[i]) ∈ _ from by simp [hi])
  · rintro h ⟨i, a⟩ hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    exact h i hi

theorem ordEquiv : Nonempty ({a : Ordinal.{0} // a < Cardinal.continuum.{0}.ord} ≃ ℝ) := by
  apply Cardinal.lift_mk_eq'.1
  have h := Cardinal.mk_Iio_ordinal.{0} Cardinal.continuum.{0}.ord
  have h2 : Cardinal.mk {a : Ordinal.{0} // a < Cardinal.continuum.{0}.ord} = Cardinal.lift.{1} Cardinal.continuum.{0} := by
    rw [Cardinal.card_ord] at h
    exact h
  rw [h2, Cardinal.mk_real]
  simp
end OMA.Aux254858
namespace OMA.Aux254858
section op
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Inv (R : VonNeumannAlgebra H) (U : Submodule ℂ H) : Prop :=
  ∀ y ∈ R.commutant, ∀ v ∈ U, y v ∈ U

theorem commP {R : VonNeumannAlgebra H} {a y : H →L[ℂ] H} (ha : a ∈ R) (hy : y ∈ R.commutant) (v : H) :
    a (y v) = y (a v) := by
  have := VonNeumannAlgebra.mem_commutant_iff.1 hy a ha
  exact congrArg (fun f : H →L[ℂ] H => f v) this

theorem inv_closure {R : VonNeumannAlgebra H} {U : Submodule ℂ H} (h : Inv R U) :
    Inv R U.topologicalClosure := by
  intro y hy v hv
  exact map_mem_closure y.continuous hv (fun w hw => h y hy w hw)

theorem proj_mem {R : VonNeumannAlgebra H} {U : Submodule ℂ H} [U.HasOrthogonalProjection]
    (h : Inv R U) : U.starProjection ∈ R := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection]
  intro y hy v hv
  have hv' : v ∈ U := by simpa using hv
  have := h y hy v hv'
  simpa using this

theorem cfc_memR {R : VonNeumannAlgebra H} {c : H →L[ℂ] H} (hc : c ∈ R) (f : ℝ → ℝ) :
    cfc f c ∈ R := by
  rw [← VonNeumannAlgebra.commutant_commutant R, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  have h : Commute c y := VonNeumannAlgebra.mem_commutant_iff.1 hy c hc
  exact (h.cfc_real f).eq.symm

theorem factor {R : VonNeumannAlgebra H}
    (hR : ∀ a : H →L[ℂ] H, (a ∈ R ∧ a ∈ R.commutant) → ∃ z : ℂ, a = algebraMap ℂ (H →L[ℂ] H) z)
    {S T : H →L[ℂ] H} (hT : T ∈ R) (h : ∀ r ∈ R, S * r * T = 0) (hT0 : T ≠ 0) : S = 0 := by
  let M0 : Submodule ℂ H := Submodule.span ℂ {x | ∃ r ∈ R, ∃ v, x = r (T v)}
  have hi1 : Inv R M0 := by
    intro y hy v hv
    have : M0 ≤ M0.comap (y : H →ₗ[ℂ] H) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, hr, w, rfl⟩
      refine Submodule.subset_span ⟨r, hr, y w, ?_⟩
      rw [commP hT hy, commP hr hy]; rfl
    exact this hv
  have hi2 : Inv R.commutant M0 := by
    intro y hy v hv
    rw [VonNeumannAlgebra.commutant_commutant] at hy
    have : M0 ≤ M0.comap (y : H →ₗ[ℂ] H) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, hr, w, rfl⟩
      exact Submodule.subset_span ⟨y * r, mul_mem hy hr, w, rfl⟩
    exact this hv
  let M := M0.topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure M0).completeSpace_coe
  obtain ⟨z, hz⟩ := hR M.starProjection ⟨proj_mem (inv_closure hi1), proj_mem (inv_closure hi2)⟩
  obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT0 (ContinuousLinearMap.ext hcon)
  have hTv : T v ∈ M := M0.le_topologicalClosure
    (Submodule.subset_span ⟨1, one_mem R, v, rfl⟩)
  have h1 : M.starProjection (T v) = T v := Submodule.starProjection_eq_self_iff.2 hTv
  rw [hz] at h1
  have hz1 : z = 1 := by
    have h2 : z • T v = (1 : ℂ) • T v := by
      simpa [Algebra.algebraMap_eq_smul_one] using h1
    exact smul_left_injective ℂ hv h2
  have hall : ∀ x, x ∈ M := by
    intro x
    rw [← Submodule.starProjection_eq_self_iff, hz, hz1]; simp
  have hk : M ≤ LinearMap.ker (S : H →ₗ[ℂ] H) := by
    refine Submodule.topologicalClosure_minimal _ ?_ S.isClosed_ker
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, w, rfl⟩
    exact congrArg (fun f : H →L[ℂ] H => f w) (h r hr)
  ext x
  exact hk (hall x)

theorem sym {a : H →L[ℂ] H} (h : IsSelfAdjoint a) (x y : H) :
    inner ℂ (a x) y = inner ℂ x (a y) := h.isSymmetric x y

theorem cm (c : H →L[ℂ] H) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cfc f c * cfc g c = cfc (fun t => f t * g t) c :=
  (cfc_mul f g c hf.continuousOn hg.continuousOn).symm

theorem cmul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => f t * g t := hf.mul hg

theorem contI {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => (√(max (f t) ε))⁻¹ :=
  Continuous.inv₀ (by fun_prop) (fun t => (Real.sqrt_pos.2 (lt_max_of_lt_right hε)).ne')

theorem contD {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => (max (f t) ε)⁻¹ :=
  Continuous.inv₀ (by fun_prop) (fun t => (lt_max_of_lt_right hε).ne')

theorem sqI {m : ℝ} (hm : 0 < m) : (√m)⁻¹ * (√m)⁻¹ = m⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hm.le]

theorem ne_phi {c : H →L[ℂ] H} (hc : IsSelfAdjoint c) {ε : ℝ} {u : H}
    (hu : ε * ‖u‖ ^ 2 < (inner ℂ (c u) u).re) : cfc (fun t : ℝ => max (t - ε) 0) c ≠ 0 := by
  intro h0
  have h1 : cfc (fun t : ℝ => ε - t + max (t - ε) 0) c = algebraMap ℝ (H →L[ℂ] H) ε - c := by
    rw [cfc_add (a := c) (fun t : ℝ => ε - t) (fun t => max (t - ε) 0) (by fun_prop) (by fun_prop), h0,
      cfc_sub (a := c) (fun _ : ℝ => ε) (fun t => t) (by fun_prop) (by fun_prop), cfc_const ε c, cfc_id' ℝ c, add_zero]
  have h2 : 0 ≤ cfc (fun t : ℝ => ε - t + max (t - ε) 0) c :=
    cfc_nonneg fun t _ => by linarith [le_max_left (t - ε) 0]
  rw [h1, ContinuousLinearMap.nonneg_iff_isPositive] at h2
  have h3 := h2.re_inner_nonneg_left u
  have h4 : (algebraMap ℝ (H →L[ℂ] H) ε - c) u = (ε : ℂ) • u - c u := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h4, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K] at h3
  simp [← Complex.ofReal_pow] at h3
  linarith

theorem ne_psi {c : H →L[ℂ] H} (hc : IsSelfAdjoint c) {ε : ℝ} {u : H}
    (hu : (inner ℂ (c u) u).re < - (ε * ‖u‖ ^ 2)) : cfc (fun t : ℝ => max (-t - ε) 0) c ≠ 0 := by
  have h := ne_phi hc.neg (ε := ε) (u := u) (by simp; linarith)
  rwa [← cfc_comp_neg (fun t : ℝ => max (t - ε) 0) c] at h

theorem neutral {R : VonNeumannAlgebra H}
    (hR : ∀ a : H →L[ℂ] H, (a ∈ R ∧ a ∈ R.commutant) → ∃ z : ℂ, a = algebraMap ℂ (H →L[ℂ] H) z)
    {c p : H →L[ℂ] H} (hcR : c ∈ R) (hc : IsSelfAdjoint c) (hpc : p * c = c) {ε : ℝ} (hε : 0 < ε)
    {u v : H} (hu : ε * ‖u‖ ^ 2 < (inner ℂ (c u) u).re)
    (hv : (inner ℂ (c v) v).re < - (ε * ‖v‖ ^ 2)) :
    ∃ Y : Submodule ℂ H, Inv R Y ∧ IsClosed (Y : Set H) ∧ Y ≠ ⊥ ∧
      (∀ y ∈ Y, inner ℂ (c y) y = 0) ∧ ∀ y ∈ Y, p y = y := by
  have cid : cfc (fun t : ℝ => t) c = c := cfc_id' ℝ c
  have cA : Continuous fun t : ℝ => (√(max (-t) ε))⁻¹ := contI hε continuous_neg
  have cB : Continuous fun t : ℝ => (√(max t ε))⁻¹ := contI hε continuous_id'
  have cφ : Continuous fun t : ℝ => max (t - ε) 0 := by fun_prop
  have cψ : Continuous fun t : ℝ => max (-t - ε) 0 := by fun_prop
  obtain ⟨A, hA⟩ : ∃ A, A = cfc (fun t : ℝ => (√(max (-t) ε))⁻¹) c := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = cfc (fun t : ℝ => (√(max t ε))⁻¹) c := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ B, B = cfc (fun t : ℝ => max (t - ε) 0) c := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ B, B = cfc (fun t : ℝ => max (-t - ε) 0) c := ⟨_, rfl⟩
  have sA : IsSelfAdjoint A := hA ▸ IsSelfAdjoint.cfc
  have sB : IsSelfAdjoint B := hB ▸ IsSelfAdjoint.cfc
  have sφ : IsSelfAdjoint φ := hφ ▸ IsSelfAdjoint.cfc
  have sψ : IsSelfAdjoint ψ := hψ ▸ IsSelfAdjoint.cfc
  have mA : A ∈ R := hA ▸ cfc_memR hcR _
  have mB : B ∈ R := hB ▸ cfc_memR hcR _
  have mφ : φ ∈ R := hφ ▸ cfc_memR hcR _
  have mψ : ψ ∈ R := hψ ▸ cfc_memR hcR _
  have nφ : φ ≠ 0 := hφ ▸ ne_phi hc hu
  have nψ : ψ ≠ 0 := hψ ▸ ne_psi hc hv
  have i1 : A * (c * (A * ψ)) = -ψ := by
    have : A * (cfc (fun t : ℝ => t) c * (A * ψ)) = -ψ := by
      rw [hA, hψ, cm c cA cψ, cm c continuous_id' (cmul cA cψ), cm c cA (cmul continuous_id' (cmul cA cψ)), ← cfc_neg]
      refine cfc_congr fun t _ => ?_
      have hm : 0 < max (-t) ε := lt_max_of_lt_right hε
      have := sqI hm
      rcases le_total (-t) ε with h | h
      · simp [max_eq_right (show -t - ε ≤ 0 by linarith)]
      · rw [max_eq_left h] at this ⊢
        have ht : t ≠ 0 := by linarith
        calc _ = t * ((√(-t))⁻¹ * (√(-t))⁻¹) * max (-t - ε) 0 := by ring
          _ = _ := by rw [this]; field_simp
    rwa [cid] at this
  have i2 : B * (c * (B * φ)) = φ := by
    have : B * (cfc (fun t : ℝ => t) c * (B * φ)) = φ := by
      rw [hB, hφ, cm c cB cφ, cm c continuous_id' (cmul cB cφ), cm c cB (cmul continuous_id' (cmul cB cφ))]
      refine cfc_congr fun t _ => ?_
      have hm : 0 < max t ε := lt_max_of_lt_right hε
      have := sqI hm
      rcases le_total t ε with h | h
      · simp [max_eq_right (show t - ε ≤ 0 by linarith)]
      · rw [max_eq_left h] at this ⊢
        have ht : t ≠ 0 := by linarith
        calc _ = t * ((√t)⁻¹ * (√t)⁻¹) * max (t - ε) 0 := by ring
          _ = _ := by rw [this]; field_simp
    rwa [cid] at this
  have i3 : φ * (B * (c * (A * ψ))) = 0 := by
    have : φ * (B * (cfc (fun t : ℝ => t) c * (A * ψ))) = 0 := by
      rw [hA, hB, hφ, hψ, cm c cA cψ, cm c continuous_id' (cmul cA cψ),
        cm c cB (cmul continuous_id' (cmul cA cψ)), cm c cφ (cmul cB (cmul continuous_id' (cmul cA cψ))),
        ← cfc_zero ℝ c]
      refine cfc_congr fun t _ => ?_
      rcases le_total t 0 with h | h
      · simp [max_eq_right (show t - ε ≤ 0 by linarith)]
      · simp [max_eq_right (show -t - ε ≤ 0 by linarith)]
    rwa [cid] at this
  have pψ : p * ψ = ψ := by
    have h : c * cfc (fun t : ℝ => -(max (-t - ε) 0 * (max (-t) ε)⁻¹)) c = ψ := by
      have : cfc (fun t : ℝ => t) c * cfc (fun t : ℝ => -(max (-t - ε) 0 * (max (-t) ε)⁻¹)) c = ψ := by
        rw [hψ, cm c continuous_id' (show Continuous fun t : ℝ => -(max (-t - ε) 0 * (max (-t) ε)⁻¹) from Continuous.neg (cmul cψ (contD hε continuous_neg)))]
        refine cfc_congr fun t _ => ?_
        rcases le_total (-t) ε with h | h
        · simp [max_eq_right (show -t - ε ≤ 0 by linarith)]
        · have ht : t ≠ 0 := by linarith
          simp only [max_eq_left h]; field_simp
      rwa [cid] at this
    rw [← h, ← mul_assoc, hpc]
  have pφ : p * φ = φ := by
    have h : c * cfc (fun t : ℝ => (max (t - ε) 0 * (max t ε)⁻¹)) c = φ := by
      have : cfc (fun t : ℝ => t) c * cfc (fun t : ℝ => (max (t - ε) 0 * (max t ε)⁻¹)) c = φ := by
        rw [hφ, cm c continuous_id' (cmul cφ (contD hε continuous_id'))]
        refine cfc_congr fun t _ => ?_
        rcases le_total t ε with h | h
        · simp [max_eq_right (show t - ε ≤ 0 by linarith)]
        · have ht : t ≠ 0 := by linarith
          simp only [max_eq_left h]; field_simp
      rwa [cid] at this
    rw [← h, ← mul_assoc, hpc]
  have Aψ : A * ψ = ψ * A := by rw [hA, hψ]; exact (cfc_commute_cfc _ _ c).eq
  have Bφ : B * φ = φ * B := by rw [hB, hφ]; exact (cfc_commute_cfc _ _ c).eq
  obtain ⟨r, hr, hw0⟩ : ∃ r ∈ R, φ * r * ψ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact nφ (factor hR mψ hcon nψ)
  obtain ⟨w, hw⟩ : ∃ w, w = φ * r * ψ := ⟨_, rfl⟩
  rw [← hw] at hw0
  have mw : w ∈ R := hw ▸ mul_mem (mul_mem mφ hr) mψ
  obtain ⟨s, hs⟩ : ∃ s, s = star w * w := ⟨_, rfl⟩
  have ss : IsSelfAdjoint s := hs ▸ IsSelfAdjoint.star_mul_self w
  have ms : s ∈ R := hs ▸ mul_mem (star_mem mw) mw
  have s0 : 0 ≤ s := hs ▸ star_mul_self_nonneg w
  have sn : s ≠ 0 := by rw [hs]; exact (CStarRing.star_mul_self_eq_zero_iff w).not.2 hw0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖s‖ / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := norm_pos_iff.2 sn; linarith
  have sid : cfc (fun t : ℝ => t) s = s := cfc_id' ℝ s
  have cm' : Continuous fun t : ℝ => (max t δ)⁻¹ := contD hδ0 continuous_id'
  have cg : Continuous fun t : ℝ => (√(max t δ))⁻¹ := contI hδ0 continuous_id'
  obtain ⟨m, hm⟩ : ∃ m, m = cfc (fun t : ℝ => (max t δ)⁻¹) s := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ m, m = cfc (fun t : ℝ => (√(max t δ))⁻¹) s := ⟨_, rfl⟩
  have sg : IsSelfAdjoint g := hg ▸ IsSelfAdjoint.cfc
  have mm : m ∈ R := hm ▸ cfc_memR ms _
  have mg : g ∈ R := hg ▸ cfc_memR ms _
  have gsg : g * (s * g) = s * m := by
    have : g * (cfc (fun t : ℝ => t) s * g) = cfc (fun t : ℝ => t) s * m := by
      rw [hg, hm, cm s continuous_id' cg, cm s cg (cmul continuous_id' cg), cm s continuous_id' cm']
      refine cfc_congr fun t _ => ?_
      have := sqI (lt_max_of_lt_right hδ0 : 0 < max t δ)
      calc _ = t * ((√(max t δ))⁻¹ * (√(max t δ))⁻¹) := by ring
        _ = _ := by rw [this]
    rwa [sid] at this
  obtain ⟨h2, hh2⟩ : ∃ m, m = cfc (fun t : ℝ => max (t - δ) 0) s := ⟨_, rfl⟩
  have c2 : Continuous fun t : ℝ => max (t - δ) 0 := by fun_prop
  have hfix : s * (m * h2) = h2 := by
    have : cfc (fun t : ℝ => t) s * (m * h2) = h2 := by
      rw [hm, hh2, cm s cm' c2, cm s continuous_id' (cmul cm' c2)]
      refine cfc_congr fun t _ => ?_
      rcases le_total t δ with h | h
      · simp [max_eq_right (show t - δ ≤ 0 by linarith)]
      · have ht : t ≠ 0 := by linarith
        simp only [max_eq_left h]; field_simp
    rwa [sid] at this
  have h20 : h2 ≠ 0 := by
    intro h0
    have e : s = cfc (fun t : ℝ => min t δ) s := by
      have : cfc (fun t : ℝ => t) s = cfc (fun t : ℝ => min t δ + max (t - δ) 0) s := by
        refine cfc_congr fun t _ => ?_
        rcases le_total t δ with h | h
        · simp [h]
        · simp [h]
      rw [cfc_add (a := s) (fun t : ℝ => min t δ) (fun t => max (t - δ) 0) (by fun_prop) (by fun_prop),
        ← hh2, h0, add_zero, sid] at this
      exact this
    have : ‖cfc (fun t : ℝ => min t δ) s‖ ≤ δ := by
      refine norm_cfc_le hδ0.le fun t ht => ?_
      have := spectrum_nonneg_of_nonneg s0 ht
      rw [Real.norm_of_nonneg (le_min this hδ0.le)]
      exact min_le_right _ _
    rw [← e] at this
    linarith
  let Z : H →L[ℂ] H := A + B * (w * g)
  have mZ : Z ∈ R := add_mem mA (mul_mem mB (mul_mem mw mg))
  let K : Submodule ℂ H := LinearMap.ker ((s * m - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hK : ∀ v, v ∈ K ↔ s (m v) = v := by
    intro v
    change s (m v) - v = 0 ↔ _
    exact sub_eq_zero
  -- decomposition on K
  have ap : ∀ {f g : H →L[ℂ] H}, f = g → ∀ x, f x = g x := fun h x => by rw [h]
  have dec : ∀ v ∈ K, ∃ v0 x, v = ψ v0 ∧ w (g v) = φ x ∧ ‖w (g v)‖ = ‖v‖ := by
    intro v hv
    rw [hK] at hv
    refine ⟨star r (φ (w (m v))), r (ψ (g v)), ?_, by rw [hw]; rfl, ?_⟩
    · have e : star w = ψ * (star r * φ) := by
        rw [hw, star_mul, star_mul, sψ.star_eq, sφ.star_eq]
      conv_lhs => rw [← hv, hs, e]
      rfl
    · have e1 : g (s (g v)) = v := (ap gsg v).trans hv
      have e2 : inner ℂ (w (g v)) (w (g v)) = inner ℂ v v := by
        have e3 : inner ℂ (s (g v)) (g v) = inner ℂ (w (g v)) (w (g v)) := by
          rw [hs]
          exact ContinuousLinearMap.adjoint_inner_left w (g v) (w (g v))
        rw [← e3, ← sym sg (s (g v)) v]
        exact congrArg (fun x => inner ℂ x v) e1
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e2
      have e4 : ‖w (g v)‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast e2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e4
  have key : ∀ v ∈ K, inner ℂ (c (Z v)) (Z v) = 0 ∧ (Z v = 0 → v = 0) ∧ p (Z v) = Z v := by
    intro v hv
    obtain ⟨v0, x, hv0, hx, hn⟩ := dec v hv
    have hZ : Z v = A v + B (w (g v)) := rfl
    have e11 : inner ℂ (c (A v)) (A v) = - inner ℂ v v := by
      rw [← sym sA (c (A v)) v]
      have := ap i1 v0
      have h' : A (c (A v)) = -v := by rw [hv0]; exact this
      exact (congrArg (fun x => inner ℂ x v) h').trans (inner_neg_left _ _)
    have e22 : inner ℂ (c (B (w (g v)))) (B (w (g v))) = inner ℂ v v := by
      rw [← sym sB (c (B (w (g v)))) (w (g v))]
      have h' : B (c (B (w (g v)))) = w (g v) := by rw [hx]; exact ap i2 x
      refine (congrArg (fun x => inner ℂ x (w (g v))) h').trans ?_
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn]
    have e12 : inner ℂ (c (A v)) (B (w (g v))) = 0 := by
      rw [← sym sB (c (A v)) (w (g v)), hx, ← sym sφ _ x]
      have h' : φ (B (c (A v))) = 0 := by rw [hv0]; exact ap i3 v0
      exact (congrArg (fun y => inner ℂ y x) h').trans (inner_zero_left _)
    have e21 : inner ℂ (c (B (w (g v)))) (A v) = 0 := by
      have := sym hc (B (w (g v))) (A v)
      refine this.trans ?_
      rw [← inner_conj_symm]
      exact (congrArg _ e12).trans (map_zero _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hZ, map_add, inner_add_left, inner_add_right, inner_add_right, e11, e22, e12, e21]; simp
    · intro h0
      have : inner ℂ (c (A v)) (Z v) = - inner ℂ v v := by
        rw [hZ, inner_add_right, e11, e12, add_zero]
      rw [h0, inner_zero_right] at this
      exact inner_self_eq_zero.1 (neg_eq_zero.1 this.symm)
    · rw [hZ, map_add, hx]
      congr 1
      · rw [hv0]
        change p ((A * ψ) v0) = (A * ψ) v0
        rw [Aψ]; exact ap (show p * (ψ * A) = ψ * A by rw [← mul_assoc, pψ]) v0
      · change p ((B * φ) x) = (B * φ) x
        rw [Bφ]; exact ap (show p * (φ * B) = φ * B by rw [← mul_assoc, pφ]) x
  let Y0 : Submodule ℂ H := K.map (Z : H →ₗ[ℂ] H)
  have hY0 : Inv R Y0 := by
    rintro y hy _ ⟨v, hv, rfl⟩
    refine ⟨y v, ?_, commP mZ hy v⟩
    have hv' := (hK v).1 hv
    refine (hK _).2 ?_
    rw [commP mm hy, commP ms hy, hv']
  refine ⟨Y0.topologicalClosure, inv_closure hY0, Y0.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro hbot
    obtain ⟨x, hx⟩ : ∃ x, h2 x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h20 (ContinuousLinearMap.ext hcon)
    have hxK : h2 x ∈ K := (hK _).2 (ap hfix x)
    have : Z (h2 x) ∈ Y0.topologicalClosure := Y0.le_topologicalClosure ⟨_, hxK, rfl⟩
    rw [hbot] at this
    exact hx ((key _ hxK).2.1 ((Submodule.mem_bot ℂ).1 this))
  · intro y hy
    have hcl : IsClosed {y : H | inner ℂ (c y) y = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hcl hy
    rintro _ ⟨v, hv, rfl⟩
    exact (key v hv).1
  · intro y hy
    have hcl : IsClosed {y : H | p y = y} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hcl hy
    rintro _ ⟨v, hv, rfl⟩
    exact (key v hv).2.2
end op
end OMA.Aux254858
namespace OMA.Aux254858
open OMA.S_mo_254858
theorem mainProof : type_of% @OMA.S_mo_254858.main := by
  intro H _ _ _ _ _ R hR hmin
  classical
  -- characterisation of the poset
  have mk : ∀ U : Submodule ℂ H, Inv R U → IsClosed (U : Set H) → U ≠ ⊥ →
      ∃ p : H →L[ℂ] H, p ∈ R ∧ IsStarProjection p ∧ p ≠ 0 ∧ p.toLinearMap.range = U := by
    intro U hi hc hb
    have : CompleteSpace U := hc.completeSpace_coe
    refine ⟨U.starProjection, proj_mem hi, isStarProjection_starProjection, ?_, by simp⟩
    intro h0
    apply hb
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [← Submodule.starProjection_eq_self_iff.2 hx, h0]; rfl
  have un : ∀ x : NonzeroProjectionRanges R, ∃ p : H →L[ℂ] H, p ∈ R ∧ IsSelfAdjoint p ∧ p * p = p ∧
      p ≠ 0 ∧ (∀ v, v ∈ x.1 ↔ p v = v) := by
    rintro ⟨U, p, hp, hs, h0, rfl⟩
    have hid : p * p = p := hs.isIdempotentElem
    refine ⟨p, hp, hs.isSelfAdjoint, hid, h0, fun v => ⟨?_, fun h => ⟨v, h⟩⟩⟩
    rintro ⟨w, rfl⟩
    exact congrArg (fun f : H →L[ℂ] H => f w) hid
  have nz : ∀ x : NonzeroProjectionRanges R, ∃ v ∈ x.1, v ≠ 0 := by
    intro x
    obtain ⟨p, _, _, hid, h0, hx⟩ := un x
    by_contra hcon
    push Not at hcon
    exact h0 (ContinuousLinearMap.ext fun v =>
      hcon (p v) ((hx _).2 (congrArg (fun f : H →L[ℂ] H => f v) hid)))
  have hcl : ∀ x : NonzeroProjectionRanges R, IsClosed (x.1 : Set H) := by
    intro x
    obtain ⟨p, _, _, _, _, hx⟩ := un x
    have : (x.1 : Set H) = {v | p v = v} := Set.ext fun v => hx v
    rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop)
  let top : NonzeroProjectionRanges R := ⟨⊤, mk ⊤ (fun _ _ _ _ => trivial) isClosed_univ top_ne_bot⟩
  -- injection into ℝ
  let d := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  let G : NonzeroProjectionRanges R → (ℕ → ℝ) := fun x k => Metric.infDist (d k) (x.1 : Set H)
  have hG : Function.Injective G := by
    intro x y h
    have hf : (fun v => Metric.infDist v (x.1 : Set H)) = fun v => Metric.infDist v (y.1 : Set H) :=
      hd.equalizer (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _) h
    apply Subtype.ext
    ext v
    have e := congrFun hf v
    have hx := (hcl x).mem_iff_infDist_zero ⟨0, x.1.zero_mem⟩ (x := v)
    have hy := (hcl y).mem_iff_infDist_zero ⟨0, y.1.zero_mem⟩ (x := v)
    exact hx.trans ((by rw [show Metric.infDist v (x.1 : Set H) = Metric.infDist v (y.1 : Set H) from e] : _ ↔ _).trans hy.symm)
  obtain ⟨q⟩ : Nonempty ((ℕ → ℝ) ≃ ℝ) := Cardinal.eq.1 (by simp [Cardinal.mk_real])
  -- the countable family
  let S : Type _ := {a : H →L[ℂ] H // a ∈ R ∧ IsSelfAdjoint a ∧ ‖a‖ ≤ 1}
  let F : S → (ℕ → H) := fun a k => a.1 (d k)
  have : Nonempty (Set.range F) := ⟨⟨_, ⟨0, zero_mem R, IsSelfAdjoint.zero _, by simp⟩, rfl⟩⟩
  have hsd : DenseRange (TopologicalSpace.denseSeq (Set.range F)) := TopologicalSpace.denseRange_denseSeq _
  choose a ha using fun n => (TopologicalSpace.denseSeq (Set.range F) n).2
  have approx : ∀ (T : S) (u v : H) (η : ℝ), 0 < η → ∃ n, ‖(a n).1 u - T.1 u‖ < 3 * η ∧ ‖(a n).1 v - T.1 v‖ < 3 * η := by
    intro T u v η hη
    obtain ⟨k, hk⟩ := hd.exists_dist_lt u hη
    obtain ⟨l, hl⟩ := hd.exists_dist_lt v hη
    have ho : IsOpen {f : Set.range F | dist (f.1 k) (T.1 (d k)) < η ∧ dist (f.1 l) (T.1 (d l)) < η} := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt (((continuous_apply k).comp continuous_subtype_val).dist continuous_const) continuous_const
      · exact isOpen_lt (((continuous_apply l).comp continuous_subtype_val).dist continuous_const) continuous_const
    obtain ⟨n, hn⟩ := hsd.exists_mem_open ho ⟨⟨F T, T, rfl⟩, by
      constructor <;> simp [F, hη]⟩
    have gen : ∀ u k, dist u (d k) < η → dist ((TopologicalSpace.denseSeq (Set.range F) n).1 k) (T.1 (d k)) < η →
        ‖(a n).1 u - T.1 u‖ < 3 * η := by
      intro u k h1 h2
      rw [← ha n, dist_eq_norm] at h2
      rw [dist_eq_norm] at h1
      have b1 : ‖(a n).1 (u - d k)‖ ≤ ‖u - d k‖ := by
        simpa using (a n).1.le_of_opNorm_le (a n).2.2.2 (u - d k)
      have b2 : ‖T.1 (u - d k)‖ ≤ ‖u - d k‖ := by
        simpa using T.1.le_of_opNorm_le T.2.2.2 (u - d k)
      have e : (a n).1 u - T.1 u = (a n).1 (u - d k) + (F (a n) k - T.1 (d k)) - T.1 (u - d k) := by
        simp only [map_sub, F]; abel
      rw [e]
      have t1 := norm_sub_le ((a n).1 (u - d k) + (F (a n) k - T.1 (d k))) (T.1 (u - d k))
      have t2 := norm_add_le ((a n).1 (u - d k)) (F (a n) k - T.1 (d k))
      linarith
    exact ⟨n, gen u k hk hn.1, gen v l hl hn.2⟩
  let α : ℝ → ℝ := fun t => 1 / 2 + Real.arctan t / 10
  have hα : Function.Injective α := by
    intro s t h
    apply Real.arctan_injective
    simp only [α] at h; linarith
  have hα1 : ∀ t, 3 / 10 < α t ∧ α t < 7 / 10 := by
    intro t
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have h3 := Real.pi_lt_four
    simp only [α]
    constructor <;> linarith
  let U : ℕ → ℝ → NonzeroProjectionRanges R → Prop := fun n r Y =>
    ∀ y ∈ Y.1, inner ℂ ((a n).1 y) y = (α r : ℂ) * inner ℂ y y
  obtain ⟨e⟩ := ordEquiv
  obtain ⟨Rf, hRf, hdense⟩ := tree (P := NonzeroProjectionRanges R) (K := ContinuumOrdinal) e (q ∘ G)
    (q.injective.comp hG) top (fun x => (le_top : x.1 ≤ ⊤)) U (by
      rintro n r r' y y' h h' ⟨z, hz, hz'⟩
      obtain ⟨v, hv, hv0⟩ := nz z
      have e1 := (h v (hz hv)).symm.trans (h' v (hz' hv))
      have := mul_right_cancel₀ (inner_self_ne_zero.2 hv0) e1
      exact hα (by exact_mod_cast this)) (by
      intro x
      obtain ⟨z, hzx, hxz⟩ : ∃ z, z ≤ x ∧ ¬ x ≤ z := by
        have := hmin x
        simp only [IsMin] at this
        push Not at this
        exact this
      obtain ⟨p, hp, sp, hid, hp0, hx⟩ := un x
      obtain ⟨T, hT, sT, hTid, hT0, hz⟩ := un z
      have hTn : ‖T‖ ≤ 1 := IsStarProjection.norm_le T ⟨hTid, sT⟩
      obtain ⟨u, huz, hu0⟩ := nz z
      obtain ⟨w, hwx, hwz⟩ : ∃ w ∈ x.1, w ∉ z.1 := by
        by_contra hcon
        push Not at hcon
        exact hxz hcon
      have hTw : T w ∈ z.1 := (hz _).2 (congrArg (fun f : H →L[ℂ] H => f w) hTid)
      let v : H := w - T w
      have hv0 : v ≠ 0 := fun h => hwz (by rw [sub_eq_zero.1 h]; exact hTw)
      have hvx : v ∈ x.1 := x.1.sub_mem hwx (hzx hTw)
      have hTv : T v = 0 := by
        simp only [v, map_sub, (hz _).1 hTw, sub_self]
      have nrm : ∀ u : H, u ≠ 0 → ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 := by
        intro u h
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
      obtain ⟨u', hu'⟩ : ∃ u' : H, u' = ((‖u‖⁻¹ : ℝ) : ℂ) • u := ⟨_, rfl⟩
      obtain ⟨v', hv'⟩ : ∃ u' : H, u' = ((‖v‖⁻¹ : ℝ) : ℂ) • v := ⟨_, rfl⟩
      have nu : ‖u'‖ = 1 := hu' ▸ nrm u hu0
      have nv : ‖v'‖ = 1 := hv' ▸ nrm v hv0
      have ux : u' ∈ x.1 := hu' ▸ x.1.smul_mem _ (hzx huz)
      have vx : v' ∈ x.1 := hv' ▸ x.1.smul_mem _ hvx
      have Tu : T u' = u' := by rw [hu', map_smul, (hz u).1 huz]
      have Tv : T v' = 0 := by rw [hv', map_smul, hTv, smul_zero]
      obtain ⟨n, hn1, hn2⟩ := approx ⟨T, hT, sT, hTn⟩ u' v' (1 / 30) (by norm_num)
      refine ⟨n, fun t => ?_⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (a n).1 - algebraMap ℝ (H →L[ℂ] H) (α t) := ⟨_, rfl⟩
      have sb : IsSelfAdjoint b := hb ▸ (a n).2.2.1.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all (α t)))
      have mb : b ∈ R := by
        rw [hb]
        refine sub_mem (a n).2.1 ?_
        have : algebraMap ℝ (H →L[ℂ] H) (α t) = algebraMap ℂ (H →L[ℂ] H) (α t : ℂ) := by
          ext y; simp [Algebra.algebraMap_eq_smul_one]
        rw [this]
        exact R.toStarSubalgebra.algebraMap_mem _
      have bv : ∀ y, b y = (a n).1 y - (α t : ℂ) • y := by
        intro y; rw [hb]; simp [Algebra.algebraMap_eq_smul_one]
      have hcin : ∀ y ∈ x.1, inner ℂ ((p * (b * p)) y) y = inner ℂ ((a n).1 y) y - (α t : ℂ) * inner ℂ y y := by
        intro y hy
        have hy' := (hx y).1 hy
        have h1 : (p * (b * p)) y = p (b y) := by
          change p (b (p y)) = _
          rw [hy']
        have h2 : inner ℂ (p (b y)) y = inner ℂ (b y) (p y) := sym sp (b y) y
        rw [h1, h2, hy', bv, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have close : ∀ y, ‖y‖ = 1 → ‖(a n).1 y - T y‖ < 3 * (1 / 30) →
          |(inner ℂ ((a n).1 y) y).re - (inner ℂ (T y) y).re| < 1 / 10 := by
        intro y hy h
        rw [← Complex.sub_re, ← inner_sub_left]
        refine (Complex.abs_re_le_norm _).trans_lt ((norm_inner_le_norm _ _).trans_lt ?_)
        rw [hy, mul_one]; linarith
      have inn : ∀ y : H, ‖y‖ = 1 → (inner ℂ y y : ℂ) = 1 := by
        intro y hy; rw [inner_self_eq_norm_sq_to_K, hy]; simp
      have c1 := abs_lt.1 (close u' nu hn1)
      have c2 := abs_lt.1 (close v' nv hn2)
      rw [Tu, inn u' nu] at c1
      rw [Tv, inner_zero_left] at c2
      simp only [Complex.one_re, Complex.zero_re] at c1 c2
      obtain ⟨Y, hY1, hY2, hY3, hY4, hY5⟩ := neutral hR (c := p * (b * p)) (p := p)
        (mul_mem hp (mul_mem mb hp))
        (by
          have : star (p * (b * p)) = p * (b * p) := by
            rw [star_mul, star_mul, sp.star_eq, sb.star_eq, mul_assoc]
          exact this)
        (by rw [← mul_assoc, hid]) (ε := 1 / 10) (by norm_num) (u := u') (v := v')
        (by
          rw [hcin u' ux, inn u' nu, nu, mul_one, Complex.sub_re, Complex.ofReal_re]
          linarith [(hα1 t).2])
        (by
          rw [hcin v' vx, inn v' nv, nv, mul_one, Complex.sub_re, Complex.ofReal_re]
          linarith [(hα1 t).1])
      have hYx : Y ≤ x.1 := fun y hy => (hx y).2 (hY5 y hy)
      refine ⟨⟨Y, mk Y hY1 hY2 hY3⟩, hYx, fun y hy => ?_⟩
      have h := hY4 y hy
      rw [hcin y (hYx hy)] at h
      exact sub_eq_zero.1 h)
  -- assemble
  have hch : ∀ c : CollapsePoset, ∃ s, sequenceGraph (α := ContinuumOrdinal) s = (OrderDual.ofDual c).1 :=
    fun c => (OrderDual.ofDual c).2
  choose ℓ hℓ using hch
  have hle : ∀ c c' : CollapsePoset, Rf (ℓ c) ≤ Rf (ℓ c') ↔ c ≤ c' := by
    intro c c'
    rw [hRf, ← graph_iff]
    change sequenceGraph (ℓ c') ⊆ sequenceGraph (ℓ c) ↔ _
    rw [hℓ, hℓ]
    exact Iff.rfl
  refine ⟨OrderEmbedding.ofMapLEIff (fun c => Rf (ℓ c)) hle, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hdense x
  refine ⟨OrderDual.toDual ⟨sequenceGraph s, s, rfl⟩, le_trans ?_ hs⟩
  change Rf (ℓ _) ≤ Rf s
  rw [hRf, ← graph_iff]
  have := hℓ (OrderDual.toDual ⟨sequenceGraph s, s, rfl⟩)
  exact this.ge
end OMA.Aux254858

theorem OMA.solution : type_of% @OMA.S_mo_254858.main := @OMA.Aux254858.mainProof
