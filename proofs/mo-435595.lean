import OMAStatements.S_mo_435595
import Mathlib
-- Credit: @pankajarm

namespace X132w7PT

open scoped ENNReal

/-- Permutation of the index set acting on `ℓ²`. -/
noncomputable def permLp {ι : Type} (e : Equiv.Perm ι) :
    lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2 :=
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have mem : ∀ (f : lp (fun _ : ι => ℂ) 2) (e : Equiv.Perm ι),
      Memℓp (fun i => f (e i)) 2 := by
    intro f e
    rw [memℓp_gen_iff hp]
    have := (memℓp_gen_iff hp).1 (lp.memℓp f)
    exact (e.summable_iff (f := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)).2 this
  { toFun := fun f => ⟨fun i => f (e.symm i), mem f e.symm⟩
    invFun := fun f => ⟨fun i => f (e i), mem f e⟩
    map_add' := fun f g => by ext i; rfl
    map_smul' := fun c f => by ext i; rfl
    left_inv := fun f => by ext i; simp
    right_inv := fun f => by ext i; simp
    norm_map' := fun f => by
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      exact e.symm.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) }

lemma permLp_apply {ι : Type} (e : Equiv.Perm ι) (f : lp (fun _ : ι => ℂ) 2) (i : ι) :
    permLp e f i = f (e.symm i) := rfl

variable {G : Type} [Group G] (H : Subgroup G) (φ : H → ℤ)

noncomputable def sec (c : G ⧸ H) : G := c.out

lemma memβ (x : G) (c : G ⧸ H) : (sec H (x • c))⁻¹ * (x * sec H c) ∈ H := by
  rw [← QuotientGroup.eq]
  simp only [sec, QuotientGroup.out_eq']
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

noncomputable def β (x : G) (c : G ⧸ H) : ℤ := φ ⟨_, memβ H x c⟩

noncomputable def act (x : G) (p : (G ⧸ H) × ℤ) : (G ⧸ H) × ℤ :=
  (x • p.1, p.2 + β H φ x p.1)

variable (hadd : ∀ a b : H, φ (a * b) = φ a + φ b)
include hadd

lemma φ_one : φ 1 = 0 := by
  have := hadd 1 1; simp at this; linarith

lemma β_one (c : G ⧸ H) : β H φ 1 c = 0 := by
  unfold β
  rw [← φ_one H φ hadd]
  congr 1
  ext; simp

lemma β_mul (x y : G) (c : G ⧸ H) : β H φ (x * y) c = β H φ x (y • c) + β H φ y c := by
  unfold β
  rw [← hadd]
  congr 1
  ext
  simp only [Subgroup.coe_mul, mul_smul]
  group

lemma act_one (p : (G ⧸ H) × ℤ) : act H φ 1 p = p := by
  simp [act, β_one H φ hadd]

lemma act_mul (x y : G) (p : (G ⧸ H) × ℤ) : act H φ (x * y) p = act H φ x (act H φ y p) := by
  simp only [act, β_mul H φ hadd, mul_smul]
  ext <;> simp; ring

noncomputable def actPerm (x : G) : Equiv.Perm ((G ⧸ H) × ℤ) where
  toFun := act H φ x
  invFun := act H φ x⁻¹
  left_inv p := by rw [← act_mul H φ hadd, inv_mul_cancel, act_one H φ hadd]
  right_inv p := by rw [← act_mul H φ hadd, mul_inv_cancel, act_one H φ hadd]

lemma actPerm_symm (x : G) : (actPerm H φ hadd x).symm = actPerm H φ hadd x⁻¹ := by
  ext p <;> rfl


lemma act_symm_apply (x : G) (p : (G ⧸ H) × ℤ) :
    (actPerm H φ hadd x).symm p = act H φ x⁻¹ p := by
  rw [actPerm_symm]; rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma loc (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) (y0 : G) (c : G ⧸ H) :
    ∀ᶠ y in nhds y0, y • c = y0 • c ∧ β H φ y c = β H φ y0 c := by
  set Kset : Set G := Subtype.val '' (φ ⁻¹' {0}) with hK
  have hKo : IsOpen Kset := hHo.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage hcont)
  set f : G → G := fun y => (sec H c)⁻¹ * y0⁻¹ * y * sec H c with hf
  have fc : Continuous f := by fun_prop
  have h1 : f y0 ∈ Kset := ⟨1, by simp [φ_one H φ hadd], by simp [f]⟩
  filter_upwards [(fc.isOpen_preimage _ hKo).mem_nhds h1] with y hy
  obtain ⟨k, hk0, hkf⟩ := hy
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk0
  have hy : y * sec H c = y0 * sec H c * k := by
    rw [hkf]; simp only [f]; group
  have hc : y • c = y0 • c := by
    have e1 : y • c = ((y * sec H c : G) : G ⧸ H) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have e2 : y0 • c = ((y0 * sec H c : G) : G ⧸ H) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [e1, e2, hy, QuotientGroup.eq]
    rw [show (y0 * sec H c * (k : G))⁻¹ * (y0 * sec H c) = (k : G)⁻¹ by group]
    exact H.inv_mem k.2
  refine ⟨hc, ?_⟩
  unfold β
  have : (⟨(sec H (y • c))⁻¹ * (y * sec H c), memβ H y c⟩ : H) =
      ⟨(sec H (y0 • c))⁻¹ * (y0 * sec H c), memβ H y0 c⟩ * k := by
    ext; simp only [Subgroup.coe_mul]; rw [hc, hy]; group
  rw [this, hadd, hk0, add_zero]

noncomputable def rep (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) [Finite (G ⧸ H)] :
    OMA.S_mo_435595.UnitaryRep G (lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) where
  toFun x := permLp (actPerm H φ hadd x)
  map_one' v := by ext p; simp [permLp_apply, act_symm_apply, act_one H φ hadd]
  map_mul' x y v := by
    ext p; simp [permLp_apply, act_symm_apply, act_mul H φ hadd]
  continuous_apply v := by
    rw [continuous_iff_continuousAt]
    intro x0
    have hev : ∀ᶠ x in nhds x0, ∀ c, x⁻¹ • c = x0⁻¹ • c ∧ β H φ x⁻¹ c = β H φ x0⁻¹ c := by
      rw [Filter.eventually_all]
      intro c
      exact (continuous_inv.tendsto x0).eventually (loc H φ hadd hHo hcont x0⁻¹ c)
    refine (continuousAt_const (y := permLp (actPerm H φ hadd x0) v)).congr ?_
    filter_upwards [hev] with x hx
    ext p
    simp only [permLp_apply, act_symm_apply, act]
    rw [(hx p.1).1, (hx p.1).2]


lemma rep_apply (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) [Finite (G ⧸ H)] (x : G)
    (v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) (p : (G ⧸ H) × ℤ) :
    (rep H φ hadd hHo hcont).toFun x v p = v (act H φ x⁻¹ p) := by
  simp [rep, permLp_apply, act_symm_apply]

omit hadd in
lemma smul_eq_mk (y : G) (c : G ⧸ H) : y • c = ((y * sec H c : G) : G ⧸ H) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

lemma shift (c : G ⧸ H) (h : H) :
    (sec H c * h * (sec H c)⁻¹) • c = c ∧ β H φ (sec H c * h * (sec H c)⁻¹) c = φ h := by
  have hc : (sec H c * h * (sec H c)⁻¹) • c = c := by
    rw [smul_eq_mk, show sec H c * h * (sec H c)⁻¹ * sec H c = sec H c * h by group,
      QuotientGroup.mk_mul_of_mem _ h.2]
    exact QuotientGroup.out_eq' c
  refine ⟨hc, ?_⟩
  unfold β
  congr 1
  ext
  simp only
  rw [hc]
  simp [sec]

lemma noinv (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) [Finite (G ⧸ H)]
    (hsurj : Function.Surjective φ) (v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2)
    (hv : ∀ x : G, (rep H φ hadd hHo hcont).toFun x v = v) : v = 0 := by
  obtain ⟨h1, hh1⟩ := hsurj 1
  ext ⟨c, m⟩
  simp only [lp.coeFn_zero, Pi.zero_apply]
  set x : G := (sec H c * h1 * (sec H c)⁻¹)⁻¹
  have step : ∀ n : ℤ, v (c, n + 1) = v (c, n) := by
    intro n
    have := congrArg (fun w => w (c, n)) (hv x)
    simp only [rep_apply, x, inv_inv, act] at this
    rw [(shift H φ hadd c h1).1, (shift H φ hadd c h1).2, hh1] at this
    exact this
  have hconst : ∀ n : ℤ, v (c, n) = v (c, 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [step, ih]
    | pred k ih => rw [← ih, ← step]; simp
  have hs : Summable (fun n : ℤ => ‖v (c, n)‖ ^ (2 : ℝ≥0∞).toReal) := by
    have := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp v)
    exact this.comp_injective (i := fun n : ℤ => (c, n)) (fun a b h => by simpa using h)
  simp only [hconst] at hs
  rw [summable_const_iff] at hs
  rw [hconst]
  have : ‖v (c, 0)‖ = 0 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hs
    exact (Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).1 hs
  simpa using this


omit [TopologicalSpace G] [IsTopologicalGroup G] hadd in
lemma norm_sq_lp {ι : Type} (w : lp (fun _ : ι => ℂ) 2) : ‖w‖ ^ 2 = ∑' p, ‖w p‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) w
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at this
  simpa [Real.rpow_two] using this

lemma betaBound (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) [Finite (G ⧸ H)]
    (K : Set G) (hK : IsCompact K) : ∃ B : ℕ, ∀ g ∈ K, ∀ c, |β H φ g⁻¹ c| ≤ B := by
  have fc : ∀ c, Continuous (fun g : G => β H φ g⁻¹ c) := by
    intro c
    rw [continuous_iff_continuousAt]
    intro x0
    refine (continuousAt_const (y := β H φ x0⁻¹ c)).congr ?_
    filter_upwards [(continuous_inv.tendsto x0).eventually (loc H φ hadd hHo hcont x0⁻¹ c)]
      with x hx
    exact hx.2.symm
  have hS : (⋃ c, (fun g : G => β H φ g⁻¹ c) '' K).Finite :=
    Set.finite_iUnion (fun c => (hK.image (fc c)).finite_of_discrete)
  obtain ⟨B0, hB0⟩ := (hS.image (fun z : ℤ => |z|)).bddAbove
  refine ⟨B0.toNat, fun g hg c => ?_⟩
  have : |β H φ g⁻¹ c| ≤ B0 :=
    hB0 ⟨β H φ g⁻¹ c, Set.mem_iUnion.2 ⟨c, g, hg, rfl⟩, rfl⟩
  omega

lemma almost (hHo : IsOpen (H : Set G)) (hcont : Continuous φ) [Finite (G ⧸ H)]
    (K : Set G) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2, ‖v‖ = 1 ∧
      ∀ g ∈ K, ‖(rep H φ hadd hHo hcont).toFun g v - v‖ < ε := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨B, hB⟩ := betaBound H φ hadd hHo hcont K hK
  set N : ℕ := Fintype.card (G ⧸ H) with hN
  have hNpos : 0 < N := Fintype.card_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * B / ε ^ 2 + 1)
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℝ) ≤ 4 * B / ε ^ 2 := by positivity
    linarith
  set a : ℂ := (((Real.sqrt (N * M))⁻¹ : ℝ) : ℂ) with ha
  have hNM : (0 : ℝ) < N * M := by
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  have ha2 : ‖a‖ ^ 2 = 1 / (N * M) := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hNM.le]
    ring
  let f : (G ⧸ H) × ℤ → ℂ := fun p => if 0 ≤ p.2 ∧ p.2 < (M : ℤ) then a else 0
  have hf0 : ∀ p ∉ (Finset.univ ×ˢ Finset.Ico (0 : ℤ) M), f p = 0 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hp
    simp only [f]; rw [if_neg hp]
  have fmem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    apply summable_of_ne_finset_zero (s := Finset.univ ×ˢ Finset.Ico (0 : ℤ) M)
    intro p hp; rw [hf0 p hp]; simp
  let v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2 := ⟨f, fmem⟩
  refine ⟨v, ?_, ?_⟩
  · have h1 : ‖v‖ ^ 2 = 1 := by
      rw [norm_sq_lp, tsum_eq_sum (s := Finset.univ ×ˢ Finset.Ico (0 : ℤ) M)]
      · rw [Finset.sum_congr rfl (g := fun _ => ‖a‖ ^ 2)]
        · rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Int.card_Ico, nsmul_eq_mul,
            ha2]
          simp only [sub_zero, Int.toNat_natCast, Nat.cast_mul]
          rw [← hN]
          field_simp
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hp
          show ‖f p‖ ^ 2 = _
          simp only [f]; rw [if_pos hp]
      · intro p hp
        show ‖f p‖ ^ 2 = 0
        rw [hf0 p hp]; simp
    have := norm_nonneg v
    nlinarith
  · intro g hg
    set w := (rep H φ hadd hHo hcont).toFun g v - v with hw
    have wapp : ∀ p, w p = f (act H φ g⁻¹ p) - f p := by
      intro p
      rw [hw, lp.coeFn_sub, Pi.sub_apply, rep_apply]
    set s' : Finset ((G ⧸ H) × ℤ) :=
      Finset.univ ×ˢ (Finset.Ico (-(B : ℤ)) B ∪ Finset.Ico ((M : ℤ) - B) (M + B))
    have hw0 : ∀ p ∉ s', w p = 0 := by
      intro p hp
      simp only [s', Finset.mem_product, Finset.mem_univ, Finset.mem_union, Finset.mem_Ico,
        true_and, not_or, not_and_or, not_le, not_lt] at hp
      rw [wapp]
      have hb := hB g hg p.1
      rw [abs_le] at hb
      simp only [f, act]
      split_ifs with h1 h2 h2 <;> first | omega | simp
    have hw1 : ∀ p, ‖w p‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      intro p
      rw [wapp]
      simp only [f]
      split_ifs <;> simp
    have hcard : (s'.card : ℝ) ≤ N * (4 * B) := by
      have : s'.card ≤ N * (4 * B) := by
        simp only [s', Finset.card_product, Finset.card_univ]
        rw [← hN]
        apply Nat.mul_le_mul_left
        refine (Finset.card_union_le _ _).trans ?_
        rw [Int.card_Ico, Int.card_Ico]
        omega
      exact_mod_cast this
    have hsq : ‖w‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_lp, tsum_eq_sum (s := s') (fun p hp => by rw [hw0 p hp]; simp)]
      calc ∑ p ∈ s', ‖w p‖ ^ 2 ≤ ∑ p ∈ s', ‖a‖ ^ 2 := Finset.sum_le_sum (fun p _ => hw1 p)
        _ = s'.card * (1 / (N * M)) := by rw [Finset.sum_const, nsmul_eq_mul, ha2]
        _ ≤ (N * (4 * B)) * (1 / (N * M)) := by gcongr
        _ = 4 * B / M := by
          have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
          field_simp
        _ < ε ^ 2 := by
          rw [div_lt_iff₀ hMpos]
          have h4 : 4 * (B : ℝ) / ε ^ 2 < M := by linarith
          rw [div_lt_iff₀ (by positivity)] at h4
          linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end X132w7PT

theorem OMA.solution : type_of% @OMA.S_mo_435595.main := by
  intro G _ _ _ _ hT
  rintro ⟨H, hfin, hclosed, φ, hadd, hcont, hsurj⟩
  have hHo : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hclosed
  obtain ⟨v, hv0, hv⟩ := hT _ (X132w7PT.rep H φ hadd hHo hcont)
    (fun K hK ε hε => X132w7PT.almost H φ hadd hHo hcont K hK ε hε)
  exact hv0 (X132w7PT.noinv H φ hadd hHo hcont hsurj v hv)
