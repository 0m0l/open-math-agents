import OMAStatements.S_mo_97284
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_97284_pf
open OMA.S_mo_97284 OnePoint Complex Matrix

noncomputable def mob (a b c d : ℂ) : OnePoint ℂ → OnePoint ℂ
  | ∞ => if c = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ)
  | (k : ℂ) => if c * k + d = 0 then ∞ else (((a * k + b) / (c * k + d) : ℂ) : OnePoint ℂ)

theorem smul_eq_mob (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    g • x = mob ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) x := by
  cases x with
  | infty => rw [smul_infty_eq_ite]; simp [mob]
  | coe k => rw [smul_some_eq_ite]; simp [mob]

noncomputable def mk (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero M h

theorem mk_smul (a b c d : ℂ) (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0)
    (x : OnePoint ℂ) : mk !![a, b; c, d] h • x = mob a b c d x := by
  rw [smul_eq_mob]; rfl

theorem smul_eq_of_val (g : GL (Fin 2) ℂ) (a b c d : ℂ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d]) (x : OnePoint ℂ) :
    g • x = mob a b c d x := by
  rw [smul_eq_mob, h]; rfl

theorem mem_U4 {u : ℂ} : u ∈ U4 ↔ u = 1 ∨ u = -1 ∨ u = I ∨ u = -I := by
  simp [U4]

theorem coe_mem_X0 {z : ℂ} : (z : OnePoint ℂ) ∈ X0 ↔ z = 0 ∨ z = 1 ∨ z = -1 ∨ z = I ∨ z = -I := by
  simp [X0]

theorem mem_X0 {x : OnePoint ℂ} : x ∈ X0 ↔ x = ∞ ∨ x = ((0 : ℂ) : OnePoint ℂ) ∨
    ∃ w ∈ U4, x = ((w : ℂ) : OnePoint ℂ) := by
  simp only [X0, U4, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨1, by simp, h⟩)
    · exact Or.inr (Or.inr ⟨-1, by simp, h⟩)
    · exact Or.inr (Or.inr ⟨I, by simp, h⟩)
    · exact Or.inr (Or.inr ⟨-I, by simp, h⟩)
  · rintro (h | h | ⟨w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hw with rfl | rfl | rfl | rfl <;> simp

theorem U4_ne_zero {u : ℂ} (hu : u ∈ U4) : u ≠ 0 := by
  rcases mem_U4.1 hu with rfl | rfl | rfl | rfl <;> simp

theorem U4_inv {u : ℂ} (hu : u ∈ U4) : u⁻¹ ∈ U4 := by
  rw [mem_U4] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> simp

theorem oct_det {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ octahedral) : M.det ≠ 0 := by
  obtain ⟨u, hu, w, hw, h | h | h⟩ := hM <;> subst h <;>
    have hu0 := U4_ne_zero hu <;> have hw0 := U4_ne_zero hw <;> simp [det_fin_two]
  · exact hu0
  · exact hu0
  · intro h; apply hu0; have : u * w * 2 = 0 := by linear_combination -h
    simpa [hw0] using this

theorem oct_sub (g : GL (Fin 2) ℂ) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral) :
    (fun x => g • x) '' X0 ⊆ X0 := by
  obtain ⟨u, hu, w, hw, h | h | h⟩ := hg <;> simp_rw [smul_eq_of_val g _ _ _ _ h] <;>
  rintro y ⟨x, hx, rfl⟩ <;>
  simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢ <;>
  rcases mem_U4.1 hu with rfl | rfl | rfl | rfl <;>
  (try rcases mem_U4.1 hw with rfl | rfl | rfl | rfl) <;>
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [mob, Complex.ext_iff, div_re, div_im, normSq] <;> norm_num

theorem oct_pres (g : GL (Fin 2) ℂ) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral) :
    (fun x => g • x) '' X0 = X0 := by
  have hfin : X0.Finite := by simp [X0]
  refine Set.eq_of_subset_of_ncard_le (oct_sub g hg) ?_ hfin
  rw [Set.ncard_image_of_injective _ (MulAction.injective g)]


theorem affine0 (k : GL (Fin 2) ℂ) (hk : k • (∞ : OnePoint ℂ) = ∞) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, k • (z : OnePoint ℂ) = ((α * z + β : ℂ) : OnePoint ℂ) := by
  have h10 : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := smul_infty_eq_self_iff.mp hk
  have hdet' : (k : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero k
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet'
  have h00 : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := left_ne_zero_of_mul hdet'
  have h11 : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := right_ne_zero_of_mul hdet'
  refine ⟨(k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    div_ne_zero h00 h11, fun z => ?_⟩
  rw [smul_eq_mob]
  simp only [mob, h10, zero_mul, zero_add, h11, if_false]
  congr 1
  field_simp

theorem comb (p q r : ℂ) (hp : p = 0 ∨ p = 1 ∨ p = -1 ∨ p = I ∨ p = -I)
    (hq : q = 0 ∨ q = 1 ∨ q = -1 ∨ q = I ∨ q = -I)
    (hr : r = 0 ∨ r = 1 ∨ r = -1 ∨ r = I ∨ r = -I) (hs : q + r = 2 * p) (hne : q ≠ p) :
    p = 0 ∧ q ∈ U4 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  simp [U4, Complex.ext_iff] at hs hne ⊢ <;> (try norm_num at hs) <;> (try norm_num at hne) <;>
  (try norm_num)

theorem affine (k : GL (Fin 2) ℂ) (hk : k • (∞ : OnePoint ℂ) = ∞)
    (hX : (fun x => k • x) '' X0 = X0) :
    ∃ α ∈ U4, ∀ z : ℂ, k • (z : OnePoint ℂ) = ((α * z : ℂ) : OnePoint ℂ) := by
  obtain ⟨α, β, hα, hk'⟩ := affine0 k hk
  have hm : ∀ z : ℂ, (z : OnePoint ℂ) ∈ X0 → α * z + β = 0 ∨ α * z + β = 1 ∨
      α * z + β = -1 ∨ α * z + β = I ∨ α * z + β = -I := by
    intro z hz
    rw [← coe_mem_X0, ← hk', ← hX]
    exact ⟨_, hz, rfl⟩
  have h0 := hm 0 (by simp [X0])
  have h1 := hm 1 (by simp [X0])
  have h2 := hm (-1) (by simp [X0])
  simp only [mul_zero, zero_add, mul_one, mul_neg] at h0 h1 h2
  obtain ⟨hb, hq⟩ := comb β (α + β) (-α + β) h0 h1 h2 (by ring)
    (by intro h; apply hα; linear_combination h)
  subst hb
  refine ⟨α, by simpa using hq, fun z => ?_⟩
  rw [hk', add_zero]

theorem scalar_act (G : GL (Fin 2) ℂ) (h10 : (G : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (h01 : (G : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0)
    (hd : (G : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (G : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    (y : OnePoint ℂ) : G • y = y := by
  have hdet' : (G : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero G
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet'
  have h11 : (G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := right_ne_zero_of_mul hdet'
  rw [smul_eq_mob]
  cases y with
  | infty => simp [mob, h10]
  | coe z => simp only [mob, h10, h01, hd, zero_mul, zero_add, h11, if_false, add_zero]; congr 1; field_simp

theorem stab_sub (g : GL (Fin 2) ℂ) (hg : (fun x => g • x) '' X0 = X0) :
    ∃ g' : GL (Fin 2) ℂ, (g' : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧
      (fun x : OnePoint ℂ => g • x) = fun x => g' • x := by
  have hx : g • (∞ : OnePoint ℂ) ∈ X0 := hg ▸ ⟨∞, by simp [X0], rfl⟩
  rcases mem_X0.1 hx with hx | hx | ⟨w, hw, hx⟩
  · obtain ⟨α, hα, hk⟩ := affine g hx hg
    have hdet : (!![α, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two, U4_ne_zero hα]
    refine ⟨mk _ hdet, ⟨α, hα, 1, by simp [U4], Or.inl rfl⟩, ?_⟩
    funext y
    rw [mk_smul]
    cases y with
    | infty => rw [hx]; simp [mob]
    | coe z => rw [hk]; simp [mob]
  · have hdo : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
    set o := mk _ hdo
    have ho : (o : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral := ⟨1, by simp [U4], 1, by simp [U4],
      Or.inr (Or.inl rfl)⟩
    have hk1 : (o * g) • (∞ : OnePoint ℂ) = ∞ := by
      rw [mul_smul, hx, mk_smul]; simp [mob]
    have hk2 : (fun x => (o * g) • x) '' X0 = X0 := by
      have : (fun x : OnePoint ℂ => (o * g) • x) = (fun x => o • x) ∘ (fun x => g • x) := by
        funext x; simp [mul_smul]
      rw [this, Set.image_comp, hg, oct_pres o ho]
    obtain ⟨α, hα, hk⟩ := affine (o * g) hk1 hk2
    have hα0 := U4_ne_zero hα
    have hdet : (!![0, α⁻¹; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two, hα0]
    refine ⟨mk _ hdet, ⟨α⁻¹, U4_inv hα, 1, by simp [U4], Or.inr (Or.inl rfl)⟩, ?_⟩
    funext y
    have hoo : ∀ y : OnePoint ℂ, o • (o • y) = y := by
      intro y; rw [← mul_smul]
      apply scalar_act <;> simp [o, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have : g • y = o • ((o * g) • y) := by rw [mul_smul, hoo]
    rw [this, mk_smul, mk_smul]
    cases y with
    | infty => rw [hk1]; simp [mob]
    | coe z =>
      rw [hk]
      by_cases hz : z = 0
      · subst hz; simp [mob]
      · simp only [mob, zero_mul, zero_add, one_mul, add_zero]
        rw [if_neg (mul_ne_zero hα0 hz), if_neg hz]
        congr 1; field_simp
  · have hw0 := U4_ne_zero hw
    have hdo : (!![1, 1 * w; 1, -w] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two]; intro h; apply hw0; linear_combination -h / 2
    have hdo' : (!![w, w * 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two]; intro h; apply hw0; linear_combination -h / 2
    set o := mk _ hdo
    set o' := mk _ hdo'
    have ho : (o : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral := ⟨1, by simp [U4], w, hw,
      Or.inr (Or.inr rfl)⟩
    have hk1 : (o * g) • (∞ : OnePoint ℂ) = ∞ := by
      rw [mul_smul, hx, mk_smul]; simp [mob]
    have hk2 : (fun x => (o * g) • x) '' X0 = X0 := by
      have : (fun x : OnePoint ℂ => (o * g) • x) = (fun x => o • x) ∘ (fun x => g • x) := by
        funext x; simp [mul_smul]
      rw [this, Set.image_comp, hg, oct_pres o ho]
    obtain ⟨α, hα, hk⟩ := affine (o * g) hk1 hk2
    have hα0 := U4_ne_zero hα
    have hdet : (!![w, w * α⁻¹; 1, -α⁻¹] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two]; intro h; apply mul_ne_zero hw0 (inv_ne_zero hα0)
      linear_combination -h / 2
    refine ⟨mk _ hdet, ⟨w, hw, α⁻¹, U4_inv hα, Or.inr (Or.inr rfl)⟩, ?_⟩
    funext y
    have hoo : ∀ y : OnePoint ℂ, o' • (o • y) = y := by
      intro y; rw [← mul_smul]
      apply scalar_act <;> simp [o, o', mk, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have : g • y = o' • ((o * g) • y) := by rw [mul_smul, hoo]
    rw [this, mk_smul, mk_smul]
    cases y with
    | infty => rw [hk1]; simp [mob]
    | coe z =>
      rw [hk]
      by_cases hz : z - α⁻¹ = 0
      · have : α * z - 1 = 0 := by
          have : z = α⁻¹ := by linear_combination hz
          subst this; field_simp; ring
        simp only [mob, one_mul, mul_one]
        rw [if_pos (by linear_combination this), if_pos (by linear_combination hz)]
      · have : α * z - 1 ≠ 0 := by
          intro h; apply hz
          have : z = α⁻¹ := by field_simp; linear_combination h
          rw [this, sub_self]
        simp only [mob, one_mul, mul_one]
        rw [if_neg (by intro h; apply this; linear_combination h),
          if_neg (by intro h; apply hz; linear_combination h)]
        congr 1
        field_simp


noncomputable def u4 : Fin 4 → ℂ := ![1, -1, I, -I]

theorem u4_mem (a : Fin 4) : u4 a ∈ U4 := by
  fin_cases a <;> simp [u4, U4]

theorem exists_u4 {u : ℂ} (hu : u ∈ U4) : ∃ a, u4 a = u := by
  rcases mem_U4.1 hu with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

noncomputable def Mat : Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4) → Matrix (Fin 2) (Fin 2) ℂ
  | Sum.inl a => !![u4 a, 0; 0, 1]
  | Sum.inr (Sum.inl a) => !![0, u4 a; 1, 0]
  | Sum.inr (Sum.inr (a, b)) => !![u4 a, u4 a * u4 b; 1, -u4 b]

theorem Mat_mem (i : Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4)) : Mat i ∈ octahedral := by
  rcases i with a | a | ⟨a, b⟩
  · exact ⟨u4 a, u4_mem a, 1, by simp [U4], Or.inl rfl⟩
  · exact ⟨u4 a, u4_mem a, 1, by simp [U4], Or.inr (Or.inl rfl)⟩
  · exact ⟨u4 a, u4_mem a, u4 b, u4_mem b, Or.inr (Or.inr rfl)⟩

noncomputable def gI (i : Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4)) : GL (Fin 2) ℂ :=
  mk (Mat i) (oct_det (Mat_mem i))

noncomputable def Hf (i : Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4)) : OnePoint ℂ → OnePoint ℂ :=
  fun x => gI i • x

theorem Hf_apply (i : Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4)) (x : OnePoint ℂ) :
    Hf i x = mob (Mat i 0 0) (Mat i 0 1) (Mat i 1 0) (Mat i 1 1) x := by
  unfold Hf; rw [smul_eq_mob]; rfl

set_option maxHeartbeats 10000000 in
theorem Hf_inj : Function.Injective Hf := by
  intro i j h
  have h1 := congrFun h ∞
  have h2 := congrFun h ((1 : ℂ) : OnePoint ℂ)
  rw [Hf_apply, Hf_apply] at h1 h2
  rcases i with a | a | ⟨a, b⟩ <;> rcases j with c | c | ⟨c, d⟩ <;>
  fin_cases a <;> fin_cases c <;> (try fin_cases b) <;> (try fin_cases d) <;>
  simp [Mat, u4, mob, Complex.ext_iff, div_re, div_im, normSq] at h1 h2 ⊢ <;>
  (try norm_num at h1) <;> (try norm_num at h2)

theorem part1 : {f ∈ moebius | f '' X0 = X0} =
    {f | ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧
          f = fun x => g • x} := by
  ext f
  constructor
  · rintro ⟨⟨g, rfl⟩, hf⟩
    obtain ⟨g', hg', he⟩ := stab_sub g hf
    exact ⟨g', hg', he⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, oct_pres g hg⟩

theorem rhs_eq : {f | ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧
          f = fun x => g • x} = Set.range Hf := by
  ext f
  constructor
  · rintro ⟨g, ⟨u, hu, w, hw, hM⟩, rfl⟩
    obtain ⟨a, rfl⟩ := exists_u4 hu
    obtain ⟨b, rfl⟩ := exists_u4 hw
    rcases hM with hM | hM | hM
    · refine ⟨Sum.inl a, funext fun x => ?_⟩
      rw [Hf_apply, smul_eq_of_val g _ _ _ _ hM]; rfl
    · refine ⟨Sum.inr (Sum.inl a), funext fun x => ?_⟩
      rw [Hf_apply, smul_eq_of_val g _ _ _ _ hM]; rfl
    · refine ⟨Sum.inr (Sum.inr (a, b)), funext fun x => ?_⟩
      rw [Hf_apply, smul_eq_of_val g _ _ _ _ hM]; rfl
  · rintro ⟨i, rfl⟩
    exact ⟨gI i, Mat_mem i, rfl⟩

theorem part2 : {f ∈ moebius | f '' X0 = X0}.ncard = 24 := by
  rw [part1, rhs_eq, Set.ncard_range_of_injective Hf_inj]
  simp


theorem X0_ncard : X0.ncard = 6 := by
  simp only [X0]
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_pair]
  all_goals simp [Complex.ext_iff]; try norm_num

theorem ncard6 {α : Type*} (a b c d e f : α) : ({a, b, c, d, e, f} : Set α).ncard ≤ 6 := by
  have h1 := Set.ncard_insert_le a {b, c, d, e, f}
  have h2 := Set.ncard_insert_le b {c, d, e, f}
  have h3 := Set.ncard_insert_le c {d, e, f}
  have h4 := Set.ncard_insert_le d {e, f}
  have h5 := Set.ncard_insert_le e {f}
  rw [Set.ncard_singleton] at h5
  omega

theorem eqY (g : GL (Fin 2) ℂ) (S : Set (OnePoint ℂ)) (hS : S.ncard ≤ 6) (hfin : S.Finite)
    (h : (fun x => g • x) '' X0 ⊆ S) : (fun x => g • x) '' X0 = S := by
  refine Set.eq_of_subset_of_ncard_le h ?_ hfin
  rw [Set.ncard_image_of_injective _ (MulAction.injective g), X0_ncard]
  exact hS


noncomputable def Y2 : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((1 / 2 : ℂ) : OnePoint ℂ),
    (((1 + I) / 2 : ℂ) : OnePoint ℂ), (((1 - I) / 2 : ℂ) : OnePoint ℂ)}
noncomputable def Y3 : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ),
    ((1 + I : ℂ) : OnePoint ℂ), ((1 - I : ℂ) : OnePoint ℂ)}
noncomputable def Y4 : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (((1 + I) / 2 : ℂ) : OnePoint ℂ),
    ((1 + I : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ)}
noncomputable def Y5 : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (((1 - I) / 2 : ℂ) : OnePoint ℂ),
    ((1 - I : ℂ) : OnePoint ℂ), ((-I : ℂ) : OnePoint ℂ)}

set_option maxHeartbeats 20000000 in
theorem cfg_aux (f : GL (Fin 2) ℂ) (hf : f • (∞ : OnePoint ℂ) = ∞)
    (h0 : ((0 : ℂ) : OnePoint ℂ) ∈ (fun x => f • x) '' X0)
    (h1 : ((1 : ℂ) : OnePoint ℂ) ∈ (fun x => f • x) '' X0) :
    (fun x => f • x) '' X0 = X0 ∨ (fun x => f • x) '' X0 = Y2 ∨ (fun x => f • x) '' X0 = Y3 ∨
      (fun x => f • x) '' X0 = Y4 ∨ (fun x => f • x) '' X0 = Y5 := by
  obtain ⟨α, β, hα, hk⟩ := affine0 f hf
  obtain ⟨y, hy, hy0⟩ := h0
  obtain ⟨z, hz, hz1⟩ := h1
  cases y with
  | infty => simp only [hf] at hy0; exact absurd hy0.symm (coe_ne_infty _)
  | coe y' =>
  cases z with
  | infty => simp only [hf] at hz1; exact absurd hz1.symm (coe_ne_infty _)
  | coe z' =>
  simp only [hk, coe_eq_coe] at hy0 hz1
  have hne : z' - y' ≠ 0 := by
    intro h
    have h2 : α * (z' - y') = 1 := by linear_combination hz1 - hy0
    rw [h, mul_zero] at h2; exact zero_ne_one h2
  have hagree : ∀ x, f • x = mob 1 (-y') 0 (z' - y') x := by
    intro x
    cases x with
    | infty => rw [hf]; simp [mob]
    | coe t =>
      rw [hk]; simp only [mob, zero_mul, zero_add, hne, if_false, one_mul]
      congr 1
      field_simp
      linear_combination (t - y') * hz1 - (t - z') * hy0
  have hfin : ∀ S : Set (OnePoint ℂ), S = X0 ∨ S = Y2 ∨ S = Y3 ∨ S = Y4 ∨ S = Y5 → S.Finite := by
    rintro S (rfl | rfl | rfl | rfl | rfl) <;> simp [X0, Y2, Y3, Y4, Y5]
  rw [coe_mem_X0] at hy hz
  have hsub : ∀ S : Set (OnePoint ℂ), (∀ x ∈ X0, mob 1 (-y') 0 (z' - y') x ∈ S) →
      (fun x => f • x) '' X0 ⊆ S := by
    rintro S hS _ ⟨x, hx, rfl⟩
    show f • x ∈ S
    rw [hagree]; exact hS x hx
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
  (try (exfalso; apply hne; ring; done)) <;>
  first
  | (refine Or.inl (eqY f _ (ncard6 _ _ _ _ _ _) (hfin _ (Or.inl rfl)) (hsub _ ?_));
     intro x hx; simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
     norm_num [X0, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; done)
  | (refine Or.inr (Or.inl (eqY f _ (ncard6 _ _ _ _ _ _) (hfin _ (Or.inr (Or.inl rfl))) (hsub _ ?_)));
     intro x hx; simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
     norm_num [Y2, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; done)
  | (refine Or.inr (Or.inr (Or.inl (eqY f _ (ncard6 _ _ _ _ _ _)
       (hfin _ (Or.inr (Or.inr (Or.inl rfl)))) (hsub _ ?_))));
     intro x hx; simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
     norm_num [Y3, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; done)
  | (refine Or.inr (Or.inr (Or.inr (Or.inl (eqY f _ (ncard6 _ _ _ _ _ _)
       (hfin _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hsub _ ?_)))));
     intro x hx; simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
     norm_num [Y4, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; done)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (eqY f _ (ncard6 _ _ _ _ _ _)
       (hfin _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (hsub _ ?_)))));
     intro x hx; simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
     norm_num [Y5, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; done)


theorem shift (g o : GL (Fin 2) ℂ) (ho : (o : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral) :
    (fun x => (g * o) • x) '' X0 = (fun x => g • x) '' X0 := by
  have : (fun x : OnePoint ℂ => (g * o) • x) = (fun x => g • x) ∘ (fun x => o • x) := by
    funext x; simp [mul_smul]
  rw [this, Set.image_comp, oct_pres o ho]

theorem cfg_std (g : GL (Fin 2) ℂ) (hi : ∞ ∈ (fun x => g • x) '' X0)
    (h0 : ((0 : ℂ) : OnePoint ℂ) ∈ (fun x => g • x) '' X0)
    (h1 : ((1 : ℂ) : OnePoint ℂ) ∈ (fun x => g • x) '' X0) :
    (fun x => g • x) '' X0 = X0 ∨ (fun x => g • x) '' X0 = Y2 ∨ (fun x => g • x) '' X0 = Y3 ∨
      (fun x => g • x) '' X0 = Y4 ∨ (fun x => g • x) '' X0 = Y5 := by
  obtain ⟨x, hx, hgx⟩ := hi
  have key : ∀ o : GL (Fin 2) ℂ, (o : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral →
      o • (∞ : OnePoint ℂ) = x → (fun x => g • x) '' X0 = X0 ∨ (fun x => g • x) '' X0 = Y2 ∨
      (fun x => g • x) '' X0 = Y3 ∨ (fun x => g • x) '' X0 = Y4 ∨ (fun x => g • x) '' X0 = Y5 := by
    intro o ho hox
    rw [← shift g o ho] at h0 h1 ⊢
    refine cfg_aux (g * o) ?_ h0 h1
    rw [mul_smul, hox]; exact hgx
  rcases mem_X0.1 hx with rfl | rfl | ⟨w, hw, rfl⟩
  · have hd : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
    refine key (mk _ hd) ⟨1, by simp [U4], 1, by simp [U4], Or.inl rfl⟩ ?_
    rw [mk_smul]; simp [mob]
  · have hd : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
    refine key (mk _ hd) ⟨1, by simp [U4], 1, by simp [U4], Or.inr (Or.inl rfl)⟩ ?_
    rw [mk_smul]; simp [mob]
  · have hw0 := U4_ne_zero hw
    have hd : (!![w, w * 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two]; intro h; apply hw0; linear_combination -h / 2
    refine key (mk _ hd) ⟨w, hw, 1, by simp [U4], Or.inr (Or.inr rfl)⟩ ?_
    rw [mk_smul]; simp [mob]

theorem mem_configs {Y : Set (OnePoint ℂ)} :
    Y ∈ configs ↔ ∃ g : GL (Fin 2) ℂ, Y = (fun x => g • x) '' X0 := by
  constructor
  · rintro ⟨f, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩

set_option maxHeartbeats 4000000 in
theorem std_eq : {Y ∈ configs | ∞ ∈ Y ∧ ((0 : ℂ) : OnePoint ℂ) ∈ Y ∧
    ((1 : ℂ) : OnePoint ℂ) ∈ Y} = {X0, Y2, Y3, Y4, Y5} := by
  ext Y
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hY, hi, h0, h1⟩
    obtain ⟨g, rfl⟩ := mem_configs.1 hY
    exact cfg_std g hi h0 h1
  · have hmem : ∀ (a b c d : ℂ) (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0)
        (S : Set (OnePoint ℂ)), (fun x => mk _ h • x) '' X0 = S → S ∈ configs := by
      intro a b c d h S hS; exact mem_configs.2 ⟨_, hS.symm⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨mem_configs.2 ⟨1, by simp⟩, by simp [X0]⟩
    · have hd : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
      refine ⟨hmem _ _ _ _ hd _ (eqY _ _ (ncard6 _ _ _ _ _ _) (by simp [Y2]) ?_), by simp [Y2]⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mk_smul] <;>
      norm_num [Y2, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    · have hd : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
      refine ⟨hmem _ _ _ _ hd _ (eqY _ _ (ncard6 _ _ _ _ _ _) (by simp [Y3]) ?_), by simp [Y3]⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mk_smul] <;>
      norm_num [Y3, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    · have hd : (!![1, -1; 0, I - 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
        simp [det_fin_two, Complex.ext_iff]
      refine ⟨hmem _ _ _ _ hd _ (eqY _ _ (ncard6 _ _ _ _ _ _) (by simp [Y4]) ?_), by simp [Y4]⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mk_smul] <;>
      norm_num [Y4, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    · have hd : (!![1, -1; 0, -I - 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
        simp [det_fin_two, Complex.ext_iff]
      refine ⟨hmem _ _ _ _ hd _ (eqY _ _ (ncard6 _ _ _ _ _ _) (by simp [Y5]) ?_), by simp [Y5]⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mk_smul] <;>
      norm_num [Y5, mob, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]


theorem ne_of_wit {A B : Set (OnePoint ℂ)} (p : OnePoint ℂ) (hA : p ∈ A) (hB : p ∉ B) : A ≠ B :=
  fun h => hB (h ▸ hA)

theorem five : ({X0, Y2, Y3, Y4, Y5} : Set (Set (OnePoint ℂ))).ncard = 5 := by
  have a1 : X0 ≠ Y2 := ne_of_wit ((-1 : ℂ) : OnePoint ℂ) (by simp [X0])
    (by norm_num [Y2, Complex.ext_iff])
  have a2 : X0 ≠ Y3 := ne_of_wit ((-1 : ℂ) : OnePoint ℂ) (by simp [X0])
    (by norm_num [Y3, Complex.ext_iff])
  have a3 : X0 ≠ Y4 := ne_of_wit ((-1 : ℂ) : OnePoint ℂ) (by simp [X0])
    (by norm_num [Y4, Complex.ext_iff])
  have a4 : X0 ≠ Y5 := ne_of_wit ((-1 : ℂ) : OnePoint ℂ) (by simp [X0])
    (by norm_num [Y5, Complex.ext_iff])
  have b2 : Y2 ≠ Y3 := ne_of_wit ((1 / 2 : ℂ) : OnePoint ℂ) (by simp [Y2])
    (by norm_num [Y3, Complex.ext_iff])
  have b3 : Y2 ≠ Y4 := ne_of_wit ((1 / 2 : ℂ) : OnePoint ℂ) (by simp [Y2])
    (by norm_num [Y4, Complex.ext_iff])
  have b4 : Y2 ≠ Y5 := ne_of_wit ((1 / 2 : ℂ) : OnePoint ℂ) (by simp [Y2])
    (by norm_num [Y5, Complex.ext_iff])
  have c3 : Y3 ≠ Y4 := ne_of_wit ((2 : ℂ) : OnePoint ℂ) (by simp [Y3])
    (by norm_num [Y4, Complex.ext_iff])
  have c4 : Y3 ≠ Y5 := ne_of_wit ((2 : ℂ) : OnePoint ℂ) (by simp [Y3])
    (by norm_num [Y5, Complex.ext_iff])
  have d4 : Y4 ≠ Y5 := ne_of_wit ((1 + I : ℂ) : OnePoint ℂ) (by simp [Y4])
    (by norm_num [Y5, Complex.ext_iff])
  rw [Set.ncard_insert_of_notMem (by simp [a1, a2, a3, a4]),
    Set.ncard_insert_of_notMem (by simp [b2, b3, b4]),
    Set.ncard_insert_of_notMem (by simp [c3, c4]), Set.ncard_pair d4]

theorem three_trans (a b c : OnePoint ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ S : GL (Fin 2) ℂ, S • a = ∞ ∧ S • b = ((0 : ℂ) : OnePoint ℂ) ∧
      S • c = ((1 : ℂ) : OnePoint ℂ) := by
  cases a with
  | infty =>
    cases b with
    | infty => exact absurd rfl hab
    | coe b' =>
    cases c with
    | infty => exact absurd rfl hac
    | coe c' =>
    have hbc' : c' - b' ≠ 0 := by
      intro h; apply hbc; rw [coe_eq_coe]; linear_combination -h
    have hd : (!![1, -b'; 0, c' - b'] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [det_fin_two, hbc']
    have hden : ∀ t : ℂ, 0 * t + (c' - b') ≠ 0 := fun t => by simpa using hbc'
    refine ⟨mk _ hd, ?_, ?_, ?_⟩ <;> rw [mk_smul] <;> simp only [mob]
    · simp
    · rw [if_neg (hden _)]; congr 1; rw [show 1 * b' + -b' = 0 by ring, zero_div]
    · rw [if_neg (hden _)]; congr 1; rw [div_eq_one_iff_eq (hden _)]; ring
  | coe a' =>
    cases b with
    | infty =>
      cases c with
      | infty => exact absurd rfl hbc
      | coe c' =>
      have hac' : c' - a' ≠ 0 := by
        intro h; apply hac; rw [coe_eq_coe]; linear_combination -h
      have hd : (!![0, c' - a'; 1, -a'] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
        simp [det_fin_two]; intro h; apply hac'; linear_combination -h
      have hden : 1 * c' + -a' ≠ 0 := by intro h; apply hac'; linear_combination h
      refine ⟨mk _ hd, ?_, ?_, ?_⟩ <;> rw [mk_smul] <;> simp only [mob]
      · rw [if_pos (by ring)]
      · simp
      · rw [if_neg hden]; congr 1; rw [div_eq_one_iff_eq hden]; ring
    | coe b' =>
    cases c with
    | infty =>
      have hab' : b' - a' ≠ 0 := by
        intro h; apply hab; rw [coe_eq_coe]; linear_combination -h
      have hd : (!![1, -b'; 1, -a'] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
        simp [det_fin_two]; intro h; apply hab'; linear_combination h
      have hden : 1 * b' + -a' ≠ 0 := by intro h; apply hab'; linear_combination h
      refine ⟨mk _ hd, ?_, ?_, ?_⟩ <;> rw [mk_smul] <;> simp only [mob]
      · rw [if_pos (by ring)]
      · rw [if_neg hden]; congr 1; rw [show 1 * b' + -b' = 0 by ring, zero_div]
      · simp
    | coe c' =>
      have hab' : b' - a' ≠ 0 := by
        intro h; apply hab; rw [coe_eq_coe]; linear_combination -h
      have hac' : c' - a' ≠ 0 := by
        intro h; apply hac; rw [coe_eq_coe]; linear_combination -h
      have hbc' : c' - b' ≠ 0 := by
        intro h; apply hbc; rw [coe_eq_coe]; linear_combination -h
      have hd : (!![c' - a', -b' * (c' - a'); c' - b', -a' * (c' - b')] :
          Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
        rw [det_fin_two_of]
        have : (c' - a') * (-a' * (c' - b')) - -b' * (c' - a') * (c' - b') =
          (c' - a') * (c' - b') * (b' - a') := by ring
        rw [this]; exact mul_ne_zero (mul_ne_zero hac' hbc') hab'
      have hd2 : (c' - b') * b' + -a' * (c' - b') ≠ 0 := by
        have : (c' - b') * b' + -a' * (c' - b') = (c' - b') * (b' - a') := by ring
        rw [this]; exact mul_ne_zero hbc' hab'
      have hd3 : (c' - b') * c' + -a' * (c' - b') ≠ 0 := by
        have : (c' - b') * c' + -a' * (c' - b') = (c' - b') * (c' - a') := by ring
        rw [this]; exact mul_ne_zero hbc' hac'
      refine ⟨mk _ hd, ?_, ?_, ?_⟩ <;> rw [mk_smul] <;> simp only [mob]
      · rw [if_pos (by ring)]
      · rw [if_neg hd2]; congr 1
        rw [show (c' - a') * b' + -b' * (c' - a') = 0 by ring, zero_div]
      · rw [if_neg hd3]; congr 1; rw [div_eq_one_iff_eq hd3]; ring


theorem part3 : ∀ a b c : OnePoint ℂ, a ≠ b → a ≠ c → b ≠ c →
    {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y}.ncard = 5 := by
  intro a b c hab hac hbc
  obtain ⟨S, ha, hb, hc⟩ := three_trans a b c hab hac hbc
  have himg : {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y} =
      (fun Y => (fun x => S⁻¹ • x) '' Y) '' {Y ∈ configs | ∞ ∈ Y ∧
        ((0 : ℂ) : OnePoint ℂ) ∈ Y ∧ ((1 : ℂ) : OnePoint ℂ) ∈ Y} := by
    ext Y
    constructor
    · rintro ⟨hY, ha', hb', hc'⟩
      refine ⟨(fun x => S • x) '' Y, ⟨?_, ⟨a, ha', ha⟩, ⟨b, hb', hb⟩, ⟨c, hc', hc⟩⟩, ?_⟩
      · obtain ⟨g, rfl⟩ := mem_configs.1 hY
        exact mem_configs.2 ⟨S * g, by rw [Set.image_image]; simp [mul_smul]⟩
      · simp only [Set.image_image, inv_smul_smul, Set.image_id']
    · rintro ⟨Y', ⟨hY', hi, h0, h1⟩, rfl⟩
      refine ⟨?_, ⟨∞, hi, ?_⟩, ⟨_, h0, ?_⟩, ⟨_, h1, ?_⟩⟩
      · obtain ⟨g, rfl⟩ := mem_configs.1 hY'
        exact mem_configs.2 ⟨S⁻¹ * g, by beta_reduce; rw [Set.image_image]; simp [mul_smul]⟩
      · show S⁻¹ • _ = a; rw [← ha, inv_smul_smul]
      · show S⁻¹ • _ = b; rw [← hb, inv_smul_smul]
      · show S⁻¹ • _ = c; rw [← hc, inv_smul_smul]
  rw [himg, Set.ncard_image_of_injective _ (Set.image_injective.2 (MulAction.injective S⁻¹)),
    std_eq, five]

end OMA.S_mo_97284_pf

theorem OMA.solution : type_of% @OMA.S_mo_97284.main :=
  ⟨OMA.S_mo_97284_pf.part1, OMA.S_mo_97284_pf.part2, OMA.S_mo_97284_pf.part3⟩
