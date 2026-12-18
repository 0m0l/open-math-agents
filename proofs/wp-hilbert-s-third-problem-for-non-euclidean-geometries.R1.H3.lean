import OMAReductions.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1

open MeasureTheory
open scoped BigOperators ENNReal Topology Pointwise
open OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries

noncomputable section

namespace HilbertThirdR1H3

lemma form_symm (g : Geometry) (x y : X4) : form g x y = form g y x := by
  cases g <;> simp [form, mul_comm]

def formLinear (g : Geometry) (x : X4) : X4 →ₗ[ℝ] ℝ where
  toFun y := form g x y
  map_add' y z := by
    cases g <;> simp [form, Fin.sum_univ_three] <;> ring
  map_smul' c y := by
    cases g <;> simp [form, Fin.sum_univ_three] <;> ring

lemma form_add_right (g : Geometry) (x y z : X4) :
    form g x (y + z) = form g x y + form g x z :=
  (formLinear g x).map_add y z

lemma form_add_left (g : Geometry) (x y z : X4) :
    form g (x + y) z = form g x z + form g y z := by
  rw [form_symm, form_add_right, form_symm g x z, form_symm g y z]

lemma form_sub_right (g : Geometry) (x y z : X4) :
    form g x (y - z) = form g x y - form g x z :=
  (formLinear g x).map_sub y z

lemma form_sub_left (g : Geometry) (x y z : X4) :
    form g (x - y) z = form g x z - form g y z := by
  rw [form_symm, form_sub_right, form_symm g x z, form_symm g y z]

lemma form_neg_right (g : Geometry) (x y : X4) :
    form g x (-y) = -form g x y :=
  (formLinear g x).map_neg y

lemma form_neg_left (g : Geometry) (x y : X4) :
    form g (-x) y = -form g x y := by
  rw [form_symm, form_neg_right, form_symm]

lemma form_zero_right (g : Geometry) (x : X4) : form g x 0 = 0 :=
  (formLinear g x).map_zero

lemma form_zero_left (g : Geometry) (x : X4) : form g 0 x = 0 := by
  rw [form_symm, form_zero_right]

lemma form_smul_right (g : Geometry) (x : X4) (c : ℝ) (y : X4) :
    form g x (c • y) = c * form g x y :=
  (formLinear g x).map_smul c y

lemma form_smul_left (g : Geometry) (c : ℝ) (x y : X4) :
    form g (c • x) y = c * form g x y := by
  rw [form_symm, form_smul_right, form_symm]

lemma form_sum_right (g : Geometry) (x : X4) {ι : Type*} (s : Finset ι) (f : ι → X4) :
    form g x (∑ i ∈ s, f i) = ∑ i ∈ s, form g x (f i) :=
  map_sum (formLinear g x) f s

lemma form_sum_left (g : Geometry) {ι : Type*} (s : Finset ι) (f : ι → X4) (y : X4) :
    form g (∑ i ∈ s, f i) y = ∑ i ∈ s, form g (f i) y := by
  rw [form_symm, form_sum_right]
  exact Finset.sum_congr rfl fun i _ => form_symm g y (f i)

lemma continuous_form (g : Geometry) : Continuous (fun p : X4 × X4 => form g p.1 p.2) := by
  cases g <;> simp only [form] <;> fun_prop

lemma continuous_form_right (g : Geometry) (n : X4) : Continuous (fun x => form g n x) := by
  cases g <;> simp only [form] <;> fun_prop

def reprForm (g : Geometry) (φ : X4 →ₗ[ℝ] ℝ) : X4 :=
  match g with
  | .spherical => fun k => φ (Pi.single k 1)
  | .hyperbolic => Fin.cons (-φ (Pi.single 0 1)) (fun j => φ (Pi.single j.succ 1))

lemma form_reprForm (g : Geometry) (φ : X4 →ₗ[ℝ] ℝ) (y : X4) :
    form g (reprForm g φ) y = φ y := by
  have hy : y = ∑ k : Fin 4, y k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  cases g <;> simp [reprForm, form, Fin.sum_univ_three] <;> ring

lemma form_eq_zero_iff {g : Geometry} {x : X4} :
    (∀ y, form g x y = 0) ↔ x = 0 := by
  constructor
  · intro h
    ext k
    have hk := h (Pi.single k 1)
    fin_cases k <;> cases g <;>
      simp [form, Fin.sum_univ_three, Pi.single_apply] at hk <;> simp [hk]
  · rintro rfl y
    exact form_zero_left g y

lemma form_spherical_self_pos {n : X4} (hn : n ≠ 0) : 0 < form .spherical n n := by
  have hsum : form .spherical n n = ∑ k : Fin 4, (n k) ^ 2 := by
    simp [form, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  rw [hsum]
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, n k ≠ 0 := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun i _ => sq_nonneg (n i)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

lemma form_pos_of_ne_zero_of_orth_inModel {g : Geometry} {n u : X4}
    (hn : n ≠ 0) (hu : InModel g u) (horth : form g n u = 0) :
    0 < form g n n := by
  cases g with
  | spherical => exact form_spherical_self_pos hn
  | hyperbolic =>
    rcases hu with ⟨huu, hu0⟩
    have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
    have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
    have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
    simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at huu horth ⊢
    have hcs : (n 1 * u 1 + n 2 * u 2 + n 3 * u 3) ^ 2 ≤
        (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      nlinarith [sq_nonneg (n 1 * u 2 - n 2 * u 1),
        sq_nonneg (n 1 * u 3 - n 3 * u 1), sq_nonneg (n 2 * u 3 - n 3 * u 2)]
    have hsp_pos : 0 < n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 := by
      by_contra hle
      have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3)]
      have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3)]
      have h3 : n 3 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3)]
      have h0u : n 0 * u 0 = 0 := by nlinarith [h1, h2, h3, horth]
      have h0 : n 0 = 0 := (mul_eq_zero.mp h0u).resolve_right (ne_of_gt hu0)
      apply hn
      ext k
      fin_cases k <;> assumption
    have huu' : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 - 1 := by
      nlinarith [huu]
    have horth0 : n 1 * u 1 + n 2 * u 2 + n 3 * u 3 = n 0 * u 0 := by
      linarith [horth]
    have horth' : (n 1 * u 1 + n 2 * u 2 + n 3 * u 3) ^ 2 = n 0 ^ 2 * u 0 ^ 2 := by
      rw [horth0]; ring
    have hprod : u 0 ^ 2 * (-(n 0 * n 0) + (n 1 * n 1 + n 2 * n 2 + n 3 * n 3)) ≥
        n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 := by
      nlinarith [hcs, huu', horth']
    have hu02 : 0 < u 0 ^ 2 := sq_pos_of_pos hu0
    nlinarith

def mkTetrahedron {g : Geometry} (v : Fin 4 → X4)
    (hv_mem : ∀ i, InModel g (v i)) (hv_indep : LinearIndependent ℝ v) : Tetrahedron g :=
  let b := basisOfLinearIndependentOfCardEqFinrank hv_indep (by simp [X4])
  { vertex := v
    vertex_mem := hv_mem
    independent := hv_indep
    normal := fun i => reprForm g (-(b.coord i))
    normal_pos := fun i => by
      have hb_apply : ∀ j, b j = v j := fun j => by
        simp [b]
      have hpair : ∀ j, form g (reprForm g (-(b.coord i))) (v j) = if i = j then -1 else 0 := by
        intro j
        rw [form_reprForm, LinearMap.neg_apply, Module.Basis.coord_apply, ← hb_apply j,
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have hne : reprForm g (-(b.coord i)) ≠ 0 := by
        intro h0
        have hpi := hpair i
        rw [h0, form_zero_left] at hpi
        norm_num at hpi
      let j1 : Fin 4 := if i = 0 then 1 else 0
      have hij1 : i ≠ j1 := by
        dsimp [j1]
        split_ifs with h <;> omega
      exact form_pos_of_ne_zero_of_orth_inModel hne (hv_mem j1) (by simp [hpair j1, hij1])
    normal_pair := fun i j => by
      have hb_apply : b j = v j := by simp [b]
      rw [form_reprForm, LinearMap.neg_apply, Module.Basis.coord_apply, ← hb_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij] }

lemma neg_form_hyp_ge_one {x y : X4} (hx : InModel .hyperbolic x) (hy : InModel .hyperbolic y) :
    1 ≤ -form .hyperbolic x y := by
  rcases hx with ⟨hxx, hx0⟩
  rcases hy with ⟨hyy, hy0⟩
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hxx hyy ⊢
  have hx1 : 1 ≤ x 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hy1 : 1 ≤ y 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have hlag : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 * y 0 - 1) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hnonneg : 0 ≤ x 0 * y 0 - 1 := by nlinarith
  nlinarith

lemma inModel_ne_zero {g : Geometry} {x : X4} (hx : InModel g x) : x ≠ 0 := by
  intro h0
  subst h0
  cases g with
  | spherical =>
    have h := hx
    simp [InModel, form] at h
  | hyperbolic =>
    have h := hx.1
    simp [form] at h

lemma tetra_coord_unique {g : Geometry} (T : Tetrahedron g) {a : Fin 4 → ℝ} {x : X4}
    (hx : ∑ j, a j • T.vertex j = x) (i : Fin 4) :
    a i = -form g (T.normal i) x := by
  have h := congrArg (form g (T.normal i)) hx
  rw [form_sum_right] at h
  simp only [form_smul_right, T.normal_pair, mul_ite, mul_neg, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  linarith

lemma tetra_coord_rep {g : Geometry} (T : Tetrahedron g) (x : X4) :
    ∑ i, (-form g (T.normal i) x) • T.vertex i = x := by
  let b := basisOfLinearIndependentOfCardEqFinrank T.independent (by simp [X4])
  have hb : ∑ j, b.repr x j • T.vertex j = x := by
    simpa [b] using b.sum_repr x
  have huniq : ∀ i, b.repr x i = -form g (T.normal i) x :=
    tetra_coord_unique T hb
  simpa [huniq] using hb

lemma mem_closedTetrahedron_iff {g : Geometry} (T : Tetrahedron g) (x : X4) :
    x ∈ closedTetrahedron T ↔ InModel g x ∧ ∀ i, form g (T.normal i) x ≤ 0 := by
  constructor
  · rintro ⟨hm, a, ha, rfl⟩
    refine ⟨hm, fun i => ?_⟩
    have h := tetra_coord_unique T (a := a) rfl i
    linarith [ha i]
  · rintro ⟨hm, hn⟩
    refine ⟨hm, fun i => -form g (T.normal i) x, fun i => by linarith [hn i], tetra_coord_rep T x⟩

lemma mem_openTetrahedron_iff {g : Geometry} (T : Tetrahedron g) (x : X4) :
    x ∈ openTetrahedron T ↔ InModel g x ∧ ∀ i, form g (T.normal i) x < 0 := by
  constructor
  · rintro ⟨hm, a, ha, rfl⟩
    refine ⟨hm, fun i => ?_⟩
    have h := tetra_coord_unique T (a := a) rfl i
    linarith [ha i]
  · rintro ⟨hm, hn⟩
    refine ⟨hm, fun i => -form g (T.normal i) x, fun i => by linarith [hn i], tetra_coord_rep T x⟩

lemma openTetrahedron_subset_closedTetrahedron {g : Geometry} (T : Tetrahedron g) :
    openTetrahedron T ⊆ closedTetrahedron T := by
  intro x hx
  rw [mem_openTetrahedron_iff] at hx
  rw [mem_closedTetrahedron_iff]
  exact ⟨hx.1, fun i => (hx.2 i).le⟩

lemma vertex_mem_closedTetrahedron {g : Geometry} (T : Tetrahedron g) (i : Fin 4) :
    T.vertex i ∈ closedTetrahedron T := by
  rw [mem_closedTetrahedron_iff]
  refine ⟨T.vertex_mem i, fun j => ?_⟩
  rw [T.normal_pair]
  split_ifs <;> norm_num

lemma openTetrahedron_nonempty {g : Geometry} (T : Tetrahedron g) :
    (openTetrahedron T).Nonempty := by
  let s : X4 := ∑ i : Fin 4, T.vertex i
  have hns : ∀ i : Fin 4, form g (T.normal i) s = -1 := by
    intro i
    simp [s, form_sum_right, T.normal_pair]
  have hs_ne : s ≠ 0 := by
    intro h0
    have := hns 0
    rw [h0, form_zero_right] at this
    norm_num at this
  cases g with
  | spherical =>
    have hpos : 0 < form .spherical s s := form_spherical_self_pos hs_ne
    let r := (Real.sqrt (form .spherical s s))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
    refine ⟨r • s, (mem_openTetrahedron_iff T _).mpr ⟨?_, fun i => ?_⟩⟩
    · simp only [InModel, form_smul_left, form_smul_right, r]
      have hsq : Real.sqrt (form .spherical s s) * Real.sqrt (form .spherical s s) =
          form .spherical s s := Real.mul_self_sqrt hpos.le
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      linarith
    · rw [form_smul_right, hns i]
      linarith
  | hyperbolic =>
    have hneg : form .hyperbolic s s ≤ -16 := by
      have hexp : form .hyperbolic s s =
          ∑ i : Fin 4, ∑ j : Fin 4, form .hyperbolic (T.vertex i) (T.vertex j) := by
        simp only [s, form_sum_left, form_sum_right]
        exact Finset.sum_comm
      rw [hexp]
      have hle : ∀ i j : Fin 4, form .hyperbolic (T.vertex i) (T.vertex j) ≤ -1 := fun i j => by
        linarith [neg_form_hyp_ge_one (T.vertex_mem i) (T.vertex_mem j)]
      calc
        ∑ i : Fin 4, ∑ j : Fin 4, form .hyperbolic (T.vertex i) (T.vertex j)
          ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (-1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
        _ = -16 := by norm_num
    have hpos : 0 < -form .hyperbolic s s := by linarith
    let r := (Real.sqrt (-form .hyperbolic s s))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
    have hs0 : 0 < s 0 := Finset.sum_pos (fun i _ => (T.vertex_mem i).2) Finset.univ_nonempty
    refine ⟨r • s, (mem_openTetrahedron_iff T _).mpr ⟨⟨?_, mul_pos hr hs0⟩, fun i => ?_⟩⟩
    · simp only [form_smul_left, form_smul_right, r]
      have hsq : Real.sqrt (-form .hyperbolic s s) * Real.sqrt (-form .hyperbolic s s) =
          -form .hyperbolic s s := Real.mul_self_sqrt hpos.le
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      linarith
    · rw [form_smul_right, hns i]
      linarith

lemma openTetrahedron_subset_of_closed_subset {g : Geometry} {S T : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    openTetrahedron S ⊆ openTetrahedron T := by
  intro x hx
  have hxc : x ∈ closedTetrahedron T := hsub (openTetrahedron_subset_closedTetrahedron S hx)
  rw [mem_closedTetrahedron_iff] at hxc
  rw [mem_openTetrahedron_iff] at hx ⊢
  refine ⟨hxc.1, fun i => lt_of_le_of_ne (hxc.2 i) ?_⟩
  intro hzero
  have hv_le : ∀ k : Fin 4, form g (T.normal i) (S.vertex k) ≤ 0 := fun k =>
    ((mem_closedTetrahedron_iff T _).mp (hsub (vertex_mem_closedTetrahedron S k))).2 i
  have hrep := congrArg (form g (T.normal i)) (tetra_coord_rep S x)
  rw [form_sum_right, hzero] at hrep
  have hall_zero : ∀ k : Fin 4, form g (T.normal i) (S.vertex k) = 0 := by
    by_contra! hne
    rcases hne with ⟨k0, hk0⟩
    have hk0_lt : form g (T.normal i) (S.vertex k0) < 0 := lt_of_le_of_ne (hv_le k0) hk0
    have hterm_neg : (-form g (S.normal k0) x) * form g (T.normal i) (S.vertex k0) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hx.2 k0]) hk0_lt
    have hsum_neg : ∑ k : Fin 4, form g (T.normal i) ((-form g (S.normal k) x) • S.vertex k) < 0 := by
      simp only [form_smul_right]
      exact Finset.sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2 k]) (hv_le k))
        ⟨k0, Finset.mem_univ k0, hterm_neg⟩
    linarith
  have hn_zero : T.normal i = 0 := by
    rw [← form_eq_zero_iff (g := g)]
    intro y
    rw [← tetra_coord_rep S y, form_sum_right g]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [form_smul_right, hall_zero k, mul_zero]
  have hpos := T.normal_pos i
  rw [hn_zero, form_zero_left] at hpos
  linarith

lemma mem_openTetrahedron_intrinsic {g : Geometry} (T : Tetrahedron g) (x : X4) :
    x ∈ openTetrahedron T ↔
      x ∈ closedTetrahedron T ∧
      ∀ y ∈ closedTetrahedron T, ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
        c • (x + ε • (x - y)) ∈ closedTetrahedron T := by
  constructor
  · intro hx
    refine ⟨openTetrahedron_subset_closedTetrahedron T hx, fun y hy => ?_⟩
    rw [mem_openTetrahedron_iff] at hx
    let z : ℝ → X4 := fun ε => x + ε • (x - y)
    have hz_cont : Continuous z := by fun_prop
    have hz0 : z 0 = x := by simp [z]
    have hev1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Fin 4, form g (T.normal i) (z ε) < 0 := by
      rw [Filter.eventually_all]
      intro i
      have hc : Continuous (fun ε => form g (T.normal i) (z ε)) :=
        (continuous_form_right g (T.normal i)).comp hz_cont
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [hz0] using hx.2 i))
    cases g with
    | spherical =>
      have hff : Continuous (fun ε => form .spherical (z ε) (z ε)) :=
        (continuous_form .spherical).comp (hz_cont.prodMk hz_cont)
      have hev2 : ∀ᶠ ε : ℝ in 𝓝 0, 0 < form .spherical (z ε) (z ε) :=
        hff.continuousAt.eventually (lt_mem_nhds (by
          have h : form .spherical x x = 1 := hx.1
          simp [hz0, h]))
      rcases Metric.eventually_nhds_iff.mp (hev1.and hev2) with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, by linarith, ?_⟩
      have hd : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      rcases hball hd with ⟨hn_lt, hpos⟩
      let c := (Real.sqrt (form .spherical (z (δ / 2)) (z (δ / 2))))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      refine ⟨c, hc_pos, (mem_closedTetrahedron_iff T _).mpr ⟨?_, fun i => ?_⟩⟩
      · simp only [InModel, form_smul_left, form_smul_right, c]
        have hsq := Real.mul_self_sqrt hpos.le
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
        linarith
      · rw [form_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hn_lt i).le
    | hyperbolic =>
      have hff : Continuous (fun ε => form .hyperbolic (z ε) (z ε)) :=
        (continuous_form .hyperbolic).comp (hz_cont.prodMk hz_cont)
      have hev2 : ∀ᶠ ε : ℝ in 𝓝 0, form .hyperbolic (z ε) (z ε) < 0 :=
        hff.continuousAt.eventually (gt_mem_nhds (by simp [hz0, hx.1.1]))
      have hev3 : ∀ᶠ ε : ℝ in 𝓝 0, 0 < z ε 0 :=
        ((continuous_apply 0).comp hz_cont).continuousAt.eventually (lt_mem_nhds (by simpa [hz0] using hx.1.2))
      rcases Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3)) with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, by linarith, ?_⟩
      have hd : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      rcases hball hd with ⟨hn_lt, hneg, hz0_pos⟩
      have hpos : 0 < -form .hyperbolic (z (δ / 2)) (z (δ / 2)) := by linarith
      let c := (Real.sqrt (-form .hyperbolic (z (δ / 2)) (z (δ / 2))))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      refine ⟨c, hc_pos, (mem_closedTetrahedron_iff T _).mpr ⟨⟨?_, mul_pos hc_pos hz0_pos⟩, fun i => ?_⟩⟩
      · simp only [form_smul_left, form_smul_right, c]
        have hsq := Real.mul_self_sqrt hpos.le
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
        linarith
      · rw [form_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hn_lt i).le
  · rintro ⟨hxc, hprop⟩
    rw [mem_closedTetrahedron_iff] at hxc
    rw [mem_openTetrahedron_iff]
    refine ⟨hxc.1, fun i => lt_of_le_of_ne (hxc.2 i) ?_⟩
    intro hzero
    rcases hprop (T.vertex i) (vertex_mem_closedTetrahedron T i) with ⟨ε, hε, c, hc, hmem⟩
    have hle := ((mem_closedTetrahedron_iff T _).mp hmem).2 i
    rw [form_smul_right, form_add_right, form_smul_right, form_sub_right, hzero,
      T.normal_pair i i, if_pos rfl] at hle
    nlinarith

lemma Congruent.refl {g : Geometry} (A : Tetrahedron g) : Congruent A A :=
  ⟨LinearEquiv.refl ℝ X4, fun _ _ => rfl, fun _ => Iff.rfl, Set.image_id _⟩

lemma Congruent.symm {g : Geometry} {A B : Tetrahedron g} (h : Congruent A B) : Congruent B A := by
  rcases h with ⟨L, hform, hmod, himg⟩
  refine ⟨L.symm, fun x y => ?_, fun x => ?_, ?_⟩
  · have := hform (L.symm x) (L.symm y)
    simpa using this.symm
  · have := (hmod (L.symm x)).symm
    rwa [L.apply_symm_apply] at this
  · rw [← himg]
    ext x
    simp

lemma Congruent.trans {g : Geometry} {A B C : Tetrahedron g}
    (h1 : Congruent A B) (h2 : Congruent B C) : Congruent A C := by
  rcases h1 with ⟨L1, hf1, hm1, hi1⟩
  rcases h2 with ⟨L2, hf2, hm2, hi2⟩
  refine ⟨L1.trans L2, fun x y => ?_, fun x => ?_, ?_⟩
  · simp [hf2, hf1]
  · exact (hm1 x).trans (hm2 (L1 x))
  · change (L2 ∘ L1) '' closedTetrahedron A = closedTetrahedron C
    rw [Set.image_comp, hi1, hi2]

def mapTetra {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y)
    (hmod : ∀ x, InModel g x ↔ InModel g (L x))
    (S : Tetrahedron g) : Tetrahedron g where
  vertex i := L (S.vertex i)
  vertex_mem i := (hmod _).mp (S.vertex_mem i)
  independent := LinearMap.linearIndependent_iff_of_injOn L.toLinearMap
    (fun x _ y _ hxy => L.injective hxy) |>.mpr S.independent
  normal i := L (S.normal i)
  normal_pos i := by rw [hform]; exact S.normal_pos i
  normal_pair i j := by rw [hform]; exact S.normal_pair i j

lemma closedTetrahedron_mapTetra {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y)
    (hmod : ∀ x, InModel g x ↔ InModel g (L x))
    (S : Tetrahedron g) :
    closedTetrahedron (mapTetra L hform hmod S) = L '' closedTetrahedron S := by
  ext y
  constructor
  · intro hy
    rw [mem_closedTetrahedron_iff] at hy
    refine ⟨L.symm y, (mem_closedTetrahedron_iff S _).mpr ⟨?_, fun i => ?_⟩, L.apply_symm_apply y⟩
    · exact (hmod (L.symm y)).mpr (by simpa using hy.1)
    · have h := hy.2 i
      change form g (L (S.normal i)) y ≤ 0 at h
      have h2 : form g (L (S.normal i)) (L (L.symm y)) ≤ 0 := by simpa using h
      rwa [hform] at h2
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedTetrahedron_iff] at hx ⊢
    refine ⟨(hmod x).mp hx.1, fun i => ?_⟩
    change form g (L (S.normal i)) (L x) ≤ 0
    rw [hform]
    exact hx.2 i

lemma openTetrahedron_image_of_closed_image {g : Geometry} {A B : Tetrahedron g}
    (L : X4 ≃ₗ[ℝ] X4) (himg : L '' closedTetrahedron A = closedTetrahedron B) :
    L '' openTetrahedron A = openTetrahedron B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_openTetrahedron_intrinsic] at hx ⊢
    refine ⟨by rw [← himg]; exact ⟨x, hx.1, rfl⟩, fun z hz => ?_⟩
    rw [← himg] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rcases hx.2 w hw with ⟨ε, hε, c, hc, hmem⟩
    refine ⟨ε, hε, c, hc, ?_⟩
    rw [← himg]
    refine ⟨c • (x + ε • (x - w)), hmem, ?_⟩
    rw [map_smul, map_add, map_smul, map_sub]
  · intro hy
    let x := L.symm y
    have hy_eq : L x = y := L.apply_symm_apply y
    refine ⟨x, ?_, hy_eq⟩
    rw [mem_openTetrahedron_intrinsic] at hy ⊢
    have hxc : x ∈ closedTetrahedron A := by
      have : L x ∈ L '' closedTetrahedron A := by rw [himg, hy_eq]; exact hy.1
      rcases this with ⟨x', hx', hx'eq⟩
      exact L.injective hx'eq ▸ hx'
    refine ⟨hxc, fun w hw => ?_⟩
    have hLw : L w ∈ closedTetrahedron B := by rw [← himg]; exact ⟨w, hw, rfl⟩
    rcases hy.2 (L w) hLw with ⟨ε, hε, c, hc, hmem⟩
    refine ⟨ε, hε, c, hc, ?_⟩
    rw [← hy_eq] at hmem
    have hmap : L (c • (x + ε • (x - w))) ∈ L '' closedTetrahedron A := by
      rw [himg, map_smul, map_add, map_smul, map_sub]
      exact hmem
    rcases hmap with ⟨u, hu, hueq⟩
    exact L.injective hueq ▸ hu

lemma congruent_mapTetra {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y)
    (hmod : ∀ x, InModel g x ↔ InModel g (L x))
    (S : Tetrahedron g) :
    Congruent S (mapTetra L hform hmod S) :=
  ⟨L, hform, hmod, (closedTetrahedron_mapTetra L hform hmod S).symm⟩

def transportPolyhedron {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y)
    (hmod : ∀ x, InModel g x ↔ InModel g (L x))
    (U : Polyhedron g) : Polyhedron g where
  count := U.count
  piece i := mapTetra L hform hmod (U.piece i)
  disjoint_interior i j hij := by
    dsimp only
    have hi := openTetrahedron_image_of_closed_image L
      (closedTetrahedron_mapTetra L hform hmod (U.piece i)).symm
    have hj := openTetrahedron_image_of_closed_image L
      (closedTetrahedron_mapTetra L hform hmod (U.piece j)).symm
    rw [← hi, ← hj]
    exact Set.disjoint_image_of_injective L.injective (U.disjoint_interior hij)

lemma region_transportPolyhedron {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y)
    (hmod : ∀ x, InModel g x ↔ InModel g (L x))
    (U : Polyhedron g) :
    region (transportPolyhedron L hform hmod U) = L '' region U := by
  simp only [region, transportPolyhedron, closedTetrahedron_mapTetra, Set.image_iUnion]

def baseOrigin : X4 := Fin.cons 1 0

lemma inModel_baseOrigin (g : Geometry) : InModel g baseOrigin := by
  cases g <;> simp [InModel, form, baseOrigin]

def householderMap (g : Geometry) (v : X4) : X4 →ₗ[ℝ] X4 where
  toFun x := -x + (2 * form g v x / form g v v) • v
  map_add' x y := by
    rw [form_add_right]
    ext k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    rw [form_smul_right]
    ext k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma householderMap_involutive {g : Geometry} {v : X4} (hv : form g v v ≠ 0) :
    Function.Involutive (householderMap g v) := by
  intro x
  have hfv : form g v (householderMap g v x) = form g v x := by
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, form_add_right,
      form_neg_right, form_smul_right]
    field_simp [hv]
    ring
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk] at hfv ⊢
  rw [hfv]
  ext k
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma householderMap_form {g : Geometry} {v : X4} (hv : form g v v ≠ 0) (x y : X4) :
    form g (householderMap g v x) (householderMap g v y) = form g x y := by
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk,
    form_add_left, form_add_right, form_neg_left, form_neg_right,
    form_smul_left, form_smul_right]
  rw [form_symm g x v]
  field_simp [hv]
  ring

lemma plus_baseOrigin_form_ne_zero (g : Geometry) {p : X4} (hp : InModel g p) (hp0 : 0 ≤ p 0) :
    form g (p + baseOrigin) (p + baseOrigin) ≠ 0 := by
  cases g with
  | spherical =>
    have hp_eq : form .spherical p p = 1 := hp
    have hpe : form .spherical p baseOrigin = p 0 := by simp [form, baseOrigin]
    have he : form .spherical baseOrigin baseOrigin = 1 := by simp [form, baseOrigin]
    have hden : form .spherical (p + baseOrigin) (p + baseOrigin) = 2 * (1 + p 0) := by
      simp only [form_add_left, form_add_right, hp_eq, form_symm .spherical baseOrigin p, hpe, he]
      ring
    linarith
  | hyperbolic =>
    have hp_eq : form .hyperbolic p p = -1 := hp.1
    have hpe : form .hyperbolic p baseOrigin = -p 0 := by simp [form, baseOrigin]
    have he : form .hyperbolic baseOrigin baseOrigin = -1 := by simp [form, baseOrigin]
    have hden : form .hyperbolic (p + baseOrigin) (p + baseOrigin) = -2 * (1 + p 0) := by
      simp only [form_add_left, form_add_right, hp_eq, form_symm .hyperbolic baseOrigin p, hpe, he]
      ring
    linarith

def moveOriginPos (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) : X4 ≃ₗ[ℝ] X4 :=
  LinearEquiv.ofInvolutive (householderMap g (p + baseOrigin))
    (householderMap_involutive (plus_baseOrigin_form_ne_zero g hp hp0))

lemma moveOriginPos_apply (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) (x : X4) :
    moveOriginPos g p hp hp0 x =
      -x + (2 * form g (p + baseOrigin) x / form g (p + baseOrigin) (p + baseOrigin)) • (p + baseOrigin) :=
  rfl

lemma moveOriginPos_involutive (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) (x : X4) :
    moveOriginPos g p hp hp0 (moveOriginPos g p hp hp0 x) = x :=
  householderMap_involutive (plus_baseOrigin_form_ne_zero g hp hp0) x

lemma moveOriginPos_baseOrigin (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) :
    moveOriginPos g p hp hp0 baseOrigin = p := by
  rw [moveOriginPos_apply]
  have h1p : 1 + p 0 ≠ 0 := by linarith
  have hratio : 2 * form g (p + baseOrigin) baseOrigin / form g (p + baseOrigin) (p + baseOrigin) = 1 := by
    cases g with
    | spherical =>
      have hp_eq : form .spherical p p = 1 := hp
      have hpe : form .spherical p baseOrigin = p 0 := by simp [form, baseOrigin]
      have he : form .spherical baseOrigin baseOrigin = 1 := by simp [form, baseOrigin]
      have hnum : form .spherical (p + baseOrigin) baseOrigin = 1 + p 0 := by
        simp only [form_add_left, hpe, he]; ring
      have hden : form .spherical (p + baseOrigin) (p + baseOrigin) = 2 * (1 + p 0) := by
        simp only [form_add_left, form_add_right, hp_eq, form_symm .spherical baseOrigin p, hpe, he]
        ring
      rw [hnum, hden]
      field_simp [h1p]
    | hyperbolic =>
      have hp_eq : form .hyperbolic p p = -1 := hp.1
      have hpe : form .hyperbolic p baseOrigin = -p 0 := by simp [form, baseOrigin]
      have he : form .hyperbolic baseOrigin baseOrigin = -1 := by simp [form, baseOrigin]
      have hnum : form .hyperbolic (p + baseOrigin) baseOrigin = -(1 + p 0) := by
        simp only [form_add_left, hpe, he]; ring
      have hden : form .hyperbolic (p + baseOrigin) (p + baseOrigin) = -2 * (1 + p 0) := by
        simp only [form_add_left, form_add_right, hp_eq, form_symm .hyperbolic baseOrigin p, hpe, he]
        ring
      rw [hnum, hden]
      field_simp [h1p]
  rw [hratio, one_smul]
  ext k
  simp [Pi.add_apply]

lemma moveOriginPos_form (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) (x y : X4) :
    form g (moveOriginPos g p hp hp0 x) (moveOriginPos g p hp hp0 y) = form g x y :=
  householderMap_form (plus_baseOrigin_form_ne_zero g hp hp0) x y

lemma moveOriginPos_inModel (g : Geometry) (p : X4) (hp : InModel g p) (hp0 : 0 ≤ p 0) (x : X4) :
    InModel g x ↔ InModel g (moveOriginPos g p hp hp0 x) := by
  cases g with
  | spherical =>
    simp [InModel, moveOriginPos_form .spherical p hp hp0]
  | hyperbolic =>
    have haux : ∀ z : X4, InModel .hyperbolic z → InModel .hyperbolic (moveOriginPos .hyperbolic p hp hp0 z) := by
      intro z hz
      have hff : form .hyperbolic (moveOriginPos .hyperbolic p hp hp0 z)
          (moveOriginPos .hyperbolic p hp hp0 z) = -1 := by
        rw [moveOriginPos_form]; exact hz.1
      refine ⟨hff, ?_⟩
      by_contra hle
      have hne0 : moveOriginPos .hyperbolic p hp hp0 z 0 ≠ 0 := by
        intro h0
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, hs0, hs1, hs2, h0, zero_mul, neg_zero, zero_add] at hff
        nlinarith [sq_nonneg (moveOriginPos .hyperbolic p hp hp0 z 1),
          sq_nonneg (moveOriginPos .hyperbolic p hp hp0 z 2),
          sq_nonneg (moveOriginPos .hyperbolic p hp hp0 z 3)]
      have hneg_mod : InModel .hyperbolic (-moveOriginPos .hyperbolic p hp hp0 z) := by
        refine ⟨?_, ?_⟩
        · rw [form_neg_left, form_neg_right, neg_neg, hff]
        · simp only [Pi.neg_apply]
          exact lt_of_le_of_ne (by linarith) (by intro h; exact hne0 (by linarith))
      have hv1 := neg_form_hyp_ge_one hp hz
      have hv2 := neg_form_hyp_ge_one (inModel_baseOrigin .hyperbolic) hz
      have hv3 := neg_form_hyp_ge_one hp hneg_mod
      have hv4 := neg_form_hyp_ge_one (inModel_baseOrigin .hyperbolic) hneg_mod
      let v := p + baseOrigin
      have hvv : form .hyperbolic v v ≠ 0 := plus_baseOrigin_form_ne_zero .hyperbolic hp hp0
      have hpres : form .hyperbolic v (moveOriginPos .hyperbolic p hp hp0 z) =
          form .hyperbolic v z := by
        rw [moveOriginPos_apply]
        change form .hyperbolic v (-z + (2 * form .hyperbolic v z / form .hyperbolic v v) • v) =
          form .hyperbolic v z
        rw [form_add_right, form_neg_right, form_smul_right]
        field_simp [hvv]
        ring
      have hpres2 : form .hyperbolic p (moveOriginPos .hyperbolic p hp hp0 z) +
          form .hyperbolic baseOrigin (moveOriginPos .hyperbolic p hp hp0 z) =
          form .hyperbolic p z + form .hyperbolic baseOrigin z := by
        simpa [v, form_add_left] using hpres
      rw [form_neg_right] at hv3 hv4
      linarith
    constructor
    · exact haux x
    · intro hx'
      have hinv := moveOriginPos_involutive .hyperbolic p hp hp0 x
      exact hinv ▸ haux _ hx'

def moveOrigin (g : Geometry) (p : X4) (hp : InModel g p) : X4 ≃ₗ[ℝ] X4 := by
  classical
  exact if hp0 : 0 ≤ p 0 then
    moveOriginPos g p hp hp0
  else
    have hsph : g = .spherical := by
      cases g with
      | spherical => rfl
      | hyperbolic => exfalso; exact hp0 hp.2.le
    let negMap : X4 ≃ₗ[ℝ] X4 := LinearEquiv.neg ℝ
    have hnp : InModel g (-p) := by
      subst hsph
      simpa [InModel, form_neg_left, form_neg_right] using hp
    have hnp0 : 0 ≤ (-p) 0 := by simp only [Pi.neg_apply]; linarith
    (moveOriginPos g (-p) hnp hnp0).trans negMap

lemma moveOrigin_baseOrigin (g : Geometry) (p : X4) (hp : InModel g p) :
    moveOrigin g p hp baseOrigin = p := by
  unfold moveOrigin
  split_ifs with hp0
  · exact moveOriginPos_baseOrigin g p hp hp0
  · simp [moveOriginPos_baseOrigin]

lemma moveOrigin_form (g : Geometry) (p : X4) (hp : InModel g p) (x y : X4) :
    form g (moveOrigin g p hp x) (moveOrigin g p hp y) = form g x y := by
  unfold moveOrigin
  split_ifs with hp0
  · exact moveOriginPos_form g p hp hp0 x y
  · simp [form_neg_left, form_neg_right, moveOriginPos_form]

lemma moveOrigin_inModel (g : Geometry) (p : X4) (hp : InModel g p) (x : X4) :
    InModel g x ↔ InModel g (moveOrigin g p hp x) := by
  unfold moveOrigin
  split_ifs with hp0
  · exact moveOriginPos_inModel g p hp hp0 x
  · have hsph : g = .spherical := by
      cases g with
      | spherical => rfl
      | hyperbolic => exfalso; exact hp0 hp.2.le
    subst hsph
    simp [InModel, form_neg_left, form_neg_right, moveOriginPos_form]

/-! ### Section 2: 4D Radial Cone Volume in Ambient Four-Space -/

def coneSet4 (S : Set X4) : Set X4 :=
  {y : X4 | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ x ∈ S, t • x = y}

def coneVol (S : Set X4) : ℝ≥0∞ :=
  volume (coneSet4 S)

lemma coneSet4_image_linear {L : X4 ≃ₗ[ℝ] X4} (S : Set X4) :
    L '' coneSet4 S = coneSet4 (L '' S) := by
  ext y
  constructor
  · rintro ⟨z, ⟨t, ht, x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, L x, ⟨x, hx, rfl⟩, (L.map_smul t x).symm⟩
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t • x, ⟨t, ht, x, hx, rfl⟩, L.map_smul t x⟩

lemma coneSet4_iUnion {ι : Type*} (F : ι → Set X4) :
    coneSet4 (⋃ i, F i) = ⋃ i, coneSet4 (F i) := by
  ext y
  simp only [coneSet4, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, x, ⟨i, hx⟩, rfl⟩
    exact ⟨i, t, ht, x, hx, rfl⟩
  · rintro ⟨i, t, ht, x, hx, rfl⟩
    exact ⟨t, ht, x, ⟨i, hx⟩, rfl⟩

lemma coneSet4_mono {A B : Set X4} (h : A ⊆ B) : coneSet4 A ⊆ coneSet4 B := by
  rintro y ⟨t, ht, x, hx, rfl⟩
  exact ⟨t, ht, x, h hx, rfl⟩

lemma smul_inModel_inj {g : Geometry} {t1 t2 : ℝ} {x1 x2 : X4}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hx1 : InModel g x1) (hx2 : InModel g x2)
    (heq : t1 • x1 = t2 • x2) : t1 = t2 ∧ x1 = x2 := by
  have hf := congrArg (fun z => form g z z) heq
  simp only [form_smul_left, form_smul_right] at hf
  have ht_eq : t1 = t2 := by
    cases g with
    | spherical =>
      have h1 : form .spherical x1 x1 = 1 := hx1
      have h2 : form .spherical x2 x2 = 1 := hx2
      rw [h1, h2] at hf
      nlinarith
    | hyperbolic =>
      rw [hx1.1, hx2.1] at hf
      nlinarith
  subst ht_eq
  refine ⟨rfl, ?_⟩
  ext k
  have hk := congrFun heq k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ (ne_of_gt ht1) hk

lemma abs_det_of_preserves_form {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y) :
    |LinearMap.det L.toLinearMap| = 1 := by
  let sgn : Fin 4 → ℝ := fun i =>
    match g with
    | .spherical => 1
    | .hyperbolic => if i = 0 then -1 else 1
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal sgn
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hform_std : ∀ i j : Fin 4, form g (Pi.single i 1) (Pi.single j 1) = J i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> cases g <;>
      simp [form, Fin.sum_univ_three, Pi.single_apply, J, sgn]
  have hform_vec : ∀ x y : X4, form g x y = ∑ i : Fin 4, ∑ j : Fin 4, x i * J i j * y j := by
    intro x y
    have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ j : Fin 4, y j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, hy, form_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [form_smul_left, form_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_smul_right, hform_std]
    ring
  have hM_apply : ∀ (i j : Fin 4), L (Pi.single j 1) i = M i j := by
    intro i j
    simp [M, LinearMap.toMatrix'_apply]
  have hmat : M.transpose * J * M = J := by
    ext i j
    have hij := hform (Pi.single i 1) (Pi.single j 1)
    rw [hform_std, hform_vec] at hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM_apply] at hij ⊢
    calc
      ∑ k : Fin 4, (∑ l : Fin 4, M l i * J l k) * M k j
        = ∑ l : Fin 4, ∑ k : Fin 4, M l i * J l k * M k j := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      _ = J i j := hij
  have hdetJ : Matrix.det J ≠ 0 := by
    cases g <;> simp [J, Matrix.det_diagonal, sgn]
  have hdet_eq : Matrix.det M * Matrix.det J * Matrix.det M = Matrix.det J := by
    calc
      Matrix.det M * Matrix.det J * Matrix.det M
        = Matrix.det (M.transpose * J * M) := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      _ = Matrix.det J := by rw [hmat]
  have hsq : (Matrix.det M) ^ 2 = 1 := by
    apply mul_right_cancel₀ hdetJ
    linear_combination hdet_eq
  have hMdet : LinearMap.det L.toLinearMap = Matrix.det M := by
    simp [M]
  rw [hMdet]
  rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]

lemma coneVol_image_congruent_map {g : Geometry} (L : X4 ≃ₗ[ℝ] X4)
    (hform : ∀ x y, form g (L x) (L y) = form g x y) (S : Set X4) :
    coneVol (L '' S) = coneVol S := by
  simp only [coneVol, ← coneSet4_image_linear]
  change volume (L.toLinearMap '' coneSet4 S) = volume (coneSet4 S)
  rw [Measure.addHaar_image_linearMap, abs_det_of_preserves_form L hform]
  simp

lemma coneSet4_closedTetrahedron_eq {g : Geometry} (T : Tetrahedron g) :
    coneSet4 (closedTetrahedron T) =
      match g with
      | .spherical =>
          {y : X4 | 0 < form .spherical y y ∧ form .spherical y y ≤ 1 ∧
            ∀ i : Fin 4, form .spherical (T.normal i) y ≤ 0}
      | .hyperbolic =>
          {y : X4 | form .hyperbolic y y < 0 ∧ -1 ≤ form .hyperbolic y y ∧ 0 < y 0 ∧
            ∀ i : Fin 4, form .hyperbolic (T.normal i) y ≤ 0} := by
  cases g with
  | spherical =>
    ext y
    simp only [coneSet4, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, x, hx, rfl⟩
      rw [mem_closedTetrahedron_iff] at hx
      have hxx : form .spherical x x = 1 := hx.1
      have hyy : form .spherical (t • x) (t • x) = t ^ 2 := by
        rw [form_smul_left, form_smul_right, hxx]; ring
      refine ⟨by rw [hyy]; exact sq_pos_of_pos ht0, by rw [hyy]; nlinarith, fun i => ?_⟩
      rw [form_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht0.le (hx.2 i)
    · rintro ⟨hpos, hle1, hn⟩
      let t := Real.sqrt (form .spherical y y)
      have ht0 : 0 < t := Real.sqrt_pos.mpr hpos
      have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hle1
      refine ⟨t, ⟨ht0, ht1⟩, t⁻¹ • y, (mem_closedTetrahedron_iff T _).mpr ⟨?_, fun i => ?_⟩,
        smul_inv_smul₀ (ne_of_gt ht0) y⟩
      · simp only [InModel, form_smul_left, form_smul_right, t]
        have hsq := Real.mul_self_sqrt hpos.le
        field_simp [ne_of_gt ht0]
        linarith
      · rw [form_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (hn i)
  | hyperbolic =>
    ext y
    simp only [coneSet4, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, x, hx, rfl⟩
      rw [mem_closedTetrahedron_iff] at hx
      have hyy : form .hyperbolic (t • x) (t • x) = -(t ^ 2) := by
        rw [form_smul_left, form_smul_right, hx.1.1]; ring
      refine ⟨by rw [hyy]; linarith [sq_pos_of_pos ht0], by rw [hyy]; nlinarith,
        mul_pos ht0 hx.1.2, fun i => ?_⟩
      rw [form_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht0.le (hx.2 i)
    · rintro ⟨hneg, hge, hy0, hn⟩
      have hpos : 0 < -form .hyperbolic y y := by linarith
      let t := Real.sqrt (-form .hyperbolic y y)
      have ht0 : 0 < t := Real.sqrt_pos.mpr hpos
      have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      refine ⟨t, ⟨ht0, ht1⟩, t⁻¹ • y, (mem_closedTetrahedron_iff T _).mpr ⟨⟨?_, ?_⟩, fun i => ?_⟩,
        smul_inv_smul₀ (ne_of_gt ht0) y⟩
      · simp only [form_smul_left, form_smul_right, t]
        have hsq := Real.mul_self_sqrt hpos.le
        field_simp [ne_of_gt ht0]
        linarith
      · exact mul_pos (inv_pos.mpr ht0) hy0
      · rw [form_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (hn i)

lemma measurableSet_coneSet4_closedTetrahedron {g : Geometry} (T : Tetrahedron g) :
    MeasurableSet (coneSet4 (closedTetrahedron T)) := by
  rw [coneSet4_closedTetrahedron_eq]
  cases g with
  | spherical =>
    have hf : Continuous (fun y : X4 => form .spherical y y) :=
      (continuous_form .spherical).comp (continuous_id.prodMk continuous_id)
    have h1 : MeasurableSet {y : X4 | 0 < form .spherical y y} :=
      (isOpen_lt continuous_const hf).measurableSet
    have h2 : MeasurableSet {y : X4 | form .spherical y y ≤ 1} :=
      (isClosed_le hf continuous_const).measurableSet
    have h3 : MeasurableSet {y : X4 | ∀ i : Fin 4, form .spherical (T.normal i) y ≤ 0} := by
      have heq : {y : X4 | ∀ i : Fin 4, form .spherical (T.normal i) y ≤ 0} =
          ⋂ i : Fin 4, {y : X4 | form .spherical (T.normal i) y ≤ 0} := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        (isClosed_le (continuous_form_right .spherical (T.normal i)) continuous_const).measurableSet
    convert h1.inter (h2.inter h3) using 1
    ext y; simp
  | hyperbolic =>
    have hf : Continuous (fun y : X4 => form .hyperbolic y y) :=
      (continuous_form .hyperbolic).comp (continuous_id.prodMk continuous_id)
    have h1 : MeasurableSet {y : X4 | form .hyperbolic y y < 0} :=
      (isOpen_lt hf continuous_const).measurableSet
    have h2 : MeasurableSet {y : X4 | -1 ≤ form .hyperbolic y y} :=
      (isClosed_le continuous_const hf).measurableSet
    have h3 : MeasurableSet {y : X4 | 0 < y 0} :=
      (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
    have h4 : MeasurableSet {y : X4 | ∀ i : Fin 4, form .hyperbolic (T.normal i) y ≤ 0} := by
      have heq : {y : X4 | ∀ i : Fin 4, form .hyperbolic (T.normal i) y ≤ 0} =
          ⋂ i : Fin 4, {y : X4 | form .hyperbolic (T.normal i) y ≤ 0} := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        (isClosed_le (continuous_form_right .hyperbolic (T.normal i)) continuous_const).measurableSet
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext y; simp

lemma closedTetrahedron_hyp_x0_le (T : Tetrahedron .hyperbolic) {x : X4}
    (hx : x ∈ closedTetrahedron T) : x 0 ≤ ∑ i, T.vertex i 0 := by
  rcases hx with ⟨hm, a, ha, rfl⟩
  have hexp : form .hyperbolic (∑ i, a i • T.vertex i) (∑ j, a j • T.vertex j) =
      ∑ i, ∑ j, a i * a j * form .hyperbolic (T.vertex i) (T.vertex j) := by
    rw [form_symm, form_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [form_smul_right, form_symm, form_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_smul_right]
    ring
  have h1 : ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) = 1 := by
    have h := hm.1
    have hneg : ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) =
        -(∑ i, ∑ j, a i * a j * form .hyperbolic (T.vertex i) (T.vertex j)) := by
      simp [← Finset.sum_neg_distrib]
    linarith
  have hsq : (∑ i, a i) ^ 2 ≤ 1 := by
    calc
      (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j * 1 := by
        simp only [sq, Fintype.sum_mul_sum, mul_one]
      _ ≤ ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (neg_form_hyp_ge_one (T.vertex_mem i) (T.vertex_mem j)) (mul_nonneg (ha i) (ha j))
      _ = 1 := h1
  have hsum_nonneg : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hsum_le : ∑ i, a i ≤ 1 := by nlinarith
  have hai_le : ∀ i, a i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans hsum_le
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hv0 : 0 ≤ T.vertex i 0 := (T.vertex_mem i).2.le
  nlinarith [hai_le i]

lemma coneVol_lt_top {g : Geometry} (T : Tetrahedron g) :
    coneVol (closedTetrahedron T) < ⊤ := by
  cases g with
  | spherical =>
    have hsub : coneSet4 (closedTetrahedron T) ⊆ Metric.closedBall (0 : X4) 1 := by
      rintro y ⟨t, ⟨ht0, ht1⟩, x, hx, rfl⟩
      have hxx : form .spherical x x = 1 := hx.1
      have hsum : ∑ k : Fin 4, (x k) ^ 2 = 1 := by
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, Fin.sum_univ_four, hs0, hs1, hs2, sq] at hxx ⊢
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      have hk : (x k) ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k)
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
      have hxk : |x k| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith
    exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : X4) 1).measure_lt_top
  | hyperbolic =>
    let M : ℝ := ∑ i, T.vertex i 0
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (T.vertex_mem i).2.le
    have hsub : coneSet4 (closedTetrahedron T) ⊆ Metric.closedBall (0 : X4) M := by
      rintro y ⟨t, ⟨ht0, ht1⟩, x, hx, rfl⟩
      have hx0 : x 0 ≤ M := closedTetrahedron_hyp_x0_le T hx
      have hxx := hx.1.1
      have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
      have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
      simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hxx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
      intro k
      have hk : (x k) ^ 2 ≤ M ^ 2 := by
        fin_cases k
        · change (x 0) ^ 2 ≤ M ^ 2; nlinarith [hx.1.2]
        · change (x 1) ^ 2 ≤ M ^ 2; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), hx.1.2]
        · change (x 2) ^ 2 ≤ M ^ 2; nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), hx.1.2]
        · change (x 3) ^ 2 ≤ M ^ 2; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), hx.1.2]
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
      have hxk : |x k| ≤ M := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith
    exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : X4) M).measure_lt_top

lemma coneVol_pos {g : Geometry} (T : Tetrahedron g) :
    0 < coneVol (closedTetrahedron T) := by
  rcases openTetrahedron_nonempty T with ⟨x0, hx0⟩
  rw [mem_openTetrahedron_iff] at hx0
  cases g with
  | spherical =>
    let U : Set X4 := {y : X4 | 0 < form .spherical y y ∧ form .spherical y y < 1 ∧
      ∀ i : Fin 4, form .spherical (T.normal i) y < 0}
    have hU_open : IsOpen U := by
      have hf : Continuous (fun y : X4 => form .spherical y y) :=
        (continuous_form .spherical).comp (continuous_id.prodMk continuous_id)
      have heq : U = {y | 0 < form .spherical y y} ∩ ({y | form .spherical y y < 1} ∩
          ⋂ i : Fin 4, {y | form .spherical (T.normal i) y < 0}) := by ext; simp [U]
      rw [heq]
      exact (isOpen_lt continuous_const hf).inter ((isOpen_lt hf continuous_const).inter
        (isOpen_iInter_of_finite fun i =>
          isOpen_lt (continuous_form_right .spherical (T.normal i)) continuous_const))
    have hU_ne : U.Nonempty := by
      refine ⟨(1 / 2 : ℝ) • x0, ?_, ?_, fun i => ?_⟩
      · have h : form .spherical x0 x0 = 1 := hx0.1
        rw [form_smul_left, form_smul_right, h]; norm_num
      · have h : form .spherical x0 x0 = 1 := hx0.1
        rw [form_smul_left, form_smul_right, h]; norm_num
      · rw [form_smul_right]; linarith [hx0.2 i]
    have hU_sub : U ⊆ coneSet4 (closedTetrahedron T) := by
      rw [coneSet4_closedTetrahedron_eq]
      rintro y ⟨h1, h2, h3⟩
      exact ⟨h1, h2.le, fun i => (h3 i).le⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hU_open.measure_ne_zero volume hU_ne))
      (measure_mono hU_sub)
  | hyperbolic =>
    let U : Set X4 := {y : X4 | form .hyperbolic y y < 0 ∧ -1 < form .hyperbolic y y ∧ 0 < y 0 ∧
      ∀ i : Fin 4, form .hyperbolic (T.normal i) y < 0}
    have hU_open : IsOpen U := by
      have hf : Continuous (fun y : X4 => form .hyperbolic y y) :=
        (continuous_form .hyperbolic).comp (continuous_id.prodMk continuous_id)
      have heq : U = {y | form .hyperbolic y y < 0} ∩ ({y | -1 < form .hyperbolic y y} ∩
          ({y | 0 < y 0} ∩ ⋂ i : Fin 4, {y | form .hyperbolic (T.normal i) y < 0})) := by
        ext; simp [U]
      rw [heq]
      exact (isOpen_lt hf continuous_const).inter ((isOpen_lt continuous_const hf).inter
        ((isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_iInter_of_finite fun i =>
            isOpen_lt (continuous_form_right .hyperbolic (T.normal i)) continuous_const)))
    have hU_ne : U.Nonempty := by
      refine ⟨(1 / 2 : ℝ) • x0, ?_, ?_, ?_, fun i => ?_⟩
      · rw [form_smul_left, form_smul_right, hx0.1.1]; norm_num
      · rw [form_smul_left, form_smul_right, hx0.1.1]; norm_num
      · simp only [Pi.smul_apply, smul_eq_mul]; linarith [hx0.1.2]
      · rw [form_smul_right]; linarith [hx0.2 i]
    have hU_sub : U ⊆ coneSet4 (closedTetrahedron T) := by
      rw [coneSet4_closedTetrahedron_eq]
      rintro y ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2.le, h3, fun i => (h4 i).le⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hU_open.measure_ne_zero volume hU_ne))
      (measure_mono hU_sub)

lemma volume_form_hyperplane_eq_zero {g : Geometry} {n : X4} (hn : n ≠ 0) :
    volume {y : X4 | form g n y = 0} = 0 := by
  have heq : {y : X4 | form g n y = 0} = ↑(LinearMap.ker (formLinear g n)) := rfl
  rw [heq]
  apply Measure.addHaar_submodule volume
  intro htop
  apply hn
  rw [← form_eq_zero_iff (g := g)]
  intro y
  have hy : y ∈ LinearMap.ker (formLinear g n) := by rw [htop]; trivial
  exact hy

def vol4 {g : Geometry} (T : Tetrahedron g) : ℝ :=
  (coneVol (closedTetrahedron T)).toReal

lemma vol4_pos {g : Geometry} (T : Tetrahedron g) : 0 < vol4 T :=
  ENNReal.toReal_pos (ne_of_gt (coneVol_pos T)) (ne_of_lt (coneVol_lt_top T))

lemma vol4_congruent {g : Geometry} {A B : Tetrahedron g} (h : Congruent A B) :
    vol4 A = vol4 B := by
  rcases h with ⟨L, hform, _, himg⟩
  simp only [vol4, ← himg, coneVol_image_congruent_map L hform]

lemma aedisjoint_coneSet4_polyhedron {g : Geometry} (P : Polyhedron g)
    {i j : Fin P.count} (hij : i ≠ j) :
    AEDisjoint volume (coneSet4 (closedTetrahedron (P.piece i)))
      (coneSet4 (closedTetrahedron (P.piece j))) := by
  change volume (coneSet4 (closedTetrahedron (P.piece i)) ∩
    coneSet4 (closedTetrahedron (P.piece j))) = 0
  have hsub : coneSet4 (closedTetrahedron (P.piece i)) ∩
      coneSet4 (closedTetrahedron (P.piece j)) ⊆
      (⋃ m : Fin 4, {y : X4 | form g ((P.piece i).normal m) y = 0}) ∪
      (⋃ m : Fin 4, {y : X4 | form g ((P.piece j).normal m) y = 0}) := by
    rintro y ⟨⟨t1, ht1, x1, hx1, rfl⟩, ⟨t2, ht2, x2, hx2, heq⟩⟩
    obtain ⟨rfl, rfl⟩ := smul_inModel_inj ht1.1 ht2.1 hx1.1 hx2.1 heq.symm
    by_cases hio : x1 ∈ openTetrahedron (P.piece i)
    · have hjo : x1 ∉ openTetrahedron (P.piece j) :=
        Set.disjoint_left.mp (P.disjoint_interior hij) hio
      rw [mem_closedTetrahedron_iff] at hx2
      rw [mem_openTetrahedron_iff] at hjo
      have hex : ∃ m : Fin 4, form g ((P.piece j).normal m) x1 = 0 := by
        by_contra! hall
        exact hjo ⟨hx2.1, fun m => lt_of_le_of_ne (hx2.2 m) (hall m)⟩
      rcases hex with ⟨m, hm⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨m, ?_⟩)
      change form g ((P.piece j).normal m) (t1 • x1) = 0
      rw [form_smul_right, hm, mul_zero]
    · rw [mem_closedTetrahedron_iff] at hx1
      rw [mem_openTetrahedron_iff] at hio
      have hex : ∃ m : Fin 4, form g ((P.piece i).normal m) x1 = 0 := by
        by_contra! hall
        exact hio ⟨hx1.1, fun m => lt_of_le_of_ne (hx1.2 m) (hall m)⟩
      rcases hex with ⟨m, hm⟩
      refine Or.inl (Set.mem_iUnion.mpr ⟨m, ?_⟩)
      change form g ((P.piece i).normal m) (t1 • x1) = 0
      rw [form_smul_right, hm, mul_zero]
  have hni : ∀ m : Fin 4, (P.piece i).normal m ≠ 0 := by
    intro m h0
    have := (P.piece i).normal_pos m
    rw [h0, form_zero_left] at this; linarith
  have hnj : ∀ m : Fin 4, (P.piece j).normal m ≠ 0 := by
    intro m h0
    have := (P.piece j).normal_pos m
    rw [h0, form_zero_left] at this; linarith
  exact measure_mono_null hsub (measure_union_null
    (measure_iUnion_null fun m => volume_form_hyperplane_eq_zero (hni m))
    (measure_iUnion_null fun m => volume_form_hyperplane_eq_zero (hnj m)))

lemma vol4_subdiv {g : Geometry} (T : Tetrahedron g) (U : Polyhedron g)
    (hU : region U = closedTetrahedron T) :
    vol4 T = ∑ i : Fin U.count, vol4 (U.piece i) := by
  have hcone : coneVol (closedTetrahedron T) =
      ∑ i : Fin U.count, coneVol (closedTetrahedron (U.piece i)) := by
    rw [← hU]
    simp only [coneVol, region, coneSet4_iUnion]
    have heq : (⋃ i : Fin U.count, coneSet4 (closedTetrahedron (U.piece i))) =
        ⋃ i ∈ (Finset.univ : Finset (Fin U.count)), coneSet4 (closedTetrahedron (U.piece i)) := by
      ext; simp
    rw [heq, measure_biUnion_finset₀]
    · intro i _ j _ hij
      exact aedisjoint_coneSet4_polyhedron U hij
    · intro i _
      exact (measurableSet_coneSet4_closedTetrahedron (U.piece i)).nullMeasurableSet
  simp only [vol4]
  rw [hcone, ENNReal.toReal_sum]
  intro i _
  exact ne_of_lt (coneVol_lt_top (U.piece i))


/-! ### Section 3: Simplices, Ambient Gnomonic Chart, and Beltrami-Klein Prototype Bounds -/

def closedSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {u | ∃ b : Fin (d + 1) → ℝ, (∀ k, 0 ≤ b k) ∧ ∑ k, b k = 1 ∧ ∑ k, b k • p k = u}

def openSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {u | ∃ b : Fin (d + 1) → ℝ, (∀ k, 0 < b k) ∧ ∑ k, b k = 1 ∧ ∑ k, b k • p k = u}

lemma openSimplex_subset_closedSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) :
    openSimplex d p ⊆ closedSimplex d p := by
  rintro u ⟨b, hb, hsum, rfl⟩
  exact ⟨b, fun k => (hb k).le, hsum, rfl⟩

lemma vertex_mem_closedSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) (k : Fin (d + 1)) :
    p k ∈ closedSimplex d p := by
  refine ⟨Pi.single k 1, fun i => ?_, ?_, ?_⟩
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

lemma isCompact_closedSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) :
    IsCompact (closedSimplex d p) := by
  let box : Set (Fin (d + 1) → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  let std : Set (Fin (d + 1) → ℝ) := box ∩ {b | ∑ k, b k = 1}
  have hstd_compact : IsCompact std :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  have heq : closedSimplex d p = (fun b : Fin (d + 1) → ℝ => ∑ k, b k • p k) '' std := by
    ext u
    simp only [closedSimplex, Set.mem_ofPred_eq, Set.mem_image, std, box, Set.mem_inter_iff,
      Set.mem_univ_pi, Set.mem_Icc]
    constructor
    · rintro ⟨b, hb0, hsum, rfl⟩
      refine ⟨b, ⟨fun k => ⟨hb0 k, ?_⟩, hsum⟩, rfl⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun i _ => hb0 i) (Finset.mem_univ k)
    · rintro ⟨b, ⟨hb, hsum⟩, rfl⟩
      exact ⟨b, fun k => (hb k).1, hsum, rfl⟩
  rw [heq]
  exact hstd_compact.image (by fun_prop)

lemma isClosed_closedSimplex (d : ℕ) (p : Fin (d + 1) → (Fin d → ℝ)) :
    IsClosed (closedSimplex d p) :=
  (isCompact_closedSimplex d p).isClosed

def baryCoord {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0))
    (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let B := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  Fin.cons (1 - ∑ j : Fin d, B.coord j (u - p 0)) (fun j => B.coord j (u - p 0))

lemma baryCoord_sum {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) (u : Fin d → ℝ) :
    ∑ k, baryCoord p hp u k = 1 := by
  simp [baryCoord, Fin.sum_univ_succ]

lemma baryCoord_comb {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) (u : Fin d → ℝ) :
    ∑ k, baryCoord p hp u k • p k = u := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let B := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  have hB : ∑ j : Fin d, B.coord j (u - p 0) • (p j.succ - p 0) = u - p 0 := by
    simpa [B, Module.Basis.coord_apply] using B.sum_repr (u - p 0)
  rw [Fin.sum_univ_succ]
  have hsub : ∀ c : Fin d → ℝ,
      (1 - ∑ j : Fin d, c j) • p 0 + ∑ j : Fin d, c j • p j.succ =
        p 0 + ∑ j : Fin d, c j • (p j.succ - p 0) := by
    intro c
    ext m
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  change (1 - ∑ j : Fin d, B.coord j (u - p 0)) • p 0 +
      ∑ j : Fin d, B.coord j (u - p 0) • p j.succ = u
  rw [hsub, hB, add_sub_cancel]

lemma baryCoord_unique {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0))
    {b : Fin (d + 1) → ℝ} {u : Fin d → ℝ}
    (hsum : ∑ k, b k = 1) (hcomb : ∑ k, b k • p k = u) :
    b = baryCoord p hp u := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let B := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  have hb0 : b 0 = 1 - ∑ j : Fin d, b j.succ := by
    rw [Fin.sum_univ_succ] at hsum; linarith
  have hdiff : ∑ j : Fin d, b j.succ • B j = u - p 0 := by
    rw [Fin.sum_univ_succ, hb0] at hcomb
    have hsub : (1 - ∑ j : Fin d, b j.succ) • p 0 + ∑ j : Fin d, b j.succ • p j.succ =
        p 0 + ∑ j : Fin d, b j.succ • (p j.succ - p 0) := by
      ext m
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hsub] at hcomb
    have h1 : ∑ j : Fin d, b j.succ • (p j.succ - p 0) = u - p 0 := eq_sub_of_add_eq' hcomb
    simpa [B] using h1
  have hcoord : ∀ j : Fin d, b j.succ = B.coord j (u - p 0) := by
    intro j
    rw [← hdiff, map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    have hite : ∀ x : Fin d, b x.succ * (if x = j then (1 : ℝ) else 0) =
        if x = j then b x.succ else 0 := fun x => by split_ifs <;> ring
    simp_rw [hite]
    simp
  ext k
  refine Fin.cases ?_ ?_ k
  · change b 0 = 1 - ∑ j : Fin d, B.coord j (u - p 0)
    simp [hb0, hcoord]
  · intro j
    exact hcoord j

lemma continuous_baryCoord {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) (k : Fin (d + 1)) :
    Continuous (fun u => baryCoord p hp u k) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let B := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  have hc : ∀ j : Fin d, Continuous (fun u : Fin d → ℝ => B.coord j (u - p 0)) := fun j =>
    (B.coord j).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  refine Fin.cases ?_ ?_ k
  · change Continuous (fun u => 1 - ∑ j : Fin d, B.coord j (u - p 0))
    exact continuous_const.sub (continuous_finsetSum _ fun j _ => hc j)
  · intro j
    exact hc j

lemma mem_closedSimplex_iff_baryCoord {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) (u : Fin d → ℝ) :
    u ∈ closedSimplex d p ↔ ∀ k, 0 ≤ baryCoord p hp u k := by
  constructor
  · rintro ⟨b, hb, hsum, rfl⟩
    rw [← baryCoord_unique p hp hsum rfl]
    exact hb
  · intro hb
    exact ⟨baryCoord p hp u, hb, baryCoord_sum p hp u, baryCoord_comb p hp u⟩

lemma mem_openSimplex_iff_baryCoord {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) (u : Fin d → ℝ) :
    u ∈ openSimplex d p ↔ ∀ k, 0 < baryCoord p hp u k := by
  constructor
  · rintro ⟨b, hb, hsum, rfl⟩
    rw [← baryCoord_unique p hp hsum rfl]
    exact hb
  · intro hb
    exact ⟨baryCoord p hp u, hb, baryCoord_sum p hp u, baryCoord_comb p hp u⟩

lemma openSimplex_eq_interior {d : ℕ} [NeZero d] (p : Fin (d + 1) → (Fin d → ℝ))
    (hp : LinearIndependent ℝ (fun j : Fin d => p j.succ - p 0)) :
    openSimplex d p = interior (closedSimplex d p) := by
  apply Set.Subset.antisymm
  · have hopen : IsOpen (openSimplex d p) := by
      have heq : openSimplex d p = ⋂ k : Fin (d + 1), {u | 0 < baryCoord p hp u k} := by
        ext u; simp [mem_openSimplex_iff_baryCoord p hp]
      rw [heq]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_baryCoord p hp k)
    exact interior_maximal (openSimplex_subset_closedSimplex d p) hopen
  · intro u hu
    rw [mem_openSimplex_iff_baryCoord p hp]
    let c0 : ℝ := ((d : ℝ) + 1)⁻¹
    have hc0 : 0 < c0 := by dsimp [c0]; positivity
    have hsum_c0 : ∑ _k : Fin (d + 1), c0 = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, c0]
      exact mul_inv_cancel₀ (by positivity)
    let uc : Fin d → ℝ := ∑ k, c0 • p k
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨δ, hδ, hball⟩
    let ε : ℝ := δ / (2 * (‖u - uc‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    let v : Fin d → ℝ := u + ε • (u - uc)
    have hv_ball : v ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : v - u = ε • (u - uc) := by simp [v]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have hpos_den : 0 < 2 * (‖u - uc‖ + 1) := by positivity
      calc
        δ / (2 * (‖u - uc‖ + 1)) * ‖u - uc‖
          ≤ δ / (2 * (‖u - uc‖ + 1)) * (‖u - uc‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = δ / 2 := by field_simp [ne_of_gt hpos_den]
        _ < δ := by linarith
    have hv_mem : v ∈ closedSimplex d p := hball hv_ball
    rw [mem_closedSimplex_iff_baryCoord p hp] at hv_mem
    have haff : baryCoord p hp v = fun k => (1 + ε) * baryCoord p hp u k - ε * c0 := by
      symm
      apply baryCoord_unique p hp
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          baryCoord_sum p hp u, hsum_c0]
        ring
      · simp_rw [sub_smul, mul_smul]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, baryCoord_comb p hp u]
        change (1 + ε) • u - ε • uc = u + ε • (u - uc)
        rw [add_smul, one_smul, smul_sub]
        abel
    intro k
    have hvk := hv_mem k
    rw [haff] at hvk
    dsimp only at hvk
    have h1ε : 0 < 1 + ε := by linarith
    have hprod : ε * c0 ≤ (1 + ε) * baryCoord p hp u k := by linarith
    have hpos_lhs : 0 < ε * c0 := mul_pos hε hc0
    nlinarith

/-! ### Ambient Gnomonic Chart on `T : Tetrahedron g` -/

def stdSimplex3 : Set X3 :=
  {u : X3 | (∀ j : Fin 3, 0 ≤ u j) ∧ ∑ j : Fin 3, u j ≤ 1}

def openStdSimplex3 : Set X3 :=
  {u : X3 | (∀ j : Fin 3, 0 < u j) ∧ ∑ j : Fin 3, u j < 1}

def stdVert3 : Fin 4 → X3 :=
  Fin.cons 0 (fun j => Pi.single j 1)

lemma closedSimplex_stdVert3 : closedSimplex 3 stdVert3 = stdSimplex3 := by
  ext u
  simp only [closedSimplex, stdSimplex3, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, hsum, rfl⟩
    have hu : ∀ j : Fin 3, (∑ k : Fin 4, b k • stdVert3 k) j = b j.succ := by
      intro j
      rw [Fin.sum_univ_succ]
      simp [stdVert3, Finset.sum_apply, Pi.single_apply]
    refine ⟨fun j => by rw [hu j]; exact hb j.succ, ?_⟩
    simp_rw [hu]
    rw [Fin.sum_univ_succ] at hsum
    linarith [hb 0]
  · rintro ⟨hu0, husum⟩
    refine ⟨Fin.cons (1 - ∑ j : Fin 3, u j) u, ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp; linarith
      · intro j; simp [hu0 j]
    · simp [Fin.sum_univ_succ]
    · ext j
      rw [Fin.sum_univ_succ]
      simp [stdVert3, Finset.sum_apply, Pi.single_apply]

lemma openStdSimplex3_eq_interior : openStdSimplex3 = interior stdSimplex3 := by
  have hind : LinearIndependent ℝ (fun j : Fin 3 => stdVert3 j.succ - stdVert3 0) := by
    have heq : (fun j : Fin 3 => stdVert3 j.succ - stdVert3 0) = fun j => Pi.single j (1 : ℝ) := by
      ext j m; simp [stdVert3]
    rw [heq]
    exact Pi.linearIndependent_single_one (Fin 3) ℝ
  rw [← closedSimplex_stdVert3, ← openSimplex_eq_interior stdVert3 hind]
  ext u
  simp only [openStdSimplex3, openSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu0, husum⟩
    refine ⟨Fin.cons (1 - ∑ j : Fin 3, u j) u, ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp; linarith
      · intro j; simp [hu0 j]
    · simp [Fin.sum_univ_succ]
    · ext j
      rw [Fin.sum_univ_succ]
      simp [stdVert3, Finset.sum_apply, Pi.single_apply]
  · rintro ⟨b, hb, hsum, rfl⟩
    have hu : ∀ j : Fin 3, (∑ k : Fin 4, b k • stdVert3 k) j = b j.succ := by
      intro j
      rw [Fin.sum_univ_succ]
      simp [stdVert3, Finset.sum_apply, Pi.single_apply]
    refine ⟨fun j => by rw [hu j]; exact hb j.succ, ?_⟩
    simp_rw [hu]
    rw [Fin.sum_univ_succ] at hsum
    linarith [hb 0]

def wVec {g : Geometry} (T : Tetrahedron g) : X4 :=
  -∑ i : Fin 4, T.normal i

lemma form_wVec_eq_sum {g : Geometry} (T : Tetrahedron g) (x : X4) :
    form g (wVec T) x = ∑ i : Fin 4, (-form g (T.normal i) x) := by
  simp [wVec, form_neg_left, form_sum_left, Finset.sum_neg_distrib]

lemma form_wVec_vertex {g : Geometry} (T : Tetrahedron g) (j : Fin 4) :
    form g (wVec T) (T.vertex j) = 1 := by
  rw [form_wVec_eq_sum]
  simp [T.normal_pair]

lemma form_wVec_pos {g : Geometry} (T : Tetrahedron g) {x : X4}
    (hx : x ∈ closedTetrahedron T) : 0 < form g (wVec T) x := by
  have hx' := (mem_closedTetrahedron_iff T x).mp hx
  rw [form_wVec_eq_sum]
  have hnonneg : ∀ i : Fin 4, 0 ≤ -form g (T.normal i) x := fun i => by linarith [hx'.2 i]
  by_contra hle
  have hall0 : ∀ i : Fin 4, -form g (T.normal i) x = 0 := by
    intro i
    have hle0 : ∑ k : Fin 4, (-form g (T.normal k) x) ≤ 0 := by linarith
    have hi := (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)).trans hle0
    linarith [hnonneg i]
  have hx0 : x = 0 := by
    rw [← tetra_coord_rep T x]
    simp [hall0]
  exact inModel_ne_zero hx'.1 hx0

def chart {g : Geometry} (T : Tetrahedron g) (x : X4) : X3 :=
  fun j => (-form g (T.normal j.succ) x) / form g (wVec T) x

def affLift {g : Geometry} (T : Tetrahedron g) (u : X3) : X4 :=
  (1 - ∑ j : Fin 3, u j) • T.vertex 0 + ∑ j : Fin 3, u j • T.vertex j.succ

lemma affLift_eq_sum {g : Geometry} (T : Tetrahedron g) (u : X3) :
    affLift T u = ∑ i : Fin 4, (Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin 3, u j) u i) • T.vertex i := by
  rw [Fin.sum_univ_succ]
  rfl

lemma affLift_affine_comb {g : Geometry} (T : Tetrahedron g) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (p : ι → X3) (hsum : ∑ r ∈ s, c r = 1) :
    affLift T (∑ r ∈ s, c r • p r) = ∑ r ∈ s, c r • affLift T (p r) := by
  ext m
  simp only [affLift, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (1 - ∑ j : Fin 3, ∑ r ∈ s, c r * p r j) * T.vertex 0 m =
      ∑ r ∈ s, c r * ((1 - ∑ j : Fin 3, p r j) * T.vertex 0 m) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h2 : 1 - ∑ r ∈ s, c r * ∑ j : Fin 3, p r j =
        ∑ r ∈ s, c r * (1 - ∑ j : Fin 3, p r j) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h2 : (∑ j : Fin 3, (∑ r ∈ s, c r * p r j) * T.vertex j.succ m) =
      ∑ r ∈ s, c r * (∑ j : Fin 3, p r j * T.vertex j.succ m) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma form_normal_affLift {g : Geometry} (T : Tetrahedron g) (u : X3) (i : Fin 4) :
    -form g (T.normal i) (affLift T u) = Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin 3, u j) u i := by
  rw [affLift_eq_sum]
  exact (tetra_coord_unique T rfl i).symm

lemma form_wVec_affLift {g : Geometry} (T : Tetrahedron g) (u : X3) :
    form g (wVec T) (affLift T u) = 1 := by
  rw [form_wVec_eq_sum]
  simp_rw [form_normal_affLift]
  simp [Fin.sum_univ_succ]

lemma chart_affLift {g : Geometry} (T : Tetrahedron g) (u : X3) :
    chart T (affLift T u) = u := by
  ext j
  simp [chart, form_normal_affLift, form_wVec_affLift]

lemma affLift_chart {g : Geometry} (T : Tetrahedron g) {x : X4}
    (hw : form g (wVec T) x ≠ 0) :
    affLift T (chart T x) = (form g (wVec T) x)⁻¹ • x := by
  let s := form g (wVec T) x
  have h0 : 1 - ∑ j : Fin 3, chart T x j = (-form g (T.normal 0) x) / s := by
    have hsum : s = -form g (T.normal 0) x + ∑ j : Fin 3, (-form g (T.normal j.succ) x) := by
      have hs := form_wVec_eq_sum T x
      rw [Fin.sum_univ_succ] at hs
      exact hs
    simp only [chart, ← Finset.sum_div]
    have hs_ne : s ≠ 0 := hw
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hs_ne]
    dsimp [s] at hsum ⊢
    linarith
  change affLift T (chart T x) = s⁻¹ • x
  rw [affLift_eq_sum]
  conv_rhs => rw [← tetra_coord_rep T x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ ?_ i
  · simp [h0, div_eq_inv_mul, mul_smul]
  · intro j
    simp [chart, s, div_eq_inv_mul, mul_smul]

def normScale (g : Geometry) (q : X4) : ℝ :=
  match g with
  | .spherical => (Real.sqrt (form .spherical q q))⁻¹
  | .hyperbolic => (Real.sqrt (-form .hyperbolic q q))⁻¹

def unChart {g : Geometry} (T : Tetrahedron g) (u : X3) : X4 :=
  normScale g (affLift T u) • affLift T u

lemma affLift_mem_cone {g : Geometry} (T : Tetrahedron g) {u : X3} (hu : u ∈ stdSimplex3) :
    (match g with
     | .spherical => 0 < form .spherical (affLift T u) (affLift T u)
     | .hyperbolic => form .hyperbolic (affLift T u) (affLift T u) < 0 ∧ 0 < affLift T u 0) ∧
    0 < normScale g (affLift T u) ∧
    InModel g (unChart T u) := by
  let b : Fin 4 → ℝ := Fin.cons (1 - ∑ j : Fin 3, u j) u
  have hb0 : ∀ i : Fin 4, 0 ≤ b i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [b]; linarith [hu.2]
    · intro j; simp [b, hu.1 j]
  have hbsum : ∑ i : Fin 4, b i = 1 := by simp [b, Fin.sum_univ_succ]
  cases g with
  | spherical =>
    have hne : affLift T u ≠ 0 := by
      intro h0
      have := form_wVec_affLift T u
      rw [h0, form_zero_right] at this
      norm_num at this
    have hpos : 0 < form .spherical (affLift T u) (affLift T u) := form_spherical_self_pos hne
    have hns : 0 < normScale .spherical (affLift T u) := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
    refine ⟨hpos, hns, ?_⟩
    simp only [InModel, unChart, normScale, form_smul_left, form_smul_right]
    have hsq := Real.mul_self_sqrt hpos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    linarith
  | hyperbolic =>
    have hff : form .hyperbolic (affLift T u) (affLift T u) ≤ -1 := by
      rw [affLift_eq_sum]
      change form .hyperbolic (∑ i, b i • T.vertex i) (∑ j, b j • T.vertex j) ≤ -1
      rw [form_sum_left]
      have hexp : ∑ i : Fin 4, form .hyperbolic (b i • T.vertex i) (∑ j, b j • T.vertex j) =
          ∑ i : Fin 4, ∑ j : Fin 4, b i * b j * form .hyperbolic (T.vertex i) (T.vertex j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [form_smul_left, form_sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [form_smul_right]; ring
      rw [hexp]
      have hle : ∑ i : Fin 4, ∑ j : Fin 4, b i * b j * form .hyperbolic (T.vertex i) (T.vertex j) ≤
          ∑ i : Fin 4, ∑ j : Fin 4, b i * b j * (-1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : form .hyperbolic (T.vertex i) (T.vertex j) ≤ -1 := by
          linarith [neg_form_hyp_ge_one (T.vertex_mem i) (T.vertex_mem j)]
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (hb0 i) (hb0 j))
      have hsum1 : ∑ i : Fin 4, ∑ j : Fin 4, b i * b j * (-1) = -(∑ i : Fin 4, b i) ^ 2 := by
        simp only [mul_neg, mul_one, Finset.sum_neg_distrib, sq, Fintype.sum_mul_sum]
      rw [hbsum] at hsum1
      linarith
    have hneg : form .hyperbolic (affLift T u) (affLift T u) < 0 := by linarith
    have hu0_pos : 0 < affLift T u 0 := by
      rw [affLift_eq_sum]
      change 0 < (∑ i : Fin 4, b i • T.vertex i) 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hv_ge1 : ∀ i : Fin 4, 1 ≤ T.vertex i 0 := by
        intro i
        have hi := (T.vertex_mem i).1
        have hip := (T.vertex_mem i).2
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hi
        nlinarith [sq_nonneg (T.vertex i 1), sq_nonneg (T.vertex i 2), sq_nonneg (T.vertex i 3)]
      have hge : ∑ i : Fin 4, b i * 1 ≤ ∑ i : Fin 4, b i * T.vertex i 0 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_ge1 i) (hb0 i)
      simp only [mul_one] at hge
      linarith [hbsum]
    have hpos_neg : 0 < -form .hyperbolic (affLift T u) (affLift T u) := by linarith
    have hns : 0 < normScale .hyperbolic (affLift T u) := inv_pos.mpr (Real.sqrt_pos.mpr hpos_neg)
    refine ⟨⟨hneg, hu0_pos⟩, hns, ⟨?_, mul_pos hns hu0_pos⟩⟩
    simp only [unChart, normScale, form_smul_left, form_smul_right]
    have hsq := Real.mul_self_sqrt hpos_neg.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos_neg)]
    linarith

lemma chart_mem_stdSimplex3 {g : Geometry} (T : Tetrahedron g) {x : X4}
    (hx : x ∈ closedTetrahedron T) : chart T x ∈ stdSimplex3 := by
  have hs : 0 < form g (wVec T) x := form_wVec_pos T hx
  have hx' := (mem_closedTetrahedron_iff T x).mp hx
  refine ⟨fun j => div_nonneg (by linarith [hx'.2 j.succ]) hs.le, ?_⟩
  have hsum : form g (wVec T) x =
      -form g (T.normal 0) x + ∑ j : Fin 3, (-form g (T.normal j.succ) x) := by
    have h := form_wVec_eq_sum T x
    rw [Fin.sum_univ_succ] at h
    exact h
  simp only [chart, ← Finset.sum_div]
  rw [div_le_one hs]
  linarith [hx'.2 0]

lemma unChart_mem_closedTetrahedron {g : Geometry} (T : Tetrahedron g) {u : X3}
    (hu : u ∈ stdSimplex3) : unChart T u ∈ closedTetrahedron T := by
  rcases affLift_mem_cone T hu with ⟨_, hns, hmod⟩
  rw [mem_closedTetrahedron_iff]
  refine ⟨hmod, fun i => ?_⟩
  simp only [unChart, form_smul_right]
  have hni := form_normal_affLift T u i
  have hbi : 0 ≤ Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin 3, u j) u i := by
    refine Fin.cases ?_ ?_ i
    · simp; linarith [hu.2]
    · intro j; simp [hu.1 j]
  nlinarith

lemma chart_unChart {g : Geometry} (T : Tetrahedron g) {u : X3}
    (hu : u ∈ stdSimplex3) : chart T (unChart T u) = u := by
  rcases affLift_mem_cone T hu with ⟨_, hns, _⟩
  ext j
  simp only [chart, unChart, form_smul_right, form_wVec_affLift, mul_one]
  have hne : normScale g (affLift T u) ≠ 0 := ne_of_gt hns
  have hnj := form_normal_affLift T u j.succ
  simp only [Fin.cons_succ] at hnj
  field_simp [hne]
  linarith

lemma unChart_chart {g : Geometry} (T : Tetrahedron g) {x : X4}
    (hx : x ∈ closedTetrahedron T) : unChart T (chart T x) = x := by
  have hs : 0 < form g (wVec T) x := form_wVec_pos T hx
  have haff := affLift_chart T (ne_of_gt hs)
  have hm := ((mem_closedTetrahedron_iff T x).mp hx).1
  simp only [unChart, haff]
  have hns : normScale g ((form g (wVec T) x)⁻¹ • x) = form g (wVec T) x := by
    cases g with
    | spherical =>
      have hxx : form .spherical x x = 1 := hm
      simp only [normScale, form_smul_left, form_smul_right, hxx, mul_one, ← sq]
      rw [Real.sqrt_sq (inv_nonneg.mpr hs.le), inv_inv]
    | hyperbolic =>
      simp only [normScale, form_smul_left, form_smul_right, hm.1, mul_neg, mul_one, neg_neg, ← sq]
      rw [Real.sqrt_sq (inv_nonneg.mpr hs.le), inv_inv]
  rw [hns, smul_inv_smul₀ (ne_of_gt hs)]

lemma continuousOn_unChart {g : Geometry} (T : Tetrahedron g) :
    ContinuousOn (unChart T) stdSimplex3 := by
  have haff : Continuous (affLift T) := by unfold affLift; fun_prop
  have hsc : ContinuousOn (fun u => normScale g (affLift T u)) stdSimplex3 := by
    cases g with
    | spherical =>
      simp only [normScale]
      have hf : Continuous (fun u : X3 => Real.sqrt (form .spherical (affLift T u) (affLift T u))) :=
        Real.continuous_sqrt.comp ((continuous_form .spherical).comp (haff.prodMk haff))
      exact hf.continuousOn.inv₀ fun u hu => ne_of_gt (Real.sqrt_pos.mpr (affLift_mem_cone T hu).1)
    | hyperbolic =>
      simp only [normScale]
      have hf : Continuous (fun u : X3 => Real.sqrt (-form .hyperbolic (affLift T u) (affLift T u))) :=
        Real.continuous_sqrt.comp ((continuous_form .hyperbolic).comp (haff.prodMk haff)).neg
      exact hf.continuousOn.inv₀ fun u hu => by
        have hneg := (affLift_mem_cone T hu).1.1
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  exact hsc.smul haff.continuousOn

def subchartPoly {g : Geometry} (T S : Tetrahedron g) : Set X3 :=
  {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) ≤ 0}

lemma subchartPoly_subset_stdSimplex3 {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    subchartPoly T S ⊆ stdSimplex3 := by
  intro u hu
  have hrep := tetra_coord_rep S (affLift T u)
  have hv_le : ∀ k i : Fin 4, form g (T.normal i) (S.vertex k) ≤ 0 := fun k i =>
    ((mem_closedTetrahedron_iff T _).mp (hsub (vertex_mem_closedTetrahedron S k))).2 i
  have hni : ∀ i : Fin 4, form g (T.normal i) (affLift T u) ≤ 0 := by
    intro i
    rw [← hrep, form_sum_right]
    refine Finset.sum_nonpos fun k _ => ?_
    rw [form_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hu k]) (hv_le k i)
  refine ⟨fun j => ?_, ?_⟩
  · have := form_normal_affLift T u j.succ
    simp only [Fin.cons_succ] at this
    linarith [hni j.succ]
  · have := form_normal_affLift T u 0
    simp only [Fin.cons_zero] at this
    linarith [hni 0]

lemma chart_image_closedTetrahedron {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    chart T '' closedTetrahedron S = subchartPoly T S := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxT := hsub hx
    have hs : 0 < form g (wVec T) x := form_wVec_pos T hxT
    have haff := affLift_chart T (ne_of_gt hs)
    have hxS := (mem_closedTetrahedron_iff S x).mp hx
    intro k
    rw [haff, form_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (hxS.2 k)
  · intro hu
    have hu_std := subchartPoly_subset_stdSimplex3 hsub hu
    rcases affLift_mem_cone T hu_std with ⟨_, hns, hmod⟩
    refine ⟨unChart T u, (mem_closedTetrahedron_iff S _).mpr ⟨hmod, fun k => ?_⟩,
      chart_unChart T hu_std⟩
    rw [unChart, form_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hns.le (hu k)

lemma unChart_image_subchartPoly {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    unChart T '' subchartPoly T S = closedTetrahedron S := by
  rw [← chart_image_closedTetrahedron hsub]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [unChart_chart T (hsub hy)]
  · intro hx
    exact ⟨chart T x, ⟨x, hx, rfl⟩, unChart_chart T (hsub hx)⟩

lemma chart_image_openTetrahedron {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    chart T '' openTetrahedron S =
      {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) < 0} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxT := hsub (openTetrahedron_subset_closedTetrahedron S hx)
    have hs : 0 < form g (wVec T) x := form_wVec_pos T hxT
    have haff := affLift_chart T (ne_of_gt hs)
    have hxS := (mem_openTetrahedron_iff S x).mp hx
    intro k
    rw [haff, form_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) (hxS.2 k)
  · intro hu
    have hu_poly : u ∈ subchartPoly T S := fun k => (hu k).le
    have hu_std := subchartPoly_subset_stdSimplex3 hsub hu_poly
    rcases affLift_mem_cone T hu_std with ⟨_, hns, hmod⟩
    refine ⟨unChart T u, (mem_openTetrahedron_iff S _).mpr ⟨hmod, fun k => ?_⟩,
      chart_unChart T hu_std⟩
    rw [unChart, form_smul_right]
    exact mul_neg_of_pos_of_neg hns (hu k)

lemma interior_subchartPoly {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    interior (subchartPoly T S) =
      {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) < 0} := by
  have haff_cont : Continuous (affLift T) := by unfold affLift; fun_prop
  apply Set.Subset.antisymm
  · rcases openTetrahedron_nonempty S with ⟨x0, hx0⟩
    have hu0 : chart T x0 ∈ {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) < 0} := by
      rw [← chart_image_openTetrahedron hsub]
      exact ⟨x0, hx0, rfl⟩
    let u0 := chart T x0
    intro u hu
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨δ, hδ, hball⟩
    let ε : ℝ := δ / (2 * (‖u - u0‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    let v : X3 := u + ε • (u - u0)
    have hv_ball : v ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : v - u = ε • (u - u0) := by simp [v]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have hpos_den : 0 < 2 * (‖u - u0‖ + 1) := by positivity
      calc
        δ / (2 * (‖u - u0‖ + 1)) * ‖u - u0‖
          ≤ δ / (2 * (‖u - u0‖ + 1)) * (‖u - u0‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = δ / 2 := by field_simp [ne_of_gt hpos_den]
        _ < δ := by linarith
    have hv_mem : v ∈ subchartPoly T S := hball hv_ball
    have haff_v : affLift T v = (1 + ε) • affLift T u - ε • affLift T u0 := by
      have hv_eq : v = ∑ r : Fin 2, (![1 + ε, -ε] r) • (![u, u0] r) := by
        ext j
        simp [v, Fin.sum_univ_two]
        ring
      rw [hv_eq, affLift_affine_comb T Finset.univ (![1 + ε, -ε]) (![u, u0])
        (by simp [Fin.sum_univ_two])]
      simp [Fin.sum_univ_two, neg_smul, sub_eq_add_neg]
    intro k
    have hvk := hv_mem k
    rw [haff_v, form_sub_right, form_smul_right, form_smul_right] at hvk
    have hu0k : form g (S.normal k) (affLift T u0) < 0 := hu0 k
    have hprod : (1 + ε) * form g (S.normal k) (affLift T u) ≤
        ε * form g (S.normal k) (affLift T u0) := by linarith
    have hrhs_neg : ε * form g (S.normal k) (affLift T u0) < 0 := mul_neg_of_pos_of_neg hε hu0k
    have h1ε : 0 < 1 + ε := by linarith
    nlinarith
  · have hopen : IsOpen {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) < 0} := by
      have heq : {u : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T u) < 0} =
          ⋂ k : Fin 4, {u : X3 | form g (S.normal k) (affLift T u) < 0} := by ext; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt ((continuous_form_right g (S.normal k)).comp haff_cont) continuous_const
    exact interior_maximal (fun u hu k => (hu k).le) hopen

lemma closure_interior_subchartPoly {g : Geometry} {T S : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    closure (interior (subchartPoly T S)) = subchartPoly T S := by
  have haff_cont : Continuous (affLift T) := by unfold affLift; fun_prop
  have hclosed : IsClosed (subchartPoly T S) := by
    have heq : subchartPoly T S =
        ⋂ k : Fin 4, {u : X3 | form g (S.normal k) (affLift T u) ≤ 0} := by ext; simp [subchartPoly]
    rw [heq]
    exact isClosed_iInter fun k =>
      isClosed_le ((continuous_form_right g (S.normal k)).comp haff_cont) continuous_const
  apply Set.Subset.antisymm (closure_minimal interior_subset hclosed)
  rcases openTetrahedron_nonempty S with ⟨x0, hx0⟩
  have hu0 : chart T x0 ∈ interior (subchartPoly T S) := by
    rw [interior_subchartPoly hsub, ← chart_image_openTetrahedron hsub]
    exact ⟨x0, hx0, rfl⟩
  let u0 := chart T x0
  intro u hu
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let t : ℝ := min (1 / 2) (δ / (2 * (‖u0 - u‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v : X3 := (1 - t) • u + t • u0
  refine ⟨v, ?_, ?_⟩
  · rw [interior_subchartPoly hsub] at hu0 ⊢
    have hv_eq : v = ∑ r : Fin 2, (![1 - t, t] r) • (![u, u0] r) := by
      ext j; simp [v, Fin.sum_univ_two]
    have hv_aff : affLift T v = (1 - t) • affLift T u + t • affLift T u0 := by
      rw [hv_eq, affLift_affine_comb T Finset.univ (![1 - t, t]) (![u, u0])
        (by simp [Fin.sum_univ_two])]
      simp [Fin.sum_univ_two]
    intro k
    rw [hv_aff, form_add_right, form_smul_right, form_smul_right]
    have h1 : (1 - t) * form g (S.normal k) (affLift T u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (hu k)
    have h2 : t * form g (S.normal k) (affLift T u0) < 0 :=
      mul_neg_of_pos_of_neg ht_pos (hu0 k)
    linarith
  · rw [dist_comm, dist_eq_norm]
    have hdiff : v - u = t • (u0 - u) := by
      ext j; simp [v]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hle : t ≤ δ / (2 * (‖u0 - u‖ + 1)) := min_le_right _ _
    have hpos_den : 0 < 2 * (‖u0 - u‖ + 1) := by positivity
    calc
      t * ‖u0 - u‖ ≤ δ / (2 * (‖u0 - u‖ + 1)) * (‖u0 - u‖ + 1) :=
        mul_le_mul hle (by linarith) (norm_nonneg _) (div_pos hδ hpos_den).le
      _ = δ / 2 := by field_simp [ne_of_gt hpos_den]
      _ < δ := by linarith

def liftSimplex {g : Geometry} (T : Tetrahedron g) (p : Fin 4 → X3)
    (hp_mem : ∀ k, p k ∈ stdSimplex3)
    (hp_ind : LinearIndependent ℝ (fun j : Fin 3 => p j.succ - p 0)) : Tetrahedron g :=
  mkTetrahedron (fun k => unChart T (p k))
    (fun k => (affLift_mem_cone T (hp_mem k)).2.2)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let d : Fin 4 → ℝ := fun k => c k * normScale g (affLift T (p k))
      have hd_zero : ∑ k : Fin 4, d k • affLift T (p k) = 0 := by
        simpa [d, unChart, mul_smul] using hc
      have hd_sum : ∑ k : Fin 4, d k = 0 := by
        have hw := congrArg (form g (wVec T)) hd_zero
        simpa [form_sum_right, form_smul_right, form_wVec_affLift, form_zero_right] using hw
      have hd0 : d 0 = -∑ j : Fin 3, d j.succ := by
        rw [Fin.sum_univ_succ] at hd_sum; linarith
      have hp_comb : ∑ j : Fin 3, d j.succ • (p j.succ - p 0) = 0 := by
        ext m
        have hm := congrArg (fun z => -form g (T.normal m.succ) z) hd_zero
        rw [form_zero_right, neg_zero, form_sum_right, ← Finset.sum_neg_distrib] at hm
        have hm2 : ∑ k : Fin 4, d k * (-form g (T.normal m.succ) (affLift T (p k))) = 0 := by
          rw [← hm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [form_smul_right]
          ring
        simp_rw [form_normal_affLift, Fin.cons_succ] at hm2
        rw [Fin.sum_univ_succ, hd0] at hm2
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.zero_apply]
        linarith
      have hdj : ∀ j : Fin 3, d j.succ = 0 := Fintype.linearIndependent_iff.mp hp_ind _ hp_comb
      have hd_all : ∀ k : Fin 4, d k = 0 := by
        intro k
        refine Fin.cases ?_ hdj k
        simp [hd0, hdj]
      intro k
      have hns_pos := (affLift_mem_cone T (hp_mem k)).2.1
      exact (mul_eq_zero.mp (hd_all k)).resolve_right (ne_of_gt hns_pos))

lemma liftSimplex_closedTetrahedron_subset {g : Geometry} (T : Tetrahedron g) (p : Fin 4 → X3)
    (hp_mem : ∀ k, p k ∈ stdSimplex3)
    (hp_ind : LinearIndependent ℝ (fun j : Fin 3 => p j.succ - p 0)) :
    closedTetrahedron (liftSimplex T p hp_mem hp_ind) ⊆ closedTetrahedron T := by
  rintro x ⟨hm, a, ha, rfl⟩
  rw [mem_closedTetrahedron_iff]
  refine ⟨hm, fun i => ?_⟩
  rw [form_sum_right]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [form_smul_right]
  have hvk : (liftSimplex T p hp_mem hp_ind).vertex k ∈ closedTetrahedron T :=
    unChart_mem_closedTetrahedron T (hp_mem k)
  exact mul_nonpos_of_nonneg_of_nonpos (ha k) (((mem_closedTetrahedron_iff T _).mp hvk).2 i)

lemma liftSimplex_normal_affLift {g : Geometry} (T : Tetrahedron g) (p : Fin 4 → X3)
    (hp_mem : ∀ k, p k ∈ stdSimplex3)
    (hp_ind : LinearIndependent ℝ (fun j : Fin 3 => p j.succ - p 0))
    (u : X3) (k : Fin 4) :
    -form g ((liftSimplex T p hp_mem hp_ind).normal k) (affLift T u) =
      baryCoord p hp_ind u k * (normScale g (affLift T (p k)))⁻¹ := by
  let S := liftSimplex T p hp_mem hp_ind
  have hu_eq : u = ∑ r : Fin 4, baryCoord p hp_ind u r • p r := (baryCoord_comb p hp_ind u).symm
  have haff : affLift T u =
      ∑ r : Fin 4, (baryCoord p hp_ind u r * (normScale g (affLift T (p r)))⁻¹) • S.vertex r := by
    conv_lhs => rw [hu_eq]
    rw [affLift_affine_comb T Finset.univ _ p (baryCoord_sum p hp_ind u)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hns : normScale g (affLift T (p r)) ≠ 0 :=
      ne_of_gt (affLift_mem_cone T (hp_mem r)).2.1
    change baryCoord p hp_ind u r • affLift T (p r) =
      (baryCoord p hp_ind u r * (normScale g (affLift T (p r)))⁻¹) •
        (normScale g (affLift T (p r)) • affLift T (p r))
    rw [smul_smul]
    congr 1
    field_simp [hns]
  exact (tetra_coord_unique S haff.symm k).symm

lemma closedTetrahedron_liftSimplex {g : Geometry} (T : Tetrahedron g) (p : Fin 4 → X3)
    (hp_mem : ∀ k, p k ∈ stdSimplex3)
    (hp_ind : LinearIndependent ℝ (fun j : Fin 3 => p j.succ - p 0)) :
    closedTetrahedron (liftSimplex T p hp_mem hp_ind) = unChart T '' closedSimplex 3 p := by
  let S := liftSimplex T p hp_mem hp_ind
  have hsub := liftSimplex_closedTetrahedron_subset T p hp_mem hp_ind
  rw [← unChart_image_subchartPoly hsub]
  congr 1
  ext u
  rw [mem_closedSimplex_iff_baryCoord p hp_ind]
  simp only [subchartPoly, Set.mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  have hrel := liftSimplex_normal_affLift T p hp_mem hp_ind u k
  have hns : 0 < (normScale g (affLift T (p k)))⁻¹ :=
    inv_pos.mpr (affLift_mem_cone T (hp_mem k)).2.1
  constructor
  · intro hle
    have hnonneg : 0 ≤ baryCoord p hp_ind u k * (normScale g (affLift T (p k)))⁻¹ := by linarith
    exact nonneg_of_mul_nonneg_left hnonneg hns
  · intro hnonneg
    have hprod : 0 ≤ baryCoord p hp_ind u k * (normScale g (affLift T (p k)))⁻¹ :=
      mul_nonneg hnonneg hns.le
    linarith

lemma openTetrahedron_liftSimplex {g : Geometry} (T : Tetrahedron g) (p : Fin 4 → X3)
    (hp_mem : ∀ k, p k ∈ stdSimplex3)
    (hp_ind : LinearIndependent ℝ (fun j : Fin 3 => p j.succ - p 0)) :
    openTetrahedron (liftSimplex T p hp_mem hp_ind) = unChart T '' openSimplex 3 p := by
  let S := liftSimplex T p hp_mem hp_ind
  have hsub := liftSimplex_closedTetrahedron_subset T p hp_mem hp_ind
  have hchart_open := chart_image_openTetrahedron hsub
  ext x
  constructor
  · intro hx
    have hxT := openTetrahedron_subset_of_closed_subset hsub hx
    have hxTc := openTetrahedron_subset_closedTetrahedron T hxT
    refine ⟨chart T x, ?_, unChart_chart T hxTc⟩
    rw [mem_openSimplex_iff_baryCoord p hp_ind]
    have hmem : chart T x ∈ chart T '' openTetrahedron S := ⟨x, hx, rfl⟩
    rw [hchart_open] at hmem
    intro k
    have hk := hmem k
    have hrel := liftSimplex_normal_affLift T p hp_mem hp_ind (chart T x) k
    have hns : 0 < (normScale g (affLift T (p k)))⁻¹ :=
      inv_pos.mpr (affLift_mem_cone T (hp_mem k)).2.1
    have hpos : 0 < baryCoord p hp_ind (chart T x) k * (normScale g (affLift T (p k)))⁻¹ := by
      linarith
    nlinarith
  · rintro ⟨u, hu, rfl⟩
    have hu_closed : u ∈ closedSimplex 3 p := openSimplex_subset_closedSimplex 3 p hu
    have hu_std : u ∈ stdSimplex3 := by
      rcases hu_closed with ⟨b, hb, hsum, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hb k) ((hp_mem k).1 j)
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc
          ∑ k : Fin 4, ∑ j : Fin 3, b k * p k j
            = ∑ k : Fin 4, b k * (∑ j : Fin 3, p k j) := by simp_rw [Finset.mul_sum]
          _ ≤ ∑ k : Fin 4, b k * 1 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hp_mem k).2 (hb k)
          _ = 1 := by simp [hsum]
    have hchart_u : chart T (unChart T u) = u := chart_unChart T hu_std
    rw [mem_openSimplex_iff_baryCoord p hp_ind] at hu
    have hmem_open : u ∈ {v : X3 | ∀ k : Fin 4, form g (S.normal k) (affLift T v) < 0} := by
      intro k
      have hrel := liftSimplex_normal_affLift T p hp_mem hp_ind u k
      have hns : 0 < (normScale g (affLift T (p k)))⁻¹ :=
        inv_pos.mpr (affLift_mem_cone T (hp_mem k)).2.1
      have hpos : 0 < baryCoord p hp_ind u k * (normScale g (affLift T (p k)))⁻¹ :=
        mul_pos (hu k) hns
      linarith
    rw [← hchart_open] at hmem_open
    rcases hmem_open with ⟨y, hy, hyeq⟩
    have hyTc := hsub (openTetrahedron_subset_closedTetrahedron S hy)
    have hxy : y = unChart T u := by
      rw [← unChart_chart T hyTc, hyeq]
    exact hxy ▸ hy

/-! ### Beltrami-Klein Chart Around `baseOrigin` and Prototype Tetrahedron Bounds -/

def kleinBox : Set X3 :=
  {k : X3 | ∀ j : Fin 3, |k j| ≤ 1 / 4}

def kleinScale (g : Geometry) (k : X3) : ℝ :=
  match g with
  | .spherical => (Real.sqrt (1 + radiusSq k))⁻¹
  | .hyperbolic => (Real.sqrt (1 - radiusSq k))⁻¹

def kleinLift (g : Geometry) (k : X3) : X4 :=
  kleinScale g k • Fin.cons 1 k

def klein (x : X4) : X3 :=
  fun j => x j.succ / x 0

lemma radiusSq_le_of_mem_kleinBox {k : X3} (hk : k ∈ kleinBox) : radiusSq k ≤ 3 / 16 := by
  have h0 : (k 0) ^ 2 ≤ 1 / 16 := by
    rcases abs_le.mp (hk 0) with ⟨h1, h2⟩; nlinarith
  have h1 : (k 1) ^ 2 ≤ 1 / 16 := by
    rcases abs_le.mp (hk 1) with ⟨h1, h2⟩; nlinarith
  have h2 : (k 2) ^ 2 ≤ 1 / 16 := by
    rcases abs_le.mp (hk 2) with ⟨h1, h2⟩; nlinarith
  simp only [radiusSq, Fin.sum_univ_three]
  linarith

lemma kleinScale_bounds {g : Geometry} {k : X3} (hk : k ∈ kleinBox) :
    1 / 2 ≤ kleinScale g k ∧ kleinScale g k ≤ 2 := by
  have hr_nonneg : 0 ≤ radiusSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have hr_le : radiusSq k ≤ 3 / 16 := radiusSq_le_of_mem_kleinBox hk
  cases g with
  | spherical =>
    simp only [kleinScale]
    have hsq_lo : 1 ≤ Real.sqrt (1 + radiusSq k) := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [h1]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq_hi : Real.sqrt (1 + radiusSq k) ≤ 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
      rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
    constructor
    · rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
    · exact (inv_le_one_of_one_le₀ hsq_lo).trans (by norm_num)
  | hyperbolic =>
    simp only [kleinScale]
    have hpos : 1 / 4 ≤ 1 - radiusSq k := by linarith
    have hsq_lo : 1 / 2 ≤ Real.sqrt (1 - radiusSq k) := by
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
      rw [hhalf]; exact Real.sqrt_le_sqrt hpos
    have hsq_hi : Real.sqrt (1 - radiusSq k) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    constructor
    · exact (one_le_inv₀ (by linarith)).mpr hsq_hi |>.trans' (by norm_num)
    · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma inModel_kleinLift {g : Geometry} {k : X3} (hk : k ∈ kleinBox) :
    InModel g (kleinLift g k) ∧ 0 < kleinLift g k 0 := by
  have hr_nonneg : 0 ≤ radiusSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have hr_le : radiusSq k ≤ 3 / 16 := radiusSq_le_of_mem_kleinBox hk
  have hsc := kleinScale_bounds (g := g) hk
  have hk0_pos : 0 < kleinLift g k 0 := by
    simp only [kleinLift, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one]
    linarith [hsc.1]
  refine ⟨?_, hk0_pos⟩
  cases g with
  | spherical =>
    change form .spherical (kleinScale .spherical k • Fin.cons 1 k)
      (kleinScale .spherical k • Fin.cons 1 k) = 1
    rw [form_smul_left, form_smul_right]
    have hfk : form .spherical (Fin.cons 1 k) (Fin.cons 1 k) = 1 + radiusSq k := by
      simp [form, radiusSq, sq]
    rw [hfk]
    simp only [kleinScale]
    have hpos : 0 < 1 + radiusSq k := by linarith
    have hsq := Real.mul_self_sqrt hpos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    linarith
  | hyperbolic =>
    refine ⟨?_, hk0_pos⟩
    change form .hyperbolic (kleinScale .hyperbolic k • Fin.cons 1 k)
      (kleinScale .hyperbolic k • Fin.cons 1 k) = -1
    rw [form_smul_left, form_smul_right]
    have hfk : form .hyperbolic (Fin.cons 1 k) (Fin.cons 1 k) = -(1 - radiusSq k) := by
      simp [form, radiusSq, sq]; ring
    rw [hfk]
    simp only [kleinScale]
    have hpos : 0 < 1 - radiusSq k := by linarith
    have hsq := Real.mul_self_sqrt hpos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    linarith

lemma klein_smul {c : ℝ} (hc : c ≠ 0) (x : X4) : klein (c • x) = klein x := by
  ext j
  simp only [klein, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (x j.succ) (x 0) hc

lemma klein_kleinLift {g : Geometry} {k : X3} (hk : k ∈ kleinBox) :
    klein (kleinLift g k) = k := by
  have hsc := (kleinScale_bounds (g := g) hk).1
  rw [kleinLift, klein_smul (by linarith)]
  ext j
  simp [klein]

lemma kleinLift_klein {g : Geometry} {x : X4} (hx : InModel g x) (hx0 : 0 < x 0)
    (hk : klein x ∈ kleinBox) : kleinLift g (klein x) = x := by
  have hcons : x 0 • Fin.cons 1 (klein x) = x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [klein, mul_div_cancel₀ _ (ne_of_gt hx0)]
  have hsc := (kleinScale_bounds (g := g) hk).1
  have heq : (kleinScale g (klein x))⁻¹ • kleinLift g (klein x) = (x 0)⁻¹ • x := by
    rw [kleinLift, inv_smul_smul₀ (by linarith)]
    ext i
    have hi := congrFun hcons.symm i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, inv_mul_cancel_left₀ (ne_of_gt hx0)]
  exact (smul_inModel_inj (inv_pos.mpr (by linarith)) (inv_pos.mpr hx0)
    (inModel_kleinLift hk).1 hx heq).2

lemma continuousOn_kleinLift (g : Geometry) : ContinuousOn (kleinLift g) kleinBox := by
  have hrad : Continuous radiusSq := by unfold radiusSq; fun_prop
  have hcons : Continuous (fun k : X3 => (Fin.cons (α := fun _ => ℝ) 1 k : X4)) := by
    rw [continuous_pi_iff]
    intro i
    refine Fin.cases continuous_const (fun j => continuous_apply j) i
  have hsc : ContinuousOn (kleinScale g) kleinBox := by
    cases g with
    | spherical =>
      change ContinuousOn (fun k => (Real.sqrt (1 + radiusSq k))⁻¹) kleinBox
      exact (Real.continuous_sqrt.comp (continuous_const.add hrad)).continuousOn.inv₀ fun k hk => by
        have := (kleinScale_bounds (g := .spherical) hk).1
        simp only [kleinScale] at this
        intro h0
        dsimp at h0
        rw [h0, inv_zero] at this
        linarith
    | hyperbolic =>
      change ContinuousOn (fun k => (Real.sqrt (1 - radiusSq k))⁻¹) kleinBox
      exact (Real.continuous_sqrt.comp (continuous_const.sub hrad)).continuousOn.inv₀ fun k hk => by
        have := (kleinScale_bounds (g := .hyperbolic) hk).1
        simp only [kleinScale] at this
        intro h0
        dsimp at h0
        rw [h0, inv_zero] at this
        linarith
  exact hsc.smul hcons.continuousOn

lemma coneVol_kleinLift_sandwich {g : Geometry} {E : Set X3}
    (hE_sub : E ⊆ kleinBox) (hE_meas : MeasurableSet E) :
    ENNReal.ofReal (1 / 256) * volume E ≤ coneVol (kleinLift g '' E) ∧
    coneVol (kleinLift g '' E) ≤ ENNReal.ofReal 16 * volume E := by
  let e : ℝ × X3 ≃ᵐ X4 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _
  have he_apply : ∀ (s : ℝ) (w : X3), e (s, w) = Fin.cons s w := by
    intro s w
    ext i
    refine Fin.cases rfl (fun _ => rfl) i
  let Low : Set (ℝ × X3) := {p | p.1 ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2) ∧ p.1⁻¹ • p.2 ∈ E}
  let High : Set (ℝ × X3) := {p | p.1 ∈ Set.Ioc (0 : ℝ) 2 ∧ p.1⁻¹ • p.2 ∈ E}
  have hmap_meas : Measurable (fun p : ℝ × X3 => p.1⁻¹ • p.2) := by fun_prop
  have hLow_meas : MeasurableSet Low :=
    (measurableSet_Ioc.preimage measurable_fst).inter (hE_meas.preimage hmap_meas)
  have hHigh_meas : MeasurableSet High :=
    (measurableSet_Ioc.preimage measurable_fst).inter (hE_meas.preimage hmap_meas)
  have hsub_low : Low ⊆ e ⁻¹' coneSet4 (kleinLift g '' E) := by
    rintro ⟨s, w⟩ ⟨⟨hs1, hs2⟩, hw⟩
    have hs_pos : 0 < s := by linarith
    let k := s⁻¹ • w
    have hk_box : k ∈ kleinBox := hE_sub hw
    rcases kleinScale_bounds (g := g) hk_box with ⟨hρ1, hρ2⟩
    let ρ := kleinScale g k
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    let t := s / ρ
    have ht0 : 0 < t := div_pos hs_pos hρ_pos
    have ht1 : t ≤ 1 := (div_le_one hρ_pos).mpr (by dsimp [ρ]; linarith)
    simp only [Set.mem_preimage, he_apply, coneSet4, Set.mem_ofPred_eq]
    refine ⟨t, ⟨ht0, ht1⟩, kleinLift g k, ⟨k, hw, rfl⟩, ?_⟩
    simp only [kleinLift, smul_smul]
    have htρ : t * ρ = s := div_mul_cancel₀ s (ne_of_gt hρ_pos)
    rw [htρ]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [k, mul_inv_cancel_left₀ (ne_of_gt hs_pos)]
  have hsub_high : e ⁻¹' coneSet4 (kleinLift g '' E) ⊆ High := by
    rintro ⟨s, w⟩ hmem
    simp only [Set.mem_preimage, he_apply, coneSet4, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨t, ⟨ht0, ht1⟩, _, ⟨k, hkE, rfl⟩, heq⟩
    rcases kleinScale_bounds (g := g) (hE_sub hkE) with ⟨hρ1, hρ2⟩
    have h0 := congrFun heq 0
    simp only [kleinLift, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one] at h0
    have hs_eq : s = t * kleinScale g k := h0.symm
    have hs_pos : 0 < s := by rw [hs_eq]; exact mul_pos ht0 (by linarith)
    have hs_le2 : s ≤ 2 := by rw [hs_eq]; nlinarith
    refine ⟨⟨hs_pos, hs_le2⟩, ?_⟩
    have hw_eq : s⁻¹ • w = k := by
      ext j
      have hj := congrFun heq j.succ
      simp only [kleinLift, Pi.smul_apply, Fin.cons_succ, smul_eq_mul, ← mul_assoc, ← hs_eq] at hj
      simp only [Pi.smul_apply, smul_eq_mul, ← hj, inv_mul_cancel_left₀ (ne_of_gt hs_pos)]
    rw [hw_eq]
    exact hkE
  have hslice : ∀ s : ℝ, 0 < s →
      volume {w : X3 | s⁻¹ • w ∈ E} = ENNReal.ofReal (s ^ 3) * volume E := by
    intro s hs
    have hset : {w : X3 | s⁻¹ • w ∈ E} = s • E := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
      exact ⟨fun hw => ⟨s⁻¹ • w, hw, smul_inv_smul₀ (ne_of_gt hs) w⟩,
        fun ⟨k, hk, hkw⟩ => by rw [← hkw, inv_smul_smul₀ (ne_of_gt hs)]; exact hk⟩
    rw [hset, Measure.addHaar_smul]
    have hfin : Module.finrank ℝ X3 = 3 := by simp [X3]
    rw [hfin, abs_of_pos (pow_pos hs 3)]
  have hcone_eq : coneVol (kleinLift g '' E) = (volume.prod volume) (e ⁻¹' coneSet4 (kleinLift g '' E)) := by
    rw [coneVol, ← he_mp.measure_preimage_emb e.measurableEmbedding]
  rw [hcone_eq]
  constructor
  · calc
      ENNReal.ofReal (1 / 256) * volume E
        = ∫⁻ _s in Set.Ioc (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (1 / 64) * volume E := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm _ (ENNReal.ofReal (1 / 2 - 1 / 4)),
            ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2
          norm_num
      _ ≤ ∫⁻ s in Set.Ioc (1 / 4 : ℝ) (1 / 2), volume {w : X3 | (s, w) ∈ Low} := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hmem_eq : {w : X3 | (s, w) ∈ Low} = {w : X3 | s⁻¹ • w ∈ E} := by
            ext w; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
          rw [hmem_eq, hslice s (by linarith [hs.1])]
          gcongr
          have hs1 : (1 / 4 : ℝ) ≤ s := hs.1.le
          have hs2 : (1 / 16 : ℝ) ≤ s ^ 2 := by nlinarith
          nlinarith
      _ ≤ ∫⁻ s : ℝ, volume {w : X3 | (s, w) ∈ Low} := setLIntegral_le_lintegral _ _
      _ = (volume.prod volume) Low := (Measure.prod_apply hLow_meas).symm
      _ ≤ (volume.prod volume) (e ⁻¹' coneSet4 (kleinLift g '' E)) := measure_mono hsub_low
  · calc
      (volume.prod volume) (e ⁻¹' coneSet4 (kleinLift g '' E))
        ≤ (volume.prod volume) High := measure_mono hsub_high
      _ = ∫⁻ s : ℝ, volume {w : X3 | (s, w) ∈ High} := Measure.prod_apply hHigh_meas
      _ = ∫⁻ s in Set.Ioc (0 : ℝ) 2, volume {w : X3 | (s, w) ∈ High} := by
          rw [← lintegral_indicator measurableSet_Ioc]
          congr 1
          ext s
          by_cases hs : s ∈ Set.Ioc (0 : ℝ) 2
          · simp [Set.indicator_of_mem hs]
          · have hemp : {w : X3 | (s, w) ∈ High} = ∅ := by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              exact fun h => hs h.1
            simp [Set.indicator_of_notMem hs, hemp]
      _ ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal 8 * volume E := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hmem_eq : {w : X3 | (s, w) ∈ High} = {w : X3 | s⁻¹ • w ∈ E} := by
            ext w; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
          rw [hmem_eq, hslice s hs.1]
          gcongr
          have hs1 := hs.1
          have hs2 := hs.2
          have hsq : s ^ 2 ≤ 4 := by nlinarith
          nlinarith
      _ = ENNReal.ofReal 16 * volume E := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm _ (ENNReal.ofReal (2 - 0)),
            ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2
          norm_num

def protoVert3 (r : ℝ) : Fin 4 → X3 :=
  Fin.cons (fun _ => -r) (fun j => Pi.single j r)

lemma protoVert3_mem_kleinBox {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (i : Fin 4) :
    protoVert3 r i ∈ kleinBox := by
  intro j
  refine Fin.cases ?_ ?_ i
  · simp only [protoVert3, Fin.cons_zero, abs_neg, abs_of_pos hr0]; exact hr1
  · intro m
    simp only [protoVert3, Fin.cons_succ, Pi.single_apply]
    split_ifs
    · rw [abs_of_pos hr0]; exact hr1
    · norm_num

def protoTetra (g : Geometry) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) : Tetrahedron g :=
  mkTetrahedron (fun i => kleinLift g (protoVert3 r i))
    (fun i => (inModel_kleinLift (protoVert3_mem_kleinBox hr0 hr1 i)).1)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let d : Fin 4 → ℝ := fun i => c i * kleinScale g (protoVert3 r i)
      have hd_zero : ∑ i : Fin 4, d i • Fin.cons 1 (protoVert3 r i) = 0 := by
        simpa [d, kleinLift, mul_smul] using hc
      have hdj : ∀ j : Fin 3, d j.succ = d 0 := by
        intro j
        have hj := congrFun hd_zero j.succ
        rw [Fin.sum_univ_succ] at hj
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, protoVert3,
          Fin.cons_zero, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Pi.zero_apply] at hj
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
        have hr_ne : r ≠ 0 := ne_of_gt hr0
        exact mul_right_cancel₀ hr_ne (by linarith)
      have hd0 : d 0 = 0 := by
        have h0 := congrFun hd_zero 0
        rw [Fin.sum_univ_succ] at h0
        simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul,
          mul_one, hdj, Fin.sum_univ_three, Pi.zero_apply] at h0
        linarith
      intro i
      have hdi : d i = 0 := Fin.cases hd0 (fun j => (hdj j).trans hd0) i
      have hsc_pos : 0 < kleinScale g (protoVert3 r i) := by
        linarith [(kleinScale_bounds (g := g) (protoVert3_mem_kleinBox hr0 hr1 i)).1]
      exact (mul_eq_zero.mp hdi).resolve_right (ne_of_gt hsc_pos))

lemma protoTetra_inner_cube {g : Geometry} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    {w : X3} (hw : ∀ j : Fin 3, |w j| ≤ r / 8) :
    kleinLift g w ∈ openTetrahedron (protoTetra g r hr0 hr1) := by
  have hw_box : w ∈ kleinBox := fun j => (hw j).trans (by linarith)
  have hbox := protoVert3_mem_kleinBox hr0 hr1
  let b0 : ℝ := (1 - (w 0 + w 1 + w 2) / r) / 4
  let b : Fin 4 → ℝ := Fin.cons b0 (fun j => b0 + w j / r)
  have hsum_div : |(w 0 + w 1 + w 2) / r| ≤ 3 / 8 := by
    have habs_r : |r| = r := abs_of_pos hr0
    rw [abs_div, habs_r, div_le_iff₀ hr0]
    have htri1 := abs_add_le (w 0 + w 1) (w 2)
    have htri2 := abs_add_le (w 0) (w 1)
    linarith [hw 0, hw 1, hw 2]
  have hb0_lo : 5 / 32 ≤ b0 := by
    have := (abs_le.mp hsum_div).2
    dsimp [b0]; linarith
  have hb_pos : ∀ i : Fin 4, 0 < b i := by
    intro i
    refine Fin.cases (by simp [b]; linarith) (fun j => ?_) i
    have hj : -(1 / 8) ≤ w j / r := by
      rw [le_div_iff₀ hr0]; linarith [(abs_le.mp (hw j)).1]
    simp only [b, Fin.cons_succ]
    linarith
  have hbsum : ∑ i : Fin 4, b i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three]
    dsimp [b0]
    field_simp [ne_of_gt hr0]
    ring
  have hcons_eq : ∑ i : Fin 4, b i • Fin.cons 1 (protoVert3 r i) = Fin.cons 1 w := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp [Finset.sum_apply, hbsum]
    · intro j
      rw [Fin.sum_univ_succ]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, protoVert3,
        Fin.cons_zero, b, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [ne_of_gt hr0]
      ring
  refine ⟨(inModel_kleinLift hw_box).1,
    fun i => kleinScale g w * b i / kleinScale g (protoVert3 r i), ?_, ?_⟩
  · intro i
    have h1 := (kleinScale_bounds (g := g) hw_box).1
    have h2 := (kleinScale_bounds (g := g) (hbox i)).1
    exact div_pos (mul_pos (by linarith) (hb_pos i)) (by linarith)
  · simp only [protoTetra, mkTetrahedron, kleinLift]
    have hterm : ∀ i : Fin 4,
        (kleinScale g w * b i / kleinScale g (protoVert3 r i)) •
          (kleinScale g (protoVert3 r i) • Fin.cons 1 (protoVert3 r i)) =
        kleinScale g w • (b i • Fin.cons 1 (protoVert3 r i)) := by
      intro i
      have hsc_ne : kleinScale g (protoVert3 r i) ≠ 0 :=
        ne_of_gt (by linarith [(kleinScale_bounds (g := g) (hbox i)).1])
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [hsc_ne]
    simp_rw [hterm, ← Finset.smul_sum, hcons_eq]

lemma protoTetra_outer_cube {g : Geometry} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    {x : X4} (hx : x ∈ closedTetrahedron (protoTetra g r hr0 hr1)) :
    0 < x 0 ∧ klein x ∈ kleinBox ∧ (∀ j : Fin 3, |klein x j| ≤ r) ∧ kleinLift g (klein x) = x := by
  rcases hx with ⟨hm, a, ha, rfl⟩
  have hbox := protoVert3_mem_kleinBox hr0 hr1
  let c : Fin 4 → ℝ := fun i => a i * kleinScale g (protoVert3 r i)
  have hc0 : ∀ i : Fin 4, 0 ≤ c i := fun i =>
    mul_nonneg (ha i) (by linarith [(kleinScale_bounds (g := g) (hbox i)).1])
  have hx_eq : ∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i =
      ∑ i : Fin 4, c i • Fin.cons 1 (protoVert3 r i) := by
    simp [protoTetra, mkTetrahedron, kleinLift, c, mul_smul]
  have hx0_eq : (∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i) 0 = ∑ i : Fin 4, c i := by
    rw [hx_eq]
    simp [Finset.sum_apply]
  have hcsum_pos : 0 < ∑ i : Fin 4, c i := by
    by_contra hle
    have hall0 : ∀ i : Fin 4, c i = 0 := fun i => by
      have hi := (Finset.single_le_sum (fun k _ => hc0 k) (Finset.mem_univ i)).trans (by linarith)
      linarith [hc0 i]
    have hzero : ∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i = 0 := by
      rw [hx_eq]; simp [hall0]
    exact inModel_ne_zero hm hzero
  have hx0_pos : 0 < (∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i) 0 := by
    rwa [hx0_eq]
  have hklein_le : ∀ j : Fin 3, |klein (∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i) j| ≤ r := by
    intro j
    have habs_den : |∑ i : Fin 4, c i| = ∑ i : Fin 4, c i := abs_of_pos hcsum_pos
    rw [klein, hx0_eq, hx_eq, abs_div, habs_den, div_le_iff₀ hcsum_pos]
    have hnum : (∑ i : Fin 4, c i • Fin.cons 1 (protoVert3 r i)) j.succ = -c 0 * r + c j.succ * r := by
      rw [Fin.sum_univ_succ]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, protoVert3,
        Fin.cons_zero, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hnum, abs_le]
    have hcj : c 0 + c j.succ ≤ ∑ i : Fin 4, c i := by
      rw [Fin.sum_univ_succ]
      have hsingle : c j.succ ≤ ∑ m : Fin 3, c m.succ :=
        Finset.single_le_sum (fun m _ => hc0 m.succ) (Finset.mem_univ j)
      linarith
    constructor <;> nlinarith [hc0 0, hc0 j.succ]
  have hk_box : klein (∑ i : Fin 4, a i • (protoTetra g r hr0 hr1).vertex i) ∈ kleinBox :=
    fun j => (hklein_le j).trans hr1
  exact ⟨hx0_pos, hk_box, hklein_le, kleinLift_klein hm hx0_pos hk_box⟩

def shiftedProto (g : Geometry) (k0 : X3) (hk0 : ∀ j : Fin 3, |k0 j| ≤ 1 / 16)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 64) : Tetrahedron g :=
  have hk0_box : k0 ∈ kleinBox := fun j => (hk0 j).trans (by norm_num)
  have hp := inModel_kleinLift (g := g) hk0_box
  let L := moveOriginPos g (kleinLift g k0) hp.1 hp.2.le
  mapTetra L (moveOriginPos_form g (kleinLift g k0) hp.1 hp.2.le)
    (moveOriginPos_inModel g (kleinLift g k0) hp.1 hp.2.le)
    (protoTetra g r hr0 (hr1.trans (by norm_num)))

lemma congruent_protoTetra_shiftedProto (g : Geometry) (k0 : X3) (hk0 : ∀ j : Fin 3, |k0 j| ≤ 1 / 16)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 64) :
    Congruent (protoTetra g r hr0 (hr1.trans (by norm_num))) (shiftedProto g k0 hk0 r hr0 hr1) := by
  have hk0_box : k0 ∈ kleinBox := fun j => (hk0 j).trans (by norm_num)
  have hp := inModel_kleinLift (g := g) hk0_box
  exact congruent_mapTetra
    (moveOriginPos g (kleinLift g k0) hp.1 hp.2.le)
    (moveOriginPos_form g (kleinLift g k0) hp.1 hp.2.le)
    (moveOriginPos_inModel g (kleinLift g k0) hp.1 hp.2.le)
    (protoTetra g r hr0 (hr1.trans (by norm_num)))

lemma shiftedProto_outer_cube (g : Geometry) (k0 : X3) (hk0 : ∀ j : Fin 3, |k0 j| ≤ 1 / 16)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 64) :
    closedTetrahedron (shiftedProto g k0 hk0 r hr0 hr1) ⊆
      kleinLift g '' {k : X3 | ∀ j : Fin 3, |k j - k0 j| ≤ 4 * r} := by
  have hk0_box : k0 ∈ kleinBox := fun j => (hk0 j).trans (by norm_num)
  have hp := inModel_kleinLift (g := g) hk0_box
  let p := kleinLift g k0
  let ρ0 := kleinScale g k0
  rcases kleinScale_bounds (g := g) hk0_box with ⟨hρ0_lo, hρ0_hi⟩
  have hρ0_pos : 0 < ρ0 := by dsimp [ρ0]; linarith
  let L := moveOriginPos g p hp.1 hp.2.le
  let v := p + baseOrigin
  intro y hy
  simp only [shiftedProto] at hy
  rw [closedTetrahedron_mapTetra] at hy
  rcases hy with ⟨x, hx, rfl⟩
  rcases protoTetra_outer_cube hr0 (hr1.trans (by norm_num)) hx with ⟨_, hwx_box, hwx_le, hwx_eq⟩
  let w := klein x
  have hx_lift : x = kleinScale g w • Fin.cons 1 w := hwx_eq.symm
  have hsc_w := kleinScale_bounds (g := g) hwx_box
  have hLw : L x = kleinScale g w • L (Fin.cons 1 w) := by rw [hx_lift, map_smul]
  have hsplit : Fin.cons (1 : ℝ) w = baseOrigin + Fin.cons 0 w := by
    ext i; refine Fin.cases (by simp [baseOrigin]) (fun j => by simp [baseOrigin]) i
  let z := L (Fin.cons 1 w)
  let α := 2 * form g v (Fin.cons 0 w) / form g v v
  have hz_decomp : z = p - Fin.cons 0 w + α • v := by
    have hLb : L baseOrigin = p := moveOriginPos_baseOrigin g p hp.1 hp.2.le
    have hL0 : L (Fin.cons 0 w) = -Fin.cons 0 w + α • v := rfl
    change L (Fin.cons 1 w) = _
    rw [hsplit, map_add, hLb, hL0, sub_eq_add_neg, add_assoc]
  have hfv_val : form g v (Fin.cons 0 w) = ρ0 * ∑ m : Fin 3, k0 m * w m := by
    cases g <;> simp [form, v, p, kleinLift, baseOrigin, ρ0, Fin.sum_univ_three] <;> ring
  have hvv_abs : |form g v v| = 2 * (1 + ρ0) := by
    cases g with
    | spherical =>
      have hp_eq : form .spherical p p = 1 := hp.1
      have hpe : form .spherical p baseOrigin = ρ0 := by simp [form, p, kleinLift, baseOrigin, ρ0]
      have he : form .spherical baseOrigin baseOrigin = 1 := by simp [form, baseOrigin]
      have hd : form .spherical v v = 2 * (1 + ρ0) := by
        simp only [v, form_add_left, form_add_right, hp_eq, form_symm .spherical baseOrigin p, hpe, he]
        ring
      rw [hd, abs_of_pos (by dsimp [ρ0]; linarith)]
    | hyperbolic =>
      have hp_eq : form .hyperbolic p p = -1 := hp.1.1
      have hpe : form .hyperbolic p baseOrigin = -ρ0 := by simp [form, p, kleinLift, baseOrigin, ρ0]
      have he : form .hyperbolic baseOrigin baseOrigin = -1 := by simp [form, baseOrigin]
      have hd : form .hyperbolic v v = -2 * (1 + ρ0) := by
        simp only [v, form_add_left, form_add_right, hp_eq, form_symm .hyperbolic baseOrigin p, hpe, he]
        ring
      rw [hd, abs_of_neg (by dsimp [ρ0]; linarith)]
      ring
  have hα_le : |α| ≤ (3 / 16) * r := by
    dsimp [α]
    have habs_ρ0 : |ρ0| = ρ0 := abs_of_pos hρ0_pos
    rw [abs_div, abs_mul, Nat.abs_ofNat, hvv_abs, hfv_val, abs_mul, habs_ρ0]
    have hsum_kw : |∑ m : Fin 3, k0 m * w m| ≤ (3 / 16) * r := by
      rw [Fin.sum_univ_three]
      have htri1 := abs_add_le (k0 0 * w 0 + k0 1 * w 1) (k0 2 * w 2)
      have htri2 := abs_add_le (k0 0 * w 0) (k0 1 * w 1)
      rw [abs_mul, abs_mul] at htri2
      rw [abs_mul] at htri1
      have m0 : |k0 0| * |w 0| ≤ (1 / 16) * r :=
        mul_le_mul (hk0 0) (hwx_le 0) (abs_nonneg _) (by norm_num)
      have m1 : |k0 1| * |w 1| ≤ (1 / 16) * r :=
        mul_le_mul (hk0 1) (hwx_le 1) (abs_nonneg _) (by norm_num)
      have m2 : |k0 2| * |w 2| ≤ (1 / 16) * r :=
        mul_le_mul (hk0 2) (hwx_le 2) (abs_nonneg _) (by norm_num)
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hz0 : z 0 = ρ0 + α * (1 + ρ0) := by
    have h := congrFun hz_decomp 0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h
    have hp0_val : p 0 = ρ0 := by simp [p, kleinLift, ρ0]
    have hv0_val : v 0 = ρ0 + 1 := by simp [v, hp0_val, baseOrigin]
    rw [hp0_val, hv0_val] at h
    linarith
  have hz0_lo : 1 / 3 ≤ z 0 := by
    have habs_1ρ : |1 + ρ0| = 1 + ρ0 := abs_of_pos (by linarith)
    have hα1 : |α * (1 + ρ0)| ≤ 3 * ((3 / 16) * r) := by
      rw [abs_mul, habs_1ρ]
      have h1ρ_le : 1 + ρ0 ≤ 3 := by dsimp [ρ0]; linarith
      nlinarith [abs_nonneg α]
    have := (abs_le.mp hα1).1
    dsimp [ρ0] at hz0 ⊢
    linarith
  have hz0_pos : 0 < z 0 := by linarith
  have hklein_diff : ∀ j : Fin 3, |klein z j - k0 j| ≤ 4 * r := by
    intro j
    have hzj : z j.succ = ρ0 * k0 j - w j + α * (ρ0 * k0 j) := by
      have h := congrFun hz_decomp j.succ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at h
      have hpj_val : p j.succ = ρ0 * k0 j := by simp [p, kleinLift, ρ0]
      have hvj_val : v j.succ = ρ0 * k0 j := by simp [v, hpj_val, baseOrigin]
      rw [hpj_val, hvj_val] at h
      exact h
    have hdiff_eq : klein z j - k0 j = (-w j - α * k0 j) / z 0 := by
      rw [klein, eq_div_iff (ne_of_gt hz0_pos), sub_mul, div_mul_cancel₀ _ (ne_of_gt hz0_pos),
        hzj, hz0]
      ring
    have habs_z0 : |z 0| = z 0 := abs_of_pos hz0_pos
    rw [hdiff_eq, abs_div, habs_z0, div_le_iff₀ hz0_pos]
    have hnum : |-w j - α * k0 j| ≤ |w j| + |α| * |k0 j| := by
      simpa [sub_eq_add_neg, abs_mul] using abs_add_le (-w j) (-(α * k0 j))
    have hαk : |α| * |k0 j| ≤ ((3 / 16) * r) * (1 / 16) :=
      mul_le_mul hα_le (hk0 j) (abs_nonneg _) (by positivity)
    nlinarith [hwx_le j]
  have hLz_klein : klein (L x) = klein z := by
    rw [hLw]
    exact klein_smul (by linarith [hsc_w.1]) z
  have hLx_mod : InModel g (L x) := (moveOriginPos_inModel g p hp.1 hp.2.le x).mp hx.1
  have hLx0_pos : 0 < (L x) 0 := by
    rw [hLw]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by linarith [hsc_w.1]) hz0_pos
  have hklein_box : klein (L x) ∈ kleinBox := by
    intro j
    rw [hLz_klein]
    have htri : |klein z j| ≤ |klein z j - k0 j| + |k0 j| := by
      simpa using abs_add_le (klein z j - k0 j) (k0 j)
    linarith [hklein_diff j, hk0 j]
  refine ⟨klein (L x), fun j => by rw [hLz_klein]; exact hklein_diff j,
    kleinLift_klein hLx_mod hLx0_pos hklein_box⟩

lemma shiftedProto_inner_cube (g : Geometry) (k0 : X3) (hk0 : ∀ j : Fin 3, |k0 j| ≤ 1 / 16)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 64) :
    kleinLift g '' {k : X3 | ∀ j : Fin 3, |k j - k0 j| ≤ r / 32} ⊆
      openTetrahedron (shiftedProto g k0 hk0 r hr0 hr1) := by
  have hk0_box : k0 ∈ kleinBox := fun j => (hk0 j).trans (by norm_num)
  have hp := inModel_kleinLift (g := g) hk0_box
  let p := kleinLift g k0
  let ρ0 := kleinScale g k0
  rcases kleinScale_bounds (g := g) hk0_box with ⟨hρ0_lo, hρ0_hi⟩
  have hρ0_pos : 0 < ρ0 := by dsimp [ρ0]; linarith
  let L := moveOriginPos g p hp.1 hp.2.le
  let v := p + baseOrigin
  have hopen_eq := openTetrahedron_image_of_closed_image L
    (closedTetrahedron_mapTetra L (moveOriginPos_form g p hp.1 hp.2.le)
      (moveOriginPos_inModel g p hp.1 hp.2.le) (protoTetra g r hr0 (hr1.trans (by norm_num)))).symm
  simp only [shiftedProto]
  rw [← hopen_eq]
  rintro _ ⟨k, hk, rfl⟩
  have hk_box : k ∈ kleinBox := by
    intro j
    have htri : |k j| ≤ |k j - k0 j| + |k0 j| := by
      simpa using abs_add_le (k j - k0 j) (k0 j)
    linarith [hk j, hk0 j]
  let δ : X3 := k - k0
  have hδ_le : ∀ m : Fin 3, |δ m| ≤ r / 32 := hk
  have hLp : L p = baseOrigin := by
    have hb := moveOriginPos_baseOrigin g p hp.1 hp.2.le
    have hinv := moveOriginPos_involutive g p hp.1 hp.2.le baseOrigin
    exact hb ▸ hinv
  have hsplit : Fin.cons (1 : ℝ) k = ρ0⁻¹ • p + Fin.cons 0 δ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [p, kleinLift, ρ0, inv_mul_cancel₀ (ne_of_gt hρ0_pos)]
    · intro j
      simp [p, kleinLift, ρ0, δ, inv_mul_cancel_left₀ (ne_of_gt hρ0_pos)]
  let z' := L (Fin.cons 1 k)
  let β := 2 * form g v (Fin.cons 0 δ) / form g v v
  have hz'_decomp : z' = ρ0⁻¹ • baseOrigin - Fin.cons 0 δ + β • v := by
    have hL0 : L (Fin.cons 0 δ) = -Fin.cons 0 δ + β • v := rfl
    change L (Fin.cons 1 k) = _
    rw [hsplit, map_add, map_smul, hLp, hL0, sub_eq_add_neg, add_assoc]
  have hfv_val : form g v (Fin.cons 0 δ) = ρ0 * ∑ m : Fin 3, k0 m * δ m := by
    cases g <;> simp [form, v, p, kleinLift, baseOrigin, ρ0, Fin.sum_univ_three] <;> ring
  have hvv_abs : |form g v v| = 2 * (1 + ρ0) := by
    cases g with
    | spherical =>
      have hp_eq : form .spherical p p = 1 := hp.1
      have hpe : form .spherical p baseOrigin = ρ0 := by simp [form, p, kleinLift, baseOrigin, ρ0]
      have he : form .spherical baseOrigin baseOrigin = 1 := by simp [form, baseOrigin]
      have hd : form .spherical v v = 2 * (1 + ρ0) := by
        simp only [v, form_add_left, form_add_right, hp_eq, form_symm .spherical baseOrigin p, hpe, he]
        ring
      rw [hd, abs_of_pos (by linarith)]
    | hyperbolic =>
      have hp_eq : form .hyperbolic p p = -1 := hp.1.1
      have hpe : form .hyperbolic p baseOrigin = -ρ0 := by simp [form, p, kleinLift, baseOrigin, ρ0]
      have he : form .hyperbolic baseOrigin baseOrigin = -1 := by simp [form, baseOrigin]
      have hd : form .hyperbolic v v = -2 * (1 + ρ0) := by
        simp only [v, form_add_left, form_add_right, hp_eq, form_symm .hyperbolic baseOrigin p, hpe, he]
        ring
      rw [hd, abs_of_neg (by linarith)]
      ring
  have hβ_le : |β| ≤ (3 / 16) * (r / 32) := by
    dsimp [β]
    have habs_ρ0 : |ρ0| = ρ0 := abs_of_pos hρ0_pos
    rw [abs_div, abs_mul, Nat.abs_ofNat, hvv_abs, hfv_val, abs_mul, habs_ρ0]
    have hsum_kd : |∑ m : Fin 3, k0 m * δ m| ≤ (3 / 16) * (r / 32) := by
      rw [Fin.sum_univ_three]
      have htri1 := abs_add_le (k0 0 * δ 0 + k0 1 * δ 1) (k0 2 * δ 2)
      have htri2 := abs_add_le (k0 0 * δ 0) (k0 1 * δ 1)
      rw [abs_mul, abs_mul] at htri2
      rw [abs_mul] at htri1
      have m0 : |k0 0| * |δ 0| ≤ (1 / 16) * (r / 32) :=
        mul_le_mul (hk0 0) (hδ_le 0) (abs_nonneg _) (by norm_num)
      have m1 : |k0 1| * |δ 1| ≤ (1 / 16) * (r / 32) :=
        mul_le_mul (hk0 1) (hδ_le 1) (abs_nonneg _) (by norm_num)
      have m2 : |k0 2| * |δ 2| ≤ (1 / 16) * (r / 32) :=
        mul_le_mul (hk0 2) (hδ_le 2) (abs_nonneg _) (by norm_num)
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hz'0 : z' 0 = ρ0⁻¹ + β * (1 + ρ0) := by
    have h := congrFun hz'_decomp 0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h
    have hb0_val : baseOrigin 0 = 1 := rfl
    have hv0_val : v 0 = ρ0 + 1 := by simp [v, p, kleinLift, baseOrigin, ρ0]
    rw [hb0_val, hv0_val] at h
    linarith
  have hz'0_lo : 1 / 3 ≤ z' 0 := by
    have hρ_inv : 1 / 2 ≤ ρ0⁻¹ := by
      have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
      rw [h2]
      exact (inv_le_inv₀ (by norm_num) hρ0_pos).mpr hρ0_hi
    have habs_1ρ : |1 + ρ0| = 1 + ρ0 := abs_of_pos (by linarith)
    have hβ1 : |β * (1 + ρ0)| ≤ 3 * ((3 / 16) * (r / 32)) := by
      rw [abs_mul, habs_1ρ]
      have h1ρ_le : 1 + ρ0 ≤ 3 := by dsimp [ρ0]; linarith
      nlinarith [abs_nonneg β]
    have := (abs_le.mp hβ1).1
    linarith
  have hz'0_pos : 0 < z' 0 := by linarith
  have hklein_z' : ∀ j : Fin 3, |klein z' j| ≤ r / 8 := by
    intro j
    have hz'j : z' j.succ = -δ j + β * (ρ0 * k0 j) := by
      have h := congrFun hz'_decomp j.succ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at h
      have hbj_val : baseOrigin j.succ = 0 := rfl
      have hvj_val : v j.succ = ρ0 * k0 j := by simp [v, p, kleinLift, baseOrigin, ρ0]
      rw [hbj_val, hvj_val] at h
      linarith
    have habs_z'0 : |z' 0| = z' 0 := abs_of_pos hz'0_pos
    rw [klein, hz'j, abs_div, habs_z'0, div_le_iff₀ hz'0_pos]
    have hnum : |-δ j + β * (ρ0 * k0 j)| ≤ |δ j| + |β| * (ρ0 * |k0 j|) := by
      have h1 := abs_add_le (-δ j) (β * (ρ0 * k0 j))
      simpa only [abs_neg, abs_mul, abs_of_pos hρ0_pos] using h1
    have hρk : ρ0 * |k0 j| ≤ 2 * (1 / 16) :=
      mul_le_mul hρ0_hi (hk0 j) (abs_nonneg _) (by norm_num)
    have hβρk : |β| * (ρ0 * |k0 j|) ≤ ((3 / 16) * (r / 32)) * (1 / 8) :=
      mul_le_mul hβ_le (by linarith) (mul_nonneg hρ0_pos.le (abs_nonneg _)) (by positivity)
    nlinarith [hδ_le j]
  let z := L (kleinLift g k)
  have hz_eq_smul : z = kleinScale g k • z' := by
    dsimp [z, z', kleinLift]
    exact map_smul L _ _
  have hsc_k := kleinScale_bounds (g := g) hk_box
  have hz_klein : klein z = klein z' := by
    rw [hz_eq_smul]
    exact klein_smul (by linarith [hsc_k.1]) z'
  have hz_mod : InModel g z :=
    (moveOriginPos_inModel g p hp.1 hp.2.le _).mp (inModel_kleinLift hk_box).1
  have hz0_pos : 0 < z 0 := by
    rw [hz_eq_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by linarith [hsc_k.1]) hz'0_pos
  have hz_box : klein z ∈ kleinBox := by
    intro j
    rw [hz_klein]
    exact (hklein_z' j).trans (by linarith)
  have hz_lift : z = kleinLift g (klein z) := (kleinLift_klein hz_mod hz0_pos hz_box).symm
  refine ⟨z, ?_, moveOriginPos_involutive g p hp.1 hp.2.le (kleinLift g k)⟩
  rw [hz_lift]
  exact protoTetra_inner_cube hr0 (hr1.trans (by norm_num)) (fun j => by rw [hz_klein]; exact hklein_z' j)


/-! ### Section 4A: Euclidean H-Polytope Stellar Coning Triangulation in Dimensions 1, 2, 3 -/

def dot {d : ℕ} (a x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, a i * x i

lemma dot_comm {d : ℕ} (a x : Fin d → ℝ) : dot a x = dot x a := by
  simp only [dot, mul_comm]

lemma dot_add_right {d : ℕ} (a x y : Fin d → ℝ) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_right {d : ℕ} (a x y : Fin d → ℝ) : dot a (x - y) = dot a x - dot a y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_sub_left {d : ℕ} (a b x : Fin d → ℝ) : dot (a - b) x = dot a x - dot b x := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_smul_right {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_left {d : ℕ} (c : ℝ) (a x : Fin d → ℝ) :
    dot (c • a) x = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_zero_left {d : ℕ} (x : Fin d → ℝ) : dot 0 x = 0 := by
  simp [dot]

lemma dot_zero_right {d : ℕ} (a : Fin d → ℝ) : dot a 0 = 0 := by
  simp [dot]

lemma dot_sum_right {d : ℕ} (a : Fin d → ℝ) {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ)) :
    dot a (∑ r ∈ s, f r) = ∑ r ∈ s, dot a (f r) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma dot_self_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

lemma dot_self_pos_of_ne_zero {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0) : 0 < dot a a := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, a i ≠ 0 := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (a j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma continuous_dot_right {d : ℕ} (a : Fin d → ℝ) : Continuous (fun x : Fin d → ℝ => dot a x) := by
  unfold dot
  fun_prop

def hPoly {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ p ∈ cs, dot p.1 x ≤ p.2}

lemma isClosed_hPoly {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ)) : IsClosed (hPoly cs) := by
  induction cs with
  | nil =>
    have heq : hPoly ([] : List ((Fin d → ℝ) × ℝ)) = Set.univ := by ext; simp [hPoly]
    rw [heq]
    exact isClosed_univ
  | cons p ps ih =>
    have heq : hPoly (p :: ps) = {x | dot p.1 x ≤ p.2} ∩ hPoly ps := by
      ext x; simp [hPoly]
    rw [heq]
    exact (isClosed_le (continuous_dot_right p.1) continuous_const).inter ih

lemma hPoly_affine_mem {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ))
    {x y : Fin d → ℝ} (hx : x ∈ hPoly cs) (hy : y ∈ hPoly cs)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ hPoly cs := by
  intro p hp
  rw [dot_add_right, dot_smul_right, dot_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx p hp) ha
  have h2 := mul_le_mul_of_nonneg_left (hy p hp) hb
  have habp : a * p.2 + b * p.2 = p.2 := by linear_combination p.2 * hab
  linarith

lemma isCompact_hPoly_of_bounded {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ))
    {R : ℝ} (hbound : ∀ x ∈ hPoly cs, ∀ i : Fin d, |x i| ≤ R) :
    IsCompact (hPoly cs) := by
  have hsub : hPoly cs ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-R) R := by
    intro x hx i _
    exact abs_le.mp (hbound x hx i)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_hPoly cs) hsub

lemma interior_union_closed_eq_empty {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hiA : interior A = ∅) (hiB : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  let W := interior (A ∪ B)
  have hW_open : IsOpen (W ∩ Aᶜ) := isOpen_interior.inter hA.isOpen_compl
  have hW_subB : W ∩ Aᶜ ⊆ B := by
    rintro x ⟨hxW, hxA⟩
    rcases interior_subset hxW with h1 | h2
    · exact False.elim (hxA h1)
    · exact h2
  have hWA_empty : W ∩ Aᶜ = ∅ := Set.subset_empty_iff.mp
    (hiB ▸ interior_maximal hW_subB hW_open)
  have hW_subA : W ⊆ A := by
    intro x hxW
    by_contra hxA
    have : x ∈ W ∩ Aᶜ := ⟨hxW, hxA⟩
    rw [hWA_empty] at this
    exact this
  exact Set.subset_empty_iff.mp (hiA ▸ interior_maximal hW_subA isOpen_interior)

lemma interior_biUnion_eq_empty {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {C : ι → Set X}
    (hclosed : ∀ i ∈ s, IsClosed (C i)) (hempty : ∀ i ∈ s, interior (C i) = ∅) :
    interior (⋃ i ∈ s, C i) = ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact interior_union_closed_eq_empty
      (hclosed a (Finset.mem_insert_self a t))
      (hempty a (Finset.mem_insert_self a t))
      (ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
          (fun i hi => hempty i (Finset.mem_insert_of_mem hi)))

lemma interior_diff_interior_eq_empty {X : Type*} [TopologicalSpace X] (A : Set X) :
    interior (A \ interior A) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx1 : x ∈ A \ interior A := interior_subset hx
  have hsub : interior (A \ interior A) ⊆ A := fun y hy => (interior_subset hy).1
  have hx2 : x ∈ interior A := interior_maximal hsub isOpen_interior hx
  exact hx1.2 hx2

lemma interior_hyperplane_eq_empty {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) (c : ℝ) :
    interior {x : Fin d → ℝ | dot w x = c} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨δ, hδ, hball⟩
  let t : ℝ := δ / (2 * (‖w‖ + 1))
  have ht : 0 < t := div_pos hδ (by positivity)
  have hmem : x + t • w ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hden : 0 < 2 * (‖w‖ + 1) := by positivity
    calc
      δ / (2 * (‖w‖ + 1)) * ‖w‖ ≤ δ / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = δ / 2 := by field_simp [ne_of_gt hden]
      _ < δ := by linarith
  have hxc : dot w x = c := interior_subset (s := {y | dot w y = c}) hx
  have hyt : dot w (x + t • w) = c := hball hmem
  rw [dot_add_right, dot_smul_right, hxc] at hyt
  have hwpos : 0 < dot w w := dot_self_pos_of_ne_zero hw
  nlinarith

lemma interior_singleton_eq_empty {d : ℕ} [NeZero d] (x0 : Fin d → ℝ) :
    interior ({x0} : Set (Fin d → ℝ)) = ∅ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  inhabit (Fin d)
  let i0 : Fin d := default
  have hw : (Pi.single i0 (1 : ℝ) : Fin d → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    simp at this
  have hsub : ({x0} : Set (Fin d → ℝ)) ⊆ {x | dot (Pi.single i0 1) x = dot (Pi.single i0 1) x0} := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; rfl
  exact Set.subset_empty_iff.mp
    (interior_hyperplane_eq_empty hw _ ▸ interior_mono hsub)

def normPair {d : ℕ} (p : (Fin d → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  ((Real.sqrt (dot p.1 p.1))⁻¹ • p.1, (Real.sqrt (dot p.1 p.1))⁻¹ * p.2)

def normConstraints {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ)) : Finset ((Fin d → ℝ) × ℝ) := by
  classical
  exact ((cs.filter fun p => decide (p.1 ≠ 0)).map normPair).toFinset

lemma normConstraints_dot_self {d : ℕ} {cs : List ((Fin d → ℝ) × ℝ)}
    {q : (Fin d → ℝ) × ℝ} (hq : q ∈ normConstraints cs) :
    dot q.1 q.1 = 1 ∧ q.1 ≠ 0 := by
  classical
  simp only [normConstraints, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hq
  rcases hq with ⟨p, ⟨_, hp_ne⟩, rfl⟩
  have hpos : 0 < dot p.1 p.1 := dot_self_pos_of_ne_zero hp_ne
  have hd1 : dot (normPair p).1 (normPair p).1 = 1 := by
    simp only [normPair, dot_smul_left, dot_smul_right]
    have hsq := Real.mul_self_sqrt hpos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    linarith
  refine ⟨hd1, fun h0 => ?_⟩
  rw [h0, dot_zero_left] at hd1
  norm_num at hd1

lemma hPoly_eq_normConstraints {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ))
    (hne : (hPoly cs).Nonempty) :
    {x : Fin d → ℝ | ∀ q ∈ normConstraints cs, dot q.1 x ≤ q.2} = hPoly cs := by
  classical
  rcases hne with ⟨x0, hx0⟩
  ext x
  simp only [Set.mem_ofPred_eq, hPoly, normConstraints, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h p hp
    by_cases hp0 : p.1 = 0
    · have h0 := hx0 p hp
      rw [hp0, dot_zero_left] at h0 ⊢
      exact h0
    · have hq := h (normPair p) ⟨p, ⟨hp, hp0⟩, rfl⟩
      have hpos : 0 < (Real.sqrt (dot p.1 p.1))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hp0))
      simp only [normPair, dot_smul_left] at hq
      exact le_of_mul_le_mul_left hq hpos
  · rintro hx _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    have hpos : 0 ≤ (Real.sqrt (dot p.1 p.1))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [normPair, dot_smul_left]
    exact mul_le_mul_of_nonneg_left (hx p hp) hpos

lemma interior_hPoly_eq_normConstraints {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ))
    (hne : (interior (hPoly cs)).Nonempty) :
    interior (hPoly cs) = {x : Fin d → ℝ | ∀ q ∈ normConstraints cs, dot q.1 x < q.2} := by
  have hK_ne : (hPoly cs).Nonempty := hne.mono interior_subset
  have hK_eq := hPoly_eq_normConstraints cs hK_ne
  apply Set.Subset.antisymm
  · intro x hx q hq
    rcases normConstraints_dot_self hq with ⟨hq1, hq_ne⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨δ, hδ, hball⟩
    let t : ℝ := δ / (2 * (‖q.1‖ + 1))
    have ht : 0 < t := div_pos hδ (by positivity)
    have hmem : x + t • q.1 ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hden : 0 < 2 * (‖q.1‖ + 1) := by positivity
      calc
        δ / (2 * (‖q.1‖ + 1)) * ‖q.1‖ ≤ δ / (2 * (‖q.1‖ + 1)) * (‖q.1‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = δ / 2 := by field_simp [ne_of_gt hden]
        _ < δ := by linarith
    have hy : x + t • q.1 ∈ hPoly cs := hball hmem
    rw [← hK_eq] at hy
    have hle := hy q hq
    rw [dot_add_right, dot_smul_right, hq1, mul_one] at hle
    linarith
  · have hopen : IsOpen {x : Fin d → ℝ | ∀ q ∈ normConstraints cs, dot q.1 x < q.2} := by
      have heq : {x : Fin d → ℝ | ∀ q ∈ normConstraints cs, dot q.1 x < q.2} =
          ⋂ q ∈ normConstraints cs, {x : Fin d → ℝ | dot q.1 x < q.2} := by ext; simp
      rw [heq]
      exact isOpen_biInter_finset fun q _ =>
        isOpen_lt (continuous_dot_right q.1) continuous_const
    have hsub : {x : Fin d → ℝ | ∀ q ∈ normConstraints cs, dot q.1 x < q.2} ⊆ hPoly cs := by
      rw [← hK_eq]
      exact fun x hx q hq => (hx q hq).le
    exact interior_maximal hsub hopen

lemma closure_interior_hPoly {d : ℕ} (cs : List ((Fin d → ℝ) × ℝ))
    (hne : (interior (hPoly cs)).Nonempty) :
    closure (interior (hPoly cs)) = hPoly cs := by
  apply Set.Subset.antisymm (closure_minimal interior_subset (isClosed_hPoly cs))
  rcases hne with ⟨x0, hx0⟩
  have hint_eq := interior_hPoly_eq_normConstraints cs ⟨x0, hx0⟩
  have hK_eq := hPoly_eq_normConstraints cs ⟨x0, interior_subset hx0⟩
  rw [hint_eq] at hx0
  intro x hx
  rw [← hK_eq] at hx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let t : ℝ := min (1 / 2) (δ / (2 * (‖x0 - x‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • x + t • x0, ?_, ?_⟩
  · rw [hint_eq]
    intro q hq
    rw [dot_add_right, dot_smul_right, dot_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx q hq) (by linarith : 0 ≤ 1 - t)
    have h2 := mul_lt_mul_of_pos_left (hx0 q hq) ht0
    linarith
  · rw [dist_comm, dist_eq_norm]
    have hdiff : (1 - t) • x + t • x0 - x = t • (x0 - x) := by ext i; simp; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hle : t ≤ δ / (2 * (‖x0 - x‖ + 1)) := min_le_right _ _
    have hden : 0 < 2 * (‖x0 - x‖ + 1) := by positivity
    calc
      t * ‖x0 - x‖ ≤ δ / (2 * (‖x0 - x‖ + 1)) * (‖x0 - x‖ + 1) :=
        mul_le_mul hle (by linarith) (norm_nonneg _) (div_pos hδ hden).le
      _ = δ / 2 := by field_simp [ne_of_gt hden]
      _ < δ := by linarith

lemma normConstraints_cross_ne_zero {d : ℕ} {cs : List ((Fin d → ℝ) × ℝ)}
    {x0 : Fin d → ℝ} (hx0 : x0 ∈ interior (hPoly cs))
    {p q : (Fin d → ℝ) × ℝ} (hp : p ∈ normConstraints cs) (hq : q ∈ normConstraints cs)
    (hpq : p ≠ q) :
    (q.2 - dot q.1 x0) • p.1 - (p.2 - dot p.1 x0) • q.1 ≠ 0 := by
  have hint := interior_hPoly_eq_normConstraints cs ⟨x0, hx0⟩
  rw [hint] at hx0
  have hα : 0 < q.2 - dot q.1 x0 := sub_pos.mpr (hx0 q hq)
  have hβ : 0 < p.2 - dot p.1 x0 := sub_pos.mpr (hx0 p hp)
  have hp1 := (normConstraints_dot_self hp).1
  have hq1 := (normConstraints_dot_self hq).1
  intro hzero
  have heq_vec : (q.2 - dot q.1 x0) • p.1 = (p.2 - dot p.1 x0) • q.1 := sub_eq_zero.mp hzero
  have hdot := congrArg (fun v => dot v v) heq_vec
  simp only [dot_smul_left, dot_smul_right, hp1, hq1, mul_one] at hdot
  have hab_eq : q.2 - dot q.1 x0 = p.2 - dot p.1 x0 := by nlinarith
  have hpq1 : p.1 = q.1 := by
    ext i
    have hi := congrFun heq_vec i
    simp only [Pi.smul_apply, smul_eq_mul, hab_eq] at hi
    exact mul_left_cancel₀ (ne_of_gt hβ) hi
  have hpq2 : p.2 = q.2 := by
    rw [hpq1] at hab_eq
    linarith
  exact hpq (Prod.ext hpq1 hpq2)

structure SimplexTriangulation (d : ℕ) (K : Set (Fin d → ℝ)) where
  count : ℕ
  simplex : Fin count → (Fin (d + 1) → (Fin d → ℝ))
  indep : ∀ s, LinearIndependent ℝ (fun j : Fin d => simplex s j.succ - simplex s 0)
  cover : (⋃ s, closedSimplex d (simplex s)) = K
  disjoint_open : Pairwise (fun s1 s2 => Disjoint (openSimplex d (simplex s1)) (openSimplex d (simplex s2)))

def triangulate_hPoly_1 (cs : List ((Fin 1 → ℝ) × ℝ))
    (hbound : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ hPoly cs, ∀ i : Fin 1, |x i| ≤ R)
    (hint : (interior (hPoly cs)).Nonempty) :
    SimplexTriangulation 1 (hPoly cs) := by
  let K := hPoly cs
  let R : ℝ := Classical.choose hbound
  have hR : ∀ x ∈ hPoly cs, ∀ i : Fin 1, |x i| ≤ R := (Classical.choose_spec hbound).2
  have hK_comp : IsCompact K := isCompact_hPoly_of_bounded cs hR
  let x0 : Fin 1 → ℝ := Classical.choose hint
  have hx0 : x0 ∈ interior K := Classical.choose_spec hint
  have hK_ne : K.Nonempty := ⟨x0, interior_subset hx0⟩
  let s : Set ℝ := (fun x : Fin 1 → ℝ => x 0) '' K
  have hs_comp : IsCompact s := hK_comp.image (continuous_apply 0)
  have hs_ne : s.Nonempty := hK_ne.image _
  let α : ℝ := sInf s
  let β : ℝ := sSup s
  have hα_mem : α ∈ s := hs_comp.sInf_mem hs_ne
  have hβ_mem : β ∈ s := hs_comp.sSup_mem hs_ne
  have hα_lt_β : α < β := by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx0) with ⟨δ, hδ, hball⟩
    let xm : Fin 1 → ℝ := fun _ => x0 0 - δ / 2
    let xp : Fin 1 → ℝ := fun _ => x0 0 + δ / 2
    have habs_δ : |δ| = δ := abs_of_pos hδ
    have hxm : xm ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      intro i; fin_cases i
      simp [xm, Real.norm_eq_abs, habs_δ]; linarith)
    have hxp : xp ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      intro i; fin_cases i
      simp [xp, Real.norm_eq_abs, habs_δ]; linarith)
    have h1 : α ≤ x0 0 - δ / 2 := csInf_le hs_comp.bddBelow ⟨xm, hxm, rfl⟩
    have h2 : x0 0 + δ / 2 ≤ β := le_csSup hs_comp.bddAbove ⟨xp, hxp, rfl⟩
    linarith
  have hK_eq_Icc : K = {x : Fin 1 → ℝ | α ≤ x 0 ∧ x 0 ≤ β} := by
    ext x
    constructor
    · intro hx
      exact ⟨csInf_le hs_comp.bddBelow ⟨x, hx, rfl⟩, le_csSup hs_comp.bddAbove ⟨x, hx, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      rcases hα_mem with ⟨xa, hxa, hxa0⟩
      rcases hβ_mem with ⟨xb, hxb, hxb0⟩
      let t : ℝ := (x 0 - α) / (β - α)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hx_comb : x = (1 - t) • xa + t • xb := by
        ext i; fin_cases i
        dsimp only at hxa0 hxb0
        change x 0 = (1 - t) * xa 0 + t * xb 0
        rw [hxa0, hxb0]
        dsimp [t]
        field_simp [ne_of_gt (sub_pos.mpr hα_lt_β)]
        ring
      rw [hx_comb]
      exact hPoly_affine_mem cs hxa hxb ht1 ht0 (by ring)
  let p : Fin 2 → (Fin 1 → ℝ) := ![fun _ => α, fun _ => β]
  refine
    { count := 1
      simplex := fun _ => p
      indep := fun _ => by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        fin_cases j
        have h0 := congrFun hc 0
        simp only [Fin.sum_univ_one, Pi.smul_apply, Pi.sub_apply, p,
          Matrix.cons_val_zero, smul_eq_mul, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (sub_pos.mpr hα_lt_β))
      cover := by
        rw [Set.iUnion_const]
        change closedSimplex 1 p = K
        rw [hK_eq_Icc]
        ext x
        simp only [closedSimplex, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨b, hb, hsum, rfl⟩
          rw [Fin.sum_univ_two] at hsum ⊢
          simp only [Pi.add_apply, Pi.smul_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul]
          have hb0_eq : b 0 = 1 - b 1 := by linarith
          rw [hb0_eq]
          constructor <;> nlinarith [hb 0, hb 1, hα_lt_β]
        · rintro ⟨h1, h2⟩
          let t : ℝ := (x 0 - α) / (β - α)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
          have ht1 : 0 ≤ 1 - t := by
            have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          refine ⟨![1 - t, t], ?_, by simp [Fin.sum_univ_two], ?_⟩
          · intro k; fin_cases k <;> simp [ht0, ht1]
          · ext i; fin_cases i
            rw [Fin.sum_univ_two]
            change (1 - t) * α + t * β = x 0
            dsimp [t]
            field_simp [ne_of_gt (sub_pos.mpr hα_lt_β)]
            ring
      disjoint_open := fun i j hij => False.elim (hij (Subsingleton.elim i j)) }

def projFacet {d : ℕ} (k0 : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  k0.removeNth x

def liftFacet {d : ℕ} (a : Fin (d + 1) → ℝ) (b : ℝ) (k0 : Fin (d + 1))
    (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  k0.insertNth ((b - ∑ j : Fin d, a (k0.succAbove j) * y j) / a k0) y

lemma projFacet_liftFacet {d : ℕ} (a : Fin (d + 1) → ℝ) (b : ℝ) (k0 : Fin (d + 1))
    (y : Fin d → ℝ) :
    projFacet k0 (liftFacet a b k0 y) = y := by
  simp [projFacet, liftFacet]

lemma dot_liftFacet_self {d : ℕ} {a : Fin (d + 1) → ℝ} (b : ℝ) {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) (y : Fin d → ℝ) :
    dot a (liftFacet a b k0 y) = b := by
  unfold dot liftFacet
  rw [Fin.sum_univ_succAbove _ k0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mul_div_cancel₀ _ hk0]
  ring

lemma liftFacet_projFacet_diff {d : ℕ} {a : Fin (d + 1) → ℝ} (b : ℝ) {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) (x : Fin (d + 1) → ℝ) :
    x - liftFacet a b k0 (projFacet k0 x) =
      ((dot a x - b) / a k0) • Pi.single k0 1 := by
  ext i
  by_cases hik : i = k0
  · subst hik
    simp only [Pi.sub_apply, liftFacet, projFacet, Fin.removeNth_apply, Fin.insertNth_apply_same,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, dot]
    rw [Fin.sum_univ_succAbove _ i]
    field_simp [hk0]
    ring
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    simp [liftFacet, projFacet, Fin.removeNth_apply]

lemma liftFacet_projFacet_of_dot_eq {d : ℕ} {a : Fin (d + 1) → ℝ} {b : ℝ} {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) {x : Fin (d + 1) → ℝ} (hx : dot a x = b) :
    liftFacet a b k0 (projFacet k0 x) = x := by
  have hdiff := liftFacet_projFacet_diff b hk0 x
  rw [hx, sub_self, zero_div, zero_smul, sub_eq_zero] at hdiff
  exact hdiff.symm

lemma continuous_liftFacet {d : ℕ} (a : Fin (d + 1) → ℝ) (b : ℝ) (k0 : Fin (d + 1)) :
    Continuous (liftFacet a b k0) := by
  rw [continuous_pi_iff]
  intro i
  by_cases hik : i = k0
  · subst hik
    have hfun : (fun y : Fin d → ℝ => liftFacet a b i y i) =
        fun y => (b - ∑ j : Fin d, a (i.succAbove j) * y j) / a i := by
      ext y; simp [liftFacet]
    rw [hfun]
    fun_prop
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    have hfun : (fun y : Fin d → ℝ => liftFacet a b k0 y (k0.succAbove j)) = fun y => y j := by
      ext y; simp [liftFacet]
    rw [hfun]
    exact continuous_apply j

lemma liftFacet_affine_comb {d : ℕ} {a : Fin (d + 1) → ℝ} (b : ℝ) {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → (Fin d → ℝ))
    (hsum : ∑ r ∈ s, c r = 1) :
    liftFacet a b k0 (∑ r ∈ s, c r • p r) = ∑ r ∈ s, c r • liftFacet a b k0 (p r) := by
  symm
  have hdot : dot a (∑ r ∈ s, c r • liftFacet a b k0 (p r)) = b := by
    rw [dot_sum_right]
    simp_rw [dot_smul_right, dot_liftFacet_self b hk0, ← Finset.sum_mul, hsum, one_mul]
  rw [← liftFacet_projFacet_of_dot_eq hk0 hdot]
  congr 1
  ext j
  simp [projFacet, Fin.removeNth_apply, Finset.sum_apply, liftFacet]

def pullConstraint {d : ℕ} (a : Fin (d + 1) → ℝ) (b : ℝ) (k0 : Fin (d + 1))
    (q : (Fin (d + 1) → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  (fun j => q.1 (k0.succAbove j) - (q.1 k0 / a k0) * a (k0.succAbove j),
   q.2 - (q.1 k0 / a k0) * b)

lemma dot_pullConstraint {d : ℕ} {a : Fin (d + 1) → ℝ} (b : ℝ) {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) (q : (Fin (d + 1) → ℝ) × ℝ) (y : Fin d → ℝ) :
    dot (pullConstraint a b k0 q).1 y ≤ (pullConstraint a b k0 q).2 ↔
      dot q.1 (liftFacet a b k0 y) ≤ q.2 := by
  have heq : dot q.1 (liftFacet a b k0 y) - q.2 =
      dot (pullConstraint a b k0 q).1 y - (pullConstraint a b k0 q).2 := by
    unfold dot liftFacet pullConstraint
    dsimp only
    rw [Fin.sum_univ_succAbove _ k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, sub_mul,
      Finset.sum_sub_distrib]
    have hmul : ∑ x : Fin d, q.1 k0 / a k0 * a (k0.succAbove x) * y x =
        (q.1 k0 / a k0) * ∑ x : Fin d, a (k0.succAbove x) * y x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hmul]
    field_simp [hk0]
    ring
  constructor <;> intro h <;> linarith

lemma hPoly_pullConstraints {d : ℕ} {a : Fin (d + 1) → ℝ} (b : ℝ) {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) (cs : List ((Fin (d + 1) → ℝ) × ℝ)) :
    hPoly (cs.map (pullConstraint a b k0)) = {y : Fin d → ℝ | liftFacet a b k0 y ∈ hPoly cs} := by
  ext y
  simp only [hPoly, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · intro h q hq
    exact (dot_pullConstraint b hk0 q y).mp (h _ ⟨q, hq, rfl⟩)
  · rintro h _ ⟨q, hq, rfl⟩
    exact (dot_pullConstraint b hk0 q y).mpr (h q hq)

def coneSimplex {d : ℕ} (x0 : Fin (d + 1) → ℝ)
    (L : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (q : Fin (d + 1) → (Fin d → ℝ)) : Fin (d + 2) → (Fin (d + 1) → ℝ) :=
  Fin.cons x0 (fun m => L (q m))

lemma coneSimplex_indep {d : ℕ} {x0 : Fin (d + 1) → ℝ}
    {a : Fin (d + 1) → ℝ} {b : ℝ} {k0 : Fin (d + 1)}
    (hk0 : a k0 ≠ 0) (hx0 : dot a x0 < b)
    {q : Fin (d + 1) → (Fin d → ℝ)}
    (hq : LinearIndependent ℝ (fun j : Fin d => q j.succ - q 0)) :
    LinearIndependent ℝ (fun m : Fin (d + 1) =>
      coneSimplex x0 (liftFacet a b k0) q m.succ - coneSimplex x0 (liftFacet a b k0) q 0) := by
  let L := liftFacet a b k0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [coneSimplex, Fin.cons_succ, Fin.cons_zero] at hc
  have hcsum : ∑ m : Fin (d + 1), c m = 0 := by
    have hd := congrArg (dot a) hc
    rw [dot_zero_right, dot_sum_right] at hd
    have hterm : ∀ m : Fin (d + 1),
        dot a (c m • (liftFacet a b k0 (q m) - x0)) = c m * (b - dot a x0) := by
      intro m
      rw [dot_smul_right, dot_sub_right, dot_liftFacet_self b hk0]
    have hsum_eq : (∑ m : Fin (d + 1), dot a (c m • (liftFacet a b k0 (q m) - x0))) =
        (∑ m : Fin (d + 1), c m) * (b - dot a x0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => hterm m
    rw [hsum_eq] at hd
    exact (mul_eq_zero.mp hd).resolve_right (ne_of_gt (sub_pos.mpr hx0))
  have hc0 : c 0 = -∑ j : Fin d, c j.succ := by
    rw [Fin.sum_univ_succ] at hcsum; linarith
  have hcomb_L : ∑ j : Fin d, c j.succ • (L (q j.succ) - L (q 0)) = 0 := by
    rw [Fin.sum_univ_succ, hc0] at hc
    ext i
    have hi := congrFun hc i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    have hsum_dist : (-∑ j : Fin d, c j.succ) * (L (q 0) i - x0 i) =
        -∑ j : Fin d, c j.succ * (L (q 0) i - x0 i) := by
      rw [neg_mul, Finset.sum_mul]
    rw [hsum_dist] at hi
    have hdiff : (∑ j : Fin d, c j.succ * (L (q j.succ) i - L (q 0) i)) =
        (-∑ j : Fin d, c j.succ * (L (q 0) i - x0 i)) +
          ∑ j : Fin d, c j.succ * (L (q j.succ) i - x0 i) := by
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hcomb_q : ∑ j : Fin d, c j.succ • (q j.succ - q 0) = 0 := by
    ext j
    have hj := congrFun hcomb_L (k0.succAbove j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
    convert hj using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [L, liftFacet]
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hcj : ∀ j : Fin d, c j.succ = 0 := Fintype.linearIndependent_iff.mp hq _ hcomb_q
  intro m
  refine Fin.cases ?_ hcj m
  simp [hc0, hcj]

lemma closedSimplex_coneSimplex {d : ℕ} {x0 : Fin (d + 1) → ℝ}
    {a : Fin (d + 1) → ℝ} {b : ℝ} {k0 : Fin (d + 1)} (hk0 : a k0 ≠ 0)
    (q : Fin (d + 1) → (Fin d → ℝ)) :
    closedSimplex (d + 1) (coneSimplex x0 (liftFacet a b k0) q) =
      {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ closedSimplex d q,
        (1 - t) • x0 + t • liftFacet a b k0 y = x} := by
  let L := liftFacet a b k0
  ext x
  simp only [closedSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw0, hwsum, rfl⟩
    rw [Fin.sum_univ_succ] at hwsum ⊢
    simp only [coneSimplex, Fin.cons_zero, Fin.cons_succ]
    by_cases hw_one : w 0 = 1
    · have hrest0 : ∀ m : Fin (d + 1), w m.succ = 0 := fun m => by
        have hm := Finset.single_le_sum (fun r _ => hw0 r.succ) (Finset.mem_univ m)
        linarith [hw0 m.succ]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, q 0,
        vertex_mem_closedSimplex d q 0, ?_⟩
      simp [hw_one, hrest0]
    · have hw_lt1 : w 0 < 1 := lt_of_le_of_ne (by
        have hsum_nonneg : 0 ≤ ∑ m : Fin (d + 1), w m.succ := Finset.sum_nonneg fun m _ => hw0 m.succ
        linarith) hw_one
      let t : ℝ := 1 - w 0
      have ht_pos : 0 < t := sub_pos.mpr hw_lt1
      have ht_le1 : t ≤ 1 := by dsimp [t]; linarith [hw0 0]
      let c : Fin (d + 1) → ℝ := fun m => w m.succ / t
      have hc0 : ∀ m, 0 ≤ c m := fun m => div_nonneg (hw0 m.succ) ht_pos.le
      have hcsum : ∑ m : Fin (d + 1), c m = 1 := by
        simp only [c, ← Finset.sum_div]
        rw [div_eq_one_iff_eq (ne_of_gt ht_pos)]
        dsimp [t]; linarith
      refine ⟨t, ⟨ht_pos.le, ht_le1⟩, ∑ m, c m • q m, ⟨c, hc0, hcsum, rfl⟩, ?_⟩
      rw [liftFacet_affine_comb b hk0 Finset.univ c q hcsum, Finset.smul_sum]
      have h1t : 1 - t = w 0 := by dsimp [t]; ring
      rw [h1t]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul]
      congr 1
      dsimp [c]
      exact mul_div_cancel₀ _ (ne_of_gt ht_pos)
  · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨c, hc0, hcsum, rfl⟩, rfl⟩
    refine ⟨Fin.cons (1 - t) (fun m => t * c m), ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases (by simp; linarith) (fun m => mul_nonneg ht0 (hc0 m)) r
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hcsum, mul_one]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, coneSimplex]
      congr 1
      rw [liftFacet_affine_comb b hk0 Finset.univ c q hcsum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => mul_smul t (c m) _

lemma openSimplex_coneSimplex {d : ℕ} {x0 : Fin (d + 1) → ℝ}
    {a : Fin (d + 1) → ℝ} {b : ℝ} {k0 : Fin (d + 1)} (hk0 : a k0 ≠ 0)
    (q : Fin (d + 1) → (Fin d → ℝ)) :
    openSimplex (d + 1) (coneSimplex x0 (liftFacet a b k0) q) =
      {x | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ openSimplex d q,
        (1 - t) • x0 + t • liftFacet a b k0 y = x} := by
  ext x
  simp only [openSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw_pos, hwsum, rfl⟩
    rw [Fin.sum_univ_succ] at hwsum ⊢
    simp only [coneSimplex, Fin.cons_zero, Fin.cons_succ]
    have hw_lt1 : w 0 < 1 := by
      have hpos_rest : 0 < ∑ m : Fin (d + 1), w m.succ :=
        Finset.sum_pos (fun m _ => hw_pos m.succ) Finset.univ_nonempty
      linarith
    let t : ℝ := 1 - w 0
    have ht0 : 0 < t := sub_pos.mpr hw_lt1
    have ht1 : t < 1 := by dsimp [t]; linarith [hw_pos 0]
    let c : Fin (d + 1) → ℝ := fun m => w m.succ / t
    have hc_pos : ∀ m, 0 < c m := fun m => div_pos (hw_pos m.succ) ht0
    have hcsum : ∑ m : Fin (d + 1), c m = 1 := by
      simp only [c, ← Finset.sum_div]
      rw [div_eq_one_iff_eq (ne_of_gt ht0)]
      dsimp [t]; linarith
    refine ⟨t, ⟨ht0, ht1⟩, ∑ m, c m • q m, ⟨c, hc_pos, hcsum, rfl⟩, ?_⟩
    rw [liftFacet_affine_comb b hk0 Finset.univ c q hcsum, Finset.smul_sum]
    have h1t : 1 - t = w 0 := by dsimp [t]; ring
    rw [h1t]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]
    congr 1
    exact mul_div_cancel₀ _ (ne_of_gt ht0)
  · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨c, hc_pos, hcsum, rfl⟩, rfl⟩
    refine ⟨Fin.cons (1 - t) (fun m => t * c m), ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases (by simp; linarith) (fun m => mul_pos ht0 (hc_pos m)) r
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hcsum, mul_one]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, coneSimplex]
      congr 1
      rw [liftFacet_affine_comb b hk0 Finset.univ c q hcsum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => mul_smul t (c m) _

def triangulate_hPoly_step (d : ℕ) [NeZero d]
    (tri_d : ∀ (cs_d : List ((Fin d → ℝ) × ℝ)),
      (∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ hPoly cs_d, ∀ j : Fin d, |y j| ≤ R) →
      (interior (hPoly cs_d)).Nonempty →
      SimplexTriangulation d (hPoly cs_d))
    (cs : List ((Fin (d + 1) → ℝ) × ℝ))
    (hbound : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ hPoly cs, ∀ i : Fin (d + 1), |x i| ≤ R)
    (hint : (interior (hPoly cs)).Nonempty) :
    SimplexTriangulation (d + 1) (hPoly cs) := by
  classical
  let K := hPoly cs
  let x0 : Fin (d + 1) → ℝ := Classical.choose hint
  have hx0 : x0 ∈ interior K := Classical.choose_spec hint
  let S := normConstraints cs
  have hK_eq : {x : Fin (d + 1) → ℝ | ∀ p ∈ S, dot p.1 x ≤ p.2} = K :=
    hPoly_eq_normConstraints cs ⟨x0, interior_subset hx0⟩
  have hint_eq : interior K = {x : Fin (d + 1) → ℝ | ∀ p ∈ S, dot p.1 x < p.2} :=
    interior_hPoly_eq_normConstraints cs ⟨x0, hx0⟩
  have hx0_lt : ∀ p ∈ S, dot p.1 x0 < p.2 := by
    have := hx0; rwa [hint_eq] at this
  let idxOf : ∀ p ∈ S, Fin (d + 1) := fun p hp =>
    Classical.choose (Function.ne_iff.mp (normConstraints_dot_self hp).2)
  have hidxOf : ∀ (p : (Fin (d + 1) → ℝ) × ℝ) (hp : p ∈ S), p.1 (idxOf p hp) ≠ 0 :=
    fun p hp => Classical.choose_spec (Function.ne_iff.mp (normConstraints_dot_self hp).2)
  let facetCs : ∀ p ∈ S, List ((Fin d → ℝ) × ℝ) := fun p hp =>
    cs.map (pullConstraint p.1 p.2 (idxOf p hp))
  have hfacet_eq : ∀ (p : (Fin (d + 1) → ℝ) × ℝ) (hp : p ∈ S),
      hPoly (facetCs p hp) = {y : Fin d → ℝ | liftFacet p.1 p.2 (idxOf p hp) y ∈ K} :=
    fun p hp => hPoly_pullConstraints p.2 (hidxOf p hp) cs
  have hfacet_bound : ∀ (p : (Fin (d + 1) → ℝ) × ℝ) (hp : p ∈ S),
      ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ hPoly (facetCs p hp), ∀ j : Fin d, |y j| ≤ R := by
    intro p hp
    rcases hbound with ⟨R, hR0, hR⟩
    refine ⟨R, hR0, fun y hy j => ?_⟩
    rw [hfacet_eq p hp] at hy
    have := hR _ hy ((idxOf p hp).succAbove j)
    simpa [liftFacet] using this
  let activePred : ∀ p ∈ S, Prop := fun p hp => (interior (hPoly (facetCs p hp))).Nonempty
  let S_act : Finset {p // p ∈ S} := S.attach.filter fun p => activePred p.1 p.2
  let subTri : ∀ u : S_act, SimplexTriangulation d (hPoly (facetCs u.1.1 u.1.2)) := fun u =>
    tri_d (facetCs u.1.1 u.1.2) (hfacet_bound u.1.1 u.1.2)
      ((Finset.mem_filter.mp u.2).2)
  let Idx := Σ u : S_act, Fin (subTri u).count
  let equivIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let mkSimplex : Idx → (Fin (d + 2) → (Fin (d + 1) → ℝ)) := fun ⟨u, s⟩ =>
    coneSimplex x0 (liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2)) ((subTri u).simplex s)
  refine
    { count := Fintype.card Idx
      simplex := fun r => mkSimplex (equivIdx.symm r)
      indep := fun r => by
        rcases equivIdx.symm r with ⟨u, s⟩
        exact coneSimplex_indep (hidxOf u.1.1 u.1.2) (hx0_lt u.1.1 u.1.2) ((subTri u).indep s)
      cover := ?_
      disjoint_open := ?_ }
  · -- Prove union of closed cones equals K
    have hiUnion_eq : (⋃ r : Fin (Fintype.card Idx), closedSimplex (d + 1) (mkSimplex (equivIdx.symm r))) =
        ⋃ u : S_act, ⋃ s : Fin (subTri u).count, closedSimplex (d + 1) (mkSimplex ⟨u, s⟩) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        rcases h : equivIdx.symm r with ⟨u, s⟩
        exact ⟨u, s, h ▸ hr⟩
      · rintro ⟨u, s, hus⟩
        exact ⟨equivIdx ⟨u, s⟩, by simpa using hus⟩
    rw [hiUnion_eq]
    have hcone_facet : ∀ u : S_act,
        (⋃ s : Fin (subTri u).count, closedSimplex (d + 1) (mkSimplex ⟨u, s⟩)) =
          {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ hPoly (facetCs u.1.1 u.1.2),
            (1 - t) • x0 + t • liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2) y = x} := by
      intro u
      ext x
      simp only [mkSimplex, closedSimplex_coneSimplex (hidxOf u.1.1 u.1.2), Set.mem_iUnion,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, t, ht, y, hy, rfl⟩
        refine ⟨t, ht, y, ?_, rfl⟩
        rw [← (subTri u).cover]
        exact Set.mem_iUnion.mpr ⟨s, hy⟩
      · rintro ⟨t, ht, y, hy, rfl⟩
        rw [← (subTri u).cover] at hy
        rcases Set.mem_iUnion.mp hy with ⟨s, hs⟩
        exact ⟨s, t, ht, y, hs, rfl⟩
    simp_rw [hcone_facet]
    let U_all := ⋃ u : S_act, {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ hPoly (facetCs u.1.1 u.1.2),
      (1 - t) • x0 + t • liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2) y = x}
    change U_all = K
    have hU_closed : IsClosed U_all := by
      refine isClosed_iUnion_of_finite fun u => ?_
      rcases hfacet_bound u.1.1 u.1.2 with ⟨R_u, _, hRu⟩
      have hG_comp : IsCompact (hPoly (facetCs u.1.1 u.1.2)) :=
        isCompact_hPoly_of_bounded _ hRu
      have hprod_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ hPoly (facetCs u.1.1 u.1.2)) :=
        isCompact_Icc.prod hG_comp
      have hcont_map : Continuous (fun ty : ℝ × (Fin d → ℝ) =>
          (1 - ty.1) • x0 + ty.1 • liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2) ty.2) := by
        have hL := continuous_liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2)
        fun_prop
      have himg_eq : {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ hPoly (facetCs u.1.1 u.1.2),
          (1 - t) • x0 + t • liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2) y = x} =
          (fun ty : ℝ × (Fin d → ℝ) =>
            (1 - ty.1) • x0 + ty.1 • liftFacet u.1.1.1 u.1.1.2 (idxOf u.1.1 u.1.2) ty.2) ''
              (Set.Icc (0 : ℝ) 1 ×ˢ hPoly (facetCs u.1.1 u.1.2)) := by
        ext x
        constructor
        · rintro ⟨t, ht, y, hy, rfl⟩
          exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
        · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
          exact ⟨t, ht, y, hy, rfl⟩
      rw [himg_eq]
      exact (hprod_comp.image hcont_map).isClosed
    apply Set.Subset.antisymm
    · -- Every cone lies in K by convexity
      rintro x hxU
      rcases Set.mem_iUnion.mp hxU with ⟨u, t, ⟨ht0, ht1⟩, y, hy, rfl⟩
      rw [hfacet_eq u.1.1 u.1.2] at hy
      exact hPoly_affine_mem cs (interior_subset hx0) hy (by linarith) ht0 (by ring)
    · -- K = closure (interior K) ⊆ U_all via ray exit away from bad hyperplanes
      dsimp only [K]
      rw [← closure_interior_hPoly cs ⟨x0, hx0⟩]
      refine closure_minimal ?_ hU_closed
      intro x hx_int
      -- Show every open ball around x meets U_all, so x ∈ closure U_all = U_all
      rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      let pairs : Finset (((Fin (d + 1) → ℝ) × ℝ) × ((Fin (d + 1) → ℝ) × ℝ)) :=
        (S ×ˢ S).filter fun pq => pq.1 ≠ pq.2
      let badSet : Set (Fin (d + 1) → ℝ) :=
        {x0} ∪ ⋃ pq ∈ pairs,
          {z : Fin (d + 1) → ℝ |
            dot ((pq.2.2 - dot pq.2.1 x0) • pq.1.1 - (pq.1.2 - dot pq.1.1 x0) • pq.2.1) z =
            dot ((pq.2.2 - dot pq.2.1 x0) • pq.1.1 - (pq.1.2 - dot pq.1.1 x0) • pq.2.1) x0}
      have hbad_int : interior badSet = ∅ := by
        refine interior_union_closed_eq_empty isClosed_singleton (interior_singleton_eq_empty x0) ?_
        refine interior_biUnion_eq_empty pairs
          (fun pq _ => isClosed_eq (continuous_dot_right _) continuous_const) ?_
        intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨hpq_mem, hpq_ne⟩
        rcases Finset.mem_product.mp hpq_mem with ⟨hp1, hp2⟩
        exact interior_hyperplane_eq_empty (normConstraints_cross_ne_zero hx0 hp1 hp2 hpq_ne) _
      let N : Set (Fin (d + 1) → ℝ) := Metric.ball x δ ∩ interior K
      have hN_open : IsOpen N := Metric.isOpen_ball.inter isOpen_interior
      have hxN : x ∈ N := ⟨Metric.mem_ball_self hδ, hx_int⟩
      have hnot_sub : ¬ (N ⊆ badSet) := by
        intro hsub
        have := interior_maximal hsub hN_open hxN
        rw [hbad_int] at this
        exact this
      rcases Set.not_subset.mp hnot_sub with ⟨z, ⟨hz_ball, hz_int⟩, hz_not_bad⟩
      refine ⟨z, ?_, by simpa [Metric.mem_ball, dist_comm] using hz_ball⟩
      have hz_ne_x0 : z ≠ x0 := fun h => hz_not_bad (Or.inl h)
      have hz_no_pair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          dot ((q.2 - dot q.1 x0) • p.1 - (p.2 - dot p.1 x0) • q.1) (z - x0) ≠ 0 := by
        intro p hp q hq hpq hzero
        apply hz_not_bad
        right
        refine Set.mem_biUnion (x := (p, q))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩) ?_
        change dot _ z = dot _ x0
        rw [dot_sub_right] at hzero
        linarith
      -- Ray x0 + t • (z - x0) must exit bounded K
      let S_pos := S.filter fun p => 0 < dot p.1 (z - x0)
      have hS_pos_ne : S_pos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (d + 1), (z - x0) i0 ≠ 0 :=
          Function.ne_iff.mp (sub_ne_zero.mpr hz_ne_x0)
        rcases hbound with ⟨R, hR0, hR⟩
        let T_big : ℝ := (R + |x0 i0| + 1) / |(z - x0) i0|
        have hT_pos : 0 < T_big := div_pos (by positivity) (abs_pos.mpr hi0)
        have hmem_K : x0 + T_big • (z - x0) ∈ K := by
          rw [← hK_eq]
          intro p hp
          have hle0 : dot p.1 (z - x0) ≤ 0 := by
            by_contra hgt
            have : p ∈ S_pos := Finset.mem_filter.mpr ⟨hp, not_le.mp hgt⟩
            rw [hemp] at this
            exact Finset.notMem_empty p this
          rw [dot_add_right, dot_smul_right]
          have hmul : T_big * dot p.1 (z - x0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_pos.le hle0
          linarith [hx0_lt p hp]
        have hbound_big := hR _ hmem_K i0
        have hval : (x0 + T_big • (z - x0)) i0 = x0 i0 + T_big * (z - x0) i0 := rfl
        rw [hval] at hbound_big
        have habs_mul : |T_big * (z - x0) i0| = R + |x0 i0| + 1 := by
          rw [abs_mul, abs_of_pos hT_pos]
          dsimp [T_big]
          exact div_mul_cancel₀ _ (abs_ne_zero.mpr hi0)
        have htri := abs_sub_abs_le_abs_sub (T_big * (z - x0) i0) (-x0 i0)
        simp only [sub_neg_eq_add, abs_neg, habs_mul] at htri
        have hcomm : T_big * (z - x0) i0 + x0 i0 = x0 i0 + T_big * (z - x0) i0 := add_comm _ _
        rw [hcomm] at htri
        linarith
      let ratio : ((Fin (d + 1) → ℝ) × ℝ) → ℝ := fun p => (p.2 - dot p.1 x0) / dot p.1 (z - x0)
      obtain ⟨p0, hp0_pos, hp0_min⟩ := S_pos.exists_mem_eq_inf' hS_pos_ne ratio
      rcases Finset.mem_filter.mp hp0_pos with ⟨hp0S, hp0_dot⟩
      let t_star : ℝ := S_pos.inf' hS_pos_ne ratio
      have ht_star_eq : t_star = ratio p0 := hp0_min
      have ht_star_ge1 : 1 ≤ t_star := by
        rw [ht_star_eq]
        dsimp [ratio]
        rw [one_le_div hp0_dot]
        have hzK : z ∈ K := interior_subset hz_int
        rw [← hK_eq] at hzK
        have := hzK p0 hp0S
        rw [dot_sub_right]
        linarith
      have ht_star_pos : 0 < t_star := lt_of_lt_of_le zero_lt_one ht_star_ge1
      let w : Fin (d + 1) → ℝ := x0 + t_star • (z - x0)
      have hw_p0 : dot p0.1 w = p0.2 := by
        simp only [w, dot_add_right, dot_smul_right, ht_star_eq, ratio]
        rw [div_mul_cancel₀ _ (ne_of_gt hp0_dot)]
        ring
      have hw_strict : ∀ q ∈ S, q ≠ p0 → dot q.1 w < q.2 := by
        intro q hq hqp
        by_cases hq_pos : 0 < dot q.1 (z - x0)
        · have hq_mem : q ∈ S_pos := Finset.mem_filter.mpr ⟨hq, hq_pos⟩
          have hle : t_star ≤ ratio q := Finset.inf'_le ratio hq_mem
          have hle_dot : dot q.1 w ≤ q.2 := by
            simp only [w, dot_add_right, dot_smul_right]
            have := (le_div_iff₀ hq_pos).mp hle
            linarith
          refine lt_of_le_of_ne hle_dot ?_
          intro heq
          apply hz_no_pair p0 hp0S q hq hqp.symm
          have h1 : t_star * dot p0.1 (z - x0) = p0.2 - dot p0.1 x0 := by
            simp only [w, dot_add_right, dot_smul_right] at hw_p0; linarith
          have h2 : t_star * dot q.1 (z - x0) = q.2 - dot q.1 x0 := by
            simp only [w, dot_add_right, dot_smul_right] at heq; linarith
          rw [dot_sub_left, dot_smul_left, dot_smul_left]
          have hmul : t_star * ((q.2 - dot q.1 x0) * dot p0.1 (z - x0) -
              (p0.2 - dot p0.1 x0) * dot q.1 (z - x0)) = 0 := by
            linear_combination (q.2 - dot q.1 x0) * h1 - (p0.2 - dot p0.1 x0) * h2
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht_star_pos)
        · simp only [w, dot_add_right, dot_smul_right]
          have hmul : t_star * dot q.1 (z - x0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht_star_pos.le (not_lt.mp hq_pos)
          linarith [hx0_lt q hq]
      -- Show projFacet w ∈ interior (hPoly (facetCs p0 hp0S))
      let y0 : Fin d → ℝ := projFacet (idxOf p0 hp0S) w
      have hLy0 : liftFacet p0.1 p0.2 (idxOf p0 hp0S) y0 = w :=
        liftFacet_projFacet_of_dot_eq (hidxOf p0 hp0S) hw_p0
      have hy0_int : y0 ∈ interior (hPoly (facetCs p0 hp0S)) := by
        rw [hfacet_eq p0 hp0S]
        let U_y : Set (Fin d → ℝ) :=
          ⋂ q ∈ S.erase p0, {y : Fin d → ℝ | dot q.1 (liftFacet p0.1 p0.2 (idxOf p0 hp0S) y) < q.2}
        have hUy_open : IsOpen U_y :=
          isOpen_biInter_finset fun q _ =>
            isOpen_lt ((continuous_dot_right q.1).comp (continuous_liftFacet p0.1 p0.2 (idxOf p0 hp0S)))
              continuous_const
        have hUy_sub : U_y ⊆ {y : Fin d → ℝ | liftFacet p0.1 p0.2 (idxOf p0 hp0S) y ∈ K} := by
          intro y hy
          rw [← hK_eq]
          intro q hq
          by_cases hqp : q = p0
          · subst hqp
            exact (dot_liftFacet_self q.2 (hidxOf q hq) y).le
          · have hlt := Set.mem_iInter₂.mp hy q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
            exact hlt.le
        refine interior_maximal hUy_sub hUy_open ?_
        rw [Set.mem_iInter₂]
        intro q hq
        rcases Finset.mem_erase.mp hq with ⟨hqp, hqS⟩
        change dot q.1 (liftFacet p0.1 p0.2 (idxOf p0 hp0S) y0) < q.2
        rw [hLy0]
        exact hw_strict q hqS hqp
      let u0 : S_act := ⟨⟨p0, hp0S⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨y0, hy0_int⟩⟩⟩
      refine Set.mem_iUnion.mpr ⟨u0, t_star⁻¹, ⟨inv_nonneg.mpr ht_star_pos.le, inv_le_one_of_one_le₀ ht_star_ge1⟩,
        y0, interior_subset hy0_int, ?_⟩
      change (1 - t_star⁻¹) • x0 + t_star⁻¹ • liftFacet p0.1 p0.2 (idxOf p0 hp0S) y0 = z
      rw [hLy0]
      ext i
      simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [ne_of_gt ht_star_pos]
      ring
  · -- Prove pairwise disjointness of open cones
    intro r1 r2 hr_ne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    apply hr_ne
    apply equivIdx.symm.injective
    rcases h1 : equivIdx.symm r1 with ⟨u1, s1⟩
    rcases h2 : equivIdx.symm r2 with ⟨u2, s2⟩
    rw [h1] at hz1
    rw [h2] at hz2
    simp only [mkSimplex, openSimplex_coneSimplex (hidxOf _ _), Set.mem_ofPred_eq] at hz1 hz2
    rcases hz1 with ⟨t1, ⟨ht1_0, ht1_1⟩, y1, hy1, hz1_eq⟩
    rcases hz2 with ⟨t2, ⟨ht2_0, ht2_1⟩, y2, hy2, hz2_eq⟩
    let p1 := u1.1.1
    let hp1 := u1.1.2
    let p2 := u2.1.1
    let hp2 := u2.1.2
    let L1 := liftFacet p1.1 p1.2 (idxOf p1 hp1)
    let L2 := liftFacet p2.1 p2.2 (idxOf p2 hp2)
    have hy1_int : y1 ∈ interior (hPoly (facetCs p1 hp1)) := by
      have hsub : closedSimplex d ((subTri u1).simplex s1) ⊆ hPoly (facetCs p1 hp1) := by
        intro y hy
        rw [← (subTri u1).cover]
        exact Set.mem_iUnion.mpr ⟨s1, hy⟩
      have hopen_eq := openSimplex_eq_interior ((subTri u1).simplex s1) ((subTri u1).indep s1)
      exact interior_mono hsub (hopen_eq ▸ hy1)
    have hy2_int : y2 ∈ interior (hPoly (facetCs p2 hp2)) := by
      have hsub : closedSimplex d ((subTri u2).simplex s2) ⊆ hPoly (facetCs p2 hp2) := by
        intro y hy
        rw [← (subTri u2).cover]
        exact Set.mem_iUnion.mpr ⟨s2, hy⟩
      have hopen_eq := openSimplex_eq_interior ((subTri u2).simplex s2) ((subTri u2).indep s2)
      exact interior_mono hsub (hopen_eq ▸ hy2)
    have hL1_K : L1 y1 ∈ K := by
      have := interior_subset hy1_int; rwa [hfacet_eq p1 hp1] at this
    have hL2_K : L2 y2 ∈ K := by
      have := interior_subset hy2_int; rwa [hfacet_eq p2 hp2] at this
    rw [← hK_eq] at hL1_K hL2_K
    -- Show t1 = t2
    have ht_eq : t1 = t2 := by
      have hd2_1 : dot p2.1 z - dot p2.1 x0 ≤ t1 * (p2.2 - dot p2.1 x0) := by
        rw [← hz1_eq, dot_add_right, dot_smul_right, dot_smul_right]
        have hle := hL1_K p2 hp2
        nlinarith
      have hd2_2 : dot p2.1 z - dot p2.1 x0 = t2 * (p2.2 - dot p2.1 x0) := by
        rw [← hz2_eq, dot_add_right, dot_smul_right, dot_smul_right,
          dot_liftFacet_self p2.2 (hidxOf p2 hp2)]
        ring
      have hd1_2 : dot p1.1 z - dot p1.1 x0 ≤ t2 * (p1.2 - dot p1.1 x0) := by
        rw [← hz2_eq, dot_add_right, dot_smul_right, dot_smul_right]
        have hle := hL2_K p1 hp1
        nlinarith
      have hd1_1 : dot p1.1 z - dot p1.1 x0 = t1 * (p1.2 - dot p1.1 x0) := by
        rw [← hz1_eq, dot_add_right, dot_smul_right, dot_smul_right,
          dot_liftFacet_self p1.2 (hidxOf p1 hp1)]
        ring
      have hp1_pos : 0 < p1.2 - dot p1.1 x0 := sub_pos.mpr (hx0_lt p1 hp1)
      have hp2_pos : 0 < p2.2 - dot p2.1 x0 := sub_pos.mpr (hx0_lt p2 hp2)
      have ht2_le_t1 : t2 ≤ t1 := le_of_mul_le_mul_right (by linarith) hp2_pos
      have ht1_le_t2 : t1 ≤ t2 := le_of_mul_le_mul_right (by linarith) hp1_pos
      linarith
    subst ht_eq
    have hL_eq : L1 y1 = L2 y2 := by
      ext i
      have hi1 := congrFun hz1_eq i
      have hi2 := congrFun hz2_eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2
      exact mul_left_cancel₀ (ne_of_gt ht1_0) (by linarith)
    -- Show u1 = u2
    have hu_eq : u1 = u2 := by
      apply Subtype.ext; apply Subtype.ext
      by_contra hp_ne
      -- y1 ∈ interior (hPoly (facetCs p1 hp1)) and dot p2.1 (L1 y1) = p2.2
      have hdot_max : dot p2.1 (L1 y1) = p2.2 := by
        rw [hL_eq]; exact dot_liftFacet_self p2.2 (hidxOf p2 hp2) y2
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy1_int) with ⟨δ, hδ, hball⟩
      have hconst : ∀ y : Fin d → ℝ, dot p2.1 (L1 y) = p2.2 := by
        intro y
        let v := y - y1
        let ε : ℝ := δ / (2 * (‖v‖ + 1))
        have hε : 0 < ε := div_pos hδ (by positivity)
        have hball_pos : y1 + ε • v ∈ Metric.ball y1 δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
          have hden : 0 < 2 * (‖v‖ + 1) := by positivity
          calc
            δ / (2 * (‖v‖ + 1)) * ‖v‖ ≤ δ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε.le
            _ = δ / 2 := by field_simp [ne_of_gt hden]
            _ < δ := by linarith
        have hball_neg : y1 - ε • v ∈ Metric.ball y1 δ := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos hε]
          have hden : 0 < 2 * (‖v‖ + 1) := by positivity
          calc
            δ / (2 * (‖v‖ + 1)) * ‖v‖ ≤ δ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε.le
            _ = δ / 2 := by field_simp [ne_of_gt hden]
            _ < δ := by linarith
        have hK_pos : L1 (y1 + ε • v) ∈ K := by
          have := hball hball_pos; rwa [hfacet_eq p1 hp1] at this
        have hK_neg : L1 (y1 - ε • v) ∈ K := by
          have := hball hball_neg; rwa [hfacet_eq p1 hp1] at this
        rw [← hK_eq] at hK_pos hK_neg
        have hle_pos := hK_pos p2 hp2
        have hle_neg := hK_neg p2 hp2
        have haff_pos : L1 (y1 + ε • v) = (1 - ε) • L1 y1 + ε • L1 y := by
          have hy_comb : y1 + ε • v = ∑ r : Fin 2, (![1 - ε, ε] r) • (![y1, y] r) := by
            ext j; simp [v, Fin.sum_univ_two]; ring
          dsimp only [L1]
          rw [hy_comb, liftFacet_affine_comb p1.2 (hidxOf p1 hp1) Finset.univ (![1 - ε, ε]) (![y1, y])
            (by simp [Fin.sum_univ_two])]
          simp [Fin.sum_univ_two]
        have haff_neg : L1 (y1 - ε • v) = (1 + ε) • L1 y1 - ε • L1 y := by
          have hy_comb : y1 - ε • v = ∑ r : Fin 2, (![1 + ε, -ε] r) • (![y1, y] r) := by
            ext j; simp [v, Fin.sum_univ_two]; ring
          dsimp only [L1]
          rw [hy_comb, liftFacet_affine_comb p1.2 (hidxOf p1 hp1) Finset.univ (![1 + ε, -ε]) (![y1, y])
            (by simp [Fin.sum_univ_two])]
          simp [Fin.sum_univ_two, neg_smul, sub_eq_add_neg]
        rw [haff_pos, dot_add_right, dot_smul_right, dot_smul_right, hdot_max] at hle_pos
        rw [haff_neg, dot_sub_right, dot_smul_right, dot_smul_right, hdot_max] at hle_neg
        have h1 : ε * (dot p2.1 (L1 y) - p2.2) ≤ 0 := by linarith
        have h2 : 0 ≤ ε * (dot p2.1 (L1 y) - p2.2) := by linarith
        have h0 : ε * (dot p2.1 (L1 y) - p2.2) = 0 := le_antisymm h1 h2
        linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hε)]
      -- Use liftFacet_projFacet_diff at x0 and Pi.single to show cross_vec = 0
      let k1 := idxOf p1 hp1
      let lam : ℝ := p2.1 k1 / p1.1 k1
      have hprop_all : ∀ x : Fin (d + 1) → ℝ, dot p2.1 x - p2.2 = lam * (dot p1.1 x - p1.2) := by
        intro x
        have hdiff := liftFacet_projFacet_diff p1.2 (hidxOf p1 hp1) x
        have hd2 := congrArg (dot p2.1) hdiff
        rw [dot_sub_right, hconst (projFacet k1 x), dot_smul_right] at hd2
        have hsingle : dot p2.1 (Pi.single k1 1) = p2.1 k1 := by
          simp [dot, Pi.single_apply]
        rw [hsingle] at hd2
        rw [hd2]
        dsimp [lam]
        ring
      have hx0_rel := hprop_all x0
      have hp1_x0_pos : 0 < p1.2 - dot p1.1 x0 := sub_pos.mpr (hx0_lt p1 hp1)
      have hp2_x0_pos : 0 < p2.2 - dot p2.1 x0 := sub_pos.mpr (hx0_lt p2 hp2)
      have hlam_eq : p2.2 - dot p2.1 x0 = lam * (p1.2 - dot p1.1 x0) := by linarith
      have hcross0 : (p2.2 - dot p2.1 x0) • p1.1 - (p1.2 - dot p1.1 x0) • p2.1 = 0 := by
        ext i
        have hi_rel : p2.1 i = lam * p1.1 i := by
          have h0 := hprop_all 0
          have hi := hprop_all (Pi.single i 1)
          simp only [dot_zero_right, zero_sub] at h0
          have hs1 : dot p1.1 (Pi.single i 1) = p1.1 i := by simp [dot, Pi.single_apply]
          have hs2 : dot p2.1 (Pi.single i 1) = p2.1 i := by simp [dot, Pi.single_apply]
          rw [hs1, hs2] at hi
          linarith
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlam_eq, hi_rel, Pi.zero_apply]
        ring
      exact normConstraints_cross_ne_zero hx0 hp1 hp2 hp_ne hcross0
    subst hu_eq
    have hy_eq : y1 = y2 := by
      dsimp only [L1, L2, p1, p2] at hL_eq
      have := congrArg (projFacet (idxOf u1.1.1 u1.1.2)) hL_eq
      simpa [projFacet_liftFacet] using this
    subst hy_eq
    have hs_eq : s1 = s2 := by
      by_contra hs_ne
      exact Set.disjoint_left.mp ((subTri u1).disjoint_open hs_ne) hy1 hy2
    subst hs_eq
    rfl

def triangulate_hPoly_2 :
    ∀ (cs : List ((Fin 2 → ℝ) × ℝ)),
      (∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ hPoly cs, ∀ i : Fin 2, |x i| ≤ R) →
      (interior (hPoly cs)).Nonempty →
      SimplexTriangulation 2 (hPoly cs) :=
  triangulate_hPoly_step 1 triangulate_hPoly_1

def triangulate_hPoly_3 :
    ∀ (cs : List (X3 × ℝ)),
      (∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ hPoly cs, ∀ i : Fin 3, |x i| ≤ R) →
      (interior (hPoly cs)).Nonempty →
      SimplexTriangulation 3 (hPoly cs) :=
  triangulate_hPoly_step 2 triangulate_hPoly_2


/-! ### Section 4B: Multiset Refinements, Common Refinement, and Geometric Subdivisions -/

def piecesMultiset {g : Geometry} (P : Polyhedron g) : Multiset (Tetrahedron g) :=
  ∑ i : Fin P.count, {P.piece i}

def IsSubdiv {g : Geometry} (T : Tetrahedron g) (M : Multiset (Tetrahedron g)) : Prop :=
  ∃ U : Polyhedron g, region U = closedTetrahedron T ∧ piecesMultiset U = M

lemma IsSubdiv.refl {g : Geometry} (T : Tetrahedron g) : IsSubdiv T {T} := by
  let U : Polyhedron g :=
    { count := 1
      piece := fun _ => T
      disjoint_interior := fun i j hij => False.elim (hij (Subsingleton.elim i j)) }
  refine ⟨U, ?_, ?_⟩
  · simp [region, U, Set.iUnion_const]
  · simp [piecesMultiset, U]

lemma multiset_sum_sigma {α : Type*} {m : ℕ} {n : Fin m → ℕ}
    (f : (Σ i : Fin m, Fin (n i)) → α)
    (e : (Σ i : Fin m, Fin (n i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (n i)))) :
    (∑ k : Fin (Fintype.card (Σ i : Fin m, Fin (n i))), ({f (e.symm k)} : Multiset α)) =
      ∑ i : Fin m, ∑ r : Fin (n i), ({f ⟨i, r⟩} : Multiset α) := by
  calc
    (∑ k, ({f (e.symm k)} : Multiset α))
      = ∑ p : (Σ i : Fin m, Fin (n i)), ({f p} : Multiset α) :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
    _ = ∑ i : Fin m, ∑ r : Fin (n i), ({f ⟨i, r⟩} : Multiset α) :=
        Fintype.sum_sigma (f := fun p => ({f p} : Multiset α))

lemma glue_polyhedron {g : Geometry} (P : Polyhedron g)
    (M : Fin P.count → Multiset (Tetrahedron g))
    (hsub : ∀ i : Fin P.count, IsSubdiv (P.piece i) (M i)) :
    ∃ Q : Polyhedron g, region Q = region P ∧ piecesMultiset Q = ∑ i : Fin P.count, M i := by
  classical
  let V : ∀ i : Fin P.count, Polyhedron g := fun i => Classical.choose (hsub i)
  have hV_reg : ∀ i, region (V i) = closedTetrahedron (P.piece i) :=
    fun i => (Classical.choose_spec (hsub i)).1
  have hV_mult : ∀ i, piecesMultiset (V i) = M i :=
    fun i => (Classical.choose_spec (hsub i)).2
  let Idx := Σ i : Fin P.count, Fin (V i).count
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pieceOf : Idx → Tetrahedron g := fun p => (V p.1).piece p.2
  let Q : Polyhedron g :=
    { count := Fintype.card Idx
      piece := fun k => pieceOf (e.symm k)
      disjoint_interior := fun k1 k2 hk => by
        dsimp only
        rcases h1 : e.symm k1 with ⟨i1, r1⟩
        rcases h2 : e.symm k2 with ⟨i2, r2⟩
        dsimp only [pieceOf]
        by_cases hi : i1 = i2
        · subst hi
          have hr : r1 ≠ r2 := by
            intro hrr
            subst hrr
            exact hk (e.symm.injective (h1.trans h2.symm))
          exact (V i1).disjoint_interior hr
        · have hsub1 : closedTetrahedron ((V i1).piece r1) ⊆ closedTetrahedron (P.piece i1) := by
            rw [← hV_reg i1]
            exact Set.subset_iUnion (fun r => closedTetrahedron ((V i1).piece r)) r1
          have hsub2 : closedTetrahedron ((V i2).piece r2) ⊆ closedTetrahedron (P.piece i2) := by
            rw [← hV_reg i2]
            exact Set.subset_iUnion (fun r => closedTetrahedron ((V i2).piece r)) r2
          exact (P.disjoint_interior hi).mono
            (openTetrahedron_subset_of_closed_subset hsub1)
            (openTetrahedron_subset_of_closed_subset hsub2) }
  refine ⟨Q, ?_, ?_⟩
  · ext x
    simp only [region, Q, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      rcases h : e.symm k with ⟨i, r⟩
      have hk' : x ∈ closedTetrahedron ((V i).piece r) := by simpa [h, pieceOf] using hk
      refine ⟨i, ?_⟩
      rw [← hV_reg i]
      exact Set.mem_iUnion.mpr ⟨r, hk'⟩
    · rintro ⟨i, hx⟩
      rw [← hV_reg i] at hx
      rcases Set.mem_iUnion.mp hx with ⟨r, hr⟩
      refine ⟨e ⟨i, r⟩, ?_⟩
      rw [e.symm_apply_apply]
      exact hr
  · simp only [piecesMultiset, Q]
    rw [multiset_sum_sigma pieceOf e]
    exact Finset.sum_congr rfl fun i _ => hV_mult i

lemma IsSubdiv.glue {g : Geometry} {T : Tetrahedron g} (U : Polyhedron g)
    (hU : region U = closedTetrahedron T)
    (M : Fin U.count → Multiset (Tetrahedron g))
    (hsub : ∀ i : Fin U.count, IsSubdiv (U.piece i) (M i)) :
    IsSubdiv T (∑ i : Fin U.count, M i) := by
  rcases glue_polyhedron U M hsub with ⟨Q, hQ_reg, hQ_mult⟩
  exact ⟨Q, hQ_reg.trans hU, hQ_mult⟩

lemma multiset_rel_sum_singleton {α β : Type*} {r : α → β → Prop} {ι : Type*}
    (s : Finset ι) (f1 : ι → α) (f2 : ι → β) (h : ∀ i ∈ s, r (f1 i) (f2 i)) :
    Multiset.Rel r (∑ i ∈ s, ({f1 i} : Multiset α)) (∑ i ∈ s, ({f2 i} : Multiset β)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact Multiset.Rel.add
      (Multiset.Rel.cons (h a (Finset.mem_insert_self a t)) Multiset.Rel.zero)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsSubdiv.transport {g : Geometry} {A B : Tetrahedron g} (hAB : Congruent A B)
    {M : Multiset (Tetrahedron g)} (hM : IsSubdiv A M) :
    ∃ N : Multiset (Tetrahedron g), IsSubdiv B N ∧ Multiset.Rel Congruent M N := by
  rcases hAB with ⟨L, hform, hmod, himg⟩
  rcases hM with ⟨U, hU_reg, rfl⟩
  let U' := transportPolyhedron L hform hmod U
  refine ⟨piecesMultiset U', ⟨U', ?_, rfl⟩, ?_⟩
  · rw [region_transportPolyhedron, hU_reg, himg]
  · exact multiset_rel_sum_singleton Finset.univ U.piece U'.piece
      fun i _ => congruent_mapTetra L hform hmod (U.piece i)

inductive MultisetRefines {g : Geometry} :
    Multiset (Tetrahedron g) → Multiset (Tetrahedron g) → Prop
  | zero : MultisetRefines 0 0
  | cons {T : Tetrahedron g} {M N M' : Multiset (Tetrahedron g)} :
      IsSubdiv T N → MultisetRefines M M' → MultisetRefines (T ::ₘ M) (N + M')

lemma MultisetRefines.refl {g : Geometry} (M : Multiset (Tetrahedron g)) :
    MultisetRefines M M := by
  induction M using Multiset.induction_on with
  | empty => exact .zero
  | cons T M ih =>
    simpa [Multiset.singleton_add] using MultisetRefines.cons (IsSubdiv.refl T) ih

lemma MultisetRefines.add {g : Geometry} {M1 M1' M2 M2' : Multiset (Tetrahedron g)}
    (h1 : MultisetRefines M1 M1') (h2 : MultisetRefines M2 M2') :
    MultisetRefines (M1 + M2) (M1' + M2') := by
  induction h1 with
  | zero => simpa using h2
  | cons hT _ ih =>
    rw [Multiset.cons_add, add_assoc]
    exact .cons hT ih

lemma MultisetRefines.zero_left_iff {g : Geometry} {M' : Multiset (Tetrahedron g)} :
    MultisetRefines 0 M' ↔ M' = 0 := by
  constructor
  · intro h
    generalize hZ : (0 : Multiset (Tetrahedron g)) = Z at h
    cases h with
    | zero => rfl
    | cons => simp at hZ
  · rintro rfl; exact .zero

lemma MultisetRefines.singleton_iff {g : Geometry} {T : Tetrahedron g}
    {M' : Multiset (Tetrahedron g)} :
    MultisetRefines {T} M' ↔ IsSubdiv T M' := by
  constructor
  · intro h
    generalize hS : ({T} : Multiset (Tetrahedron g)) = S at h
    cases h with
    | zero => simp at hS
    | @cons T' M N M_rest hT' hM =>
      have hmem : T' ∈ ({T} : Multiset (Tetrahedron g)) := by
        rw [hS]; exact Multiset.mem_cons_self T' M
      have hT_eq : T' = T := Multiset.mem_singleton.mp hmem
      subst hT_eq
      have hM0 : M = 0 := (Multiset.cons_inj_right T').mp (by simpa using hS.symm)
      subst hM0
      rw [MultisetRefines.zero_left_iff.mp hM, add_zero]
      exact hT'
  · intro hT
    simpa using MultisetRefines.cons hT .zero

lemma MultisetRefines.finset_sum {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Tetrahedron g) (sub : ι → Multiset (Tetrahedron g))
    (hsub : ∀ i ∈ s, IsSubdiv (f i) (sub i)) :
    MultisetRefines (∑ i ∈ s, ({f i} : Multiset (Tetrahedron g))) (∑ i ∈ s, sub i) := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact .cons (hsub a (Finset.mem_insert_self a t))
      (ih fun i hi => hsub i (Finset.mem_insert_of_mem hi))

lemma MultisetRefines.split_add {g : Geometry} {M1 M2 K : Multiset (Tetrahedron g)}
    (h : MultisetRefines (M1 + M2) K) :
    ∃ K1 K2 : Multiset (Tetrahedron g),
      K = K1 + K2 ∧ MultisetRefines M1 K1 ∧ MultisetRefines M2 K2 := by
  classical
  generalize hM : M1 + M2 = M at h
  induction h generalizing M1 M2 with
  | zero =>
    have h1 : M1 = 0 := by
      cases M1 using Multiset.induction_on with
      | empty => rfl
      | cons a M1' => simp at hM
    have h2 : M2 = 0 := by subst h1; simpa using hM
    subst h1; subst h2
    exact ⟨0, 0, rfl, .zero, .zero⟩
  | @cons T M_rest N M_rest' hT hrest ih =>
    have hmem : T ∈ M1 + M2 := by rw [hM]; exact Multiset.mem_cons_self T M_rest
    rcases Multiset.mem_add.mp hmem with hT1 | hT2
    · obtain ⟨M1', rfl⟩ := Multiset.exists_cons_of_mem hT1
      rw [Multiset.cons_add] at hM
      have hM_eq : M1' + M2 = M_rest := Multiset.cons_inj_right T |>.mp hM
      rcases ih hM_eq with ⟨K1', K2, rfl, hK1', hK2⟩
      exact ⟨N + K1', K2, (add_assoc N K1' K2).symm, .cons hT hK1', hK2⟩
    · obtain ⟨M2', rfl⟩ := Multiset.exists_cons_of_mem hT2
      have hM_eq : M1 + M2' = M_rest := by
        have hcomm : M1 + (T ::ₘ M2') = T ::ₘ (M1 + M2') := by simp
        rw [hcomm] at hM
        exact Multiset.cons_inj_right T |>.mp hM
      rcases ih hM_eq with ⟨K1, K2', rfl, hK1, hK2'⟩
      refine ⟨K1, N + K2', ?_, hK1, .cons hT hK2'⟩
      abel

lemma MultisetRefines.split_finset_sum {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Tetrahedron g) {K : Multiset (Tetrahedron g)}
    (h : MultisetRefines (∑ i ∈ s, ({f i} : Multiset (Tetrahedron g))) K) :
    ∃ sub : ι → Multiset (Tetrahedron g),
      K = ∑ i ∈ s, sub i ∧ ∀ i ∈ s, IsSubdiv (f i) (sub i) := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.sum_empty] at h
    rw [MultisetRefines.zero_left_iff.mp h]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat] at h
    rcases h.split_add with ⟨K1, K2, rfl, hK1, hK2⟩
    have hK1_sub : IsSubdiv (f a) K1 := MultisetRefines.singleton_iff.mp hK1
    rcases ih hK2 with ⟨sub, rfl, hsub⟩
    refine ⟨fun i => if i = a then K1 else sub i, ?_, ?_⟩
    · rw [Finset.sum_insert hat, if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (if_neg (ne_of_mem_of_not_mem hi hat)).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa using hK1_sub
      · dsimp only
        rw [if_neg (ne_of_mem_of_not_mem hit hat)]
        exact hsub i hit

lemma MultisetRefines.trans {g : Geometry} {M1 M2 M3 : Multiset (Tetrahedron g)}
    (h12 : MultisetRefines M1 M2) (h23 : MultisetRefines M2 M3) :
    MultisetRefines M1 M3 := by
  induction h12 generalizing M3 with
  | zero => exact h23
  | cons hT _ ih =>
    rcases h23.split_add with ⟨K1, K2, rfl, hK1, hK2⟩
    rcases hT with ⟨U, hU_reg, rfl⟩
    rcases hK1.split_finset_sum Finset.univ U.piece with ⟨sub, rfl, hsub⟩
    exact .cons (IsSubdiv.glue U hU_reg sub fun i => hsub i (Finset.mem_univ i)) (ih hK2)

lemma MultisetRefines.transport {g : Geometry} {M1 M2 M1' : Multiset (Tetrahedron g)}
    (hrel : Multiset.Rel Congruent M1 M2) (href : MultisetRefines M1 M1') :
    ∃ M2' : Multiset (Tetrahedron g),
      MultisetRefines M2 M2' ∧ Multiset.Rel Congruent M1' M2' := by
  induction hrel generalizing M1' with
  | zero =>
    rw [MultisetRefines.zero_left_iff.mp href]
    exact ⟨0, .zero, .zero⟩
  | @cons A B L1 L2 hAB _ ih =>
    have hadd : A ::ₘ L1 = {A} + L1 := (Multiset.singleton_add A L1).symm
    rw [hadd] at href
    rcases href.split_add with ⟨N1, L1', rfl, hN1, hL1'⟩
    rcases IsSubdiv.transport hAB (MultisetRefines.singleton_iff.mp hN1) with ⟨N2, hN2, hrelN⟩
    rcases ih hL1' with ⟨L2', hL2', hrelL⟩
    exact ⟨N2 + L2', .cons hN2 hL2', Multiset.Rel.add hrelN hrelL⟩

lemma realize_multisetRefines {g : Geometry} (P : Polyhedron g)
    {M' : Multiset (Tetrahedron g)} (href : MultisetRefines (piecesMultiset P) M') :
    ∃ P' : Polyhedron g, region P' = region P ∧ piecesMultiset P' = M' := by
  rcases href.split_finset_sum Finset.univ P.piece with ⟨sub, rfl, hsub⟩
  exact glue_polyhedron P sub fun i => hsub i (Finset.mem_univ i)

/-! ### Lifting 3D H-Polytope Triangulations to `Tetrahedron g` -/

lemma stdSimplex3_bounded {u : X3} (hu : u ∈ stdSimplex3) (j : Fin 3) : |u j| ≤ 1 := by
  rw [abs_le]
  have hj_le : u j ≤ ∑ m : Fin 3, u m :=
    Finset.single_le_sum (fun m _ => hu.1 m) (Finset.mem_univ j)
  exact ⟨by linarith [hu.1 j], hj_le.trans hu.2⟩

structure LiftedSubpoly {g : Geometry} (T : Tetrahedron g) (K : Set X3) where
  count : ℕ
  piece : Fin count → Tetrahedron g
  subset_T : ∀ s, closedTetrahedron (piece s) ⊆ closedTetrahedron T
  cover_closed : (⋃ s, closedTetrahedron (piece s)) = unChart T '' K
  open_in_int : ∀ s, openTetrahedron (piece s) ⊆ unChart T '' interior K
  disjoint_open : Pairwise (fun s1 s2 => Disjoint (openTetrahedron (piece s1)) (openTetrahedron (piece s2)))

def lift_hPoly_triangulation {g : Geometry} (T : Tetrahedron g) (cs : List (X3 × ℝ))
    (hsub : hPoly cs ⊆ stdSimplex3) (hint : (interior (hPoly cs)).Nonempty) :
    LiftedSubpoly T (hPoly cs) := by
  have hbound : ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ hPoly cs, ∀ j : Fin 3, |u j| ≤ R :=
    ⟨1, zero_le_one, fun u hu j => stdSimplex3_bounded (hsub hu) j⟩
  let tri := triangulate_hPoly_3 cs hbound hint
  have hp_mem : ∀ s : Fin tri.count, ∀ k : Fin 4, tri.simplex s k ∈ stdSimplex3 := fun s k =>
    hsub (tri.cover.subset (Set.mem_iUnion.mpr ⟨s, vertex_mem_closedSimplex 3 (tri.simplex s) k⟩))
  let piece : Fin tri.count → Tetrahedron g := fun s =>
    liftSimplex T (tri.simplex s) (hp_mem s) (tri.indep s)
  refine
    { count := tri.count
      piece := piece
      subset_T := fun s => liftSimplex_closedTetrahedron_subset T _ (hp_mem s) (tri.indep s)
      cover_closed := by
        simp_rw [piece, closedTetrahedron_liftSimplex, ← Set.image_iUnion, tri.cover]
      open_in_int := fun s => by
        rw [openTetrahedron_liftSimplex]
        apply Set.image_mono
        have hopen_eq := openSimplex_eq_interior (tri.simplex s) (tri.indep s)
        rw [hopen_eq]
        exact interior_mono fun u hu => tri.cover.subset (Set.mem_iUnion.mpr ⟨s, hu⟩)
      disjoint_open := fun s1 s2 hs => by
        dsimp only [piece]
        rw [openTetrahedron_liftSimplex, openTetrahedron_liftSimplex, Set.disjoint_left]
        rintro _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, heq⟩
        have hu1_std : u1 ∈ stdSimplex3 :=
          hsub (tri.cover.subset (Set.mem_iUnion.mpr ⟨s1, openSimplex_subset_closedSimplex 3 _ hu1⟩))
        have hu2_std : u2 ∈ stdSimplex3 :=
          hsub (tri.cover.subset (Set.mem_iUnion.mpr ⟨s2, openSimplex_subset_closedSimplex 3 _ hu2⟩))
        have hu_eq : u1 = u2 := by
          have := congrArg (chart T) heq
          rw [chart_unChart T hu2_std, chart_unChart T hu1_std] at this
          exact this.symm
        subst hu_eq
        exact Set.disjoint_left.mp (tri.disjoint_open hs) hu1 hu2 }

def stdSimplex3Cs : List (X3 × ℝ) :=
  [(-Pi.single 0 1, 0), (-Pi.single 1 1, 0), (-Pi.single 2 1, 0), (fun _ => 1, 1)]

lemma hPoly_stdSimplex3Cs : hPoly stdSimplex3Cs = stdSimplex3 := by
  ext u
  simp only [hPoly, stdSimplex3Cs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, dot, Fin.sum_univ_three, Pi.neg_apply, Pi.single_apply,
    stdSimplex3, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2, hsum⟩
    refine ⟨fun j => ?_, by linarith⟩
    fin_cases j <;> simp at h0 h1 h2 ⊢ <;> linarith
  · rintro ⟨hu0, hsum⟩
    have u0 := hu0 0
    have u1 := hu0 1
    have u2 := hu0 2
    simp
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma closure_openStdSimplex3 : closure openStdSimplex3 = stdSimplex3 := by
  have hint_ne : (interior (hPoly stdSimplex3Cs)).Nonempty := by
    rw [hPoly_stdSimplex3Cs, ← openStdSimplex3_eq_interior]
    refine ⟨fun _ => 1 / 4, fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  have hcl := closure_interior_hPoly stdSimplex3Cs hint_ne
  rwa [hPoly_stdSimplex3Cs, ← openStdSimplex3_eq_interior] at hcl

def halfspacePairLE {g : Geometry} (T : Tetrahedron g) (n : X4) : X3 × ℝ :=
  (fun j => form g n (T.vertex j.succ - T.vertex 0), -form g n (T.vertex 0))

def halfspacePairGE {g : Geometry} (T : Tetrahedron g) (n : X4) : X3 × ℝ :=
  (-(halfspacePairLE T n).1, -(halfspacePairLE T n).2)

lemma dot_halfspacePairLE_eq {g : Geometry} (T : Tetrahedron g) (n : X4) (u : X3) :
    dot (halfspacePairLE T n).1 u - (halfspacePairLE T n).2 = form g n (affLift T u) := by
  simp only [dot, halfspacePairLE, affLift, form_add_right, form_smul_right, form_sum_right,
    form_sub_right]
  rw [sub_mul, one_mul, Finset.sum_mul]
  have hsum : ∑ i : Fin 3, (form g n (T.vertex i.succ) - form g n (T.vertex 0)) * u i =
      (∑ i : Fin 3, u i * form g n (T.vertex i.succ)) -
        (∑ i : Fin 3, u i * form g n (T.vertex 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

lemma dot_halfspacePairLE_iff {g : Geometry} (T : Tetrahedron g) (n : X4) (u : X3) :
    dot (halfspacePairLE T n).1 u ≤ (halfspacePairLE T n).2 ↔ form g n (affLift T u) ≤ 0 := by
  have := dot_halfspacePairLE_eq T n u
  constructor <;> intro h <;> linarith

lemma dot_halfspacePairGE_iff {g : Geometry} (T : Tetrahedron g) (n : X4) (u : X3) :
    dot (halfspacePairGE T n).1 u ≤ (halfspacePairGE T n).2 ↔ 0 ≤ form g n (affLift T u) := by
  have hneg : dot (-(halfspacePairLE T n).1) u = -dot (halfspacePairLE T n).1 u := by
    simp [dot, Finset.sum_neg_distrib]
  simp only [halfspacePairGE, hneg]
  have := dot_halfspacePairLE_eq T n u
  constructor <;> intro h <;> linarith

lemma interior_affLift_hyperplane_eq_empty {g : Geometry} (T : Tetrahedron g) {n : X4}
    (hn : n ≠ 0) :
    interior {u : X3 | form g n (affLift T u) = 0} = ∅ := by
  have hset : {u : X3 | form g n (affLift T u) = 0} =
      {u : X3 | dot (halfspacePairLE T n).1 u = (halfspacePairLE T n).2} := by
    ext u
    have := dot_halfspacePairLE_eq T n u
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  by_cases ha : (halfspacePairLE T n).1 = 0
  · have hb_ne : (halfspacePairLE T n).2 ≠ 0 := by
      intro hb0
      apply hn
      rw [← form_eq_zero_iff (g := g)]
      intro y
      rw [← tetra_coord_rep T y, form_sum_right]
      have hv0 : form g n (T.vertex 0) = 0 := by
        dsimp [halfspacePairLE] at hb0; linarith
      have hvj : ∀ j : Fin 3, form g n (T.vertex j.succ) = 0 := by
        intro j
        have hj := congrFun ha j
        simp only [halfspacePairLE, Pi.zero_apply, form_sub_right] at hj
        linarith
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [form_smul_right]
      refine Fin.cases ?_ ?_ i
      · rw [hv0, mul_zero]
      · intro j; rw [hvj j, mul_zero]
    have hemp : {u : X3 | dot (halfspacePairLE T n).1 u = (halfspacePairLE T n).2} = ∅ := by
      ext u; simp [ha, dot_zero_left, hb_ne.symm]
    simp [hemp]
  · exact interior_hyperplane_eq_empty ha _

def tetraConstraints {g : Geometry} (T S : Tetrahedron g) : List (X3 × ℝ) :=
  (List.finRange 4).map fun k => halfspacePairLE T (S.normal k)

lemma hPoly_tetraConstraints {g : Geometry} (T S : Tetrahedron g) :
    hPoly (tetraConstraints T S) = subchartPoly T S := by
  ext u
  simp [hPoly, tetraConstraints, dot_halfspacePairLE_iff, subchartPoly]

lemma hPoly_append {d : ℕ} (cs1 cs2 : List ((Fin d → ℝ) × ℝ)) :
    hPoly (cs1 ++ cs2) = hPoly cs1 ∩ hPoly cs2 := by
  ext x
  simp only [hPoly, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

lemma exists_common_subdiv {g : Geometry} (T : Tetrahedron g)
    {M1 M2 : Multiset (Tetrahedron g)} (h1 : IsSubdiv T M1) (h2 : IsSubdiv T M2) :
    ∃ M3 : Multiset (Tetrahedron g), MultisetRefines M1 M3 ∧ MultisetRefines M2 M3 := by
  classical
  rcases h1 with ⟨U, hU_reg, rfl⟩
  rcases h2 with ⟨V, hV_reg, rfl⟩
  have hUi_sub : ∀ i : Fin U.count, closedTetrahedron (U.piece i) ⊆ closedTetrahedron T := by
    intro i; rw [← hU_reg]; exact Set.subset_iUnion (fun i => closedTetrahedron (U.piece i)) i
  have hVj_sub : ∀ j : Fin V.count, closedTetrahedron (V.piece j) ⊆ closedTetrahedron T := by
    intro j; rw [← hV_reg]; exact Set.subset_iUnion (fun j => closedTetrahedron (V.piece j)) j
  let cellCs : Fin U.count → Fin V.count → List (X3 × ℝ) :=
    fun i j => tetraConstraints T (U.piece i) ++ tetraConstraints T (V.piece j)
  have hcell_eq : ∀ i j, hPoly (cellCs i j) =
      subchartPoly T (U.piece i) ∩ subchartPoly T (V.piece j) := by
    intro i j
    rw [hPoly_append, hPoly_tetraConstraints, hPoly_tetraConstraints]
  have hcell_std : ∀ i j, hPoly (cellCs i j) ⊆ stdSimplex3 := by
    intro i j u hu
    rw [hcell_eq] at hu
    exact subchartPoly_subset_stdSimplex3 (hUi_sub i) hu.1
  let actPred : Fin U.count → Fin V.count → Prop :=
    fun i j => (interior (hPoly (cellCs i j))).Nonempty
  let liftCell : ∀ (i : Fin U.count) (j : Fin V.count), actPred i j →
      LiftedSubpoly T (hPoly (cellCs i j)) :=
    fun i j hact => lift_hPoly_triangulation T (cellCs i j) (hcell_std i j) hact
  have hU_row : ∀ i : Fin U.count,
      IsSubdiv (U.piece i)
        (∑ j ∈ Finset.univ.filter (fun j => actPred i j),
          if hact : actPred i j then
            ∑ r : Fin (liftCell i j hact).count, {(liftCell i j hact).piece r}
          else 0) := by
    intro i
    let J_act := Finset.univ.filter (fun j : Fin V.count => actPred i j)
    let Idx_i := Σ j : J_act, Fin (liftCell i j.1 (Finset.mem_filter.mp j.2).2).count
    let e_i : Idx_i ≃ Fin (Fintype.card Idx_i) := Fintype.equivFin Idx_i
    let pieceWi : Idx_i → Tetrahedron g := fun p =>
      (liftCell i p.1.1 (Finset.mem_filter.mp p.1.2).2).piece p.2
    let W_i : Polyhedron g :=
      { count := Fintype.card Idx_i
        piece := fun k => pieceWi (e_i.symm k)
        disjoint_interior := fun k1 k2 hk => by
          dsimp only
          rcases h1 : e_i.symm k1 with ⟨⟨j1, hj1⟩, r1⟩
          rcases h2 : e_i.symm k2 with ⟨⟨j2, hj2⟩, r2⟩
          dsimp only [pieceWi]
          by_cases hj : j1 = j2
          · subst hj
            have hr : r1 ≠ r2 := by
              intro hrr; subst hrr
              exact hk (e_i.symm.injective (h1.trans h2.symm))
            exact (liftCell i j1 (Finset.mem_filter.mp hj1).2).disjoint_open hr
          · have ho1 := (liftCell i j1 (Finset.mem_filter.mp hj1).2).open_in_int r1
            have ho2 := (liftCell i j2 (Finset.mem_filter.mp hj2).2).open_in_int r2
            have hsub1 : unChart T '' interior (hPoly (cellCs i j1)) ⊆ openTetrahedron (V.piece j1) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [hcell_eq, interior_inter] at hu
              have hu2 := hu.2
              rw [interior_subchartPoly (hVj_sub j1), ← chart_image_openTetrahedron (hVj_sub j1)] at hu2
              rcases hu2 with ⟨y, hy, hyeq⟩
              have hyT := hVj_sub j1 (openTetrahedron_subset_closedTetrahedron _ hy)
              have : y = unChart T u := by rw [← unChart_chart T hyT, hyeq]
              exact this ▸ hy
            have hsub2 : unChart T '' interior (hPoly (cellCs i j2)) ⊆ openTetrahedron (V.piece j2) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [hcell_eq, interior_inter] at hu
              have hu2 := hu.2
              rw [interior_subchartPoly (hVj_sub j2), ← chart_image_openTetrahedron (hVj_sub j2)] at hu2
              rcases hu2 with ⟨y, hy, hyeq⟩
              have hyT := hVj_sub j2 (openTetrahedron_subset_closedTetrahedron _ hy)
              have : y = unChart T u := by rw [← unChart_chart T hyT, hyeq]
              exact this ▸ hy
            exact (V.disjoint_interior hj).mono (ho1.trans hsub1) (ho2.trans hsub2) }
    refine ⟨W_i, ?_, ?_⟩
    · have hreg_eq : region W_i =
          unChart T '' (⋃ j : J_act, hPoly (cellCs i j.1)) := by
        ext x
        simp only [region, W_i, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨k, hk⟩
          rcases h : e_i.symm k with ⟨j, r⟩
          have hk' : x ∈ closedTetrahedron
              ((liftCell i j.1 (Finset.mem_filter.mp j.2).2).piece r) := by
            simpa [h, pieceWi] using hk
          have hmem_u : x ∈ ⋃ s, closedTetrahedron
              ((liftCell i j.1 (Finset.mem_filter.mp j.2).2).piece s) :=
            Set.mem_iUnion.mpr ⟨r, hk'⟩
          rw [(liftCell i j.1 (Finset.mem_filter.mp j.2).2).cover_closed] at hmem_u
          rcases hmem_u with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨j, hu⟩, rfl⟩
        · rintro ⟨u, ⟨j, hu⟩, rfl⟩
          have hmem_u : unChart T u ∈ unChart T '' hPoly (cellCs i j.1) := ⟨u, hu, rfl⟩
          rw [← (liftCell i j.1 (Finset.mem_filter.mp j.2).2).cover_closed] at hmem_u
          rcases Set.mem_iUnion.mp hmem_u with ⟨r, hr⟩
          refine ⟨e_i ⟨j, r⟩, ?_⟩
          rw [e_i.symm_apply_apply]
          exact hr
      rw [hreg_eq, ← unChart_image_subchartPoly (hUi_sub i)]
      congr 1
      let U_chart := ⋃ j : J_act, hPoly (cellCs i j.1)
      have hU_closed : IsClosed U_chart :=
        isClosed_iUnion_of_finite fun j => isClosed_hPoly (cellCs i j.1)
      apply Set.Subset.antisymm
      · rintro u hu
        rcases Set.mem_iUnion.mp hu with ⟨j, hj⟩
        rw [hcell_eq] at hj
        exact hj.1
      · rw [← closure_interior_subchartPoly (hUi_sub i)]
        refine closure_minimal ?_ hU_closed
        intro u hu_int
        change u ∈ U_chart
        rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        let bdry : Fin V.count → Set X3 :=
          fun j => subchartPoly T (V.piece j) \ interior (subchartPoly T (V.piece j))
        have hbdry_closed : ∀ j ∈ (Finset.univ : Finset (Fin V.count)), IsClosed (bdry j) := by
          intro j _
          dsimp only [bdry]
          rw [← hPoly_tetraConstraints]
          exact (isClosed_hPoly _).sdiff isOpen_interior
        have hbdry_empty : ∀ j ∈ (Finset.univ : Finset (Fin V.count)), interior (bdry j) = ∅ :=
          fun j _ => interior_diff_interior_eq_empty _
        have hbad_empty := interior_biUnion_eq_empty Finset.univ hbdry_closed hbdry_empty
        let N_open := Metric.ball u δ ∩ interior (subchartPoly T (U.piece i))
        have hN_open : IsOpen N_open := Metric.isOpen_ball.inter isOpen_interior
        have huN : u ∈ N_open := ⟨Metric.mem_ball_self hδ, hu_int⟩
        have hnot_sub : ¬ (N_open ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin V.count)), bdry j) := by
          intro hsub
          have := interior_maximal hsub hN_open huN
          rw [hbad_empty] at this
          exact this
        rcases Set.not_subset.mp hnot_sub with ⟨y, ⟨hy_ball, hy_intU⟩, hy_not_bdry⟩
        refine ⟨y, ?_, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
        have hy_std : y ∈ stdSimplex3 :=
          subchartPoly_subset_stdSimplex3 (hUi_sub i) (interior_subset hy_intU)
        have hy_V : unChart T y ∈ region V := by
          rw [hV_reg]; exact unChart_mem_closedTetrahedron T hy_std
        rcases Set.mem_iUnion.mp hy_V with ⟨j0, hj0⟩
        have hy_Vj : y ∈ subchartPoly T (V.piece j0) := by
          rw [← chart_image_closedTetrahedron (hVj_sub j0)]
          exact ⟨unChart T y, hj0, chart_unChart T hy_std⟩
        have hy_intVj : y ∈ interior (subchartPoly T (V.piece j0)) := by
          by_contra hnot
          apply hy_not_bdry
          exact Set.mem_biUnion (x := j0) (Finset.mem_univ j0) ⟨hy_Vj, hnot⟩
        have hy_int_cell : y ∈ interior (hPoly (cellCs i j0)) := by
          rw [hcell_eq, interior_inter]
          exact ⟨hy_intU, hy_intVj⟩
        have hj0_act : j0 ∈ J_act := Finset.mem_filter.mpr ⟨Finset.mem_univ j0, ⟨y, hy_int_cell⟩⟩
        exact Set.mem_iUnion.mpr ⟨⟨j0, hj0_act⟩, interior_subset hy_int_cell⟩
    · simp only [piecesMultiset, W_i]
      calc
        (∑ k : Fin (Fintype.card Idx_i), ({pieceWi (e_i.symm k)} : Multiset (Tetrahedron g)))
          = ∑ p : Idx_i, ({pieceWi p} : Multiset (Tetrahedron g)) :=
            Fintype.sum_equiv e_i.symm _ _ fun _ => rfl
        _ = ∑ j : J_act, ∑ r : Fin (liftCell i j.1 (Finset.mem_filter.mp j.2).2).count,
              ({(liftCell i j.1 (Finset.mem_filter.mp j.2).2).piece r} : Multiset (Tetrahedron g)) :=
            Fintype.sum_sigma (f := fun p : Idx_i => ({pieceWi p} : Multiset (Tetrahedron g)))
        _ = ∑ j ∈ J_act,
              if hact : actPred i j then
                ∑ r : Fin (liftCell i j hact).count, {(liftCell i j hact).piece r}
              else 0 := by
            rw [← Finset.sum_coe_sort J_act]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dif_pos (Finset.mem_filter.mp j.2).2]
  have hV_col : ∀ j : Fin V.count,
      IsSubdiv (V.piece j)
        (∑ i ∈ Finset.univ.filter (fun i => actPred i j),
          if hact : actPred i j then
            ∑ r : Fin (liftCell i j hact).count, {(liftCell i j hact).piece r}
          else 0) := by
    intro j
    let I_act := Finset.univ.filter (fun i : Fin U.count => actPred i j)
    let Idx_j := Σ i : I_act, Fin (liftCell i.1 j (Finset.mem_filter.mp i.2).2).count
    let e_j : Idx_j ≃ Fin (Fintype.card Idx_j) := Fintype.equivFin Idx_j
    let pieceZj : Idx_j → Tetrahedron g := fun p =>
      (liftCell p.1.1 j (Finset.mem_filter.mp p.1.2).2).piece p.2
    let Z_j : Polyhedron g :=
      { count := Fintype.card Idx_j
        piece := fun k => pieceZj (e_j.symm k)
        disjoint_interior := fun k1 k2 hk => by
          dsimp only
          rcases h1 : e_j.symm k1 with ⟨⟨i1, hi1⟩, r1⟩
          rcases h2 : e_j.symm k2 with ⟨⟨i2, hi2⟩, r2⟩
          dsimp only [pieceZj]
          by_cases hi : i1 = i2
          · subst hi
            have hr : r1 ≠ r2 := by
              intro hrr; subst hrr
              exact hk (e_j.symm.injective (h1.trans h2.symm))
            exact (liftCell i1 j (Finset.mem_filter.mp hi1).2).disjoint_open hr
          · have ho1 := (liftCell i1 j (Finset.mem_filter.mp hi1).2).open_in_int r1
            have ho2 := (liftCell i2 j (Finset.mem_filter.mp hi2).2).open_in_int r2
            have hsub1 : unChart T '' interior (hPoly (cellCs i1 j)) ⊆ openTetrahedron (U.piece i1) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [hcell_eq, interior_inter] at hu
              have hu1 := hu.1
              rw [interior_subchartPoly (hUi_sub i1), ← chart_image_openTetrahedron (hUi_sub i1)] at hu1
              rcases hu1 with ⟨y, hy, hyeq⟩
              have hyT := hUi_sub i1 (openTetrahedron_subset_closedTetrahedron _ hy)
              have : y = unChart T u := by rw [← unChart_chart T hyT, hyeq]
              exact this ▸ hy
            have hsub2 : unChart T '' interior (hPoly (cellCs i2 j)) ⊆ openTetrahedron (U.piece i2) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [hcell_eq, interior_inter] at hu
              have hu1 := hu.1
              rw [interior_subchartPoly (hUi_sub i2), ← chart_image_openTetrahedron (hUi_sub i2)] at hu1
              rcases hu1 with ⟨y, hy, hyeq⟩
              have hyT := hUi_sub i2 (openTetrahedron_subset_closedTetrahedron _ hy)
              have : y = unChart T u := by rw [← unChart_chart T hyT, hyeq]
              exact this ▸ hy
            exact (U.disjoint_interior hi).mono (ho1.trans hsub1) (ho2.trans hsub2) }
    refine ⟨Z_j, ?_, ?_⟩
    · have hreg_eq : region Z_j =
          unChart T '' (⋃ i : I_act, hPoly (cellCs i.1 j)) := by
        ext x
        simp only [region, Z_j, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨k, hk⟩
          rcases h : e_j.symm k with ⟨i, r⟩
          have hk' : x ∈ closedTetrahedron
              ((liftCell i.1 j (Finset.mem_filter.mp i.2).2).piece r) := by
            simpa [h, pieceZj] using hk
          have hmem_u : x ∈ ⋃ s, closedTetrahedron
              ((liftCell i.1 j (Finset.mem_filter.mp i.2).2).piece s) :=
            Set.mem_iUnion.mpr ⟨r, hk'⟩
          rw [(liftCell i.1 j (Finset.mem_filter.mp i.2).2).cover_closed] at hmem_u
          rcases hmem_u with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨i, hu⟩, rfl⟩
        · rintro ⟨u, ⟨i, hu⟩, rfl⟩
          have hmem_u : unChart T u ∈ unChart T '' hPoly (cellCs i.1 j) := ⟨u, hu, rfl⟩
          rw [← (liftCell i.1 j (Finset.mem_filter.mp i.2).2).cover_closed] at hmem_u
          rcases Set.mem_iUnion.mp hmem_u with ⟨r, hr⟩
          refine ⟨e_j ⟨i, r⟩, ?_⟩
          rw [e_j.symm_apply_apply]
          exact hr
      rw [hreg_eq, ← unChart_image_subchartPoly (hVj_sub j)]
      congr 1
      let V_chart := ⋃ i : I_act, hPoly (cellCs i.1 j)
      have hV_closed : IsClosed V_chart :=
        isClosed_iUnion_of_finite fun i => isClosed_hPoly (cellCs i.1 j)
      apply Set.Subset.antisymm
      · rintro u hu
        rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩
        rw [hcell_eq] at hi
        exact hi.2
      · rw [← closure_interior_subchartPoly (hVj_sub j)]
        refine closure_minimal ?_ hV_closed
        intro u hu_int
        change u ∈ V_chart
        rw [← hV_closed.closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        let bdry : Fin U.count → Set X3 :=
          fun i => subchartPoly T (U.piece i) \ interior (subchartPoly T (U.piece i))
        have hbdry_closed : ∀ i ∈ (Finset.univ : Finset (Fin U.count)), IsClosed (bdry i) := by
          intro i _
          dsimp only [bdry]
          rw [← hPoly_tetraConstraints]
          exact (isClosed_hPoly _).sdiff isOpen_interior
        have hbdry_empty : ∀ i ∈ (Finset.univ : Finset (Fin U.count)), interior (bdry i) = ∅ :=
          fun i _ => interior_diff_interior_eq_empty _
        have hbad_empty := interior_biUnion_eq_empty Finset.univ hbdry_closed hbdry_empty
        let N_open := Metric.ball u δ ∩ interior (subchartPoly T (V.piece j))
        have hN_open : IsOpen N_open := Metric.isOpen_ball.inter isOpen_interior
        have huN : u ∈ N_open := ⟨Metric.mem_ball_self hδ, hu_int⟩
        have hnot_sub : ¬ (N_open ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin U.count)), bdry i) := by
          intro hsub
          have := interior_maximal hsub hN_open huN
          rw [hbad_empty] at this
          exact this
        rcases Set.not_subset.mp hnot_sub with ⟨y, ⟨hy_ball, hy_intV⟩, hy_not_bdry⟩
        refine ⟨y, ?_, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
        have hy_std : y ∈ stdSimplex3 :=
          subchartPoly_subset_stdSimplex3 (hVj_sub j) (interior_subset hy_intV)
        have hy_U : unChart T y ∈ region U := by
          rw [hU_reg]; exact unChart_mem_closedTetrahedron T hy_std
        rcases Set.mem_iUnion.mp hy_U with ⟨i0, hi0⟩
        have hy_Ui : y ∈ subchartPoly T (U.piece i0) := by
          rw [← chart_image_closedTetrahedron (hUi_sub i0)]
          exact ⟨unChart T y, hi0, chart_unChart T hy_std⟩
        have hy_intUi : y ∈ interior (subchartPoly T (U.piece i0)) := by
          by_contra hnot
          apply hy_not_bdry
          exact Set.mem_biUnion (x := i0) (Finset.mem_univ i0) ⟨hy_Ui, hnot⟩
        have hy_int_cell : y ∈ interior (hPoly (cellCs i0 j)) := by
          rw [hcell_eq, interior_inter]
          exact ⟨hy_intUi, hy_intV⟩
        have hi0_act : i0 ∈ I_act := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ⟨y, hy_int_cell⟩⟩
        exact Set.mem_iUnion.mpr ⟨⟨i0, hi0_act⟩, interior_subset hy_int_cell⟩
    · simp only [piecesMultiset, Z_j]
      calc
        (∑ k : Fin (Fintype.card Idx_j), ({pieceZj (e_j.symm k)} : Multiset (Tetrahedron g)))
          = ∑ p : Idx_j, ({pieceZj p} : Multiset (Tetrahedron g)) :=
            Fintype.sum_equiv e_j.symm _ _ fun _ => rfl
        _ = ∑ i : I_act, ∑ r : Fin (liftCell i.1 j (Finset.mem_filter.mp i.2).2).count,
              ({(liftCell i.1 j (Finset.mem_filter.mp i.2).2).piece r} : Multiset (Tetrahedron g)) :=
            Fintype.sum_sigma (f := fun p : Idx_j => ({pieceZj p} : Multiset (Tetrahedron g)))
        _ = ∑ i ∈ I_act,
              if hact : actPred i j then
                ∑ r : Fin (liftCell i j hact).count, {(liftCell i j hact).piece r}
              else 0 := by
            rw [← Finset.sum_coe_sort I_act]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dif_pos (Finset.mem_filter.mp i.2).2]
  let term : Fin U.count → Fin V.count → Multiset (Tetrahedron g) := fun i j =>
    if hact : actPred i j then
      ∑ r : Fin (liftCell i j hact).count, {(liftCell i j hact).piece r}
    else 0
  have hsumU : ∀ i : Fin U.count,
      (∑ j ∈ Finset.univ.filter (fun j => actPred i j), term i j) = ∑ j : Fin V.count, term i j := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : actPred i j <;> simp [term, h]
  have hsumV : ∀ j : Fin V.count,
      (∑ i ∈ Finset.univ.filter (fun i => actPred i j), term i j) = ∑ i : Fin U.count, term i j := by
    intro j
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : actPred i j <;> simp [term, h]
  refine ⟨∑ i : Fin U.count, ∑ j : Fin V.count, term i j, ?_, ?_⟩
  · exact MultisetRefines.finset_sum Finset.univ U.piece (fun i => ∑ j, term i j) fun i _ => by
      rw [← hsumU i]; exact hU_row i
  · rw [Finset.sum_comm]
    exact MultisetRefines.finset_sum Finset.univ V.piece (fun j => ∑ i, term i j) fun j _ => by
      rw [← hsumV j]; exact hV_col j

lemma common_multiset_refinement {g : Geometry} {M M1 M2 : Multiset (Tetrahedron g)}
    (h1 : MultisetRefines M M1) (h2 : MultisetRefines M M2) :
    ∃ M3 : Multiset (Tetrahedron g), MultisetRefines M1 M3 ∧ MultisetRefines M2 M3 := by
  induction M using Multiset.induction_on generalizing M1 M2 with
  | empty =>
    rw [MultisetRefines.zero_left_iff.mp h1, MultisetRefines.zero_left_iff.mp h2]
    exact ⟨0, .zero, .zero⟩
  | cons T M' ih =>
    have hcons : T ::ₘ M' = {T} + M' := (Multiset.singleton_add T M').symm
    rw [hcons] at h1 h2
    rcases h1.split_add with ⟨N1, M1', rfl, hN1, hM1'⟩
    rcases h2.split_add with ⟨N2, M2', rfl, hN2, hM2'⟩
    rcases exists_common_subdiv T (MultisetRefines.singleton_iff.mp hN1)
      (MultisetRefines.singleton_iff.mp hN2) with ⟨N3, hN13, hN23⟩
    rcases ih hM1' hM2' with ⟨M3', hM13', hM23'⟩
    exact ⟨N3 + M3', .add hN13 hM13', .add hN23 hM23'⟩

/-! ### Five-Way Complement Split, Subtetrahedron Extension, Covering Subdivision, and Small Grid Pieces -/

def outSliceCs {g : Geometry} (τ D : Tetrahedron g) (r : Fin 4) : List (X3 × ℝ) :=
  stdSimplex3Cs ++
    (((List.finRange 4).filter fun k => decide (k < r)).map fun k => halfspacePairLE τ (D.normal k)) ++
    [halfspacePairGE τ (D.normal r)]

lemma hPoly_outSliceCs {g : Geometry} (τ D : Tetrahedron g) (r : Fin 4) :
    hPoly (outSliceCs τ D r) =
      {u : X3 | u ∈ stdSimplex3 ∧
        (∀ k : Fin 4, k < r → form g (D.normal k) (affLift τ u) ≤ 0) ∧
        0 ≤ form g (D.normal r) (affLift τ u)} := by
  ext u
  simp only [outSliceCs, hPoly_append, hPoly_stdSimplex3Cs, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hu_std, hlt⟩, hge⟩
    refine ⟨hu_std, fun k hkr => ?_, ?_⟩
    · apply (dot_halfspacePairLE_iff τ (D.normal k) u).mp
      exact hlt _ (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hkr⟩, rfl⟩)
    · exact (dot_halfspacePairGE_iff τ (D.normal r) u).mp (hge _ (List.mem_singleton.mpr rfl))
  · rintro ⟨hu_std, hlt, hge⟩
    refine ⟨⟨hu_std, ?_⟩, ?_⟩
    · rintro _ hp
      rcases List.mem_map.mp hp with ⟨k, hk_filt, rfl⟩
      have hkr : k < r := of_decide_eq_true (List.mem_filter.mp hk_filt).2
      exact (dot_halfspacePairLE_iff τ (D.normal k) u).mpr (hlt k hkr)
    · rintro _ hp
      rw [List.mem_singleton.mp hp]
      exact (dot_halfspacePairGE_iff τ (D.normal r) u).mpr hge

lemma outSliceCs_interior_strict {g : Geometry} (τ D : Tetrahedron g) (r : Fin 4)
    {u : X3} (hu : u ∈ interior (hPoly (outSliceCs τ D r))) :
    (∀ k : Fin 4, k < r → form g (D.normal k) (affLift τ u) < 0) ∧
    0 < form g (D.normal r) (affLift τ u) := by
  have hu_mem : u ∈ hPoly (outSliceCs τ D r) := interior_subset hu
  rw [hPoly_outSliceCs] at hu_mem
  have hdn_ne : ∀ k : Fin 4, D.normal k ≠ 0 := fun k h0 => by
    have := D.normal_pos k; rw [h0, form_zero_left] at this; linarith
  refine ⟨fun k hkr => lt_of_le_of_ne (hu_mem.2.1 k hkr) ?_, lt_of_le_of_ne hu_mem.2.2 ?_⟩
  · intro hzero
    have hemp := interior_affLift_hyperplane_eq_empty τ (hdn_ne k)
    have ha_ne : (halfspacePairLE τ (D.normal k)).1 ≠ 0 := by
      intro ha0
      have hb0 : (halfspacePairLE τ (D.normal k)).2 = 0 := by
        have := dot_halfspacePairLE_eq τ (D.normal k) u
        rw [ha0, dot_zero_left, hzero] at this; linarith
      have huniv : {v : X3 | form g (D.normal k) (affLift τ v) = 0} = Set.univ := by
        ext v; have := dot_halfspacePairLE_eq τ (D.normal k) v
        rw [ha0, hb0, dot_zero_left] at this; simp; linarith
      rw [huniv, interior_univ] at hemp
      exact Set.univ_nonempty.ne_empty hemp
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨δ, hδ, hball⟩
    let a_vec := (halfspacePairLE τ (D.normal k)).1
    let t : ℝ := δ / (2 * (‖a_vec‖ + 1))
    have ht : 0 < t := div_pos hδ (by positivity)
    have hmem_ball : u + t • a_vec ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hden : 0 < 2 * (‖a_vec‖ + 1) := by positivity
      calc
        δ / (2 * (‖a_vec‖ + 1)) * ‖a_vec‖ ≤ δ / (2 * (‖a_vec‖ + 1)) * (‖a_vec‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = δ / 2 := by field_simp [ne_of_gt hden]
        _ < δ := by linarith
    have hv_mem := hball hmem_ball
    rw [hPoly_outSliceCs] at hv_mem
    have hv_le := hv_mem.2.1 k hkr
    have heq1 := dot_halfspacePairLE_eq τ (D.normal k) u
    have heq2 := dot_halfspacePairLE_eq τ (D.normal k) (u + t • a_vec)
    rw [dot_add_right, dot_smul_right] at heq2
    have ha_pos : 0 < dot a_vec a_vec := dot_self_pos_of_ne_zero ha_ne
    nlinarith
  · intro hzero
    have hemp := interior_affLift_hyperplane_eq_empty τ (hdn_ne r)
    have ha_ne : (halfspacePairLE τ (D.normal r)).1 ≠ 0 := by
      intro ha0
      have hb0 : (halfspacePairLE τ (D.normal r)).2 = 0 := by
        have := dot_halfspacePairLE_eq τ (D.normal r) u
        rw [ha0, dot_zero_left, ← hzero] at this; linarith
      have huniv : {v : X3 | form g (D.normal r) (affLift τ v) = 0} = Set.univ := by
        ext v; have := dot_halfspacePairLE_eq τ (D.normal r) v
        rw [ha0, hb0, dot_zero_left] at this; simp; linarith
      rw [huniv, interior_univ] at hemp
      exact Set.univ_nonempty.ne_empty hemp
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨δ, hδ, hball⟩
    let a_vec := (halfspacePairLE τ (D.normal r)).1
    let t : ℝ := δ / (2 * (‖a_vec‖ + 1))
    have ht : 0 < t := div_pos hδ (by positivity)
    have hmem_ball : u - t • a_vec ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      have hden : 0 < 2 * (‖a_vec‖ + 1) := by positivity
      calc
        δ / (2 * (‖a_vec‖ + 1)) * ‖a_vec‖ ≤ δ / (2 * (‖a_vec‖ + 1)) * (‖a_vec‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = δ / 2 := by field_simp [ne_of_gt hden]
        _ < δ := by linarith
    have hv_mem := hball hmem_ball
    rw [hPoly_outSliceCs] at hv_mem
    have hv_ge := hv_mem.2.2
    have heq1 := dot_halfspacePairLE_eq τ (D.normal r) u
    have heq2 := dot_halfspacePairLE_eq τ (D.normal r) (u - t • a_vec)
    rw [dot_sub_right, dot_smul_right] at heq2
    have ha_pos : 0 < dot a_vec a_vec := dot_self_pos_of_ne_zero ha_ne
    nlinarith

lemma split_five_cells_cover_and_disjoint {g : Geometry} (τ D : Tetrahedron g) :
    let cellCs : Fin 5 → List (X3 × ℝ) :=
      Fin.cons (stdSimplex3Cs ++ tetraConstraints τ D) (fun r : Fin 4 => outSliceCs τ D r)
    (∀ m1 m2 : Fin 5, m1 ≠ m2 → Disjoint (interior (hPoly (cellCs m1))) (interior (hPoly (cellCs m2)))) ∧
    (⋃ (m : Fin 5) (_ : (interior (hPoly (cellCs m))).Nonempty), hPoly (cellCs m)) = stdSimplex3 := by
  classical
  let inCs := stdSimplex3Cs ++ tetraConstraints τ D
  let cellCs : Fin 5 → List (X3 × ℝ) := Fin.cons inCs (fun r : Fin 4 => outSliceCs τ D r)
  have hin_eq : hPoly inCs = stdSimplex3 ∩ subchartPoly τ D := by
    rw [hPoly_append, hPoly_stdSimplex3Cs, hPoly_tetraConstraints]
  refine ⟨?_, ?_⟩
  · intro m1 m2 hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    revert m1 m2 hne hu1 hu2
    intro m1
    refine Fin.cases ?_ ?_ m1
    · intro m2
      refine Fin.cases (fun hne => False.elim (hne rfl)) (fun r2 _ hu1 hu2 => ?_) m2
      have h1 : u ∈ hPoly inCs := interior_subset hu1
      rw [hin_eq] at h1
      have h2 := (outSliceCs_interior_strict τ D r2 hu2).2
      linarith [h1.2 r2]
    · intro r1 m2
      refine Fin.cases (fun _ hu1 hu2 => ?_) (fun r2 hne hu1 hu2 => ?_) m2
      · have h1 := (outSliceCs_interior_strict τ D r1 hu1).2
        have h2 : u ∈ hPoly inCs := interior_subset hu2
        rw [hin_eq] at h2
        linarith [h2.2 r1]
      · have hr_ne : r1 ≠ r2 := fun h => hne (congrArg Fin.succ h)
        have hs1 := outSliceCs_interior_strict τ D r1 hu1
        have hs2 := outSliceCs_interior_strict τ D r2 hu2
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · linarith [hs1.2, hs2.1 r1 hlt]
        · linarith [hs2.2, hs1.1 r2 hgt]
  · let M_act := Finset.univ.filter (fun m : Fin 5 => (interior (hPoly (cellCs m))).Nonempty)
    let U_all := ⋃ (m : Fin 5) (_ : (interior (hPoly (cellCs m))).Nonempty), hPoly (cellCs m)
    have hU_eq : U_all = ⋃ m ∈ M_act, hPoly (cellCs m) := by
      ext v; simp [U_all, M_act]
    have hU_closed : IsClosed U_all :=
      hU_eq ▸ isClosed_biUnion_finset fun m _ => isClosed_hPoly (cellCs m)
    apply Set.Subset.antisymm
    · rintro u hu
      rcases Set.mem_iUnion₂.mp hu with ⟨m, -, hm_u⟩
      exact Fin.cases (fun h => (hin_eq ▸ h).1) (fun r h => ((hPoly_outSliceCs τ D r) ▸ h).1) m hm_u
    · rw [← closure_openStdSimplex3]
      refine closure_minimal ?_ hU_closed
      intro u hu_open
      change u ∈ U_all
      rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      have hdn_ne : ∀ k : Fin 4, D.normal k ≠ 0 := fun k h0 => by
        have := D.normal_pos k; rw [h0, form_zero_left] at this; linarith
      let Z : Fin 4 → Set X3 := fun k => {v : X3 | form g (D.normal k) (affLift τ v) = 0}
      have haff_cont : Continuous (affLift τ) := by unfold affLift; fun_prop
      have hZ_closed : ∀ k ∈ (Finset.univ : Finset (Fin 4)), IsClosed (Z k) := fun k _ =>
        isClosed_eq ((continuous_form_right g (D.normal k)).comp haff_cont) continuous_const
      have hZ_empty : ∀ k ∈ (Finset.univ : Finset (Fin 4)), interior (Z k) = ∅ := fun k _ =>
        interior_affLift_hyperplane_eq_empty τ (hdn_ne k)
      have hbad := interior_biUnion_eq_empty Finset.univ hZ_closed hZ_empty
      have hopen_std : IsOpen openStdSimplex3 := by
        rw [openStdSimplex3_eq_interior]; exact isOpen_interior
      let N_open := Metric.ball u δ ∩ openStdSimplex3
      have hN_open : IsOpen N_open := Metric.isOpen_ball.inter hopen_std
      have huN : u ∈ N_open := ⟨Metric.mem_ball_self hδ, hu_open⟩
      have hnot_sub : ¬ (N_open ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin 4)), Z k) := by
        intro hsub
        have := interior_maximal hsub hN_open huN
        rw [hbad] at this
        exact this
      rcases Set.not_subset.mp hnot_sub with ⟨y, ⟨hy_ball, hy_open⟩, hy_not_Z⟩
      refine ⟨y, ?_, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
      have hy_nz : ∀ k : Fin 4, form g (D.normal k) (affLift τ y) ≠ 0 := by
        intro k hk0
        exact hy_not_Z (Set.mem_biUnion (x := k) (Finset.mem_univ k) hk0)
      have hy_int_std : y ∈ interior stdSimplex3 := by
        rwa [← openStdSimplex3_eq_interior]
      by_cases hall_neg : ∀ k : Fin 4, form g (D.normal k) (affLift τ y) < 0
      · have hy_int0 : y ∈ interior (hPoly (cellCs 0)) := by
          change y ∈ interior (hPoly inCs)
          rw [hin_eq, interior_inter]
          refine ⟨hy_int_std, ?_⟩
          let U_sub : Set X3 := ⋂ k : Fin 4, {v : X3 | form g (D.normal k) (affLift τ v) < 0}
          have hU_sub_open : IsOpen U_sub := isOpen_iInter_of_finite fun k =>
            isOpen_lt ((continuous_form_right g (D.normal k)).comp haff_cont) continuous_const
          exact interior_maximal (fun v hv k => (Set.mem_iInter.mp hv k).le) hU_sub_open
            (Set.mem_iInter.mpr hall_neg)
        exact Set.mem_iUnion₂.mpr ⟨0, ⟨y, hy_int0⟩, interior_subset hy_int0⟩
      · let posSet := Finset.univ.filter fun k : Fin 4 => 0 < form g (D.normal k) (affLift τ y)
        have hpos_ne : posSet.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hall_neg
          intro k
          have hnot_pos : ¬ (0 < form g (D.normal k) (affLift τ y)) := by
            intro hp
            have : k ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩
            rw [hemp] at this
            exact Finset.notMem_empty k this
          exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hy_nz k)
        let r : Fin 4 := posSet.min' hpos_ne
        have hr_pos : 0 < form g (D.normal r) (affLift τ y) :=
          (Finset.mem_filter.mp (posSet.min'_mem hpos_ne)).2
        have hr_lt : ∀ k : Fin 4, k < r → form g (D.normal k) (affLift τ y) < 0 := by
          intro k hkr
          have hk_not : k ∉ posSet := fun hk => not_le.mpr hkr (posSet.min'_le k hk)
          have hnot_pos : ¬ (0 < form g (D.normal k) (affLift τ y)) :=
            fun hp => hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
          exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hy_nz k)
        have hy_intr : y ∈ interior (hPoly (cellCs r.succ)) := by
          change y ∈ interior (hPoly (outSliceCs τ D r))
          let U_r : Set X3 := openStdSimplex3 ∩
            (⋂ k ∈ Finset.univ.filter (fun k : Fin 4 => k < r),
              {v : X3 | form g (D.normal k) (affLift τ v) < 0}) ∩
            {v : X3 | 0 < form g (D.normal r) (affLift τ v)}
          have hUr_open : IsOpen U_r :=
            (hopen_std.inter (isOpen_biInter_finset fun k _ =>
              isOpen_lt ((continuous_form_right g (D.normal k)).comp haff_cont) continuous_const)).inter
              (isOpen_lt continuous_const ((continuous_form_right g (D.normal r)).comp haff_cont))
          have hUr_sub : U_r ⊆ hPoly (outSliceCs τ D r) := by
            rintro v ⟨⟨hv_open, hv_lt⟩, hv_gt⟩
            rw [hPoly_outSliceCs]
            refine ⟨interior_subset (openStdSimplex3_eq_interior ▸ hv_open), fun k hkr => ?_, hv_gt.le⟩
            exact (Set.mem_iInter₂.mp hv_lt k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr⟩)).le
          refine interior_maximal hUr_sub hUr_open ⟨⟨hy_open, ?_⟩, hr_pos⟩
          rw [Set.mem_iInter₂]
          intro k hk
          exact hr_lt k (Finset.mem_filter.mp hk).2
        exact Set.mem_iUnion₂.mpr ⟨r.succ, ⟨y, hy_intr⟩, interior_subset hy_intr⟩

lemma split_tetra_by_other {g : Geometry} (τ D : Tetrahedron g) :
    ∃ M_in M_out : Multiset (Tetrahedron g),
      IsSubdiv τ (M_in + M_out) ∧
      (∀ S ∈ M_in, closedTetrahedron S ⊆ closedTetrahedron D) ∧
      (∀ S ∈ M_out, Disjoint (openTetrahedron S) (closedTetrahedron D)) := by
  classical
  let inCs := stdSimplex3Cs ++ tetraConstraints τ D
  let cellCs : Fin 5 → List (X3 × ℝ) := Fin.cons inCs (fun r : Fin 4 => outSliceCs τ D r)
  have hin_eq : hPoly inCs = stdSimplex3 ∩ subchartPoly τ D := by
    rw [hPoly_append, hPoly_stdSimplex3Cs, hPoly_tetraConstraints]
  have hcell_std : ∀ m : Fin 5, hPoly (cellCs m) ⊆ stdSimplex3 :=
    Fin.cases (fun _ hu => (hin_eq ▸ hu).1) (fun r _ hu => ((hPoly_outSliceCs τ D r) ▸ hu).1)
  rcases split_five_cells_cover_and_disjoint τ D with ⟨hdisj_int, hcov_std⟩
  let actPred : Fin 5 → Prop := fun m => (interior (hPoly (cellCs m))).Nonempty
  let M_act := Finset.univ.filter actPred
  let liftM : ∀ m : Fin 5, actPred m → LiftedSubpoly τ (hPoly (cellCs m)) :=
    fun m hact => lift_hPoly_triangulation τ (cellCs m) (hcell_std m) hact
  let Idx := Σ m : M_act, Fin (liftM m.1 (Finset.mem_filter.mp m.2).2).count
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pieceW : Idx → Tetrahedron g := fun p =>
    (liftM p.1.1 (Finset.mem_filter.mp p.1.2).2).piece p.2
  let W : Polyhedron g :=
    { count := Fintype.card Idx
      piece := fun k => pieceW (e.symm k)
      disjoint_interior := fun k1 k2 hk => by
        dsimp only
        rcases h1 : e.symm k1 with ⟨⟨m1, hm1⟩, s1⟩
        rcases h2 : e.symm k2 with ⟨⟨m2, hm2⟩, s2⟩
        dsimp only [pieceW]
        by_cases hm : m1 = m2
        · subst hm
          have hs : s1 ≠ s2 := by
            intro hss; subst hss
            exact hk (e.symm.injective (h1.trans h2.symm))
          exact (liftM m1 (Finset.mem_filter.mp hm1).2).disjoint_open hs
        · have ho1 := (liftM m1 (Finset.mem_filter.mp hm1).2).open_in_int s1
          have ho2 := (liftM m2 (Finset.mem_filter.mp hm2).2).open_in_int s2
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases ho1 hx1 with ⟨u1, hu1, rfl⟩
          rcases ho2 hx2 with ⟨u2, hu2, heq⟩
          have hu1_std := hcell_std m1 (interior_subset hu1)
          have hu2_std := hcell_std m2 (interior_subset hu2)
          have hu_eq : u1 = u2 := by
            have := congrArg (chart τ) heq
            rw [chart_unChart τ hu2_std, chart_unChart τ hu1_std] at this
            exact this.symm
          subst hu_eq
          exact Set.disjoint_left.mp (hdisj_int m1 m2 hm) hu1 hu2 }
  have hW_reg : region W = closedTetrahedron τ := by
    have hreg_eq : region W = unChart τ '' (⋃ (m : Fin 5) (_ : actPred m), hPoly (cellCs m)) := by
      ext x
      simp only [region, W, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨k, hk⟩
        rcases h : e.symm k with ⟨m, s⟩
        have hk' : x ∈ closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece s) := by
          simpa [h, pieceW] using hk
        have hmem_u : x ∈ ⋃ r, closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece r) :=
          Set.mem_iUnion.mpr ⟨s, hk'⟩
        rw [(liftM m.1 (Finset.mem_filter.mp m.2).2).cover_closed] at hmem_u
        rcases hmem_u with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨m.1, (Finset.mem_filter.mp m.2).2, hu⟩, rfl⟩
      · rintro ⟨u, ⟨m, hm_act, hum⟩, rfl⟩
        have hmem_u : unChart τ u ∈ unChart τ '' hPoly (cellCs m) := ⟨u, hum, rfl⟩
        rw [← (liftM m hm_act).cover_closed] at hmem_u
        rcases Set.mem_iUnion.mp hmem_u with ⟨s, hs⟩
        refine ⟨e ⟨⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_act⟩⟩, s⟩, ?_⟩
        rw [e.symm_apply_apply]
        exact hs
    rw [hreg_eq, hcov_std]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact unChart_mem_closedTetrahedron τ hu
    · intro hx; exact ⟨chart τ x, chart_mem_stdSimplex3 τ hx, unChart_chart τ hx⟩
  let cellMult : Fin 5 → Multiset (Tetrahedron g) := fun m =>
    if hact : actPred m then
      ∑ s : Fin (liftM m hact).count, {(liftM m hact).piece s}
    else 0
  have hW_mult : piecesMultiset W = cellMult 0 + ∑ r : Fin 4, cellMult r.succ := by
    rw [← Fin.sum_univ_succ]
    simp only [piecesMultiset, W]
    calc
      (∑ k : Fin (Fintype.card Idx), ({pieceW (e.symm k)} : Multiset (Tetrahedron g)))
        = ∑ p : Idx, ({pieceW p} : Multiset (Tetrahedron g)) :=
          Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = ∑ m : M_act, ∑ s : Fin (liftM m.1 (Finset.mem_filter.mp m.2).2).count,
            ({(liftM m.1 (Finset.mem_filter.mp m.2).2).piece s} : Multiset (Tetrahedron g)) :=
          Fintype.sum_sigma (f := fun p : Idx => ({pieceW p} : Multiset (Tetrahedron g)))
      _ = ∑ m ∈ M_act, cellMult m := by
          rw [← Finset.sum_coe_sort M_act]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [cellMult]
          rw [dif_pos (Finset.mem_filter.mp m.2).2]
      _ = ∑ m : Fin 5, cellMult m := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h : actPred m
          · dsimp only [cellMult]; rw [dif_pos h, if_pos h]
          · dsimp only [cellMult]; rw [dif_neg h, if_neg h]
  refine ⟨cellMult 0, ∑ r : Fin 4, cellMult r.succ, ⟨W, hW_reg, hW_mult⟩, ?_, ?_⟩
  · intro S hS
    dsimp only [cellMult] at hS
    split_ifs at hS with hact
    · rcases Multiset.mem_sum.mp hS with ⟨s, _, hs_mem⟩
      rw [Multiset.mem_singleton.mp hs_mem]
      intro x hx
      have hmem_u : x ∈ ⋃ s', closedTetrahedron ((liftM 0 hact).piece s') :=
        Set.mem_iUnion.mpr ⟨s, hx⟩
      rw [(liftM 0 hact).cover_closed] at hmem_u
      rcases hmem_u with ⟨u, hu, rfl⟩
      change u ∈ hPoly inCs at hu
      rw [hin_eq] at hu
      rcases affLift_mem_cone τ hu.1 with ⟨_, hns, hmod⟩
      rw [mem_closedTetrahedron_iff]
      refine ⟨hmod, fun k => ?_⟩
      rw [unChart, form_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hns.le (hu.2 k)
    · simp at hS
  · intro S hS
    rcases Multiset.mem_sum.mp hS with ⟨r, _, hr_mem⟩
    dsimp only [cellMult] at hr_mem
    split_ifs at hr_mem with hact
    · rcases Multiset.mem_sum.mp hr_mem with ⟨s, _, hs_mem⟩
      rw [Multiset.mem_singleton.mp hs_mem, Set.disjoint_left]
      intro x hx_open hx_D
      rcases (liftM r.succ hact).open_in_int s hx_open with ⟨u, hu, rfl⟩
      change u ∈ interior (hPoly (outSliceCs τ D r)) at hu
      have hpos := (outSliceCs_interior_strict τ D r hu).2
      have hu_std : u ∈ stdSimplex3 := ((hPoly_outSliceCs τ D r) ▸ interior_subset hu).1
      have hns := (affLift_mem_cone τ hu_std).2.1
      have hle := ((mem_closedTetrahedron_iff D _).mp hx_D).2 r
      rw [unChart, form_smul_right] at hle
      nlinarith
    · simp at hr_mem

lemma extend_subtetrahedron {g : Geometry} {S T : Tetrahedron g}
    (hsub : closedTetrahedron S ⊆ closedTetrahedron T) :
    ∃ C : Multiset (Tetrahedron g), IsSubdiv T ({S} + C) := by
  classical
  let inCs := stdSimplex3Cs ++ tetraConstraints T S
  let cellCs : Fin 5 → List (X3 × ℝ) := Fin.cons inCs (fun r : Fin 4 => outSliceCs T S r)
  have hin_eq : hPoly inCs = subchartPoly T S := by
    rw [hPoly_append, hPoly_stdSimplex3Cs, hPoly_tetraConstraints]
    exact Set.inter_eq_right.mpr (subchartPoly_subset_stdSimplex3 hsub)
  rcases split_five_cells_cover_and_disjoint T S with ⟨hdisj_int, hcov_std⟩
  have hact0 : (interior (hPoly (cellCs 0))).Nonempty := by
    change (interior (hPoly inCs)).Nonempty
    rw [hin_eq, interior_subchartPoly hsub, ← chart_image_openTetrahedron hsub]
    exact (openTetrahedron_nonempty S).image _
  let outActPred : Fin 4 → Prop := fun r => (interior (hPoly (outSliceCs T S r))).Nonempty
  let R_act := Finset.univ.filter outActPred
  let liftOut : ∀ r : Fin 4, outActPred r → LiftedSubpoly T (hPoly (outSliceCs T S r)) :=
    fun r hact => lift_hPoly_triangulation T (outSliceCs T S r)
      (fun _ hu => ((hPoly_outSliceCs T S r) ▸ hu).1) hact
  let OutIdx := Σ r : R_act, Fin (liftOut r.1 (Finset.mem_filter.mp r.2).2).count
  let TotalIdx := Unit ⊕ OutIdx
  let e : TotalIdx ≃ Fin (Fintype.card TotalIdx) := Fintype.equivFin TotalIdx
  let pieceFn : TotalIdx → Tetrahedron g := fun idx =>
    match idx with
    | Sum.inl () => S
    | Sum.inr ⟨r, s⟩ => (liftOut r.1 (Finset.mem_filter.mp r.2).2).piece s
  let W : Polyhedron g :=
    { count := Fintype.card TotalIdx
      piece := fun k => pieceFn (e.symm k)
      disjoint_interior := fun k1 k2 hk => by
        dsimp only
        rcases h1 : e.symm k1 with ⟨⟩ | ⟨⟨r1, hr1⟩, s1⟩ <;>
        rcases h2 : e.symm k2 with ⟨⟩ | ⟨⟨r2, hr2⟩, s2⟩
        · exact False.elim (hk (e.symm.injective (h1.trans h2.symm)))
        · dsimp only [pieceFn]
          rw [Set.disjoint_left]
          intro x hxS hx_out
          rcases (liftOut r2 (Finset.mem_filter.mp hr2).2).open_in_int s2 hx_out with ⟨u, hu, rfl⟩
          have hpos := (outSliceCs_interior_strict T S r2 hu).2
          have hu_std : u ∈ stdSimplex3 := ((hPoly_outSliceCs T S r2) ▸ interior_subset hu).1
          have hns := (affLift_mem_cone T hu_std).2.1
          have hlt := ((mem_openTetrahedron_iff S _).mp hxS).2 r2
          rw [unChart, form_smul_right] at hlt
          nlinarith
        · dsimp only [pieceFn]
          rw [Set.disjoint_left]
          intro x hx_out hxS
          rcases (liftOut r1 (Finset.mem_filter.mp hr1).2).open_in_int s1 hx_out with ⟨u, hu, rfl⟩
          have hpos := (outSliceCs_interior_strict T S r1 hu).2
          have hu_std : u ∈ stdSimplex3 := ((hPoly_outSliceCs T S r1) ▸ interior_subset hu).1
          have hns := (affLift_mem_cone T hu_std).2.1
          have hlt := ((mem_openTetrahedron_iff S _).mp hxS).2 r1
          rw [unChart, form_smul_right] at hlt
          nlinarith
        · dsimp only [pieceFn]
          by_cases hr : r1 = r2
          · subst hr
            have hs : s1 ≠ s2 := by
              intro hss; subst hss
              exact hk (e.symm.injective (h1.trans h2.symm))
            exact (liftOut r1 (Finset.mem_filter.mp hr1).2).disjoint_open hs
          · have ho1 := (liftOut r1 (Finset.mem_filter.mp hr1).2).open_in_int s1
            have ho2 := (liftOut r2 (Finset.mem_filter.mp hr2).2).open_in_int s2
            rw [Set.disjoint_left]
            intro x hx1 hx2
            rcases ho1 hx1 with ⟨u1, hu1, rfl⟩
            rcases ho2 hx2 with ⟨u2, hu2, heq⟩
            have hu1_std : u1 ∈ stdSimplex3 := ((hPoly_outSliceCs T S r1) ▸ interior_subset hu1).1
            have hu2_std : u2 ∈ stdSimplex3 := ((hPoly_outSliceCs T S r2) ▸ interior_subset hu2).1
            have hu_eq : u1 = u2 := by
              have := congrArg (chart T) heq
              rw [chart_unChart T hu2_std, chart_unChart T hu1_std] at this
              exact this.symm
            subst hu_eq
            have hne_succ : r1.succ ≠ r2.succ := fun h => hr (Fin.succ_inj.mp h)
            exact Set.disjoint_left.mp (hdisj_int r1.succ r2.succ hne_succ) hu1 hu2 }
  have hW_reg : region W = closedTetrahedron T := by
    have hreg_eq : region W =
        unChart T '' (⋃ (m : Fin 5) (_ : (interior (hPoly (cellCs m))).Nonempty),
          hPoly (cellCs m)) := by
      ext x
      simp only [region, W, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨k, hk⟩
        rcases h : e.symm k with ⟨⟩ | ⟨r, s⟩
        · have hxS : x ∈ closedTetrahedron S := by simpa [h, pieceFn] using hk
          rw [← unChart_image_subchartPoly hsub, ← hin_eq] at hxS
          rcases hxS with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨0, hact0, hu⟩, rfl⟩
        · have hk' : x ∈ closedTetrahedron ((liftOut r.1 (Finset.mem_filter.mp r.2).2).piece s) := by
            simpa [h, pieceFn] using hk
          have hmem_u : x ∈ ⋃ s', closedTetrahedron ((liftOut r.1 (Finset.mem_filter.mp r.2).2).piece s') :=
            Set.mem_iUnion.mpr ⟨s, hk'⟩
          rw [(liftOut r.1 (Finset.mem_filter.mp r.2).2).cover_closed] at hmem_u
          rcases hmem_u with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨r.1.succ, (Finset.mem_filter.mp r.2).2, hu⟩, rfl⟩
      · rintro ⟨u, ⟨m, hm_act, hum⟩, rfl⟩
        revert m hm_act hum
        intro m
        refine Fin.cases ?_ ?_ m
        · intro _ hum
          change u ∈ hPoly inCs at hum
          rw [hin_eq] at hum
          have hxS : unChart T u ∈ closedTetrahedron S := by
            rw [← unChart_image_subchartPoly hsub]; exact ⟨u, hum, rfl⟩
          refine ⟨e (Sum.inl ()), ?_⟩
          rw [e.symm_apply_apply]
          exact hxS
        · intro r hr_act hum
          change outActPred r at hr_act
          change u ∈ hPoly (outSliceCs T S r) at hum
          have hmem_u : unChart T u ∈ unChart T '' hPoly (outSliceCs T S r) := ⟨u, hum, rfl⟩
          rw [← (liftOut r hr_act).cover_closed] at hmem_u
          rcases Set.mem_iUnion.mp hmem_u with ⟨s, hs⟩
          refine ⟨e (Sum.inr ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_act⟩⟩, s⟩), ?_⟩
          rw [e.symm_apply_apply]
          exact hs
    rw [hreg_eq, hcov_std]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact unChart_mem_closedTetrahedron T hu
    · intro hx; exact ⟨chart T x, chart_mem_stdSimplex3 T hx, unChart_chart T hx⟩
  refine ⟨∑ p : OutIdx, {(liftOut p.1.1 (Finset.mem_filter.mp p.1.2).2).piece p.2},
    W, hW_reg, ?_⟩
  simp only [piecesMultiset, W]
  calc
    (∑ k : Fin (Fintype.card TotalIdx), ({pieceFn (e.symm k)} : Multiset (Tetrahedron g)))
      = ∑ idx : TotalIdx, ({pieceFn idx} : Multiset (Tetrahedron g)) :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
    _ = (∑ u : Unit, ({pieceFn (Sum.inl u)} : Multiset (Tetrahedron g))) +
          ∑ p : OutIdx, ({pieceFn (Sum.inr p)} : Multiset (Tetrahedron g)) :=
        Fintype.sum_sum_type _
    _ = {S} + ∑ p : OutIdx, {(liftOut p.1.1 (Finset.mem_filter.mp p.1.2).2).piece p.2} := by
        rw [Fintype.sum_unique]

lemma isClosed_closedTetrahedron {g : Geometry} (D : Tetrahedron g) :
    IsClosed (closedTetrahedron D) := by
  have hEq : closedTetrahedron D =
      match g with
      | .spherical =>
          {x : X4 | form .spherical x x = 1} ∩
            ⋂ i : Fin 4, {x : X4 | form .spherical (D.normal i) x ≤ 0}
      | .hyperbolic =>
          {x : X4 | form .hyperbolic x x = -1} ∩ ({x : X4 | 1 ≤ x 0} ∩
            ⋂ i : Fin 4, {x : X4 | form .hyperbolic (D.normal i) x ≤ 0}) := by
    cases g with
    | spherical =>
      ext x; simp [mem_closedTetrahedron_iff, InModel]
    | hyperbolic =>
      ext x
      simp only [mem_closedTetrahedron_iff, InModel, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter]
      constructor
      · rintro ⟨⟨hxx, hx0⟩, hn⟩
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hxx
        exact ⟨by simpa [form, Fin.sum_univ_three, hs0, hs1, hs2] using hxx,
          by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)], hn⟩
      · rintro ⟨hxx, hx1, hn⟩
        exact ⟨⟨hxx, by linarith⟩, hn⟩
  rw [hEq]
  cases g with
  | spherical =>
    have hf : Continuous (fun x : X4 => form .spherical x x) :=
      (continuous_form .spherical).comp (continuous_id.prodMk continuous_id)
    exact (isClosed_eq hf continuous_const).inter
      (isClosed_iInter fun i => isClosed_le (continuous_form_right .spherical (D.normal i)) continuous_const)
  | hyperbolic =>
    have hf : Continuous (fun x : X4 => form .hyperbolic x x) :=
      (continuous_form .hyperbolic).comp (continuous_id.prodMk continuous_id)
    exact (isClosed_eq hf continuous_const).inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_iInter fun i => isClosed_le (continuous_form_right .hyperbolic (D.normal i)) continuous_const))

lemma closedTetrahedron_subset_closure_open {g : Geometry} (S : Tetrahedron g) :
    closedTetrahedron S ⊆ closure (openTetrahedron S) := by
  have himg_open : unChart S '' openStdSimplex3 ⊆ openTetrahedron S := by
    rintro _ ⟨u, hu, rfl⟩
    rcases affLift_mem_cone S (interior_subset (openStdSimplex3_eq_interior ▸ hu)) with ⟨_, hns, hmod⟩
    rw [mem_openTetrahedron_iff]
    refine ⟨hmod, fun i => ?_⟩
    rw [unChart, form_smul_right]
    have hni := form_normal_affLift S u i
    have hbi : 0 < Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin 3, u j) u i := by
      refine Fin.cases (by simp; linarith [hu.2]) (fun j => by simp [hu.1 j]) i
    nlinarith
  intro x hx
  have hu_cl : chart S x ∈ closure openStdSimplex3 := by
    rw [closure_openStdSimplex3]; exact chart_mem_stdSimplex3 S hx
  have hmem_img : unChart S (chart S x) ∈ unChart S '' closure openStdSimplex3 :=
    ⟨chart S x, hu_cl, rfl⟩
  rw [unChart_chart S hx] at hmem_img
  have hcont_cl : ContinuousOn (unChart S) (closure openStdSimplex3) := by
    rw [closure_openStdSimplex3]
    exact continuousOn_unChart S
  exact closure_mono himg_open (hcont_cl.image_closure hmem_img)

lemma subdiv_by_cover {g : Geometry} :
    ∀ (M : ℕ) (D : Fin M → Tetrahedron g) (τ : Tetrahedron g),
      closedTetrahedron τ ⊆ (⋃ a : Fin M, closedTetrahedron (D a)) →
      ∃ A : Fin M → Multiset (Tetrahedron g),
        IsSubdiv τ (∑ a : Fin M, A a) ∧
        ∀ (a : Fin M) (S : Tetrahedron g), S ∈ A a →
          closedTetrahedron S ⊆ closedTetrahedron (D a) := by
  intro M
  induction M with
  | zero =>
    intro D τ hcov
    rcases openTetrahedron_nonempty τ with ⟨x0, hx0⟩
    have hx := hcov (openTetrahedron_subset_closedTetrahedron τ hx0)
    simp at hx
  | succ M ih =>
    intro D τ hcov
    rcases split_tetra_by_other τ (D 0) with ⟨M_in, M_out, hτ_sub, hin_sub, hout_disj⟩
    have hout_cov : ∀ S ∈ M_out, closedTetrahedron S ⊆ ⋃ j : Fin M, closedTetrahedron (D j.succ) := by
      intro S hS
      rcases hτ_sub with ⟨W, hW_reg, hW_mult⟩
      have hS_mem : S ∈ piecesMultiset W := by rw [hW_mult]; exact Multiset.mem_add.mpr (Or.inr hS)
      rcases Multiset.mem_sum.mp hS_mem with ⟨i, _, hi_eq⟩
      rw [Multiset.mem_singleton.mp hi_eq]
      have hWi_sub_τ : closedTetrahedron (W.piece i) ⊆ closedTetrahedron τ := by
        rw [← hW_reg]; exact Set.subset_iUnion (fun i => closedTetrahedron (W.piece i)) i
      have hdisj_i : Disjoint (openTetrahedron (W.piece i)) (closedTetrahedron (D 0)) := by
        rw [← Multiset.mem_singleton.mp hi_eq]; exact hout_disj S hS
      have hopen_rest : openTetrahedron (W.piece i) ⊆ ⋃ j : Fin M, closedTetrahedron (D j.succ) := by
        intro x hx
        have hx_cov := hcov (hWi_sub_τ (openTetrahedron_subset_closedTetrahedron _ hx))
        rcases Set.mem_iUnion.mp hx_cov with ⟨a, hxa⟩
        revert a hxa
        intro a
        refine Fin.cases ?_ ?_ a
        · intro hx0
          exact False.elim (Set.disjoint_left.mp hdisj_i hx hx0)
        · intro j hxj
          exact Set.mem_iUnion.mpr ⟨j, hxj⟩
      have hrest_closed : IsClosed (⋃ j : Fin M, closedTetrahedron (D j.succ)) :=
        isClosed_iUnion_of_finite fun j => isClosed_closedTetrahedron (D j.succ)
      exact (closedTetrahedron_subset_closure_open (W.piece i)).trans
        (closure_minimal hopen_rest hrest_closed)
    -- Refine M_out inductively using ih
    have href_out : ∀ K : Multiset (Tetrahedron g),
        (∀ S ∈ K, closedTetrahedron S ⊆ ⋃ j : Fin M, closedTetrahedron (D j.succ)) →
        ∃ B : Fin M → Multiset (Tetrahedron g),
          MultisetRefines K (∑ j : Fin M, B j) ∧
          ∀ (j : Fin M) (S : Tetrahedron g), S ∈ B j →
            closedTetrahedron S ⊆ closedTetrahedron (D j.succ) := by
      intro K
      induction K using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨fun _ => 0, by simp [MultisetRefines.zero], fun _ _ h => by simp at h⟩
      | cons S K' ihK =>
        intro hK
        rcases ih (fun j => D j.succ) S (hK S (Multiset.mem_cons_self S K')) with
          ⟨B1, hB1_sub, hB1_inc⟩
        rcases ihK (fun S' hS' => hK S' (Multiset.mem_cons_of_mem hS')) with
          ⟨B2, hB2_ref, hB2_inc⟩
        refine ⟨fun j => B1 j + B2 j, ?_, ?_⟩
        · rw [Finset.sum_add_distrib]
          exact .cons hB1_sub hB2_ref
        · intro j T' hT'
          rcases Multiset.mem_add.mp hT' with h1 | h2
          · exact hB1_inc j T' h1
          · exact hB2_inc j T' h2
    rcases href_out M_out hout_cov with ⟨B, hB_ref, hB_inc⟩
    let A : Fin (M + 1) → Multiset (Tetrahedron g) := Fin.cons M_in B
    refine ⟨A, ?_, ?_⟩
    · rw [← MultisetRefines.singleton_iff, Fin.sum_univ_succ]
      exact (MultisetRefines.singleton_iff.mpr hτ_sub).trans (.add (.refl M_in) hB_ref)
    · intro a S
      refine Fin.cases ?_ ?_ a
      · exact hin_sub S
      · intro j; exact hB_inc j S

lemma moveOrigin_symm_klein_small {g : Geometry} (T : Tetrahedron g) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 200) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ closedTetrahedron T, ∀ x ∈ closedTetrahedron T,
        dist x p < δ →
        ∀ (hp : InModel g p),
          let y := (moveOrigin g p hp).symm x
          0 < y 0 ∧ klein y ∈ kleinBox ∧ (∀ j : Fin 3, |klein y j| ≤ η) ∧
            kleinLift g (klein y) = y := by
  let M_T : ℝ := match g with
    | .spherical => 1
    | .hyperbolic => ∑ i : Fin 4, T.vertex i 0
  have hMT_pos : 0 < M_T := by
    cases g with
    | spherical => dsimp [M_T]; norm_num
    | hyperbolic =>
      dsimp [M_T]
      exact Finset.sum_pos (fun i _ => (T.vertex_mem i).2) Finset.univ_nonempty
  let C_T : ℝ := 2 + 8 * (M_T + 1) ^ 2
  have hCT_pos : 0 < C_T := by dsimp [C_T]; positivity
  refine ⟨η / (4 * C_T), div_pos hη0 (by positivity), ?_⟩
  intro p hpT x hxT hdist hp
  let L := moveOrigin g p hp
  have hLp : L.symm p = baseOrigin := by
    have := moveOrigin_baseOrigin g p hp
    exact L.symm_apply_eq.mpr this.symm
  have hdiff_split : L.symm x = baseOrigin + L.symm (x - p) := by
    rw [map_sub, hLp, add_sub_cancel]
  have hnorm_xp : ∀ k : Fin 4, |(x - p) k| ≤ dist x p := by
    intro k
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - p) k
  have hbound_Lsymm : ∀ k : Fin 4, |L.symm (x - p) k| ≤ C_T * dist x p := by
    let z := x - p
    have hLform : ∀ u w : X4, form g (L.symm u) (L.symm w) = form g u w := by
      intro u w
      have h := moveOrigin_form g p hp (L.symm u) (L.symm w)
      change form g (L (L.symm u)) (L (L.symm w)) = form g (L.symm u) (L.symm w) at h
      rw [L.apply_symm_apply, L.apply_symm_apply] at h
      exact h.symm
    cases g with
    | spherical =>
      intro k
      have hsq_pres : ∑ i : Fin 4, (L.symm z i) ^ 2 = ∑ i : Fin 4, (z i) ^ 2 := by
        have hf := hLform z z
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, Fin.sum_univ_four, hs0, hs1, hs2, sq] at hf ⊢
        linarith
      have hzk_sq : ∀ i : Fin 4, (z i) ^ 2 ≤ (dist x p) ^ 2 := fun i =>
        sq_le_sq.mpr (by rw [abs_of_nonneg dist_nonneg]; exact hnorm_xp i)
      have hsum_le : ∑ i : Fin 4, (z i) ^ 2 ≤ 4 * (dist x p) ^ 2 := by
        calc
          ∑ i : Fin 4, (z i) ^ 2 ≤ ∑ _i : Fin 4, (dist x p) ^ 2 :=
            Finset.sum_le_sum fun i _ => hzk_sq i
          _ = 4 * (dist x p) ^ 2 := by norm_num
      have hLk_sq : (L.symm z k) ^ 2 ≤ (2 * dist x p) ^ 2 := by
        have h1 : (L.symm z k) ^ 2 ≤ ∑ i : Fin 4, (L.symm z i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ k)
        nlinarith [hsq_pres, hsum_le]
      have hLk_abs : |L.symm z k| ≤ 2 * dist x p := by
        have := sq_le_sq.mp hLk_sq
        rwa [abs_of_nonneg (mul_nonneg zero_le_two dist_nonneg)] at this
      have h2C : (2 : ℝ) ≤ C_T := by dsimp [C_T]; nlinarith
      nlinarith [dist_nonneg (x := x) (y := p)]
    | hyperbolic =>
      intro k
      have hp0_pos : 0 < p 0 := hp.2
      have hLsymm_eq : L.symm z = moveOriginPos .hyperbolic p hp hp0_pos.le z := by
        have hL_def : L = moveOriginPos .hyperbolic p hp hp0_pos.le := by
          dsimp [L, moveOrigin]; rw [dif_pos hp0_pos.le]
        exact L.symm_apply_eq.mpr
          (hL_def ▸ (moveOriginPos_involutive .hyperbolic p hp hp0_pos.le z).symm)
      rw [hLsymm_eq, moveOriginPos_apply]
      let v := p + baseOrigin
      have hp_bound : ∀ i : Fin 4, |p i| ≤ M_T := by
        have hp0_le : p 0 ≤ M_T := closedTetrahedron_hyp_x0_le T hpT
        have hpp := hp.1
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hpp
        intro i
        have hi_sq : (p i) ^ 2 ≤ M_T ^ 2 := by
          fin_cases i
          · change (p 0) ^ 2 ≤ M_T ^ 2; nlinarith
          · change (p 1) ^ 2 ≤ M_T ^ 2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
          · change (p 2) ^ 2 ≤ M_T ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
          · change (p 3) ^ 2 ≤ M_T ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        have := sq_le_sq.mp hi_sq
        rwa [abs_of_pos hMT_pos] at this
      have hv_bound : ∀ i : Fin 4, |v i| ≤ M_T + 1 := by
        intro i
        have hb_le : |baseOrigin i| ≤ 1 :=
          Fin.cases (by simp [baseOrigin]) (fun _ => by simp [baseOrigin]) i
        exact (abs_add_le (p i) (baseOrigin i)).trans (add_le_add (hp_bound i) hb_le)
      have hvv_ge : 2 ≤ |form .hyperbolic v v| := by
        have hp_eq : form .hyperbolic p p = -1 := hp.1
        have hpe : form .hyperbolic p baseOrigin = -p 0 := by simp [form, baseOrigin]
        have he : form .hyperbolic baseOrigin baseOrigin = -1 := by simp [form, baseOrigin]
        have hd : form .hyperbolic v v = -2 * (1 + p 0) := by
          simp only [v, form_add_left, form_add_right, hp_eq, form_symm .hyperbolic baseOrigin p, hpe, he]
          ring
        rw [hd, abs_of_neg (by linarith)]
        linarith
      have hfvz_le : |form .hyperbolic v z| ≤ 4 * (M_T + 1) * dist x p := by
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        simp only [form, Fin.sum_univ_three, hs0, hs1, hs2]
        have htri : |-(v 0 * z 0) + (v 1 * z 1 + v 2 * z 2 + v 3 * z 3)| ≤
            |v 0| * |z 0| + |v 1| * |z 1| + |v 2| * |z 2| + |v 3| * |z 3| := by
          have t1 := abs_add_le (-(v 0 * z 0)) (v 1 * z 1 + v 2 * z 2 + v 3 * z 3)
          have t2 := abs_add_le (v 1 * z 1 + v 2 * z 2) (v 3 * z 3)
          have t3 := abs_add_le (v 1 * z 1) (v 2 * z 2)
          simp only [abs_neg, abs_mul] at t1 t2 t3
          linarith
        have hMT1_nonneg : 0 ≤ M_T + 1 := by linarith
        have m0 := mul_le_mul (hv_bound 0) (hnorm_xp 0) (abs_nonneg _) hMT1_nonneg
        have m1 := mul_le_mul (hv_bound 1) (hnorm_xp 1) (abs_nonneg _) hMT1_nonneg
        have m2 := mul_le_mul (hv_bound 2) (hnorm_xp 2) (abs_nonneg _) hMT1_nonneg
        have m3 := mul_le_mul (hv_bound 3) (hnorm_xp 3) (abs_nonneg _) hMT1_nonneg
        linarith
      have hcoeff_le : |2 * form .hyperbolic v z / form .hyperbolic v v| ≤
          4 * (M_T + 1) * dist x p := by
        rw [abs_div, abs_mul, Nat.abs_ofNat, div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg (form .hyperbolic v z)]
      change |(-z + (2 * form .hyperbolic v z / form .hyperbolic v v) • v) k| ≤ C_T * dist x p
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have htri_k := abs_add_le (-z k) ((2 * form .hyperbolic v z / form .hyperbolic v v) * v k)
      rw [abs_neg, abs_mul] at htri_k
      have hprod_v := mul_le_mul hcoeff_le (hv_bound k) (abs_nonneg _)
        (mul_nonneg (by linarith) dist_nonneg)
      have h1 : |z k| ≤ dist x p := hnorm_xp k
      dsimp [C_T]
      nlinarith [dist_nonneg (x := x) (y := p)]
  -- Now finish klein bounds for y = L.symm x
  let y := L.symm x
  have herr : ∀ k : Fin 4, |L.symm (x - p) k| < η / 4 := by
    intro k
    calc
      |L.symm (x - p) k| ≤ C_T * dist x p := hbound_Lsymm k
      _ < C_T * (η / (4 * C_T)) := mul_lt_mul_of_pos_left hdist hCT_pos
      _ = η / 4 := by field_simp [ne_of_gt hCT_pos]
  have hy0 : 1 / 2 ≤ y 0 := by
    have h0 := congrFun hdiff_split 0
    simp only [Pi.add_apply, baseOrigin, Fin.cons_zero] at h0
    have := (abs_lt.mp (herr 0)).1
    change 1 / 2 ≤ L.symm x 0
    linarith
  have hy0_pos : 0 < y 0 := by linarith
  have hy_klein : ∀ j : Fin 3, |klein y j| ≤ η := by
    intro j
    have hj := congrFun hdiff_split j.succ
    simp only [Pi.add_apply, baseOrigin, Fin.cons_succ, Pi.zero_apply, zero_add] at hj
    have habs_y0 : |y 0| = y 0 := abs_of_pos hy0_pos
    rw [klein, abs_div, habs_y0, div_le_iff₀ hy0_pos]
    change |L.symm x j.succ| ≤ η * y 0
    rw [hj]
    have hlt := (herr j.succ).le
    nlinarith
  have hy_box : klein y ∈ kleinBox := fun j => (hy_klein j).trans (by linarith)
  have hy_mod : InModel g y := (moveOrigin_inModel g p hp y).mpr (by
    simpa [y, L] using ((mem_closedTetrahedron_iff T x).mp hxT).1)
  exact ⟨hy0_pos, hy_box, hy_klein, kleinLift_klein hy_mod hy0_pos hy_box⟩

lemma dot_single_one (j : Fin 3) (u : X3) : dot (Pi.single j 1) u = u j := by
  unfold dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

lemma dot_neg_single_one (j : Fin 3) (u : X3) : dot (-Pi.single j 1) u = -u j := by
  have h : dot (-Pi.single j 1) u = -dot (Pi.single j 1) u := by
    simp [dot, Finset.sum_neg_distrib]
  rw [h, dot_single_one]

def gridBoxCs (N : ℕ) (m : Fin 3 → Fin N) : List (X3 × ℝ) :=
  (List.finRange 3).flatMap fun j =>
    [(-Pi.single j 1, -((m j : ℝ) / N)), (Pi.single j 1, ((m j : ℝ) + 1) / N)]

lemma hPoly_gridBoxCs (N : ℕ) (m : Fin 3 → Fin N) :
    hPoly (gridBoxCs N m) =
      {u : X3 | ∀ j : Fin 3, (m j : ℝ) / N ≤ u j ∧ u j ≤ ((m j : ℝ) + 1) / N} := by
  ext u
  simp only [hPoly, gridBoxCs, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
  constructor
  · intro h j
    have h1 := h (-Pi.single j 1, -((m j : ℝ) / N)) ⟨j, Or.inl rfl⟩
    have h2 := h (Pi.single j 1, ((m j : ℝ) + 1) / N) ⟨j, Or.inr rfl⟩
    simp only [dot_neg_single_one, dot_single_one] at h1 h2
    exact ⟨by linarith, h2⟩
  · rintro hu _ ⟨j, rfl | rfl⟩
    · simp only [dot_neg_single_one]
      linarith [(hu j).1]
    · simp only [dot_single_one]
      exact (hu j).2

lemma gridBoxCs_interior_strict {N : ℕ} (m : Fin 3 → Fin N) {u : X3}
    (hu : u ∈ interior (hPoly (stdSimplex3Cs ++ gridBoxCs N m))) (j : Fin 3) :
    (m j : ℝ) / N < u j ∧ u j < ((m j : ℝ) + 1) / N := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨δ, hδ, hball⟩
  let ej : X3 := Pi.single j (δ / 2)
  have hm_ball : u - ej ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, pi_norm_lt_iff hδ]
    intro k; simp only [ej, Pi.single_apply, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos (half_pos hδ)] <;> linarith
  have hp_ball : u + ej ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hδ]
    intro k; simp only [ej, Pi.single_apply, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos (half_pos hδ)] <;> linarith
  have h1 := hball hm_ball
  have h2 := hball hp_ball
  rw [hPoly_append, hPoly_gridBoxCs] at h1 h2
  have hlo := (h1.2 j).1
  have hhi := (h2.2 j).2
  simp only [Pi.sub_apply, Pi.add_apply, ej, Pi.single_eq_same] at hlo hhi
  exact ⟨by linarith, by linarith⟩

lemma subdiv_into_small_klein_pieces {g : Geometry} (T : Tetrahedron g) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 200) :
    ∃ (U : Polyhedron g) (S : Fin U.count → Tetrahedron g),
      region U = closedTetrahedron T ∧
      (∀ i : Fin U.count, Congruent (U.piece i) (S i)) ∧
      (∀ i : Fin U.count, closedTetrahedron (S i) ⊆
        kleinLift g '' {k : X3 | ∀ j : Fin 3, |k j| ≤ η}) := by
  classical
  rcases moveOrigin_symm_klein_small T hη0 hη1 with ⟨δ_X4, hδ_X4, hsmall⟩
  have hstd_comp : IsCompact stdSimplex3 :=
    closedSimplex_stdVert3 ▸ isCompact_closedSimplex 3 stdVert3
  have huc : UniformContinuousOn (unChart T) stdSimplex3 :=
    hstd_comp.uniformContinuousOn_of_continuous (continuousOn_unChart T)
  rcases Metric.uniformContinuousOn_iff.mp huc δ_X4 hδ_X4 with ⟨δ_u, hδ_u, huc_dist⟩
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (half_pos hδ_u)
  let N : ℕ := N0 + 1
  have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hN_mesh : 1 / (N : ℝ) < δ_u := by
    have h1 : 1 / (N : ℝ) = 1 / ((N0 : ℝ) + 1) := by simp [N]
    linarith
  let cellCs : (Fin 3 → Fin N) → List (X3 × ℝ) := fun m => stdSimplex3Cs ++ gridBoxCs N m
  have hcell_eq : ∀ m, hPoly (cellCs m) = stdSimplex3 ∩ hPoly (gridBoxCs N m) := by
    intro m; rw [hPoly_append, hPoly_stdSimplex3Cs]
  have hcell_std : ∀ m, hPoly (cellCs m) ⊆ stdSimplex3 := fun m _ hu => (hcell_eq m ▸ hu).1
  let actPred : (Fin 3 → Fin N) → Prop := fun m => (interior (hPoly (cellCs m))).Nonempty
  let M_act := Finset.univ.filter actPred
  let liftM : ∀ m : (Fin 3 → Fin N), actPred m → LiftedSubpoly T (hPoly (cellCs m)) :=
    fun m hact => lift_hPoly_triangulation T (cellCs m) (hcell_std m) hact
  let Idx := Σ m : M_act, Fin (liftM m.1 (Finset.mem_filter.mp m.2).2).count
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pieceU : Idx → Tetrahedron g := fun p =>
    (liftM p.1.1 (Finset.mem_filter.mp p.1.2).2).piece p.2
  let U : Polyhedron g :=
    { count := Fintype.card Idx
      piece := fun k => pieceU (e.symm k)
      disjoint_interior := fun k1 k2 hk => by
        dsimp only
        rcases h1 : e.symm k1 with ⟨⟨m1, hm1⟩, s1⟩
        rcases h2 : e.symm k2 with ⟨⟨m2, hm2⟩, s2⟩
        dsimp only [pieceU]
        by_cases hm : m1 = m2
        · subst hm
          have hs : s1 ≠ s2 := by
            intro hss; subst hss
            exact hk (e.symm.injective (h1.trans h2.symm))
          exact (liftM m1 (Finset.mem_filter.mp hm1).2).disjoint_open hs
        · obtain ⟨j, hmj⟩ : ∃ j : Fin 3, m1 j ≠ m2 j := Function.ne_iff.mp hm
          have ho1 := (liftM m1 (Finset.mem_filter.mp hm1).2).open_in_int s1
          have ho2 := (liftM m2 (Finset.mem_filter.mp hm2).2).open_in_int s2
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases ho1 hx1 with ⟨u1, hu1, rfl⟩
          rcases ho2 hx2 with ⟨u2, hu2, heq⟩
          have hu1_std := hcell_std m1 (interior_subset hu1)
          have hu2_std := hcell_std m2 (interior_subset hu2)
          have hu_eq : u1 = u2 := by
            have := congrArg (chart T) heq
            rw [chart_unChart T hu2_std, chart_unChart T hu1_std] at this
            exact this.symm
          subst hu_eq
          have hb1 := gridBoxCs_interior_strict m1 hu1 j
          have hb2 := gridBoxCs_interior_strict m2 hu2 j
          rcases lt_or_gt_of_ne hmj with hlt | hgt
          · have hle_nat : (m1 j : ℕ) + 1 ≤ m2 j := Nat.succ_le_of_lt hlt
            have hle_real : ((m1 j : ℝ) + 1) / N ≤ (m2 j : ℝ) / N := by
              gcongr; exact_mod_cast hle_nat
            linarith
          · have hle_nat : (m2 j : ℕ) + 1 ≤ m1 j := Nat.succ_le_of_lt hgt
            have hle_real : ((m2 j : ℝ) + 1) / N ≤ (m1 j : ℝ) / N := by
              gcongr; exact_mod_cast hle_nat
            linarith }
  have hU_reg : region U = closedTetrahedron T := by
    have hreg_eq : region U = unChart T '' (⋃ (m : Fin 3 → Fin N) (_ : actPred m), hPoly (cellCs m)) := by
      ext x
      simp only [region, U, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨k, hk⟩
        rcases h : e.symm k with ⟨m, s⟩
        have hk' : x ∈ closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece s) := by
          simpa [h, pieceU] using hk
        have hmem_u : x ∈ ⋃ r, closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece r) :=
          Set.mem_iUnion.mpr ⟨s, hk'⟩
        rw [(liftM m.1 (Finset.mem_filter.mp m.2).2).cover_closed] at hmem_u
        rcases hmem_u with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨m.1, (Finset.mem_filter.mp m.2).2, hu⟩, rfl⟩
      · rintro ⟨u, ⟨m, hm_act, hum⟩, rfl⟩
        have hmem_u : unChart T u ∈ unChart T '' hPoly (cellCs m) := ⟨u, hum, rfl⟩
        rw [← (liftM m hm_act).cover_closed] at hmem_u
        rcases Set.mem_iUnion.mp hmem_u with ⟨s, hs⟩
        refine ⟨e ⟨⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_act⟩⟩, s⟩, ?_⟩
        rw [e.symm_apply_apply]
        exact hs
    have hcov_std : (⋃ (m : Fin 3 → Fin N) (_ : actPred m), hPoly (cellCs m)) = stdSimplex3 := by
      let U_all := ⋃ (m : Fin 3 → Fin N) (_ : actPred m), hPoly (cellCs m)
      have hU_eq : U_all = ⋃ m ∈ M_act, hPoly (cellCs m) := by
        ext v; simp [U_all, M_act]
      have hU_closed : IsClosed U_all :=
        hU_eq ▸ isClosed_biUnion_finset fun m _ => isClosed_hPoly (cellCs m)
      apply Set.Subset.antisymm
      · rintro u hu
        rcases Set.mem_iUnion₂.mp hu with ⟨m, _, hum⟩
        exact hcell_std m hum
      · rw [← closure_openStdSimplex3]
        refine closure_minimal ?_ hU_closed
        intro u hu_open
        change u ∈ U_all
        rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        let planes : Fin 3 × Fin (N + 1) → Set X3 :=
          fun jc => {v : X3 | dot (Pi.single jc.1 1) v = (jc.2 : ℝ) / N}
        have hpl_closed : ∀ jc ∈ (Finset.univ : Finset (Fin 3 × Fin (N + 1))), IsClosed (planes jc) :=
          fun jc _ => isClosed_eq (continuous_dot_right _) continuous_const
        have hpl_empty : ∀ jc ∈ (Finset.univ : Finset (Fin 3 × Fin (N + 1))), interior (planes jc) = ∅ := by
          intro jc _
          have hne : (Pi.single jc.1 (1 : ℝ) : X3) ≠ 0 := by
            intro h0; have := congrFun h0 jc.1; simp at this
          exact interior_hyperplane_eq_empty hne _
        have hbad := interior_biUnion_eq_empty Finset.univ hpl_closed hpl_empty
        have hopen_std : IsOpen openStdSimplex3 := by
          rw [openStdSimplex3_eq_interior]; exact isOpen_interior
        let N_open := Metric.ball u δ ∩ openStdSimplex3
        have hN_open : IsOpen N_open := Metric.isOpen_ball.inter hopen_std
        have huN : u ∈ N_open := ⟨Metric.mem_ball_self hδ, hu_open⟩
        have hnot_sub : ¬ (N_open ⊆ ⋃ jc ∈ (Finset.univ : Finset (Fin 3 × Fin (N + 1))), planes jc) := by
          intro hsub
          have := interior_maximal hsub hN_open huN
          rw [hbad] at this
          exact this
        rcases Set.not_subset.mp hnot_sub with ⟨y, ⟨hy_ball, hy_open⟩, hy_not_pl⟩
        refine ⟨y, ?_, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
        have hy_lt1 : ∀ j : Fin 3, y j < 1 := by
          intro j
          have hj_le : y j ≤ ∑ r : Fin 3, y r :=
            Finset.single_le_sum (fun r _ => (hy_open.1 r).le) (Finset.mem_univ j)
          exact lt_of_le_of_lt hj_le hy_open.2
        let m : Fin 3 → Fin N := fun j =>
          ⟨Nat.floor ((N : ℝ) * y j),
            (Nat.floor_lt (mul_nonneg hN_pos.le (hy_open.1 j).le)).mpr
              (by simpa using mul_lt_mul_of_pos_left (hy_lt1 j) hN_pos)⟩
        have hy_strict : ∀ j : Fin 3, (m j : ℝ) / N < y j ∧ y j < ((m j : ℝ) + 1) / N := by
          intro j
          have hlo_le : (m j : ℝ) / N ≤ y j := by
            rw [div_le_iff₀ hN_pos, mul_comm]
            exact Nat.floor_le (mul_nonneg hN_pos.le (hy_open.1 j).le)
          have hhi_lt : y j < ((m j : ℝ) + 1) / N := by
            rw [lt_div_iff₀ hN_pos, mul_comm]
            exact Nat.lt_floor_add_one ((N : ℝ) * y j)
          have hne_lo : y j ≠ (m j : ℝ) / N := by
            intro heq
            apply hy_not_pl
            refine Set.mem_biUnion (x := (j, ⟨m j, Nat.lt_succ_of_lt (m j).2⟩)) (Finset.mem_univ _) ?_
            simp [planes, dot_single_one, heq]
          exact ⟨lt_of_le_of_ne hlo_le hne_lo.symm, hhi_lt⟩
        have hy_int_m : y ∈ interior (hPoly (cellCs m)) := by
          let U_m : Set X3 := openStdSimplex3 ∩
            ⋂ j : Fin 3, {v : X3 | (m j : ℝ) / N < v j ∧ v j < ((m j : ℝ) + 1) / N}
          have hUm_open : IsOpen U_m := hopen_std.inter (isOpen_iInter_of_finite fun j =>
            (isOpen_lt continuous_const (continuous_apply j)).inter
              (isOpen_lt (continuous_apply j) continuous_const))
          have hUm_sub : U_m ⊆ hPoly (cellCs m) := by
            rintro v ⟨hv_open, hv_int⟩
            rw [hcell_eq, hPoly_gridBoxCs]
            exact ⟨interior_subset (openStdSimplex3_eq_interior ▸ hv_open),
              fun j => ⟨(Set.mem_iInter.mp hv_int j).1.le, (Set.mem_iInter.mp hv_int j).2.le⟩⟩
          exact interior_maximal hUm_sub hUm_open ⟨hy_open, Set.mem_iInter.mpr hy_strict⟩
        exact Set.mem_iUnion₂.mpr ⟨m, ⟨y, hy_int_m⟩, interior_subset hy_int_m⟩
    rw [hreg_eq, hcov_std]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact unChart_mem_closedTetrahedron T hu
    · intro hx; exact ⟨chart T x, chart_mem_stdSimplex3 T hx, unChart_chart T hx⟩
  -- Now move each piece U.piece i to baseOrigin via (moveOrigin g p_i hp_i).symm
  let basePt : ∀ i : Fin U.count, X4 := fun i =>
    Classical.choose (openTetrahedron_nonempty (U.piece i))
  have hbasePt : ∀ i : Fin U.count, basePt i ∈ openTetrahedron (U.piece i) :=
    fun i => Classical.choose_spec (openTetrahedron_nonempty (U.piece i))
  have hbasePt_mod : ∀ i : Fin U.count, InModel g (basePt i) :=
    fun i => ((mem_openTetrahedron_iff _ _).mp (hbasePt i)).1
  let L_inv : ∀ i : Fin U.count, X4 ≃ₗ[ℝ] X4 :=
    fun i => (moveOrigin g (basePt i) (hbasePt_mod i)).symm
  have hL_inv_form : ∀ i x y, form g (L_inv i x) (L_inv i y) = form g x y := by
    intro i x y
    have := moveOrigin_form g (basePt i) (hbasePt_mod i) (L_inv i x) (L_inv i y)
    simpa [L_inv] using this.symm
  have hL_inv_mod : ∀ i x, InModel g x ↔ InModel g (L_inv i x) := by
    intro i x
    have := (moveOrigin_inModel g (basePt i) (hbasePt_mod i) (L_inv i x)).symm
    simpa [L_inv] using this
  let S : Fin U.count → Tetrahedron g :=
    fun i => mapTetra (L_inv i) (hL_inv_form i) (hL_inv_mod i) (U.piece i)
  refine ⟨U, S, hU_reg, fun i => congruent_mapTetra _ _ _ _, ?_⟩
  intro i y hy
  dsimp only [S] at hy
  rw [closedTetrahedron_mapTetra] at hy
  rcases hy with ⟨x, hx, rfl⟩
  -- Both x and basePt i lie in closedTetrahedron (U.piece i) ⊆ unChart T '' hPoly (cellCs m)
  rcases hm_s : e.symm i with ⟨m, s⟩
  have hmem_cell : ∀ z ∈ closedTetrahedron (U.piece i),
      ∃ u ∈ hPoly (cellCs m.1), unChart T u = z := by
    intro z hz
    have hz' : z ∈ closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece s) := by
      simpa [U, hm_s, pieceU] using hz
    have h_un : z ∈ ⋃ r, closedTetrahedron ((liftM m.1 (Finset.mem_filter.mp m.2).2).piece r) :=
      Set.mem_iUnion.mpr ⟨s, hz'⟩
    rw [(liftM m.1 (Finset.mem_filter.mp m.2).2).cover_closed] at h_un
    exact h_un
  rcases hmem_cell x hx with ⟨ux, hux, rfl⟩
  rcases hmem_cell (basePt i) (openTetrahedron_subset_closedTetrahedron _ (hbasePt i)) with
    ⟨up, hup, hup_eq⟩
  have hux_std := hcell_std m.1 hux
  have hup_std := hcell_std m.1 hup
  have hdist_u : dist ux up < δ_u := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ_u]
    intro j
    rw [hcell_eq, hPoly_gridBoxCs] at hux hup
    have bx := hux.2 j
    have bp := hup.2 j
    simp only [ Pi.sub_apply, Real.norm_eq_abs]
    have hdiff_le : |ux j - up j| ≤ 1 / (N : ℝ) := by
      rw [abs_le]
      have hsub1 : ((m.1 j : ℝ) + 1) / N - (m.1 j : ℝ) / N = 1 / N := by ring
      constructor <;> linarith
    exact lt_of_le_of_lt hdiff_le hN_mesh
  have hdist_X4 : dist (unChart T ux) (basePt i) < δ_X4 := by
    rw [← hup_eq]
    exact huc_dist ux hux_std up hup_std hdist_u
  have hxT : unChart T ux ∈ closedTetrahedron T := unChart_mem_closedTetrahedron T hux_std
  have hpT : basePt i ∈ closedTetrahedron T := by
    rw [← hup_eq]; exact unChart_mem_closedTetrahedron T hup_std
  rcases hsmall (basePt i) hpT (unChart T ux) hxT hdist_X4 (hbasePt_mod i) with
    ⟨_, _, hklein_le, hklein_eq⟩
  exact ⟨klein (L_inv i (unChart T ux)), hklein_le, hklein_eq⟩


/-! ### Section 5A: MultisetEquiv, Disjoint Extension, and Volume Embedding -/

lemma multiset_rel_cons_left {α β : Type*} {r : α → β → Prop} {a : α}
    {m : Multiset α} {n : Multiset β} (h : Multiset.Rel r (a ::ₘ m) n) :
    ∃ b : β, ∃ n' : Multiset β, n = b ::ₘ n' ∧ r a b ∧ Multiset.Rel r m n' := by
  classical
  generalize hX : (a ::ₘ m : Multiset α) = X at h
  induction h generalizing a m with
  | zero => simp at hX
  | @cons x y l1 l2 hxy hl ih =>
    by_cases hxa : x = a
    · subst hxa
      have hm : m = l1 := (Multiset.cons_inj_right x).mp hX
      subst hm
      exact ⟨y, l2, rfl, hxy, hl⟩
    · have ha_mem : a ∈ x ::ₘ l1 := by
        rw [← hX]; exact Multiset.mem_cons_self a m
      have ha_l1 : a ∈ l1 := (Multiset.mem_cons.mp ha_mem).resolve_left (Ne.symm hxa)
      obtain ⟨l1', rfl⟩ := Multiset.exists_cons_of_mem ha_l1
      have hm_eq : x ::ₘ l1' = m := by
        rw [Multiset.cons_swap] at hX
        exact (Multiset.cons_inj_right a).mp hX.symm
      rcases ih rfl with ⟨b, l2', rfl, hab, hl'⟩
      refine ⟨b, y ::ₘ l2', Multiset.cons_swap y b l2', hab, ?_⟩
      rw [← hm_eq]
      exact Multiset.Rel.cons hxy hl'

lemma multiset_rel_zero_left {α β : Type*} {r : α → β → Prop} {n : Multiset β}
    (h : Multiset.Rel r 0 n) : n = 0 := by
  generalize hZ : (0 : Multiset α) = Z at h
  cases h with
  | zero => rfl
  | cons => simp at hZ

lemma multiset_rel_split_add {α β : Type*} {r : α → β → Prop}
    {M1 M2 : Multiset α} {N : Multiset β} (h : Multiset.Rel r (M1 + M2) N) :
    ∃ N1 N2 : Multiset β, N = N1 + N2 ∧ Multiset.Rel r M1 N1 ∧ Multiset.Rel r M2 N2 := by
  induction M1 using Multiset.induction_on generalizing N with
  | empty =>
    exact ⟨0, N, (zero_add N).symm, .zero, by simpa using h⟩
  | cons a M1' ih =>
    rw [Multiset.cons_add] at h
    rcases multiset_rel_cons_left h with ⟨b, N', rfl, hab, h'⟩
    rcases ih h' with ⟨N1', N2, rfl, h1, h2⟩
    exact ⟨b ::ₘ N1', N2, (Multiset.cons_add b N1' N2).symm, .cons hab h1, h2⟩

lemma multiset_rel_symm {α β : Type*} {r : α → β → Prop} {M : Multiset α} {N : Multiset β}
    (h : Multiset.Rel r M N) : Multiset.Rel (fun y x => r x y) N M := by
  induction h with
  | zero => exact .zero
  | cons hxy _ ih => exact .cons hxy ih

lemma multiset_rel_split_right_add {α β : Type*} {r : α → β → Prop}
    {M : Multiset α} {N1 N2 : Multiset β} (h : Multiset.Rel r M (N1 + N2)) :
    ∃ M1 M2 : Multiset α, M = M1 + M2 ∧ Multiset.Rel r M1 N1 ∧ Multiset.Rel r M2 N2 := by
  rcases multiset_rel_split_add (multiset_rel_symm h) with ⟨M1, M2, rfl, h1, h2⟩
  exact ⟨M1, M2, rfl, multiset_rel_symm h1, multiset_rel_symm h2⟩

lemma rel_congruent_refl {g : Geometry} (M : Multiset (Tetrahedron g)) :
    Multiset.Rel Congruent M M := by
  induction M using Multiset.induction_on with
  | empty => exact .zero
  | cons T M ih => exact .cons (Congruent.refl T) ih

lemma rel_congruent_symm {g : Geometry} {M N : Multiset (Tetrahedron g)}
    (h : Multiset.Rel Congruent M N) : Multiset.Rel Congruent N M := by
  induction h with
  | zero => exact .zero
  | cons hAB _ ih => exact .cons (Congruent.symm hAB) ih

lemma rel_congruent_trans {g : Geometry} {M1 M2 M3 : Multiset (Tetrahedron g)}
    (h12 : Multiset.Rel Congruent M1 M2) (h23 : Multiset.Rel Congruent M2 M3) :
    Multiset.Rel Congruent M1 M3 := by
  induction h12 generalizing M3 with
  | zero =>
    rw [multiset_rel_zero_left h23]
    exact .zero
  | cons hAB _ ih =>
    rcases multiset_rel_cons_left h23 with ⟨C, M3', rfl, hBC, h23'⟩
    exact .cons (Congruent.trans hAB hBC) (ih h23')

lemma multiset_rel_finset_sum {α β ι : Type*} [DecidableEq ι] {r : α → β → Prop}
    (s : Finset ι) (f : ι → Multiset α) (g_fn : ι → Multiset β)
    (h : ∀ i ∈ s, Multiset.Rel r (f i) (g_fn i)) :
    Multiset.Rel r (∑ i ∈ s, f i) (∑ i ∈ s, g_fn i) := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact Multiset.Rel.add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def MultisetEquiv {g : Geometry} (M N : Multiset (Tetrahedron g)) : Prop :=
  ∃ M' N' : Multiset (Tetrahedron g),
    MultisetRefines M M' ∧ MultisetRefines N N' ∧ Multiset.Rel Congruent M' N'

lemma MultisetEquiv.refl {g : Geometry} (M : Multiset (Tetrahedron g)) :
    MultisetEquiv M M :=
  ⟨M, M, .refl M, .refl M, rel_congruent_refl M⟩

lemma MultisetEquiv.symm {g : Geometry} {M N : Multiset (Tetrahedron g)}
    (h : MultisetEquiv M N) : MultisetEquiv N M := by
  rcases h with ⟨M', N', hM, hN, hrel⟩
  exact ⟨N', M', hN, hM, rel_congruent_symm hrel⟩

lemma MultisetEquiv.trans {g : Geometry} {M1 M2 M3 : Multiset (Tetrahedron g)}
    (h12 : MultisetEquiv M1 M2) (h23 : MultisetEquiv M2 M3) :
    MultisetEquiv M1 M3 := by
  rcases h12 with ⟨A1, A2, hM1, hM2A, hrelA⟩
  rcases h23 with ⟨B2, B3, hM2B, hM3, hrelB⟩
  rcases common_multiset_refinement hM2A hM2B with ⟨C2, hAC2, hBC2⟩
  rcases MultisetRefines.transport (rel_congruent_symm hrelA) hAC2 with ⟨C1, hAC1, hrelC21⟩
  rcases MultisetRefines.transport hrelB hBC2 with ⟨C3, hBC3, hrelC23⟩
  exact ⟨C1, C3, hM1.trans hAC1, hM3.trans hBC3,
    rel_congruent_trans (rel_congruent_symm hrelC21) hrelC23⟩

lemma MultisetEquiv.add {g : Geometry} {M1 N1 M2 N2 : Multiset (Tetrahedron g)}
    (h1 : MultisetEquiv M1 N1) (h2 : MultisetEquiv M2 N2) :
    MultisetEquiv (M1 + M2) (N1 + N2) := by
  rcases h1 with ⟨M1', N1', hM1, hN1, hr1⟩
  rcases h2 with ⟨M2', N2', hM2, hN2, hr2⟩
  exact ⟨M1' + M2', N1' + N2', .add hM1 hM2, .add hN1 hN2, Multiset.Rel.add hr1 hr2⟩

lemma MultisetEquiv.of_refines {g : Geometry} {M M' : Multiset (Tetrahedron g)}
    (h : MultisetRefines M M') : MultisetEquiv M M' :=
  ⟨M', M', h, .refl M', rel_congruent_refl M'⟩

lemma MultisetEquiv.of_rel {g : Geometry} {M N : Multiset (Tetrahedron g)}
    (h : Multiset.Rel Congruent M N) : MultisetEquiv M N :=
  ⟨M, N, .refl M, .refl N, h⟩

lemma MultisetEquiv.finset_sum {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f1 f2 : ι → Multiset (Tetrahedron g))
    (h : ∀ i ∈ s, MultisetEquiv (f1 i) (f2 i)) :
    MultisetEquiv (∑ i ∈ s, f1 i) (∑ i ∈ s, f2 i) := by
  induction s using Finset.induction_on with
  | empty => exact .refl 0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact .add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Multiset Volume Invariance and Positivity -/

def vol4Multiset {g : Geometry} (M : Multiset (Tetrahedron g)) : ℝ :=
  (M.map vol4).sum

@[simp]
lemma vol4Multiset_zero {g : Geometry} : vol4Multiset (0 : Multiset (Tetrahedron g)) = 0 := by
  simp [vol4Multiset]

@[simp]
lemma vol4Multiset_singleton {g : Geometry} (T : Tetrahedron g) :
    vol4Multiset ({T} : Multiset (Tetrahedron g)) = vol4 T := by
  simp [vol4Multiset]

@[simp]
lemma vol4Multiset_cons {g : Geometry} (T : Tetrahedron g) (M : Multiset (Tetrahedron g)) :
    vol4Multiset (T ::ₘ M) = vol4 T + vol4Multiset M := by
  simp [vol4Multiset]

@[simp]
lemma vol4Multiset_add {g : Geometry} (M N : Multiset (Tetrahedron g)) :
    vol4Multiset (M + N) = vol4Multiset M + vol4Multiset N := by
  simp [vol4Multiset]

lemma vol4Multiset_finset_sum {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Multiset (Tetrahedron g)) :
    vol4Multiset (∑ i ∈ s, f i) = ∑ i ∈ s, vol4Multiset (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, vol4Multiset_add, Finset.sum_insert hat, ih]

lemma vol4Multiset_nonneg {g : Geometry} (M : Multiset (Tetrahedron g)) :
    0 ≤ vol4Multiset M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons T M ih =>
    rw [vol4Multiset_cons]
    linarith [vol4_pos T]

lemma vol4Multiset_eq_zero_iff {g : Geometry} {M : Multiset (Tetrahedron g)} :
    vol4Multiset M = 0 ↔ M = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons T M ih =>
    rw [vol4Multiset_cons]
    constructor
    · intro h
      exfalso
      linarith [vol4_pos T, vol4Multiset_nonneg M]
    · intro h; simp at h

lemma vol4Multiset_pos_of_ne_zero {g : Geometry} {M : Multiset (Tetrahedron g)} (h : M ≠ 0) :
    0 < vol4Multiset M :=
  lt_of_le_of_ne (vol4Multiset_nonneg M) (Ne.symm (mt vol4Multiset_eq_zero_iff.mp h))

lemma vol4Multiset_piecesMultiset {g : Geometry} (U : Polyhedron g) :
    vol4Multiset (piecesMultiset U) = ∑ i : Fin U.count, vol4 (U.piece i) := by
  classical
  simp only [piecesMultiset, vol4Multiset_finset_sum, vol4Multiset_singleton]

lemma vol4Multiset_isSubdiv {g : Geometry} {T : Tetrahedron g} {M : Multiset (Tetrahedron g)}
    (h : IsSubdiv T M) : vol4Multiset M = vol4 T := by
  rcases h with ⟨U, hU_reg, rfl⟩
  rw [vol4Multiset_piecesMultiset, ← vol4_subdiv T U hU_reg]

lemma vol4Multiset_refines {g : Geometry} {M M' : Multiset (Tetrahedron g)}
    (h : MultisetRefines M M') : vol4Multiset M' = vol4Multiset M := by
  induction h with
  | zero => rfl
  | cons hT _ ih =>
    rw [vol4Multiset_add, vol4Multiset_cons, vol4Multiset_isSubdiv hT, ih]

lemma vol4Multiset_rel {g : Geometry} {M N : Multiset (Tetrahedron g)}
    (h : Multiset.Rel Congruent M N) : vol4Multiset M = vol4Multiset N := by
  induction h with
  | zero => rfl
  | cons hAB _ ih =>
    rw [vol4Multiset_cons, vol4Multiset_cons, vol4_congruent hAB, ih]

lemma vol4Multiset_equiv {g : Geometry} {M N : Multiset (Tetrahedron g)}
    (h : MultisetEquiv M N) : vol4Multiset M = vol4Multiset N := by
  rcases h with ⟨M', N', hM, hN, hrel⟩
  rw [← vol4Multiset_refines hM, ← vol4Multiset_refines hN, vol4Multiset_rel hrel]

/-! ### Extending Pairwise Disjoint Families of Subtetrahedra -/

lemma MultisetRefines.finset_sum_general {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f1 f2 : ι → Multiset (Tetrahedron g))
    (h : ∀ i ∈ s, MultisetRefines (f1 i) (f2 i)) :
    MultisetRefines (∑ i ∈ s, f1 i) (∑ i ∈ s, f2 i) := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact .add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma MultisetRefines.split_finset_sum_general {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Multiset (Tetrahedron g)) {K : Multiset (Tetrahedron g)}
    (h : MultisetRefines (∑ i ∈ s, f i) K) :
    ∃ sub : ι → Multiset (Tetrahedron g),
      K = ∑ i ∈ s, sub i ∧ ∀ i ∈ s, MultisetRefines (f i) (sub i) := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.sum_empty] at h
    rw [MultisetRefines.zero_left_iff.mp h]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat] at h
    rcases h.split_add with ⟨K1, K2, rfl, hK1, hK2⟩
    rcases ih hK2 with ⟨sub, rfl, hsub⟩
    refine ⟨fun i => if i = a then K1 else sub i, ?_, ?_⟩
    · rw [Finset.sum_insert hat, if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (if_neg (ne_of_mem_of_not_mem hi hat)).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa using hK1
      · dsimp only
        rw [if_neg (ne_of_mem_of_not_mem hit hat)]
        exact hsub i hit

lemma isSubdiv_closed_subset {g : Geometry} {T X : Tetrahedron g} {M : Multiset (Tetrahedron g)}
    (hsub : IsSubdiv T M) (hX : X ∈ M) :
    closedTetrahedron X ⊆ closedTetrahedron T := by
  rcases hsub with ⟨U, hU_reg, rfl⟩
  rcases Multiset.mem_sum.mp hX with ⟨i, _, hi⟩
  rw [Multiset.mem_singleton.mp hi, ← hU_reg]
  exact Set.subset_iUnion (fun i => closedTetrahedron (U.piece i)) i

lemma extend_disjoint_subtetrahedra {g : Geometry} (T : Tetrahedron g) :
    ∀ (m : ℕ) (E : Fin m → Tetrahedron g),
      (∀ a : Fin m, closedTetrahedron (E a) ⊆ closedTetrahedron T) →
      Pairwise (fun a1 a2 => Disjoint (openTetrahedron (E a1)) (openTetrahedron (E a2))) →
      ∃ (E' : Fin m → Multiset (Tetrahedron g)) (R : Multiset (Tetrahedron g)),
        (∀ a : Fin m, IsSubdiv (E a) (E' a)) ∧
        IsSubdiv T ((∑ a : Fin m, E' a) + R) := by
  classical
  intro m
  induction m with
  | zero =>
    intro E _ _
    exact ⟨fun a => Fin.elim0 a, {T}, fun a => Fin.elim0 a, by simpa using IsSubdiv.refl T⟩
  | succ m ih =>
    intro E hsub hdisj
    rcases extend_subtetrahedron (hsub 0) with ⟨C0, h0⟩
    rcases ih (fun j => E j.succ) (fun j => hsub j.succ)
      (fun j1 j2 hj => hdisj (fun h => hj (Fin.succ_inj.mp h))) with
      ⟨E_tail, R_tail, hE_tail, htail⟩
    rcases exists_common_subdiv T h0 htail with ⟨M3, href0, hreft⟩
    have hT_M3 : IsSubdiv T M3 :=
      MultisetRefines.singleton_iff.mp ((MultisetRefines.singleton_iff.mpr h0).trans href0)
    rcases href0.split_add with ⟨W0, C0', hM3_0, hW0_ref, _⟩
    have hW0_sub : IsSubdiv (E 0) W0 := MultisetRefines.singleton_iff.mp hW0_ref
    rcases hreft.split_add with ⟨W_tail_sum, R_tail', hM3_t, hWt_ref, _⟩
    rcases hWt_ref.split_finset_sum_general Finset.univ E_tail with ⟨E'_tail, rfl, hE'_ref⟩
    have hE'_sub : ∀ j : Fin m, IsSubdiv (E j.succ) (E'_tail j) := fun j =>
      MultisetRefines.singleton_iff.mp
        ((MultisetRefines.singleton_iff.mpr (hE_tail j)).trans (hE'_ref j (Finset.mem_univ j)))
    have hdisj_mult : ∀ X ∈ W0, X ∉ ∑ j : Fin m, E'_tail j := by
      intro X hX0 hXt
      rcases Multiset.mem_sum.mp hXt with ⟨j, _, hXj⟩
      have ho0 : openTetrahedron X ⊆ openTetrahedron (E 0) :=
        openTetrahedron_subset_of_closed_subset (isSubdiv_closed_subset hW0_sub hX0)
      have hoj : openTetrahedron X ⊆ openTetrahedron (E j.succ) :=
        openTetrahedron_subset_of_closed_subset (isSubdiv_closed_subset (hE'_sub j) hXj)
      rcases openTetrahedron_nonempty X with ⟨x, hx⟩
      exact Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero j).symm) (ho0 hx) (hoj hx)
    have hle : W0 + (∑ j : Fin m, E'_tail j) ≤ M3 := by
      rw [Multiset.le_iff_count]
      intro X
      rw [Multiset.count_add]
      by_cases hX : X ∈ ∑ j : Fin m, E'_tail j
      · have hnot0 : X ∉ W0 := fun h0' => hdisj_mult X h0' hX
        rw [Multiset.count_eq_zero.mpr hnot0, zero_add, hM3_t, Multiset.count_add]
        omega
      · rw [Multiset.count_eq_zero.mpr hX, add_zero, hM3_0, Multiset.count_add]
        omega
    rcases Multiset.le_iff_exists_add.mp hle with ⟨R, hR_eq⟩
    refine ⟨Fin.cons W0 E'_tail, R, ?_, ?_⟩
    · intro a
      refine Fin.cases hW0_sub hE'_sub a
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hR_eq]
      exact hT_M3

lemma polyhedron_piece_injective {g : Geometry} (W : Polyhedron g) :
    Function.Injective W.piece := by
  intro i j hij_eq
  by_contra hij_ne
  rcases openTetrahedron_nonempty (W.piece i) with ⟨x, hx⟩
  exact Set.disjoint_left.mp (W.disjoint_interior hij_ne) hx (hij_eq ▸ hx)

lemma piecesMultiset_nodup {g : Geometry} (W : Polyhedron g) :
    (piecesMultiset W).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro X
  by_cases hex : ∃ i : Fin W.count, W.piece i = X
  · rcases hex with ⟨i0, rfl⟩
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun i : Fin W.count => ({W.piece i} : Multiset (Tetrahedron g))) (Finset.mem_univ i0)).symm
    dsimp only [piecesMultiset]
    rw [hsplit, Multiset.count_add, Multiset.count_singleton_self]
    have hrest : Multiset.count (W.piece i0)
        (∑ i ∈ Finset.univ.erase i0, ({W.piece i} : Multiset (Tetrahedron g))) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_sum.mp hmem with ⟨i, hi_er, hi_eq⟩
      exact (Finset.ne_of_mem_erase hi_er)
        (polyhedron_piece_injective W (Multiset.mem_singleton.mp hi_eq).symm)
    omega
  · have h0 : Multiset.count X (piecesMultiset W) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_sum.mp hmem with ⟨i, _, hi⟩
      exact hex ⟨i, (Multiset.mem_singleton.mp hi).symm⟩
    omega

lemma extend_submultiset_of_polyhedron {g : Geometry} (W : Polyhedron g)
    {K : Multiset (Tetrahedron g)} (hK_le : K ≤ piecesMultiset W)
    (D : Tetrahedron g) (hsub : ∀ X ∈ K, closedTetrahedron X ⊆ closedTetrahedron D) :
    ∃ K' R : Multiset (Tetrahedron g),
      MultisetRefines K K' ∧ IsSubdiv D (K' + R) := by
  classical
  have hnd : K.Nodup := Multiset.nodup_iff_count_le_one.mpr fun X =>
    (Multiset.le_iff_count.mp hK_le X).trans
      (Multiset.nodup_iff_count_le_one.mp (piecesMultiset_nodup W) X)
  let F : Finset (Tetrahedron g) := ⟨K, hnd⟩
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  have hdisj : Pairwise (fun a1 a2 : Fin (Fintype.card F) =>
      Disjoint (openTetrahedron (e a1).1) (openTetrahedron (e a2).1)) := by
    intro a1 a2 hne
    have hval_ne : (e a1).1 ≠ (e a2).1 := fun h => hne (e.injective (Subtype.ext h))
    have hm1 : (e a1).1 ∈ piecesMultiset W := Multiset.mem_of_le hK_le (e a1).2
    have hm2 : (e a2).1 ∈ piecesMultiset W := Multiset.mem_of_le hK_le (e a2).2
    rcases Multiset.mem_sum.mp hm1 with ⟨i1, _, hi1⟩
    rcases Multiset.mem_sum.mp hm2 with ⟨i2, _, hi2⟩
    have eq1 : (e a1).1 = W.piece i1 := Multiset.mem_singleton.mp hi1
    have eq2 : (e a2).1 = W.piece i2 := Multiset.mem_singleton.mp hi2
    have hi_ne : i1 ≠ i2 := fun h => hval_ne (by rw [eq1, eq2, h])
    rw [eq1, eq2]
    exact W.disjoint_interior hi_ne
  rcases extend_disjoint_subtetrahedra D (Fintype.card F) (fun a => (e a).1)
    (fun a => hsub (e a).1 (e a).2) hdisj with ⟨E', R, hE'_sub, hD_sub⟩
  have hK_sum : K = ∑ a : Fin (Fintype.card F), {(e a).1} := by
    calc
      K = ∑ x ∈ F, ({x} : Multiset (Tetrahedron g)) := by
        simp [F, Finset.sum_eq_multiset_sum]
      _ = ∑ x : F, ({x.1} : Multiset (Tetrahedron g)) := (Finset.sum_coe_sort F _).symm
      _ = ∑ a : Fin (Fintype.card F), {(e a).1} :=
        Fintype.sum_equiv e.symm _ _ fun x => by simp
  refine ⟨∑ a : Fin (Fintype.card F), E' a, R, ?_, hD_sub⟩
  rw [hK_sum]
  exact MultisetRefines.finset_sum Finset.univ (fun a => (e a).1) E' fun a _ => hE'_sub a

/-! ### Klein Projections, Grid Cube Measures, and Volume Embedding -/

def smallBox : Set X3 := {k : X3 | ∀ j : Fin 3, |k j| ≤ 1 / 200}

lemma smallBox_subset_kleinBox : smallBox ⊆ kleinBox :=
  fun _ hk j => (hk j).trans (by norm_num)

lemma isClosed_kleinBox : IsClosed kleinBox := by
  have heq : kleinBox = ⋂ j : Fin 3, {k : X3 | |k j| ≤ 1 / 4} := by ext; simp [kleinBox]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const

lemma volume_kleinBox_lt_top : volume kleinBox < ⊤ := by
  have hsub : kleinBox ⊆ Metric.closedBall (0 : X3) 1 := by
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    exact (hk j).trans (by norm_num)
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : X3) 1).measure_lt_top

def kleinClosed {g : Geometry} (D : Tetrahedron g) : Set X3 :=
  kleinBox ∩ kleinLift g ⁻¹' closedTetrahedron D

def kleinOpen {g : Geometry} (D : Tetrahedron g) : Set X3 :=
  kleinBox ∩ kleinLift g ⁻¹' openTetrahedron D

lemma kleinClosed_props {g : Geometry} (D : Tetrahedron g)
    (hD : closedTetrahedron D ⊆ kleinLift g '' smallBox) :
    kleinClosed D ⊆ smallBox ∧
    kleinLift g '' kleinClosed D = closedTetrahedron D ∧
    IsClosed (kleinClosed D) := by
  have hsub_sm : kleinClosed D ⊆ smallBox := by
    rintro k ⟨hk_box, hk_D⟩
    rcases hD hk_D with ⟨k', hk'_sm, heq⟩
    have hkk' : k = k' := by
      have := congrArg klein heq
      rw [klein_kleinLift (smallBox_subset_kleinBox hk'_sm), klein_kleinLift hk_box] at this
      exact this.symm
    rwa [← hkk'] at hk'_sm
  refine ⟨hsub_sm, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨k, ⟨_, hk_D⟩, rfl⟩; exact hk_D
    · intro x hx
      rcases hD hx with ⟨k, hk_sm, rfl⟩
      exact ⟨k, ⟨smallBox_subset_kleinBox hk_sm, hx⟩, rfl⟩
  · exact (continuousOn_kleinLift g).preimage_isClosed_of_isClosed
      isClosed_kleinBox (isClosed_closedTetrahedron D)

lemma kleinOpen_props {g : Geometry} (D : Tetrahedron g)
    (hD : closedTetrahedron D ⊆ kleinLift g '' smallBox) :
    kleinOpen D ⊆ kleinClosed D ∧
    kleinLift g '' kleinOpen D = openTetrahedron D ∧
    IsOpen (kleinOpen D) := by
  have hsub_cl : kleinOpen D ⊆ kleinClosed D :=
    fun _ hk => ⟨hk.1, openTetrahedron_subset_closedTetrahedron D hk.2⟩
  refine ⟨hsub_cl, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨k, ⟨_, hk_O⟩, rfl⟩; exact hk_O
    · intro x hx
      rcases hD (openTetrahedron_subset_closedTetrahedron D hx) with ⟨k, hk_sm, rfl⟩
      exact ⟨k, ⟨smallBox_subset_kleinBox hk_sm, hx⟩, rfl⟩
  · let openBox : Set X3 := {k : X3 | ∀ j : Fin 3, |k j| < 1 / 4}
    have hopenBox_open : IsOpen openBox := by
      have heq : openBox = ⋂ j : Fin 3, {k : X3 | |k j| < 1 / 4} := by ext; simp [openBox]
      rw [heq]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
    have hopenBox_sub : openBox ⊆ kleinBox := fun _ hk j => (hk j).le
    have hsm_open : smallBox ⊆ openBox := fun _ hk j => (hk j).trans_lt (by norm_num)
    let U4 : Set X4 := ⋂ i : Fin 4, {x : X4 | form g (D.normal i) x < 0}
    have hU4_open : IsOpen U4 := isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_form_right g (D.normal i)) continuous_const
    have heq : kleinOpen D = openBox ∩ kleinLift g ⁻¹' U4 := by
      ext k
      constructor
      · intro hk
        have hk_sm : k ∈ smallBox := (kleinClosed_props D hD).1 (hsub_cl hk)
        refine ⟨hsm_open hk_sm, Set.mem_iInter.mpr ?_⟩
        exact ((mem_openTetrahedron_iff D _).mp hk.2).2
      · rintro ⟨hk_ob, hk_U4⟩
        have hk_box := hopenBox_sub hk_ob
        refine ⟨hk_box, (mem_openTetrahedron_iff D _).mpr ⟨(inModel_kleinLift hk_box).1, ?_⟩⟩
        exact fun i => Set.mem_iInter.mp hk_U4 i
    rw [heq]
    exact ((continuousOn_kleinLift g).mono hopenBox_sub).isOpen_inter_preimage hopenBox_open hU4_open

def dotLinear3 (a : X3) : X3 →ₗ[ℝ] ℝ where
  toFun x := dot a x
  map_add' := dot_add_right a
  map_smul' c x := by simp [dot_smul_right]

lemma volume_affine_plane_X3_eq_zero {a : X3} (ha : a ≠ 0) (c : ℝ) :
    volume {k : X3 | dot a k = c} = 0 := by
  have haa : dot a a ≠ 0 := ne_of_gt (dot_self_pos_of_ne_zero ha)
  let k0 : X3 := (c / dot a a) • a
  have hk0 : dot a k0 = c := by
    simp [k0, dot_smul_right, div_mul_cancel₀ c haa]
  have hset : {k : X3 | dot a k = c} = k0 +ᵥ (↑(LinearMap.ker (dotLinear3 a)) : Set X3) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, dotLinear3,
      LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add]
    constructor
    · intro hk
      refine ⟨k - k0, ?_, by abel⟩
      rw [dot_sub_right, hk, hk0, sub_self]
    · rintro ⟨z, hz, rfl⟩
      rw [dot_add_right, hk0, hz, add_zero]
  rw [hset, measure_vadd]
  apply Measure.addHaar_submodule volume
  intro htop
  have ha_ker : a ∈ LinearMap.ker (dotLinear3 a) := by rw [htop]; trivial
  exact haa ha_ker

lemma volume_kleinOpen_eq_kleinClosed {g : Geometry} (D : Tetrahedron g)
    (hD : closedTetrahedron D ⊆ kleinLift g '' smallBox) :
    volume (kleinOpen D) = volume (kleinClosed D) := by
  have hsub : kleinOpen D ⊆ kleinClosed D := (kleinOpen_props D hD).1
  have hdiff_null : volume (kleinClosed D \ kleinOpen D) = 0 := by
    have hdiff_sub : kleinClosed D \ kleinOpen D ⊆
        ⋃ i : Fin 4, {k : X3 | form g (D.normal i) (Fin.cons 1 k) = 0} := by
      rintro k ⟨⟨hk_box, hk_cl⟩, hk_not_op⟩
      change kleinLift g k ∈ closedTetrahedron D at hk_cl
      rw [mem_closedTetrahedron_iff] at hk_cl
      have hnot_all : ¬ (∀ i : Fin 4, form g (D.normal i) (kleinLift g k) < 0) := by
        intro hall
        exact hk_not_op ⟨hk_box, (mem_openTetrahedron_iff D _).mpr ⟨hk_cl.1, hall⟩⟩
      have hex_ge : ∃ i : Fin 4, 0 ≤ form g (D.normal i) (kleinLift g k) := by
        by_contra hnone
        exact hnot_all fun i => lt_of_not_ge fun hge => hnone ⟨i, hge⟩
      rcases hex_ge with ⟨i, hi_ge⟩
      have hi_eq : form g (D.normal i) (kleinLift g k) = 0 := le_antisymm (hk_cl.2 i) hi_ge
      rw [kleinLift, form_smul_right] at hi_eq
      have hsc_pos : 0 < kleinScale g k := by linarith [(kleinScale_bounds (g := g) hk_box).1]
      exact Set.mem_iUnion.mpr ⟨i, (mul_eq_zero.mp hi_eq).resolve_left (ne_of_gt hsc_pos)⟩
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun i => ?_)
    let a_i : X3 := fun j => D.normal i j.succ
    let c_i : ℝ := match g with
      | .spherical => -D.normal i 0
      | .hyperbolic => D.normal i 0
    have hset_eq : {k : X3 | form g (D.normal i) (Fin.cons 1 k) = 0} =
        {k : X3 | dot a_i k = c_i} := by
      ext k
      cases g <;> simp only [form, dot, a_i, c_i, Fin.cons_zero, Fin.cons_succ, mul_one,
        Set.mem_ofPred_eq] <;> constructor <;> intro h <;> linarith
    rw [hset_eq]
    by_cases ha : a_i = 0
    · by_cases hc : c_i = 0
      · exfalso
        have hn0 : D.normal i = 0 := by
          ext m
          refine Fin.cases ?_ (fun j => congrFun ha j) m
          cases g <;> dsimp [c_i] at hc <;> simp <;> linarith
        have hpos := D.normal_pos i
        rw [hn0, form_zero_left] at hpos
        linarith
      · have hemp : {k : X3 | dot a_i k = c_i} = ∅ := by
          ext k; simp [ha, dot_zero_left, Ne.symm hc]
        simp [hemp]
    · exact volume_affine_plane_X3_eq_zero ha c_i
  have hunion : kleinOpen D ∪ (kleinClosed D \ kleinOpen D) = kleinClosed D :=
    Set.union_sdiff_cancel hsub
  apply le_antisymm (measure_mono hsub)
  calc
    volume (kleinClosed D)
      = volume (kleinOpen D ∪ (kleinClosed D \ kleinOpen D)) := by rw [hunion]
    _ ≤ volume (kleinOpen D) + volume (kleinClosed D \ kleinOpen D) := measure_union_le _ _
    _ = volume (kleinOpen D) := by rw [hdiff_null, add_zero]

lemma vol4_klein_sandwich_real {g : Geometry} (D : Tetrahedron g)
    (hD : closedTetrahedron D ⊆ kleinLift g '' smallBox) :
    (1 / 256) * (volume (kleinClosed D)).toReal ≤ vol4 D ∧
    vol4 D ≤ 16 * (volume (kleinOpen D)).toReal := by
  rcases kleinClosed_props D hD with ⟨hsm, himg, hcl⟩
  have hbox_sub : kleinClosed D ⊆ kleinBox := hsm.trans smallBox_subset_kleinBox
  have hfin : volume (kleinClosed D) ≠ ⊤ :=
    ne_of_lt ((measure_mono hbox_sub).trans_lt volume_kleinBox_lt_top)
  rcases coneVol_kleinLift_sandwich (g := g) hbox_sub hcl.measurableSet with ⟨hlo, hhi⟩
  rw [himg] at hlo hhi
  have hcone_fin : coneVol (closedTetrahedron D) ≠ ⊤ := ne_of_lt (coneVol_lt_top D)
  constructor
  · have h1 := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcone_fin).mpr hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  · have h2 := (ENNReal.toReal_le_toReal hcone_fin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mpr hhi
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ← volume_kleinOpen_eq_kleinClosed D hD] at h2
    exact h2

def gridCenter (N : ℕ) (z : Fin 3 → Fin (2 * N)) : X3 :=
  fun j => ((z j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ)

def closedGridCube (N : ℕ) (z : Fin 3 → Fin (2 * N)) : Set X3 :=
  {k : X3 | ∀ j : Fin 3, |k j - gridCenter N z j| ≤ 1 / (2 * (N : ℝ))}

def openGridCube (N : ℕ) (z : Fin 3 → Fin (2 * N)) : Set X3 :=
  {k : X3 | ∀ j : Fin 3, |k j - gridCenter N z j| < 1 / (2 * (N : ℝ))}

lemma isClosed_closedGridCube (N : ℕ) (z : Fin 3 → Fin (2 * N)) :
    IsClosed (closedGridCube N z) := by
  have heq : closedGridCube N z = ⋂ j : Fin 3,
      {k : X3 | |k j - gridCenter N z j| ≤ 1 / (2 * (N : ℝ))} := by
    ext; simp [closedGridCube]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_le (continuous_abs.comp ((continuous_apply j).sub continuous_const)) continuous_const

lemma isOpen_openGridCube (N : ℕ) (z : Fin 3 → Fin (2 * N)) :
    IsOpen (openGridCube N z) := by
  have heq : openGridCube N z = ⋂ j : Fin 3,
      {k : X3 | |k j - gridCenter N z j| < 1 / (2 * (N : ℝ))} := by
    ext; simp [openGridCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_abs.comp ((continuous_apply j).sub continuous_const)) continuous_const

lemma openGridCube_subset_closedGridCube (N : ℕ) (z : Fin 3 → Fin (2 * N)) :
    openGridCube N z ⊆ closedGridCube N z :=
  fun _ hk j => (hk j).le

lemma gridCenter_mem_closedGridCube {N : ℕ} (hN : 0 < N) (z : Fin 3 → Fin (2 * N)) :
    gridCenter N z ∈ closedGridCube N z := by
  intro j
  simp only [sub_self, abs_zero]
  positivity

lemma disjoint_openGridCube {N : ℕ} (hN : 0 < N) {z1 z2 : Fin 3 → Fin (2 * N)} (hne : z1 ≠ z2) :
    Disjoint (openGridCube N z1) (openGridCube N z2) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Set.disjoint_left]
  intro k hk1 hk2
  have b1 := abs_lt.mp (hk1 j)
  have b2 := abs_lt.mp (hk2 j)
  dsimp only [gridCenter] at b1 b2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hle : (z1 j : ℝ) + 1 ≤ (z2 j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((z1 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
        ((z2 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
      have heq1 : ((z1 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
          ((z1 j : ℝ) + 1 - (N : ℝ)) / (N : ℝ) := by field_simp; ring
      have heq2 : ((z2 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) =
          ((z2 j : ℝ) - (N : ℝ)) / (N : ℝ) := by field_simp; ring
      rw [heq1, heq2]
      gcongr
    linarith
  · have hle : (z2 j : ℝ) + 1 ≤ (z1 j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((z2 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
        ((z1 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
      have heq1 : ((z2 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
          ((z2 j : ℝ) + 1 - (N : ℝ)) / (N : ℝ) := by field_simp; ring
      have heq2 : ((z1 j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) =
          ((z1 j : ℝ) - (N : ℝ)) / (N : ℝ) := by field_simp; ring
      rw [heq1, heq2]
      gcongr
    linarith

lemma volume_closedGridCube {N : ℕ} (hN : 0 < N) (z : Fin 3 → Fin (2 * N)) :
    volume (closedGridCube N z) = ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : closedGridCube N z = Set.pi Set.univ (fun j : Fin 3 =>
      Set.Icc (gridCenter N z j - 1 / (2 * (N : ℝ))) (gridCenter N z j + 1 / (2 * (N : ℝ)))) := by
    ext k
    simp only [closedGridCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_sub_le_iff]
    exact forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [heq, MeasureTheory.volume_pi_pi]
  have hterm : ∀ j : Fin 3,
      volume (Set.Icc (gridCenter N z j - 1 / (2 * (N : ℝ))) (gridCenter N z j + 1 / (2 * (N : ℝ)))) =
      ENNReal.ofReal (1 / (N : ℝ)) := by
    intro j
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma volume_openGridCube {N : ℕ} (hN : 0 < N) (z : Fin 3 → Fin (2 * N)) :
    volume (openGridCube N z) = ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : openGridCube N z = Set.pi Set.univ (fun j : Fin 3 =>
      Set.Ioo (gridCenter N z j - 1 / (2 * (N : ℝ))) (gridCenter N z j + 1 / (2 * (N : ℝ)))) := by
    ext k
    simp only [openGridCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Ioo, abs_sub_lt_iff]
    exact forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [heq, MeasureTheory.volume_pi_pi]
  have hterm : ∀ j : Fin 3,
      volume (Set.Ioo (gridCenter N z j - 1 / (2 * (N : ℝ))) (gridCenter N z j + 1 / (2 * (N : ℝ)))) =
      ENNReal.ofReal (1 / (N : ℝ)) := by
    intro j
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma exists_closedGridCube_of_smallBox {N : ℕ} (hN : 0 < N) {x : X3} (hx : x ∈ smallBox) :
    ∃ z : Fin 3 → Fin (2 * N), x ∈ closedGridCube N z := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx_lo : ∀ j : Fin 3, 0 ≤ (N : ℝ) * (x j + 1) := fun j => by
    have := (abs_le.mp (hx j)).1
    exact mul_nonneg hN_pos.le (by linarith)
  have hx_hi : ∀ j : Fin 3, (N : ℝ) * (x j + 1) < (2 * N : ℕ) := fun j => by
    have := (abs_le.mp (hx j)).2
    push_cast
    nlinarith
  let z : Fin 3 → Fin (2 * N) := fun j =>
    ⟨Nat.floor ((N : ℝ) * (x j + 1)), (Nat.floor_lt (hx_lo j)).mpr (hx_hi j)⟩
  refine ⟨z, fun j => ?_⟩
  have hfl_le : (z j : ℝ) ≤ (N : ℝ) * (x j + 1) := Nat.floor_le (hx_lo j)
  have hlt_fl : (N : ℝ) * (x j + 1) < (z j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  dsimp only [gridCenter]
  have h1 : (z j : ℝ) / (N : ℝ) - 1 ≤ x j := by
    rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]; linarith
  have h2 : x j ≤ ((z j : ℝ) + 1) / (N : ℝ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hN_pos]; linarith
  have heq1 : ((z j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) =
      (z j : ℝ) / (N : ℝ) - 1 := by field_simp; ring
  have heq2 : ((z j : ℝ) - (N : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
      ((z j : ℝ) + 1) / (N : ℝ) - 1 := by field_simp; ring
  constructor <;> linarith

lemma dist_le_of_mem_closedGridCube {N : ℕ} (hN : 0 < N) {z : Fin 3 → Fin (2 * N)}
    {x y : X3} (hx : x ∈ closedGridCube N z) (hy : y ∈ closedGridCube N z) :
    dist x y ≤ 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have htri : |x j - y j| ≤ |x j - gridCenter N z j| + |gridCenter N z j - y j| := by
    simpa using abs_sub_le (x j) (gridCenter N z j) (y j)
  rw [abs_sub_comm (gridCenter N z j) (y j)] at htri
  have h1 := hx j
  have h2 := hy j
  have hhalf : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by field_simp; ring
  linarith

def innerShrink (O : Set X3) (n : ℕ) : Set X3 :=
  {x : X3 | Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ O}

lemma isClosed_innerShrink (O : Set X3) (n : ℕ) : IsClosed (innerShrink O n) := by
  rw [← isOpen_compl_iff]
  have heq : (innerShrink O n)ᶜ = ⋃ y ∈ Oᶜ, Metric.ball y (1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_compl_iff, innerShrink, Set.mem_ofPred_eq, Set.not_subset,
      Metric.mem_ball, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, hy_in, hy_out⟩ => ⟨y, hy_out, by rwa [dist_comm]⟩,
      fun ⟨y, hy_out, hy_in⟩ => ⟨y, by rwa [dist_comm], hy_out⟩⟩
  rw [heq]
  exact isOpen_biUnion fun y _ => Metric.isOpen_ball

lemma monotone_innerShrink (O : Set X3) : Monotone (innerShrink O) := by
  intro m n hmn x hx y hy
  apply hx
  rw [Metric.mem_ball] at hy ⊢
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    gcongr
  exact lt_of_lt_of_le hy hle

lemma iUnion_innerShrink {O : Set X3} (hO : IsOpen O) :
    (⋃ n : ℕ, innerShrink O n) = O := by
  ext x
  simp only [Set.mem_iUnion, innerShrink, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact hn (Metric.mem_ball_self (by positivity))
  · intro hx
    rcases Metric.isOpen_iff.mp hO x hx with ⟨δ, hδ, hball⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, fun y hy => hball (Metric.ball_subset_ball hn.le hy)⟩

def outerExpand (P : Set X3) (n : ℕ) : Set X3 :=
  kleinBox ∩ ⋃ y ∈ P, Metric.ball y (1 / ((n : ℝ) + 1))

lemma measurableSet_outerExpand (P : Set X3) (n : ℕ) : MeasurableSet (outerExpand P n) :=
  isClosed_kleinBox.measurableSet.inter (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet

lemma antitone_outerExpand (P : Set X3) : Antitone (outerExpand P) := by
  intro m n hmn x ⟨hx_box, hx_un⟩
  refine ⟨hx_box, ?_⟩
  rcases Set.mem_iUnion₂.mp hx_un with ⟨y, hyP, hxy⟩
  refine Set.mem_iUnion₂.mpr ⟨y, hyP, ?_⟩
  rw [Metric.mem_ball] at hxy ⊢
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
  exact lt_of_lt_of_le hxy hle

lemma iInter_outerExpand {P : Set X3} (hP_cl : IsClosed P) (hP_sub : P ⊆ kleinBox) :
    (⋂ n : ℕ, outerExpand P n) = P := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hP_cl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hxn := (Set.mem_iInter.mp hx n).2
    rcases Set.mem_iUnion₂.mp hxn with ⟨y, hyP, hxy⟩
    exact ⟨y, hyP, lt_trans (Metric.mem_ball.mp hxy) hn⟩
  · intro x hx
    refine Set.mem_iInter.mpr fun n => ⟨hP_sub hx, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩

lemma subdiv_multiset_into_small_klein_pieces {g : Geometry}
    (M : Multiset (Tetrahedron g)) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 200) :
    ∃ (n : ℕ) (f : Fin n → Tetrahedron g) (M' : Multiset (Tetrahedron g)),
      MultisetRefines M M' ∧
      Multiset.Rel Congruent M' (∑ i : Fin n, {f i}) ∧
      (∀ i : Fin n, closedTetrahedron (f i) ⊆
        kleinLift g '' {k : X3 | ∀ j : Fin 3, |k j| ≤ η}) := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨0, fun i => Fin.elim0 i, 0, .zero, .zero, fun i => Fin.elim0 i⟩
  | cons T M_rest ih =>
    rcases subdiv_into_small_klein_pieces T hη0 hη1 with ⟨U, S_T, hU_reg, hU_cong, hS_small⟩
    rcases ih with ⟨n2, f2, M2', hM2_ref, hM2_rel, hf2_small⟩
    let e := finSumFinEquiv (m := U.count) (n := n2)
    let f : Fin (U.count + n2) → Tetrahedron g := fun k =>
      match e.symm k with
      | Sum.inl i => S_T i
      | Sum.inr j => f2 j
    have hsum_eq : (∑ k : Fin (U.count + n2), ({f k} : Multiset (Tetrahedron g))) =
        (∑ i : Fin U.count, {S_T i}) + ∑ j : Fin n2, {f2 j} := by
      calc
        (∑ k : Fin (U.count + n2), ({f k} : Multiset (Tetrahedron g)))
          = ∑ s : Fin U.count ⊕ Fin n2,
              ({match s with | Sum.inl i => S_T i | Sum.inr j => f2 j} : Multiset (Tetrahedron g)) :=
            Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = (∑ i : Fin U.count, {S_T i}) + ∑ j : Fin n2, {f2 j} :=
            Fintype.sum_sum_type _
    refine ⟨U.count + n2, f, piecesMultiset U + M2', .cons ⟨U, hU_reg, rfl⟩ hM2_ref, ?_, ?_⟩
    · rw [hsum_eq]
      exact Multiset.Rel.add
        (multiset_rel_sum_singleton Finset.univ U.piece S_T fun i _ => hU_cong i)
        hM2_rel
    · intro k
      dsimp only [f]
      cases e.symm k with
      | inl i => exact hS_small i
      | inr j => exact hf2_small j

def c0 : ℝ := 1 / 10 ^ 14

lemma c0_pos : 0 < c0 := by unfold c0; norm_num

lemma c0_lt_one : c0 < 1 := by unfold c0; norm_num

lemma embed_by_volume_const {g : Geometry} (τ : Tetrahedron g) (S : Multiset (Tetrahedron g))
    (hvol : vol4 τ < c0 * vol4Multiset S) :
    ∃ A S_rem : Multiset (Tetrahedron g),
      MultisetRefines S (A + S_rem) ∧ MultisetEquiv {τ} A := by
  classical
  have hvolS_pos : 0 < vol4Multiset S := by
    have := vol4_pos τ
    have hc := c0_pos
    nlinarith
  have hη0 : (0 : ℝ) < 1 / 200 := by norm_num
  rcases subdiv_multiset_into_small_klein_pieces {τ} hη0 le_rfl with
    ⟨A_cnt, t, τ_ref, hτ_ref, hτ_rel, ht_small⟩
  rcases subdiv_multiset_into_small_klein_pieces S hη0 le_rfl with
    ⟨B_cnt, s, S1, hS_ref, hS1_rel, hs_small⟩
  have hτ_equiv_t : MultisetEquiv {τ} (∑ a : Fin A_cnt, {t a}) :=
    (MultisetEquiv.of_refines hτ_ref).trans (MultisetEquiv.of_rel hτ_rel)
  have ht_vol_sum : ∑ a : Fin A_cnt, vol4 (t a) = vol4 τ := by
    have h := vol4Multiset_equiv hτ_equiv_t
    simpa [vol4Multiset_finset_sum] using h.symm
  have hs_vol_sum : ∑ b : Fin B_cnt, vol4 (s b) = vol4Multiset S := by
    have h1 := vol4Multiset_refines hS_ref
    have h2 := vol4Multiset_rel hS1_rel
    rw [vol4Multiset_finset_sum] at h2
    simp only [vol4Multiset_singleton] at h2
    linarith
  -- Klein sets P a and O b in X3
  let P : Fin A_cnt → Set X3 := fun a => kleinClosed (t a)
  let O : Fin B_cnt → Set X3 := fun b => kleinOpen (s b)
  have hP_sm : ∀ a, P a ⊆ smallBox := fun a => (kleinClosed_props (t a) (ht_small a)).1
  have hP_img : ∀ a, kleinLift g '' P a = closedTetrahedron (t a) :=
    fun a => (kleinClosed_props (t a) (ht_small a)).2.1
  have hP_cl : ∀ a, IsClosed (P a) := fun a => (kleinClosed_props (t a) (ht_small a)).2.2
  have hO_sm : ∀ b, O b ⊆ smallBox := fun b =>
    ((kleinOpen_props (s b) (hs_small b)).1).trans (kleinClosed_props (s b) (hs_small b)).1
  have hO_img : ∀ b, kleinLift g '' O b = openTetrahedron (s b) :=
    fun b => (kleinOpen_props (s b) (hs_small b)).2.1
  have hO_op : ∀ b, IsOpen (O b) := fun b => (kleinOpen_props (s b) (hs_small b)).2.2
  have hP_sum_le : ∑ a : Fin A_cnt, (volume (P a)).toReal ≤ 256 * vol4 τ := by
    calc
      ∑ a : Fin A_cnt, (volume (P a)).toReal
        ≤ ∑ a : Fin A_cnt, 256 * vol4 (t a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h := (vol4_klein_sandwich_real (t a) (ht_small a)).1
          linarith
      _ = 256 * vol4 τ := by rw [← Finset.mul_sum, ht_vol_sum]
  have hO_sum_ge : (1 / 16) * vol4Multiset S ≤ ∑ b : Fin B_cnt, (volume (O b)).toReal := by
    have h : vol4Multiset S ≤ 16 * ∑ b : Fin B_cnt, (volume (O b)).toReal := by
      rw [← hs_vol_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => (vol4_klein_sandwich_real (s b) (hs_small b)).2
    linarith
  -- Continuity of measure from below on innerShrink (O b) and from above on outerExpand (P a)
  have h_tend_in : Filter.Tendsto
      (fun n : ℕ => ∑ b : Fin B_cnt, (volume (innerShrink (O b) n)).toReal)
      Filter.atTop (nhds (∑ b : Fin B_cnt, (volume (O b)).toReal)) := by
    refine tendsto_finsetSum Finset.univ fun b _ => ?_
    have hmeas_tend : Filter.Tendsto (fun n : ℕ => volume (innerShrink (O b) n))
        Filter.atTop (nhds (volume (O b))) := by
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop
        (μ := (volume : Measure X3)) (monotone_innerShrink (O b))
      rwa [iUnion_innerShrink (hO_op b)] at ht
    have hOb_fin : volume (O b) ≠ ⊤ :=
      ne_of_lt ((measure_mono ((hO_sm b).trans smallBox_subset_kleinBox)).trans_lt volume_kleinBox_lt_top)
    exact (ENNReal.tendsto_toReal hOb_fin).comp hmeas_tend
  have h_tend_out : Filter.Tendsto
      (fun n : ℕ => ∑ a : Fin A_cnt, (volume (outerExpand (P a) n)).toReal)
      Filter.atTop (nhds (∑ a : Fin A_cnt, (volume (P a)).toReal)) := by
    refine tendsto_finsetSum Finset.univ fun a _ => ?_
    have hPa_box : P a ⊆ kleinBox := (hP_sm a).trans smallBox_subset_kleinBox
    have h0_fin : ∃ n : ℕ, volume (outerExpand (P a) n) ≠ ⊤ :=
      ⟨0, ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt volume_kleinBox_lt_top)⟩
    have hmeas_tend : Filter.Tendsto (fun n : ℕ => volume (outerExpand (P a) n))
        Filter.atTop (nhds (volume (P a))) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (μ := (volume : Measure X3))
        (fun n => (measurableSet_outerExpand (P a) n).nullMeasurableSet)
        (antitone_outerExpand (P a)) h0_fin
      rwa [iInter_outerExpand (hP_cl a) hPa_box] at ht
    have hPa_fin : volume (P a) ≠ ⊤ :=
      ne_of_lt ((measure_mono hPa_box).trans_lt volume_kleinBox_lt_top)
    exact (ENNReal.tendsto_toReal hPa_fin).comp hmeas_tend
  -- Pick n1, n2 so inner approximation >= (1/2) * sum O_b and outer <= sum P_a + eps_gap
  have hO_pos : 0 < ∑ b : Fin B_cnt, (volume (O b)).toReal := by linarith
  rcases Metric.tendsto_atTop.mp h_tend_in
      ((1 / 2) * ∑ b : Fin B_cnt, (volume (O b)).toReal) (by positivity) with ⟨n1, hn1⟩
  let ε_gap : ℝ := (1 / (64 * (640 : ℝ) ^ 3)) * vol4Multiset S
  have hε_gap_pos : 0 < ε_gap := by dsimp [ε_gap]; positivity
  rcases Metric.tendsto_atTop.mp h_tend_out ε_gap hε_gap_pos with ⟨n2, hn2⟩
  let M : ℕ := max 200 (2 * max n1 n2 + 4)
  have hM_ge200 : 200 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  have hM_real_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let N' : ℕ := 640 * M
  have hN'_pos : 0 < N' := by dsimp [N']; omega
  have hN'_real_pos : 0 < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
  -- Define Z_in and Z_out
  let Z_in : Fin B_cnt → Finset (Fin 3 → Fin (2 * M)) := fun b =>
    Finset.univ.filter fun z => closedGridCube M z ⊆ O b
  let Z_out : Fin A_cnt → Finset (Fin 3 → Fin (2 * N')) := fun a =>
    Finset.univ.filter fun w => (closedGridCube N' w ∩ P a).Nonempty
  -- Lower bound on sum_b (Z_in b).card
  have h_in_card : (1 / 32) * vol4Multiset S * (M : ℝ) ^ 3 ≤
      ∑ b : Fin B_cnt, ((Z_in b).card : ℝ) := by
    have hM_gt_n1 : 1 / (M : ℝ) < 1 / ((n1 : ℝ) + 1) := by
      have h1 : (n1 : ℝ) + 1 < (M : ℝ) := by
        have : n1 + 1 < M := by dsimp [M]; omega
        exact_mod_cast this
      exact one_div_lt_one_div_of_lt (by positivity) h1
    have hsub_in : ∀ b : Fin B_cnt,
        innerShrink (O b) n1 ⊆ ⋃ z ∈ Z_in b, closedGridCube M z := by
      intro b x hx
      have hx_Ob : x ∈ O b := hx (Metric.mem_ball_self (by positivity))
      rcases exists_closedGridCube_of_smallBox hM_pos (hO_sm b hx_Ob) with ⟨z, hxz⟩
      have hz_in : z ∈ Z_in b := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun y hyz => hx ?_⟩
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (dist_le_of_mem_closedGridCube hM_pos hyz hxz) hM_gt_n1
      exact Set.mem_iUnion₂.mpr ⟨z, hz_in, hxz⟩
    have hvol_in : ∀ b : Fin B_cnt,
        (volume (innerShrink (O b) n1)).toReal ≤ ((Z_in b).card : ℝ) * (1 / (M : ℝ)) ^ 3 := by
      intro b
      have h1 : volume (innerShrink (O b) n1) ≤ ∑ z ∈ Z_in b, volume (closedGridCube M z) :=
        (measure_mono (hsub_in b)).trans (measure_biUnion_finset_le (Z_in b) (closedGridCube M))
      simp_rw [volume_closedGridCube hM_pos] at h1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hrhs_fin : ↑(Z_in b).card * ENNReal.ofReal ((1 / (M : ℝ)) ^ 3) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have htr := (ENNReal.toReal_le_toReal
        (ne_of_lt ((lt_of_le_of_lt h1 (lt_top_iff_ne_top.mpr hrhs_fin)))) hrhs_fin).mpr h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at htr
    have hsum_in_le : ∑ b : Fin B_cnt, (volume (innerShrink (O b) n1)).toReal ≤
        (∑ b : Fin B_cnt, ((Z_in b).card : ℝ)) * (1 / (M : ℝ)) ^ 3 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ => hvol_in b
    have hn1_close := hn1 n1 le_rfl
    rw [Real.dist_eq, abs_lt] at hn1_close
    have h_ge_half : (1 / 32) * vol4Multiset S ≤
        ∑ b : Fin B_cnt, (volume (innerShrink (O b) n1)).toReal := by linarith
    have h_ge_prod : (1 / 32) * vol4Multiset S ≤
        (∑ b : Fin B_cnt, ((Z_in b).card : ℝ)) * (1 / (M : ℝ)) ^ 3 :=
      h_ge_half.trans hsum_in_le
    have hM3_pos : 0 < (M : ℝ) ^ 3 := pow_pos hM_real_pos 3
    have hmul := mul_le_mul_of_nonneg_right h_ge_prod hM3_pos.le
    have hcancel : (1 / (M : ℝ)) ^ 3 * (M : ℝ) ^ 3 = 1 := by field_simp
    rw [mul_assoc (∑ b : Fin B_cnt, ((Z_in b).card : ℝ)), hcancel, mul_one] at hmul
    exact hmul
  -- Upper bound on sum_a (Z_out a).card
  have h_out_card : ∑ a : Fin A_cnt, ((Z_out a).card : ℝ) ≤
      (256 * vol4 τ + ε_gap) * (640 : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
    have hN'_gt_n2 : 1 / (N' : ℝ) < 1 / ((n2 : ℝ) + 1) := by
      have h1 : (n2 : ℝ) + 1 < (N' : ℝ) := by
        have : n2 + 1 < N' := by dsimp [N', M]; omega
        exact_mod_cast this
      exact one_div_lt_one_div_of_lt (by positivity) h1
    have hsub_out : ∀ a : Fin A_cnt,
        (⋃ w ∈ Z_out a, openGridCube N' w) ⊆ outerExpand (P a) n2 := by
      intro a x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨w, hw_out, hxw_op⟩
      have hxw : x ∈ closedGridCube N' w := openGridCube_subset_closedGridCube N' w hxw_op
      rcases (Finset.mem_filter.mp hw_out).2 with ⟨y, hyw, hyP⟩
      have hdist_xy : dist x y ≤ 1 / (N' : ℝ) := dist_le_of_mem_closedGridCube hN'_pos hxw hyw
      have hx_box : x ∈ kleinBox := by
        intro j
        have hyj : |y j| ≤ 1 / 200 := hP_sm a hyP j
        have hxy_j : |x j - y j| ≤ 1 / (N' : ℝ) := by
          have := (pi_norm_le_iff_of_nonneg (by positivity)).mp (dist_eq_norm x y ▸ hdist_xy) j
          simpa [Real.norm_eq_abs] using this
        have hN'_200 : 1 / (N' : ℝ) ≤ 1 / 200 := by
          have : (200 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (by dsimp [N']; omega : 200 ≤ N')
          exact one_div_le_one_div_of_le (by norm_num) this
        have htri : |x j| ≤ |x j - y j| + |y j| := by simpa using abs_add_le (x j - y j) (y j)
        linarith
      refine ⟨hx_box, Set.mem_iUnion₂.mpr ⟨y, hyP, ?_⟩⟩
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hdist_xy hN'_gt_n2
    have hvol_out : ∀ a : Fin A_cnt,
        ((Z_out a).card : ℝ) * (1 / (N' : ℝ)) ^ 3 ≤ (volume (outerExpand (P a) n2)).toReal := by
      intro a
      have hdisj_op : Set.Pairwise (↑(Z_out a) : Set (Fin 3 → Fin (2 * N')))
          (fun w1 w2 => Disjoint (openGridCube N' w1) (openGridCube N' w2)) :=
        fun _ _ _ _ hne => disjoint_openGridCube hN'_pos hne
      have h1 : ∑ w ∈ Z_out a, volume (openGridCube N' w) ≤ volume (outerExpand (P a) n2) := by
        rw [← measure_biUnion_finset hdisj_op fun w _ => (isOpen_openGridCube N' w).measurableSet]
        exact measure_mono (hsub_out a)
      simp_rw [volume_openGridCube hN'_pos] at h1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hrhs_fin : volume (outerExpand (P a) n2) ≠ ⊤ :=
        ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt volume_kleinBox_lt_top)
      have hlhs_fin : ↑(Z_out a).card * ENNReal.ofReal ((1 / (N' : ℝ)) ^ 3) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have htr := (ENNReal.toReal_le_toReal hlhs_fin hrhs_fin).mpr h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at htr
    have hsum_out_le : (∑ a : Fin A_cnt, ((Z_out a).card : ℝ)) * (1 / (N' : ℝ)) ^ 3 ≤
        ∑ a : Fin A_cnt, (volume (outerExpand (P a) n2)).toReal := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => hvol_out a
    have hn2_close := hn2 n2 le_rfl
    rw [Real.dist_eq, abs_lt] at hn2_close
    have h_le_bound : (∑ a : Fin A_cnt, ((Z_out a).card : ℝ)) * (1 / (N' : ℝ)) ^ 3 ≤
        256 * vol4 τ + ε_gap := by linarith
    have hN'3_pos : 0 < (N' : ℝ) ^ 3 := pow_pos hN'_real_pos 3
    have hmul := mul_le_mul_of_nonneg_right h_le_bound hN'3_pos.le
    have hcancel : (1 / (N' : ℝ)) ^ 3 * (N' : ℝ) ^ 3 = 1 := by field_simp
    rw [mul_assoc (∑ a : Fin A_cnt, ((Z_out a).card : ℝ)), hcancel, mul_one] at hmul
    have hN'_eq : (N' : ℝ) ^ 3 = (640 : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
      dsimp [N']; push_cast; ring
    calc
      ∑ a : Fin A_cnt, ((Z_out a).card : ℝ)
        ≤ (256 * vol4 τ + ε_gap) * (N' : ℝ) ^ 3 := hmul
      _ = (256 * vol4 τ + ε_gap) * (640 : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
        rw [hN'_eq, mul_assoc]
  -- Deduce cardinality inequality OutType <= InType
  let OutType := Σ a : Fin A_cnt, Z_out a
  let InType := Σ b : Fin B_cnt, Z_in b
  have hcard_le : Fintype.card OutType ≤ Fintype.card InType := by
    have hlt_real : (∑ a : Fin A_cnt, ((Z_out a).card : ℝ)) <
        ∑ b : Fin B_cnt, ((Z_in b).card : ℝ) := by
      have hcoef : (256 * vol4 τ + ε_gap) * (640 : ℝ) ^ 3 < (1 / 32) * vol4Multiset S := by
        dsimp [ε_gap, c0] at hvol ⊢
        nlinarith [hvolS_pos]
      have hM3_pos : 0 < (M : ℝ) ^ 3 := pow_pos hM_real_pos 3
      calc
        ∑ a : Fin A_cnt, ((Z_out a).card : ℝ)
          ≤ (256 * vol4 τ + ε_gap) * (640 : ℝ) ^ 3 * (M : ℝ) ^ 3 := h_out_card
        _ < (1 / 32) * vol4Multiset S * (M : ℝ) ^ 3 := mul_lt_mul_of_pos_right hcoef hM3_pos
        _ ≤ ∑ b : Fin B_cnt, ((Z_in b).card : ℝ) := h_in_card
    have hlt_nat : (∑ a : Fin A_cnt, (Z_out a).card) < ∑ b : Fin B_cnt, (Z_in b).card := by
      exact_mod_cast hlt_real
    have hc_out : Fintype.card OutType = ∑ a : Fin A_cnt, (Z_out a).card := by
      simp [OutType]
    have hc_in : Fintype.card InType = ∑ b : Fin B_cnt, (Z_in b).card := by
      simp [InType]
    omega
  -- Construct shifted prototypes D (for OutType) and E (for InType) at common radius r = 1/(10*M)
  let r : ℝ := 1 / (10 * (M : ℝ))
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 64 := by
    dsimp [r]
    have hM200 : (200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge200
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hw_center_le : ∀ p : OutType, ∀ j : Fin 3, |gridCenter N' p.2.1 j| ≤ 1 / 16 := by
    rintro ⟨a, ⟨w, hw⟩⟩ j
    rcases (Finset.mem_filter.mp hw).2 with ⟨y, hyw, hyP⟩
    have hyj : |y j| ≤ 1 / 200 := hP_sm a hyP j
    have hdiff : |y j - gridCenter N' w j| ≤ 1 / (2 * (N' : ℝ)) := hyw j
    have hN'_le : 1 / (2 * (N' : ℝ)) ≤ 1 / 200 := by
      have : (200 : ℝ) ≤ 2 * (N' : ℝ) := by
        have : 200 ≤ 2 * N' := by dsimp [N']; omega
        exact_mod_cast this
      exact one_div_le_one_div_of_le (by norm_num) this
    have htri : |gridCenter N' w j| ≤ |gridCenter N' w j - y j| + |y j| := by
      simpa using abs_add_le (gridCenter N' w j - y j) (y j)
    rw [abs_sub_comm] at htri
    linarith
  have hz_center_le : ∀ q : InType, ∀ j : Fin 3, |gridCenter M q.2.1 j| ≤ 1 / 16 := by
    rintro ⟨b, ⟨z, hz⟩⟩ j
    have hc_in_Ob : gridCenter M z ∈ O b :=
      (Finset.mem_filter.mp hz).2 (gridCenter_mem_closedGridCube hM_pos z)
    exact (hO_sm b hc_in_Ob j).trans (by norm_num)
  let D : OutType → Tetrahedron g := fun p =>
    shiftedProto g (gridCenter N' p.2.1) (hw_center_le p) r hr0 hr1
  let E : InType → Tetrahedron g := fun q =>
    shiftedProto g (gridCenter M q.2.1) (hz_center_le q) r hr0 hr1
  have hDE_cong : ∀ (p : OutType) (q : InType), Congruent (D p) (E q) := fun p q =>
    Congruent.trans
      (Congruent.symm (congruent_protoTetra_shiftedProto g _ (hw_center_le p) r hr0 hr1))
      (congruent_protoTetra_shiftedProto g _ (hz_center_le q) r hr0 hr1)
  -- Covering property: each t a is covered by {D <a, w> : w in Z_out a}
  have ht_cov : ∀ a : Fin A_cnt,
      closedTetrahedron (t a) ⊆ ⋃ w : Z_out a, closedTetrahedron (D ⟨a, w⟩) := by
    intro a x hx
    rw [← hP_img a] at hx
    rcases hx with ⟨y, hyP, rfl⟩
    rcases exists_closedGridCube_of_smallBox hN'_pos (hP_sm a hyP) with ⟨w, hyw⟩
    have hw_mem : w ∈ Z_out a := Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨y, hyw, hyP⟩⟩
    refine Set.mem_iUnion.mpr ⟨⟨w, hw_mem⟩, ?_⟩
    apply openTetrahedron_subset_closedTetrahedron
    apply shiftedProto_inner_cube g (gridCenter N' w) (hw_center_le ⟨a, ⟨w, hw_mem⟩⟩) r hr0 hr1
    refine ⟨y, fun j => (hyw j).trans ?_, rfl⟩
    have hr_div : r / 32 = 1 / (320 * (M : ℝ)) := by dsimp [r]; ring
    rw [hr_div]
    dsimp [N']
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- Packing property inside each s b: E <b, z> is inside openTetrahedron (s b) and pairwise disjoint
  have hE_in_open_cube : ∀ q : InType,
      closedTetrahedron (E q) ⊆ kleinLift g '' openGridCube M q.2.1 := by
    intro q x hx
    rcases shiftedProto_outer_cube g (gridCenter M q.2.1) (hz_center_le q) r hr0 hr1 hx with
      ⟨k, hk, rfl⟩
    refine ⟨k, fun j => lt_of_le_of_lt (hk j) ?_, rfl⟩
    dsimp [r]
    have hpos_M : (0 : ℝ) < M := hM_real_pos
    rw [show 4 * (1 / (10 * (M : ℝ))) = 4 / (10 * (M : ℝ)) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hE_sub_s : ∀ (b : Fin B_cnt) (z : Z_in b),
      closedTetrahedron (E ⟨b, z⟩) ⊆ closedTetrahedron (s b) := by
    intro b z
    have hc_sub_O : openGridCube M z.1 ⊆ O b :=
      (openGridCube_subset_closedGridCube M z.1).trans (Finset.mem_filter.mp z.2).2
    exact (hE_in_open_cube ⟨b, z⟩).trans
      ((Set.image_mono hc_sub_O).trans ((hO_img b).subset.trans (openTetrahedron_subset_closedTetrahedron (s b))))
  have hE_disj : ∀ b : Fin B_cnt,
      Pairwise (fun z1 z2 : Z_in b =>
        Disjoint (openTetrahedron (E ⟨b, z1⟩)) (openTetrahedron (E ⟨b, z2⟩))) := by
    intro b z1 z2 hne
    have hz_ne : z1.1 ≠ z2.1 := fun h => hne (Subtype.ext h)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hE_in_open_cube ⟨b, z1⟩ (openTetrahedron_subset_closedTetrahedron _ hx1) with ⟨k1, hk1, rfl⟩
    rcases hE_in_open_cube ⟨b, z2⟩ (openTetrahedron_subset_closedTetrahedron _ hx2) with ⟨k2, hk2, heq⟩
    have hk1_box : k1 ∈ kleinBox := smallBox_subset_kleinBox
      (hO_sm b ((Finset.mem_filter.mp z1.2).2 (openGridCube_subset_closedGridCube M z1.1 hk1)))
    have hk2_box : k2 ∈ kleinBox := smallBox_subset_kleinBox
      (hO_sm b ((Finset.mem_filter.mp z2.2).2 (openGridCube_subset_closedGridCube M z2.1 hk2)))
    have hk_eq : k1 = k2 := by
      have := congrArg klein heq
      rw [klein_kleinLift hk2_box, klein_kleinLift hk1_box] at this
      exact this.symm
    subst hk_eq
    exact Set.disjoint_left.mp (disjoint_openGridCube hM_pos hz_ne) hk1 hk2
  -- Subdivide each t a by its covering family {D <a, w> : w in Z_out a}
  let e_out : ∀ a : Fin A_cnt, Fin (Fintype.card (Z_out a)) ≃ Z_out a :=
    fun a => (Fintype.equivFin (Z_out a)).symm
  have ht_cov_fin : ∀ a : Fin A_cnt,
      closedTetrahedron (t a) ⊆ ⋃ m : Fin (Fintype.card (Z_out a)), closedTetrahedron (D ⟨a, e_out a m⟩) := by
    intro a x hx
    rcases Set.mem_iUnion.mp (ht_cov a hx) with ⟨w, hxw⟩
    exact Set.mem_iUnion.mpr ⟨(e_out a).symm w, by simpa using hxw⟩
  let M_cov : ∀ a : Fin A_cnt, Fin (Fintype.card (Z_out a)) → Multiset (Tetrahedron g) :=
    fun a => Classical.choose (subdiv_by_cover (Fintype.card (Z_out a)) (fun m => D ⟨a, e_out a m⟩) (t a) (ht_cov_fin a))
  have hM_cov_sub : ∀ a : Fin A_cnt, IsSubdiv (t a) (∑ m, M_cov a m) :=
    fun a => (Classical.choose_spec (subdiv_by_cover (Fintype.card (Z_out a)) (fun m => D ⟨a, e_out a m⟩) (t a) (ht_cov_fin a))).1
  have hM_cov_inc : ∀ (a : Fin A_cnt) (m : Fin (Fintype.card (Z_out a))) (X : Tetrahedron g),
      X ∈ M_cov a m → closedTetrahedron X ⊆ closedTetrahedron (D ⟨a, e_out a m⟩) :=
    fun a => (Classical.choose_spec (subdiv_by_cover (Fintype.card (Z_out a)) (fun m => D ⟨a, e_out a m⟩) (t a) (ht_cov_fin a))).2
  let A_cell : OutType → Multiset (Tetrahedron g) :=
    fun p => M_cov p.1 ((e_out p.1).symm p.2)
  have hA_cell_row : ∀ a : Fin A_cnt, (∑ w : Z_out a, A_cell ⟨a, w⟩) = ∑ m, M_cov a m :=
    fun a => Fintype.sum_equiv (e_out a).symm _ _ fun _ => rfl
  have hA_cell_ext : ∀ p : OutType,
      ∃ A' R_D : Multiset (Tetrahedron g),
        MultisetRefines (A_cell p) A' ∧ IsSubdiv (D p) (A' + R_D) := by
    rintro ⟨a, w⟩
    rcases hM_cov_sub a with ⟨W_a, _, hWa_mult⟩
    have hle : A_cell ⟨a, w⟩ ≤ piecesMultiset W_a := by
      rw [hWa_mult, ← hA_cell_row a]
      have hsplit := (Finset.add_sum_erase Finset.univ (fun w' : Z_out a => A_cell ⟨a, w'⟩) (Finset.mem_univ w)).symm
      rw [hsplit]
      exact Multiset.le_add_right _ _
    exact extend_submultiset_of_polyhedron W_a hle (D ⟨a, w⟩) fun X hX => by
      have := hM_cov_inc a ((e_out a).symm w) X hX
      simpa using this
  let A'_cell : OutType → Multiset (Tetrahedron g) := fun p => Classical.choose (hA_cell_ext p)
  let R_D : OutType → Multiset (Tetrahedron g) :=
    fun p => Classical.choose (Classical.choose_spec (hA_cell_ext p))
  have hA'_ref : ∀ p : OutType, MultisetRefines (A_cell p) (A'_cell p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (hA_cell_ext p))).1
  have hD_sub : ∀ p : OutType, IsSubdiv (D p) (A'_cell p + R_D p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (hA_cell_ext p))).2
  -- Injectively map OutType into InType and transport subdivisions from D p to E (emb p)
  let emb : OutType → InType := fun p =>
    (Fintype.equivFin InType).symm (Fin.castLE hcard_le (Fintype.equivFin OutType p))
  have hemb_inj : Function.Injective emb :=
    (Fintype.equivFin InType).symm.injective.comp
      ((Fin.castLE_injective hcard_le).comp (Fintype.equivFin OutType).injective)
  have htrans_DE : ∀ p : OutType,
      ∃ B_p R_Ep : Multiset (Tetrahedron g),
        IsSubdiv (E (emb p)) (B_p + R_Ep) ∧
        Multiset.Rel (Congruent (g := g)) (A'_cell p) B_p := by
    intro p
    rcases IsSubdiv.transport (hDE_cong p (emb p)) (hD_sub p) with ⟨N_p, hN_sub, hN_rel⟩
    rcases multiset_rel_split_add hN_rel with ⟨B_p, R_Ep, rfl, hAB, _⟩
    exact ⟨B_p, R_Ep, hN_sub, hAB⟩
  let B_cell : OutType → Multiset (Tetrahedron g) := fun p => Classical.choose (htrans_DE p)
  let R_E : OutType → Multiset (Tetrahedron g) :=
    fun p => Classical.choose (Classical.choose_spec (htrans_DE p))
  have hE_emb_sub : ∀ p : OutType, IsSubdiv (E (emb p)) (B_cell p + R_E p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (htrans_DE p))).1
  have hAB_rel : ∀ p : OutType, Multiset.Rel (Congruent (g := g)) (A'_cell p) (B_cell p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (htrans_DE p))).2
  let Kept_E : InType → Multiset (Tetrahedron g) := fun q =>
    if h : ∃ p : OutType, emb p = q then B_cell (Classical.choose h) else 0
  let Rem_E : InType → Multiset (Tetrahedron g) := fun q =>
    if h : ∃ p : OutType, emb p = q then R_E (Classical.choose h) else {E q}
  have hEq_sub_KR : ∀ q : InType, IsSubdiv (E q) (Kept_E q + Rem_E q) := by
    intro q
    by_cases h : ∃ p : OutType, emb p = q
    · let p0 : OutType := Classical.choose h
      have hp : emb p0 = q := Classical.choose_spec h
      dsimp only [Kept_E, Rem_E]
      rw [dif_pos h, dif_pos h]
      change IsSubdiv (E q) (B_cell p0 + R_E p0)
      rw [← hp]
      exact hE_emb_sub p0
    · dsimp only [Kept_E, Rem_E]
      rw [dif_neg h, dif_neg h, zero_add]
      exact IsSubdiv.refl (E q)
  have hKept_sum : (∑ q : InType, Kept_E q) = ∑ p : OutType, B_cell p := by
    have hsub_img : (∑ q : InType, Kept_E q) = ∑ q ∈ Finset.univ.image emb, Kept_E q := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro q _ hnot
      have hne : ¬ ∃ p : OutType, emb p = q := by
        rintro ⟨p, rfl⟩
        exact hnot (Finset.mem_image_of_mem emb (Finset.mem_univ p))
      dsimp only [Kept_E]
      rw [dif_neg hne]
    rw [hsub_img, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hex : ∃ p' : OutType, emb p' = emb p := ⟨p, rfl⟩
    dsimp only [Kept_E]
    rw [dif_pos hex]
    congr 1
    exact hemb_inj (Classical.choose_spec hex)
  -- Extend packed family {E <b, z> : z in Z_in b} inside each s b and take common refinement on E q
  let e_in : ∀ b : Fin B_cnt, Fin (Fintype.card (Z_in b)) ≃ Z_in b :=
    fun b => (Fintype.equivFin (Z_in b)).symm
  have hs_pack : ∀ b : Fin B_cnt,
      ∃ (E'_b : Fin (Fintype.card (Z_in b)) → Multiset (Tetrahedron g)) (R_b : Multiset (Tetrahedron g)),
        (∀ m, IsSubdiv (E ⟨b, e_in b m⟩) (E'_b m)) ∧
        IsSubdiv (s b) ((∑ m, E'_b m) + R_b) :=
    fun b => extend_disjoint_subtetrahedra (s b) (Fintype.card (Z_in b))
      (fun m => E ⟨b, e_in b m⟩) (fun m => hE_sub_s b (e_in b m))
      (fun m1 m2 hne => hE_disj b (fun h => hne ((e_in b).injective h)))
  let E'_in : ∀ b : Fin B_cnt, Fin (Fintype.card (Z_in b)) → Multiset (Tetrahedron g) :=
    fun b => Classical.choose (hs_pack b)
  let R_s : Fin B_cnt → Multiset (Tetrahedron g) :=
    fun b => Classical.choose (Classical.choose_spec (hs_pack b))
  have hE'_in_sub : ∀ (b : Fin B_cnt) (m : Fin (Fintype.card (Z_in b))),
      IsSubdiv (E ⟨b, e_in b m⟩) (E'_in b m) :=
    fun b => (Classical.choose_spec (Classical.choose_spec (hs_pack b))).1
  have hs_sub : ∀ b : Fin B_cnt, IsSubdiv (s b) ((∑ m, E'_in b m) + R_s b) :=
    fun b => (Classical.choose_spec (Classical.choose_spec (hs_pack b))).2
  let E'_cell : InType → Multiset (Tetrahedron g) :=
    fun q => E'_in q.1 ((e_in q.1).symm q.2)
  have hE'_cell_sub : ∀ q : InType, IsSubdiv (E q) (E'_cell q) := by
    rintro ⟨b, z⟩
    have := hE'_in_sub b ((e_in b).symm z)
    simpa [E'_cell] using this
  have hE_common : ∀ q : InType,
      ∃ K' R' : Multiset (Tetrahedron g),
        MultisetRefines (Kept_E q) K' ∧
        MultisetRefines (Rem_E q) R' ∧
        MultisetRefines (E'_cell q) (K' + R') := by
    intro q
    rcases exists_common_subdiv (E q) (hEq_sub_KR q) (hE'_cell_sub q) with ⟨M3, h1, h2⟩
    rcases h1.split_add with ⟨K', R', rfl, hK', hR'⟩
    exact ⟨K', R', hK', hR', h2⟩
  let Kept' : InType → Multiset (Tetrahedron g) := fun q => Classical.choose (hE_common q)
  let Rem' : InType → Multiset (Tetrahedron g) :=
    fun q => Classical.choose (Classical.choose_spec (hE_common q))
  have hKept'_ref : ∀ q : InType, MultisetRefines (Kept_E q) (Kept' q) :=
    fun q => (Classical.choose_spec (Classical.choose_spec (hE_common q))).1
  have hRem'_ref : ∀ q : InType, MultisetRefines (Rem_E q) (Rem' q) :=
    fun q => (Classical.choose_spec (Classical.choose_spec (hE_common q))).2.1
  have hE'_cell_ref : ∀ q : InType, MultisetRefines (E'_cell q) (Kept' q + Rem' q) :=
    fun q => (Classical.choose_spec (Classical.choose_spec (hE_common q))).2.2
  -- Assemble A0 and R0 refining sum_b {s b}
  let A0 : Multiset (Tetrahedron g) := ∑ q : InType, Kept' q
  let R0 : Multiset (Tetrahedron g) := (∑ q : InType, Rem' q) + ∑ b : Fin B_cnt, R_s b
  have hs_ref_A0R0 : MultisetRefines (∑ b : Fin B_cnt, {s b}) (A0 + R0) := by
    have href1 : MultisetRefines (∑ b : Fin B_cnt, {s b})
        (∑ b : Fin B_cnt, ((∑ z : Z_in b, E'_cell ⟨b, z⟩) + R_s b)) := by
      refine MultisetRefines.finset_sum Finset.univ s _ fun b _ => ?_
      have heq_row : (∑ z : Z_in b, E'_cell ⟨b, z⟩) = ∑ m, E'_in b m :=
        Fintype.sum_equiv (e_in b).symm _ _ fun _ => rfl
      rw [heq_row]
      exact hs_sub b
    have href2 : MultisetRefines
        (∑ b : Fin B_cnt, ((∑ z : Z_in b, E'_cell ⟨b, z⟩) + R_s b))
        (∑ b : Fin B_cnt, ((∑ z : Z_in b, (Kept' ⟨b, z⟩ + Rem' ⟨b, z⟩)) + R_s b)) :=
      MultisetRefines.finset_sum_general Finset.univ _ _ fun b _ =>
        .add (MultisetRefines.finset_sum_general Finset.univ _ _ fun z _ => hE'_cell_ref ⟨b, z⟩)
          (.refl (R_s b))
    have hsum_rearr :
        (∑ b : Fin B_cnt, ((∑ z : Z_in b, (Kept' ⟨b, z⟩ + Rem' ⟨b, z⟩)) + R_s b)) = A0 + R0 := by
      simp_rw [Finset.sum_add_distrib]
      have hK_sig : (∑ b : Fin B_cnt, ∑ z : Z_in b, Kept' ⟨b, z⟩) = A0 :=
        (Fintype.sum_sigma (f := Kept')).symm
      have hR_sig : (∑ b : Fin B_cnt, ∑ z : Z_in b, Rem' ⟨b, z⟩) = ∑ q : InType, Rem' q :=
        (Fintype.sum_sigma (f := Rem')).symm
      rw [hK_sig, hR_sig, add_assoc]
    rw [← hsum_rearr]
    exact href1.trans href2
  -- Show MultisetEquiv {τ} A0
  have hτ_equiv_A0 : MultisetEquiv {τ} A0 := by
    have ht_to_Acell : MultisetRefines (∑ a : Fin A_cnt, {t a}) (∑ p : OutType, A_cell p) := by
      have hsig : (∑ p : OutType, A_cell p) = ∑ a : Fin A_cnt, ∑ w : Z_out a, A_cell ⟨a, w⟩ :=
        Fintype.sum_sigma (f := A_cell)
      rw [hsig]
      refine MultisetRefines.finset_sum Finset.univ t _ fun a _ => ?_
      rw [hA_cell_row a]
      exact hM_cov_sub a
    have hA_to_A' : MultisetRefines (∑ p : OutType, A_cell p) (∑ p : OutType, A'_cell p) :=
      MultisetRefines.finset_sum_general Finset.univ _ _ fun p _ => hA'_ref p
    have hA'_rel_B : Multiset.Rel (Congruent (g := g))
        (∑ p : OutType, A'_cell p) (∑ p : OutType, B_cell p) :=
      multiset_rel_finset_sum Finset.univ A'_cell B_cell fun p _ => hAB_rel p
    have hKept_to_A0 : MultisetRefines (∑ q : InType, Kept_E q) A0 :=
      MultisetRefines.finset_sum_general Finset.univ _ _ fun q _ => hKept'_ref q
    exact hτ_equiv_t.trans
      ((MultisetEquiv.of_refines (ht_to_Acell.trans hA_to_A')).trans
        ((MultisetEquiv.of_rel (hKept_sum ▸ hA'_rel_B)).trans
          (MultisetEquiv.of_refines hKept_to_A0)))
  -- Transport A0 + R0 back from sum_b {s b} to S1, hence refining S
  rcases MultisetRefines.transport (rel_congruent_symm hS1_rel) hs_ref_A0R0 with
    ⟨S2, hS1_S2, hrel_A0R0⟩
  rcases multiset_rel_split_add hrel_A0R0 with ⟨A, S_rem, rfl, hA0_A, _⟩
  exact ⟨A, S_rem, hS_ref.trans hS1_S2, hτ_equiv_A0.trans (MultisetEquiv.of_rel hA0_A)⟩


/-! ### Section 5B: Zylev Cancellation, Grothendieck Quotient Group, and OMA.solution -/

lemma multiset_inter_split {α : Type*} [DecidableEq α] :
    ∀ {N_P N_TL Q' T_R : Multiset α},
      N_P + N_TL = Q' + T_R →
      ∃ φS φP_bad Q_bad T_R_rem : Multiset α,
        N_P = φS + φP_bad ∧ Q' = φS + Q_bad ∧ T_R = φP_bad + T_R_rem := by
  intro N_P
  induction N_P using Multiset.induction_on with
  | empty =>
    intro N_TL Q' T_R _
    exact ⟨0, 0, Q', T_R, by simp, by simp, by simp⟩
  | cons x N_P' ih =>
    intro N_TL Q' T_R h_eq
    by_cases hxQ : x ∈ Q'
    · obtain ⟨Q'', rfl⟩ := Multiset.exists_cons_of_mem hxQ
      rw [Multiset.cons_add, Multiset.cons_add] at h_eq
      rcases ih ((Multiset.cons_inj_right x).mp h_eq) with
        ⟨φS', φP_bad, Q_bad, T_R_rem, h1, h2, h3⟩
      exact ⟨x ::ₘ φS', φP_bad, Q_bad, T_R_rem,
        by rw [h1, Multiset.cons_add], by rw [h2, Multiset.cons_add], h3⟩
    · have hx_mem : x ∈ Q' + T_R := by
        rw [← h_eq, Multiset.cons_add]; exact Multiset.mem_cons_self x _
      have hxTR : x ∈ T_R := (Multiset.mem_add.mp hx_mem).resolve_left hxQ
      obtain ⟨T_R', rfl⟩ := Multiset.exists_cons_of_mem hxTR
      have hcomm : Q' + (x ::ₘ T_R') = x ::ₘ (Q' + T_R') := by simp
      rw [Multiset.cons_add, hcomm] at h_eq
      rcases ih ((Multiset.cons_inj_right x).mp h_eq) with
        ⟨φS, φP_bad', Q_bad, T_R_rem, h1, h2, h3⟩
      refine ⟨φS, x ::ₘ φP_bad', Q_bad, T_R_rem, ?_, h2, ?_⟩
      · rw [h1]; simp
      · rw [h3, Multiset.cons_add]

lemma split_congruent_dissection {g : Geometry}
    {P' T_L Q' T_R : Multiset (Tetrahedron g)}
    (hrel : Multiset.Rel Congruent (P' + T_L) (Q' + T_R)) :
    ∃ S P_bad φS Q_bad : Multiset (Tetrahedron g),
      P' = S + P_bad ∧
      Q' = φS + Q_bad ∧
      Multiset.Rel Congruent S φS ∧
      Multiset.Rel Congruent (P_bad + T_L) (Q_bad + T_R) ∧
      vol4Multiset P_bad ≤ vol4Multiset T_R := by
  classical
  rcases multiset_rel_split_add hrel with ⟨N_P, N_TL, h_eq, hP_rel, hTL_rel⟩
  rcases multiset_inter_split h_eq.symm with
    ⟨φS, φP_bad, Q_bad, T_R_rem, hNP_eq, hQ'_eq, hTR_eq⟩
  have h_rem_eq : φP_bad + N_TL = Q_bad + T_R := by
    apply add_left_cancel (a := φS)
    calc
      φS + (φP_bad + N_TL) = (φS + φP_bad) + N_TL := (add_assoc _ _ _).symm
      _ = N_P + N_TL := by rw [← hNP_eq]
      _ = Q' + T_R := h_eq.symm
      _ = (φS + Q_bad) + T_R := by rw [hQ'_eq]
      _ = φS + (Q_bad + T_R) := add_assoc _ _ _
  rcases multiset_rel_split_right_add (hNP_eq ▸ hP_rel) with
    ⟨S, P_bad, rfl, hS_rel, hPbad_rel⟩
  refine ⟨S, P_bad, φS, Q_bad, rfl, hQ'_eq, hS_rel, ?_, ?_⟩
  · rw [← h_rem_eq]
    exact Multiset.Rel.add hPbad_rel hTL_rel
  · rw [vol4Multiset_rel hPbad_rel, hTR_eq, vol4Multiset_add]
    linarith [vol4Multiset_nonneg T_R_rem]

lemma cancel_small_singleton {g : Geometry} {P Q : Multiset (Tetrahedron g)}
    (hP_ne : P ≠ 0) {τ : Tetrahedron g}
    (hsmall : vol4 τ < (c0 / 2) * vol4Multiset P)
    (heq : MultisetEquiv (P + {τ}) (Q + {τ})) :
    MultisetEquiv P Q := by
  rcases heq with ⟨M', N', hM_ref, hN_ref, hrel⟩
  rcases hM_ref.split_add with ⟨P', T_L, rfl, hP_ref, hTL_ref⟩
  rcases hN_ref.split_add with ⟨Q', T_R, rfl, hQ_ref, hTR_ref⟩
  rcases split_congruent_dissection hrel with
    ⟨S, P_bad, φS, Q_bad, hP'_eq, hQ'_eq, hS_rel, hbad_rel, hvol_bad⟩
  have hvolP_pos : 0 < vol4Multiset P := vol4Multiset_pos_of_ne_zero hP_ne
  have hTR_vol : vol4Multiset T_R = vol4 τ := by
    simpa using vol4Multiset_refines hTR_ref
  have hP'_vol : vol4Multiset S + vol4Multiset P_bad = vol4Multiset P := by
    have := vol4Multiset_refines hP_ref
    rwa [hP'_eq, vol4Multiset_add] at this
  have hτ_lt_c0S : vol4 τ < c0 * vol4Multiset S := by
    have hc_pos := c0_pos
    have hc_lt1 := c0_lt_one
    have hbad_le : vol4Multiset P_bad ≤ vol4 τ := hTR_vol ▸ hvol_bad
    have hS_gt_half : (1 / 2) * vol4Multiset P < vol4Multiset S := by nlinarith
    nlinarith
  rcases embed_by_volume_const τ S hτ_lt_c0S with ⟨A, S_rem, hS_ref, hτ_A⟩
  rcases MultisetRefines.transport hS_rel hS_ref with ⟨N_φS, hφS_ref, hN_rel⟩
  rcases multiset_rel_split_add hN_rel with ⟨B, T_rem, rfl, hAB_rel, hrem_rel⟩
  have hA_TL : MultisetEquiv A T_L :=
    hτ_A.symm.trans (MultisetEquiv.of_refines hTL_ref)
  have hTR_B : MultisetEquiv T_R B :=
    (MultisetEquiv.of_refines hTR_ref).symm.trans
      (hτ_A.trans (MultisetEquiv.of_rel hAB_rel))
  have step1 : MultisetEquiv P (S + P_bad) :=
    hP'_eq ▸ MultisetEquiv.of_refines hP_ref
  have step2 : MultisetEquiv (S + P_bad) ((A + S_rem) + P_bad) :=
    MultisetEquiv.add (MultisetEquiv.of_refines hS_ref) (MultisetEquiv.refl P_bad)
  have step3 : MultisetEquiv (S_rem + (P_bad + A)) (S_rem + (P_bad + T_L)) :=
    MultisetEquiv.add (MultisetEquiv.refl S_rem) (MultisetEquiv.add (MultisetEquiv.refl P_bad) hA_TL)
  have step4 : MultisetEquiv (S_rem + (P_bad + T_L)) (T_rem + (Q_bad + T_R)) :=
    MultisetEquiv.add (MultisetEquiv.of_rel hrem_rel) (MultisetEquiv.of_rel hbad_rel)
  have step5 : MultisetEquiv (T_rem + (Q_bad + T_R)) (T_rem + (Q_bad + B)) :=
    MultisetEquiv.add (MultisetEquiv.refl T_rem) (MultisetEquiv.add (MultisetEquiv.refl Q_bad) hTR_B)
  have step6 : MultisetEquiv ((B + T_rem) + Q_bad) (φS + Q_bad) :=
    (MultisetEquiv.add (MultisetEquiv.of_refines hφS_ref) (MultisetEquiv.refl Q_bad)).symm
  have step7 : MultisetEquiv (φS + Q_bad) Q :=
    (hQ'_eq ▸ MultisetEquiv.of_refines hQ_ref).symm
  have rearr1 : (A + S_rem) + P_bad = S_rem + (P_bad + A) := by abel
  have rearr2 : T_rem + (Q_bad + B) = (B + T_rem) + Q_bad := by abel
  exact step1.trans (step2.trans ((rearr1 ▸ step3).trans
    (step4.trans (step5.trans ((rearr2.symm ▸ step6).trans step7)))))

lemma vol4_le_of_klein_eta {g : Geometry} (D : Tetrahedron g) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 200)
    (hD : closedTetrahedron D ⊆ kleinLift g '' {k : X3 | ∀ j : Fin 3, |k j| ≤ η}) :
    vol4 D ≤ 128 * η ^ 3 := by
  let E_η : Set X3 := {k : X3 | ∀ j : Fin 3, |k j| ≤ η}
  have hE_box : E_η ⊆ kleinBox := fun _ hk j => (hk j).trans (hη1.trans (by norm_num))
  have hE_cl : IsClosed E_η := by
    have heq : E_η = ⋂ j : Fin 3, {k : X3 | |k j| ≤ η} := by ext; simp [E_η]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const
  have hE_vol : volume E_η = ENNReal.ofReal (8 * η ^ 3) := by
    have heq : E_η = Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-η) η) := by
      ext k
      simp only [E_η, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_Icc, abs_le]
    rw [heq, MeasureTheory.volume_pi_pi]
    have hterm : volume (Set.Icc (-η) η) = ENNReal.ofReal (2 * η) := by
      rw [Real.volume_Icc]; congr 1; ring
    simp_rw [hterm]
    rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hcone_le : coneVol (closedTetrahedron D) ≤ ENNReal.ofReal (128 * η ^ 3) := by
    calc
      coneVol (closedTetrahedron D)
        ≤ coneVol (kleinLift g '' E_η) := measure_mono (coneSet4_mono hD)
      _ ≤ ENNReal.ofReal 16 * volume E_η :=
          (coneVol_kleinLift_sandwich (g := g) hE_box hE_cl.measurableSet).2
      _ = ENNReal.ofReal (128 * η ^ 3) := by
          rw [hE_vol, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have htr := (ENNReal.toReal_le_toReal (ne_of_lt (coneVol_lt_top D)) ENNReal.ofReal_ne_top).mpr hcone_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

lemma cancel_small_multiset {g : Geometry} {P Q : Multiset (Tetrahedron g)}
    (hP_ne : P ≠ 0) :
    ∀ (K : Multiset (Tetrahedron g)),
      (∀ τ ∈ K, vol4 τ < (c0 / 2) * vol4Multiset P) →
      MultisetEquiv (P + K) (Q + K) →
      MultisetEquiv P Q := by
  intro K
  induction K using Multiset.induction_on with
  | empty =>
    intro _ h
    simpa using h
  | cons τ K' ih =>
    intro hsmall h
    have hPK'_ne : P + K' ≠ 0 := by
      intro h0
      have hpos := add_pos_of_pos_of_nonneg
        (vol4Multiset_pos_of_ne_zero hP_ne) (vol4Multiset_nonneg K')
      rw [← vol4Multiset_add, h0, vol4Multiset_zero] at hpos
      linarith
    have hτ_lt : vol4 τ < (c0 / 2) * vol4Multiset (P + K') := by
      have h1 := hsmall τ (Multiset.mem_cons_self τ K')
      have h2 : vol4Multiset P ≤ vol4Multiset (P + K') := by
        rw [vol4Multiset_add]; linarith [vol4Multiset_nonneg K']
      have hc := c0_pos
      nlinarith
    have rearrP : P + (τ ::ₘ K') = (P + K') + {τ} := by
      rw [← Multiset.singleton_add]; abel
    have rearrQ : Q + (τ ::ₘ K') = (Q + K') + {τ} := by
      rw [← Multiset.singleton_add]; abel
    rw [rearrP, rearrQ] at h
    exact ih (fun x hx => hsmall x (Multiset.mem_cons_of_mem hx))
      (cancel_small_singleton hPK'_ne hτ_lt h)

lemma cancel_singleton_of_ne_zero {g : Geometry} {P Q : Multiset (Tetrahedron g)}
    (hP_ne : P ≠ 0) (T : Tetrahedron g)
    (heq : MultisetEquiv (P + {T}) (Q + {T})) :
    MultisetEquiv P Q := by
  have hvolP_pos : 0 < vol4Multiset P := vol4Multiset_pos_of_ne_zero hP_ne
  have hc_pos := c0_pos
  let η : ℝ := min (1 / 200) ((c0 / 512) * vol4Multiset P)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 200 := min_le_left _ _
  have hη_vol : 128 * η ^ 3 < (c0 / 2) * vol4Multiset P := by
    have hη_le_one : η ≤ 1 := hη1.trans (by norm_num)
    have hη3_le : η ^ 3 ≤ η := by
      have hsq : η ^ 2 ≤ η := by nlinarith
      nlinarith
    have hη_le_bound : η ≤ (c0 / 512) * vol4Multiset P := min_le_right _ _
    nlinarith
  rcases subdiv_multiset_into_small_klein_pieces {T} hη0 hη1 with
    ⟨n, f, T_ref, hT_ref, hT_rel, hf_small⟩
  let K : Multiset (Tetrahedron g) := ∑ i : Fin n, {f i}
  have hT_K : MultisetEquiv {T} K :=
    (MultisetEquiv.of_refines hT_ref).trans (MultisetEquiv.of_rel hT_rel)
  have hPK_QK : MultisetEquiv (P + K) (Q + K) :=
    ((MultisetEquiv.add (.refl P) hT_K).symm.trans heq).trans
      (MultisetEquiv.add (.refl Q) hT_K)
  refine cancel_small_multiset hP_ne K (fun τ hτ => ?_) hPK_QK
  rcases Multiset.mem_sum.mp hτ with ⟨i, _, hi⟩
  rw [Multiset.mem_singleton.mp hi]
  exact lt_of_le_of_lt (vol4_le_of_klein_eta (f i) hη0 hη1 (hf_small i)) hη_vol

lemma cancel_multiset {g : Geometry} {P Q R : Multiset (Tetrahedron g)}
    (heq : MultisetEquiv (P + R) (Q + R)) :
    MultisetEquiv P Q := by
  classical
  by_cases hP : P = 0
  · subst hP
    have hvol := vol4Multiset_equiv heq
    rw [zero_add, vol4Multiset_add] at hvol
    have hQ0 : Q = 0 := vol4Multiset_eq_zero_iff.mp (by linarith)
    subst hQ0
    exact .refl 0
  · induction R using Multiset.induction_on with
    | empty => simpa using heq
    | cons T R' ih =>
      have hPR'_ne : P + R' ≠ 0 := by
        intro h0
        have hpos := add_pos_of_pos_of_nonneg
          (vol4Multiset_pos_of_ne_zero hP) (vol4Multiset_nonneg R')
        rw [← vol4Multiset_add, h0, vol4Multiset_zero] at hpos
        linarith
      have rearrP : P + (T ::ₘ R') = (P + R') + {T} := by
        rw [← Multiset.singleton_add]; abel
      have rearrQ : Q + (T ::ₘ R') = (Q + R') + {T} := by
        rw [← Multiset.singleton_add]; abel
      rw [rearrP, rearrQ] at heq
      exact ih (cancel_singleton_of_ne_zero hPR'_ne T heq)

/-! ### Grothendieck Quotient Group of `Multiset (Tetrahedron g)` -/

def StabRel (g : Geometry)
    (x y : Multiset (Tetrahedron g) × Multiset (Tetrahedron g)) : Prop :=
  ∃ R : Multiset (Tetrahedron g),
    MultisetEquiv (x.1 + y.2 + R) (y.1 + x.2 + R)

def stabSetoid (g : Geometry) : Setoid (Multiset (Tetrahedron g) × Multiset (Tetrahedron g)) where
  r := StabRel g
  iseqv :=
    { refl := fun x => ⟨0, by simp [MultisetEquiv.refl]⟩
      symm := fun ⟨R, h⟩ => ⟨R, h.symm⟩
      trans := by
        rintro x y z ⟨R1, h1⟩ ⟨R2, h2⟩
        refine ⟨y.1 + y.2 + R1 + R2, ?_⟩
        have s1 : MultisetEquiv ((x.1 + y.2 + R1) + (y.1 + z.2 + R2))
            ((y.1 + x.2 + R1) + (z.1 + y.2 + R2)) := .add h1 h2
        have eqL : (x.1 + y.2 + R1) + (y.1 + z.2 + R2) =
            x.1 + z.2 + (y.1 + y.2 + R1 + R2) := by abel
        have eqR : (y.1 + x.2 + R1) + (z.1 + y.2 + R2) =
            z.1 + x.2 + (y.1 + y.2 + R1 + R2) := by abel
        rwa [eqL, eqR] at s1 }

abbrev GrothGroup (g : Geometry) := Quotient (stabSetoid g)

def grothZero (g : Geometry) : GrothGroup g := Quotient.mk (stabSetoid g) (0, 0)

def grothAdd {g : Geometry} : GrothGroup g → GrothGroup g → GrothGroup g :=
  Quotient.lift₂ (fun x y => Quotient.mk (stabSetoid g) (x.1 + y.1, x.2 + y.2)) (by
    rintro x1 x2 y1 y2 ⟨R1, h1⟩ ⟨R2, h2⟩
    apply Quotient.sound
    refine ⟨R1 + R2, ?_⟩
    have s := MultisetEquiv.add h1 h2
    have eqL : (x1.1 + y1.2 + R1) + (x2.1 + y2.2 + R2) =
        (x1.1 + x2.1) + (y1.2 + y2.2) + (R1 + R2) := by abel
    have eqR : (y1.1 + x1.2 + R1) + (y2.1 + x2.2 + R2) =
        (y1.1 + y2.1) + (x1.2 + x2.2) + (R1 + R2) := by abel
    rwa [eqL, eqR] at s)

def grothNeg {g : Geometry} : GrothGroup g → GrothGroup g :=
  Quotient.lift (fun x => Quotient.mk (stabSetoid g) (x.2, x.1)) (by
    rintro x y ⟨R, h⟩
    apply Quotient.sound
    refine ⟨R, ?_⟩
    have s := h.symm
    have eqL : y.1 + x.2 + R = x.2 + y.1 + R := by abel
    have eqR : x.1 + y.2 + R = y.2 + x.1 + R := by abel
    rwa [eqL, eqR] at s)

instance instZeroGrothGroup (g : Geometry) : Zero (GrothGroup g) := ⟨grothZero g⟩
instance instAddGrothGroup (g : Geometry) : Add (GrothGroup g) := ⟨grothAdd⟩
instance instNegGrothGroup (g : Geometry) : Neg (GrothGroup g) := ⟨grothNeg⟩

instance instAddCommGroupGrothGroup (g : Geometry) : AddCommGroup (GrothGroup g) where
  zero := grothZero g
  add := grothAdd
  neg := grothNeg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ⟨0, ?_⟩
    have eq : ((x.1 + y.1) + z.1) + (x.2 + (y.2 + z.2)) + 0 =
        (x.1 + (y.1 + z.1)) + ((x.2 + y.2) + z.2) + 0 := by abel
    rw [eq]; exact MultisetEquiv.refl _
  zero_add a := by
    refine Quotient.inductionOn a fun x => Quotient.sound ⟨0, ?_⟩
    have eq : (0 + x.1) + x.2 + 0 = x.1 + (0 + x.2) + 0 := by abel
    rw [eq]; exact MultisetEquiv.refl _
  add_zero a := by
    refine Quotient.inductionOn a fun x => Quotient.sound ⟨0, ?_⟩
    have eq : (x.1 + 0) + x.2 + 0 = x.1 + (x.2 + 0) + 0 := by abel
    rw [eq]; exact MultisetEquiv.refl _
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun x => Quotient.sound ⟨0, ?_⟩
    have eq : (x.2 + x.1) + 0 + 0 = 0 + (x.1 + x.2) + 0 := by abel
    rw [eq]; exact MultisetEquiv.refl _
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨0, ?_⟩
    have eq : (x.1 + y.1) + (y.2 + x.2) + 0 = (y.1 + x.1) + (x.2 + y.2) + 0 := by abel
    rw [eq]; exact MultisetEquiv.refl _

lemma groth_mk_add {g : Geometry} (M1 N1 M2 N2 : Multiset (Tetrahedron g)) :
    (Quotient.mk (stabSetoid g) (M1, N1) : GrothGroup g) +
      Quotient.mk (stabSetoid g) (M2, N2) =
    Quotient.mk (stabSetoid g) (M1 + M2, N1 + N2) := rfl

lemma groth_mk_neg {g : Geometry} (M N : Multiset (Tetrahedron g)) :
    -(Quotient.mk (stabSetoid g) (M, N) : GrothGroup g) =
    Quotient.mk (stabSetoid g) (N, M) := rfl

lemma groth_mk_sub_zero {g : Geometry} (M N : Multiset (Tetrahedron g)) :
    (Quotient.mk (stabSetoid g) (M, 0) : GrothGroup g) -
      Quotient.mk (stabSetoid g) (N, 0) =
    Quotient.mk (stabSetoid g) (M, N) := by
  rw [sub_eq_add_neg, groth_mk_neg, groth_mk_add, add_zero, zero_add]

lemma groth_mk_finset_sum {g : Geometry} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Multiset (Tetrahedron g)) :
    (∑ i ∈ s, (Quotient.mk (stabSetoid g) (f i, 0) : GrothGroup g)) =
      Quotient.mk (stabSetoid g) (∑ i ∈ s, f i, 0) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, ih, groth_mk_add, add_zero, Finset.sum_insert hat]

/-! ### Extracting Piece Bijection from `Multiset.Rel Congruent` and Proving `OMA.solution` -/

lemma equiv_of_rel_fin_sum {α β : Type*} {r : α → β → Prop} :
    ∀ (m n : ℕ) (f : Fin m → α) (g_fn : Fin n → β),
      Multiset.Rel r (∑ i : Fin m, {f i}) (∑ j : Fin n, {g_fn j}) →
      ∃ e : Fin m ≃ Fin n, ∀ i : Fin m, r (f i) (g_fn (e i)) := by
  intro m
  induction m with
  | zero =>
    intro n f g_fn hrel
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hrel
    have h0 := multiset_rel_zero_left hrel
    cases n with
    | zero =>
      exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
    | succ k =>
      rw [Fin.sum_univ_succ, Multiset.singleton_add] at h0
      simp at h0
  | succ m ih =>
    intro n f g_fn hrel
    rw [Fin.sum_univ_succ, Multiset.singleton_add] at hrel
    rcases multiset_rel_cons_left hrel with ⟨b, N', hsum_eq, hf0, hrel'⟩
    have hb_mem : b ∈ ∑ j : Fin n, ({g_fn j} : Multiset β) := by
      rw [hsum_eq]; exact Multiset.mem_cons_self b N'
    rcases Multiset.mem_sum.mp hb_mem with ⟨j0, _, hj0_eq⟩
    have hb_eq : b = g_fn j0 := Multiset.mem_singleton.mp hj0_eq
    subst hb_eq
    cases n with
    | zero => exact Fin.elim0 j0
    | succ k =>
      rw [Fin.sum_univ_succAbove _ j0, Multiset.singleton_add] at hsum_eq
      have hN'_eq : (∑ j : Fin k, ({g_fn (j0.succAbove j)} : Multiset β)) = N' :=
        (Multiset.cons_inj_right (g_fn j0)).mp hsum_eq
      rw [← hN'_eq] at hrel'
      rcases ih k (fun i => f i.succ) (fun j => g_fn (j0.succAbove j)) hrel' with ⟨e', he'⟩
      let φ_fn : Fin (m + 1) → Fin (k + 1) := Fin.cons j0 (fun i => j0.succAbove (e' i))
      have hφ_inj : Function.Injective φ_fn := by
        intro i1 i2
        refine Fin.cases ?_ ?_ i1
        · refine Fin.cases (fun _ => rfl) (fun j2 heq => ?_) i2
          simp only [φ_fn, Fin.cons_zero, Fin.cons_succ] at heq
          exact False.elim ((Fin.succAbove_ne j0 (e' j2)).symm heq)
        · intro j1
          refine Fin.cases (fun heq => ?_) (fun j2 heq => ?_) i2
          · simp only [φ_fn, Fin.cons_zero, Fin.cons_succ] at heq
            exact False.elim (Fin.succAbove_ne j0 (e' j1) heq)
          · simp only [φ_fn, Fin.cons_succ] at heq
            exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective heq))
      have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (Fin (k + 1)) := by
        have hmk : m = k := by simpa using Fintype.card_congr e'
        simp [hmk]
      let e_full : Fin (m + 1) ≃ Fin (k + 1) :=
        Equiv.ofBijective φ_fn ((Fintype.bijective_iff_injective_and_card φ_fn).mpr ⟨hφ_inj, hcard⟩)
      refine ⟨e_full, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa [e_full, φ_fn] using hf0
      · intro i'
        simpa [e_full, φ_fn] using he' i'

end HilbertThirdR1H3

theorem OMA.solution : OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H3 := by
  classical
  unfold OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H3
  intro g gen rel P Q hmem
  let φ : FreeAbelianGroup (Tetrahedron g) →+ HilbertThirdR1H3.GrothGroup g :=
    FreeAbelianGroup.lift (fun T => Quotient.mk (HilbertThirdR1H3.stabSetoid g) ({T}, 0))
  have hφ_of : ∀ T : Tetrahedron g,
      φ (FreeAbelianGroup.of T) = Quotient.mk (HilbertThirdR1H3.stabSetoid g) ({T}, 0) :=
    fun T => by simp [φ]
  have hrel_ker : rel ≤ φ.ker := by
    dsimp only [rel]
    rw [AddSubgroup.closure_le]
    rintro d (⟨A, B, hAB, rfl⟩ | ⟨T, U, hU, rfl⟩)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
      dsimp only [gen]
      rw [hφ_of, hφ_of, HilbertThirdR1H3.groth_mk_sub_zero]
      apply Quotient.sound
      refine ⟨0, ?_⟩
      simp only [add_zero, zero_add]
      exact HilbertThirdR1H3.MultisetEquiv.of_rel (Multiset.Rel.cons hAB Multiset.Rel.zero)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sum]
      dsimp only [gen]
      simp_rw [hφ_of]
      rw [HilbertThirdR1H3.groth_mk_finset_sum, HilbertThirdR1H3.groth_mk_sub_zero]
      apply Quotient.sound
      refine ⟨0, ?_⟩
      simp only [add_zero, zero_add]
      exact HilbertThirdR1H3.MultisetEquiv.of_refines
        (HilbertThirdR1H3.MultisetRefines.singleton_iff.mpr ⟨U, hU, rfl⟩)
  have hzero : φ ((∑ i, gen (P.piece i)) - (∑ j, gen (Q.piece j))) = 0 := hrel_ker hmem
  rw [map_sub, map_sum, map_sum] at hzero
  dsimp only [gen] at hzero
  simp_rw [hφ_of] at hzero
  rw [HilbertThirdR1H3.groth_mk_finset_sum, HilbertThirdR1H3.groth_mk_finset_sum,
    HilbertThirdR1H3.groth_mk_sub_zero] at hzero
  rcases Quotient.exact hzero with ⟨R, hstab⟩
  simp only [add_zero, zero_add] at hstab
  change HilbertThirdR1H3.MultisetEquiv
    (HilbertThirdR1H3.piecesMultiset P + R) (HilbertThirdR1H3.piecesMultiset Q + R) at hstab
  have hequiv : HilbertThirdR1H3.MultisetEquiv
      (HilbertThirdR1H3.piecesMultiset P) (HilbertThirdR1H3.piecesMultiset Q) :=
    HilbertThirdR1H3.cancel_multiset hstab
  rcases hequiv with ⟨M', N', hP_ref, hQ_ref, hMN_rel⟩
  rcases HilbertThirdR1H3.realize_multisetRefines P hP_ref with ⟨A, hA_reg, hA_mult⟩
  rcases HilbertThirdR1H3.realize_multisetRefines Q hQ_ref with ⟨B, hB_reg, hB_mult⟩
  rw [← hA_mult, ← hB_mult] at hMN_rel
  rcases HilbertThirdR1H3.equiv_of_rel_fin_sum A.count B.count A.piece B.piece hMN_rel with ⟨e, he⟩
  exact ⟨A, B, hA_reg, hB_reg, e, he⟩

end
