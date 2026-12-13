import OMAStatements.S_arxiv_2206_03323
import Mathlib


open Set Filter Topology

namespace OMA.Aux2206

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def L (v : ℝ × ℝ × ℝ) (x : E2) : ℝ := v.1 * x 0 + v.2.1 * x 1 + v.2.2

def Op (vs : List (ℝ × ℝ × ℝ)) : Set E2 := {x | ∀ v ∈ vs, L v x < 0}
def Cl (vs : List (ℝ × ℝ × ℝ)) : Set E2 := {x | ∀ v ∈ vs, L v x ≤ 0}
def Ex (vs : List (ℝ × ℝ × ℝ)) : Set E2 := {x | ∃ v ∈ vs, 0 < L v x}
def Fr (vs : List (ℝ × ℝ × ℝ)) : Set E2 := {x | (∀ v ∈ vs, L v x ≤ 0) ∧ ∃ v ∈ vs, 0 ≤ L v x}

lemma L_cont (v : ℝ × ℝ × ℝ) : Continuous (L v) := by unfold L; fun_prop

lemma L_combo (v : ℝ × ℝ × ℝ) (x y : E2) (a b : ℝ) (hab : a + b = 1) :
    L v (a • x + b • y) = a * L v x + b * L v y := by
  unfold L; simp; linear_combination (-v.2.2) * hab

lemma Ex_eq (vs : List (ℝ × ℝ × ℝ)) : Ex vs = (Cl vs)ᶜ := by
  ext x; simp [Ex, Cl]

lemma Fr_eq (vs : List (ℝ × ℝ × ℝ)) : Fr vs = Cl vs \ Op vs := by
  ext x; simp [Fr, Cl, Op]

lemma isOpen_Op : ∀ vs : List (ℝ × ℝ × ℝ), IsOpen (Op vs)
  | [] => by simp [Op]
  | v :: vs => by
    have : Op (v :: vs) = {x | L v x < 0} ∩ Op vs := by ext x; simp [Op]
    rw [this]; exact (isOpen_lt (L_cont v) continuous_const).inter (isOpen_Op vs)

lemma isClosed_Cl : ∀ vs : List (ℝ × ℝ × ℝ), IsClosed (Cl vs)
  | [] => by simp [Cl]
  | v :: vs => by
    have : Cl (v :: vs) = {x | L v x ≤ 0} ∩ Cl vs := by ext x; simp [Cl]
    rw [this]; exact (isClosed_le (L_cont v) continuous_const).inter (isClosed_Cl vs)

lemma convex_Op (vs : List (ℝ × ℝ × ℝ)) : Convex ℝ (Op vs) := by
  intro x hx y hy a b ha hb hab v hv
  rw [L_combo v x y a b hab]
  have h1 := hx v hv
  have h2 := hy v hv
  rcases le_total (L v x) (L v y) with h | h
  · have e : a * L v y + b * L v y = L v y := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · have e : a * L v x + b * L v x = L v x := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h hb]

lemma convex_Cl (vs : List (ℝ × ℝ × ℝ)) : Convex ℝ (Cl vs) := by
  intro x hx y hy a b ha hb hab v hv
  rw [L_combo v x y a b hab]
  have h1 := hx v hv
  have h2 := hy v hv
  nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb (neg_nonneg.2 h2)]

lemma closure_Op (vs : List (ℝ × ℝ × ℝ)) (c : E2) (hc : c ∈ Op vs) :
    closure (Op vs) = Cl vs := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx v hv => (hx v hv).le) (isClosed_Cl vs)
  · intro x hx
    have hT : Tendsto (fun t : ℝ => (1 - t) • x + t • c) (𝓝[>] 0) (𝓝 x) := by
      have hc' : Continuous (fun t : ℝ => (1 - t) • x + t • c) := by fun_prop
      have h0 := hc'.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hT
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    intro v hv
    rw [L_combo v x c (1 - t) t (by ring)]
    have h1 := hx v hv
    have h2 := hc v hv
    have h3 : (1 - t) * L v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) h1
    have h4 : t * L v c < 0 := mul_neg_of_pos_of_neg ht.1 h2
    linarith

def Qv : List (ℝ × ℝ × ℝ) := [(-1,0,0),(1,0,-1),(0,-1,0),(0,1,-1)]
abbrev Qs : Set E2 := Cl Qv

lemma mem_Qs (x : E2) : x ∈ Qs ↔ (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp only [Qs, Cl, Qv, L, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mem_Qs_cube (x : E2) : x ∈ Qs ↔ ∀ i, x i ∈ Icc (0:ℝ) 1 := by
  rw [mem_Qs]; simp only [Fin.forall_fin_two, mem_Icc]; tauto

lemma bdd_Qs : Bornology.IsBounded Qs := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun x hx => ?_⟩
  rw [mem_Qs] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]


structure Chart (Z : Type*) [TopologicalSpace Z] where
  p : Z → E2
  r : E2 → Z
  hp : Continuous p
  hr : Continuous r
  hpQ : ∀ z, p z ∈ Qs
  hrp : ∀ z, r (p z) = z
  hpr : ∀ x ∈ Qs, p (r x) = x

noncomputable def clampE (x : E2) : E2 := WithLp.toLp 2 (fun i => max 0 (min 1 (x i)))

lemma clampE_cont : Continuous clampE := by unfold clampE; fun_prop

lemma clampE_mem (x : E2) : clampE x ∈ Qs := by
  rw [mem_Qs]; simp only [clampE]
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

lemma clampE_id (x : E2) (hx : x ∈ Qs) : clampE x = x := by
  rw [mem_Qs] at hx
  ext i; fin_cases i
  · simp [clampE, min_eq_right hx.2.1, max_eq_right hx.1]
  · simp [clampE, min_eq_right hx.2.2.2, max_eq_right hx.2.2.1]

noncomputable def chartCube : Chart (OMA.S_arxiv_2206_03323.Cube 2) where
  p z := z.val
  r x := ⟨clampE x, (mem_Qs_cube _).1 (clampE_mem x)⟩
  hp := continuous_subtype_val
  hr := clampE_cont.subtype_mk _
  hpQ z := (mem_Qs_cube _).2 z.2
  hrp z := Subtype.ext (clampE_id _ ((mem_Qs_cube _).2 z.2))
  hpr x hx := clampE_id x hx

noncomputable def chartU : Chart (ULift.{u} (OMA.S_arxiv_2206_03323.Cube 2)) where
  p z := z.down.val
  r x := ULift.up ⟨clampE x, (mem_Qs_cube _).1 (clampE_mem x)⟩
  hp := continuous_subtype_val.comp continuous_uliftDown
  hr := continuous_uliftUp.comp (clampE_cont.subtype_mk _)
  hpQ z := (mem_Qs_cube _).2 z.down.2
  hrp z := by
    rcases z with ⟨⟨x, hx⟩⟩
    exact congrArg ULift.up (Subtype.ext (clampE_id _ ((mem_Qs_cube _).2 hx)))
  hpr x hx := clampE_id x hx

variable {Z : Type*} [TopologicalSpace Z]

lemma Chart.mem_pre (C : Chart Z) (S : Set E2) (hS : S ⊆ Qs) (x : E2) (hx : x ∈ S) :
    C.r x ∈ C.p ⁻¹' S := by
  rw [Set.mem_preimage, C.hpr _ (hS hx)]; exact hx

def Chart.homeo (C : Chart Z) (S : Set E2) (hS : S ⊆ Qs) : ↥(C.p ⁻¹' S) ≃ₜ ↥S where
  toFun z := ⟨C.p z.1, z.2⟩
  invFun x := ⟨C.r x.1, C.mem_pre S hS x.1 x.2⟩
  left_inv z := Subtype.ext (C.hrp z.1)
  right_inv x := Subtype.ext (C.hpr _ (hS x.2))
  continuous_toFun := (C.hp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (C.hr.comp continuous_subtype_val).subtype_mk _

lemma Chart.conn (C : Chart Z) (S : Set E2) (hS : S ⊆ Qs) (h : IsConnected S) :
    IsConnected (C.p ⁻¹' S) := by
  have : C.p ⁻¹' S = C.r '' S := by
    ext z; constructor
    · intro hz; exact ⟨C.p z, hz, C.hrp z⟩
    · rintro ⟨x, hx, rfl⟩; show C.p (C.r x) ∈ S; rw [C.hpr x (hS hx)]; exact hx
  rw [this]; exact h.image _ C.hr.continuousOn

lemma Chart.pre_inter (C : Chart Z) (S : Set E2) : C.p ⁻¹' S = C.p ⁻¹' (Qs ∩ S) := by
  ext z; simp [C.hpQ z]

lemma Chart.pre_congr (C : Chart Z) {A B : Set E2} (h : ∀ x ∈ Qs, x ∈ A ↔ x ∈ B) :
    C.p ⁻¹' A = C.p ⁻¹' B := by
  ext z; exact h _ (C.hpQ z)

lemma conn_compl_ball : IsConnected (Metric.closedBall (0:E2) 1)ᶜ := by
  have hs : IsConnected (Metric.sphere (0:E2) 1) := by
    apply isConnected_sphere _ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num
  have hI : IsConnected (Ioi (1:ℝ)) := isConnected_Ioi
  have : (Metric.closedBall (0:E2) 1)ᶜ = (fun q : E2 × ℝ => q.2 • q.1) '' (Metric.sphere 0 1 ×ˢ Ioi 1) := by
    ext y
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      Metric.mem_sphere, mem_Ioi, Prod.exists]
    constructor
    · intro hy
      refine ⟨‖y‖⁻¹ • y, ‖y‖, ⟨?_, hy⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      · rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩
      rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [this]
  exact (hs.prod hI).image _ (by fun_prop : Continuous (fun q : E2 × ℝ => q.2 • q.1)).continuousOn

lemma surf2 (O : Set E2) (hc : Convex ℝ O) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (hne : O.Nonempty) :
    OMA.S_arxiv_2206_03323.IsSurface 2 (frontier O) ∧ IsConnected (closure O)ᶜ := by
  obtain ⟨h, -, h2, h3⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc (by rwa [ho.interior_eq]) hb
  refine ⟨⟨by norm_num, ⟨(h.image _).trans (Homeomorph.setCongr h3)⟩⟩, ?_⟩
  have e1 : closure O = h ⁻¹' Metric.closedBall 0 1 := by
    rw [← h2]; exact (h.preimage_image _).symm
  rw [e1, ← preimage_compl, h.isConnected_preimage]
  exact conn_compl_ball

lemma sideE (O : Set E2) (hc : Convex ℝ O) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (hne : O.Nonempty) : OMA.S_arxiv_2206_03323.IsSideOfSurface 2 O := by
  obtain ⟨hS, hW⟩ := surf2 O hc ho hb hne
  refine ⟨frontier O, (closure O)ᶜ, hS, ho, isClosed_closure.isOpen_compl,
    ⟨hne, hc.isPreconnected⟩, hW, disjoint_compl_right_iff_subset.2 subset_closure, ?_⟩
  rw [ho.frontier_eq]
  ext x
  have := @subset_closure _ _ O x
  simp only [mem_union, mem_compl_iff, Set.mem_sdiff]
  tauto


lemma Op_sub (vs : List (ℝ × ℝ × ℝ)) : Op vs ⊆ Cl vs := fun x hx v hv => (hx v hv).le

lemma chartPoly (C : Chart Z) (vs : List (ℝ × ℝ × ℝ)) (c : E2) (hc : c ∈ Op vs)
    (hsub : Cl vs ⊆ Qs) (hW : IsConnected (Qs ∩ Ex vs)) :
    OMA.S_arxiv_2206_03323.IsSurface 2 (C.p ⁻¹' Fr vs) ∧
    OMA.S_arxiv_2206_03323.TwoSides (C.p ⁻¹' Fr vs) (C.p ⁻¹' Op vs) (C.p ⁻¹' Ex vs) := by
  have hcl := closure_Op vs c hc
  have hfr : frontier (Op vs) = Fr vs := by rw [(isOpen_Op vs).frontier_eq, hcl, Fr_eq]
  have hO : Op vs ⊆ Qs := (Op_sub vs).trans hsub
  have hb : Bornology.IsBounded (Op vs) := bdd_Qs.subset hO
  obtain ⟨hS, -⟩ := surf2 (Op vs) (convex_Op vs) (isOpen_Op vs) hb ⟨c, hc⟩
  rw [hfr] at hS
  have hFQ : Fr vs ⊆ Qs := by rw [Fr_eq]; exact sdiff_subset.trans hsub
  refine ⟨⟨by norm_num, ⟨(C.homeo _ hFQ).trans hS.2.some⟩⟩, ?_⟩
  refine ⟨(isOpen_Op vs).preimage C.hp, ?_, C.conn _ hO ⟨⟨c, hc⟩, (convex_Op vs).isPreconnected⟩,
    ?_, ?_, ?_⟩
  · rw [Ex_eq]; exact (isClosed_Cl vs).isOpen_compl.preimage C.hp
  · rw [C.pre_inter]; exact C.conn _ inter_subset_left hW
  · rw [Set.disjoint_iff]
    rintro z ⟨h1, h2⟩
    rw [Set.mem_preimage, Ex_eq] at h2
    exact h2 (Op_sub vs h1)
  · ext z
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Ex_eq, Fr_eq, Set.mem_sdiff]
    have : C.p z ∈ Op vs → C.p z ∈ Cl vs := fun h => Op_sub vs h
    tauto

lemma pair_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T1Space A] [T1Space B]
    (a b : A) (c d : B) (hab : a ≠ b) (hcd : c ≠ d) :
    Nonempty (↥({a, b} : Set A) ≃ₜ ↥({c, d} : Set B)) := by
  classical
  let f : ↥({a, b} : Set A) → ↥({c, d} : Set B) :=
    fun z => if z.1 = a then ⟨c, by simp⟩ else ⟨d, by simp⟩
  let g : ↥({c, d} : Set B) → ↥({a, b} : Set A) :=
    fun w => if w.1 = c then ⟨a, by simp⟩ else ⟨b, by simp⟩
  have hfg : ∀ z, g (f z) = z := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | hz
    · simp [f, g]
    · rw [Set.mem_singleton_iff] at hz; subst hz
      simp [f, g, hab.symm, hcd.symm]
  have hgf : ∀ w, f (g w) = w := by
    rintro ⟨w, hw⟩
    rcases hw with rfl | hw
    · simp [f, g]
    · rw [Set.mem_singleton_iff] at hw; subst hw
      simp [f, g, hab.symm, hcd.symm]
  exact ⟨⟨⟨f, g, hfg, hgf⟩, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

lemma sphere1 : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) =
    {EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1} := by
  ext x
  simp only [Metric.mem_sphere, dist_zero_right, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    rcases (abs_eq zero_le_one).1 h with h | h
    · left; ext i; fin_cases i; simp [h]
    · right; ext i; fin_cases i; simp [h]
  · rintro (rfl | rfl) <;> simp

lemma two_pt (u v : E2) (huv : u ≠ v) : OMA.S_arxiv_2206_03323.IsSurface 1 ({u, v} : Set E2) := by
  have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ -EuclideanSpace.single 0 1 := by
    intro h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h
    simp at this
    linarith
  refine ⟨by norm_num, ⟨(pair_homeo u v _ _ huv hne).some.trans (Homeomorph.setCongr sphere1.symm)⟩⟩

lemma chart_two_pt (C : Chart Z) (u v : E2) (hu : u ∈ Qs) (hv : v ∈ Qs) (huv : u ≠ v) :
    OMA.S_arxiv_2206_03323.IsSurface 1 (C.p ⁻¹' ({u, v} : Set E2)) := by
  have hS : ({u, v} : Set E2) ⊆ Qs := by
    rintro x (rfl | hx)
    · exact hu
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hv
  exact ⟨by norm_num, ⟨(C.homeo _ hS).trans (two_pt u v huv).2.some⟩⟩

lemma conn3 (w1 w2 w3 : ℝ × ℝ × ℝ) (p q : E2) (h1 : p ∈ Qs ∩ Op [w1]) (h2 : p ∈ Qs ∩ Op [w2])
    (h3 : q ∈ Qs ∩ Op [w2]) (h4 : q ∈ Qs ∩ Op [w3]) :
    IsConnected ((Qs ∩ Op [w1] ∪ Qs ∩ Op [w2]) ∪ Qs ∩ Op [w3]) := by
  have c1 := ((convex_Cl Qv).inter (convex_Op [w1])).isPreconnected
  have c2 := ((convex_Cl Qv).inter (convex_Op [w2])).isPreconnected
  have c3 := ((convex_Cl Qv).inter (convex_Op [w3])).isPreconnected
  refine ⟨⟨p, Or.inl (Or.inl h1)⟩, ?_⟩
  exact (c1.union p h1 h2 c2).union q (Or.inr h3) h4 c3

lemma goodReg (C : Chart Z) (ws : List (ℝ × ℝ × ℝ)) (c : E2) (hc : c ∈ Op ws) (hsub : Op ws ⊆ Qs) :
    IsConnected (C.p ⁻¹' Op ws) ∧ OMA.S_arxiv_2206_03323.IsRegionShape 2 (C.p ⁻¹' Op ws) := by
  refine ⟨C.conn _ hsub ⟨⟨c, hc⟩, (convex_Op ws).isPreconnected⟩, Or.inl ⟨Op ws, ?_, ⟨C.homeo _ hsub⟩⟩⟩
  exact sideE _ (convex_Op ws) (isOpen_Op ws) (bdd_Qs.subset hsub) ⟨c, hc⟩


noncomputable def va : List (ℝ × ℝ × ℝ) := [(-1,0,0),(0,1,-7/10),(1,1,-6/5),(1,-4,4/5)]
noncomputable def vb : List (ℝ × ℝ × ℝ) := [(1,0,-1),(0,1,-7/10),(-1,1,-1/5),(-1,-4,9/5)]
noncomputable def vc : List (ℝ × ℝ × ℝ) := [(0,-1,0),(-1,0,0),(1,0,-1),(-1,1,-1/5),(0,1,-2/5),(1,1,-6/5)]

noncomputable def mk (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

lemma frab : ∀ x ∈ Qs, x ∈ Fr va ∩ Fr vb ↔ x ∈ ({mk (1/2) (7/10), mk (1/2) (13/40)} : Set E2) := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Fr, L, va, vb, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals first
      | (exfalso; linarith)
      | (left; ext i; fin_cases i <;> simp [mk] <;> linarith)
      | (right; ext i; fin_cases i <;> simp [mk] <;> linarith)
  · rintro (rfl | rfl) <;> simp [mk] <;> norm_num


lemma frac : ∀ x ∈ Qs, x ∈ Fr va ∩ Fr vc ↔ x ∈ ({mk 0 (1/5), mk (4/5) (2/5)} : Set E2) := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Fr, L, va, vc, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals first
      | (exfalso; linarith)
      | (left; ext i; fin_cases i <;> simp [mk] <;> linarith)
      | (right; ext i; fin_cases i <;> simp [mk] <;> linarith)
  · rintro (rfl | rfl) <;> simp [mk] <;> norm_num

lemma frbc : ∀ x ∈ Qs, x ∈ Fr vb ∩ Fr vc ↔ x ∈ ({mk (1/5) (2/5), mk 1 (1/5)} : Set E2) := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Fr, L, vb, vc, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals first
      | (exfalso; linarith)
      | (left; ext i; fin_cases i <;> simp [mk] <;> linarith)
      | (right; ext i; fin_cases i <;> simp [mk] <;> linarith)
  · rintro (rfl | rfl) <;> simp [mk] <;> norm_num

lemma frabc : ∀ x ∈ Qs, x ∉ Fr va ∩ (Fr vb ∩ Fr vc) := by
  intro x hx h
  have h1 := (frab x hx).1 ⟨h.1, h.2.1⟩
  have h2 := h.2.2
  rcases h1 with rfl | h1
  · simp [Fr, vc, L, mk] at h2; norm_num at h2
  · rw [Set.mem_singleton_iff] at h1; subst h1
    simp [Fr, vc, L, mk] at h2; norm_num at h2

lemma mem_mk_Qs (a b : ℝ) (h1 : 0 ≤ a) (h2 : a ≤ 1) (h3 : 0 ≤ b) (h4 : b ≤ 1) : mk a b ∈ Qs := by
  rw [mem_Qs]; simp [mk]; exact ⟨h1, h2, h3, h4⟩

lemma ca : mk (1/5) (1/2) ∈ Op va := by simp [Op, va, L, mk]; norm_num
lemma cb : mk (4/5) (1/2) ∈ Op vb := by simp [Op, vb, L, mk]; norm_num
lemma cc : mk (1/2) (1/10) ∈ Op vc := by simp [Op, vc, L, mk]; norm_num

lemma sa : Cl va ⊆ Qs := by
  intro x hx
  simp only [Cl, L, va, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]; obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma sb : Cl vb ⊆ Qs := by
  intro x hx
  simp only [Cl, L, vb, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]; obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma sc : Cl vc ⊆ Qs := by
  intro x hx
  simp only [Cl, L, vc, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma exa : Qs ∩ Ex va =
    (Qs ∩ Op [(0,-1,7/10)] ∪ Qs ∩ Op [(-1,-1,6/5)]) ∪ Qs ∩ Op [(-1,4,-4/5)] := by
  ext x
  by_cases hq : x ∈ Qs
  · obtain ⟨q1, q2, q3, q4⟩ := (mem_Qs x).1 hq
    simp only [Set.mem_inter_iff, Set.mem_union, hq, true_and, Ex, Op, L, va, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left]
    constructor
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exfalso; linarith)
        | (exact Or.inl (Or.inl (by linarith)))
        | (exact Or.inl (Or.inr (by linarith)))
        | (exact Or.inr (by linarith))
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exact Or.inl (by linarith))
        | (exact Or.inr (Or.inl (by linarith)))
        | (exact Or.inr (Or.inr (Or.inl (by linarith))))
        | (exact Or.inr (Or.inr (Or.inr (by linarith))))
  · simp [hq]

lemma exb : Qs ∩ Ex vb =
    (Qs ∩ Op [(0,-1,7/10)] ∪ Qs ∩ Op [(1,-1,1/5)]) ∪ Qs ∩ Op [(1,4,-9/5)] := by
  ext x
  by_cases hq : x ∈ Qs
  · obtain ⟨q1, q2, q3, q4⟩ := (mem_Qs x).1 hq
    simp only [Set.mem_inter_iff, Set.mem_union, hq, true_and, Ex, Op, L, vb, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left]
    constructor
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exfalso; linarith)
        | (exact Or.inl (Or.inl (by linarith)))
        | (exact Or.inl (Or.inr (by linarith)))
        | (exact Or.inr (by linarith))
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exact Or.inl (by linarith))
        | (exact Or.inr (Or.inl (by linarith)))
        | (exact Or.inr (Or.inr (Or.inl (by linarith))))
        | (exact Or.inr (Or.inr (Or.inr (by linarith))))
  · simp [hq]

lemma exc : Qs ∩ Ex vc =
    (Qs ∩ Op [(1,-1,1/5)] ∪ Qs ∩ Op [(0,-1,2/5)]) ∪ Qs ∩ Op [(-1,-1,6/5)] := by
  ext x
  by_cases hq : x ∈ Qs
  · obtain ⟨q1, q2, q3, q4⟩ := (mem_Qs x).1 hq
    simp only [Set.mem_inter_iff, Set.mem_union, hq, true_and, Ex, Op, L, vc, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left]
    constructor
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exfalso; linarith)
        | (exact Or.inl (Or.inl (by linarith)))
        | (exact Or.inl (Or.inr (by linarith)))
        | (exact Or.inr (by linarith))
    · intro h
      casesm* _ ∨ _
      all_goals first
        | (exact Or.inl (by linarith))
        | (exact Or.inr (Or.inl (by linarith)))
        | (exact Or.inr (Or.inr (Or.inl (by linarith))))
        | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
        | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
  · simp [hq]

lemma pt_mem (a b : ℝ) (w : ℝ × ℝ × ℝ) (h1 : 0 ≤ a) (h2 : a ≤ 1) (h3 : 0 ≤ b) (h4 : b ≤ 1)
    (h : w.1 * a + w.2.1 * b + w.2.2 < 0) : mk a b ∈ Qs ∩ Op [w] := by
  refine ⟨mem_mk_Qs a b h1 h2 h3 h4, ?_⟩
  simp [Op, L, mk]; exact h

lemma conn_a : IsConnected (Qs ∩ Ex va) := by
  rw [exa]
  apply conn3 _ _ _ (mk (9/10) (9/10)) (mk (19/20) (3/10))
  all_goals (apply pt_mem <;> norm_num)

lemma conn_b : IsConnected (Qs ∩ Ex vb) := by
  rw [exb]
  apply conn3 _ _ _ (mk (1/10) (9/10)) (mk (1/20) (3/10))
  all_goals (apply pt_mem <;> norm_num)

lemma conn_c : IsConnected (Qs ∩ Ex vc) := by
  rw [exc]
  apply conn3 _ _ _ (mk (1/10) (9/10)) (mk (9/10) (9/10))
  all_goals (apply pt_mem <;> norm_num)


noncomputable def w1 : List (ℝ × ℝ × ℝ) := [(1,-4,4/5), (-1,-4,9/5), (0,1,-2/5)]
noncomputable def w2 : List (ℝ × ℝ × ℝ) := [(0,-1,2/5), (-1,1,-1/5), (1,1,-6/5)]
noncomputable def w3 : List (ℝ × ℝ × ℝ) := [(1,-4,4/5), (-1,1,-1/5), (1,4,-9/5)]
noncomputable def w4 : List (ℝ × ℝ × ℝ) := [(-1,0,0), (0,1,-7/10), (1,-1,1/5)]
noncomputable def w5 : List (ℝ × ℝ × ℝ) := [(-1,-4,9/5), (1,1,-6/5), (-1,4,-4/5)]
noncomputable def w6 : List (ℝ × ℝ × ℝ) := [(1,0,-1), (0,1,-7/10), (-1,-1,6/5)]
noncomputable def w7 : List (ℝ × ℝ × ℝ) := [(0,-1,0), (-1,0,0), (1,0,-1), (-1,4,-4/5), (1,4,-9/5)]
noncomputable def w8 : List (ℝ × ℝ × ℝ) := [(0,-1,7/10)]

lemma reg1 : ∀ x ∈ Qs, x ∈ Op va ∩ (Op vb ∩ Op vc) ↔ x ∈ Op w1 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w1, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg2 : ∀ x ∈ Qs, x ∈ Op va ∩ (Op vb ∩ Ex vc) ↔ x ∈ Op w2 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w2, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg3 : ∀ x ∈ Qs, x ∈ Op va ∩ (Ex vb ∩ Op vc) ↔ x ∈ Op w3 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w3, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg4 : ∀ x ∈ Qs, x ∈ Op va ∩ (Ex vb ∩ Ex vc) ↔ x ∈ Op w4 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w4, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg5 : ∀ x ∈ Qs, x ∈ Ex va ∩ (Op vb ∩ Op vc) ↔ x ∈ Op w5 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w5, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg6 : ∀ x ∈ Qs, x ∈ Ex va ∩ (Op vb ∩ Ex vc) ↔ x ∈ Op w6 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w6, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg7 : ∀ x ∈ Qs, x ∈ Ex va ∩ (Ex vb ∩ Op vc) ↔ x ∈ Op w7 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w7, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals (constructorm* _ ∧ _ <;> linarith)
  · intro h
    casesm* _ ∧ _
    constructorm* _ ∧ _
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

lemma reg8 : ∀ x ∈ Qs, x ∈ Ex va ∩ (Ex vb ∩ Ex vc) ↔ x ∈ Op w8 := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Set.mem_inter_iff, Op, Ex, L, va, vb, vc, w8, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    casesm* _ ∧ _, _ ∨ _
    all_goals linarith
  · intro h
    refine ⟨Or.inr (Or.inl (by linarith)), Or.inr (Or.inl (by linarith)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))⟩

lemma c1 : mk (1/2) (9/25) ∈ Op w1 := by simp [Op, w1, L, mk]; norm_num

lemma s1 : Op w1 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w1, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c2 : mk (1/2) (1/2) ∈ Op w2 := by simp [Op, w2, L, mk]; norm_num

lemma s2 : Op w2 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w2, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c3 : mk (1/5) (3/10) ∈ Op w3 := by simp [Op, w3, L, mk]; norm_num

lemma s3 : Op w3 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c4 : mk (1/10) (1/2) ∈ Op w4 := by simp [Op, w4, L, mk]; norm_num

lemma s4 : Op w4 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c5 : mk (4/5) (3/10) ∈ Op w5 := by simp [Op, w5, L, mk]; norm_num

lemma s5 : Op w5 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w5, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c6 : mk (9/10) (1/2) ∈ Op w6 := by simp [Op, w6, L, mk]; norm_num

lemma s6 : Op w6 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w6, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma c7 : mk (1/2) (1/10) ∈ Op w7 := by simp [Op, w7, L, mk]; norm_num

lemma s7 : Op w7 ⊆ Qs := by
  intro x hx
  simp only [Op, L, w7, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

noncomputable def vK : List (ℝ × ℝ × ℝ) := [(-1,0,0),(1,0,-1),(0,-1,0),(0,1,-7/10)]

lemma cK : mk (1/2) (3/10) ∈ Op vK := by simp [Op, vK, L, mk]; norm_num

lemma sK : Cl vK ⊆ Qs := by
  intro x hx
  simp only [Cl, L, vK, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hx
  rw [mem_Qs]
  casesm* _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma k8 : ∀ x ∈ Qs, x ∈ Op w8 ↔ x ∈ Ex vK := by
  intro x hx
  rw [mem_Qs] at hx
  obtain ⟨q1, q2, q3, q4⟩ := hx
  simp only [Op, Ex, L, w8, vK, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    all_goals first
      | linarith
      | (exact Or.inl (by linarith))
      | (exact Or.inr (Or.inl (by linarith)))
      | (exact Or.inr (Or.inr (Or.inl (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (by linarith))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
  · intro h
    casesm* _ ∨ _ <;> linarith

lemma connK : IsConnected (Qs ∩ Ex vK) := by
  have e : Qs ∩ Ex vK = Qs ∩ Op w8 := by
    ext x
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, (k8 x hq).2 h⟩
    · rintro ⟨hq, h⟩; exact ⟨hq, (k8 x hq).1 h⟩
  rw [e]
  refine ⟨⟨mk (1/2) (9/10), mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ((convex_Cl Qv).inter (convex_Op w8)).isPreconnected⟩
  simp [Op, w8, L, mk]; norm_num

lemma twoSides_symm {X : Type*} [TopologicalSpace X] {S U W : Set X}
    (h : OMA.S_arxiv_2206_03323.TwoSides S U W) : OMA.S_arxiv_2206_03323.TwoSides S W U := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h4, h3, h5.symm, by rw [Set.union_comm]; exact h6⟩

lemma reg8good (C : Chart Z) :
    IsConnected (C.p ⁻¹' Op w8) ∧ OMA.S_arxiv_2206_03323.IsRegionShape 2 (C.p ⁻¹' Op w8) := by
  have e : C.p ⁻¹' Op w8 = C.p ⁻¹' (Qs ∩ Ex vK) :=
    C.pre_congr (fun x hx => ⟨fun h => ⟨hx, (k8 x hx).1 h⟩, fun h => (k8 x hx).2 h.2⟩)
  constructor
  · rw [e]; exact C.conn _ Set.inter_subset_left connK
  · right
    refine ⟨chartCube.p ⁻¹' Ex vK, ?_, ?_⟩
    · obtain ⟨hS, hT⟩ := chartPoly chartCube vK _ cK sK connK
      exact ⟨_, _, hS, twoSides_symm hT⟩
    · rw [e, chartCube.pre_inter (Ex vK)]
      exact ⟨(C.homeo _ Set.inter_subset_left).trans (chartCube.homeo _ Set.inter_subset_left).symm⟩

noncomputable def vsOf : Fin 3 → List (ℝ × ℝ × ℝ) := ![va, vb, vc]
noncomputable def sideSet (i : Fin 3) (b : Bool) : Set E2 := if b then Ex (vsOf i) else Op (vsOf i)
def surfs (C : Chart Z) (i : Fin 3) : Set Z := C.p ⁻¹' Fr (vsOf i)
def sds (C : Chart Z) (i : Fin 3) (b : Bool) : Set Z := C.p ⁻¹' sideSet i b

lemma ss0f : sideSet 0 false = Op va := rfl
lemma ss0t : sideSet 0 true = Ex va := rfl
lemma ss1f : sideSet 1 false = Op vb := rfl
lemma ss1t : sideSet 1 true = Ex vb := rfl
lemma ss2f : sideSet 2 false = Op vc := rfl
lemma ss2t : sideSet 2 true = Ex vc := rfl

lemma biInter3 {α : Type*} (f : Fin 3 → Set α) :
    ⋂ i ∈ (Finset.univ : Finset (Fin 3)), f i = f 0 ∩ (f 1 ∩ f 2) := by
  ext z; simp [Fin.forall_fin_succ]

lemma hsurf (C : Chart Z) : ∀ i, OMA.S_arxiv_2206_03323.IsSurface 2 (surfs C i) ∧
    OMA.S_arxiv_2206_03323.TwoSides (surfs C i) (sds C i false) (sds C i true) := by
  have h0 := chartPoly C va _ ca sa conn_a
  have h1 := chartPoly C vb _ cb sb conn_b
  have h2 := chartPoly C vc _ cc sc conn_c
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma venn (C : Chart Z) : OMA.S_arxiv_2206_03323.HasVennRegions 2 (sds C) Finset.univ := by
  intro signs
  dsimp only
  rw [biInter3]
  simp only [sds, ← Set.preimage_inter]
  cases h0 : signs 0 <;> cases h1 : signs 1 <;> cases h2 : signs 2 <;>
    simp only [ss0f, ss0t, ss1f, ss1t, ss2f, ss2t]
  · rw [C.pre_congr reg1]; exact goodReg C w1 _ c1 s1
  · rw [C.pre_congr reg2]; exact goodReg C w2 _ c2 s2
  · rw [C.pre_congr reg3]; exact goodReg C w3 _ c3 s3
  · rw [C.pre_congr reg4]; exact goodReg C w4 _ c4 s4
  · rw [C.pre_congr reg5]; exact goodReg C w5 _ c5 s5
  · rw [C.pre_congr reg6]; exact goodReg C w6 _ c6 s6
  · rw [C.pre_congr reg7]; exact goodReg C w7 _ c7 s7
  · rw [C.pre_congr reg8]; exact reg8good C

lemma inter_cases (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
    s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = Finset.univ := by
  revert s; decide

lemma mk_ne (a b c d : ℝ) (h : b ≠ d) : mk a b ≠ mk c d := by
  intro e
  have := congrArg (fun y : E2 => y 1) e
  simp [mk] at this
  exact h this

lemma hinter (C : Chart Z) : ∀ s : Finset (Fin 3), 2 ≤ s.card →
    OMA.S_arxiv_2206_03323.IsFiniteUnionOfSurfaces (2 + 1 - s.card) (⋂ i ∈ s, surfs C i) := by
  intro s hs
  rcases inter_cases s hs with rfl | rfl | rfl | rfl
  · have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [hc]
    refine ⟨{C.p ⁻¹' {mk (1/2) (7/10), mk (1/2) (13/40)}}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact chart_two_pt C _ _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (mk_ne _ _ _ _ (by norm_num))
    · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.set_biInter_insert,
        Finset.set_biInter_singleton, Set.iInter_iInter_eq_left]
      exact (Set.preimage_inter).symm.trans (C.pre_congr frab)
  · have hc : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hc]
    refine ⟨{C.p ⁻¹' {mk 0 (1/5), mk (4/5) (2/5)}}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact chart_two_pt C _ _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (mk_ne _ _ _ _ (by norm_num))
    · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.set_biInter_insert,
        Finset.set_biInter_singleton, Set.iInter_iInter_eq_left]
      exact (Set.preimage_inter).symm.trans (C.pre_congr frac)
  · have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hc]
    refine ⟨{C.p ⁻¹' {mk (1/5) (2/5), mk 1 (1/5)}}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact chart_two_pt C _ _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (mk_ne _ _ _ _ (by norm_num))
    · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.set_biInter_insert,
        Finset.set_biInter_singleton, Set.iInter_iInter_eq_left]
      exact (Set.preimage_inter).symm.trans (C.pre_congr frbc)
  · have hc : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [hc]
    refine ⟨∅, by simp, ?_⟩
    rw [biInter3]
    ext z
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
      iff_false]
    exact frabc (C.p z) (C.hpQ z)

lemma Chart.r_mem (C : Chart Z) (m : E2) (hm : m ∈ Qs) (A : Set E2) (h : m ∈ A) : C.r m ∈ C.p ⁻¹' A := by
  rw [Set.mem_preimage, C.hpr m hm]; exact h

lemma pair_bad (C : Chart Z) : ¬ IsConnected (⋂ i ∈ ({0, 1} : Finset (Fin 3)), sds C i true) := by
  simp only [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.mem_singleton,
    Set.iInter_iInter_eq_left, sds, ss0t, ss1t]
  rintro ⟨-, hpc⟩
  have key : ∀ z ∈ C.p ⁻¹' Ex va ∩ C.p ⁻¹' Ex vb, (C.p z) 1 ≠ 1/2 := by
    rintro z ⟨ha, hb⟩ heq
    obtain ⟨q1, q2, q3, q4⟩ := (mem_Qs _).1 (C.hpQ z)
    simp only [Set.mem_preimage, Ex, L, va, vb, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left] at ha hb
    casesm* _ ∨ _ <;> linarith
  have hcont : Continuous (fun x : E2 => x 1) := by fun_prop
  obtain ⟨z, -, hu, hv⟩ := hpc (C.p ⁻¹' {x | 1/2 < x 1}) (C.p ⁻¹' {x | x 1 < 1/2})
    ((isOpen_lt continuous_const hcont).preimage C.hp) ((isOpen_lt hcont continuous_const).preimage C.hp)
    (fun z hz => by
      rcases lt_or_gt_of_ne (key z hz) with h | h
      · exact Or.inr h
      · exact Or.inl h)
    ⟨C.r (mk (1/2) (9/10)), ⟨C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [Ex, va, L, mk]; norm_num),
      C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [Ex, vb, L, mk]; norm_num)⟩,
      C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [mk]; norm_num)⟩
    ⟨C.r (mk (1/2) (1/10)), ⟨C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [Ex, va, L, mk]; norm_num),
      C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [Ex, vb, L, mk]; norm_num)⟩,
      C.r_mem _ (mem_mk_Qs _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
        (by simp [mk]; norm_num)⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu hv
  linarith

end OMA.Aux2206

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_03323.main) := by
  intro h
  have H := h 2 3 (ULift (OMA.S_arxiv_2206_03323.Cube 2)) (OMA.Aux2206.surfs OMA.Aux2206.chartU)
    (OMA.Aux2206.sds OMA.Aux2206.chartU) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨Homeomorph.ulift⟩) (OMA.Aux2206.hsurf _) (OMA.Aux2206.hinter _) (OMA.Aux2206.venn _)
    {0, 1} ⟨0, by simp⟩
  exact OMA.Aux2206.pair_bad _ (H (fun _ => true)).1
