import OMAStatements.S_mo_111585

namespace Mo111585Proof

open OMA.S_mo_111585

section GradedSetup

variable {R : Type} [CommRing R] (A : ℤ → AddSubgroup R) [GradedRing A]

/-- Projection onto the degree-`n` homogeneous component `A n`. -/
private noncomputable def proj (n : ℤ) (r : R) : A n :=
  DirectSum.decomposeAddEquiv A r n

private lemma proj_add (n : ℤ) (r s : R) : proj A n (r + s) = proj A n r + proj A n s := by
  unfold proj
  rw [map_add, DirectSum.add_apply]

private lemma proj_zero (n : ℤ) : proj A n 0 = 0 := by
  unfold proj
  rw [map_zero, DirectSum.zero_apply]

private lemma proj_sum {ι : Type*} (s : Finset ι) (f : ι → R) (n : ℤ) :
    proj A n (∑ i ∈ s, f i) = ∑ i ∈ s, proj A n (f i) := by
  unfold proj
  rw [map_sum]
  exact DFinsupp.finsetSum_apply s (fun i => DirectSum.decomposeAddEquiv A (f i)) n

private lemma proj_of_mem {n : ℤ} {r : R} (hr : r ∈ A n) : (proj A n r : R) = r := by
  change (DirectSum.decompose A r n : R) = r
  rw [DirectSum.decompose_of_mem A hr]
  simp

private lemma proj_of_mem_ne {n k : ℤ} {r : R} (hr : r ∈ A k) (hne : k ≠ n) :
    proj A n r = 0 := by
  apply Subtype.ext
  change (DirectSum.decompose A r n : R) = 0
  rw [DirectSum.decompose_of_mem_ne A hr hne]

private lemma proj_mul_homog {n k : ℤ} (r : R) {x : R} (hx : x ∈ A k) :
    (proj A n (r * x) : R) = (proj A (n - k) r : R) * x := by
  classical
  have hr : r = ∑ i ∈ (DirectSum.decompose A r).support, (DirectSum.decompose A r i : R) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose A r]
  conv_lhs => rw [hr, Finset.sum_mul]
  rw [proj_sum, AddSubmonoidClass.coe_finsetSum]
  by_cases hmem : n - k ∈ (DirectSum.decompose A r).support
  · rw [Finset.sum_eq_single (n - k)]
    · have hmul_mem : (DirectSum.decompose A r (n - k) : R) * x ∈ A n := by
        have h1 := SetLike.mul_mem_graded (DirectSum.decompose A r (n - k)).2 hx
        have hdeg : (n - k) + k = n := sub_add_cancel n k
        rwa [hdeg] at h1
      rw [proj_of_mem A hmul_mem]
      rfl
    · intro i _ hne
      have hmul_mem : (DirectSum.decompose A r i : R) * x ∈ A (i + k) :=
        SetLike.mul_mem_graded (DirectSum.decompose A r i).2 hx
      have hne' : i + k ≠ n := fun h => hne (by linarith)
      rw [proj_of_mem_ne A hmul_mem hne']
      rfl
    · intro habs; exact absurd hmem habs
  · have hzero : proj A (n - k) r = 0 := by
      change DirectSum.decompose A r (n - k) = 0
      exact DFinsupp.notMem_support_iff.mp hmem
    rw [hzero, ZeroMemClass.coe_zero, zero_mul]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hne : i ≠ n - k := fun h => hmem (h ▸ hi)
    have hmul_mem : (DirectSum.decompose A r i : R) * x ∈ A (i + k) :=
      SetLike.mul_mem_graded (DirectSum.decompose A r i).2 hx
    have hne' : i + k ≠ n := fun h => hne (by linarith)
    rw [proj_of_mem_ne A hmul_mem hne']
    rfl

private lemma isHomogeneous_span (S : Set R) (hS : ∀ x ∈ S, ∃ d : ℤ, x ∈ A d) :
    (Ideal.span S).IsHomogeneous A := by
  intro n r hr
  change (proj A n r : R) ∈ Ideal.span S
  rw [Submodule.mem_span_set] at hr
  obtain ⟨c, hc_supp, rfl⟩ := hr
  rw [Finsupp.sum, proj_sum, AddSubmonoidClass.coe_finsetSum]
  refine Ideal.sum_mem _ (fun y hy => ?_)
  obtain ⟨d, hd⟩ := hS y (hc_supp hy)
  rw [smul_eq_mul, proj_mul_homog A (c y) hd]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hc_supp hy))

/-- `A n` as an `A 0`-module via multiplication in `R`. -/
private local instance moduleA0 (n : ℤ) : Module (A 0) (A n) where
  smul a x := ⟨(a : R) * (x : R), by
    have h := SetLike.mul_mem_graded a.2 x.2
    simpa only [zero_add] using h⟩
  one_smul x := Subtype.ext (one_mul (x : R))
  mul_smul a b x := Subtype.ext (mul_assoc (a : R) (b : R) (x : R))
  smul_zero a := Subtype.ext (mul_zero (a : R))
  smul_add a x y := Subtype.ext (mul_add (a : R) (x : R) (y : R))
  add_smul a b x := Subtype.ext (add_mul (a : R) (b : R) (x : R))
  zero_smul x := Subtype.ext (zero_mul (x : R))

private lemma smul_A0_coe {n : ℤ} (a : A 0) (x : A n) :
    ((a • x : A n) : R) = (a : R) * (x : R) := rfl

/-- If an ideal `Ideal.span T` is finitely generated, then a finite subset of `T` spans it. -/
private lemma exists_finset_subset_span {T : Set R} (hfg : (Ideal.span T).FG) :
    ∃ S : Finset R, (S : Set R) ⊆ T ∧ Ideal.span (S : Set R) = Ideal.span T := by
  classical
  obtain ⟨G, hG⟩ := hfg
  have hmem : ∀ g ∈ G, ∃ s : Finset R, (s : Set R) ⊆ T ∧ g ∈ Ideal.span (s : Set R) := by
    intro g hg
    have hgT : g ∈ Ideal.span T := by rw [← hG]; exact Ideal.subset_span hg
    rw [Submodule.mem_span_set] at hgT
    obtain ⟨c, hc_supp, rfl⟩ := hgT
    refine ⟨c.support, fun y hy => hc_supp hy, ?_⟩
    exact Ideal.sum_mem _ (fun y hy => Ideal.mul_mem_left _ _ (Ideal.subset_span hy))
  choose f hf_sub hf_mem using fun g : G => hmem g.1 g.2
  refine ⟨G.attach.biUnion f, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨g, _, hgx⟩ := hx
    exact hf_sub g hgx
  · refine le_antisymm (Ideal.span_mono ?_) ?_
    · intro x hx
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨g, _, hgx⟩ := hx
      exact hf_sub g hgx
    · rw [← hG, Ideal.span_le]
      intro g hg
      have hsub : (f ⟨g, hg⟩ : Set R) ⊆ (G.attach.biUnion f : Set R) := by
        intro x hx
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
        exact ⟨⟨g, hg⟩, Finset.mem_attach _ _, hx⟩
      exact Ideal.span_mono hsub (hf_mem ⟨g, hg⟩)

/-- `A 0` is a Noetherian ring whenever `R` is Noetherian. -/
private lemma isNoetherianRing_A0 [IsNoetherianRing R] : IsNoetherianRing (A 0) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  set IR : Ideal R := Ideal.map (algebraMap (A 0) R) I
  have hfg : IR.FG := IsNoetherian.noetherian IR
  obtain ⟨S, hS_sub, hS_span⟩ := exists_finset_subset_span (T := (algebraMap (A 0) R) '' (I : Set (A 0))) hfg
  choose lift hlift_mem hlift_eq using fun s : S => hS_sub s.2
  refine ⟨Finset.univ.image (fun s : S => lift s), ?_⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro a ha
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
    obtain ⟨s, rfl⟩ := ha
    exact hlift_mem s
  · intro a ha
    have haIR : (a : R) ∈ IR := Ideal.mem_map_of_mem _ ha
    change (a : R) ∈ Ideal.span ((algebraMap (A 0) R) '' (I : Set (A 0))) at haIR
    rw [← hS_span, Submodule.mem_span_finset] at haIR
    obtain ⟨c, _, hc⟩ := haIR
    have hproj := congr_arg (proj A 0) hc
    rw [proj_sum] at hproj
    have ha_eq : a = ∑ s : S, proj A 0 (c s.1) * lift s := by
      apply Subtype.ext
      have h1 : (proj A 0 (a : R) : R) = (a : R) := proj_of_mem A a.2
      rw [← h1, ← hproj, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      rw [← Finset.sum_attach S (fun s => (proj A 0 (c s • s) : R))]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have hs_eq : (s : R) = (lift s : R) := (hlift_eq s).symm
      rw [smul_eq_mul, hs_eq, proj_mul_homog A (c (lift s : R)) (lift s).2, sub_self]
      rfl
    rw [ha_eq]
    refine Ideal.sum_mem _ (fun s _ => ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))

/-- Every homogeneous component `A n` is a finitely generated `A 0`-module. -/
private lemma moduleFinite_An [IsNoetherianRing R] (n : ℤ) :
    letI := moduleA0 A n
    Module.Finite (A 0) (A n) := by
  classical
  let := moduleA0 A n
  set In : Ideal R := Ideal.span (A n : Set R)
  have hfg : In.FG := IsNoetherian.noetherian In
  obtain ⟨S, hS_sub, hS_span⟩ := exists_finset_subset_span hfg
  let T : Finset (A n) := S.attach.image (fun s => ⟨s.1, hS_sub s.2⟩)
  rw [Module.finite_def]
  refine ⟨T, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hxIn : (x : R) ∈ Ideal.span (A n : Set R) := Ideal.subset_span x.2
  rw [← hS_span, Submodule.mem_span_finset] at hxIn
  obtain ⟨c, _, hc⟩ := hxIn
  have hproj := congr_arg (proj A n) hc
  rw [proj_sum] at hproj
  have hx_eq : x = ∑ s ∈ S.attach, proj A 0 (c s.1) • (⟨s.1, hS_sub s.2⟩ : A n) := by
    apply Subtype.ext
    have h1 : (proj A n (x : R) : R) = (x : R) := proj_of_mem A x.2
    rw [← h1, ← hproj, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    rw [← Finset.sum_attach S (fun s => (proj A n (c s • s) : R))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [smul_eq_mul, proj_mul_homog A (c s.1) (hS_sub s.2), sub_self, smul_A0_coe]
  rw [hx_eq]
  refine Submodule.sum_mem _ (fun s _ => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩))

/-- In a `*local` ring `(R, m)`, every element of `A 0 \ m₀` is a unit in `A 0` (and in `R`). -/
private lemma isUnit_of_notMem_m0 (m : Ideal R) (hloc : IsStarLocal A m) {a : A 0}
    (ha : a ∉ m.comap (algebraMap (A 0) R)) : IsUnit a := by
  have ha_notm : (a : R) ∉ m := ha
  set I : Ideal R := Ideal.span {(a : R)}
  have hI_hom : I.IsHomogeneous A := by
    refine isHomogeneous_span A {(a : R)} ?_
    rintro x rfl
    exact ⟨0, a.2⟩
  have hI_top : I = ⊤ := by
    by_contra hne
    have hle : I ≤ m := hloc.2.2 I hI_hom hne
    exact ha_notm (hle (Ideal.subset_span rfl))
  have h1 : (1 : R) ∈ I := hI_top ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  have h1mem : (1 : R) ∈ A 0 := SetLike.one_mem_graded A
  have hinv : a * proj A 0 r = 1 := by
    apply Subtype.ext
    change (a : R) * (proj A 0 r : R) = (1 : R)
    have hmul : (proj A 0 (r * (a : R)) : R) = (proj A 0 r : R) * (a : R) := by
      have h := proj_mul_homog A (n := 0) r a.2
      rwa [sub_zero] at h
    rw [mul_comm, ← hmul, mul_comm r (a : R), ← hr, proj_of_mem A h1mem]
  exact isUnit_iff_exists_inv.mpr ⟨proj A 0 r, hinv⟩

/-- `A 0` is a local ring with maximal ideal `m₀ = m.comap (algebraMap (A 0) R)`. -/
private lemma isLocalRing_A0 (m : Ideal R) (hloc : IsStarLocal A m) : IsLocalRing (A 0) := by
  set m0 := m.comap (algebraMap (A 0) R)
  have hm0_ne : m0 ≠ ⊤ := by
    intro htop
    have h1 : (1 : A 0) ∈ m0 := htop ▸ Submodule.mem_top
    have h1R : (1 : R) ∈ m := h1
    exact hloc.2.1 (Ideal.eq_top_of_isUnit_mem m h1R isUnit_one)
  have : Nontrivial (A 0) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : (1 : A 0) ∈ m0 := h ▸ m0.zero_mem
    exact hloc.2.1 (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  refine IsLocalRing.of_nonunits_add (fun {a b} ha hb => ?_)
  have ha_m : a ∈ m0 := by by_contra h; exact ha (isUnit_of_notMem_m0 A m hloc h)
  have hb_m : b ∈ m0 := by by_contra h; exact hb (isUnit_of_notMem_m0 A m hloc h)
  intro hu
  have hsum : a + b ∈ m0 := m0.add_mem ha_m hb_m
  exact hm0_ne (Ideal.eq_top_of_isUnit_mem m0 hsum hu)

/-! ### Graded Nakayama's Lemma and Artin-Rees intersection theorem -/

private lemma graded_nakayama [IsNoetherianRing R] (m : Ideal R) (hloc : IsStarLocal A m)
    {K J : Ideal R} (hK_hom : K.IsHomogeneous A) (hJ_hom : J.IsHomogeneous A)
    (hle : K ≤ m * K ⊔ J) : K ≤ J := by
  classical
  obtain ⟨S0, hS0_span⟩ := IsNoetherian.noetherian K
  let homComps : Finset R := S0.biUnion (fun s =>
    (DirectSum.decompose A s).support.image (fun d => (DirectSum.decompose A s d : R)))
  have hhom_mem : ∀ x ∈ homComps, x ∈ K ∧ ∃ d : ℤ, x ∈ A d := by
    intro x hx
    simp only [homComps, Finset.mem_biUnion, Finset.mem_image, DFinsupp.mem_support_iff] at hx
    obtain ⟨s, hs, d, _, rfl⟩ := hx
    have hsK : s ∈ K := by rw [← hS0_span]; exact Ideal.subset_span hs
    exact ⟨hK_hom d hsK, d, (DirectSum.decompose A s d).2⟩
  have hhom_span : Ideal.span (homComps : Set R) = K := by
    refine le_antisymm (Ideal.span_le.mpr (fun x hx => (hhom_mem x hx).1)) ?_
    rw [← hS0_span, Ideal.span_le]
    intro s hs
    have hs_sum : s = ∑ d ∈ (DirectSum.decompose A s).support, (DirectSum.decompose A s d : R) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose A s]
    rw [hs_sum]
    refine Ideal.sum_mem _ (fun d hd => Ideal.subset_span ?_)
    simp only [homComps, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.coe_image,
      Set.mem_image]
    exact ⟨s, hs, d, hd, rfl⟩
  let gens : List R := homComps.toList
  set r := gens.length
  let x : Fin r → R := fun i => gens.get i
  have hx_mem : ∀ i : Fin r, x i ∈ homComps := fun i =>
    Finset.mem_toList.mp (List.get_mem gens i)
  have hx_deg : ∀ i : Fin r, ∃ d : ℤ, x i ∈ A d := fun i => (hhom_mem _ (hx_mem i)).2
  choose deg hdeg using hx_deg
  have hx_span : Ideal.span (Set.range x) = K := by
    rw [← hhom_span]
    congr 1
    ext y
    simp only [Set.mem_range, x, Finset.mem_coe, ← Finset.mem_toList]
    constructor
    · rintro ⟨i, rfl⟩; exact List.get_mem gens i
    · intro hy; obtain ⟨i, hi⟩ := List.mem_iff_get.mp hy; exact ⟨i, hi⟩
  have hrep : ∀ i : Fin r, ∃ a : Fin r → R,
      (∀ j, a j ∈ m ∧ a j ∈ A (deg i - deg j)) ∧
      x i - ∑ j : Fin r, a j * x j ∈ J := by
    intro i
    have hxi : x i ∈ m * K ⊔ J := hle ((hhom_mem _ (hx_mem i)).1)
    rw [Submodule.mem_sup] at hxi
    obtain ⟨u, hu, v, hv, huv⟩ := hxi
    have hu_sum : ∃ c : Fin r → R, (∀ j, c j ∈ m) ∧ u = ∑ j : Fin r, c j * x j := by
      let T : Ideal R :=
        { carrier := {w : R | ∃ c : Fin r → R, (∀ j, c j ∈ m) ∧ w = ∑ j : Fin r, c j * x j}
          add_mem' := by
            rintro _ _ ⟨c1, hc1, rfl⟩ ⟨c2, hc2, rfl⟩
            exact ⟨fun j => c1 j + c2 j, fun j => m.add_mem (hc1 j) (hc2 j),
              by simp only [add_mul, Finset.sum_add_distrib]⟩
          zero_mem' := ⟨fun _ => 0, fun _ => m.zero_mem, by simp⟩
          smul_mem' := by
            rintro s _ ⟨c, hc, rfl⟩
            exact ⟨fun j => s * c j, fun j => m.mul_mem_left s (hc j),
              by simp only [smul_eq_mul, Finset.mul_sum, mul_assoc]⟩ }
      have hsub : m * K ≤ T := by
        rw [← hx_span, Ideal.mul_le]
        intro a ha b hb
        refine Submodule.span_induction (p := fun b _ => a * b ∈ T)
          (fun y hy => ?_)
          ⟨fun _ => 0, fun _ => m.zero_mem, by simp⟩
          (fun y1 y2 _ _ h1 h2 => by rw [mul_add]; exact T.add_mem h1 h2)
          (fun s y _ h1 => by
            rw [smul_eq_mul, mul_left_comm]
            exact T.mul_mem_left s h1)
          hb
        obtain ⟨j, rfl⟩ := hy
        refine ⟨fun k => if k = j then a else 0,
          fun k => by dsimp only; split_ifs <;> [exact ha; exact m.zero_mem], ?_⟩
        simp
      exact hsub hu
    obtain ⟨c, hc_mem, rfl⟩ := hu_sum
    refine ⟨fun j => (proj A (deg i - deg j) (c j) : R), fun j => ?_, ?_⟩
    · exact ⟨hloc.1 (deg i - deg j) (hc_mem j), (proj A (deg i - deg j) (c j)).2⟩
    · have hproj := congr_arg (fun z => (proj A (deg i) z : R)) huv
      rw [proj_add, AddSubgroup.coe_add, proj_of_mem A (hdeg i)] at hproj
      have hsum_proj : (proj A (deg i) (∑ j : Fin r, c j * x j) : R) =
          ∑ j : Fin r, (proj A (deg i - deg j) (c j) : R) * x j := by
        rw [proj_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl (fun j _ => proj_mul_homog A (c j) (hdeg j))
      rw [hsum_proj] at hproj
      have hv_proj : (proj A (deg i) v : R) ∈ J := hJ_hom (deg i) hv
      have heq : x i - ∑ j : Fin r, (proj A (deg i - deg j) (c j) : R) * x j =
          (proj A (deg i) v : R) := by
        rw [← hproj]; ring
      rw [heq]
      exact hv_proj
  choose a ha_prop ha_memJ using hrep
  let M : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => (1 : Matrix (Fin r) (Fin r) R) i j - a i j
  have hM_deg : ∀ i j : Fin r, M i j ∈ A (deg i - deg j) := by
    intro i j
    simp only [M, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      rw [sub_self]
      have hai : a i i ∈ A 0 := by simpa only [sub_self] using (ha_prop i i).2
      exact (A 0).sub_mem (SetLike.one_mem_graded A) hai
    · rw [zero_sub]
      exact (A (deg i - deg j)).neg_mem (ha_prop i j).2
  have hdet_mem_A0 : M.det ∈ A 0 := by
    rw [Matrix.det_apply]
    refine (A 0).sum_mem (fun σ _ => ?_)
    have hprod_mem : ∀ s : Finset (Fin r),
        ∏ i ∈ s, M (σ i) i ∈ A (∑ i ∈ s, (deg (σ i) - deg i)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact SetLike.one_mem_graded A
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        exact SetLike.mul_mem_graded (hM_deg (σ k) k) ih
    have hsum_zero : ∑ i : Fin r, (deg (σ i) - deg i) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ deg, sub_self]
    have hterm : ∏ i : Fin r, M (σ i) i ∈ A 0 := hsum_zero ▸ hprod_mem Finset.univ
    rw [Units.smul_def, zsmul_eq_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) ∈ A 0 := by
      have h1 : (1 : R) ∈ A 0 := SetLike.one_mem_graded A
      simpa using (A 0).zsmul_mem h1 (Equiv.Perm.sign σ : ℤ)
    have hmul := SetLike.mul_mem_graded hsign hterm
    simpa only [zero_add] using hmul
  have hdet_not_m : M.det ∉ m := by
    have hq : Ideal.Quotient.mk m M.det = 1 := by
      rw [RingHom.map_det]
      have hMq : (Ideal.Quotient.mk m).mapMatrix M = 1 := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_sub]
        have ha0 : Ideal.Quotient.mk m (a i j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (ha_prop i j).1
        rw [ha0, sub_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hMq, Matrix.det_one]
    intro hmem
    have h0 : Ideal.Quotient.mk m M.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hq] at h0
    have h1m : (1 : R) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
      exact h0
    exact hloc.2.1 (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  have hdet_unit : IsUnit M.det := by
    have hu0 : IsUnit (⟨M.det, hdet_mem_A0⟩ : A 0) :=
      isUnit_of_notMem_m0 A m hloc hdet_not_m
    exact hu0.map (algebraMap (A 0) R)
  have hMx_memJ : ∀ i : Fin r, Matrix.mulVec M x i ∈ J := by
    intro i
    have h1 : Matrix.mulVec M x i = x i - ∑ j : Fin r, a i j * x j := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp [Matrix.one_apply]
    rw [h1]
    exact ha_memJ i
  rw [← hx_span, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hmul_J : M.det * x i ∈ J := by
    have h1 : M.det * x i = Matrix.mulVec M.adjugate (Matrix.mulVec M x) i := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    exact J.sum_mem (fun j _ => J.mul_mem_left _ (hMx_memJ j))
  obtain ⟨u, hu⟩ := hdet_unit
  have h2 : x i = (u⁻¹ : Rˣ) * (M.det * x i) := by
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h2]
  exact J.mul_mem_left _ hmul_J

private lemma pow_isHomogeneous {I : Ideal R} (hI : I.IsHomogeneous A) (k : ℕ) :
    (I ^ k).IsHomogeneous A := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    intro d _ _; trivial
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hI

private lemma map_A0_isHomogeneous (I : Ideal (A 0)) :
    (Ideal.map (algebraMap (A 0) R) I).IsHomogeneous A := by
  unfold Ideal.map
  refine isHomogeneous_span A _ ?_
  rintro _ ⟨a, _, rfl⟩
  exact ⟨0, a.2⟩

private lemma iInf_isHomogeneous {ι : Type*} (I : ι → Ideal R)
    (hI : ∀ i, (I i).IsHomogeneous A) : (⨅ i, I i).IsHomogeneous A := by
  intro d x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  exact hI i d (hx i)

private lemma sup_isHomogeneous {I J : Ideal R} (hI : I.IsHomogeneous A) (hJ : J.IsHomogeneous A) :
    (I ⊔ J).IsHomogeneous A := by
  intro d x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  change (proj A d (a + b) : R) ∈ I ⊔ J
  rw [proj_add, AddSubgroup.coe_add]
  exact Submodule.add_mem_sup (hI d ha) (hJ d hb)

/-- Artin-Rees + graded Nakayama: `⨅ k, (m ^ k ⊔ J) = J` for any homogeneous ideal `J`. -/
private lemma iInf_pow_sup_eq [IsNoetherianRing R] (m : Ideal R) (hloc : IsStarLocal A m)
    {J : Ideal R} (hJ_hom : J.IsHomogeneous A) :
    (⨅ k : ℕ, m ^ k ⊔ J) = J := by
  set K : Ideal R := ⨅ k : ℕ, m ^ k ⊔ J
  have hK_hom : K.IsHomogeneous A :=
    iInf_isHomogeneous A _ (fun k => sup_isHomogeneous A (pow_isHomogeneous A hloc.1 k) hJ_hom)
  refine le_antisymm ?_ (le_iInf (fun _ => le_sup_right))
  set q := Ideal.Quotient.mk J
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  set mQ : Ideal (R ⧸ J) := Ideal.map q m
  set KQ : Ideal (R ⧸ J) := Ideal.map q K
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul mQ KQ
  have hKQ_le : ∀ k : ℕ, KQ ≤ mQ ^ k := by
    intro k
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : x ∈ m ^ k ⊔ J := (Submodule.mem_iInf _).mp hx k
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    change q (a + b) ∈ mQ ^ k
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem q ha
  have hAR := hc (c + 1) (Nat.le_succ c)
  have hsub : c + 1 - c = 1 := by omega
  rw [hsub, pow_one] at hAR
  have hinf1 : mQ ^ (c + 1) ⊓ KQ = KQ := inf_eq_right.mpr (hKQ_le (c + 1))
  have hinf2 : mQ ^ c ⊓ KQ = KQ := inf_eq_right.mpr (hKQ_le c)
  have hAR' : KQ = mQ * KQ := by
    have h1 : (mQ ^ (c + 1) • (⊤ : Submodule (R ⧸ J) (R ⧸ J))) = mQ ^ (c + 1) := by
      rw [smul_eq_mul, Ideal.mul_top]
    have h2 : (mQ ^ c • (⊤ : Submodule (R ⧸ J) (R ⧸ J))) = mQ ^ c := by
      rw [smul_eq_mul, Ideal.mul_top]
    rw [h1, h2, hinf1, hinf2, smul_eq_mul] at hAR
    exact hAR
  have hK_le : K ≤ m * K ⊔ J := by
    intro x hx
    have hqx : q x ∈ mQ * KQ := hAR' ▸ Ideal.mem_map_of_mem q hx
    have hmap_mul : mQ * KQ = Ideal.map q (m * K) := (Ideal.map_mul q m K).symm
    rw [hmap_mul] at hqx
    have hpre : x ∈ (Ideal.map q (m * K)).comap q := hqx
    have hcomap : (Ideal.map q (m * K)).comap q = m * K ⊔ J := by
      rw [Ideal.comap_map_of_surjective q hq_surj]
      have hker : Ideal.comap q ⊥ = J := Ideal.mk_ker
      rw [hker]
    rwa [hcomap] at hpre
  exact graded_nakayama A m hloc hK_hom hJ_hom hK_le

/-! ### Cofinality of `{m ^ k ∩ A n}` and `{m₀ ^ j • A n}` via Artinian quotients -/

private lemma map_A0_inter_An (I : Ideal (A 0)) (n : ℤ) :
    letI := moduleA0 A n
    ∀ x : A n, (x : R) ∈ Ideal.map (algebraMap (A 0) R) I ↔ x ∈ I • (⊤ : Submodule (A 0) (A n)) := by
  let := moduleA0 A n
  intro x
  constructor
  · intro hx
    have hproj_mem : ∀ r ∈ Ideal.map (algebraMap (A 0) R) I,
        proj A n r ∈ I • (⊤ : Submodule (A 0) (A n)) := by
      intro r hr
      rw [Ideal.map, Submodule.mem_span_set] at hr
      obtain ⟨c, hc_supp, rfl⟩ := hr
      rw [Finsupp.sum, proj_sum]
      refine Submodule.sum_mem _ (fun y hy => ?_)
      obtain ⟨a, ha, rfl⟩ := hc_supp hy
      have heq : proj A n (c (a : R) • (a : R)) = a • proj A n (c (a : R)) := by
        apply Subtype.ext
        rw [smul_eq_mul, proj_mul_homog A (c (a : R)) a.2, sub_zero, smul_A0_coe, mul_comm]
      change proj A n (c (a : R) • (a : R)) ∈ _
      rw [heq]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hx_eq : proj A n (x : R) = x := Subtype.ext (proj_of_mem A x.2)
    rw [← hx_eq]
    exact hproj_mem (x : R) hx
  · intro hx
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun y1 y2 h1 h2 => Ideal.add_mem _ h1 h2)
    rw [smul_A0_coe]
    exact Ideal.mul_mem_right (y : R) _ (Ideal.mem_map_of_mem (algebraMap (A 0) R) ha)

private lemma exists_pow_le_m0_pow [IsNoetherianRing R] (m : Ideal R) (hloc : IsStarLocal A m)
    (n : ℤ) (j : ℕ) :
    letI := moduleA0 A n
    ∃ N : ℕ, ∀ x : A n, (x : R) ∈ m ^ N →
      x ∈ (m.comap (algebraMap (A 0) R)) ^ j • (⊤ : Submodule (A 0) (A n)) := by
  let := moduleA0 A n
  have := isNoetherianRing_A0 A
  have := isLocalRing_A0 A m hloc
  have := moduleFinite_An A n
  set m0 : Ideal (A 0) := m.comap (algebraMap (A 0) R)
  set Q0 := A 0 ⧸ m0 ^ j
  have hQ0_art : IsArtinianRing Q0 := by
    by_cases hj : j = 0
    · subst hj
      have htop : m0 ^ 0 = ⊤ := by simp
      have : Subsingleton Q0 := Subsingleton.intro (fun y1 y2 => by
        obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective y1
        obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective y2
        rw [Ideal.Quotient.eq, htop]
        trivial)
      infer_instance
    · have hm0_ne_top : m0 ^ j ≠ ⊤ := by
        intro htop
        have hle : m0 ^ j ≤ m0 := Ideal.pow_le_self hj
        have h1 : (1 : A 0) ∈ m0 := hle (htop ▸ Submodule.mem_top)
        exact hloc.2.1 (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
      have : Nontrivial Q0 := Ideal.Quotient.nontrivial_iff.mpr hm0_ne_top
      have : IsLocalRing Q0 := IsLocalRing.of_surjective' (Ideal.Quotient.mk (m0 ^ j))
        Ideal.Quotient.mk_surjective
      refine (isArtinianRing_iff_isNilpotent_maximalIdeal Q0).mpr ?_
      refine ⟨j, ?_⟩
      have hmax_eq : IsLocalRing.maximalIdeal Q0 = Ideal.map (Ideal.Quotient.mk (m0 ^ j)) m0 := by
        ext y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro hnu
          have ha_m0 : a ∈ m0 := by
            by_contra hnot
            exact hnu ((isUnit_of_notMem_m0 A m hloc hnot).map (Ideal.Quotient.mk (m0 ^ j)))
          exact Ideal.mem_map_of_mem _ ha_m0
        · intro hmem hu
          have hpre : a ∈ (Ideal.map (Ideal.Quotient.mk (m0 ^ j)) m0).comap
              (Ideal.Quotient.mk (m0 ^ j)) := hmem
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hpre
          have hker : Ideal.comap (Ideal.Quotient.mk (m0 ^ j)) ⊥ = m0 ^ j := Ideal.mk_ker
          rw [hker] at hpre
          have hsup : m0 ⊔ m0 ^ j = m0 := sup_eq_left.mpr (Ideal.pow_le_self hj)
          rw [hsup] at hpre
          obtain ⟨u, hu_eq⟩ := hu
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : Q0ˣ) : Q0)
          have hmul : Ideal.Quotient.mk (m0 ^ j) (a * b - 1) = 0 := by
            rw [map_sub, map_mul, map_one, hb, ← hu_eq, Units.mul_inv, sub_self]
          have hmem_j : a * b - 1 ∈ m0 ^ j := Ideal.Quotient.eq_zero_iff_mem.mp hmul
          have hmem_m0 : a * b - 1 ∈ m0 := Ideal.pow_le_self hj hmem_j
          have h1 : (1 : A 0) ∈ m0 := by
            have := m0.sub_mem (m0.mul_mem_right b hpre) hmem_m0
            simpa using this
          exact hloc.2.1 (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
      have hpow : Ideal.map (Ideal.Quotient.mk (m0 ^ j)) m0 ^ j ≤
          Ideal.map (Ideal.Quotient.mk (m0 ^ j)) (m0 ^ j) := by
        have h : ∀ k : ℕ, Ideal.map (Ideal.Quotient.mk (m0 ^ j)) m0 ^ k ≤
            Ideal.map (Ideal.Quotient.mk (m0 ^ j)) (m0 ^ k) := by
          intro k
          induction k with
          | zero => simp [Ideal.one_eq_top, Ideal.map_top]
          | succ k ih =>
            rw [Submodule.pow_succ, Submodule.pow_succ]
            refine le_trans (Ideal.mul_mono ih le_rfl) ?_
            rw [Ideal.mul_le]
            intro x hx y hy
            refine Submodule.span_induction (p := fun x _ => x * y ∈ Ideal.map (Ideal.Quotient.mk (m0 ^ j)) (m0 ^ k * m0))
              (fun u hu => ?_)
              (by rw [zero_mul]; exact Ideal.zero_mem _)
              (fun u1 u2 _ _ h1 h2 => by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
              (fun c u _ h1 => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h1)
              hx
            obtain ⟨a, ha, rfl⟩ := hu
            refine Submodule.span_induction (p := fun y _ => Ideal.Quotient.mk (m0 ^ j) a * y ∈ Ideal.map (Ideal.Quotient.mk (m0 ^ j)) (m0 ^ k * m0))
              (fun v hv => ?_)
              (by rw [mul_zero]; exact Ideal.zero_mem _)
              (fun v1 v2 _ _ h1 h2 => by rw [mul_add]; exact Ideal.add_mem _ h1 h2)
              (fun c v _ h1 => by
                have hmul : Ideal.Quotient.mk (m0 ^ j) a * (c • v) =
                    c * (Ideal.Quotient.mk (m0 ^ j) a * v) := by
                  rw [smul_eq_mul]; ring
                rw [hmul]
                exact Ideal.mul_mem_left _ c h1)
              hy
            obtain ⟨b, hb, rfl⟩ := hv
            rw [← map_mul]
            exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha hb)
        exact h j
      rw [hmax_eq, Ideal.zero_eq_bot]
      refine le_bot_iff.mp (le_trans hpow ?_)
      intro y hy
      rw [Submodule.mem_bot]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hpre : a ∈ (Ideal.map (Ideal.Quotient.mk (m0 ^ j)) (m0 ^ j)).comap
          (Ideal.Quotient.mk (m0 ^ j)) := hy
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hpre
      have hker : Ideal.comap (Ideal.Quotient.mk (m0 ^ j)) ⊥ = m0 ^ j := Ideal.mk_ker
      rw [hker, sup_idem] at hpre
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpre
  set N0 : Submodule (A 0) (A n) := m0 ^ j • (⊤ : Submodule (A 0) (A n))
  set M := A n ⧸ N0
  have : Module.Finite Q0 M := by
    have : Module.Finite (A 0) M := Module.Finite.quotient (A 0) N0
    exact Module.Finite.of_restrictScalars_finite (A 0) Q0 M
  have hM_art : IsArtinian Q0 M := inferInstance
  let Fsub : ℕ → Submodule (A 0) (A n) := fun k =>
    { carrier := {x : A n | (x : R) ∈ m ^ k}
      add_mem' := fun hx hy => (m ^ k).add_mem hx hy
      zero_mem' := (m ^ k).zero_mem
      smul_mem' := fun a _ hx => (m ^ k).mul_mem_left (a : R) hx }
  let chainQ : ℕ → Submodule Q0 M := fun k =>
    { carrier := (Submodule.mkQ N0) '' (Fsub k : Set (A n))
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, (Fsub k).add_mem hx hy, map_add _ x y⟩
      zero_mem' := ⟨0, (Fsub k).zero_mem, map_zero _⟩
      smul_mem' := by
        rintro q _ ⟨x, hx, rfl⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨a • x, (Fsub k).smul_mem a hx, rfl⟩ }
  have hchain_anti : Antitone chainQ := by
    intro k l hkl
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Ideal.pow_le_pow_right hkl hx, rfl⟩
  obtain ⟨_, ⟨N, rfl⟩, hN_min⟩ :=
    IsArtinian.set_has_minimal (Set.range chainQ) ⟨chainQ 0, 0, rfl⟩
  refine ⟨N, fun x hx => ?_⟩
  set J : Ideal R := Ideal.map (algebraMap (A 0) R) (m0 ^ j)
  have hx_in_J : (x : R) ∈ J := by
    have hinf_eq : (⨅ k : ℕ, m ^ k ⊔ J) = J :=
      iInf_pow_sup_eq A m hloc (map_A0_isHomogeneous A (m0 ^ j))
    rw [← hinf_eq, Submodule.mem_iInf]
    intro k
    by_cases hkn : k ≤ N
    · exact Submodule.mem_sup_left (Ideal.pow_le_pow_right hkn hx)
    · have hle : N ≤ k := le_of_not_ge hkn
      have hle_sub : chainQ k ≤ chainQ N := hchain_anti hle
      have heq : chainQ k = chainQ N := by
        by_contra hne
        exact hN_min (chainQ k) ⟨k, rfl⟩ (lt_of_le_of_ne hle_sub hne)
      have hmemN : Submodule.mkQ N0 x ∈ chainQ N := ⟨x, hx, rfl⟩
      rw [← heq] at hmemN
      obtain ⟨y, hy, hyx⟩ := hmemN
      have hdiff : x - y ∈ N0 := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.mkQ N0 (x - y) = 0
        rw [map_sub, hyx, sub_self]
      have hdiffJ : ((x - y : A n) : R) ∈ J :=
        (map_A0_inter_An A (m0 ^ j) n (x - y)).mpr hdiff
      have hsplit : (x : R) = (y : R) + ((x - y : A n) : R) := by
        simp
      rw [hsplit]
      exact Submodule.add_mem_sup hy hdiffJ
  exact (map_A0_inter_An A (m0 ^ j) n x).mp hx_in_J

/-! ### Main bijectivity theorem -/

private lemma ideal_pow_mono {I J : Ideal R} (h : I ≤ J) (k : ℕ) : I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma main_proof :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (A : ℤ → AddSubgroup R) [GradedRing A] (m : Ideal R),
      IsStarLocal A m →
      IsAdicComplete (m.comap (algebraMap (A 0) R)) (A 0) →
      ∀ n : ℤ, Function.Bijective (toGradedCompletionComponent A m n) := by
  intro R _ _ A _ m hloc hcomp n
  let := moduleA0 A n
  have := isNoetherianRing_A0 A
  have := moduleFinite_An A n
  set m0 : Ideal (A 0) := m.comap (algebraMap (A 0) R)
  constructor
  · intro x y hxy
    have hdiff : ∀ k : ℕ, ((x - y : A n) : R) ∈ m ^ k := by
      intro k
      have hk := congr_fun (congr_arg Subtype.val hxy) k
      change QuotientAddGroup.mk x = QuotientAddGroup.mk y at hk
      rw [QuotientAddGroup.eq] at hk
      have hneg : -x + y ∈ gradePowSubgroup A m n k := hk
      have h1 : -((-x + y : A n) : R) ∈ m ^ k := (m ^ k).neg_mem hneg
      have h2 : -((-x + y : A n) : R) = ((x - y : A n) : R) := by
        simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, AddSubgroupClass.coe_sub]; ring
      rwa [h2] at h1
    have hbot : (⨅ k : ℕ, m ^ k ⊔ (⊥ : Ideal R)) = ⊥ :=
      iInf_pow_sup_eq A m hloc (fun _ _ hx => by simp at hx; subst hx; simp)
    have hmem : ((x - y : A n) : R) ∈ (⊥ : Ideal R) := by
      rw [← hbot, Submodule.mem_iInf]
      intro k
      exact Submodule.mem_sup_left (hdiff k)
    rw [Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (Subtype.ext hmem)
  · intro f
    choose N0 hN0 using exists_pow_le_m0_pow A m hloc n
    let N : ℕ → ℕ := Nat.rec (N0 0) (fun j prev => max (prev + 1) (N0 (j + 1)))
    have hN_ge : ∀ j : ℕ, N0 j ≤ N j := by
      intro j
      cases j with
      | zero => exact le_rfl
      | succ j => exact le_max_right _ _
    have hN_mono : Monotone N := monotone_nat_of_le_succ (fun j => le_trans (Nat.le_succ _) (le_max_left _ _))
    have hN_id : ∀ j : ℕ, j ≤ N j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
    choose y hy using fun j : ℕ => QuotientAddGroup.mk_surjective (f.1 (N j))
    have hy_diff : ∀ j : ℕ, y (j + 1) - y j ∈ m0 ^ j • (⊤ : Submodule (A 0) (A n)) := by
      intro j
      have hcompat := f.2 (hN_mono (Nat.le_succ j))
      rw [← hy (j + 1), ← hy j] at hcompat
      change QuotientAddGroup.mk (y (j + 1)) = QuotientAddGroup.mk (y j) at hcompat
      rw [QuotientAddGroup.eq] at hcompat
      have hmem : ((-(y (j + 1)) + y j : A n) : R) ∈ m ^ N j := hcompat
      have hmem' : ((y (j + 1) - y j : A n) : R) ∈ m ^ N j := by
        have h1 := (m ^ N j).neg_mem hmem
        have h2 : -((-(y (j + 1)) + y j : A n) : R) = ((y (j + 1) - y j : A n) : R) := by
          simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, AddSubgroupClass.coe_sub]; ring
        rwa [h2] at h1
      exact hN0 j _ (Ideal.pow_le_pow_right (hN_ge j) hmem')
    obtain ⟨E, hE_span⟩ := (Module.finite_def.mp (moduleFinite_An A n))
    let eList : List (A n) := E.toList
    set r := eList.length
    let e : Fin r → A n := fun i => eList.get i
    have he_span : Submodule.span (A 0) (Set.range e) = ⊤ := by
      rw [← hE_span]
      congr 1
      ext z
      simp only [Set.mem_range, e, Finset.mem_coe, ← Finset.mem_toList]
      constructor
      · rintro ⟨i, rfl⟩; exact List.get_mem eList i
      · intro hz; obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz; exact ⟨i, hi⟩
    have hsmul_rep : ∀ (j : ℕ) (w : A n), w ∈ m0 ^ j • (⊤ : Submodule (A 0) (A n)) →
        ∃ c : Fin r → A 0, (∀ i, c i ∈ m0 ^ j) ∧ w = ∑ i : Fin r, c i • e i := by
      intro j w hw
      let S : Submodule (A 0) (A n) :=
        { carrier := {z : A n | ∃ c : Fin r → A 0, (∀ i, c i ∈ m0 ^ j) ∧ z = ∑ i : Fin r, c i • e i}
          add_mem' := by
            rintro _ _ ⟨c1, hc1, rfl⟩ ⟨c2, hc2, rfl⟩
            exact ⟨fun i => c1 i + c2 i, fun i => (m0 ^ j).add_mem (hc1 i) (hc2 i),
              by simp only [add_smul, Finset.sum_add_distrib]⟩
          zero_mem' := ⟨fun _ => 0, fun _ => (m0 ^ j).zero_mem, by
            symm
            exact Finset.sum_eq_zero (fun i _ => zero_smul (A 0) (e i))⟩
          smul_mem' := by
            rintro a _ ⟨c, hc, rfl⟩
            exact ⟨fun i => a * c i, fun i => (m0 ^ j).mul_mem_left a (hc i),
              by simp only [Finset.smul_sum, mul_smul]⟩ }
      have hle : m0 ^ j • (⊤ : Submodule (A 0) (A n)) ≤ S := by
        rw [Submodule.smul_le]
        intro a ha z _
        have hz : z ∈ Submodule.span (A 0) (Set.range e) := he_span ▸ Submodule.mem_top
        refine Submodule.span_induction (p := fun z _ => a • z ∈ S)
          (fun u hu => ?_)
          ⟨fun _ => 0, fun _ => (m0 ^ j).zero_mem, by
            rw [smul_zero]
            symm
            exact Finset.sum_eq_zero (fun i _ => zero_smul (A 0) (e i))⟩
          (fun u1 u2 _ _ h1 h2 => by
            change a • (u1 + u2) ∈ S
            rw [smul_add]; exact S.add_mem h1 h2)
          (fun b u _ h1 => by
            change a • (b • u) ∈ S
            rw [smul_comm]; exact S.smul_mem b h1)
          hz
        obtain ⟨i, rfl⟩ := hu
        classical
        refine ⟨fun k => if k = i then a else 0,
          fun k => by by_cases hk : k = i <;> simp [hk, ha, (m0 ^ j).zero_mem], ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp only [if_neg hk]; exact zero_smul (A 0) (e k)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hle hw
    choose c hc_mem hc_eq using fun j : ℕ => hsmul_rep j (y (j + 1) - y j) (hy_diff j)
    let s : Fin r → ℕ → A 0 := fun i k => ∑ t ∈ Finset.range k, c t i
    have hs_cauchy : ∀ (i : Fin r) {k l : ℕ}, k ≤ l →
        s i l ≡ s i k [SMOD m0 ^ k • (⊤ : Submodule (A 0) (A 0))] := by
      intro i k l hkl
      rw [SModEq.sub_mem]
      have hdiff_s : s i l - s i k = ∑ t ∈ Finset.Ico k l, c t i := by
        have hsum := Finset.sum_range_add_sum_Ico (fun t => c t i) hkl
        dsimp only [s]
        rw [← hsum]
        abel
      rw [hdiff_s]
      refine Submodule.sum_mem _ (fun t ht => ?_)
      have hct : c t i ∈ m0 ^ k := Ideal.pow_le_pow_right (Finset.mem_Ico.mp ht).1 (hc_mem t i)
      have h1 : c t i = c t i • (1 : A 0) := by simp
      rw [h1]
      exact Submodule.smul_mem_smul hct Submodule.mem_top
    have hlim : ∀ i : Fin r, ∃ a : A 0, ∀ k : ℕ, a - s i k ∈ m0 ^ k := by
      intro i
      obtain ⟨a, ha⟩ := hcomp.prec (f := s i) (fun {k l} hkl => (hs_cauchy i hkl).symm)
      refine ⟨a, fun k => ?_⟩
      have hk := ha k
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hk
      have hneg := (m0 ^ k).neg_mem hk
      simpa using hneg
    choose a ha_lim using hlim
    let y_lim : A n := y 0 + ∑ i : Fin r, a i • e i
    refine ⟨y_lim, Subtype.ext (funext (fun k => ?_))⟩
    have hy_tele : y k - y 0 = ∑ i : Fin r, s i k • e i := by
      have h1 : y k - y 0 = ∑ t ∈ Finset.range k, (y (t + 1) - y t) := by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel
      rw [h1]
      simp_rw [hc_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [s, Finset.sum_smul]
    have hdiff_lim : y_lim - y k ∈ m0 ^ k • (⊤ : Submodule (A 0) (A n)) := by
      have h1 : y_lim - y k = ∑ i : Fin r, (a i - s i k) • e i := by
        have h2 : y_lim - y k = (∑ i : Fin r, a i • e i) - (y k - y 0) := by
          dsimp only [y_lim]; abel
        rw [h2, hy_tele, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => (sub_smul _ _ _).symm)
      rw [h1]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (ha_lim i k) Submodule.mem_top)
    have hdiff_mk : ((y_lim - y k : A n) : R) ∈ m ^ k := by
      have h1 : ((y_lim - y k : A n) : R) ∈ Ideal.map (algebraMap (A 0) R) (m0 ^ k) :=
        (map_A0_inter_An A (m0 ^ k) n (y_lim - y k)).mpr hdiff_lim
      have hle : Ideal.map (algebraMap (A 0) R) (m0 ^ k) ≤ m ^ k := by
        rw [Ideal.map_pow]
        exact ideal_pow_mono (Ideal.map_comap_le) k
      exact hle h1
    have hcompat_k : f.1 k = QuotientAddGroup.mk (y k) := by
      have h1 := f.2 (hN_id k)
      rw [← hy k] at h1
      exact h1.symm
    change QuotientAddGroup.mk y_lim = f.1 k
    rw [hcompat_k, QuotientAddGroup.eq]
    have h2 : ((-(y_lim) + y k : A n) : R) ∈ m ^ k := by
      have := (m ^ k).neg_mem hdiff_mk
      have heq : -((y_lim - y k : A n) : R) = ((-(y_lim) + y k : A n) : R) := by
        simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, AddSubgroupClass.coe_sub]; ring
      rwa [heq] at this
    exact h2

end GradedSetup

end Mo111585Proof

theorem OMA.solution : type_of% @OMA.S_mo_111585.main :=
  Mo111585Proof.main_proof
