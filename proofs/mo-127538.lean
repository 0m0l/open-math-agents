import OMAStatements.S_mo_127538

/-!
Source: https://mathoverflow.net/questions/127538
Credit: @Cameron-Lyons (Codex)

Two sections s,t of H have common zero divisor D. The relations
s u = t v in degree A consist exactly of (u,v)=(t f,s f) with f
in L(D+A-H). Consequently the two nullities at A=H and A=2H
recover ell(D) and deg(D). We prove that every contributing divisor
arises, with an explicit degree bound deduced from the definition of
genus. We then turn both simultaneous rank conditions into radical
membership tests via the Nullstellensatz. The avoidance and submatrix
arguments credit the LTS Wiki sources at the places of use.
-/

namespace OMA.S_mo_127538
noncomputable section
open Module Set
open scoped Classical

open MvPolynomial
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def nullity (H A : Div k F) (s t : RR H) : ℤ :=
  2 * ell A - finrank k (LinearMap.range (blockMap H A s t))

def rankPairs (H : Div k F) : Set (ℤ × ℤ) :=
  {p | ∃ s t : RR H, s ≠ 0 ∧ t ≠ 0 ∧
    p = (nullity H H s t, nullity H (H+H) s t)}

def answers (H : Div k F) (g : ℕ) : Set ℤ :=
  {c | ∃ p ∈ rankPairs H, 2 ≤ p.1 ∧ p.2 - ell H + 3 ≤ p.1 + g ∧
    c = p.2 - ell H - 2 * (p.1 - 1)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/proofs/mo-171805.lean#L1079-L1124 (via LTS Wiki)
private lemma exists_notMem_biUnion_proper_subspaces {K V : Type} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (S : Finset (Submodule K V))
    (hprop : ∀ W ∈ S, W ≠ ⊤) : ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S hWS ih =>
    obtain ⟨v, hv⟩ := ih fun U hU => hprop U (Finset.mem_insert_of_mem hU)
    by_cases hvW : v ∈ W
    · have hWne : W ≠ ⊤ := hprop W (Finset.mem_insert_self W S)
      obtain ⟨w, hwW⟩ : ∃ w : V, w ∉ W := by
        by_contra hall
        push Not at hall
        exact hWne (eq_top_iff.mpr fun x _ => hall x)
      let bad : Submodule K V → Set K := fun U => { t : K | w + t • v ∈ U }
      have hbad_sub : ∀ U ∈ S, (bad U).Subsingleton := by
        intro U hU t₁ ht₁ t₂ ht₂
        by_contra hne
        have hdiff : (t₁ - t₂) • v ∈ U := by
          have heq : (t₁ - t₂) • v = (w + t₁ • v) - (w + t₂ • v) := by
            rw [sub_smul]; abel
          rw [heq]
          exact U.sub_mem ht₁ ht₂
        have hvU : v ∈ U := by
          have hinv := U.smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        exact hv U hU hvU
      have hfin : (⋃ U ∈ (S : Set (Submodule K V)), bad U).Finite :=
        S.finite_toSet.biUnion fun U hU => (hbad_sub U hU).finite
      have hne_univ : (Set.univ \ ⋃ U ∈ (S : Set (Submodule K V)), bad U).Nonempty :=
        (Set.infinite_univ.sdiff hfin).nonempty
      obtain ⟨t, _, ht⟩ := hne_univ
      refine ⟨w + t • v, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · intro hmem
        have : w ∈ U := by
          have heq : w = (w + t • v) - t • v := by abel
          rw [heq]
          exact U.sub_mem hmem (U.smul_mem t hvW)
        exact hwW this
      · intro hmem
        exact ht (Set.mem_biUnion hUS hmem)
    · refine ⟨v, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · exact hvW
      · exact hv U hUS

/- From the gap definition of genus to uniform linear growth. -/
open Submodule
variable {B D E A H : Div k F} {g : ℕ}

@[simp] lemma deg_single (P : Place k F) (n : ℤ) : deg (Finsupp.single P n) = n :=
  Finsupp.sum_single_index (a:=P) (b:=n) (h:=fun _ v => v) rfl

lemma deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D :=
  Finsupp.sum_nonneg (f:=D) (h₁:=fun _ v => v) (fun P _ => h P)

lemma obey {x : F} (hx : x ∈ RR D) (hn : x ≠ 0) (P : Place k F) :
    0 ≤ P.ord x + D P := hx.resolve_left hn P

lemma rr_mono (h : D ≤ E) : RR D ≤ RR E := by
  intro x hx
  rcases hx with rfl|hx
  · exact Or.inl rfl
  exact Or.inr (fun P => (hx P).trans (add_le_add le_rfl (h P)))

lemma rr_pos (h : presentsGenus B g) (hd : (g:ℤ) ≤ deg D) :
    0 < finrank k (RR D) := by
  have hu := h.2 D
  unfold gap ell at hu
  omega

lemma rr_finite (hc : completeModel k F) (h : presentsGenus B g) (D : Div k F) :
    FiniteDimensional k (RR D) := by
  let P := hc.1.some
  let n := max 0 ((g:ℤ) - deg D)
  let E := D + Finsupp.single P n
  have hh : (g:ℤ) ≤ deg E := by
    unfold E; rw [map_add,deg_single]
    unfold n
    omega
  have : Module.Finite k (RR E) := finite_of_finrank_pos (rr_pos h hh)
  exact finiteDimensional_of_le (rr_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr
    (show (0:ℤ) ≤ n from le_max_left _ _))) : RR D ≤ RR E)

lemma section_exists (h : presentsGenus B g) (hd : (g:ℤ) ≤ deg D) :
    ∃ x ∈ RR D, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  have hn := rr_pos h hd
  rw [he,finrank_bot] at hn
  exact lt_irrefl _ hn

lemma drops_order (P : Place k F) {x : F} (hx : x ∈ RR D)
    (hbad : x ∉ RR (D-Finsupp.single P 1)) : x ≠ 0 ∧ P.ord x + D P = 0 := by
  have hn : x ≠ 0 := fun e => hbad (e.symm ▸ (Submodule.zero_mem _))
  refine ⟨hn,le_antisymm ?_ (obey hx hn P)⟩
  by_contra! hp
  apply hbad
  right
  intro Q
  have hh := obey hx hn Q
  rw [Finsupp.sub_apply,Finsupp.single_apply]
  split
  · next he => subst Q; omega
  · omega

lemma drop_mem (P : Place k F) {x : F} (hx : x ∈ RR D) (hp : 0 < P.ord x + D P) :
    x ∈ RR (D-Finsupp.single P 1) := by
  by_contra hn
  exact hp.ne (drops_order P hx hn).2.symm

lemma point_step (hc : completeModel k F) (h : presentsGenus B g) (P : Place k F)
    (D : Div k F) : ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  let W := RR (D-Finsupp.single P 1)
  have : FiniteDimensional k W := rr_finite hc h _
  by_cases hsub : RR D ≤ W
  · exact (Int.ofNat_le.mpr (finrank_mono hsub)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ (RR D : Set F) ⊆ W from hsub)
  have ⟨hy0,hyo⟩ := drops_order P hy hn
  have hle : RR D ≤ W ⊔ k ∙ y := by
    intro x hx
    by_cases hw : x ∈ W
    · exact (le_sup_left : W ≤ W ⊔ k ∙ y) hw
    obtain ⟨hx0,hxo⟩ := drops_order P hx hw
    obtain ⟨c,hc'⟩ := P.residue x y hx0 hy0 (by omega)
    refine Submodule.mem_sup.mpr ⟨x-c • y,?_,c • y,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
    rcases hc' with he|he
    · rw [he]; exact W.zero_mem
    exact drop_mem P ((RR D).sub_mem hx ((RR D).smul_mem c hy)) (by omega)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (k ∙ y)
  rw [finrank_span_singleton hy0] at hsup
  have hl := finrank_mono hle
  change (finrank k (RR D) : ℤ) ≤ finrank k W + (1:ℤ)
  omega

lemma gap_mono (hc : completeModel k F) (h : presentsGenus B g) (he : D ≤ E) :
    gap D ≤ gap E := by
  suffices ∀ n : ℕ, ∀ U : Div k F, D ≤ U → deg U - deg D = (n:ℤ) → gap D ≤ gap U by
    have hd := deg_nonneg (sub_nonneg.mpr he)
    rw [map_sub] at hd
    exact this _ E he (Int.toNat_of_nonneg hd).symm
  intro n
  induction n with
  | zero =>
    intro U hu heq
    have he : U = D := by
      by_contra hn
      have hnn : U-D ≠ 0 := sub_ne_zero.mpr hn
      have hn0 := sub_nonneg.mpr hu
      have hp : 0 < deg (U-D) :=
        Finsupp.sum_pos (f := U-D) (g := fun _ v => v)
          (fun P hP => lt_of_le_of_ne (hn0 P) (Finsupp.mem_support_iff.mp hP).symm) hnn
      rw [map_sub] at hp
      omega
    rw [he]
  | succ n ih =>
    intro U hu heq
    obtain ⟨P,hP⟩ : ∃ P, D P < U P := by
      by_contra! hn
      have he' := le_antisymm hu (Finsupp.le_def.mpr hn)
      rw [he'] at heq
      omega
    have hle : D ≤ U - Finsupp.single P 1 := by
      intro Q
      rw [Finsupp.sub_apply,Finsupp.single_apply]
      split
      · next he' => subst Q; omega
      · simpa using hu Q
    have hdeg : deg (U-Finsupp.single P 1) = deg U-1 := by rw [map_sub,deg_single]
    have h1 := ih _ hle (by omega)
    have h2 := point_step hc h P U
    unfold gap at h1 ⊢
    omega

lemma translate {x : F} (hx : x ≠ 0) (hd : ∀ P, A P = P.ord x) :
    ell (D + A) = ell D := by
  let φ : F →ₗ[k] F := LinearMap.mulLeft k x
  have he (y : F) : y ∈ RR (D+A) ↔ φ y ∈ RR D := by
    change y ∈ RR (D+A) ↔ x*y ∈ RR D
    by_cases hy : y = 0
    · simp [hy]
    have hn := mul_ne_zero hx hy
    constructor
    · intro h
      right
      intro P
      have hh := obey h hy P
      rw [Finsupp.add_apply,hd] at hh
      rw [P.mul _ _ hx hy]
      omega
    · intro h
      right
      intro P
      have hh := obey h hn P
      rw [P.mul _ _ hx hy] at hh
      rw [Finsupp.add_apply,hd]
      omega
  have hm : Submodule.map φ (RR (D+A)) = RR D := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (he z).mp hz
    · intro hy
      have h₁ : φ (y/x) = y := mul_div_cancel₀ y hx
      exact ⟨_,(he _).mpr (h₁.symm ▸ hy),h₁⟩
  have hi : Function.Injective φ := fun y z hyz => mul_left_cancel₀ hx hyz
  exact congrArg (Nat.cast : ℕ → ℤ)
    (((RR (D+A)).equivMapOfInjective φ hi).trans (LinearEquiv.ofEq _ _ hm)).finrank_eq

lemma stable (hc : completeModel k F) (h : presentsGenus B g) (hd : cutoff B g ≤ deg D) :
    ell D = deg D + 1 - g := by
  have hu : (g:ℤ) ≤ deg (D-B) := by
    rw [map_sub]
    unfold cutoff at hd
    omega
  obtain ⟨x,hx,hx0⟩ := section_exists h hu
  obtain ⟨A,ha,hA⟩ := hc.2 x hx0
  have he : B ≤ D+A := by
    intro P
    have hl := obey hx hx0 P
    rw [Finsupp.sub_apply] at hl
    rw [Finsupp.add_apply,hA]
    omega
  have he' := gap_mono hc h he
  rw [h.1,gap,map_add,ha,translate hx0 hA] at he'
  have ht := h.2 D
  unfold gap at ht
  omega

/- Pairs of sections and their common zero divisor. -/
def common (H : Div k F) (s t : RR H) (D : Div k F) : Prop :=
  ∀ P, D P = H P + min (P.ord s.val) (P.ord t.val)

lemma cutoff_ge (B : Div k F) (g : ℕ) : (g : ℤ) ≤ cutoff B g := by
  unfold cutoff
  omega

lemma common_exists (hc : completeModel k F) {s t : RR H} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ D : Div k F, 0 ≤ D ∧ common H s t D := by
  have hs' : s.val ≠ 0 := fun h => hs (Subtype.ext h)
  have ht' : t.val ≠ 0 := fun h => ht (Subtype.ext h)
  obtain ⟨U,_,hu⟩ := hc.2 _ hs'
  obtain ⟨V,_,hv⟩ := hc.2 _ ht'
  refine ⟨H + (U ⊓ V),?_,?_⟩
  · intro P
    have hsu := obey s.property hs' P
    have htv := obey t.property ht' P
    rw [Finsupp.zero_apply,Finsupp.add_apply,Finsupp.inf_apply,hu,hv]
    change 0 ≤ H P + min (P.ord s.val) (P.ord t.val)
    omega
  · intro P
    rw [Finsupp.add_apply,Finsupp.inf_apply,hu,hv]

lemma no_base_point (hc : completeModel k F) (h : presentsGenus B g)
    (ha : cutoff B g + 1 ≤ deg A) (P : Place k F) :
    (RR (A - Finsupp.single P 1)).comap (RR A).subtype ≠ ⊤ := by
  intro he
  have hle : RR A ≤ RR (A - Finsupp.single P 1) := by
    intro f hf
    have hh : (⟨f,hf⟩ : RR A) ∈ (RR (A - Finsupp.single P 1)).comap (RR A).subtype := by
      rw [he]; trivial
    exact hh
  have h1 := stable hc h (D:=A) (by omega)
  have hd : deg (A - Finsupp.single P 1) = deg A - 1 := by rw [map_sub,deg_single]
  have h2 := stable hc h (D := A - Finsupp.single P 1) (by omega)
  have : FiniteDimensional k (RR (A-Finsupp.single P 1)) := rr_finite hc h _
  have hh := finrank_mono hle
  unfold ell at h1 h2
  omega

lemma choose_second [Infinite k] (hc : completeModel k F) (h : presentsGenus B g)
    (ha : cutoff B g + 1 ≤ deg A) (S : Finset (Place k F)) :
    ∃ v ∈ RR A, v ≠ 0 ∧ ∀ P ∈ S, P.ord v + A P = 0 := by
  let W := fun P : Place k F => (RR (A-Finsupp.single P 1)).comap (RR A).subtype
  have hproper : ∀ U ∈ insert (⊥ : Submodule k (RR A)) (S.image W), U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl|hU
    · have : FiniteDimensional k (RR A) := rr_finite hc h _
      have : Nontrivial (RR A) := finrank_pos_iff.mp
        (rr_pos h (by have := cutoff_ge B g; omega))
      exact bot_ne_top
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hU
    exact no_base_point hc h ha P
  obtain ⟨v,hv⟩ := exists_notMem_biUnion_proper_subspaces _ hproper
  refine ⟨v,v.property,?_,fun P hP => ?_⟩
  · intro he
    exact hv ⊥ (Finset.mem_insert_self _ _) (show v = 0 from Subtype.ext he)
  · have hnv : v ∉ W P :=
      hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP))
    exact (drops_order P v.property hnv).2

lemma realize [Infinite k] (hc : completeModel k F) (h : presentsGenus B g)
    (hh : 2 * cutoff B g ≤ deg H) (hd : 0 ≤ D) (hd' : deg D < cutoff B g) :
    ∃ s t : RR H, s ≠ 0 ∧ t ≠ 0 ∧ common H s t D := by
  let A := H-D
  have ha : cutoff B g + 1 ≤ deg A := by
    unfold A
    rw [map_sub]
    omega
  have hg := cutoff_ge B g
  obtain ⟨u,hu,hu0⟩ := section_exists h (D:=A) (by omega)
  obtain ⟨U,_,hU⟩ := hc.2 u hu0
  obtain ⟨v,hv,hv0,hvv⟩ := choose_second hc h ha (A+U).support
  have hle : RR A ≤ RR H := rr_mono (sub_le_self H hd)
  refine ⟨⟨u,hle hu⟩,⟨v,hle hv⟩,fun e => hu0 (congrArg Subtype.val e),
    fun e => hv0 (congrArg Subtype.val e),?_⟩
  intro P
  change D P = H P + min (P.ord u) (P.ord v)
  have hu' := obey hu hu0 P
  have hv' := obey hv hv0 P
  have he : A P = H P - D P := rfl
  by_cases hP : P ∈ (A+U).support
  · have := hvv P hP
    omega
  · have hh0 := Finsupp.notMem_support_iff.mp hP
    rw [Finsupp.add_apply,hU] at hh0
    omega

/- One kernel calculation, used in two degrees. -/
variable {s t : RR H}

lemma common.space (hD : common H s t D) (hs : s ≠ 0) (ht : t ≠ 0) (A : Div k F) (x : F) :
    x ∈ RR (D+A) ↔ t.val * x ∈ RR (H+A) ∧ s.val * x ∈ RR (H+A) := by
  by_cases hx : x = 0
  · simp [hx]
  have hs' : s.val ≠ 0 := fun h => hs (Subtype.ext h)
  have ht' : t.val ≠ 0 := fun h => ht (Subtype.ext h)
  constructor
  · intro h
    constructor
    · right
      intro P
      have hh := obey h hx P
      rw [Finsupp.add_apply,hD P] at hh
      rw [P.mul _ _ ht' hx,Finsupp.add_apply]
      omega
    · right
      intro P
      have hh := obey h hx P
      rw [Finsupp.add_apply,hD P] at hh
      rw [P.mul _ _ hs' hx,Finsupp.add_apply]
      omega
  · rintro ⟨htx,hsx⟩
    right
    intro P
    have hy := obey htx (mul_ne_zero ht' hx) P
    have hz := obey hsx (mul_ne_zero hs' hx) P
    rw [P.mul _ _ ht' hx,Finsupp.add_apply] at hy
    rw [P.mul _ _ hs' hx,Finsupp.add_apply] at hz
    rw [Finsupp.add_apply,hD P]
    omega

def kernelMap (hD : common H s t D) (hs : s ≠ 0) (ht : t ≠ 0) (A : Div k F) :
    RR (D+A) →ₗ[k] LinearMap.ker (blockMap H (H+A) s t) where
  toFun x := by
    have hp := (hD.space hs ht A x.val).mp x.property
    refine ⟨(⟨_,hp.1⟩,⟨_,hp.2⟩),LinearMap.mem_ker.mpr ?_⟩
    change s.val * (t.val * x.val) - t.val * (s.val * x.val) = 0
    ring
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact mul_add _ _ _
  map_smul' := by
    intro c x
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact mul_smul_comm _ _ _

lemma kernel_bijective (hD : common H s t D) (hs : s ≠ 0) (ht : t ≠ 0) (A : Div k F) :
    Function.Bijective (kernelMap hD hs ht A) := by
  have ht' : t.val ≠ 0 := fun h => ht (Subtype.ext h)
  constructor
  · intro x y he
    apply Subtype.ext
    exact mul_left_cancel₀ ht' (congrArg (fun z => z.val.1.val) he)
  · rintro ⟨⟨u,v⟩,he⟩
    have ha : s.val * u.val - t.val * v.val = 0 := LinearMap.mem_ker.mp he
    let x := u.val / t.val
    have hu : t.val * x = u.val := mul_div_cancel₀ _ ht'
    have hv : s.val * x = v.val := by
      apply mul_left_cancel₀ ht'
      rw [mul_left_comm,hu]
      exact sub_eq_zero.mp ha
    have hx : x ∈ RR (D+A) :=
      (hD.space hs ht A x).mpr ⟨hu.symm ▸ u.property,hv.symm ▸ v.property⟩
    refine ⟨⟨x,hx⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext hu
    · exact Subtype.ext hv

lemma nullity_eq (hc : completeModel k F) (h : presentsGenus B g)
    (hD : common H s t D) (hs : s ≠ 0) (ht : t ≠ 0) (A : Div k F) :
    nullity H (H+A) s t = ell (D+A) := by
  have : FiniteDimensional k (RR (H+A)) := rr_finite hc h _
  have he := (LinearEquiv.ofBijective (kernelMap hD hs ht A)
    (kernel_bijective hD hs ht A)).finrank_eq
  have hd := (blockMap H (H+A) s t).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hd
  unfold nullity ell
  omega

lemma read_pair (hc : completeModel k F) (h : presentsGenus B g)
    (hh : 2 * cutoff B g ≤ deg H) (hs : s ≠ 0) (ht : t ≠ 0)
    (hd : 0 ≤ D) (hD : common H s t D) :
    nullity H H s t = ell D ∧ nullity H (H+H) s t = ell H + deg D := by
  have h1 := nullity_eq hc h hD hs ht 0
  have h2 := nullity_eq hc h hD hs ht H
  have hl := cutoff_ge B g
  have hhd : cutoff B g ≤ deg H := by omega
  have hdd := deg_nonneg hd
  have ha := stable hc h (D := D+H) (by rw [map_add]; omega)
  rw [map_add] at ha
  have hb := stable hc h hhd
  constructor
  · simpa using h1
  · omega

theorem rank_formula [Infinite k] (hc : completeModel k F) (h : presentsGenus B g)
    (hh : 2 * cutoff B g ≤ deg H) :
    spectrum k F g = answers H g := by
  ext c
  constructor
  · rintro ⟨D,hd,h1,h2,rfl⟩
    have hlow : deg D < cutoff B g := by
      by_contra! he
      have := stable hc h he
      omega
    obtain ⟨s,t,hs,ht,hD⟩ := realize hc h hh hd hlow
    obtain ⟨hu,hv⟩ := read_pair hc h hh hs ht hd hD
    refine ⟨(ell D, ell H + deg D),⟨s,t,hs,ht,by rw [hu,hv]⟩,h1,?_,?_⟩ <;> dsimp <;> omega
  · rintro ⟨p,⟨s,t,hs,ht,rfl⟩,h1,h2,rfl⟩
    obtain ⟨D,hd,hD⟩ := common_exists hc hs ht
    obtain ⟨hu,hv⟩ := read_pair hc h hh hs ht hd hD
    dsimp at h1 h2 ⊢
    refine ⟨D,hd,?_,?_,?_⟩ <;> omega

lemma nullity_range (hc : completeModel k F) (h : presentsGenus B g)
    (s t : RR H) (A : Div k F) : nullity H A s t ∈ Icc 0 (2 * ell A) := by
  have : FiniteDimensional k (RR A) := rr_finite hc h _
  have hd := (blockMap H A s t).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hd
  rw [mem_Icc]
  unfold nullity ell
  omega

lemma rankPairs_finite (hc : completeModel k F) (h : presentsGenus B g) (H : Div k F) :
    (rankPairs H).Finite := by
  apply ((finite_Icc 0 (2 * ell H)).prod (finite_Icc 0 (2 * ell (H+H)))).subset
  rintro _ ⟨s,t,hs,ht,rfl⟩
  exact ⟨nullity_range hc h s t H,nullity_range hc h s t (H+H)⟩

lemma finite_answers (hc : completeModel k F) (h : presentsGenus B g) (H : Div k F) :
    (answers H g).Finite := by
  apply ((rankPairs_finite hc h H).image (fun p => p.2 - ell H - 2*(p.1 - 1))).subset
  rintro _ ⟨p,hp,_,_,rfl⟩
  exact ⟨p,hp,rfl⟩

/- Rank and minors over a field. -/
section
variable {J L M N : Type} [Fintype J] [Fintype L] [Fintype M] [Fintype N]

lemma rank_restrict_cols (T : Matrix J L k) (v : M → L) :
    (T.submatrix id v).rank ≤ T.rank := by
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/proofs/mo-294900.lean#L24-L35 (via LTS Wiki)
lemma rank_restrict (T : Matrix J L k) (u : M → J) (v : N → L) :
    (T.submatrix u v).rank ≤ T.rank := by
  have he : (T.submatrix u v).rank = ((T.submatrix id v).transpose.submatrix id u).rank := by
    rw [← Matrix.rank_transpose]
    rfl
  rw [he]
  exact (rank_restrict_cols _ _).trans ((Matrix.rank_transpose _).le.trans (rank_restrict_cols _ _))

omit [Fintype J] in
lemma keep_cols (T : Matrix J L k) {r : ℕ} (hr : r ≤ T.rank) :
    ∃ v : Fin r → L, (T.submatrix id v).rank = r := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent k (Set.range T.col)
  have hf := (Set.finite_range T.col).subset hb
  let := hf.fintype
  have hcard : Fintype.card b = T.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← he]
    have hm : Set.range (Subtype.val : b → _) = b := by ext v; simp
    rw [← finrank_span_eq_card hi,hm]
  choose u hu using fun x : b => hb x.property
  let e : Fin r ↪ b := (Fin.castLEEmb (hr.trans hcard.ge)).trans (Fintype.equivFin b).symm.toEmbedding
  refine ⟨u ∘ e,?_⟩
  have hp : (T.submatrix id (u ∘ e)).col = Subtype.val ∘ e := by
    ext i j
    exact congrFun (hu (e i)) j
  rw [Matrix.rank_eq_finrank_span_cols,hp,finrank_span_eq_card (hi.comp e e.injective),Fintype.card_fin]

lemma rank_minor (T : Matrix J L k) (r : ℕ) :
    r ≤ T.rank ↔ ∃ u : Fin r → J, ∃ v : Fin r → L, (T.submatrix u v).det ≠ 0 := by
  constructor
  · intro hr
    obtain ⟨v,hv⟩ := keep_cols T hr
    obtain ⟨u,hu⟩ := keep_cols (T.submatrix id v).transpose
      (r := r) (by rw [Matrix.rank_transpose,hv])
    have ht : (T.submatrix u v).rank = r := by
      rw [← Matrix.rank_transpose]
      exact hu
    have hi : LinearIndependent k (T.submatrix u v).col := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Fintype.card_fin]
      rw [Matrix.rank_eq_finrank_span_cols] at ht
      exact ht.symm
    exact ⟨u,v, ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hi)).ne_zero⟩
  · rintro ⟨u,v,hv⟩
    have hh := rank_restrict T u v
    rwa [Matrix.rank_of_det_ne_zero hv,Fintype.card_fin] at hh
end

/- Using the Nullstellensatz turns simultaneous exact ranks into a
finite list of radical membership tests. -/
section
variable {I J L M N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
  {T : Matrix J L (Pol k I)} {U : Matrix M N (Pol k I)} {r u : ℕ}
  {x : I ⊕ I → k}

def specialize (x : I ⊕ I → k) (T : Matrix J L (Pol k I)) : Matrix J L k :=
  T.map (aeval x)

omit [Fintype I] [Fintype J] [Fintype L] in
lemma eval_minor (ij : (Fin r → J) × (Fin r → L)) :
    aeval x (T.submatrix ij.1 ij.2).det = ((specialize x T).submatrix ij.1 ij.2).det :=
  RingHom.map_det (aeval (R := k) x).toRingHom (T.submatrix ij.1 ij.2)

omit [Fintype I] in
lemma minor_test :
    (∃ p ∈ minors T r, aeval x p ≠ 0) ↔ r ≤ (specialize x T).rank := by
  rw [rank_minor]
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,hn⟩
    rw [eval_minor] at hn
    exact ⟨i,j,hn⟩
  · rintro ⟨i,j,hn⟩
    exact ⟨_,⟨(i,j),rfl⟩,by rw [eval_minor];exact hn⟩

omit [Fintype I] in
lemma minors_vanish :
    (∀ p ∈ minors T (r+1), aeval x p = 0) ↔ (specialize x T).rank ≤ r := by
  rw [← not_lt, Nat.lt_iff_add_one_le, ← minor_test]
  simp

lemma radical_test [IsAlgClosed k] {f : Pol k I} :
    f ∉ (Ideal.span (minors T (r+1) ∪ minors U (u+1))).radical ↔
    ∃ x : I ⊕ I → k, (specialize x T).rank ≤ r ∧ (specialize x U).rank ≤ u ∧ aeval x f ≠ 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k), mem_vanishingIdeal_iff, zeroLocus_span]
  simp only [Set.mem_ofPred_eq,Set.mem_union,or_imp,forall_and,minors_vanish]
  push Not
  simp only [and_assoc]

lemma detected_iff [IsAlgClosed k] : detected T U r u ↔
    ∃ x : I ⊕ I → k, (∃ i, x (.inl i) ≠ 0) ∧ (∃ j, x (.inr j) ≠ 0) ∧
      (specialize x T).rank = r ∧ (specialize x U).rank = u := by
  constructor
  · rintro ⟨i,j,p,hp,q,hq,h⟩
    obtain ⟨x,ht,hu,hne⟩ := radical_test.mp h
    simp only [map_mul,aeval_X,mul_ne_zero_iff] at hne
    exact ⟨x,⟨i,hne.1.1.1⟩,⟨j,hne.1.1.2⟩,
      le_antisymm ht (minor_test.mp ⟨p,hp,hne.1.2⟩),
      le_antisymm hu (minor_test.mp ⟨q,hq,hne.2⟩)⟩
  · rintro ⟨x,⟨i,hi⟩,⟨j,hj⟩,ht,hu⟩
    obtain ⟨p,hp,hp'⟩ := minor_test.mpr ht.ge
    obtain ⟨q,hq,hq'⟩ := minor_test.mpr hu.ge
    refine ⟨i,j,p,hp,q,hq,radical_test.mpr ⟨x,ht.le,hu.le,?_⟩⟩
    simp only [map_mul,aeval_X,mul_ne_zero_iff]
    exact ⟨⟨⟨hi,hj⟩,hp'⟩,hq'⟩

lemma computed_iff [IsAlgClosed k] (p : ℤ × ℤ) :
    p ∈ computedPairs T U ↔
    ∃ x : I ⊕ I → k, (∃ i, x (.inl i) ≠ 0) ∧ (∃ j, x (.inr j) ≠ 0) ∧
      p = ((Fintype.card L : ℤ) - (specialize x T).rank,
        (Fintype.card N : ℤ) - (specialize x U).rank) := by
  constructor
  · rintro ⟨r,_,u,_,h,hp⟩
    obtain ⟨x,hi,hj,ht,hu⟩ := detected_iff.mp h
    exact ⟨x,hi,hj,by rw [ht,hu,hp]⟩
  · rintro ⟨x,hi,hj,hp⟩
    exact ⟨_,(specialize x T).rank_le_card_width,_,(specialize x U).rank_le_card_width,
      detected_iff.mpr ⟨x,hi,hj,rfl,rfl⟩,hp⟩
end

section tables
variable {I J L M N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]

def leftSec (b : Basis I k (RR H)) (x : I ⊕ I → k) : RR H := b.equivFun.symm (x ∘ Sum.inl)
def rightSec (b : Basis I k (RR H)) (x : I ⊕ I → k) : RR H := b.equivFun.symm (x ∘ Sum.inr)

lemma specialize_table (x : I ⊕ I → k) (b : Basis I k (RR H))
    (v : Basis J k (RR A × RR A)) (w : Basis L k (RR (H+A))) :
    specialize x (table b v w) = matrixFamily v w (leftSec b x,rightSec b x) := by
  have he : (leftSec b x,rightSec b x) =
      (∑ a, x (Sum.inl a) • (b a,(0 : RR H))) +
      ∑ a, x (Sum.inr a) • ((0 : RR H),b a) := by
    apply Prod.ext <;> simp [leftSec,rightSec,Basis.equivFun_symm_apply,Prod.fst_sum,Prod.snd_sum]
  rw [he,map_add,map_sum,map_sum]
  simp only [map_smul]
  ext i j
  simp [specialize,table,Matrix.sum_apply]

lemma family_rank (v : Basis J k (RR A × RR A)) (w : Basis L k (RR (H+A))) (s t : RR H) :
    (matrixFamily v w (s,t)).rank = finrank k (LinearMap.range (blockMap H A s t)) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ w v]
  change finrank k (LinearMap.range (Matrix.toLin v w
    (LinearMap.toMatrix v w (multiplication H A (s,t))))) = _
  rw [Matrix.toLin_toMatrix]
  let f := multiplication H A (s,t)
  have he : Submodule.map (RR (H+A)).subtype (LinearMap.range f) = LinearMap.range (blockMap H A s t) := by
    rw [← LinearMap.range_comp]
    rfl
  exact ((LinearMap.range f).equivMapOfInjective _ (RR (H+A)).subtype_injective).finrank_eq.trans
    (congrArg (fun p : Submodule k F => finrank k p) he)

lemma table_nullity (hc : completeModel k F) (h : presentsGenus B g)
    (x : I ⊕ I → k) (b : Basis I k (RR H))
    (v : Basis J k (RR A × RR A)) (w : Basis L k (RR (H+A))) :
    (Fintype.card J : ℤ) - (specialize x (table b v w)).rank =
      nullity H A (leftSec b x) (rightSec b x) := by
  have : FiniteDimensional k (RR A) := rr_finite hc h _
  rw [specialize_table,family_rank,← finrank_eq_card_basis v,Module.finrank_prod]
  unfold nullity ell
  omega

lemma table_pairs [IsAlgClosed k] (hc : completeModel k F) (h : presentsGenus B g)
    (b : Basis I k (RR H)) (v : Basis J k (RR H × RR H)) (w : Basis L k (RR (H+H)))
    (v' : Basis M k (RR (H+H) × RR (H+H))) (w' : Basis N k (RR (H+(H+H)))) :
    computedPairs (table b v w) (table b v' w') = rankPairs H := by
  ext p
  rw [computed_iff]
  constructor
  · rintro ⟨x,⟨i,hi⟩,⟨j,hj⟩,rfl⟩
    refine ⟨leftSec b x,rightSec b x,?_,?_,?_⟩
    · intro he
      have : x ∘ Sum.inl = 0 := b.equivFun.symm.injective (he.trans (map_zero _).symm)
      exact hi (congrFun this i)
    · intro he
      have : x ∘ Sum.inr = 0 := b.equivFun.symm.injective (he.trans (map_zero _).symm)
      exact hj (congrFun this j)
    · rw [table_nullity hc h,table_nullity hc h]
  · rintro ⟨s,t,hs,ht,rfl⟩
    let x := Sum.elim (b.equivFun s) (b.equivFun t)
    have h₁ : leftSec b x = s := b.equivFun.symm_apply_apply s
    have h₂ : rightSec b x = t := b.equivFun.symm_apply_apply t
    refine ⟨x,?_,?_,?_⟩
    · by_contra! hu
      exact hs (b.equivFun.injective ((funext hu).trans (map_zero _).symm))
    · by_contra! hu
      exact ht (b.equivFun.injective ((funext hu).trans (map_zero _).symm))
    · rw [table_nullity hc h,table_nullity hc h,h₁,h₂]
end tables

theorem calculate :
    ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
      [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F],
    curve k F → ∀ (g : ℕ) (B : Div k F), presentsGenus B g →
    (∃ H : Div k F, deg H = 2 * cutoff B g) ∧
    (∀ A : Div k F, FiniteDimensional k (RR A)) ∧
    ∀ H : Div k F, 2 * cutoff B g ≤ deg H →
    ∀ (I J L M N : Type) [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
      (b : Basis I k (RR H)) (v : Basis J k (RR H × RR H)) (w : Basis L k (RR (H+H)))
      (v' : Basis M k (RR (H+H) × RR (H+H))) (w' : Basis N k (RR (H+(H+H)))),
    let R := computedValues g (table b v w) (table b v' w')
    R.Finite ∧ R = spectrum k F g ∧ ∀ c : ℤ, isCliffordIndex k F g c ↔ IsLeast R c := by
  intro k F _ _ _ _ _ _ hC g B hg
  have hc := hC.2
  refine ⟨⟨Finsupp.single hc.1.some _,deg_single _ _⟩,rr_finite hc hg,?_⟩
  intro H hh I J L M N _ _ _ _ _ b v w v' w' R
  have he : R = answers H g := by
    unfold R computedValues
    rw [table_pairs hc hg,← finrank_eq_card_basis b]
    rfl
  rw [he,← rank_formula hc hg hh]
  have hf := finite_answers hc hg H
  rw [← rank_formula hc hg hh] at hf
  exact ⟨hf,rfl,fun _ => Iff.rfl⟩

end
end OMA.S_mo_127538

open OMA.S_mo_127538

theorem OMA.solution : type_of% @OMA.S_mo_127538.main := by
  exact calculate
