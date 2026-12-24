import OMAStatements.S_mo_187393

/-!
Source: https://mathoverflow.net/questions/187393
Credit: @Cameron-Lyons (Codex)

Enlarging a proper irreducible closed subset by the Abel curve or
its negative grows the length of a chain. Subtracting a point away
from D preserves the base-point condition. This gives the decreasing
bound above degree g. In the opposite direction we show directly
that adding a general point to a rigid divisor below degree g preserves
rigidity. Each exception would supply a function with a new pole,
contradicting the eventual dimension formula if there were too many.
-/

namespace OMA.S_mo_187393
noncomputable section
open Module Set
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {J : Type} [AddCommGroup J] [TopologicalSpace J]

-- Divisor-space lemmas from our companion submission https://lefttosolve.com/r/98520
def cutoff (B : Div k F) (g : ℕ) : ℤ := max 0 (deg B) + g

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

variable {j : Div k F →+ J} {d a : ℤ} {n : ℕ} {Z : Set J}

@[simp] lemma deg_pt (P : Place k F) : deg (pt P) = 1 := deg_single _ _
@[simp] lemma pt_nonneg (P : Place k F) : 0 ≤ pt P := Finsupp.single_nonneg.mpr zero_le_one

lemma eff_zero (he : 0 ≤ E) (h : deg E = 0) : E = 0 := by
  by_contra hn
  have hh : 0 < deg E := Finsupp.sum_pos (f := E) (g := fun _ v => v)
    (fun P hP => lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm) hn
  omega

lemma eff_remove (he : 0 ≤ E) (h : 0 < deg E) :
    ∃ P, 0 ≤ E - pt P := by
  have hn : E ≠ 0 := fun he => h.ne (by rw [he,map_zero])
  obtain ⟨P,hp⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi := Finsupp.mem_support_iff.mp hp
  refine ⟨P,sub_nonneg.mpr ?_⟩
  intro Q
  rw [pt,Finsupp.single_apply]
  split
  · next hq =>
    subst Q
    have h₀ : 0 ≤ E P := he P
    omega
  · exact he Q

lemma Jacobian.ell_finite (h : Jacobian j g) (D : Div k F) : FiniteDimensional k (RR D) := by
  obtain ⟨_,_,hb⟩ := h.genus
  exact rr_finite h.model hb _

lemma Jacobian.pad (h : Jacobian j g) (x : J) (d : ℤ) :
    ∃ E, deg E = d ∧ j E = x := by
  obtain ⟨P,hP⟩ := h.origin
  obtain ⟨E,hE,he⟩ := h.onto x
  exact ⟨E+d • pt P,by simp [hE],by simp [he,hP]⟩

lemma Jacobian.all (h : Jacobian j g) (hd : (g:ℤ) ≤ d) : W j d = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => ?_)
  obtain ⟨_,_,hb⟩ := h.genus
  obtain ⟨E,hE,he⟩ := h.pad x d
  obtain ⟨f,hf,hn⟩ := section_exists hb (D:=E) (by omega)
  obtain ⟨U,hU,hu⟩ := h.model.2 _ hn
  have hd' : deg (E+U) = d := by rw [map_add,hE,hU,add_zero]
  have he' : j E = j (E+U) :=
    (h.divisor E (E+U) (hE.trans hd'.symm)).mpr ⟨f,hn,by intro P;rw [Finsupp.add_apply,hu]⟩
  refine ⟨E+U,?_,hd',he'.symm.trans he⟩
  intro P
  rw [Finsupp.zero_apply,Finsupp.add_apply,hu,add_comm]
  exact obey hf hn P

lemma Jacobian.proper (h : Jacobian j g) (hd : d < (g:ℤ)) : W j d ≠ Set.univ := by
  obtain ⟨B,hB,hb⟩ := h.genus
  obtain ⟨P,hP⟩ := h.origin
  intro he
  obtain ⟨E,hE,hdeg,hj⟩ := (show j B ∈ W j d by rw [he];trivial)
  let U := E + (deg B - d) • pt P
  have hu : 0 ≤ U :=
    add_nonneg hE (zsmul_nonneg (pt_nonneg P) (by omega))
  have hn : deg U = deg B := by simp [U,hdeg]
  have hh : j B = j U := by simp [U,hP,hj]
  obtain ⟨f,hf,hv⟩ := (h.divisor B U hn.symm).mp hh
  have hm : f ∈ RR B := by
    right
    intro Q
    have h₀ : 0 ≤ U Q := hu Q
    rw [hv] at h₀
    omega
  have : FiniteDimensional k (RR B) := h.ell_finite B
  have hfin := hb.1
  unfold gap ell at hfin
  have hz : finrank k (RR B) = 0 := by omega
  have ha := (Module.finrank_zero_iff.mp hz).elim (⟨f,hm⟩ : RR B) 0
  exact hf (congrArg Subtype.val ha)

/- Adding or subtracting the Abel image raises the length of any
chain ending in a proper irreducible closed set. -/
def spread (j : Div k F →+ J) (e : J →+ J) (Z : Set J) : Set J :=
  {z | ∃ y ∈ Z, ∃ P, y + e (j (pt P)) = z}

omit [AddCommGroup J] in
lemma Chain.closed (hz : Chain Z n) : IsClosed Z := by
  cases hz with
  | point hc _ => exact hc
  | next _ _ hc _ => exact hc

omit [AddCommGroup J] in
lemma Chain.irred (hz : Chain Z n) : IsIrreducible Z := by
  cases hz with
  | point _ hi => exact hi
  | next _ _ _ hi => exact hi

lemma Jacobian.cofinite (h : Jacobian j g) {f : J → J} (hf : Continuous f)
    {Y : Set J} (hy : IsClosed Y) {S : Set (Place k F)} (hs : S.Finite)
    (hgood : ∀ P ∉ S, f (j (pt P)) ∈ Y) (P : Place k F) :
    f (j (pt P)) ∈ Y := by
  have := h.infinite
  rcases h.curve_test _ (hy.preimage hf) with ha|hb
  · exact ha P
  obtain ⟨Q,hq⟩ := (hs.union hb).exists_notMem
  exact (hq (Or.inr (hgood Q (fun he => hq (Or.inl he))))).elim

lemma Jacobian.in_spread (h : Jacobian j g) (e : J →+ J) (Z : Set J) :
    Z ⊆ spread j e Z := by
  obtain ⟨P,hP⟩ := h.origin
  exact fun y hy => ⟨y,hy,P,by simp [hP]⟩

lemma Jacobian.spread_irred (h : Jacobian j g) {e : J →+ J} (he : Continuous e)
    (hz : IsIrreducible Z) : IsIrreducible (spread j e Z) := by
  refine ⟨hz.1.mono (h.in_spread e Z),isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro U V hu hv hs
  by_cases hU : spread j e Z ⊆ U
  · exact Or.inl hU
  right
  obtain ⟨_,⟨y,hy,P,rfl⟩,hn⟩ := Set.not_subset.mp hU
  have hc (z : J) : Continuous (fun x => z + e x) := by
    simp only [add_comm z]
    exact (h.shift z).comp he
  rcases h.curve_test _ (hu.preimage (hc y)) with ha|ha
  · exact (hn (ha P)).elim
  rintro _ ⟨v,hv',Q,rfl⟩
  refine h.cofinite (hc v) hv ha (fun R hr => ?_) Q
  let f := fun z => z + e (j (pt R))
  have hir := hz.image f (h.shift _).continuousOn
  have hi : f '' Z ⊆ U ∪ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hs ⟨z,hz,R,rfl⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hir.2 U V hu hv hi with h₁|h₂
  · exact (hr (h₁ ⟨y,hy,rfl⟩)).elim
  · exact h₂ ⟨v,hv',rfl⟩

omit [TopologicalSpace J] in
lemma spread_stable {e : J →+ J} (hs : spread j e Z ⊆ Z)
    {x : J} (hx : x ∈ Z) (hd : 0 ≤ D) : x + e (j D) ∈ Z := by
  suffices ∀ m : ℕ, ∀ E : Div k F, 0 ≤ E → deg E = m → x + e (j E) ∈ Z from
    this _ _ hd (Int.toNat_of_nonneg (deg_nonneg hd)).symm
  intro m
  induction m with
  | zero =>
    intro E he hE
    rw [Nat.cast_zero] at hE
    simpa [eff_zero he hE] using hx
  | succ m ih =>
    intro E he hE
    obtain ⟨P,hP⟩ := eff_remove he (by omega)
    have hh := ih _ hP (by rw [map_sub,deg_pt];omega)
    apply hs
    exact ⟨_,hh,P,by simp [map_sub,add_assoc]⟩

lemma Jacobian.raise (h : Jacobian j g) (hz : Chain Z n) (hn : Z ≠ Set.univ)
    {e : J →+ J} (he : Continuous e) (he' : Function.Surjective e) :
    Chain (closure (spread j e Z)) (n+1) := by
  refine .next hz ⟨(h.in_spread e Z).trans subset_closure,?_⟩ isClosed_closure
    (h.spread_irred he hz.irred).closure
  intro hsub
  obtain ⟨x,hx⟩ := hz.irred.1
  apply hn
  refine Set.eq_univ_of_forall (fun z => ?_)
  obtain ⟨y,hy⟩ := he' (z-x)
  obtain ⟨E,hE,_,rfl⟩ := (show y ∈ W j g by rw [h.all le_rfl];trivial)
  have hg := spread_stable (subset_closure.trans hsub) hx hE
  rwa [hy,add_sub_cancel] at hg

variable {u : J}

lemma Jacobian.slice_closed (h : Jacobian j g) (u : J) (a : ℤ) :
    IsClosed (slice j u a) := by
  simp only [slice,sub_eq_add_neg]
  exact (h.proper_abel a).preimage (h.shift (-u))

lemma Jacobian.slice_proper (h : Jacobian j g) (ha : a < (g:ℤ)) (u : J) :
    slice j u a ≠ Set.univ := by
  intro he
  apply h.proper ha
  apply Set.eq_univ_of_forall
  intro y
  have hh : (y+u)-u ∈ W j a := show y+u ∈ slice j u a by rw [he];trivial
  simpa using hh

omit [TopologicalSpace J] in
lemma spread_slice (ha : 0 ≤ a) (u : J) :
    spread j (AddMonoidHom.id J) (slice j u a) = slice j u (a+1) := by
  ext x
  constructor
  · rintro ⟨y,⟨E,hE,hd,he⟩,P,rfl⟩
    refine ⟨E+pt P,add_nonneg hE (pt_nonneg _),by simp [hd],?_⟩
    rw [map_add,he,AddMonoidHom.id_apply]
    abel
  · rintro ⟨E,hE,hd,he⟩
    obtain ⟨P,hp⟩ := eff_remove hE (by omega)
    refine ⟨x-j (pt P),⟨_,hp,by rw [map_sub,deg_pt];omega,?_⟩,P,sub_add_cancel _ _⟩
    rw [map_sub,he]
    abel

lemma Jacobian.slice_chain (h : Jacobian j g) (u : J) {i : ℕ} (hi : i ≤ g) :
    Chain (slice j u i) i := by
  induction i with
  | zero =>
    have he : slice j u 0 = {u} := by
      ext x
      constructor
      · rintro ⟨E,hE,hd,he⟩
        rw [eff_zero hE hd,map_zero] at he
        exact sub_eq_zero.mp he.symm
      · rintro rfl
        exact ⟨0,le_rfl,map_zero _,by simp⟩
    rw [Nat.cast_zero]
    exact .point (h.slice_closed _ _) (he.symm ▸ isIrreducible_singleton)
  | succ i ih =>
    have ha : (i:ℤ) < g := by omega
    have hr := h.raise (ih (by omega)) (h.slice_proper ha u)
      (e := AddMonoidHom.id J) continuous_id Function.surjective_id
    rw [spread_slice (by omega), (h.slice_closed _ _).closure_eq] at hr
    rw [Nat.cast_succ]
    exact hr

lemma Jacobian.whole_chain (h : Jacobian j g) : Chain (Set.univ : Set J) g := by
  have he : slice j 0 g = Set.univ := by
    ext x
    change (x-0 ∈ W j g) ↔ _
    rw [h.all le_rfl]
    simp
  rw [← he]
  exact h.slice_chain _ le_rfl

lemma Jacobian.slice_limit (h : Jacobian j g) (hz : Chain Z n)
    (hs : Z ⊆ slice j u a) : (n:ℤ) ≤ a := by
  have ha : 0 ≤ a := by
    obtain ⟨x,hx⟩ := hz.irred.1
    obtain ⟨E,hE,hd,_⟩ := hs hx
    exact hd ▸ deg_nonneg hE
  by_cases he : (g:ℤ) ≤ a
  · have := h.ambient _ _ hz
    omega
  have hide : ∀ i : ℕ, a+i ≤ g →
      ∃ T ⊆ slice j u (a+i), Chain T (n+i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero,add_zero]
      exact ⟨Z,hs,hz⟩
    | succ i ih =>
      intro hi
      obtain ⟨T,hT,ht⟩ := ih (by omega)
      have hn : T ≠ Set.univ := by
        intro ht'
        apply h.slice_proper (show a+i < (g:ℤ) by omega) u
        exact Set.eq_univ_of_forall (fun x => hT (by rw [ht'];trivial))
      refine ⟨_,?_,h.raise ht hn (e:=AddMonoidHom.id J) continuous_id Function.surjective_id⟩
      apply closure_minimal _ (h.slice_closed _ _)
      rw [Nat.cast_succ,← add_assoc,← spread_slice (by omega)]
      rintro x ⟨y,hy,P,hx⟩
      exact ⟨y,hT hy,P,hx⟩
  obtain ⟨T,_,hT⟩ := hide ((g:ℤ)-a).toNat (by omega)
  have := h.ambient _ _ hT
  omega

/- A point off the prescribed support may be subtracted. Vary it, then
take closure to recover the whole negative Abel image. -/
omit [TopologicalSpace J] in
lemma effective_in_slice (j : Div k F →+ J) (D : Div k F) (d : ℤ) :
    effectiveLocus j D d ⊆ slice j (j D) (d-deg D) := by
  rintro x ⟨hx,E,hE,hd,he⟩
  exact ⟨E-D,sub_nonneg.mpr (hx E hE hd he),by rw [map_sub,hd],by rw [map_sub,he]⟩

lemma Jacobian.eff_bound (h : Jacobian j g) (D : Div k F) (d : ℤ) :
    bound (effectiveLocus j D d) (d - deg D) := by
  rintro n ⟨Z,hz,hchain⟩
  exact h.slice_limit hchain (hz.trans (closure_minimal
    (effective_in_slice _ _ _) (h.slice_closed _ _)))

lemma Jacobian.nonempty_systems (h : Jacobian j g) (D : Div k F) (hd : (g:ℤ) ≤ d) :
    X j D d = effectiveLocus j D d := by
  rw [effectiveLocus,h.all hd,Set.inter_univ]

omit [TopologicalSpace J] in
lemma base_drop {P : Place k F} (hp : P ∉ D.support) {x : J} (hx : x ∈ X j D (d+1)) :
    x - j (pt P) ∈ X j D d := by
  intro E hE hd he
  have hh := hx (E + pt P) (add_nonneg hE (pt_nonneg _)) (by simp [hd])
    (by rw [map_add,he,sub_add_cancel])
  intro Q
  by_cases heq : P = Q
  · subst Q
    rw [Finsupp.notMem_support_iff.mp hp]
    exact hE P
  · have := hh Q
    simpa [pt,Finsupp.single_apply,heq] using this

lemma Jacobian.minus_step (h : Jacobian j g) (D : Div k F) (d : ℤ) :
    closure (spread j (-AddMonoidHom.id J) (closure (X j D (d+1)))) ⊆ closure (X j D d) := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨y,hy,P,rfl⟩
  let V := closure (X j D d)
  have hf (v : J) : Continuous (fun x => v + -x) := by
    simp only [add_comm v]
    exact (h.shift v).comp h.inv
  have hp : ∀ x ∈ X j D (d+1), x + -j (pt P) ∈ V := by
    intro x hx
    refine h.cofinite (hf x) isClosed_closure D.support.finite_toSet (fun Q hq => ?_) P
    rw [← sub_eq_add_neg]
    exact subset_closure (base_drop hq hx)
  have ht : X j D (d+1) ⊆ (fun z => z + -j (pt P)) ⁻¹' V := fun _ he => hp _ he
  exact (closure_minimal ht (isClosed_closure.preimage (h.shift _))) hy

lemma Jacobian.upper (h : Jacobian j g) (hm : 0 < deg D) (r : ℕ) :
    closure (X j D (g+r : ℤ)) ≠ Set.univ ∧ bound (X j D (g+r : ℤ)) ((g:ℤ)-deg D-r) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,add_zero,sub_zero,h.nonempty_systems D le_rfl]
    refine ⟨?_,h.eff_bound _ _⟩
    intro he
    have hh := closure_minimal (effective_in_slice j D g) (h.slice_closed _ _)
    rw [he] at hh
    exact h.slice_proper (show (g:ℤ)-deg D < g by omega) _
      (Set.eq_univ_of_forall (fun x => hh (Set.mem_univ x)))
  | succ r ih =>
    rw [Nat.cast_succ,← add_assoc]
    have hm' := h.minus_step D (g+r)
    have incl : closure (X j D (g+r+1)) ⊆ closure (X j D (g+r)) :=
      (h.in_spread _ _).trans (subset_closure.trans hm')
    have hn : closure (X j D (g+r+1)) ≠ Set.univ := by
      intro he
      exact ih.1 (Set.eq_univ_of_forall (fun x => incl (by rw [he];trivial)))
    refine ⟨hn,?_⟩
    rintro n ⟨Z,hz,hh⟩
    have hn' : Z ≠ Set.univ := by
      intro he
      exact hn (Set.eq_univ_of_forall (fun x => hz (by rw [he];trivial)))
    have hu := h.raise hh hn' (e := -AddMonoidHom.id J) h.inv (fun x => ⟨-x,neg_neg x⟩)
    have hh' : closure (spread j (-AddMonoidHom.id J) Z) ⊆ closure (X j D (g+r)) := by
      apply Set.Subset.trans _ hm'
      apply closure_mono
      rintro _ ⟨x,hx,P,rfl⟩
      exact ⟨x,hz hx,P,rfl⟩
    have := ih.2 (n+1) ⟨_,hh',hu⟩
    omega

lemma Jacobian.dense_small (h : Jacobian j g) (D : Div k F) (hd : d < (g:ℤ)) :
    closure (X j D d) = Set.univ := by
  have hs : Set.univ ⊆ W j d ∪ closure (X j D d) := by
    intro x _
    by_cases hx : x ∈ W j d
    · exact Or.inl hx
    · exact Or.inr (subset_closure (fun E hE hD he => (hx ⟨E,hE,hD,he⟩).elim))
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp h.whole_chain.irred.2
    _ _ (h.proper_abel d) isClosed_closure hs with h₁|h₂
  · exact (h.proper hd (Set.eq_univ_of_forall (fun x => h₁ (Set.mem_univ x)))).elim
  · exact Set.eq_univ_of_forall (fun x => h₂ (Set.mem_univ x))

lemma Jacobian.full_dim (h : Jacobian j g) {Y : Set J} (he : closure Y = Set.univ) :
    dimension Y g := by
  refine ⟨?_,g,rfl,_,le_of_eq he.symm,h.whole_chain⟩
  rintro i ⟨Z,_,hz⟩
  exact Int.ofNat_le.mpr (h.ambient Z i hz)

lemma Jacobian.unique_member (h : Jacobian j g) (hd : rigid D)
    (he : 0 ≤ E) (he' : deg E = deg D) (hj : j E = j D) : D = E := by
  obtain ⟨f,hf,hu⟩ := (h.divisor D E he'.symm).mp hj.symm
  have hF : f ∈ RR D := by
    right
    intro P
    have hh : 0 ≤ E P := he P
    rw [hu] at hh
    omega
  rw [show RR D = RR 0 from hd] at hF
  have hle : 0 ≤ E-D := by
    intro P
    have := obey hF hf P
    rw [Finsupp.zero_apply,Finsupp.sub_apply,hu]
    simp only [Finsupp.zero_apply] at this
    omega
  exact (sub_eq_zero.mp (eff_zero hle (by rw [map_sub,he',sub_self]))).symm

lemma Jacobian.necessary (h : Jacobian j g) (hd : 0 ≤ D)
    {x : J} (hx : x ∈ effectiveLocus j D d) : rigid D := by
  apply le_antisymm _ (rr_mono hd)
  intro f hf
  by_cases hf0 : f = 0
  · simp [hf0]
  right
  intro P
  obtain ⟨U,hU,hu⟩ := h.model.2 f hf0
  let attained := fun n : ℕ => ∃ E : Div k F,
    0 ≤ E ∧ deg E = d ∧ j E = x ∧ E P = (n:ℤ)
  have hne : ∃ n : ℕ, attained n := by
    obtain ⟨E,hE,hdeg,he⟩ := hx.2
    exact ⟨_,E,hE,hdeg,he,(Int.toNat_of_nonneg (hE P)).symm⟩
  obtain ⟨E,hE,hdeg,hj,hp⟩ := Nat.find_spec hne
  have hsmall := hx.1 E hE hdeg hj
  have heff : 0 ≤ E+U := by
    intro Q
    have he := obey (rr_mono hsmall hf) hf0 Q
    rw [Finsupp.zero_apply,Finsupp.add_apply,hu,add_comm]
    exact he
  have hh : deg (E+U) = d := by rw [map_add,hU,add_zero,hdeg]
  have he : j E = j (E+U) :=
    (h.divisor E (E+U) (hdeg.trans hh.symm)).mpr ⟨_,hf0,fun Q => by rw [Finsupp.add_apply,hu]⟩
  have hv : 0 ≤ (E+U) P := heff P
  have hb : attained ((E+U) P).toNat := ⟨_,heff,hh,he.symm.trans hj,(Int.toNat_of_nonneg hv).symm⟩
  have hlo := Nat.find_min' hne hb
  simp only [Finsupp.add_apply,hu] at hv hlo
  rw [Finsupp.zero_apply]
  omega

@[simp] lemma pts_apply (T : Finset (Place k F)) (Q : Place k F) :
    pts T Q = if Q ∈ T then 1 else 0 := by
  simp [pts,pt,Finsupp.finsetSum_apply,Finsupp.single_apply]

@[simp] lemma deg_pts (T : Finset (Place k F)) : deg (pts T) = T.card := by
  simp [pts,map_sum]

lemma pts_nonneg (T : Finset (Place k F)) : 0 ≤ pts T :=
  Finset.sum_nonneg (fun P _ => pt_nonneg P)

lemma reduced_le (hD : 0 ≤ D) : pts D.support ≤ D := by
  intro Q
  rw [pts_apply]
  split
  · next hq =>
    have := Finsupp.mem_support_iff.mp hq
    have hh : 0 ≤ D Q := hD Q
    omega
  · exact hD Q

lemma Jacobian.ell_one (h : Jacobian j g) (hD : 0 ≤ D) : 1 ≤ ell D := by
  have hm : (1:F) ∈ RR D := by
    right
    intro P
    have hh := P.trivial 1 one_ne_zero
    rw [map_one] at hh
    rw [hh,zero_add]
    exact hD P
  have : FiniteDimensional k (RR D) := h.ell_finite _
  have : Nontrivial (RR D) := ⟨⟨⟨1,hm⟩,0,fun he => one_ne_zero (congrArg Subtype.val he)⟩⟩
  have hn := Module.finrank_pos (R:=k) (M:=RR D)
  unfold ell
  omega

lemma Jacobian.rigid_exceptions (h : Jacobian j g) (hD : 0 ≤ D)
    (hr : rigid D) (hd : deg D < g) : {P | ¬rigid (D+pt P)}.Finite := by
  let S := {P | ¬rigid (D+pt P)}
  have hi : ∀ T : Finset (Place k F), ↑T ⊆ S → ell D + T.card ≤ ell (D+pts T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [pts]
    | @insert P T hP ih =>
      intro hs
      have hb : ¬rigid (D+pt P) := hs (Finset.mem_insert_self _ _)
      have hh := ih (fun _ hu => hs (Finset.mem_insert_of_mem hu))
      have hne : ¬(RR (D+pt P) : Set F) ⊆ RR D := by
        intro hle
        have he : RR (D+pt P) = RR D :=
          le_antisymm hle (rr_mono (le_add_of_nonneg_right (pt_nonneg _)))
        exact hb (he.trans hr)
      obtain ⟨f,hf,hn⟩ := Set.not_subset.mp hne
      have hf0 : f ≠ 0 := fun h0 => hn (Or.inl h0)
      have hlt : RR (D+pts T) < RR (D+pts (insert P T)) := by
        have he : pts (insert P T) = pt P + pts T := Finset.sum_insert hP
        rw [he,← add_assoc]
        refine lt_of_le_not_ge (rr_mono (add_le_add_left (le_add_of_nonneg_right (pt_nonneg _)) _)) ?_
        intro hle
        have hf' := hle (rr_mono (le_add_of_nonneg_right (pts_nonneg T)) hf)
        apply hn
        right
        intro Q
        by_cases heq : P = Q
        · subst Q
          simpa [hP] using obey hf' hf0 P
        · simpa [pt,Finsupp.single_apply,heq] using obey hf hf0 Q
      have : FiniteDimensional k (RR (D+pts (insert P T))) := h.ell_finite _
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      rw [Finset.card_insert_of_notMem hP]
      unfold ell at *
      omega
  by_contra hn
  obtain ⟨T,ht,hcard⟩ := Set.Infinite.exists_subset_card_eq (show S.Infinite from hn) (2*g+1)
  obtain ⟨B,hB,hb⟩ := h.genus
  have h₁ := deg_nonneg hD
  have hh := hi T ht
  have hs := stable h.model hb (D:=D+pts T) (by rw [map_add,deg_pts];unfold cutoff;omega)
  rw [map_add,deg_pts] at hs
  have := h.ell_one hD
  omega

lemma Jacobian.rigid_image (h : Jacobian j g) (hD : 0 ≤ D) (hr : rigid D)
    (hn : deg D + n ≤ g) :
    slice j (j D) n ⊆ closure (effectiveLocus j D (deg D+n)) := by
  induction n generalizing D with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    rintro x ⟨E,hE,he,hh⟩
    rw [eff_zero hE he,map_zero] at hh
    rw [sub_eq_zero.mp hh.symm]
    exact subset_closure ⟨fun _ hE he hj => le_of_eq (h.unique_member hr hE he hj),
      D,hD,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ,← spread_slice (show (0:ℤ) ≤ n by omega)]
    rintro _ ⟨y,⟨E,hE,he,hy⟩,P,rfl⟩
    have hc : Continuous (fun z : J => y+z) := by
      simp only [add_comm y]
      exact h.shift _
    refine h.cofinite hc isClosed_closure (h.rigid_exceptions hD hr (by omega))
      (fun Q hq => ?_) P
    have hh : rigid (D+pt Q) := by
      by_contra hn
      exact hq hn
    have hh' := ih (add_nonneg hD (pt_nonneg Q)) hh (by rw [map_add,deg_pt];omega)
    have hu : y + j (pt Q) ∈ slice j (j (D+pt Q)) n :=
      ⟨E,hE,he,by rw [map_add,hy];abel⟩
    rw [map_add deg,deg_pt,show deg D+1+(n:ℤ) = deg D+(n+1) by omega] at hh'
    apply Set.mem_of_mem_of_subset (hh' hu)
    apply closure_mono
    rintro z ⟨hz,hw⟩
    exact ⟨fun A hA ha he => (le_add_of_nonneg_right (pt_nonneg Q)).trans
      (hz A hA ha he),hw⟩

lemma Jacobian.rigid_dim (h : Jacobian j g) (hD : 0 ≤ D) (hr : rigid D)
    (hm : deg D ≤ d) (hd : d ≤ g) :
    closure (effectiveLocus j D d) = slice j (j D) (d-deg D) ∧
    dimension (effectiveLocus j D d) (d-deg D) := by
  let i := (d-deg D).toNat
  have hi : (i:ℤ) = d-deg D := Int.toNat_of_nonneg (by omega)
  have hh := h.rigid_image (n:=i) hD hr (by omega)
  rw [hi,show deg D+(d-deg D) = d by omega] at hh
  have hx := h.slice_chain (j D) (i:=i) (by have := deg_nonneg hD;omega)
  rw [hi] at hx
  exact ⟨Set.Subset.antisymm
    (closure_minimal (effective_in_slice _ _ _) (h.slice_closed _ _)) hh,
    h.eff_bound _ _,i,hi,_,hh,hx⟩

lemma Jacobian.empty_support (h : Jacobian j g) (hd : 0 ≤ d) :
    X j 0 d = Set.univ ∧ dimension (effectiveLocus j 0 d) (min d g) := by
  have he : X j 0 d = Set.univ := Set.eq_univ_of_forall (fun _ _ hE _ _ => hE)
  refine ⟨he,?_⟩
  rcases le_total d (g:ℤ) with hl|hl
  · have hh := (h.rigid_dim (D:=0) le_rfl rfl (by rwa [map_zero]) hl).2
    simpa [min_eq_left hl] using hh
  · rw [min_eq_right hl,← h.nonempty_systems _ hl,he]
    exact h.full_dim closure_univ

lemma Jacobian.negative (h : Jacobian j g) {Y : Set J}
    (hb : bound Y a) (ha : a < 0) : Y = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hc : Chain ({x} : Set J) 0 := by
    have hh := h.slice_chain x (i:=0) (Nat.zero_le _)
    have he : slice j x 0 = {x} := by
      ext y
      constructor
      · rintro ⟨E,hE,hd,he⟩
        rw [eff_zero hE hd,map_zero] at he
        exact sub_eq_zero.mp he.symm
      · rintro rfl
        exact ⟨0,le_rfl,map_zero _,by simp⟩
    simpa [he] using hh
  have := hb _ ⟨_,Set.singleton_subset_iff.mpr (subset_closure hx),hc⟩
  omega

theorem classify :
    ∀ (k F J : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
      [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [AddCommGroup J] [TopologicalSpace J] (j : Div k F →+ J) (g : ℕ),
    FunctionField k F → Jacobian j g →
    ∀ (E : Div k F) (d : ℤ), 0 ≤ E → deg E < d →
    let D := pts E.support
    let m := deg D
    let Y := effectiveLocus j D d
    (m = 0 → X j D d = Set.univ ∧ dimension Y (min d g)) ∧
    (d < g → closure (X j D d) = Set.univ ∧ dimension (X j D d) g) ∧
    ((g:ℤ) ≤ d → X j D d = Y) ∧
    (¬rigid D → Y = ∅) ∧
    (0 < m → bound Y (min d (2*g-d)-m) ∧ (2*g-d < m → Y = ∅)) ∧
    (d ≤ g → rigid D →
      closure Y = slice j (j D) (d-m) ∧ dimension Y (d-m)) := by
  intro k F J _ _ _ _ _ _ _ _ j g _ h E d he hd D m Y
  have hD : 0 ≤ D := pts_nonneg _
  have hlo : m < d := by
    have h₁ := deg_nonneg (sub_nonneg.mpr (reduced_le he))
    rw [map_sub] at h₁
    change deg E - m ≥ 0 at h₁
    omega
  refine ⟨?_,fun ha => ⟨h.dense_small D ha,h.full_dim (h.dense_small D ha)⟩,
    h.nonempty_systems _,?_,?_,fun ha hr => h.rigid_dim hD hr hlo.le ha⟩
  · intro hm
    unfold Y
    rw [eff_zero hD hm]
    exact h.empty_support (by omega)
  · intro hn
    exact Set.eq_empty_of_forall_notMem (fun _ hx => hn (h.necessary hD hx))
  · intro hm
    have hb : bound Y (min d (2*g-d)-m) := by
      rcases le_total d (g:ℤ) with ha|ha
      · rw [min_eq_left (by omega)]
        exact h.eff_bound _ _
      let r := (d-(g:ℤ)).toNat
      have hr : (r:ℤ) = d - g := Int.toNat_of_nonneg (by omega)
      have hu := (h.upper (D:=D) hm r).2
      rw [show (g:ℤ)+r = d by omega,h.nonempty_systems _ ha] at hu
      rw [min_eq_right (by omega),show 2*(g:ℤ)-d-m = g-deg D-(r:ℤ) by change 2*(g:ℤ)-d-m = g-m-(r:ℤ);omega]
      exact hu
    exact ⟨hb,fun ha => h.negative hb (by omega)⟩

end
end OMA.S_mo_187393

open OMA.S_mo_187393

theorem OMA.solution : type_of% @OMA.S_mo_187393.main := by
  exact classify
