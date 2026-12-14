import OMAStatements.S_mo_352571
import Mathlib

namespace OMA.S_mo_352571.Proof

open CategoryTheory Limits Pretriangulated

section Algebra

variable (R : Type 0) [CommRing R] (r : R)

/-- Transfinite powers `r^β M` of multiplication by `r` on an `R`-module `M`,
defined uniformly by `r^β M = ⋂_{γ < β} r • (r^γ M)`. -/
private noncomputable def rPow (M : Type 0) [AddCommGroup M] [Module R M] :
    Ordinal.{0} → Submodule R M :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
    fun β ih => ⨅ (γ : Ordinal.{0}) (hγ : γ < β), (ih γ hγ).map (LinearMap.lsmul R M r)

private lemma rPow_eq (M : Type 0) [AddCommGroup M] [Module R M] (β : Ordinal.{0}) :
    rPow R r M β =
      ⨅ (γ : Ordinal.{0}) (_ : γ < β), (rPow R r M γ).map (LinearMap.lsmul R M r) := by
  unfold rPow
  rw [WellFounded.fix_eq]

private lemma mem_rPow_iff {M : Type 0} [AddCommGroup M] [Module R M]
    {β : Ordinal.{0}} {x : M} :
    x ∈ rPow R r M β ↔ ∀ γ < β, ∃ y ∈ rPow R r M γ, r • y = x := by
  rw [rPow_eq]
  simp only [Submodule.mem_iInf, Submodule.mem_map, LinearMap.lsmul_apply]

private lemma rPow_antitone (M : Type 0) [AddCommGroup M] [Module R M]
    {α β : Ordinal.{0}} (h : α ≤ β) :
    rPow R r M β ≤ rPow R r M α := by
  intro x hx
  rw [mem_rPow_iff] at hx ⊢
  intro γ hγ
  exact hx γ (lt_of_lt_of_le hγ h)

private lemma rPow_succ (M : Type 0) [AddCommGroup M] [Module R M] (α : Ordinal.{0}) :
    rPow R r M (α + 1) = (rPow R r M α).map (LinearMap.lsmul R M r) := by
  ext x
  rw [mem_rPow_iff, Submodule.mem_map]
  constructor
  · intro hx
    simpa [LinearMap.lsmul_apply] using hx α (Order.lt_succ α)
  · rintro ⟨y, hy, rfl⟩ γ hγ
    have hγα : γ ≤ α := Order.lt_succ_iff.mp hγ
    exact ⟨y, rPow_antitone R r M hγα hy, rfl⟩

private lemma rPow_map {M N : Type 0} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (β : Ordinal.{0}) :
    (rPow R r M β).map φ ≤ rPow R r N β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_rPow_iff] at hx
    rw [mem_rPow_iff]
    intro γ hγ
    obtain ⟨y, hy, rfl⟩ := hx γ hγ
    refine ⟨φ y, ih γ hγ ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul]

/-- Small index type representing ordinals strictly below `α`. -/
private structure Idx (α : Ordinal.{0}) : Type 0 where
  val : Shrink.{0} (Set.Iio α)

private noncomputable def Idx.toOrd {α : Ordinal.{0}} (i : Idx α) : Ordinal.{0} :=
  ((equivShrink (Set.Iio α)).symm i.val).1

private lemma Idx.toOrd_lt {α : Ordinal.{0}} (i : Idx α) : i.toOrd < α :=
  ((equivShrink (Set.Iio α)).symm i.val).2

private lemma Idx.toOrd_injective {α : Ordinal.{0}} : Function.Injective (@Idx.toOrd α) := by
  intro a b h
  cases a; cases b
  congr 1
  apply (equivShrink (Set.Iio α)).symm.injective
  exact Subtype.ext h

private noncomputable def Idx.ofLt {α : Ordinal.{0}} {γ : Ordinal.{0}} (h : γ < α) : Idx α :=
  ⟨equivShrink (Set.Iio α) ⟨γ, h⟩⟩

@[simp]
private lemma Idx.toOrd_ofLt {α : Ordinal.{0}} {γ : Ordinal.{0}} (h : γ < α) :
    (Idx.ofLt h).toOrd = γ := by
  simp [Idx.ofLt, Idx.toOrd]

@[simp]
private lemma Idx.ofLt_toOrd {α : Ordinal.{0}} (i : Idx α) :
    Idx.ofLt i.toOrd_lt = i := by
  apply Idx.toOrd_injective
  simp

private noncomputable instance (α : Ordinal.{0}) : LinearOrder (Idx α) :=
  LinearOrder.lift' Idx.toOrd Idx.toOrd_injective

private lemma Idx.le_iff {α : Ordinal.{0}} {i j : Idx α} : i ≤ j ↔ i.toOrd ≤ j.toOrd := Iff.rfl
private lemma Idx.lt_iff {α : Ordinal.{0}} {i j : Idx α} : i < j ↔ i.toOrd < j.toOrd := Iff.rfl

private abbrev FreeV (α : Ordinal.{0}) : Type 0 := Finset (Idx α) →₀ R

private noncomputable def relE (α : Ordinal.{0}) : Submodule R (FreeV R α) :=
  Submodule.span R {x | ∃ (s : Finset (Idx α)) (hs : s.Nonempty),
    x = Finsupp.single (s.erase (s.min' hs)) 1 - r • Finsupp.single s 1}

private noncomputable def relN (α : Ordinal.{0}) : Submodule R (FreeV R α) :=
  relE R r α ⊔ Submodule.span R {r • Finsupp.single (∅ : Finset (Idx α)) 1}

private def EMod (α : Ordinal.{0}) : Type 0 := FreeV R α ⧸ relE R r α
private def NMod (α : Ordinal.{0}) : Type 0 := FreeV R α ⧸ relN R r α

private noncomputable instance (α : Ordinal.{0}) : AddCommGroup (EMod R r α) :=
  Submodule.Quotient.addCommGroup (relE R r α)

private noncomputable instance (α : Ordinal.{0}) : Module R (EMod R r α) :=
  Submodule.Quotient.module (relE R r α)

private noncomputable instance (α : Ordinal.{0}) : AddCommGroup (NMod R r α) :=
  Submodule.Quotient.addCommGroup (relN R r α)

private noncomputable instance (α : Ordinal.{0}) : Module R (NMod R r α) :=
  Submodule.Quotient.module (relN R r α)

private noncomputable def mkE (α : Ordinal.{0}) : FreeV R α →ₗ[R] EMod R r α :=
  Submodule.mkQ (relE R r α)

private noncomputable def mkN (α : Ordinal.{0}) : FreeV R α →ₗ[R] NMod R r α :=
  Submodule.mkQ (relN R r α)

private noncomputable def liftE (α : Ordinal.{0}) {M : Type 0} [AddCommGroup M] [Module R M]
    (Φ : FreeV R α →ₗ[R] M) (h : relE R r α ≤ LinearMap.ker Φ) : EMod R r α →ₗ[R] M :=
  Submodule.liftQ (relE R r α) Φ h

private noncomputable def liftN (α : Ordinal.{0}) {M : Type 0} [AddCommGroup M] [Module R M]
    (Φ : FreeV R α →ₗ[R] M) (h : relN R r α ≤ LinearMap.ker Φ) : NMod R r α →ₗ[R] M :=
  Submodule.liftQ (relN R r α) Φ h

@[simp]
private lemma liftE_mkE (α : Ordinal.{0}) {M : Type 0} [AddCommGroup M] [Module R M]
    (Φ : FreeV R α →ₗ[R] M) (h : relE R r α ≤ LinearMap.ker Φ) (x : FreeV R α) :
    liftE R r α Φ h (mkE R r α x) = Φ x := rfl

@[simp]
private lemma liftN_mkN (α : Ordinal.{0}) {M : Type 0} [AddCommGroup M] [Module R M]
    (Φ : FreeV R α →ₗ[R] M) (h : relN R r α ≤ LinearMap.ker Φ) (x : FreeV R α) :
    liftN R r α Φ h (mkN R r α x) = Φ x := rfl

private lemma mkN_surjective (α : Ordinal.{0}) : Function.Surjective (mkN R r α) :=
  Submodule.mkQ_surjective (relN R r α)

private noncomputable def genE (α : Ordinal.{0}) (s : Finset (Idx α)) : EMod R r α :=
  mkE R r α (Finsupp.single s 1)

private noncomputable def genN (α : Ordinal.{0}) (s : Finset (Idx α)) : NMod R r α :=
  mkN R r α (Finsupp.single s 1)

private noncomputable def qMap (α : Ordinal.{0}) : EMod R r α →ₗ[R] NMod R r α :=
  Submodule.factor (le_sup_left : relE R r α ≤ relN R r α)

private lemma qMap_genE (α : Ordinal.{0}) (s : Finset (Idx α)) :
    qMap R r α (genE R r α s) = genN R r α s := rfl

private lemma genE_rel (α : Ordinal.{0}) {s : Finset (Idx α)} (hs : s.Nonempty) :
    genE R r α (s.erase (s.min' hs)) = r • genE R r α s := by
  have hmem : Finsupp.single (s.erase (s.min' hs)) 1 - r • Finsupp.single s 1 ∈ relE R r α :=
    Submodule.subset_span ⟨s, hs, rfl⟩
  have hq : mkE R r α (Finsupp.single (s.erase (s.min' hs)) 1 - r • Finsupp.single s 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [map_sub, map_smul, sub_eq_zero] at hq
  exact hq

private lemma genN_rel (α : Ordinal.{0}) {s : Finset (Idx α)} (hs : s.Nonempty) :
    genN R r α (s.erase (s.min' hs)) = r • genN R r α s := by
  simpa [qMap_genE, map_smul] using congrArg (qMap R r α) (genE_rel R r α hs)

private lemma genN_empty_rel (α : Ordinal.{0}) :
    r • genN R r α ∅ = 0 := by
  have hmem : r • Finsupp.single (∅ : Finset (Idx α)) 1 ∈ relN R r α :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hq : mkN R r α (r • Finsupp.single (∅ : Finset (Idx α)) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [map_smul] at hq
  exact hq

private noncomputable def jMap (α : Ordinal.{0}) : R →ₗ[R] EMod R r α :=
  LinearMap.toSpanSingleton R (EMod R r α) (genE R r α ∅)

private noncomputable def nMap (α : Ordinal.{0}) : R →ₗ[R] NMod R r α :=
  LinearMap.toSpanSingleton R (NMod R r α) (genN R r α ∅)

/-- The canonical localization map `R → Localization.Away r` is injective when `r` is not a
zero-divisor. -/
private lemma algebraMap_away_injective (hr_nz : ∀ x : R, r * x = 0 → x = 0) :
    Function.Injective (algebraMap R (Localization.Away r)) := by
  apply IsLocalization.injective (Localization.Away r) (M := Submonoid.powers r)
  intro x hx
  rw [Submonoid.mem_powers_iff] at hx
  rcases hx with ⟨k, rfl⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    apply ih
    apply hr_nz
    simpa [pow_succ', mul_assoc] using hy

private noncomputable def invR : Localization.Away r :=
  ↑((IsLocalization.map_units (Localization.Away r) ⟨r, Submonoid.mem_powers r⟩).unit⁻¹)

private lemma algebraMap_mul_invR :
    algebraMap R (Localization.Away r) r * invR R r = 1 := by
  simp [invR]

private lemma jMap_injective (hr_nz : ∀ x : R, r * x = 0 → x = 0) (α : Ordinal.{0}) :
    Function.Injective (jMap R r α) := by
  let Loc := Localization.Away r
  let Φ : FreeV R α →ₗ[R] Loc :=
    Finsupp.lsum R (fun s : Finset (Idx α) => LinearMap.toSpanSingleton R Loc (invR R r ^ s.card))
  have hΦ_rel : relE R r α ≤ LinearMap.ker Φ := by
    rw [relE, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    simp only [Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
    have hcard : s.card = (s.erase (s.min' hs)).card + 1 :=
      (Finset.card_erase_add_one (Finset.min'_mem s hs)).symm
    rw [hcard, pow_succ', Algebra.smul_def, ← mul_assoc, algebraMap_mul_invR, one_mul]
  let Φbar : EMod R r α →ₗ[R] Loc := liftE R r α Φ hΦ_rel
  have hcomp : Φbar.comp (jMap R r α) = Algebra.linearMap R Loc := by
    ext
    simp only [LinearMap.comp_apply, jMap, genE, LinearMap.toSpanSingleton_apply, one_smul,
      Φbar, liftE_mkE, Φ, Finsupp.lsum_single, Finset.card_empty, pow_zero,
      Algebra.linearMap_apply, map_one]
  have hinj : Function.Injective (Φbar.comp (jMap R r α)) := by
    rw [hcomp]
    exact algebraMap_away_injective R r hr_nz
  intro x y hxy
  apply hinj
  simp only [LinearMap.comp_apply, hxy]

private lemma genN_empty_ne_zero
    (hr_nz : ∀ x : R, r * x = 0 → x = 0) (hr_nu : ¬ IsUnit r) (α : Ordinal.{0}) :
    genN R r α ∅ ≠ 0 := by
  let Loc := Localization.Away r
  let Q := Loc ⧸ LinearMap.range (Algebra.linearMap R Loc)
  let mkQ : Loc →ₗ[R] Q := Submodule.mkQ _
  let Φ : FreeV R α →ₗ[R] Q :=
    Finsupp.lsum R (fun s : Finset (Idx α) =>
      LinearMap.toSpanSingleton R Q (mkQ (invR R r ^ (s.card + 1))))
  have hΦ_rel : relN R r α ≤ LinearMap.ker Φ := by
    rw [relN, sup_le_iff]
    constructor
    · rw [relE, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
      simp only [Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
      have hcard : s.card = (s.erase (s.min' hs)).card + 1 :=
        (Finset.card_erase_add_one (Finset.min'_mem s hs)).symm
      rw [← map_smul, Algebra.smul_def, hcard]
      congr 1
      rw [pow_succ' (invR R r) ((s.erase (s.min' hs)).card + 1), ← mul_assoc,
        algebraMap_mul_invR, one_mul]
    · rw [Submodule.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
      simp only [Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        Finset.card_empty, zero_add, pow_one, one_smul]
      rw [← map_smul, Algebra.smul_def, algebraMap_mul_invR]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, by simp [Algebra.linearMap_apply]⟩
  let Φbar : NMod R r α →ₗ[R] Q := liftN R r α Φ hΦ_rel
  intro h0
  have h1 : Φbar (genN R r α ∅) = 0 := by rw [h0, map_zero]
  simp only [Φbar, genN, liftN_mkN, Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    one_smul, Finset.card_empty, zero_add, pow_one] at h1
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h1
  rcases h1 with ⟨x, hx⟩
  simp only [Algebra.linearMap_apply] at hx
  have hrx : algebraMap R Loc (r * x) = algebraMap R Loc 1 := by
    rw [map_mul, hx, algebraMap_mul_invR, map_one]
  have hrx' : r * x = 1 := algebraMap_away_injective R r hr_nz hrx
  exact hr_nu ⟨⟨r, x, hrx', by rw [mul_comm, hrx']⟩, rfl⟩

/-- The minimum ordinal of `s ∪ {α}`. -/
private noncomputable def minOrTop {α : Ordinal.{0}} (s : Finset (Idx α)) : Ordinal.{0} :=
  if hs : s.Nonempty then (s.min' hs).toOrd else α

private lemma genE_mem_rPow_aux (α : Ordinal.{0}) :
    ∀ (β : Ordinal.{0}) (s : Finset (Idx α)), minOrTop s = β →
      genE R r α s ∈ rPow R r (EMod R r α) β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro s hsβ
    rw [mem_rPow_iff]
    intro γ hγβ
    have hγα : γ < α := by
      by_cases hs : s.Nonempty
      · simp only [minOrTop, hs, dite_true] at hsβ
        exact lt_trans (hsβ ▸ hγβ) (s.min' hs).toOrd_lt
      · simp only [minOrTop, hs, dite_false] at hsβ
        exact hsβ ▸ hγβ
    let g : Idx α := Idx.ofLt hγα
    have hg_lt : ∀ x ∈ s, g < x := by
      intro x hx
      have hs : s.Nonempty := ⟨x, hx⟩
      simp only [minOrTop, hs, dite_true] at hsβ
      rw [Idx.lt_iff, Idx.toOrd_ofLt]
      exact lt_of_lt_of_le (hsβ ▸ hγβ) (Idx.le_iff.mp (Finset.min'_le s x hx))
    have hg_not_mem : g ∉ s := fun h => lt_irrefl g (hg_lt g h)
    let s' : Finset (Idx α) := insert g s
    have hs' : s'.Nonempty := Finset.insert_nonempty g s
    have hmin' : s'.min' hs' = g := by
      apply le_antisymm
      · exact Finset.min'_le s' g (Finset.mem_insert_self g s)
      · apply Finset.le_min'
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_of_lt (hg_lt x hx')
    have herase : s'.erase (s'.min' hs') = s := by
      rw [hmin']
      exact Finset.erase_insert hg_not_mem
    have hminOrTop : minOrTop s' = γ := by
      simp [minOrTop, hs', hmin', g]
    refine ⟨genE R r α s', ih γ hγβ s' hminOrTop, ?_⟩
    rw [← genE_rel R r α hs', herase]

private lemma genE_empty_mem_rPow (α : Ordinal.{0}) :
    genE R r α ∅ ∈ rPow R r (EMod R r α) α :=
  genE_mem_rPow_aux R r α α ∅ (by simp [minOrTop])

private noncomputable def toSubFinset {α : Ordinal.{0}} (β : Idx α)
    (s : Finset (Idx α)) : Finset (Idx β.toOrd) :=
  s.biUnion fun x => if hx : x.toOrd < β.toOrd then {Idx.ofLt hx} else ∅

private noncomputable def ofSubFinset {α : Ordinal.{0}} (β : Idx α)
    (t : Finset (Idx β.toOrd)) : Finset (Idx α) :=
  t.image fun y => Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt)

private lemma mem_toSubFinset {α : Ordinal.{0}} {β : Idx α} {s : Finset (Idx α)}
    {y : Idx β.toOrd} :
    y ∈ toSubFinset β s ↔ Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt) ∈ s := by
  simp only [toSubFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hy⟩
    split_ifs at hy with hlt
    · simp only [Finset.mem_singleton] at hy
      have hxy : Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt) = x := by
        apply Idx.toOrd_injective
        have := congrArg Idx.toOrd hy
        simpa using this
      rwa [hxy]
    · simp at hy
  · intro h
    refine ⟨Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt), h, ?_⟩
    have hlt : (Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt)).toOrd < β.toOrd := by
      simpa using y.toOrd_lt
    rw [dif_pos hlt, Finset.mem_singleton]
    apply Idx.toOrd_injective
    simp

private lemma mem_ofSubFinset {α : Ordinal.{0}} {β : Idx α} {t : Finset (Idx β.toOrd)}
    {x : Idx α} :
    x ∈ ofSubFinset β t ↔ ∃ hx : x.toOrd < β.toOrd, Idx.ofLt hx ∈ t := by
  simp only [ofSubFinset, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa using y.toOrd_lt, ?_⟩
    convert hy using 1
    apply Idx.toOrd_injective
    simp
  · rintro ⟨hx, hmem⟩
    refine ⟨Idx.ofLt hx, hmem, ?_⟩
    apply Idx.toOrd_injective
    simp

private lemma insert_ofSubFinset_toSubFinset {α : Ordinal.{0}} {s : Finset (Idx α)}
    (hs : s.Nonempty) :
    insert (s.max' hs) (ofSubFinset (s.max' hs) (toSubFinset (s.max' hs) s)) = s := by
  ext x
  simp only [Finset.mem_insert, mem_ofSubFinset, mem_toSubFinset]
  constructor
  · rintro (rfl | ⟨hx, hmem⟩)
    · exact Finset.max'_mem s hs
    · convert hmem using 1
      apply Idx.toOrd_injective
      simp
  · intro hx
    have hle : x ≤ s.max' hs := Finset.le_max' s x hx
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · right
      refine ⟨hlt, ?_⟩
      convert hx using 1
      apply Idx.toOrd_injective
      simp

private lemma toSubFinset_erase_min' {α : Ordinal.{0}} {s : Finset (Idx α)}
    (hs : s.Nonempty) (hne : (toSubFinset (s.max' hs) s).Nonempty) :
    toSubFinset (s.max' hs) (s.erase (s.min' hs)) =
      (toSubFinset (s.max' hs) s).erase ((toSubFinset (s.max' hs) s).min' hne) := by
  let β := s.max' hs
  let t := toSubFinset β s
  have hmin_lt : s.min' hs < β := by
    rcases hne with ⟨y, hy⟩
    rw [mem_toSubFinset] at hy
    have h1 : s.min' hs ≤ Idx.ofLt (lt_trans y.toOrd_lt β.toOrd_lt) :=
      Finset.min'_le s _ hy
    exact lt_of_le_of_lt h1 (by simpa [Idx.lt_iff] using y.toOrd_lt)
  have htmin : (t.min' hne).toOrd = (s.min' hs).toOrd := by
    apply le_antisymm
    · have hmem : Idx.ofLt hmin_lt ∈ t := by
        rw [mem_toSubFinset]
        convert Finset.min'_mem s hs using 1
        apply Idx.toOrd_injective
        simp
      have := Finset.min'_le t _ hmem
      simpa [Idx.le_iff] using this
    · have hmem := Finset.min'_mem t hne
      rw [mem_toSubFinset] at hmem
      have := Finset.min'_le s _ hmem
      simpa [Idx.le_iff] using this
  ext y
  simp only [mem_toSubFinset, Finset.mem_erase]
  constructor
  · rintro ⟨hne1, hmem⟩
    refine ⟨?_, hmem⟩
    intro hy
    apply hne1
    apply Idx.toOrd_injective
    have hy' : y.toOrd = (t.min' hne).toOrd := congrArg Idx.toOrd hy
    simpa using hy'.trans htmin
  · rintro ⟨hne1, hmem⟩
    refine ⟨?_, hmem⟩
    intro hy
    apply hne1
    apply Idx.toOrd_injective
    have hy' : y.toOrd = (s.min' hs).toOrd := by
      have := congrArg Idx.toOrd hy
      simpa using this
    exact hy'.trans htmin.symm

private lemma min'_insert_ofSubFinset {α : Ordinal.{0}} (β : Idx α)
    {t : Finset (Idx β.toOrd)} (ht : t.Nonempty) :
    (insert β (ofSubFinset β t)).min' (Finset.insert_nonempty β _) =
      Idx.ofLt (lt_trans (t.min' ht).toOrd_lt β.toOrd_lt) := by
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.min'_mem t ht))
  · apply Finset.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_of_lt (by simpa [Idx.lt_iff] using (t.min' ht).toOrd_lt)
    · rw [mem_ofSubFinset] at hx'
      rcases hx' with ⟨hxlt, hmem⟩
      have hle := Finset.min'_le t _ hmem
      simpa [Idx.le_iff] using hle

private lemma erase_min'_insert_ofSubFinset {α : Ordinal.{0}} (β : Idx α)
    {t : Finset (Idx β.toOrd)} (ht : t.Nonempty) :
    (insert β (ofSubFinset β t)).erase
        ((insert β (ofSubFinset β t)).min' (Finset.insert_nonempty β _)) =
      insert β (ofSubFinset β (t.erase (t.min' ht))) := by
  rw [min'_insert_ofSubFinset]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, mem_ofSubFinset]
  constructor
  · rintro ⟨hne, rfl | ⟨hxlt, hmem⟩⟩
    · exact Or.inl rfl
    · right
      refine ⟨hxlt, ?_, hmem⟩
      intro heq
      apply hne
      apply Idx.toOrd_injective
      have := congrArg Idx.toOrd heq
      simpa using this
  · rintro (rfl | ⟨hxlt, hne, hmem⟩)
    · refine ⟨?_, Or.inl rfl⟩
      intro heq
      have h1 : x.toOrd = (t.min' ht).toOrd := by
        have := congrArg Idx.toOrd heq
        simpa using this
      have hlt := (t.min' ht).toOrd_lt
      rw [← h1] at hlt
      exact lt_irrefl _ hlt
    · refine ⟨?_, Or.inr ⟨hxlt, hmem⟩⟩
      intro heq
      apply hne
      apply Idx.toOrd_injective
      have := congrArg Idx.toOrd heq
      simpa using this

private abbrev DSMod (α : Ordinal.{0}) : Type 0 :=
  DirectSum (Idx α) (fun β => NMod R r β.toOrd)

/-- The quotient map `NMod α → ⨁_{β < α} NMod β` whose kernel is `R • [∅]`. -/
private noncomputable def piMap (α : Ordinal.{0}) :
    NMod R r α →ₗ[R] DSMod R r α := by
  let Φ : FreeV R α →ₗ[R] DSMod R r α :=
    Finsupp.lsum R (fun s : Finset (Idx α) =>
      if hs : s.Nonempty then
        LinearMap.toSpanSingleton R (DSMod R r α)
          (DirectSum.lof R (Idx α) (fun β : Idx α => NMod R r β.toOrd) (s.max' hs)
            (genN R r (s.max' hs).toOrd (toSubFinset (s.max' hs) s)))
      else 0)
  have hΦ_rel : relN R r α ≤ LinearMap.ker Φ := by
    rw [relN, sup_le_iff]
    constructor
    · rw [relE, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
      simp only [Φ, Finsupp.lsum_single, hs, dite_true, LinearMap.toSpanSingleton_apply, one_smul]
      by_cases ht : (toSubFinset (s.max' hs) s).Nonempty
      · have hmin_lt_max : s.min' hs < s.max' hs := by
          rcases ht with ⟨y, hy⟩
          rw [mem_toSubFinset] at hy
          have h1 := Finset.min'_le s _ hy
          exact lt_of_le_of_lt h1 (by simpa [Idx.lt_iff] using y.toOrd_lt)
        have hs' : (s.erase (s.min' hs)).Nonempty :=
          ⟨s.max' hs, Finset.mem_erase.mpr ⟨ne_of_gt hmin_lt_max, Finset.max'_mem s hs⟩⟩
        have hmax' : (s.erase (s.min' hs)).max' hs' = s.max' hs := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            exact Finset.le_max' s x (Finset.mem_of_mem_erase hx)
          · exact Finset.le_max' _ _
              (Finset.mem_erase.mpr ⟨ne_of_gt hmin_lt_max, Finset.max'_mem s hs⟩)
        simp only [hs', dite_true, LinearMap.toSpanSingleton_apply, one_smul]
        rw [← map_smul]
        have hrel := genN_rel R r (s.max' hs).toOrd ht
        rw [← toSubFinset_erase_min' hs ht] at hrel
        rw [← hrel]
        generalize (s.erase (s.min' hs)).max' hs' = m at hmax' ⊢
        subst hmax'
        rfl
      · let m := s.max' hs
        have ht_empty : toSubFinset m s = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp ht
        have hs_eq : s = {m} := by
          have := insert_ofSubFinset_toSubFinset hs
          simpa [m, ht_empty, ofSubFinset] using this.symm
        have hmin : s.min' hs = m := by
          apply le_antisymm (Finset.min'_le s m (Finset.max'_mem s hs))
          apply Finset.le_min'
          intro x hx
          rw [hs_eq, Finset.mem_singleton] at hx
          exact le_of_eq hx.symm
        have herase : s.erase (s.min' hs) = ∅ := by
          rw [hmin, hs_eq, Finset.erase_singleton]
        simp only [herase, Finset.not_nonempty_empty, dite_false, LinearMap.zero_apply]
        change 0 = r • DirectSum.lof R (Idx α) (fun β : Idx α => NMod R r β.toOrd) m
          (genN R r m.toOrd (toSubFinset m s))
        rw [ht_empty, ← map_smul, genN_empty_rel, map_zero]
    · rw [Submodule.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
      simp [Φ]
  exact liftN R r α Φ hΦ_rel

private lemma piMap_genN_nonempty (α : Ordinal.{0}) {s : Finset (Idx α)} (hs : s.Nonempty) :
    piMap R r α (genN R r α s) =
      DirectSum.lof R (Idx α) (fun β : Idx α => NMod R r β.toOrd) (s.max' hs)
        (genN R r (s.max' hs).toOrd (toSubFinset (s.max' hs) s)) := by
  simp only [piMap, genN, liftN_mkN, Finsupp.lsum_single, hs, dite_true,
    LinearMap.toSpanSingleton_apply, one_smul]

private lemma piMap_genN_empty (α : Ordinal.{0}) :
    piMap R r α (genN R r α ∅) = 0 := by
  simp only [piMap, genN, liftN_mkN, Finsupp.lsum_single, Finset.not_nonempty_empty,
    dite_false, LinearMap.zero_apply]

private lemma ker_piMap_le (α : Ordinal.{0}) :
    LinearMap.ker (piMap R r α) ≤ Submodule.span R {genN R r α ∅} := by
  let K : Submodule R (NMod R r α) := Submodule.span R {genN R r α ∅}
  let Q := NMod R r α ⧸ K
  let mkK : NMod R r α →ₗ[R] Q := Submodule.mkQ K
  let σ_comp (β : Idx α) : NMod R r β.toOrd →ₗ[R] Q := by
    let Ψ : FreeV R β.toOrd →ₗ[R] Q :=
      Finsupp.lsum R (fun t : Finset (Idx β.toOrd) =>
        LinearMap.toSpanSingleton R Q (mkK (genN R r α (insert β (ofSubFinset β t)))))
    have hΨ_rel : relN R r β.toOrd ≤ LinearMap.ker Ψ := by
      rw [relN, sup_le_iff]
      constructor
      · rw [relE, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
        simp only [Ψ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
        rw [← map_smul, ← erase_min'_insert_ofSubFinset β ht,
          genN_rel R r α (Finset.insert_nonempty β _)]
      · rw [Submodule.span_le]
        rintro _ rfl
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
        simp only [Ψ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
        rw [← map_smul]
        have h1 : ofSubFinset β (∅ : Finset (Idx β.toOrd)) = ∅ := by simp [ofSubFinset]
        rw [h1]
        have hne : ({β} : Finset (Idx α)).Nonempty := Finset.singleton_nonempty β
        have hrel := genN_rel R r α hne
        simp only [Finset.min'_singleton, Finset.erase_singleton] at hrel
        change mkK (r • genN R r α {β}) = 0
        rw [← hrel, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
    exact liftN R r β.toOrd Ψ hΨ_rel
  let σ : DSMod R r α →ₗ[R] Q :=
    DirectSum.toModule R (Idx α) Q σ_comp
  have hcomp : σ.comp (piMap R r α) = mkK := by
    have hcomp' : (σ.comp (piMap R r α)).comp (mkN R r α) = mkK.comp (mkN R r α) := by
      ext s
      simp only [LinearMap.comp_apply]
      change σ (piMap R r α (genN R r α s)) = mkK (genN R r α s)
      by_cases hs : s.Nonempty
      · rw [piMap_genN_nonempty R r α hs]
        simp only [σ, DirectSum.toModule_lof, σ_comp, genN, liftN_mkN, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, one_smul, insert_ofSubFinset_toSubFinset hs]
      · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs'
        rw [piMap_genN_empty R r α, map_zero]
        symm
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
    ext x
    rcases mkN_surjective R r α x with ⟨y, rfl⟩
    exact LinearMap.congr_fun hcomp' y
  intro y hy
  have h1 : mkK y = 0 := by
    rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]
  exact (Submodule.Quotient.mk_eq_zero K).mp h1

private lemma rPow_NMod_succ_eq_bot :
    ∀ (α : Ordinal.{0}), rPow R r (NMod R r α) (α + 1) = ⊥ := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rw [eq_bot_iff]
    intro x hx
    rw [rPow_succ, Submodule.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hpi : piMap R r α y = 0 := by
      apply DirectSum.ext
      intro β
      have hproj :
          (DirectSum.component R (Idx α) (fun γ => NMod R r γ.toOrd) β) (piMap R r α y) ∈
            rPow R r (NMod R r β.toOrd) α := by
        exact rPow_map R r ((DirectSum.component R (Idx α)
          (fun γ => NMod R r γ.toOrd) β).comp (piMap R r α)) α ⟨y, hy, rfl⟩
      have hle : β.toOrd + 1 ≤ α := Order.succ_le_of_lt β.toOrd_lt
      have hbot : rPow R r (NMod R r β.toOrd) α ≤ ⊥ :=
        le_trans (rPow_antitone R r (NMod R r β.toOrd) hle) (ih β.toOrd β.toOrd_lt).le
      exact (Submodule.mem_bot R).mp (hbot hproj)
    have hyK : y ∈ Submodule.span R {genN R r α ∅} := ker_piMap_le R r α hpi
    rw [Submodule.mem_span_singleton] at hyK
    rcases hyK with ⟨c, rfl⟩
    simp only [LinearMap.lsmul_apply, smul_comm r c, genN_empty_rel, smul_zero,
      Submodule.mem_bot]

end Algebra

section Derived

variable (R : Type 0) [CommRing R] (r : R)

/-- Short exact sequence `0 ⟶ R ⟶ EMod α ⟶ EMod α / R ⟶ 0` in `ModuleCat R`. -/
private noncomputable def sesE (α : Ordinal.{0}) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (jMap R r α))
    (ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (jMap R r α))))
    (by
      ext
      simp)

private lemma sesE_shortExact (hr_nz : ∀ x : R, r * x = 0 → x = 0) (α : Ordinal.{0}) :
    (sesE R r α).ShortExact := by
  have hmono : Mono (sesE R r α).f := by
    rw [ModuleCat.mono_iff_injective]
    exact jMap_injective R r hr_nz α
  have hepi : Epi (sesE R r α).g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  have hexact : (sesE R r α).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    dsimp [sesE] at x hx ⊢
    change Submodule.Quotient.mk x = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hx
    exact hx
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

/-- In `DerivedCategory`, `singleδ ≫ (singleFunctor 0 f)⟦1⟧ = 0` iff `f` factors through `S.f`. -/
private lemma singleδ_comp_shift_eq_zero_iff
    {C : Type 1} [Category.{0} C] [Abelian C] [HasDerivedCategory.{1} C]
    {S : ShortComplex C} (hS : S.ShortExact) {X : C} (f : S.X₁ ⟶ X) :
    hS.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map f)⟦(1 : ℤ)⟧' = 0 ↔
      ∃ ψ : S.X₂ ⟶ X, S.f ≫ ψ = f := by
  have hT := hS.singleTriangle_distinguished
  constructor
  · intro h0
    have hrot := rot_of_distTriang _ (rot_of_distTriang _ hT)
    have h0' : hS.singleTriangle.rotate.rotate.mor₁ ≫
        ((DerivedCategory.singleFunctor C 0).map f)⟦(1 : ℤ)⟧' = 0 := h0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hrot
      (((DerivedCategory.singleFunctor C 0).map f)⟦(1 : ℤ)⟧') h0'
    let g₀ : ((DerivedCategory.singleFunctor C 0).obj S.X₂)⟦(1 : ℤ)⟧ ⟶
        ((DerivedCategory.singleFunctor C 0).obj X)⟦(1 : ℤ)⟧ := g
    have hg' : ((DerivedCategory.singleFunctor C 0).map f)⟦(1 : ℤ)⟧' =
        (-((DerivedCategory.singleFunctor C 0).map S.f)⟦(1 : ℤ)⟧') ≫ g₀ := hg
    rw [Preadditive.neg_comp, ← Preadditive.comp_neg] at hg'
    have hpre : ∃ g' : (DerivedCategory.singleFunctor C 0).obj S.X₂ ⟶
        (DerivedCategory.singleFunctor C 0).obj X,
        g'⟦(1 : ℤ)⟧' = -g₀ :=
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_surjective (-g₀)
    obtain ⟨g', hg'eq⟩ := hpre
    rw [← hg'eq, ← Functor.map_comp] at hg'
    have hunshift : (DerivedCategory.singleFunctor C 0).map f =
        (DerivedCategory.singleFunctor C 0).map S.f ≫ g' :=
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective hg'
    obtain ⟨ψ, rfl⟩ := (DerivedCategory.singleFunctor C 0).map_surjective g'
    rw [← Functor.map_comp] at hunshift
    exact ⟨ψ, ((DerivedCategory.singleFunctor C 0).map_injective hunshift).symm⟩
  · rintro ⟨ψ, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc]
    have hzero : hS.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map S.f)⟦(1 : ℤ)⟧' = 0 :=
      comp_distTriang_mor_zero₃₁ _ hT
    rw [hzero, zero_comp]

/-- Every Hom-set into `(singleFunctor 0 R)⟦1⟧` in the standard derived category is `0`-small. -/
private lemma small_hom_to_single_shift (X : letI := HasDerivedCategory.standard (ModuleCat.{0} R);
    DerivedCategory (ModuleCat.{0} R)) :
    letI := HasDerivedCategory.standard (ModuleCat.{0} R)
    Small.{0} (X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R))⟦(1 : ℤ)⟧) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} R)
  let K : CochainComplex (ModuleCat.{0} R) ℤ :=
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
  obtain ⟨Lplus, _, i, hi⟩ :=
    CochainComplex.Plus.exists_quasiIso_injective ⟨K, ⟨0, inferInstance⟩⟩ 0
  let L : CochainComplex (ModuleCat.{0} R) ℤ :=
    ((InjectiveObject.ι (ModuleCat.{0} R)).mapHomologicalComplex (.up ℤ)).obj Lplus.obj
  have : L.IsKInjective := inferInstance
  have : (L⟦(1 : ℤ)⟧).IsKInjective := inferInstance
  have hIso : IsIso (DerivedCategory.Q.map i.hom) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) i.hom hi
  let eKL : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L :=
    @asIso _ _ _ _ (DerivedCategory.Q.map i.hom) hIso
  let e1 : ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))⟦(1 : ℤ)⟧ ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient (ModuleCat.{0} R) (.up ℤ)).obj
        (L⟦(1 : ℤ)⟧)) :=
    (shiftFunctor _ (1 : ℤ)).mapIso
        (((SingleFunctors.evaluation _ _ 0).mapIso
          (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).app (ModuleCat.of R R) ≪≫
          eKL) ≪≫
      ((DerivedCategory.Q.commShiftIso (1 : ℤ)).symm.app L) ≪≫
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).symm.app (L⟦(1 : ℤ)⟧))
  let X' : HomotopyCategory (ModuleCat.{0} R) (.up ℤ) := DerivedCategory.Qh.objPreimage X
  let eX : DerivedCategory.Qh.obj X' ≅ X := DerivedCategory.Qh.objObjPreimageIso X
  have eHom : (X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R R))⟦(1 : ℤ)⟧) ≃
      (X' ⟶ (HomotopyCategory.quotient (ModuleCat.{0} R) (.up ℤ)).obj (L⟦(1 : ℤ)⟧)) :=
    (Iso.homCongr eX.symm e1).trans
      (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective X' (L⟦(1 : ℤ)⟧))).symm
  exact small_of_injective eHom.injective

private lemma main_proof
    (hr_nz : ∀ x : R, r * x = 0 → x = 0) (hr_nu : ¬ IsUnit r) :
    letI := HasDerivedCategory.standard (ModuleCat.{0} R)
    (¬ ∃ (F : DerivedCategory (ModuleCat.{0} R) ⥤ Type 0), F.Faithful) ∧
    ¬ IsAccessibleCategory.{0} (DerivedCategory (ModuleCat.{0} R)) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} R)
  let A : DerivedCategory (ModuleCat.{0} R) :=
    ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))⟦(1 : ℤ)⟧
  let f (α : Ordinal.{0}) : A ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R (NMod R r α)))⟦(1 : ℤ)⟧ :=
    ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map
      (ModuleCat.ofHom (nMap R r α)))⟦(1 : ℤ)⟧'
  let u (β : Ordinal.{0}) :
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (sesE R r β).X₃ ⟶ A :=
    (sesE_shortExact R r hr_nz β).singleδ
  have hself : ∀ β : Ordinal.{0}, u β ≫ f β = 0 := by
    intro β
    change (sesE_shortExact R r hr_nz β).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (nMap R r β)))⟦(1 : ℤ)⟧' = 0
    rw [singleδ_comp_shift_eq_zero_iff (sesE_shortExact R r hr_nz β) (ModuleCat.ofHom (nMap R r β))]
    refine ⟨ModuleCat.ofHom (qMap R r β), ?_⟩
    ext
    simp [sesE, jMap, nMap, qMap_genE]
  have hlt : ∀ {α β : Ordinal.{0}}, α < β → u β ≫ f α ≠ 0 := by
    intro α β hαβ h0
    change (sesE_shortExact R r hr_nz β).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (nMap R r α)))⟦(1 : ℤ)⟧' = 0 at h0
    rw [singleδ_comp_shift_eq_zero_iff (sesE_shortExact R r hr_nz β)
      (ModuleCat.ofHom (nMap R r α))] at h0
    rcases h0 with ⟨ψ, hψ⟩
    let ψ' : ModuleCat.of R (EMod R r β) ⟶ ModuleCat.of R (NMod R r α) := ψ
    have hval : ψ'.hom (genE R r β ∅) = genN R r α ∅ := by
      have h1 : (ModuleCat.ofHom (jMap R r β) ≫ ψ').hom 1 =
          (ModuleCat.ofHom (nMap R r α)).hom 1 :=
        congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R (NMod R r α) => g.hom 1) hψ
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom] at h1
      simpa [jMap, nMap] using h1
    have hmemE : genE R r β ∅ ∈ rPow R r (EMod R r β) (α + 1) :=
      rPow_antitone R r (EMod R r β) (Order.succ_le_of_lt hαβ) (genE_empty_mem_rPow R r β)
    have hmemN : genN R r α ∅ ∈ rPow R r (NMod R r α) (α + 1) := by
      rw [← hval]
      exact rPow_map R r ψ'.hom (α + 1) ⟨genE R r β ∅, hmemE, rfl⟩
    rw [rPow_NMod_succ_eq_bot R r α, Submodule.mem_bot] at hmemN
    exact genN_empty_ne_zero R r hr_nz hr_nu α hmemN
  constructor
  · rintro ⟨F, hF⟩
    let K : Ordinal.{0} → (F.obj A → F.obj A → Prop) :=
      fun α x y => F.map (f α) x = F.map (f α) y
    have hnotinj : ¬ Function.Injective K := by
      intro hinj
      exact not_small_ordinal (small_of_injective hinj)
    simp only [Function.Injective, not_forall] at hnotinj
    rcases hnotinj with ⟨α₁, α₂, hKeq, hne⟩
    have hpair : ∃ α β : Ordinal.{0}, α < β ∧ K α = K β := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨α₁, α₂, h, hKeq⟩
      · exact ⟨α₂, α₁, h, hKeq.symm⟩
    rcases hpair with ⟨α, β, hαβ, hK⟩
    apply hlt hαβ
    apply hF.map_injective
    ext z
    have hβ : F.map (f β) (F.map (u β) z) = F.map (f β) (F.map (0 : _ ⟶ A) z) := by
      have h1 : F.map (u β ≫ f β) = F.map ((0 : _ ⟶ A) ≫ f β) := by
        rw [hself β, zero_comp]
      rw [Functor.map_comp, Functor.map_comp] at h1
      exact ConcreteCategory.congr_hom h1 z
    have hα : F.map (f α) (F.map (u β) z) = F.map (f α) (F.map (0 : _ ⟶ A) z) := by
      have h1 : K α (F.map (u β) z) (F.map (0 : _ ⟶ A) z) := by
        rw [hK]
        exact hβ
      exact h1
    have hcomp : F.map (u β ≫ f α) z = F.map ((0 : _ ⟶ A) ≫ f α) z := by
      rw [Functor.map_comp, Functor.map_comp]
      exact hα
    rw [zero_comp] at hcomp
    exact hcomp
  · intro hAcc
    obtain ⟨κ, hκ, hCard⟩ :=
      IsAccessibleCategory.exists_cardinal (DerivedCategory (ModuleCat.{0} R))
    let P := isCardinalPresentable (DerivedCategory (ModuleCat.{0} R)) κ
    have : P.EssentiallySmall.{0} := inferInstance
    let S : Type 0 := SmallModel P.FullSubcategory
    let e : S ≌ P.FullSubcategory := (equivSmallModel P.FullSubcategory).symm
    let G : S ⥤ DerivedCategory (ModuleCat.{0} R) := e.functor ⋙ P.ι
    have : G.IsDense := inferInstance
    have : ∀ s : S, Small.{0} (G.obj s ⟶ A) := fun s => small_hom_to_single_shift R (G.obj s)
    let T : Type 0 := Σ s : S, Shrink.{0} (G.obj s ⟶ A)
    let K : Ordinal.{0} → (T → Prop) :=
      fun α ⟨s, g⟩ => (equivShrink (G.obj s ⟶ A)).symm g ≫ f α = 0
    have hnotinj : ¬ Function.Injective K := by
      intro hinj
      exact not_small_ordinal (small_of_injective hinj)
    simp only [Function.Injective, not_forall] at hnotinj
    rcases hnotinj with ⟨α₁, α₂, hKeq, hne⟩
    have hpair : ∃ α β : Ordinal.{0}, α < β ∧ K α = K β := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨α₁, α₂, h, hKeq⟩
      · exact ⟨α₂, α₁, h, hKeq.symm⟩
    rcases hpair with ⟨α, β, hαβ, hK⟩
    apply hlt hαβ
    apply (G.denseAt ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
      (sesE R r β).X₃)).hom_ext'
    intro s h
    have hβ : K β ⟨s, equivShrink (G.obj s ⟶ A) (h ≫ u β)⟩ := by
      change (equivShrink _).symm (equivShrink _ (h ≫ u β)) ≫ f β = 0
      rw [Equiv.symm_apply_apply, Category.assoc, hself β, comp_zero]
    have hα : K α ⟨s, equivShrink (G.obj s ⟶ A) (h ≫ u β)⟩ := by
      rw [hK]
      exact hβ
    change (equivShrink _).symm (equivShrink _ (h ≫ u β)) ≫ f α = 0 at hα
    rw [Equiv.symm_apply_apply, Category.assoc] at hα
    simpa [Functor.LeftExtension.mk] using hα

end Derived

end OMA.S_mo_352571.Proof

theorem OMA.solution : type_of% @OMA.S_mo_352571.main := by
  intro R _ r hr_nz hr_nu
  exact OMA.S_mo_352571.Proof.main_proof R r hr_nz hr_nu
