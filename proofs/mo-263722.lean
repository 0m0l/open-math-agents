import OMAStatements.S_mo_263722

open OMA.S_mo_263722
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace OMA.P_mo_263722

universe u

def evConstSubring : Subring (ℕ → ZMod 2) where
  carrier := { f | ∃ N, ∀ n ≥ N, f n = f N }
  mul_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    simp only [Pi.mul_apply]
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₁ (max N₁ N₂) (le_max_left _ _),
      h₂ n (le_trans (le_max_right _ _) hn), h₂ (max N₁ N₂) (le_max_right _ _)]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    simp only [Pi.add_apply]
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₁ (max N₁ N₂) (le_max_left _ _),
      h₂ n (le_trans (le_max_right _ _) hn), h₂ (max N₁ N₂) (le_max_right _ _)]
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  neg_mem' := by
    rintro f ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    simp only [Pi.neg_apply]
    rw [h n hn]

abbrev RType : Type u := ULift.{u} evConstSubring

noncomputable abbrev RCat : CommRingCat.{u} := CommRingCat.of RType.{u}

noncomputable abbrev XScheme : Scheme.{u} := Spec RCat.{u}

def valAt (a : RType.{u}) (n : ℕ) : ZMod 2 := a.down.1 n

noncomputable def evVal (a : RType.{u}) : ZMod 2 :=
  a.down.1 (Classical.choose a.down.2)

lemma evVal_spec (a : RType.{u}) : ∃ N, ∀ n ≥ N, valAt a n = evVal a :=
  ⟨Classical.choose a.down.2, Classical.choose_spec a.down.2⟩

lemma evVal_eq_of_eventually (a : RType.{u}) (c : ZMod 2)
    (h : ∃ N, ∀ n ≥ N, valAt a n = c) : evVal a = c := by
  obtain ⟨N₁, h₁⟩ := evVal_spec a
  obtain ⟨N₂, h₂⟩ := h
  have h1 := h₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := h₂ (max N₁ N₂) (le_max_right _ _)
  exact h1.symm.trans h2

lemma rtype_ext {a b : RType.{u}} (h : ∀ n, valAt a n = valAt b n) : a = b := by
  cases a with | up a =>
  cases b with | up b =>
  congr 1
  ext n
  exact h n

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

lemma mul_self_eq (a : RType.{u}) : a * a = a := by
  apply rtype_ext
  intro n
  exact zmod2_mul_self (valAt a n)

lemma mul_one_sub_eq_zero (a : RType.{u}) : (1 - a) * a = 0 := by
  rw [sub_mul, one_mul, mul_self_eq, sub_self]

def evalAtHom (n : ℕ) : RType.{u} →+* ZMod 2 where
  toFun a := valAt a n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def evalInfHom : RType.{u} →+* ZMod 2 where
  toFun := evVal
  map_one' := evVal_eq_of_eventually 1 1 ⟨0, fun _ _ => rfl⟩
  map_mul' a b := by
    obtain ⟨N₁, h₁⟩ := evVal_spec a
    obtain ⟨N₂, h₂⟩ := evVal_spec b
    apply evVal_eq_of_eventually
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    show valAt a n * valAt b n = evVal a * evVal b
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]
  map_zero' := evVal_eq_of_eventually 0 0 ⟨0, fun _ _ => rfl⟩
  map_add' a b := by
    obtain ⟨N₁, h₁⟩ := evVal_spec a
    obtain ⟨N₂, h₂⟩ := evVal_spec b
    apply evVal_eq_of_eventually
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    show valAt a n + valAt b n = evVal a + evVal b
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]

def pAt (n : ℕ) : PrimeSpectrum RType.{u} :=
  ⟨RingHom.ker (evalAtHom n), RingHom.ker_isPrime _⟩

noncomputable def pInf : PrimeSpectrum RType.{u} :=
  ⟨RingHom.ker evalInfHom, RingHom.ker_isPrime _⟩

def ind (n : ℕ) : RType.{u} :=
  ULift.up ⟨fun k => if k = n then 1 else 0, ⟨n + 1, fun k hk => by
    have h1 : k ≠ n := by omega
    have h2 : n + 1 ≠ n := by omega
    simp [h1, h2]⟩⟩

lemma valAt_ind (n k : ℕ) : valAt (ind.{u} n) k = if k = n then 1 else 0 := rfl

lemma evVal_ind (n : ℕ) : evVal (ind.{u} n) = 0 := by
  apply evVal_eq_of_eventually
  refine ⟨n + 1, fun k hk => ?_⟩
  have h : k ≠ n := by omega
  simp [valAt_ind, h]

lemma ind_mem_pInf (n : ℕ) : ind.{u} n ∈ (pInf.{u}).asIdeal := by
  show evVal.{u} (ind.{u} n) = 0
  exact evVal_ind.{u} n

lemma ind_not_mem_pAt (n : ℕ) : ind.{u} n ∉ (pAt.{u} n).asIdeal := by
  show valAt.{u} (ind.{u} n) n ≠ 0
  simp [valAt_ind.{u}]

lemma ind_mem_pAt_of_ne {n m : ℕ} (h : m ≠ n) : ind.{u} n ∈ (pAt.{u} m).asIdeal := by
  show valAt.{u} (ind.{u} n) m = 0
  simp [valAt_ind.{u}, h]

lemma pInf_ne_pAt (n : ℕ) : pInf.{u} ≠ pAt.{u} n := by
  intro h
  have h1 := ind_mem_pInf.{u} n
  rw [h] at h1
  exact ind_not_mem_pAt n h1

lemma pAt_injective : Function.Injective (pAt.{u}) := by
  intro n m h
  by_contra hne
  have h1 := ind_mem_pAt_of_ne.{u} (Ne.symm hne)
  rw [← h] at h1
  exact ind_not_mem_pAt n h1

lemma mul_ind_eq_zero_of_valAt_eq_zero {a : RType.{u}} {n : ℕ} (h : valAt a n = 0) :
    a * ind n = 0 := by
  apply rtype_ext
  intro k
  show valAt.{u} a k * valAt.{u} (ind.{u} n) k = 0
  rw [valAt_ind.{u}]
  split_ifs with hk
  · subst hk; simp [h]
  · simp

lemma mul_ind_eq_ind_of_valAt_ne_zero {a : RType.{u}} {n : ℕ} (h : valAt a n ≠ 0) :
    a * ind n = ind n := by
  apply rtype_ext
  intro k
  show valAt.{u} a k * valAt.{u} (ind.{u} n) k = valAt.{u} (ind.{u} n) k
  rw [valAt_ind.{u}]
  split_ifs with hk
  · subst hk
    rcases zmod2_eq_zero_or_one (valAt a k) with h0 | h1
    · exact absurd h0 h
    · simp [h1]
  · simp

lemma eq_sum_ind_of_evVal_eq_zero {a : RType.{u}} (h : evVal a = 0) :
    ∃ N, a = ∑ n ∈ Finset.range N, (if valAt a n = 0 then (0 : RType.{u}) else ind n) := by
  obtain ⟨N, hN⟩ := evVal_spec a
  refine ⟨N, ?_⟩
  apply rtype_ext
  intro k
  have hsum : ∀ (s : Finset ℕ), valAt (∑ n ∈ s, (if valAt a n = 0 then (0 : RType.{u}) else ind n)) k =
      ∑ n ∈ s, valAt (if valAt a n = 0 then (0 : RType.{u}) else ind n) k := fun s =>
    map_sum (evalAtHom k) _ s
  rw [hsum]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]
    · split_ifs with h0
      · exact h0
      · rcases zmod2_eq_zero_or_one (valAt a k) with h0' | h1
        · exact absurd h0' h0
        · simp [valAt_ind, h1]
    · intro b _ hbk
      split_ifs with h0
      · rfl
      · simp [valAt_ind, Ne.symm hbk]
    · intro hkn
      exact absurd (Finset.mem_range.mpr hk) hkn
  · have hge : k ≥ N := Nat.le_of_not_lt hk
    rw [hN k hge, h]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : k ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    split_ifs with h0
    · rfl
    · simp [valAt_ind, hbk]

lemma prime_dichotomy (p : PrimeSpectrum RType.{u}) :
    p = pInf.{u} ∨ ∃ n, p = pAt.{u} n := by
  by_cases h : ∃ n, ind.{u} n ∉ p.asIdeal
  · obtain ⟨n, hn⟩ := h
    right
    refine ⟨n, ?_⟩
    ext a
    show a ∈ p.asIdeal ↔ valAt a n = 0
    constructor
    · intro ha
      by_contra hne
      have hmul : a * ind n = ind n := mul_ind_eq_ind_of_valAt_ne_zero hne
      have : ind n ∈ p.asIdeal := hmul ▸ p.asIdeal.mul_mem_right (ind n) ha
      exact hn this
    · intro h0
      have hmul : a * ind n = 0 := mul_ind_eq_zero_of_valAt_eq_zero h0
      have : a * ind n ∈ p.asIdeal := hmul ▸ p.asIdeal.zero_mem
      rcases p.isPrime.mem_or_mem this with ha | hind
      · exact ha
      · exact absurd hind hn
  · push_neg at h
    left
    ext a
    show a ∈ p.asIdeal ↔ evVal a = 0
    constructor
    · intro ha
      by_contra hne
      have h1 : evVal (1 - a) = 0 := by
        have : evVal (1 - a) = 1 - evVal a := map_sub evalInfHom 1 a
        rw [this]
        rcases zmod2_eq_zero_or_one (evVal a) with h0 | h1'
        · exact absurd h0 hne
        · rw [h1', sub_self]
      obtain ⟨N, hN⟩ := eq_sum_ind_of_evVal_eq_zero h1
      have h1a : 1 - a ∈ p.asIdeal := by
        rw [hN]
        apply p.asIdeal.sum_mem
        intro n _
        split_ifs
        · exact p.asIdeal.zero_mem
        · exact h n
      have h1mem : (1 : RType.{u}) ∈ p.asIdeal := by
        have := p.asIdeal.add_mem h1a ha
        simpa using this
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    · intro h0
      obtain ⟨N, hN⟩ := eq_sum_ind_of_evVal_eq_zero h0
      rw [hN]
      apply p.asIdeal.sum_mem
      intro n _
      split_ifs
      · exact p.asIdeal.zero_mem
      · exact h n

lemma mem_basicOpen_ind_iff (n : ℕ) (x : PrimeSpectrum RType.{u}) :
    x ∈ PrimeSpectrum.basicOpen (ind.{u} n) ↔ x = pAt.{u} n := by
  simp only [PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hx
    rcases prime_dichotomy x with rfl | ⟨m, rfl⟩
    · exact absurd (ind_mem_pInf n) hx
    · by_cases hmn : m = n
      · subst hmn; rfl
      · exact absurd (ind_mem_pAt_of_ne hmn) hx
  · rintro rfl
    exact ind_not_mem_pAt n

lemma exists_pAt_mem_of_pInf_mem (U : Opens (PrimeSpectrum.Top RType.{u}))
    (h : pInf.{u} ∈ U) : ∃ n, pAt.{u} n ∈ U := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h U.2
  have hfne : evVal f ≠ 0 := hpf
  obtain ⟨N, hN⟩ := evVal_spec f
  refine ⟨N, hfU ?_⟩
  show valAt f N ≠ 0
  rw [hN N le_rfl]
  exact hfne

noncomputable abbrev IMod : ModuleCat.{u} RCat.{u} := ModuleCat.of RCat.{u} (pInf.{u}).asIdeal

def propPresheaf (Y : TopCat.{u}) (Q : Y → Prop) : TopCat.Presheaf (Type u) Y where
  obj U := ULift.{u} (PLift (∀ y ∈ U.unop, Q y))
  map f := TypeCat.ofHom (fun h => ULift.up (PLift.up (fun y hy => h.down.down y (leOfHom f.unop hy))))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma propPresheaf_isSheaf (Y : TopCat.{u}) (Q : Y → Prop) :
    (propPresheaf Y Q).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf _
  refine ⟨ULift.up (PLift.up (fun y hy => ?_)), fun _ => rfl, fun _ _ => rfl⟩
  rw [Opens.mem_iSup] at hy
  obtain ⟨i, hi⟩ := hy
  exact (sf i).down.down y hi

def propSheaf (Y : TopCat.{u}) (Q : Y → Prop) : TopCat.Sheaf (Type u) Y :=
  ⟨propPresheaf Y Q, propPresheaf_isSheaf Y Q⟩

noncomputable def ESheaf : TopCat.Sheaf (Type u) XScheme.{u} :=
  propSheaf XScheme.{u} (fun y => y ≠ pInf.{u})

lemma exists_pAt_of_ne_pInf {y : PrimeSpectrum RType.{u}} (hy : y ≠ pInf.{u}) :
    ∃ n, y = pAt.{u} n := by
  rcases prime_dichotomy y with rfl | h
  · exact absurd rfl hy
  · exact h

noncomputable def idxOf (y : PrimeSpectrum RType.{u}) (hy : y ≠ pInf.{u}) : ℕ :=
  Classical.choose (exists_pAt_of_ne_pInf hy)

lemma eq_pAt_idxOf {y : PrimeSpectrum RType.{u}} (hy : y ≠ pInf.{u}) :
    y = pAt.{u} (idxOf y hy) :=
  Classical.choose_spec (exists_pAt_of_ne_pInf hy)

lemma idxOf_pAt (n : ℕ) (h : pAt.{u} n ≠ pInf.{u}) : idxOf (pAt.{u} n) h = n :=
  (pAt_injective (eq_pAt_idxOf h)).symm

lemma ind_not_mem_of_ne_pInf {y : PrimeSpectrum RType.{u}} (hy : y ≠ pInf.{u}) :
    ind.{u} (idxOf y hy) ∈ y.asIdeal.primeCompl := by
  have heq := eq_pAt_idxOf hy
  set n := idxOf y hy
  rw [heq]
  exact ind_not_mem_pAt n

lemma esheaf_ne_pInf {U : (Opens (PrimeSpectrum.Top RCat.{u}))ᵒᵖ}
    (h : ESheaf.{u}.obj.obj U) {y : PrimeSpectrum RType.{u}} (hy : y ∈ U.unop) :
    y ≠ pInf.{u} := by
  dsimp [ESheaf, propSheaf, propPresheaf] at h
  exact h.down.down y hy

noncomputable def unitSec (U : (Opens (PrimeSpectrum.Top RCat.{u}))ᵒᵖ)
    (h : ESheaf.{u}.obj.obj U) :
    ((AlgebraicGeometry.tilde IMod.{u}).val.presheaf.obj U) :=
  ⟨fun y =>
    let hy : y.1 ≠ pInf.{u} := esheaf_ne_pInf h y.2
    LocalizedModule.mk ⟨ind.{u} (idxOf y.1 hy), ind_mem_pInf _⟩
      ⟨ind.{u} (idxOf y.1 hy), ind_not_mem_of_ne_pInf hy⟩,
  by
    intro y
    let hy : y.1 ≠ pInf.{u} := esheaf_ne_pInf h y.2
    let n := idxOf y.1 hy
    have hyn : y.1 = pAt.{u} n := eq_pAt_idxOf hy
    refine ⟨U.unop ⊓ PrimeSpectrum.basicOpen (ind.{u} n),
      ⟨y.2, (mem_basicOpen_ind_iff n y.1).mpr hyn⟩,
      Opens.infLELeft _ _,
      ⟨ind.{u} n, ind_mem_pInf n⟩,
      ind.{u} n,
      fun z => ?_⟩
    have hzn : z.1 = pAt.{u} n := (mem_basicOpen_ind_iff n z.1).mp z.2.2
    refine ⟨(mem_basicOpen_ind_iff n z.1).mpr hzn, ?_⟩
    have hz_ne : z.1 ≠ pInf.{u} := esheaf_ne_pInf h z.2.1
    have hidx : idxOf z.1 hz_ne = n := by
      apply pAt_injective
      rw [← eq_pAt_idxOf hz_ne, hzn]
    let _ : z.1.asIdeal.IsPrime := z.1.isPrime
    change LocalizedModule.mk (M := IMod.{u}) (S := z.1.asIdeal.primeCompl)
        ⟨ind.{u} (idxOf z.1 hz_ne), ind_mem_pInf _⟩
        ⟨ind.{u} (idxOf z.1 hz_ne), ind_not_mem_of_ne_pInf hz_ne⟩ =
      LocalizedModule.mk ⟨ind.{u} n, ind_mem_pInf n⟩ ⟨ind.{u} n, _⟩
    congr 1
    · exact Subtype.ext (congrArg ind hidx)
    · exact Subtype.ext (congrArg ind hidx)⟩

noncomputable def phiNat :
    ESheaf.{u}.obj ⟶ (AlgebraicGeometry.tilde IMod.{u}).val.presheaf ⋙ forget _ where
  app U := TypeCat.ofHom (unitSec U)
  naturality _ _ _ := by
    ext h
    apply Subtype.ext
    funext y
    rfl

noncomputable def phiPresheaf :
    PresheafOfModules.freeObj ESheaf.{u}.obj ⟶ (AlgebraicGeometry.tilde IMod.{u}).val :=
  PresheafOfModules.freeObjDesc phiNat

lemma localization_at_pAt_eq_zero_or_one (n : ℕ)
    (a : Localization.AtPrime (pAt.{u} n).asIdeal) : a = 0 ∨ a = 1 := by
  induction a using Localization.induction_on with
  | H x =>
    rcases x with ⟨r, ⟨s, hs⟩⟩
    have hsne : valAt s n ≠ 0 := hs
    have hs_ind : s * ind n = ind n := mul_ind_eq_ind_of_valAt_ne_zero hsne
    rcases zmod2_eq_zero_or_one (valAt r n) with hr0 | hr1
    · left
      rw [← Localization.mk_zero (1 : (pAt.{u} n).asIdeal.primeCompl), Localization.mk_eq_mk']
      rw [IsLocalization.eq]
      refine ⟨⟨ind n, ind_not_mem_pAt n⟩, ?_⟩
      simp only [OneMemClass.coe_one, mul_one, mul_zero, zero_mul, one_mul]
      rw [mul_comm, mul_ind_eq_zero_of_valAt_eq_zero hr0]
    · right
      rw [← Localization.mk_one, Localization.mk_eq_mk']
      rw [IsLocalization.eq]
      refine ⟨⟨ind n, ind_not_mem_pAt n⟩, ?_⟩
      have hr_ind : r * ind n = ind n :=
        mul_ind_eq_ind_of_valAt_ne_zero (by rw [hr1]; decide)
      simp only [OneMemClass.coe_one, mul_one, one_mul]
      rw [mul_comm (ind n) r, hr_ind, mul_comm (ind n) s, hs_ind]

lemma localizedModule_at_pAt_eq_zero_or_gen (n : ℕ)
    (a : LocalizedModule (pAt.{u} n).asIdeal.primeCompl IMod.{u}) :
    a = 0 ∨ a = LocalizedModule.mk ⟨ind.{u} n, ind_mem_pInf n⟩
      ⟨ind.{u} n, ind_not_mem_pAt n⟩ := by
  induction a using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨s, hs⟩
    have hsne : valAt s n ≠ 0 := hs
    have hs_ind : s * ind n = ind n := mul_ind_eq_ind_of_valAt_ne_zero hsne
    rcases zmod2_eq_zero_or_one (valAt m.1 n) with hm0 | hm1
    · left
      rw [← LocalizedModule.zero_mk (1 : (pAt.{u} n).asIdeal.primeCompl), LocalizedModule.mk_eq]
      refine ⟨⟨ind n, ind_not_mem_pAt n⟩, ?_⟩
      apply Subtype.ext
      show ind n * (1 * m.1) = ind n * (s * 0)
      rw [one_mul, mul_zero, mul_zero, mul_comm, mul_ind_eq_zero_of_valAt_eq_zero hm0]
    · right
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨ind n, ind_not_mem_pAt n⟩, ?_⟩
      apply Subtype.ext
      show ind n * (ind n * m.1) = ind n * (s * ind n)
      have hm_ind : m.1 * ind n = ind n :=
        mul_ind_eq_ind_of_valAt_ne_zero (by rw [hm1]; decide)
      rw [hs_ind, mul_comm (ind n) m.1, hm_ind]

lemma localizedModule_gen_ne_zero (n : ℕ) :
    LocalizedModule.mk (M := IMod.{u}) (S := (pAt.{u} n).asIdeal.primeCompl)
      ⟨ind.{u} n, ind_mem_pInf n⟩ ⟨ind.{u} n, ind_not_mem_pAt n⟩ ≠ 0 := by
  intro h
  rw [← LocalizedModule.zero_mk (1 : (pAt.{u} n).asIdeal.primeCompl), LocalizedModule.mk_eq] at h
  obtain ⟨⟨t, ht⟩, hteq⟩ := h
  have hval := congrArg (fun x : IMod.{u} => valAt x.1 n) hteq
  have h1 : valAt (t * (1 * ind.{u} n)) n = valAt (t * (ind.{u} n * 0)) n := hval
  simp only [one_mul, mul_zero] at h1
  have h2 : valAt t n * valAt (ind.{u} n) n = 0 := h1
  simp only [valAt_ind, if_true, mul_one] at h2
  exact ht h2

lemma section_ring_basicOpen_ind_eq_zero_or_one (n : ℕ)
    (c : (XScheme.{u}.ringCatSheaf.obj.obj (op (PrimeSpectrum.basicOpen (ind.{u} n))))) :
    c = 0 ∨ c = 1 := by
  let pt : PrimeSpectrum.basicOpen (ind.{u} n) :=
    ⟨pAt.{u} n, (mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl⟩
  rcases localization_at_pAt_eq_zero_or_one n (c.1 pt) with h0 | h1
  · left
    apply Subtype.ext
    funext y
    have hy : y = pt := Subtype.ext ((mem_basicOpen_ind_iff n y.1).mp y.2)
    subst hy
    exact h0
  · right
    apply Subtype.ext
    funext y
    have hy : y = pt := Subtype.ext ((mem_basicOpen_ind_iff n y.1).mp y.2)
    subst hy
    exact h1

def basicOpen_ind_mem_ESheaf (n : ℕ) :
    ESheaf.{u}.obj.obj (op (PrimeSpectrum.basicOpen (ind.{u} n))) := by
  dsimp [ESheaf, propSheaf, propPresheaf]
  refine ULift.up (PLift.up (fun y hy => ?_))
  have hyn := (mem_basicOpen_ind_iff n y).mp hy
  rw [hyn]
  exact (pInf_ne_pAt n).symm

lemma section_tilde_basicOpen_ind_eq_zero_or_unitSec (n : ℕ)
    (t : (AlgebraicGeometry.tilde IMod.{u}).val.presheaf.obj
      (op (PrimeSpectrum.basicOpen (ind.{u} n)))) :
    t = 0 ∨ t = unitSec (op (PrimeSpectrum.basicOpen (ind.{u} n)))
      (basicOpen_ind_mem_ESheaf n) := by
  let pt : PrimeSpectrum.basicOpen (ind.{u} n) :=
    ⟨pAt.{u} n, (mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl⟩
  rcases localizedModule_at_pAt_eq_zero_or_gen n (t.1 pt) with h0 | h1
  · left
    apply Subtype.ext
    funext y
    have hy : y = pt := Subtype.ext ((mem_basicOpen_ind_iff n y.1).mp y.2)
    subst hy
    exact h0
  · right
    apply Subtype.ext
    funext y
    have hy : y = pt := Subtype.ext ((mem_basicOpen_ind_iff n y.1).mp y.2)
    subst hy
    rw [h1]
    simp only [unitSec]
    congr 1
    · exact Subtype.ext (congrArg ind (idxOf_pAt n _).symm)
    · exact Subtype.ext (congrArg ind (idxOf_pAt n _).symm)

lemma unitSec_basicOpen_ind_ne_zero (n : ℕ) :
    unitSec (op (PrimeSpectrum.basicOpen (ind.{u} n))) (basicOpen_ind_mem_ESheaf n) ≠ 0 := by
  intro h
  let pt : PrimeSpectrum.basicOpen (ind.{u} n) :=
    ⟨pAt.{u} n, (mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl⟩
  have hpt := congrFun (congrArg Subtype.val h) pt
  have hidx : ∀ h : pt.1 ≠ pInf.{u}, idxOf pt.1 h = n := fun h => idxOf_pAt n h
  simp only [unitSec, hidx] at hpt
  exact localizedModule_gen_ne_zero n hpt

lemma freeObj_basicOpen_ind_eq_zero_or_mk (n : ℕ)
    (x : (PresheafOfModules.freeObj (R := XScheme.{u}.ringCatSheaf.obj) ESheaf.{u}.obj).presheaf.obj
      (op (PrimeSpectrum.basicOpen (ind.{u} n)))) :
    x = 0 ∨ x = ModuleCat.freeMk (basicOpen_ind_mem_ESheaf.{u} n) := by
  let h₀ := basicOpen_ind_mem_ESheaf.{u} n
  have hsub : ∀ h : ESheaf.{u}.obj.obj (op (PrimeSpectrum.basicOpen (ind.{u} n))), h = h₀ :=
    fun h => by
      dsimp [ESheaf, propSheaf, propPresheaf] at h h₀ ⊢
      exact Subsingleton.elim h h₀
  let x' : ESheaf.{u}.obj.obj (op (PrimeSpectrum.basicOpen (ind.{u} n))) →₀
      XScheme.{u}.ringCatSheaf.obj.obj (op (PrimeSpectrum.basicOpen (ind.{u} n))) := x
  have hx : x' = (x' h₀) • ModuleCat.freeMk h₀ := by
    ext h
    rw [hsub h]
    change x' h₀ = (x' h₀) * (Finsupp.single h₀ 1 h₀)
    rw [Finsupp.single_eq_same, mul_one]
  rcases section_ring_basicOpen_ind_eq_zero_or_one n (x' h₀) with h0 | h1
  · left
    change x' = 0
    rw [hx, h0]
    exact zero_smul _ _
  · right
    change x' = ModuleCat.freeMk h₀
    rw [hx, h1]
    exact one_smul _ _

lemma phiPresheaf_app_basicOpen_ind_bijective (n : ℕ) :
    Function.Bijective
      (((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app
        (op (PrimeSpectrum.basicOpen (ind.{u} n)))) := by
  let V := op (PrimeSpectrum.basicOpen (ind.{u} n))
  let f := ((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app V
  have hf0 : f 0 = 0 := map_zero _
  have hf1 : f (ModuleCat.freeMk (basicOpen_ind_mem_ESheaf.{u} n)) =
      unitSec V (basicOpen_ind_mem_ESheaf.{u} n) :=
    ModuleCat.freeDesc_apply (phiNat.app V) (basicOpen_ind_mem_ESheaf.{u} n)
  constructor
  · intro x y hxy
    rcases freeObj_basicOpen_ind_eq_zero_or_mk n x with rfl | rfl <;>
    rcases freeObj_basicOpen_ind_eq_zero_or_mk n y with rfl | rfl
    · rfl
    · exact absurd (hf1.symm.trans (hxy.symm.trans hf0)) (unitSec_basicOpen_ind_ne_zero n)
    · exact absurd (hf1.symm.trans (hxy.trans hf0)) (unitSec_basicOpen_ind_ne_zero n)
    · rfl
  · intro t
    rcases section_tilde_basicOpen_ind_eq_zero_or_unitSec n t with rfl | rfl
    · exact ⟨0, hf0⟩
    · exact ⟨ModuleCat.freeMk (basicOpen_ind_mem_ESheaf n), hf1⟩

lemma phiPresheaf_isLocallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology XScheme.{u})
      ((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}) := by
  constructor
  intro U x y hxy p hp
  by_cases hpInf : pInf.{u} ∈ U.unop
  · refine ⟨U.unop, 𝟙 U.unop, ?_, hp⟩
    have hemp : IsEmpty (ESheaf.{u}.obj.obj U) :=
      ⟨fun h => by
        dsimp [ESheaf, propSheaf, propPresheaf] at h
        exact h.down.down pInf.{u} hpInf rfl⟩
    have hxy' : x = y := Finsupp.ext (fun e => isEmptyElim e)
    simp [Presheaf.equalizerSieve, hxy']
  · have hpne : p ≠ pInf.{u} := fun h => hpInf (h ▸ hp)
    obtain ⟨n, rfl⟩ := exists_pAt_of_ne_pInf hpne
    have hle : PrimeSpectrum.basicOpen (ind.{u} n) ≤ U.unop := by
      intro z hz
      rw [(mem_basicOpen_ind_iff n z).mp hz]
      exact hp
    refine ⟨PrimeSpectrum.basicOpen (ind.{u} n), homOfLE hle, ?_,
      (mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl⟩
    change ((PresheafOfModules.freeObj ESheaf.{u}.obj).presheaf.map (homOfLE hle).op) x =
      ((PresheafOfModules.freeObj ESheaf.{u}.obj).presheaf.map (homOfLE hle).op) y
    apply (phiPresheaf_app_basicOpen_ind_bijective n).1
    have hnat := ConcreteCategory.congr_hom
      (((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).naturality (homOfLE hle).op)
    have hx := hnat x
    have hy := hnat y
    change ((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app _
        (((PresheafOfModules.freeObj ESheaf.{u}.obj).presheaf.map (homOfLE hle).op) x) =
      ((AlgebraicGeometry.tilde IMod.{u}).val.presheaf.map (homOfLE hle).op)
        (((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app _ x) at hx
    change ((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app _
        (((PresheafOfModules.freeObj ESheaf.{u}.obj).presheaf.map (homOfLE hle).op) y) =
      ((AlgebraicGeometry.tilde IMod.{u}).val.presheaf.map (homOfLE hle).op)
        (((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}).app _ y) at hy
    exact hx.trans ((congrArg _ hxy).trans hy.symm)

lemma phiPresheaf_isLocallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology XScheme.{u})
      ((PresheafOfModules.toPresheaf _).map phiPresheaf.{u}) := by
  rw [show Presheaf.IsLocallySurjective (Opens.grothendieckTopology XScheme.{u}) _ ↔
      TopCat.Presheaf.IsLocallySurjective _ from Iff.rfl,
    TopCat.Presheaf.isLocallySurjective_iff]
  intro U t p hp
  by_cases hpInf : p = pInf.{u}
  · subst hpInf
    obtain ⟨W, hpW, hWU, m, r, hmr⟩ := t.2 ⟨pInf.{u}, hp⟩
    let V : Opens (PrimeSpectrum.Top RCat.{u}) := W ⊓ PrimeSpectrum.basicOpen (1 - m.1)
    have hpV : pInf.{u} ∈ V := by
      refine ⟨hpW, ?_⟩
      show evalInfHom (1 - m.1) ≠ 0
      rw [map_sub, map_one, show evalInfHom m.1 = 0 from m.2, sub_zero]
      decide
    have hVU : V ≤ U := inf_le_left.trans (leOfHom hWU)
    refine ⟨V, hVU, ⟨0, ?_⟩, hpV⟩
    rw [map_zero]
    symm
    apply Subtype.ext
    funext y
    obtain ⟨hr, hy_eq⟩ := hmr ⟨y.1, y.2.1⟩
    change (fun x => t.1 (hWU x)) ⟨y.1, y.2.1⟩ = 0
    let _ : y.1.asIdeal.IsPrime := y.1.isPrime
    rw [hy_eq, ← LocalizedModule.zero_mk (1 : y.1.asIdeal.primeCompl), LocalizedModule.mk_eq]
    refine ⟨⟨1 - m.1, y.2.2⟩, ?_⟩
    apply Subtype.ext
    show (1 - m.1) * (1 * m.1) = (1 - m.1) * (r * 0)
    rw [one_mul, mul_zero, mul_zero, mul_one_sub_eq_zero]
  · obtain ⟨n, rfl⟩ := exists_pAt_of_ne_pInf hpInf
    have hle : PrimeSpectrum.basicOpen (ind.{u} n) ≤ U := by
      intro z hz
      rw [(mem_basicOpen_ind_iff n z).mp hz]
      exact hp
    obtain ⟨s, hs⟩ := (phiPresheaf_app_basicOpen_ind_bijective n).2
      ((AlgebraicGeometry.tilde IMod.{u}).val.presheaf.map (homOfLE hle).op t)
    exact ⟨PrimeSpectrum.basicOpen (ind.{u} n), hle, ⟨s, hs⟩,
      (mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl⟩

lemma freeModule_isQuasicoherent :
    (freeModule XScheme.{u} ESheaf.{u}).IsQuasicoherent := by
  have _ : Presheaf.IsLocallyInjective (Opens.grothendieckTopology XScheme.{u})
      ((PresheafOfModules.toPresheaf XScheme.{u}.ringCatSheaf.obj).map phiPresheaf.{u}) :=
    phiPresheaf_isLocallyInjective
  have _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology XScheme.{u})
      ((PresheafOfModules.toPresheaf XScheme.{u}.ringCatSheaf.obj).map phiPresheaf.{u}) :=
    phiPresheaf_isLocallySurjective
  have hW : ((Opens.grothendieckTopology XScheme.{u}).W.inverseImage
      (PresheafOfModules.toPresheaf XScheme.{u}.ringCatSheaf.obj)) phiPresheaf.{u} :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (𝟙 XScheme.{u}.ringCatSheaf.obj)] at hW
  have hiso : IsIso ((PresheafOfModules.sheafification (𝟙 XScheme.{u}.ringCatSheaf.obj)).map
      phiPresheaf.{u}) := by
    simpa only [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] using hW
  let e₁ : freeModule XScheme.{u} ESheaf.{u} ≅
      (PresheafOfModules.sheafification (𝟙 XScheme.{u}.ringCatSheaf.obj)).obj
        (AlgebraicGeometry.tilde IMod.{u}).val :=
    @asIso _ _ _ _ _ hiso
  let e₂ : (PresheafOfModules.sheafification (𝟙 XScheme.{u}.ringCatSheaf.obj)).obj
        (AlgebraicGeometry.tilde IMod.{u}).val ≅ AlgebraicGeometry.tilde IMod.{u} :=
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 XScheme.{u}.ringCatSheaf.obj)).counit).app
      (AlgebraicGeometry.tilde IMod.{u})
  exact (SheafOfModules.isQuasicoherent XScheme.{u}.ringCatSheaf).prop_of_iso (e₁ ≪≫ e₂).symm
    (inferInstance : (AlgebraicGeometry.tilde IMod.{u}).IsQuasicoherent)

lemma not_isLocallyConstantSheaf :
    ¬ IsLocallyConstantSheaf XScheme.{u} ESheaf.{u} := by
  intro hloc
  obtain ⟨U, hpU, hconst⟩ := hloc pInf.{u}
  obtain ⟨S, ⟨e⟩⟩ := hconst.mem_essImage
  have hSempty : IsEmpty S := by
    refine ⟨fun s => ?_⟩
    let adj := constantSheafAdj (Opens.grothendieckTopology U) (Type u) Limits.isTerminalTop
    let f := adj.unit.app S ≫ e.hom.hom.app (op ⊤)
    have hmem := f s
    dsimp [Opens.sheafRestrict, ESheaf, propSheaf, propPresheaf] at hmem
    exact hmem.down.down pInf.{u} ⟨⟨pInf.{u}, hpU⟩, trivial, rfl⟩ rfl
  obtain ⟨n, hnU⟩ := exists_pAt_mem_of_pInf_mem U hpU
  let Gempty : TopCat.Sheaf (Type u) (TopCat.of U) :=
    propSheaf (TopCat.of U) (fun _ => False)
  let gPre : (Functor.const (Opens (TopCat.of U))ᵒᵖ).obj S ⟶ Gempty.obj :=
    { app := fun _ => TypeCat.ofHom (fun s => isEmptyElim (α := S) s)
      naturality := fun _ _ _ => by ext s; exact isEmptyElim (α := S) s }
  let gSh : (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (Type u)).obj S ⟶ Gempty :=
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of U)) (Type u)).homEquiv _ _).symm gPre
  let hmap := e.inv ≫ gSh
  let Vn : Opens (TopCat.of U) :=
    (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ XScheme.{u})).obj
      (PrimeSpectrum.basicOpen (ind.{u} n) : Opens XScheme.{u})
  have hne : ((U.sheafRestrict (C := Type u)).obj ESheaf.{u}).obj.obj (op Vn) := by
    dsimp [Opens.sheafRestrict, ESheaf, propSheaf, propPresheaf]
    refine ULift.up (PLift.up (fun y hy => ?_))
    rcases hy with ⟨z, hz, rfl⟩
    have hzn : z.1 = pAt.{u} n := (mem_basicOpen_ind_iff n z.1).mp hz
    change z.1 ≠ pInf.{u}
    rw [hzn]
    exact (pInf_ne_pAt n).symm
  have hbot := hmap.hom.app (op Vn) hne
  dsimp [Gempty, propSheaf, propPresheaf] at hbot
  exact hbot.down.down ⟨pAt.{u} n, hnU⟩
    ((mem_basicOpen_ind_iff n (pAt.{u} n)).mpr rfl)

end OMA.P_mo_263722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263722.main) := by
  intro h
  exact OMA.P_mo_263722.not_isLocallyConstantSheaf
    (h OMA.P_mo_263722.XScheme OMA.P_mo_263722.ESheaf OMA.P_mo_263722.freeModule_isQuasicoherent)
