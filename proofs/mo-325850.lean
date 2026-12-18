import OMAStatements.S_mo_325850
import Mathlib

open Filter Topology

namespace OMA.P_mo_325850

open OMA.S_mo_325850

section General

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

theorem isConvex_convEnv (g : H → EReal) : IsConvexEReal (convEnv g) := by
  unfold IsConvexEReal
  have : {p : H × ℝ | convEnv g p.1 ≤ (p.2 : EReal)} =
      ⋂ (f : H → EReal) (_ : IsConvexEReal f) (_ : ∀ y, f y ≤ g y),
        {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp [convEnv, iSup_le_iff]
  rw [this]
  exact convex_iInter fun f => convex_iInter fun hf => convex_iInter fun _ => hf

theorem convEnv_le (g : H → EReal) (x : H) : convEnv g x ≤ g x :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h x

theorem le_convEnv (g f : H → EReal) (hf : IsConvexEReal f) (hfg : ∀ y, f y ≤ g y) (x : H) :
    f x ≤ convEnv g x :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hfg le_rfl))

theorem const_zero_convex : IsConvexEReal (fun _ : H => (0 : EReal)) := by
  unfold IsConvexEReal
  have : {p : H × ℝ | (0 : EReal) ≤ (p.2 : EReal)} = {p : H × ℝ | 0 ≤ p.2} := by
    ext p; simp
  rw [this]
  intro p hp q hq a b ha hb _
  simp only [Set.mem_setOf_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  positivity

variable [TopologicalSpace H]

theorem isConvex_lscConvEnv (g : H → EReal) : IsConvexEReal (lscConvEnv g) := by
  unfold IsConvexEReal
  have : {p : H × ℝ | lscConvEnv g p.1 ≤ (p.2 : EReal)} =
      ⋂ (f : H → EReal) (_ : IsConvexEReal f) (_ : LowerSemicontinuous f)
        (_ : ∀ y, f y ≤ g y), {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp [lscConvEnv, iSup_le_iff]
  rw [this]
  exact convex_iInter fun f => convex_iInter fun hf => convex_iInter fun _ =>
    convex_iInter fun _ => hf

theorem lsc_lscConvEnv (g : H → EReal) : LowerSemicontinuous (lscConvEnv g) :=
  lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_iSup fun hl => lowerSemicontinuous_iSup fun _ => hl

theorem lscConvEnv_le (g : H → EReal) (x : H) : lscConvEnv g x ≤ g x :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h x

theorem le_lscConvEnv (g f : H → EReal) (hf : IsConvexEReal f) (hl : LowerSemicontinuous f)
    (hfg : ∀ y, f y ≤ g y) (x : H) : f x ≤ lscConvEnv g x :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hl (le_iSup_of_le hfg le_rfl)))

theorem lscConvEnv_le_convEnv (g : H → EReal) (x : H) : lscConvEnv g x ≤ convEnv g x :=
  iSup_le fun f => iSup_le fun hf => iSup_le fun _ => iSup_le fun hfg =>
    le_convEnv g f hf hfg x

theorem lsc_le_zero {f : H → EReal} (hf : LowerSemicontinuous f) {z0 : H} (φ : ℝ → H)
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 z0)) (h : ∀ s : ℝ, 0 < s → f (φ s) ≤ 0) : f z0 ≤ 0 := by
  by_contra hc
  push Not at hc
  have h1 := hφ.eventually (hf z0 0 hc)
  obtain ⟨s, hs1, hs2⟩ := (h1.and (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  exact absurd (h s hs2) (not_le.2 hs1)

end General

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem affine_convex (y : H) (b : ℝ) :
    IsConvexEReal (fun z : H => ((inner ℝ y z + b : ℝ) : EReal)) := by
  unfold IsConvexEReal
  have : {p : H × ℝ | ((inner ℝ y p.1 + b : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : H × ℝ | inner ℝ y p.1 + b ≤ p.2} := by
    ext p; simp only [Set.mem_setOf_eq]; norm_cast
  rw [this]
  intro p hp q hq a c ha hc hac
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, inner_add_right, inner_smul_right] at hp hq ⊢
  have e : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
  nlinarith

theorem affine_lsc (y : H) (b : ℝ) :
    LowerSemicontinuous (fun z : H => ((inner ℝ y z + b : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).add
    continuous_const)).lowerSemicontinuous

theorem max_convex {f g : H → EReal} (hf : IsConvexEReal f) (hg : IsConvexEReal g) :
    IsConvexEReal (fun z => max (f z) (g z)) := by
  unfold IsConvexEReal at *
  have : {p : H × ℝ | max (f p.1) (g p.1) ≤ (p.2 : EReal)} =
      {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∩ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    ext p; simp
  rw [this]
  exact hf.inter hg

variable [CompleteSpace H]

theorem le_biconj_of_ge (g : H → EReal) (a : H) (b : ℝ)
    (hab : ∀ x, ((inner ℝ a x + b : ℝ) : EReal) ≤ g x) (f : H → EReal)
    (hfc : IsConvexEReal f) (hfl : LowerSemicontinuous f) (hfg : ∀ y, f y ≤ g y)
    (hfa : ∀ x, ((inner ℝ a x + b : ℝ) : EReal) ≤ f x) (x : H) (c : ℝ)
    (hc : (c : EReal) < f x) : (c : EReal) < fenchelBiconj g x := by
  -- it suffices to produce an affine minorant of g exceeding c at x
  suffices hs : ∃ (y : H) (d : ℝ), (∀ z, ((inner ℝ y z + d : ℝ) : EReal) ≤ g z) ∧
      c < inner ℝ y x + d by
    obtain ⟨y, d, hyd, hlt⟩ := hs
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) ?_
    exact le_iSup_of_le y (le_iSup_of_le d (le_iSup_of_le hyd le_rfl))
  by_cases hdom : ∃ z0, f z0 ≠ ⊤
  swap
  · push Not at hdom
    refine ⟨0, c + 1, fun z => ?_, by simp⟩
    exact le_top.trans ((hdom z).symm.le.trans (hfg z))
  obtain ⟨z0, hz0⟩ := hdom
  -- the epigraph
  set E : Set (H × ℝ) := {p | f p.1 ≤ (p.2 : EReal)} with hE
  have hEc : IsClosed E := by
    have h1 := hfl.isClosed_epigraph
    have h2 : Continuous (fun p : H × ℝ => (p.1, (p.2 : EReal))) :=
      continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
    exact h1.preimage h2
  have hxc : (x, c) ∉ E := by
    simp only [hE, Set.mem_setOf_eq, not_le]
    exact hc
  obtain ⟨ℓ, s, hℓx, hℓE⟩ := geometric_hahn_banach_point_closed hfc hEc hxc
  set β : ℝ := ℓ (0, 1) with hβ
  set u : H := (InnerProductSpace.toDual ℝ H).symm (ℓ.comp (ContinuousLinearMap.inl ℝ H ℝ))
    with hu
  have hℓ : ∀ z t, ℓ (z, t) = inner ℝ u z + t * β := by
    intro z t
    have e1 : (z, t) = (z, (0:ℝ)) + t • ((0:H), (1:ℝ)) := by simp
    rw [e1, map_add, map_smul, smul_eq_mul, hu, InnerProductSpace.toDual_symm_apply]
    simp [β]
  -- real value of f at points of the domain
  have hreal : ∀ z, f z ≠ ⊤ → ∃ r : ℝ, f z = r := by
    intro z hz
    have hbot : f z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hfa z)
    exact ⟨(f z).toReal, (EReal.coe_toReal hz hbot).symm⟩
  have hmemE : ∀ z (r t : ℝ), f z = r → r ≤ t → s < inner ℝ u z + t * β := by
    intro z r t hr hrt
    have := hℓE (z, t) (by
      simp only [hE, Set.mem_setOf_eq, hr]
      exact EReal.coe_le_coe_iff.2 hrt)
    rwa [hℓ] at this
  obtain ⟨r0, hr0⟩ := hreal z0 hz0
  have hβnn : 0 ≤ β := by
    by_contra hneg
    push Not at hneg
    set T := max 0 ((inner ℝ u z0 + r0 * β - s) / (-β)) with hT
    have h1 := hmemE z0 r0 (r0 + T) hr0 (by simp [hT])
    have h2 : (inner ℝ u z0 + r0 * β - s) / (-β) ≤ T := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at h2
    nlinarith
  have hx' := hℓx
  rw [hℓ] at hx'
  rcases hβnn.lt_or_eq with hβpos | hβ0
  · -- non-vertical hyperplane
    refine ⟨-(1 / β) • u, s / β, fun z => ?_, ?_⟩
    · refine le_trans ?_ (hfg z)
      by_cases hz : f z = ⊤
      · rw [hz]; exact le_top
      obtain ⟨r, hr⟩ := hreal z hz
      have := hmemE z r r hr le_rfl
      rw [hr, EReal.coe_le_coe_iff, inner_smul_left]
      simp only [conj_trivial]
      rw [show -(1 / β) * inner ℝ u z + s / β = (s - inner ℝ u z) / β by ring,
        div_le_iff₀ hβpos]
      linarith
    · rw [inner_smul_left]
      simp only [conj_trivial]
      rw [show -(1 / β) * inner ℝ u x + s / β = (s - inner ℝ u x) / β by ring,
        lt_div_iff₀ hβpos]
      linarith
  · -- vertical hyperplane: tilt the given affine minorant
    have hdpos : 0 < s - inner ℝ u x := by
      rw [← hβ0] at hx'; linarith
    set d := s - inner ℝ u x with hd
    set lam : ℝ := (|c - (inner ℝ a x + b)| + 1) / d with hlam
    have hlam0 : 0 ≤ lam := by positivity
    refine ⟨a - lam • u, b + lam * s, fun z => ?_, ?_⟩
    · refine le_trans ?_ (hfg z)
      by_cases hz : f z = ⊤
      · rw [hz]; exact le_top
      obtain ⟨r, hr⟩ := hreal z hz
      have h1 := hmemE z r r hr le_rfl
      rw [← hβ0, mul_zero, add_zero] at h1
      refine le_trans ?_ (hfa z)
      rw [EReal.coe_le_coe_iff, inner_sub_left, inner_smul_left]
      simp only [conj_trivial]
      nlinarith
    · rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial]
      have hl : lam * d = |c - (inner ℝ a x + b)| + 1 := by
        rw [hlam]; field_simp
      have := le_abs_self (c - (inner ℝ a x + b))
      nlinarith

theorem lscConvEnv_le_biconj (g : H → EReal) (a : H) (b : ℝ)
    (hab : ∀ x, ((inner ℝ a x + b : ℝ) : EReal) ≤ g x) (x : H) :
    lscConvEnv g x ≤ fenchelBiconj g x := by
  refine iSup_le fun f => iSup_le fun hfc => iSup_le fun hfl => iSup_le fun hfg => ?_
  set f' : H → EReal := fun z => max (f z) ((inner ℝ a z + b : ℝ) : EReal)
  have h1 : f x ≤ f' x := le_max_left _ _
  refine le_trans h1 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hcon
  have := le_biconj_of_ge g a b hab f' (max_convex hfc (affine_convex a b))
    (hfl.sup (affine_lsc a b)) (fun y => max_le (hfg y) (hab y)) (fun y => le_max_right _ _) x c hc2
  exact absurd (hc1.trans this) (lt_irrefl _)

theorem biconj_le_lscConvEnv (g : H → EReal) (x : H) : fenchelBiconj g x ≤ lscConvEnv g x :=
  iSup_le fun y => iSup_le fun b => iSup_le fun h =>
    le_lscConvEnv g _ (affine_convex y b) (affine_lsc y b) h x

theorem sub_eq_iSup (A : ℝ) (G : EReal) :
    (A : EReal) - G = ⨆ (b : ℝ) (_ : G ≤ ((-b : ℝ) : EReal)), ((A + b : ℝ) : EReal) := by
  induction G using EReal.rec with
  | bot =>
    have : (A : EReal) - ⊥ = ⊤ := by simp
    rw [this]
    refine ((EReal.eq_top_iff_forall_lt _).2 fun M => ?_).symm
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith : M < A + (M - A + 1))) ?_
    exact le_iSup_of_le (M - A + 1) (le_iSup_of_le bot_le le_rfl)
  | top =>
    have : (A : EReal) - ⊤ = ⊥ := by simp
    rw [this]
    symm
    refine le_antisymm (iSup_le fun b => iSup_le fun h => ?_) bot_le
    exact absurd h (not_le.2 (EReal.coe_lt_top _))
  | coe γ =>
    rw [← EReal.coe_sub]
    refine le_antisymm ?_ (iSup_le fun b => iSup_le fun h => ?_)
    · refine le_iSup_of_le (-γ) (le_iSup_of_le (by simp) ?_)
      rw [EReal.coe_le_coe_iff]; linarith
    · rw [EReal.coe_le_coe_iff] at h ⊢; linarith

theorem sub_le_iff' (r b : ℝ) (G : EReal) :
    (r : EReal) - G ≤ ((-b : ℝ) : EReal) ↔ ((r + b : ℝ) : EReal) ≤ G := by
  induction G using EReal.rec with
  | bot =>
    simp only [EReal.coe_sub_bot, top_le_iff, EReal.coe_ne_top, le_bot_iff, EReal.coe_ne_bot]
  | top =>
    simp
  | coe γ =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

theorem biconj_eq (g : H → EReal) (x : H) :
    fenchelConj (fenchelConj g) x = fenchelBiconj g x := by
  unfold fenchelConj fenchelBiconj
  refine iSup_congr fun y => ?_
  rw [sub_eq_iSup]
  refine iSup_congr fun b => ?_
  have hiff : (⨆ z : H, ((inner ℝ y z : ℝ) : EReal) - g z) ≤ ((-b : ℝ) : EReal) ↔
      ∀ z, ((inner ℝ y z + b : ℝ) : EReal) ≤ g z := by
    rw [iSup_le_iff]
    exact forall_congr' fun z => sub_le_iff' _ _ _
  rw [real_inner_comm]
  exact iSup_congr_Prop hiff fun _ => rfl

theorem part1 (g : H → EReal)
    (hex : ∃ (a : H) (b : ℝ), ∀ x : H, ((@inner ℝ H _ a x + b : ℝ) : EReal) ≤ g x) :
    IsConvexEReal (lscConvEnv g) ∧ LowerSemicontinuous (lscConvEnv g) ∧
      (∀ x : H, lscConvEnv g x ≤ g x) ∧
      (∀ x : H, fenchelConj (fenchelConj g) x = lscConvEnv g x) ∧
      (∀ x : H, fenchelBiconj g x = lscConvEnv g x) := by
  obtain ⟨a, b, hab⟩ := hex
  have hB : ∀ x, fenchelBiconj g x = lscConvEnv g x := fun x =>
    le_antisymm (biconj_le_lscConvEnv g x) (lscConvEnv_le_biconj g a b hab x)
  exact ⟨isConvex_lscConvEnv g, lsc_lscConvEnv g, lscConvEnv_le g,
    fun x => (biconj_eq g x).trans (hB x), hB⟩

end Hilbert

theorem part2 (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hex : ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, @inner ℝ _ _ a x + b ≤ g x) :
    (∀ x, convEnv (fun z => (g z : EReal)) x ≠ ⊥ ∧
          convEnv (fun z => (g z : EReal)) x ≠ ⊤) ∧
        Continuous (fun x => (convEnv (fun z => (g z : EReal)) x).toReal) ∧
        (∀ x, fenchelConj (fenchelConj (fun z => (g z : EReal))) x =
              convEnv (fun z => (g z : EReal)) x) := by
  obtain ⟨a, b, hab⟩ := hex
  set C := convEnv (fun z => (g z : EReal)) with hCdef
  have hlow : ∀ x, ((inner ℝ a x + b : ℝ) : EReal) ≤ C x := fun x =>
    le_convEnv _ _ (affine_convex a b) (fun y => EReal.coe_le_coe_iff.2 (hab y)) x
  have hup : ∀ x, C x ≤ g x := convEnv_le _
  have hne_bot : ∀ x, C x ≠ ⊥ := fun x => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlow x)
  have hne_top : ∀ x, C x ≠ ⊤ := fun x => ne_top_of_le_ne_top (EReal.coe_ne_top _) (hup x)
  set F := fun x => (C x).toReal with hFdef
  have hCF : ∀ x, C x = F x := fun x => (EReal.coe_toReal (hne_top x) (hne_bot x)).symm
  have hc : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | C p.1 ≤ (p.2 : EReal)} :=
    isConvex_convEnv _
  have hconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
    have hx : (x, F x) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | C p.1 ≤ (p.2 : EReal)} := by
      simp only [Set.mem_setOf_eq]; rw [hCF]
    have hy : (y, F y) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | C p.1 ≤ (p.2 : EReal)} := by
      simp only [Set.mem_setOf_eq]; rw [hCF]
    have := hc hx hy hp hq hpq
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at this
    rw [hCF] at this
    exact EReal.coe_le_coe_iff.1 this
  have hcont : Continuous F := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hlsc : LowerSemicontinuous C := by
    have : C = fun x => ((F x : ℝ) : EReal) := funext hCF
    rw [this]; exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have heq : ∀ x, lscConvEnv (fun z => (g z : EReal)) x = C x := fun x =>
    le_antisymm (lscConvEnv_le_convEnv _ x)
      (le_lscConvEnv _ C (isConvex_convEnv _) hlsc (convEnv_le _) x)
  refine ⟨fun x => ⟨hne_bot x, hne_top x⟩, hcont, fun x => ?_⟩
  rw [← heq x]
  exact ((part1 (fun z => (g z : EReal)) ⟨a, b, fun x => EReal.coe_le_coe_iff.2 (hab x)⟩).2.2.2.1 x)

section Concrete

open Classical in
noncomputable def Fl {H : Type*} [AddCommGroup H] [Module ℝ H] (l : H →ₗ[ℝ] ℝ) (z : H) : EReal :=
  if 0 < l z then 0 else if z = 0 then 1 else ⊤

theorem Fl_le_iff {H : Type*} [AddCommGroup H] [Module ℝ H] (l : H →ₗ[ℝ] ℝ) (z : H) (t : ℝ) :
    Fl l z ≤ (t : EReal) ↔ (0 < l z ∧ 0 ≤ t) ∨ (z = 0 ∧ 1 ≤ t) := by
  unfold Fl
  split_ifs with h1 h2
  · constructor
    · intro h; exact Or.inl ⟨h1, by exact_mod_cast h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact_mod_cast h
      · exact_mod_cast (show (0:ℝ) ≤ t by linarith)
  · constructor
    · intro h; exact Or.inr ⟨h2, by exact_mod_cast h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h h1
      · exact_mod_cast h
  · constructor
    · intro h; exact absurd h (not_le.2 (EReal.coe_lt_top t))
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h h1
      · exact absurd h h2

theorem Fl_convex {H : Type*} [AddCommGroup H] [Module ℝ H] (l : H →ₗ[ℝ] ℝ) :
    IsConvexEReal (Fl l) := by
  unfold IsConvexEReal
  have : {p : H × ℝ | Fl l p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | (0 < l p.1 ∧ 0 ≤ p.2) ∨ (p.1 = 0 ∧ 1 ≤ p.2)} := by
    ext p; simp only [Set.mem_setOf_eq]; exact Fl_le_iff l p.1 p.2
  rw [this]
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, map_add, map_smul] at hp hq ⊢
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · left
    refine ⟨?_, by positivity⟩
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' hp1
      have := mul_nonneg hb hq1.le
      linarith
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq1
  · rcases ha.lt_or_eq with ha' | ha'
    · left
      rw [hq1]
      simp only [smul_zero, add_zero, map_smul, smul_eq_mul, map_zero, mul_zero]
      exact ⟨mul_pos ha' hp1, by positivity⟩
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      right
      simp [hq1, hq2]
  · rcases hb.lt_or_eq with hb' | hb'
    · left
      rw [hp1]
      simp only [smul_zero, zero_add, map_smul, smul_eq_mul, map_zero, mul_zero]
      exact ⟨mul_pos hb' hq1, by positivity⟩
    · subst hb'
      have ha1 : a = 1 := by linarith
      subst ha1
      right
      simp [hp1, hp2]
  · right
    rw [hp1, hq1]
    refine ⟨by simp, ?_⟩
    nlinarith

theorem g₁_eq : g₁ = Fl LinearMap.id := by
  funext x
  unfold g₁ Fl
  simp only [LinearMap.id_apply]

theorem g₁_nonneg (x : ℝ) : 0 ≤ g₁ x := by
  unfold g₁; split_ifs <;> simp

theorem part3 : convEnv g₁ = g₁ ∧
      ¬ LowerSemicontinuous (convEnv g₁) ∧
      lscConvEnv g₁ 0 = 0 ∧ convEnv g₁ 0 = 1 ∧ lscConvEnv g₁ 0 < convEnv g₁ 0 := by
  have hconv : IsConvexEReal g₁ := by rw [g₁_eq]; exact Fl_convex _
  have h1 : convEnv g₁ = g₁ := funext fun x =>
    le_antisymm (convEnv_le g₁ x) (le_convEnv g₁ g₁ hconv (fun _ => le_rfl) x)
  have h0 : g₁ 0 = 1 := by simp [g₁]
  have hpos : ∀ s : ℝ, 0 < s → g₁ s = 0 := fun s hs => by simp [g₁, hs]
  have htend : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id)
  have h3 : lscConvEnv g₁ 0 = 0 := by
    refine le_antisymm (iSup_le fun f => iSup_le fun hf => iSup_le fun hl => iSup_le fun hfg =>
      ?_) ?_
    · exact lsc_le_zero hl (fun s => s) htend fun s hs => (hfg s).trans (hpos s hs).le
    · exact le_lscConvEnv g₁ (fun _ => 0) const_zero_convex lowerSemicontinuous_const
        g₁_nonneg 0
  refine ⟨h1, fun hl => ?_, h3, by rw [h1, h0], by rw [h3, h1, h0]; exact zero_lt_one⟩
  rw [h1] at hl
  have := lsc_le_zero hl (fun s => s) htend fun s hs => (hpos s hs).le
  rw [h0] at this
  exact absurd this (by norm_num)

theorem branches_eq : hyperbolaBranches = {p : EuclideanSpace ℝ (Fin 2) | |p 0| * p 1 = 1} := by
  ext p
  simp only [hyperbolaBranches, Set.mem_setOf_eq]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [abs_of_pos h0]; exact h1
    · rw [abs_of_neg h0]; exact h1
  · intro h
    rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
    · right; exact ⟨h0, by rwa [abs_of_neg h0] at h⟩
    · simp [h0] at h
    · left; exact ⟨h0, by rwa [abs_of_pos h0] at h⟩

theorem branches_closed : IsClosed hyperbolaBranches := by
  rw [branches_eq]
  exact isClosed_eq (by fun_prop) continuous_const

theorem g₂_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ g₂ p := by
  unfold g₂; split_ifs <;> simp

theorem zero_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ hyperbolaBranches := by
  simp [hyperbolaBranches]

theorem g₂_zero : g₂ 0 = 1 := by
  simp [g₂, zero_not_mem]

theorem key_Q (f : EuclideanSpace ℝ (Fin 2) → EReal) (hf : IsConvexEReal f)
    (hfg : ∀ p, f p ≤ g₂ p) (y : ℝ) (hy : 0 < y) : f (WithLp.toLp 2 ![0, y]) ≤ 0 := by
  set P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / y, y] with hP
  set Q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / y), y] with hQ
  have hPb : P ∈ hyperbolaBranches := by
    simp only [hyperbolaBranches, Set.mem_setOf_eq, hP]
    left
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by positivity, by field_simp⟩
  have hQb : Q ∈ hyperbolaBranches := by
    simp only [hyperbolaBranches, Set.mem_setOf_eq, hQ]
    right
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by
      have : 0 < 1 / y := by positivity
      linarith, by field_simp⟩
  have hgP : g₂ P = 0 := by simp [g₂, hPb]
  have hgQ : g₂ Q = 0 := by simp [g₂, hQb]
  have hPm : (P, (0:ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_setOf_eq, EReal.coe_zero]; exact (hfg P).trans hgP.le
  have hQm : (Q, (0:ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_setOf_eq, EReal.coe_zero]; exact (hfg Q).trans hgQ.le
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := hf
  have := hconv hPm hQm (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q = WithLp.toLp 2 ![0, y] := by
    ext i
    fin_cases i <;> simp [hP, hQ] <;> ring
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, mul_zero, add_zero, e, EReal.coe_zero] at this
  exact this

theorem tend2 : Tendsto (fun s : ℝ => (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)))
    (𝓝[>] 0) (𝓝 0) := by
  have e : (fun s : ℝ => (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2))) =
      fun s => s • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext s; ext i; fin_cases i <;> simp
  rw [e]
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hc : Continuous (fun s : ℝ => s • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_id.smul continuous_const
  exact hc.tendsto' 0 0 (by simp)

theorem f0_le_g₂ (p : EuclideanSpace ℝ (Fin 2)) :
    Fl (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap p ≤
      g₂ p := by
  by_cases hb : p ∈ hyperbolaBranches
  · have hp1 : 0 < p 1 := by
      rcases hb with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · by_contra hc; push Not at hc; nlinarith
      · by_contra hc; push Not at hc; nlinarith
    have : Fl (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap p
        = 0 := by
      unfold Fl; simp [hp1]
    rw [this]; exact g₂_nonneg p
  · by_cases h0 : p = 0
    · subst h0
      rw [g₂_zero]; unfold Fl; simp
    · have : g₂ p = ⊤ := by simp [g₂, hb, h0]
      rw [this]; exact le_top

theorem g₂_lsc : LowerSemicontinuous g₂ := by
  intro x y hy
  by_cases hx : x ∈ hyperbolaBranches
  · have : g₂ x = 0 := by simp [g₂, hx]
    rw [this] at hy
    exact Eventually.of_forall fun x' => lt_of_lt_of_le hy (g₂_nonneg x')
  · by_cases hx0 : x = 0
    · have : g₂ x = 1 := by rw [hx0]; exact g₂_zero
      rw [this] at hy
      filter_upwards [branches_closed.isOpen_compl.mem_nhds hx] with x' hx'
      refine lt_of_lt_of_le hy ?_
      unfold g₂
      simp only [Set.mem_compl_iff] at hx'
      split_ifs <;> simp
    · have hcl : IsClosed (hyperbolaBranches ∪ {0}) := branches_closed.union isClosed_singleton
      have hxm : x ∈ (hyperbolaBranches ∪ {0})ᶜ := by simp [hx, hx0]
      filter_upwards [hcl.isOpen_compl.mem_nhds hxm] with x' hx'
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hx'
      have : g₂ x' = ⊤ := by simp [g₂, hx'.1, hx'.2]
      rw [this]
      have : g₂ x = ⊤ := by simp [g₂, hx, hx0]
      rw [this] at hy
      exact hy

theorem part4 : LowerSemicontinuous g₂ ∧
      (∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0) ∧
      convEnv g₂ 0 = 1 ∧
      ¬ LowerSemicontinuous (convEnv g₂) ∧
      lscConvEnv g₂ 0 = 0 ∧ lscConvEnv g₂ 0 < convEnv g₂ 0 := by
  have hb : ∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0 := by
    intro y hy
    refine le_antisymm (iSup_le fun f => iSup_le fun hf => iSup_le fun hfg =>
      key_Q f hf hfg y hy) ?_
    exact le_convEnv g₂ (fun _ => 0) const_zero_convex g₂_nonneg _
  have hc : convEnv g₂ 0 = 1 := by
    refine le_antisymm ((convEnv_le g₂ 0).trans g₂_zero.le) ?_
    have := le_convEnv g₂ _ (Fl_convex
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)
      f0_le_g₂ 0
    refine le_trans (le_of_eq ?_) this
    unfold Fl; simp
  have he : lscConvEnv g₂ 0 = 0 := by
    refine le_antisymm (iSup_le fun f => iSup_le fun hf => iSup_le fun hl => iSup_le fun hfg =>
      ?_) ?_
    · exact lsc_le_zero hl _ tend2 fun s hs => key_Q f hf hfg s hs
    · exact le_lscConvEnv g₂ (fun _ => 0) const_zero_convex lowerSemicontinuous_const
        g₂_nonneg 0
  refine ⟨g₂_lsc, hb, hc, fun hl => ?_, he, by rw [he, hc]; exact zero_lt_one⟩
  have := lsc_le_zero hl _ tend2 fun s hs => (hb s hs).le
  rw [hc] at this
  exact absurd this (by norm_num)

end Concrete

end OMA.P_mo_325850

open OMA.P_mo_325850 in
theorem OMA.solution : type_of% @OMA.S_mo_325850.main := by
  exact ⟨fun H _ _ _ g hex => part1 g hex, fun n g hex => part2 n g hex, part3, part4⟩
