import OMAStatements.S_mo_265523
import Mathlib
-- Credit: @pankajarm

namespace OMA.X167C

open OMA.S_mo_265523

section P1
variable {R E : Type} [CommRing R] [Ring E] [Algebra R E] (D : S1DGA R E) (C : S1Connection D)

theorem iota_one : D.ι 1 = 0 := by
  have h := D.ι_leibniz 1 1
  simp only [mul_one, D.ε_one, one_mul] at h
  exact left_eq_add.mp h

theorem d_one : D.d 1 = 0 := by
  have h := D.d_leibniz 1 1
  simp only [mul_one, D.ε_one, one_mul] at h
  exact left_eq_add.mp h

theorem eps_Om : D.ε (D.d C.θ) = D.d C.θ := by
  rw [D.ε_d, C.ε_θ, map_neg, neg_neg]

theorem eps_pow (k : ℕ) : D.ε (D.d C.θ ^ k) = D.d C.θ ^ k := by
  induction k with
  | zero => rw [pow_zero, D.ε_one]
  | succ k ih => rw [pow_succ, D.ε_mul, ih, eps_Om]

theorem iota_pow (k : ℕ) : D.ι (D.d C.θ ^ k) = 0 := by
  induction k with
  | zero => rw [pow_zero, iota_one]
  | succ k ih => rw [pow_succ, D.ι_leibniz, ih, C.ι_curv, zero_mul, mul_zero, add_zero]

theorem d_pow (k : ℕ) : D.d (D.d C.θ ^ k) = 0 := by
  induction k with
  | zero => rw [pow_zero, d_one]
  | succ k ih => rw [pow_succ, D.d_leibniz, ih, D.d_sq, zero_mul, mul_zero, add_zero]

theorem iota_term (k : ℕ) (x : E) :
    D.ι (D.d C.θ ^ k * x - D.d C.θ ^ k * C.θ * D.ι x) = 0 := by
  rw [map_sub, D.ι_leibniz, D.ι_leibniz, D.ι_leibniz, iota_pow, eps_pow, C.ι_θ, D.ι_sq]
  simp

theorem iota_iota_term (k : ℕ) (y : E) :
    D.d C.θ ^ k * D.ι y - D.d C.θ ^ k * C.θ * D.ι (D.ι y) = D.d C.θ ^ k * D.ι y := by
  rw [D.ι_sq]; simp

theorem d_term (k : ℕ) (x : E) :
    D.d (D.d C.θ ^ k * x - D.d C.θ ^ k * C.θ * D.ι x) =
      D.d C.θ ^ k * D.d x - D.d C.θ ^ (k + 1) * D.ι x + D.d C.θ ^ k * C.θ * D.d (D.ι x) := by
  rw [map_sub, D.d_leibniz, D.d_leibniz, D.d_leibniz, d_pow, eps_pow, D.ε_mul, eps_pow, C.ε_θ,
    pow_succ]
  noncomm_ring

theorem cd_apply (N : ℕ) (f : Fin (N + 1) → E) (k : Fin (N + 1)) :
    cartanDiff D N f k = if h : k.val = 0 then D.d (f k)
      else D.d (f k) - D.ι (f ⟨k.val - 1, by omega⟩) := rfl

theorem cw_apply (N : ℕ) (f : Fin (N + 1) → E) :
    chernWeilMap D C N f = ∑ k : Fin (N + 1),
      (D.d C.θ ^ k.val * f k - D.d C.θ ^ k.val * C.θ * D.ι (f k)) := rfl

theorem lie_zero (A : Submodule R E) (hA : A ≤ invSubmodule D) (x : E) (hx : x ∈ A) :
    D.d (D.ι x) + D.ι (D.d x) = 0 := by
  have := hA hx
  simp only [invSubmodule, LinearMap.mem_ker, lieDeriv, LinearMap.add_apply,
    LinearMap.coe_comp, Function.comp_apply] at this
  exact this

theorem iota_cw (N : ℕ) (f : Fin (N + 1) → E) : D.ι (chernWeilMap D C N f) = 0 := by
  rw [cw_apply, map_sum]
  exact Finset.sum_eq_zero (fun k _ => iota_term D C k.val (f k))

theorem cd_sq (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  funext k
  rw [cd_apply]
  split_ifs with h0
  · rw [cd_apply, dif_pos h0, D.d_sq]; rfl
  · rw [cd_apply, dif_neg h0, cd_apply]
    split_ifs with h1
    · rw [map_sub, D.d_sq, zero_sub, Pi.zero_apply]
      have := lie_zero D A hA _ (hf ⟨k.val - 1, by omega⟩)
      rw [← neg_add', this, neg_zero]
    · rw [map_sub, D.d_sq, zero_sub, map_sub, D.ι_sq, sub_zero, Pi.zero_apply]
      have := lie_zero D A hA _ (hf ⟨k.val - 1, by omega⟩)
      rw [← neg_add', this, neg_zero]

theorem term_cd (N : ℕ) (f : Fin (N + 1) → E) (k : Fin (N + 1)) :
    D.d C.θ ^ k.val * cartanDiff D N f k - D.d C.θ ^ k.val * C.θ * D.ι (cartanDiff D N f k) =
      (D.d C.θ ^ k.val * D.d (f k) - D.d C.θ ^ k.val * C.θ * D.ι (D.d (f k))) -
      (if h : k.val = 0 then 0 else D.d C.θ ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) := by
  rw [cd_apply]
  split_ifs with h
  · rw [sub_zero]
  · rw [map_sub, D.ι_sq, sub_zero]
    noncomm_ring

theorem shift_sum (N : ℕ) (g : Fin (N + 1) → E) (hN : D.d C.θ ^ (N + 1) = 0) :
    (∑ k : Fin (N + 1), (if h : k.val = 0 then 0 else D.d C.θ ^ k.val * g ⟨k.val - 1, by omega⟩))
      = ∑ k : Fin (N + 1), D.d C.θ ^ (k.val + 1) * g k := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, dif_pos (show ((0 : Fin (N + 1)) : ℕ) = 0 from rfl), zero_add]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, hN, zero_mul, add_zero,
    Fin.val_castSucc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dif_neg (Nat.succ_ne_zero _)]
  rfl

theorem d_cw (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (hN : D.d C.θ ^ (N + 1) = 0) (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  rw [cw_apply, cw_apply, map_sum]
  simp only [term_cd, d_term]
  have hs := shift_sum D C N (fun j => D.ι (f j)) hN
  rw [Finset.sum_sub_distrib, hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hl := lie_zero D A hA _ (hf k)
  rw [eq_neg_of_add_eq_zero_left hl]
  noncomm_ring

theorem cw_basic (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (hN : D.d C.θ ^ (N + 1) = 0) (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    chernWeilMap D C N f ∈ basicSubmodule D := by
  refine ⟨iota_cw D C N f, ?_⟩
  show lieDeriv D (chernWeilMap D C N f) = 0
  simp only [lieDeriv, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [iota_cw, map_zero, d_cw D C N A hA hN f hf, iota_cw, zero_add]

theorem mem_pi_iff (N : ℕ) (A : Submodule R E) (f : Fin (N + 1) → E) :
    f ∈ Submodule.pi Set.univ (fun _ => A) ↔ ∀ k, f k ∈ A := by
  simp [Submodule.mem_pi]

theorem part1 (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (hdA : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A)
    (hN : D.d C.θ ^ (N + 1) = 0) :
      (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
        cartanDiff D N (cartanDiff D N f) = 0 ∧
        chernWeilMap D C N f ∈ basicSubmodule D ∧
        D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
      (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
        ∀ (f : Fin (N + 1) → E)
          (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
          (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
          HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
            Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩) := by
  refine ⟨fun f hf => ⟨cd_sq D N A hA f hf, cw_basic D C N A hA hN f hf,
    d_cw D C N A hA hN f hf⟩, ?_⟩
  let subA : Submodule R (Fin (N + 1) → E) := Submodule.pi Set.univ (fun _ => A)
  let ZC : Submodule R (Fin (N + 1) → E) := subA ⊓ LinearMap.ker (cartanDiff D N)
  let ZB : Submodule R E := basicSubmodule D ⊓ LinearMap.ker D.d
  have hmem : ∀ f ∈ ZC, chernWeilMap D C N f ∈ ZB := by
    intro f hf
    have hfA : ∀ k, f k ∈ A := (mem_pi_iff N A f).mp hf.1
    refine ⟨cw_basic D C N A hA hN f hfA, ?_⟩
    show D.d (chernWeilMap D C N f) = 0
    rw [d_cw D C N A hA hN f hfA]
    have h2 : cartanDiff D N f = 0 := hf.2
    rw [h2, map_zero]
  let φ : ZC →ₗ[R] ZB :=
    LinearMap.codRestrict ZB ((chernWeilMap D C N).comp ZC.subtype) (fun f => hmem f.1 f.2)
  have hle : (LinearMap.range ((cartanDiff D N).domRestrict subA)).comap ZC.subtype ≤
      ((LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap ZB.subtype).comap φ := by
    rintro ⟨f, hf⟩ ⟨⟨g, hg⟩, hgf⟩
    simp only [LinearMap.domRestrict_apply, Submodule.coe_subtype] at hgf
    have hgA : ∀ k, g k ∈ A := (mem_pi_iff N A g).mp hg
    refine ⟨⟨chernWeilMap D C N g, cw_basic D C N A hA hN g hgA⟩, ?_⟩
    simp only [LinearMap.domRestrict_apply, φ, LinearMap.codRestrict_apply,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [d_cw D C N A hA hN g hgA, hgf]
    rfl
  exact ⟨Submodule.mapQ _ _ φ hle, fun f hf hΦ => rfl⟩

end P1


section Model
variable (K : Type) [Field K]

abbrev BM := DualNumber K
abbrev EM := DualNumber (BM K)

open TrivSqZeroExt

theorem snd_mul' (x y : EM K) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  simp [TrivSqZeroExt.snd_mul, mul_comm]

def dM (ω : BM K) : EM K →ₗ[K] EM K where
  toFun x := inl (x.snd * ω)
  map_add' x y := by ext <;> simp [add_mul]
  map_smul' c x := by ext <;> simp

def iM : EM K →ₗ[K] EM K where
  toFun x := inl x.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def eM : EM K →ₗ[K] EM K where
  toFun x := inl x.fst - inr x.snd
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp

theorem dM_apply (ω : BM K) (x : EM K) : dM K ω x = inl (x.snd * ω) := rfl
theorem iM_apply (x : EM K) : iM K x = inl x.snd := rfl
theorem eM_apply (x : EM K) : eM K x = inl x.fst - inr x.snd := rfl

def DM (ω : BM K) : S1DGA K (EM K) where
  d := dM K ω
  ι := iM K
  ε := eM K
  d_sq x := by ext <;> simp [dM_apply]
  ι_sq x := by ext <;> simp [iM_apply]
  ε_invol x := by ext <;> simp [eM_apply]
  ε_mul x y := by ext <;> simp [eM_apply, snd_mul'] <;> ring
  ε_one := by ext <;> simp [eM_apply]
  ε_d x := by ext <;> simp [eM_apply, dM_apply]
  ε_ι x := by ext <;> simp [eM_apply, iM_apply]
  d_leibniz x y := by ext <;> simp [eM_apply, dM_apply, snd_mul'] <;> ring
  ι_leibniz x y := by ext <;> simp [eM_apply, iM_apply, snd_mul'] <;> ring

def CM (ω : BM K) : S1Connection (DM K ω) where
  θ := inr 1
  ε_θ := by ext <;> simp [DM, eM_apply]
  ι_θ := by ext <;> simp [DM, iM_apply]
  ι_curv := by ext <;> simp [DM, iM_apply, dM_apply]

def AM : Submodule K (EM K) := Submodule.span K {(1 : EM K)}

theorem AM_snd (a : EM K) (ha : a ∈ AM K) : a.snd = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  simp

theorem AM_fst_snd (a : EM K) (ha : a ∈ AM K) : a.fst.snd = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  simp

theorem lie_M (ω : BM K) (x : EM K) : lieDeriv (DM K ω) x = 0 := by
  simp only [lieDeriv, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
  ext <;> simp [DM, dM_apply, iM_apply]

theorem AM_inv (ω : BM K) : AM K ≤ invSubmodule (DM K ω) := fun x _ => lie_M K ω x

theorem d_AM (ω : BM K) (a : EM K) (ha : a ∈ AM K) : (DM K ω).d a = 0 := by
  show dM K ω a = 0
  rw [dM_apply, AM_snd K a ha]; simp

theorem i_AM (ω : BM K) (a : EM K) (ha : a ∈ AM K) : (DM K ω).ι a = 0 := by
  show iM K a = 0
  rw [iM_apply, AM_snd K a ha]; simp

theorem AM_closed (ω : BM K) : ∀ a ∈ AM K, (DM K ω).d a ∈ AM K ∧ (DM K ω).ι a ∈ AM K := by
  intro a ha
  rw [d_AM K ω a ha, i_AM K ω a ha]
  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

theorem Om_M (ω : BM K) : (DM K ω).d (CM K ω).θ = inl ω := by
  show dM K ω (inr 1) = inl ω
  rw [dM_apply]; simp

theorem Om3 (ω : BM K) (hω : ω ^ 2 = 0) : (DM K ω).d (CM K ω).θ ^ 3 = 0 := by
  rw [Om_M, inl_pow, pow_succ, hω, zero_mul, inl_zero]

theorem cw_M (ω : BM K) (f : Fin 3 → EM K) (hf : ∀ k, f k ∈ AM K) :
    chernWeilMap (DM K ω) (CM K ω) 2 f = f 0 + inl ω * f 1 + inl (ω ^ 2) * f 2 := by
  rw [cw_apply, Fin.sum_univ_three]
  simp only [i_AM K ω _ (hf _), mul_zero, sub_zero, Om_M, inl_pow]
  simp

theorem cd_M (ω : BM K) (f : Fin 3 → EM K) (hf : ∀ k, f k ∈ AM K) :
    cartanDiff (DM K ω) 2 f = 0 := by
  funext k
  rw [cd_apply]
  split_ifs
  · exact d_AM K ω _ (hf k)
  · rw [d_AM K ω _ (hf k), i_AM K ω _ (hf _), sub_zero]; rfl

theorem not_inj (ω : BM K) (hω : ω ^ 2 = 0)
    (HΦ : CartanCohomology (DM K ω) 2 (AM K) →ₗ[K] BasicCohomology (DM K ω))
    (hH : ∀ (f : Fin 3 → EM K)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => AM K) ⊓ LinearMap.ker (cartanDiff (DM K ω) 2))
            (hΦ : chernWeilMap (DM K ω) (CM K ω) 2 f ∈
              basicSubmodule (DM K ω) ⊓ LinearMap.ker (DM K ω).d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap (DM K ω) (CM K ω) 2 f, hΦ⟩) :
    ¬ Function.Injective HΦ := by
  intro hinj
  let f : Fin 3 → EM K := ![0, 0, 1]
  have hfA : ∀ k, f k ∈ AM K := by
    intro k
    fin_cases k
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  have hf : f ∈ Submodule.pi Set.univ (fun _ => AM K) ⊓
      LinearMap.ker (cartanDiff (DM K ω) 2) :=
    Submodule.mem_inf.mpr ⟨(mem_pi_iff (R := K) (E := EM K) 2 (AM K) f).mpr hfA,
      LinearMap.mem_ker.mpr (cd_M K ω f hfA)⟩
  have hcw : chernWeilMap (DM K ω) (CM K ω) 2 f = 0 := by
    rw [cw_M K ω f hfA]
    simp [f, hω]
  have hΦ : chernWeilMap (DM K ω) (CM K ω) 2 f ∈
      basicSubmodule (DM K ω) ⊓ LinearMap.ker (DM K ω).d := by
    rw [hcw]; exact Submodule.zero_mem _
  have h1 := hH f hf hΦ
  have h0 : (⟨chernWeilMap (DM K ω) (CM K ω) 2 f, hΦ⟩ :
        ↥(basicSubmodule (DM K ω) ⊓ LinearMap.ker (DM K ω).d)) = 0 := Subtype.ext hcw
  have h2 : HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = HΦ 0 :=
    h1.trans ((congrArg Submodule.Quotient.mk h0).trans
      ((Submodule.Quotient.mk_zero _).trans (map_zero HΦ).symm))
  have h3 := (Submodule.Quotient.mk_eq_zero _).mp (hinj h2)
  obtain ⟨⟨g, hg⟩, hgf⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp h3)
  have hgA : ∀ k, g k ∈ AM K := fun k => hg k (Set.mem_univ k)
  have h4 := congrFun hgf 2
  simp only [LinearMap.domRestrict_apply, Submodule.coe_subtype] at h4
  rw [cd_M K ω g hgA] at h4
  have h5 : (0 : EM K) = 1 := by simpa [f] using h4
  have := congrArg (fun z : EM K => z.fst.fst) h5
  simp at this

theorem AM_ZB (ω : BM K) (a : EM K) (ha : a ∈ AM K) :
    a ∈ basicSubmodule (DM K ω) ⊓ LinearMap.ker (DM K ω).d :=
  Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (i_AM K ω a ha),
    LinearMap.mem_ker.mpr (lie_M K ω a)⟩, LinearMap.mem_ker.mpr (d_AM K ω a ha)⟩

theorem not_surj
    (HΦ : CartanCohomology (DM K 0) 2 (AM K) →ₗ[K] BasicCohomology (DM K 0))
    (hH : ∀ (f : Fin 3 → EM K)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => AM K) ⊓ LinearMap.ker (cartanDiff (DM K 0) 2))
            (hΦ : chernWeilMap (DM K 0) (CM K 0) 2 f ∈
              basicSubmodule (DM K 0) ⊓ LinearMap.ker (DM K 0).d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap (DM K 0) (CM K 0) 2 f, hΦ⟩) :
    ¬ Function.Surjective HΦ := by
  intro hs
  have hy : (inl (DualNumber.eps : BM K) : EM K) ∈
      basicSubmodule (DM K 0) ⊓ LinearMap.ker (DM K 0).d := by
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_,
      LinearMap.mem_ker.mpr (lie_M K 0 _)⟩, LinearMap.mem_ker.mpr ?_⟩
    · show iM K _ = 0
      rw [iM_apply]; simp
    · show dM K 0 _ = 0
      rw [dM_apply]; simp
  obtain ⟨z, hz⟩ := hs (Submodule.Quotient.mk ⟨_, hy⟩)
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hfA : ∀ k, f k ∈ AM K := fun k => hf.1 k (Set.mem_univ k)
  have hcw : chernWeilMap (DM K 0) (CM K 0) 2 f = f 0 := by
    rw [cw_M K 0 f hfA]; simp
  have hΦ : chernWeilMap (DM K 0) (CM K 0) 2 f ∈
      basicSubmodule (DM K 0) ⊓ LinearMap.ker (DM K 0).d := by
    rw [hcw]; exact AM_ZB K 0 _ (hfA 0)
  have h1 := (hH f hf hΦ).symm.trans hz
  have h2 := (Submodule.Quotient.eq _).mp h1
  obtain ⟨⟨x, hxb⟩, hx⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp h2)
  simp only [LinearMap.domRestrict_apply, Submodule.coe_subtype, Submodule.coe_sub] at hx
  have h3 : (DM K 0).d x = 0 := by
    show dM K 0 x = 0
    rw [dM_apply]; simp
  rw [h3, hcw] at hx
  have h4 := congrArg (fun w : EM K => w.fst.snd) hx
  simp at h4
  rw [AM_fst_snd K _ (hfA 0)] at h4
  norm_num at h4

theorem surj_eps
    (HΦ : CartanCohomology (DM K DualNumber.eps) 2 (AM K) →ₗ[K]
      BasicCohomology (DM K DualNumber.eps))
    (hH : ∀ (f : Fin 3 → EM K)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => AM K) ⊓
              LinearMap.ker (cartanDiff (DM K DualNumber.eps) 2))
            (hΦ : chernWeilMap (DM K DualNumber.eps) (CM K DualNumber.eps) 2 f ∈
              basicSubmodule (DM K DualNumber.eps) ⊓ LinearMap.ker (DM K DualNumber.eps).d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk
                ⟨chernWeilMap (DM K DualNumber.eps) (CM K DualNumber.eps) 2 f, hΦ⟩) :
    Function.Surjective HΦ := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hxs : x.snd = 0 := by
    have h := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp hx).1).1
    have h' : iM K x = 0 := h
    rw [iM_apply] at h'
    have := congrArg TrivSqZeroExt.fst h'
    simpa using this
  let f : Fin 3 → EM K := ![x.fst.fst • 1, x.fst.snd • 1, 0]
  have hfA : ∀ k, f k ∈ AM K := by
    intro k
    fin_cases k
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.zero_mem _
  have hf : f ∈ Submodule.pi Set.univ (fun _ => AM K) ⊓
      LinearMap.ker (cartanDiff (DM K DualNumber.eps) 2) :=
    Submodule.mem_inf.mpr ⟨fun k _ => hfA k,
      LinearMap.mem_ker.mpr (cd_M K _ f hfA)⟩
  have hcw : chernWeilMap (DM K DualNumber.eps) (CM K DualNumber.eps) 2 f = x := by
    rw [cw_M K _ f hfA]
    refine TrivSqZeroExt.ext ?_ ?_
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [f]
    · simp [f, hxs]
  have hΦ : chernWeilMap (DM K DualNumber.eps) (CM K DualNumber.eps) 2 f ∈
      basicSubmodule (DM K DualNumber.eps) ⊓ LinearMap.ker (DM K DualNumber.eps).d := by
    rw [hcw]; exact hx
  exact ⟨Submodule.Quotient.mk ⟨f, hf⟩,
    (hH f hf hΦ).trans (congrArg Submodule.Quotient.mk (Subtype.ext hcw))⟩

end Model

theorem full : type_of% @OMA.S_mo_265523.main := by
  refine ⟨fun R E _ _ _ D C N A hA hdA hN => part1 D C N A hA hdA hN, fun K _ => ?_, fun K _ => ?_⟩
  · obtain ⟨HΦ, hH⟩ := (part1 (DM K 0) (CM K 0) 2 (AM K) (AM_inv K 0) (AM_closed K 0)
      (Om3 K 0 (by simp))).2
    exact ⟨EM K, inferInstance, inferInstance, DM K 0, CM K 0, AM K, AM_inv K 0, AM_closed K 0,
      Om3 K 0 (by simp), HΦ, hH, not_surj K HΦ hH, not_inj K 0 (by simp) HΦ hH⟩
  · have he : (DualNumber.eps : BM K) ^ 2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]
    obtain ⟨HΦ, hH⟩ := (part1 (DM K DualNumber.eps) (CM K DualNumber.eps) 2 (AM K)
      (AM_inv K _) (AM_closed K _) (Om3 K _ he)).2
    exact ⟨EM K, inferInstance, inferInstance, DM K DualNumber.eps, CM K DualNumber.eps, AM K,
      AM_inv K _, AM_closed K _, Om3 K _ he, HΦ, hH, surj_eps K HΦ hH, not_inj K _ he HΦ hH⟩

end OMA.X167C

theorem OMA.solution : type_of% @OMA.S_mo_265523.main := OMA.X167C.full
