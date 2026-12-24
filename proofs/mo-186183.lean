import OMAStatements.S_mo_186183
import Mathlib
-- Credit: @mjkang-estrella (Codex)

/-!
We work with the homogeneous coordinates
  θ₄(z)^8, θ₄(nz)^8, θ₃(z)^8 - n² θ₃(nz)^8.
They have finite slash orbits of weight four, and power series over ℚ
in exp(π i z). Taking many monomials forces a homogeneous relation:
kill the low coefficients and apply a level-one vanishing argument to
the product of all translates. At z = i/√n the last coordinate vanishes.
Cancelling its largest common power leaves an algebraic ratio of the
other two. Inversion then recovers the requested theta constants.
-/
noncomputable section
open Complex Filter UpperHalfPlane ModularForm Asymptotics
open scoped Topology Real UpperHalfPlane MatrixGroups ModularForm Manifold
open OMA.S_mo_186183
namespace SingularTheta

open SlashAction

def nome (z : ℍ) := cexp (π * Complex.I * z)

lemma nome_norm (z : ℍ) : ‖nome z‖ = Real.exp (-π * z.im) := by
  simp [nome, Complex.norm_exp, Complex.mul_re]

lemma nome_le (z : ℍ) : ‖nome z‖ ≤ 1 := by
  rw [nome_norm, Real.exp_le_one_iff]
  have := z.im_pos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) this.le

lemma nome_disc : (nome ^ 2) =O[atImInfty] ModularForm.discriminant := by
  apply IsBigO.trans _ exp_isBigO_discriminant
  apply isBigO_of_le
  intro z
  rw [Pi.pow_apply, norm_pow, nome_norm, Real.norm_eq_abs, Real.abs_exp, sq,
      ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

lemma pslash (k : ℤ) (γ : SL(2, ℤ)) (f : (ℍ → ℂ)) (d : ℕ) :
    (f ^ d) ∣[k * d] γ = (f ∣[k] γ) ^ d := by
  induction d with
  | zero => simpa using is_invariant_one γ
  | succ d ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ, mul_slash_SL2, ih, pow_succ]

lemma tiny {k : ℤ} {m : ℕ} {f : (ℍ → ℂ)} (hf : MDiff f)
    (hinv : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (hk : k < 12 * m)
    (ho : f =O[atImInfty] (nome ^ (2 * m))) : f = 0 := by
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  have hnon : ∀ z : ℍ, (ModularForm.discriminant ^ m) z ≠ 0 := fun z =>
    pow_ne_zero _ (discriminant_ne_zero z)
  have hslash (γ : SL(2, ℤ)) : (f / ModularForm.discriminant ^ m) ∣[k - 12 * m] γ = f / ModularForm.discriminant ^ m := by
    rw [div_slash_SL2, hinv, pslash]
    have e : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
      SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant γ
    rw [e]
  have hb : IsBoundedAtImInfty (f / ModularForm.discriminant ^ m) := by
    rw [pow_mul] at ho
    obtain ⟨C, hC⟩ := isBigO_iff.mp (ho.trans (nome_disc.pow m))
    apply isBoundedAtImInfty_iff.mpr
    obtain ⟨A,hA⟩ := atImInfty_mem _ |>.mp hC
    refine ⟨C,A,fun z hz => ?_⟩
    rw [Pi.div_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hnon z))]
    exact hA z hz
  let g : ModularForm 𝒮ℒ (k - 12 * m) :=
    { toFun := f / ModularForm.discriminant ^ m
      slash_action_eq' := by
        rintro _ ⟨γ,rfl⟩
        exact hslash γ
      holo' := hf.div (hΔ.pow m) hnon
      bdd_at_cusps' := by
        intro _ hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hslash]
        exact hb }
  have hzero : f / ModularForm.discriminant ^ m = 0 :=
    ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.mpr hk) g
  ext z : 1
  exact (div_eq_zero_iff.mp (congrFun hzero z)).resolve_right (hnon z)

def orbit (k : ℤ) (f : (ℍ → ℂ)) : Set (ℍ → ℂ) := Set.range (fun γ : SL(2, ℤ) => f ∣[k] γ)

lemma orbit_self (k : ℤ) (f : (ℍ → ℂ)) : f ∈ orbit k f :=
  ⟨1, by simp⟩

lemma orbit_closed {k : ℤ} {f g : (ℍ → ℂ)} (hg : g ∈ orbit k f) (γ : SL(2, ℤ)) :
    g ∣[k] γ ∈ orbit k f := by
  obtain ⟨δ, rfl⟩ := hg
  exact ⟨δ * γ, slash_mul ..⟩

abbrev Bdd (f : (ℍ → ℂ)) := atImInfty.BoundedAtFilter f

lemma bounded_prod (s : Finset (ℍ → ℂ)) (hs : ∀ g ∈ s, Bdd g) : Bdd (∏ g ∈ s, g) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact const_boundedAtFilter _ (1 : ℂ)
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hs a (by simp)).mul (ih (by aesop))

lemma vanishing {k : ℤ} {m : ℕ} {f : (ℍ → ℂ)} (hf : MDiff f)
    (hF : (orbit k f).Finite) (hb : ∀ γ : SL(2, ℤ), Bdd (f ∣[k] γ))
    (hk : k * (orbit k f).ncard < 12 * m)
    (ho : f =O[atImInfty] (nome ^ (2 * m))) : f = 0 := by
  classical
  let s := hF.toFinset
  have mem (g : (ℍ → ℂ)) : g ∈ s ↔ g ∈ orbit k f := hF.mem_toFinset
  have hstable (g) (hg : g ∈ s) (γ : SL(2, ℤ)) : g ∣[k] γ ∈ s :=
    (mem _).mpr (orbit_closed ((mem _).mp hg) γ)
  have hs (g) (hg : g ∈ s) : MDiff g := by
    obtain ⟨γ,rfl⟩ := (mem _).mp hg
    exact hf.slash k γ
  have hinv (γ : SL(2, ℤ)) :
      (∏ g ∈ s, g) ∣[k * s.card] γ = (∏ g ∈ s, g) := by
    have he : (∏ g ∈ s, g) ∣[k * s.card] γ = ∏ g ∈ s, g ∣[k] γ := by
      simp only [SL_slash, prod_slash]
      simp
    rw [he]
    refine Finset.prod_bij (fun g _ => g ∣[k] γ) (fun g hg => hstable g hg γ) ?_ ?_
      (fun _ _ => rfl)
    · intro a _ b _ hab
      have heq := congrArg (fun g : (ℍ → ℂ) => g ∣[k] γ⁻¹) hab
      simpa [← slash_mul] using heq
    · intro b h
      exact ⟨_, hstable b h γ⁻¹, by simp [← slash_mul]⟩
  have hcard : s.card = (orbit k f).ncard := (Set.ncard_eq_toFinset_card _ hF).symm
  have hbound : (∏ g ∈ s.erase f, g) =O[atImInfty] (1 : (ℍ → ℂ)) := by
    have hh : Bdd (∏ g ∈ s.erase f, g) := by
      apply bounded_prod
      intro g hg
      obtain ⟨γ, rfl⟩ := (mem _).mp (Finset.mem_of_mem_erase hg)
      exact hb γ
    refine IsBigO.trans (g := (1 : ℍ → ℝ)) hh ?_
    exact isBigO_of_le _ (by simp)
  have hz : (∏ g ∈ s, g) = 0 := by
    apply tiny (.prod hs) hinv (m := m) (by rwa [hcard])
    rw [← Finset.mul_prod_erase s (fun g => g) ((mem f).mpr (orbit_self _ _))]
    have hmul : (f * ∏ g ∈ s.erase f, g) =O[atImInfty] (nome ^ (2 * m) * 1 : (ℍ → ℂ)) :=
      ho.mul hbound
    rwa [mul_one] at hmul
  obtain ⟨g,hg,hgz⟩ := (UpperHalfPlane.prod_eq_zero_iff hs).mp hz
  obtain ⟨γ, rfl⟩ := (mem _).mp hg
  exact (slash_eq_zero_iff ..).mp hgz

open Polynomial

-- Polynomial approximation at infinity, with coefficients in ℚ.
def RationalQ (f : (ℍ → ℂ)) := ∀ m : ℕ, ∃ P : ℚ[X],
    (f - aeval nome P) =O[atImInfty] (nome ^ m)

lemma bdd_const (c : ℚ) : Bdd (algebraMap ℚ (ℍ → ℂ) c) := by
  change Bdd (Function.const ℍ (algebraMap ℚ ℂ c))
  exact const_boundedAtFilter _ _

lemma nome_bdd : Bdd nome :=
  isBigO_of_le _ (fun z => by simpa using nome_le z)

lemma bpow {f : (ℍ → ℂ)} (h : Bdd f) (d : ℕ) : Bdd (f ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ d ih => rw [pow_succ]; exact ih.mul h

lemma poly_bdd (p : ℚ[X]) : Bdd (aeval nome p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (bdd_const a).mul (bpow nome_bdd n)

lemma fast_mul {f g h : (ℍ → ℂ)} (hf : f =O[atImInfty] h) (hg : Bdd g) :
    (f * g) =O[atImInfty] h := by
  have hgb : g =O[atImInfty] (1 : (ℍ → ℂ)) :=
    IsBigO.trans (g := (1 : ℍ → ℝ)) hg (isBigO_of_le _ (by simp))
  have H : (f * g) =O[atImInfty] (h * 1) := hf.mul hgb
  rwa [mul_one] at H

lemma RationalQ.bdd {f : (ℍ → ℂ)} (hf : RationalQ f) : Bdd f := by
  obtain ⟨p,hp⟩ := hf 0
  rw [pow_zero] at hp
  have he : Bdd (f - aeval nome p) :=
    hp.trans (isBigO_of_le _ (by simp))
  simpa using he.add (poly_bdd p)

lemma rational_const (c : ℚ) : RationalQ (algebraMap ℚ (ℍ → ℂ) c) := by
  intro m
  refine ⟨C c, ?_⟩
  rw [aeval_C, sub_self]
  exact isBigO_zero _ _

lemma RationalQ.add {f g : (ℍ → ℂ)} (hf : RationalQ f) (hg : RationalQ g) : RationalQ (f + g) := by
  intro m
  obtain ⟨p,hp⟩ := hf m
  obtain ⟨q,hq⟩ := hg m
  refine ⟨p + q, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact hp.add hq

lemma RationalQ.mul {f g : (ℍ → ℂ)} (hf : RationalQ f) (hg : RationalQ g) : RationalQ (f * g) := by
  intro m
  obtain ⟨p,hp⟩ := hf m
  obtain ⟨q,hq⟩ := hg m
  refine ⟨p * q, ?_⟩
  rw [map_mul, show f * g - aeval nome p * aeval nome q =
    (f - aeval nome p) * g + (g - aeval nome q) * aeval nome p by ring]
  exact (fast_mul hp hg.bdd).add (fast_mul hq (poly_bdd _))

lemma RationalQ.pow {f : (ℍ → ℂ)} (hf : RationalQ f) (d : ℕ) : RationalQ (f ^ d) := by
  induction d with
  | zero => simpa using rational_const 1
  | succ d ih => rw [pow_succ]; exact ih.mul hf

lemma fast_combination {ι : Type} [Fintype ι] {A : ι → (ℍ → ℂ)}
    (ha : ∀ i, RationalQ (A i)) {N : ℕ} (hN : N < Fintype.card ι) :
    ∃ c : ι → ℚ, (∃ i, c i ≠ 0) ∧ (∑ i, c i • A i) =O[atImInfty] (nome ^ N) := by
  choose p hp using fun i => ha i N
  let v (i : ι) (j : Fin N) := (p i).coeff j
  have h : ¬ LinearIndependent ℚ v := by
    intro hh
    exact hN.not_ge (by simpa [Module.finrank_pi] using hh.fintype_card_le_finrank)
  obtain ⟨c,hc,hne⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨c,hne,?_⟩
  have hd : (X : ℚ[X]) ^ N ∣ ∑ i, c i • p i := by
    rw [X_pow_dvd_iff]
    intro d hd
    simpa [v, Finset.sum_apply, finsetSum_coeff, coeff_smul] using congrFun hc ⟨d,hd⟩
  obtain ⟨R,hR⟩ := hd
  have he : (∑ i, c i • (A i - aeval nome (p i))) =O[atImInfty] (nome ^ N) :=
    IsBigO.sum (fun i _ => (hp i).const_smul_left _)
  have he' : (aeval nome (∑ i, c i • p i)) =O[atImInfty] (nome ^ N) := by
    rw [hR, map_mul, aeval_X_pow]
    exact fast_mul (isBigO_refl _ _) (poly_bdd R)
  simp only [map_sum, map_smul] at he'
  simp only [smul_sub, Finset.sum_sub_distrib] at he
  rw [← sub_add_cancel (∑ i, c i • A i) (∑ i, c i • aeval nome (p i))]
  exact he.add he'

structure Good (f : (ℍ → ℂ)) : Prop where
  holo : MDiff f
  orbit_fin : (orbit 4 f).Finite
  bdd : ∀ γ : SL(2, ℤ), Bdd (f ∣[(4 : ℤ)] γ)
  rat : RationalQ f

abbrev Pairs (d : ℕ) := Fin (d+1) × Fin (d+1)

def block (d : ℕ) (f g : (ℍ → ℂ)) (i : Fin (d+1)) : (ℍ → ℂ) :=
  f ^ (i : ℕ) * g ^ (d - (i : ℕ))

def term (d : ℕ) (f g h : (ℍ → ℂ)) (ij : Pairs d) : (ℍ → ℂ) :=
  block d f g ij.2 * block d h g ij.1

def comb (d : ℕ) (c : Pairs d → ℚ) (f g h : (ℍ → ℂ)) : (ℍ → ℂ) :=
  ∑ ij, c ij • term d f g h ij

variable {d : ℕ} {f g h : (ℍ → ℂ)}

lemma bslash (γ : SL(2, ℤ)) (i : Fin (d+1)) (f g : (ℍ → ℂ)) :
    (block d f g i) ∣[(4 : ℤ) * d] γ =
    block d (f ∣[(4 : ℤ)] γ) (g ∣[(4 : ℤ)] γ) i := by
  have e : (4 : ℤ) * d = 4 * (i : ℕ) + 4 * ((d - (i : ℕ) : ℕ) : ℤ) := by omega
  unfold block
  rw [e, mul_slash_SL2, pslash, pslash]

lemma cslash (γ : SL(2, ℤ)) (c : Pairs d → ℚ) (f g h : (ℍ → ℂ)) :
    (comb d c f g h) ∣[(8 : ℤ) * d] γ =
    comb d c (f ∣[(4 : ℤ)] γ) (g ∣[(4 : ℤ)] γ) (h ∣[(4 : ℤ)] γ) := by
  have e : (8 : ℤ) * d = (4 : ℤ) * d + 4 * d := by ring
  simp only [comb, term, e, sum_slash, SL_smul_slash, mul_slash_SL2, bslash]

lemma c_holo (c : Pairs d → ℚ) (hf : MDiff f) (hg : MDiff g) (hh : MDiff h) :
    MDiff (comb d c f g h) := by
  refine MDifferentiable.sum fun ij _ => ?_
  rw [Algebra.smul_def]
  exact (mdifferentiable_const (c := (c ij : ℂ))).mul
    (((hf.pow _).mul (hg.pow _)).mul ((hh.pow _).mul (hg.pow _)))

lemma c_bdd (c : Pairs d → ℚ) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    Bdd (comb d c f g h) := by
  apply IsBigO.sum
  intro ij _
  exact IsBigO.const_smul_left (((bpow hf _).mul (bpow hg _)).mul
    ((bpow hh _).mul (bpow hg _)) : Bdd (term d f g h ij)) _

lemma relation (hf : Good f) (hg : Good g) (hh : Good h) :
    ∃ (d : ℕ) (c : Pairs d → ℚ), (∃ ij, c ij ≠ 0) ∧ comb d c f g h = 0 := by
  let V := (orbit 4 f) ×ˢ (orbit 4 g) ×ˢ (orbit 4 h)
  have hv : V.Finite := hf.orbit_fin.prod (hg.orbit_fin.prod hh.orbit_fin)
  let d := 2 * V.ncard + 2
  let m := d * V.ncard + 1
  have hsize : 2 * m < Fintype.card (Pairs d) := by
    simp only [Pairs, Fintype.card_prod, Fintype.card_fin, m, d]
    nlinarith
  have hrat (ij : Pairs d) : RationalQ (term d f g h ij) :=
    ((hf.rat.pow _).mul (hg.rat.pow _)).mul ((hh.rat.pow _).mul (hg.rat.pow _))
  obtain ⟨c,hc,ho⟩ := fast_combination hrat hsize
  refine ⟨d,c,hc,?_⟩
  let L := fun p : (ℍ → ℂ) × (ℍ → ℂ) × (ℍ → ℂ) => comb d c p.1 p.2.1 p.2.2
  have hs : orbit ((8 : ℤ) * d) (comb d c f g h) ⊆ L '' V := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨(f ∣[(4:ℤ)] γ, g ∣[(4:ℤ)] γ, h ∣[(4:ℤ)] γ), ⟨⟨γ,rfl⟩,⟨γ,rfl⟩,⟨γ,rfl⟩⟩,(cslash γ c f g h).symm⟩
  refine vanishing (c_holo c hf.holo hg.holo hh.holo) ((hv.image L).subset hs) ?_ ?_ ho
  · intro γ
    rw [cslash]
    exact c_bdd c (hf.bdd γ) (hg.bdd γ) (hh.bdd γ)
  · have hc' := (Set.ncard_le_ncard hs (hv.image L)).trans (Set.ncard_image_le hv)
    have hle := Nat.mul_le_mul_left (8*d) hc'
    have hnat : 8 * d * (orbit ((8 : ℤ) * d) (comb d c f g h)).ncard < 12 * m :=
      hle.trans_lt (by unfold m; nlinarith)
    exact_mod_cast hnat

lemma row_algebraic {z : ℍ} (hne : g z ≠ 0) (b : Fin (d+1) → ℚ)
    (hb : ∃ i, b i ≠ 0) (hrow : ∑ i, b i • block d f g i z = 0) :
    IsAlgebraic ℚ (f z / g z) := by
  let P := ∑ i : Fin (d+1), (monomial i (b i) : ℚ[X])
  refine ⟨P,?_,?_⟩
  · obtain ⟨i,hi⟩ := hb
    intro he
    apply hi
    have hcoeff : P.coeff i = b i := by
      unfold P
      rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro j _ hji
        simp [coeff_monomial, (mt Fin.ext hji)]
    rw [← hcoeff, he, coeff_zero]
  · apply (mul_eq_zero.mp (show aeval (f z / g z) P * g z ^ d = 0 from ?_)).resolve_right
      (pow_ne_zero _ hne)
    unfold P
    rw [map_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hrow
    rw [aeval_monomial, Algebra.smul_def, mul_assoc]
    simp only [block, Pi.mul_apply, Pi.pow_apply]
    congr 1
    rw [div_pow, show g z ^ d = g z ^ (i : ℕ) * g z ^ (d - i) from
      by rw [← pow_add, Nat.add_sub_of_le (show (i : ℕ) ≤ d by omega)],
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne)]

def reduced (d : ℕ) (c : Pairs d → ℚ) (j : Fin (d+1)) (f g h : (ℍ → ℂ)) : (ℍ → ℂ) :=
  ∑ a : Pairs d, c a • (block d f g a.2 *
    (h ^ (a.1.val - j.val) * g ^ (d - a.1.val)))

lemma cancel_power (hf : MDiff f) (hg : MDiff g) (hh : MDiff h) (hn : h ≠ 0)
    (c : Pairs d → ℚ) (j : Fin (d+1)) (hmin : ∀ a, c a ≠ 0 → j ≤ a.1)
    (he : comb d c f g h = 0) : reduced d c j f g h = 0 := by
  have hm : MDiff (reduced d c j f g h) := by
    refine MDifferentiable.sum fun a _ => ?_
    rw [Algebra.smul_def]
    exact (mdifferentiable_const (c := (c a : ℂ))).mul
      (((hf.pow _).mul (hg.pow _)).mul ((hh.pow _).mul (hg.pow _)))
  have hprod : reduced d c j f g h * h ^ (j : ℕ) = 0 := by
    unfold reduced
    rw [Finset.sum_mul, ← he]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hca : c a = 0
    · simp [hca]
    have e := hmin a hca
    rw [smul_mul_assoc, mul_assoc, mul_right_comm (h ^ _) (g ^ _) (h ^ _),
      ← pow_add, Nat.sub_add_cancel e]
    rfl
  have hn' (k : ℕ) : h ^ k ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Ne, UpperHalfPlane.mul_eq_zero_iff (hh.pow k) hh]; tauto
  exact ((UpperHalfPlane.mul_eq_zero_iff hm (hh.pow _)).mp hprod).resolve_right (hn' _)

lemma specialize {z : ℍ} (hf : Good f) (hg : Good g) (hh : Good h)
    (hn : h ≠ 0) (hz : h z = 0) (hgz : g z ≠ 0) :
    IsAlgebraic ℚ (f z / g z) := by
  classical
  obtain ⟨d,c,⟨a,ha⟩,he⟩ := relation hf hg hh
  let U := Finset.univ.filter fun x => c x ≠ 0
  obtain ⟨⟨j,i⟩,hji,hmin⟩ := Finset.exists_min_image U Prod.fst
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hm : ∀ a, c a ≠ 0 → j ≤ a.1 := fun a hca =>
    hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hca⟩)
  have hs := congrFun (cancel_power hf.holo hg.holo hh.holo hn c j hm he) z
  simp only [reduced, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.pow_apply, Pi.zero_apply, hz, Fintype.sum_prod_type] at hs
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hs
  · simp only [Nat.sub_self, pow_zero, one_mul, ← smul_mul_assoc, ← Finset.sum_mul] at hs
    exact row_algebraic hgz (fun r => c (j,r)) ⟨i,(Finset.mem_filter.mp hji).2⟩
      ((mul_eq_zero.mp hs).resolve_right (pow_ne_zero _ hgz))
  · intro b _ hbj
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hc : c (b,r) = 0
    · simp [hc]
    have hlt : j < b := lt_of_le_of_ne (hm _ hc) (Ne.symm hbj)
    rw [zero_pow (by omega), zero_mul, mul_zero, smul_zero]

-- The level-two theta form has just three possible translates.
def base (z : ℍ) := jacobiTheta z ^ 8

def alt (z : ℍ) := jacobiTheta (1 + (z : ℂ)) ^ 8

lemma base_S : base ∣[(4 : ℤ)] ModularGroup.S = base := by
  ext z : 1
  rw [slash_action_eq'_iff]
  have e : ((-Complex.I * (z : ℂ)) ^ ((1 : ℂ) / 2)) ^ 8 = (z : ℂ) ^ 4 := by
    rw [← cpow_mul_nat, show ((1 : ℂ) / 2) * (↑(8 : ℕ)) = ↑(4 : ℕ) by norm_num,
      cpow_natCast, mul_pow, (show Even (4 : ℕ) by decide).neg_pow, I_pow_four, one_mul]
  rw [base, jacobiTheta_S_smul, mul_pow, e]
  norm_num [base, ModularGroup.S]

lemma slash_T (f : (ℍ → ℂ)) (z : ℍ) : (f ∣[(4 : ℤ)] ModularGroup.T) z = f ((1:ℝ) +ᵥ z) := by
  rw [SL_slash_apply, modular_T_smul]
  change f _ * (((((0:ℤ):ℝ):ℂ) * z + (((1:ℤ):ℝ):ℂ)) ^ (-(4 : ℤ))) = _
  norm_num

lemma base_T : base ∣[(4 : ℤ)] ModularGroup.T = alt := by
  ext z : 1
  simp [slash_T, base, alt, coe_vadd]

lemma alt_T : alt ∣[(4 : ℤ)] ModularGroup.T = base := by
  ext z : 1
  rw [slash_T, alt, coe_vadd, Complex.ofReal_one, ← add_assoc, one_add_one_eq_two,
    jacobiTheta_two_add]
  rfl

lemma alt_SS : (alt ∣[(4 : ℤ)] ModularGroup.S) ∣[(4 : ℤ)] ModularGroup.S = alt := by
  have e : ModularGroup.T * ModularGroup.S * ModularGroup.S = ModularGroup.S * ModularGroup.S * ModularGroup.T := by decide
  rw [← base_T, ← slash_mul, ← slash_mul, ← mul_assoc, e, slash_mul, slash_mul, base_S, base_S]

lemma alt_ST : (alt ∣[(4 : ℤ)] ModularGroup.S) ∣[(4 : ℤ)] ModularGroup.T = alt ∣[(4 : ℤ)] ModularGroup.S := by
  have e : ModularGroup.T * ModularGroup.S * ModularGroup.T = ModularGroup.S⁻¹ * ModularGroup.T⁻¹ * ModularGroup.S := by decide
  have eS : base ∣[(4 : ℤ)] ModularGroup.S⁻¹ = base := by
    simpa only [← slash_mul, mul_inv_cancel, slash_one] using
      (congrArg (fun f : (ℍ → ℂ) => f ∣[(4 : ℤ)] ModularGroup.S⁻¹) base_S).symm
  have eT : base ∣[(4 : ℤ)] ModularGroup.T⁻¹ = alt := by
    simpa only [← slash_mul, mul_inv_cancel, slash_one] using
      (congrArg (fun f : (ℍ → ℂ) => f ∣[(4 : ℤ)] ModularGroup.T⁻¹) alt_T).symm
  rw [← base_T, ← slash_mul, ← slash_mul, ← mul_assoc, e, slash_mul, slash_mul, eS, eT, base_T]

lemma base_orbit : orbit 4 base ⊆ {base,alt,alt ∣[(4 : ℤ)] ModularGroup.S} := by
  let V : Set (ℍ → ℂ) := {base,alt,alt ∣[(4 : ℤ)] ModularGroup.S}
  have gen (f) (hf : f ∈ V) (u : SL(2, ℤ)) (hu : u ∈ ({ModularGroup.S,ModularGroup.T} : Set SL(2, ℤ))) :
      f ∣[(4 : ℤ)] u ∈ V ∧ (f ∣[(4 : ℤ)] u) ∣[(4 : ℤ)] u = f := by
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hf hu
    rcases hf with rfl|rfl|rfl <;> rcases hu with rfl|rfl <;>
      simp [V, base_S, base_T, alt_T, alt_SS, alt_ST]
  change orbit 4 base ⊆ V
  rintro _ ⟨γ, rfl⟩
  change base ∣[(4 : ℤ)] γ ∈ V
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction_right with
  | one => simp [V]
  | mul_right x _ y hy ih =>
    rw [slash_mul]
    exact (gen _ ih y hy).1
  | mul_inv_cancel x _ y hy ih =>
    rw [slash_mul]
    have e := congrArg (fun a : (ℍ → ℂ) => a ∣[(4 : ℤ)] y⁻¹) (gen _ ih y hy).2
    change ((_ ∣[(4 : ℤ)] y) ∣[(4 : ℤ)] y⁻¹) = _ at e
    rw [← slash_mul, mul_inv_cancel, slash_one] at e
    rw [← e]
    exact (gen _ ih y hy).1

lemma base_fin : (orbit 4 base).Finite :=
  (((Set.finite_singleton _).insert _).insert _).subset base_orbit

lemma alt_fin : (orbit 4 alt).Finite := by
  rw [← base_T]
  refine base_fin.subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨ModularGroup.T * γ, slash_mul ..⟩

-- Separate a fixed-determinant matrix into a level-one factor and
-- an upper triangular representative. This controls the scaled forms.
open FixedDetMatrices
variable {n : ℕ}

def stretch (hn : 0 < n) (z : ℍ) : ℍ :=
  ⟨n * (z : ℂ), by
    simp only [Complex.mul_im, natCast_re, natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hn) z.im_pos⟩

lemma reduce_exists (hn : 0 < n) (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ (δ : SL(2, ℤ)) (B : reps n), A = δ • B.val := by
  induction A using FixedDetMatrices.induction_on (m := (n : ℤ)) (by exact_mod_cast hn.ne') with
  | h0 A h₁ h₂ h₃ h₄ => exact ⟨1, ⟨A,h₁,h₂,h₃,h₄⟩, (one_smul _ _).symm⟩
  | hS A ih =>
    obtain ⟨δ,B,rfl⟩ := ih
    exact ⟨ModularGroup.S * δ, B, (mul_smul ..).symm⟩
  | hT A ih =>
    obtain ⟨δ,B,rfl⟩ := ih
    exact ⟨ModularGroup.T * δ, B, (mul_smul ..).symm⟩

lemma triangular (hn : 0 < n) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (B : reps n),
      ∀ i j, (if i = (0 : Fin 2) then (n : ℤ) * γ i j else γ i j) =
      δ i 0 * B.1.1 0 j + δ i 1 * B.1.1 1 j := by
  let A : FixedDetMatrix (Fin 2) ℤ n :=
    ⟨!![(n:ℤ),0;0,1] * γ.1, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.det_fin_two_of]; ring⟩
  obtain ⟨δ,B,h⟩ := reduce_exists hn A
  refine ⟨δ,B, fun i j => ?_⟩
  have he := congrArg (fun C => C.1 i j) h
  change (!![(n:ℤ),0;0,1] * γ.1) i j = (δ.1 * B.1.1) i j at he
  fin_cases i <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using he

lemma diag_pos (hn : 0 < n) (B : reps n) : 0 < B.1.1 1 1 := by
  have he := B.1.2
  rw [Matrix.det_fin_two, B.2.1, mul_zero, sub_zero] at he
  exact pos_of_mul_pos_right (he.symm ▸ (by exact_mod_cast hn : (0:ℤ) < n)) B.2.2.1.le

def affine (hn : 0 < n) (B : reps n) (z : ℍ) : ℍ :=
  ⟨((B.1.1 0 0 : ℂ) * z + B.1.1 0 1) / B.1.1 1 1, by
    simp only [div_intCast_im, add_im, intCast_im, Complex.mul_im, intCast_re,
      zero_mul, add_zero]
    exact div_pos (mul_pos (by exact_mod_cast B.2.2.1) z.im_pos)
      (by exact_mod_cast diag_pos hn B)⟩

lemma coe_action (γ : SL(2, ℤ)) (z : ℍ) :
    ↑(γ • z) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, Int.coe_castRingHom,
    Complex.ofReal_intCast]

def transfer (hn : 0 < n) (B : reps n) (f : (ℍ → ℂ)) (z : ℍ) : ℂ :=
  f (affine hn B z) * (B.1.1 1 1 : ℂ) ^ (-(4 : ℤ))

lemma transfer_exists (hn : 0 < n) (γ : SL(2, ℤ)) (f : (ℍ → ℂ)) :
    ∃ (δ : SL(2, ℤ)) (B : reps n),
      (f ∘ stretch hn) ∣[(4 : ℤ)] γ = transfer hn B (f ∣[(4 : ℤ)] δ) := by
  obtain ⟨δ,B,hB⟩ := triangular hn γ
  refine ⟨δ,B,?_⟩
  ext z : 1
  have hw : (B.1.1 1 1 : ℂ) ≠ 0 := by exact_mod_cast (diag_pos hn B).ne'
  have hrow (i : Fin 2) :
      ((δ i 0 : ℂ) * ↑(affine hn B z) + δ i 1) * B.1.1 1 1 =
      (if i = 0 then (n : ℂ) else 1) * ((γ i 0 : ℂ) * z + γ i 1) := by
    have h0 := hB i 0
    have h1 := hB i 1
    rw [B.2.1, mul_zero, add_zero] at h0
    simp only [affine, add_mul, mul_assoc, div_mul_cancel₀ _ hw]
    by_cases hi : i = 0 <;> simp only [hi, if_true, if_false] at h0 h1 ⊢ <;>
      have A := congrArg (Int.cast : ℤ → ℂ) h0 <;>
      have D := congrArg (Int.cast : ℤ → ℂ) h1 <;>
      push_cast at A D <;> linear_combination - (z : ℂ) * A - D
  have hd := hrow 1
  norm_num at hd
  have ha : stretch hn (γ • z) = δ • affine hn B z := by
    apply UpperHalfPlane.coe_injective
    change (n : ℂ) * ↑(γ • z) = _
    have h₀ := hrow 0
    rw [if_pos rfl] at h₀
    rw [coe_action, coe_action, ← mul_div_assoc, ← hd, ← h₀, mul_div_mul_right _ _ hw]
  rw [SL_slash_apply, Function.comp_apply, ha, transfer, SL_slash_apply,
    ModularGroup.denom_apply, ModularGroup.denom_apply, ← hd, mul_zpow, mul_assoc]

lemma stretch_fin (hn : 0 < n) (hf : (orbit 4 f).Finite) :
    (orbit 4 (f ∘ stretch hn)).Finite := by
  have hs : (⋃ B : reps n, transfer hn B '' (orbit 4 f)).Finite :=
    Set.finite_iUnion fun B => hf.image _
  refine hs.subset ?_
  rintro _ ⟨γ,rfl⟩
  obtain ⟨δ,B,he⟩ := transfer_exists hn γ f
  exact Set.mem_iUnion.mpr ⟨B,_,⟨δ,rfl⟩,he.symm⟩

lemma stretch_bdd (hn : 0 < n) (hf : ∀ γ : SL(2, ℤ), Bdd (f ∣[(4 : ℤ)] γ))
    (γ : SL(2, ℤ)) : Bdd ((f ∘ stretch hn) ∣[(4 : ℤ)] γ) := by
  obtain ⟨δ,B,he⟩ := transfer_exists hn γ f
  rw [he]
  suffices hb : Bdd ((f ∣[(4 : ℤ)] δ) ∘ affine hn B) from
    hb.mul (const_boundedAtFilter _ _)
  obtain ⟨M,A,hA⟩ := isBoundedAtImInfty_iff.mp (hf δ)
  refine isBoundedAtImInfty_iff.mpr ⟨M, A * B.1.1 1 1 / B.1.1 0 0, fun z hz => hA _ ?_⟩
  change A ≤ (((B.1.1 0 0 : ℂ) * z + B.1.1 0 1) / B.1.1 1 1).im
  simp only [div_intCast_im, add_im, intCast_im, Complex.mul_im, intCast_re,
    zero_mul, add_zero, coe_im]
  rw [le_div_iff₀ (by exact_mod_cast diag_pos hn B), mul_comm (B.1.1 0 0 : ℝ)]
  exact (div_le_iff₀ (by exact_mod_cast B.2.2.1)).mp hz

-- Half-period transformations. Eighth powers remove the choice
-- of a fourth root of the nome in theta2.
lemma twist (τ : ℂ) : jacobiTheta (1 + τ) = jacobiTheta₂ (1/2) τ := by
  apply tsum_congr
  intro j
  unfold jacobiTheta₂_term
  obtain ⟨u,hu⟩ := Int.even_mul_pred_self j
  have hc := congrArg (Int.cast : ℤ → ℂ) hu
  push_cast at hc
  rw [show (π : ℂ) * Complex.I * (j : ℂ)^2 * (1 + τ) =
    (u : ℂ) * (2 * π * Complex.I) +
      (2 * π * Complex.I * j * (1/2) + π * Complex.I * (j : ℂ)^2 * τ) by
    linear_combination (π * Complex.I) * hc,
    Complex.exp_add, exp_int_mul_two_pi_mul_I, one_mul]

def tail2 (q : ℂ) := ∑' j : ℕ, q ^ (j * (j + 1))

lemma half_series (z : ℍ) : jacobiTheta₂ ((z:ℂ) / 2) z = 2 * tail2 (nome z) := by
  have hs := (hasSum_jacobiTheta₂_term ((z:ℂ) / 2) z.im_pos).nat_add_neg_add_one
  rw [← hs.tsum_eq, tail2, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [jacobiTheta₂_term, Int.cast_natCast, Int.cast_neg, Int.cast_add,
    Int.cast_one, nome, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [two_mul]
  ring_nf

lemma quarter (q : ℂ) : (q ^ ((1 : ℂ)/4)) ^ 8 = q ^ 2 := by
  rw [← cpow_mul_nat, show (1 : ℂ)/4 * (↑(8 : ℕ)) = ↑(2 : ℕ) by norm_num, cpow_natCast]

lemma theta2_neg (q : ℂ) : theta2 (-q) ^ 8 = theta2 q ^ 8 := by
  have h : tail2 (-q) = tail2 q := tsum_congr fun j => (Nat.even_mul_succ_self j).neg_pow _
  change (2 * (-q) ^ ((1 : ℂ)/4) * tail2 (-q)) ^ 8 =
    (2 * q ^ ((1 : ℂ)/4) * tail2 q) ^ 8
  simp only [mul_pow, quarter, neg_sq, h]

lemma alt_S (z : ℍ) : (alt ∣[(4 : ℤ)] ModularGroup.S) z = theta2 (nome z) ^ 8 := by
  have hne : (z : ℂ) ≠ 0 := z.ne_zero
  let r := (-Complex.I * (z : ℂ)) ^ ((1 : ℂ)/2)
  let a := (π : ℂ) * Complex.I * z / 4
  have hr : r ^ 8 = (z : ℂ)^4 := by
    unfold r
    rw [← cpow_mul_nat, show (1 : ℂ)/2 * (↑(8 : ℕ)) = ↑(4 : ℕ) by norm_num,
      cpow_natCast, mul_pow, (show Even (4 : ℕ) by decide).neg_pow, I_pow_four, one_mul]
  have hr0 : r ≠ 0 := fun he => (pow_ne_zero 4 hne) (hr.symm.trans (by simp [he]))
  have hq : cexp a ^ 8 = nome z ^ 2 := by
    rw [nome, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    unfold a
    push_cast
    congr 1
    ring
  have trans : jacobiTheta (1 + ↑(ModularGroup.S • z)) =
      r * cexp a * jacobiTheta₂ ((z:ℂ) / 2) z := by
    rw [twist, jacobiTheta₂_functional_equation ((z:ℂ) / 2) z,
      show -(π : ℂ) * Complex.I * ((z : ℂ) / 2) ^ 2 / z = -a by
        unfold a; field_simp; ring,
      show (z : ℂ) / 2 / z = 1 / 2 by field_simp, Complex.exp_neg,
      modular_S_smul]
    change jacobiTheta₂ (1/2) (-(z:ℂ))⁻¹ = r * cexp a *
      (1 / r * (cexp a)⁻¹ * jacobiTheta₂ (1/2) (-1 / z))
    rw [inv_neg, neg_div, one_div (z : ℂ)]
    field_simp
  rw [SL_slash_apply, ModularGroup.denom_S, alt, trans, half_series,
    mul_pow, mul_pow, hr, hq, zpow_neg, zpow_ofNat]
  change _ = (2 * (nome z) ^ ((1 : ℂ)/4) * tail2 (nome z)) ^ 8
  simp only [mul_pow, quarter]
  field_simp

lemma nome_small (z : ℍ) (hz : 1 ≤ z.im) : ‖nome z‖ ≤ 1/4 := by
  rw [nome_norm, neg_mul, Real.exp_neg, ← one_div, div_le_div_iff_of_pos_left
    zero_lt_one (Real.exp_pos _) (by norm_num)]
  have hp : 3 ≤ π * z.im := le_trans Real.pi_gt_three.le (by nlinarith [Real.pi_pos])
  linarith [Real.add_one_le_exp (π * z.im)]

lemma nome_lim : Tendsto nome atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [nome_norm, neg_mul]
  apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
  exact (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop Real.pi_pos

lemma series_tail {q : ℂ} {r : ℝ} (hr : r ≤ 1/4) (hq : ‖q‖ ≤ r)
    (p : ℕ → ℕ) (hp : ∀ j, j ≤ p j) (m : ℕ) :
    ‖(∑' j, q ^ p j) - ∑ j ∈ Finset.range m, q ^ p j‖ ≤ 2 * r ^ m := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hq
  have hr1 : r < 1 := by linarith
  have hj (j : ℕ) : ‖q ^ p j‖ ≤ r ^ j := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (hp j))
  have hs : Summable (fun j => q ^ p j) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr1) hj
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ m)
  have hle (j : ℕ) : ‖q ^ p (j+m)‖ ≤ r ^ m * r ^ j := by
    simpa only [pow_add, mul_comm] using hj (j+m)
  have hn : Summable fun j => ‖q ^ p (j+m)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum.summable
  rw [← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hle hsum.summable).trans ?_)
  rw [hsum.tsum_eq, mul_comm]
  gcongr
  rw [← one_div, div_le_iff₀ (by linarith)]
  linarith

def series (p : ℕ → ℕ) (u : (ℍ → ℂ)) (z : ℍ) : ℂ := ∑' j, u z ^ p j

lemma series_fast (p : ℕ → ℕ) (hp : ∀ j, j ≤ p j) {u : (ℍ → ℂ)}
    (hu : ∀ z, ‖u z‖ ≤ ‖nome z‖) (m : ℕ) :
    (series p u - ∑ j ∈ Finset.range m, u ^ (p j)) =O[atImInfty] (nome ^ m) := by
  refine isBigO_iff.mpr ⟨2,(atImInfty_mem _).mpr ⟨1,fun z hz => ?_⟩⟩
  change ‖(series p u - ∑ j ∈ Finset.range m, u ^ (p j)) z‖ ≤ 2 * ‖(nome ^ m) z‖
  simp only [series, Pi.sub_apply, Finset.sum_apply, Pi.pow_apply, norm_pow]
  exact series_tail (nome_small _ hz) (hu z) p hp m

lemma series_rat (p : ℕ → ℕ) (hp : ∀ j, j ≤ p j) {u : (ℍ → ℂ)}
    (hu : ∀ z, ‖u z‖ ≤ ‖nome z‖) (P : ℚ[X]) (hP : aeval nome P = u) :
    RationalQ (series p u) := by
  intro m
  refine ⟨∑ j ∈ Finset.range m, P ^ p j, ?_⟩
  simp only [map_sum, map_pow, hP]
  exact series_fast p hp hu m

lemma theta3_series (z : ℍ) : theta3 (nome z) = jacobiTheta z := by
  rw [jacobiTheta_eq_tsum_nat z.im_pos, theta3, nome]
  congr 2
  refine tsum_congr fun j => ?_
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma twisted_nome (z : ℍ) : nome ((1:ℝ) +ᵥ z) = -nome z := by
  rw [nome, nome, coe_vadd, Complex.ofReal_one, mul_add, mul_one,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

lemma theta3_alt (z : ℍ) : theta3 (-nome z) = jacobiTheta (1 + (z : ℂ)) := by
  simpa only [twisted_nome, coe_vadd, Complex.ofReal_one] using theta3_series ((1:ℝ) +ᵥ z)

lemma square_exps (j : ℕ) : j ≤ (j + 1) ^ 2 := by nlinarith

lemma theta3_rat {u : (ℍ → ℂ)} (hu : ∀ z, ‖u z‖ ≤ ‖nome z‖)
    (P : ℚ[X]) (hP : aeval nome P = u) : RationalQ (theta3 ∘ u) := by
  have hr := series_rat _ square_exps hu P hP
  have hh := (rational_const 1).add ((rational_const 2).mul hr)
  norm_num at hh
  exact hh

lemma base_bdd (γ : SL(2, ℤ)) : Bdd (base ∣[(4:ℤ)] γ) := by
  have H := base_orbit (show base ∣[(4:ℤ)] γ ∈ orbit 4 base from ⟨γ,rfl⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H
  rcases H with e|e|e <;> rw [e]
  · have he : base = (theta3 ∘ nome) ^ 8 := by
      ext z : 1
      simp [base, theta3_series]
    rw [he]
    exact ((theta3_rat (fun _ => le_rfl) X (aeval_X _)).pow 8).bdd
  · have he : alt = (theta3 ∘ (-nome)) ^ 8 := by
      ext z : 1
      simp [alt, theta3_alt]
    rw [he]
    exact ((theta3_rat (by simp) (-X) (by simp)).pow 8).bdd
  · have ht : Bdd (tail2 ∘ nome) :=
      (series_rat (fun j => j * (j+1)) (fun j => by nlinarith)
        (fun _ => le_rfl) X (aeval_X _)).bdd
    have he : alt ∣[(4 : ℤ)] ModularGroup.S = (2 : (ℍ → ℂ))^8 * nome^2 * (tail2 ∘ nome)^8 := by
      ext z : 1
      rw [alt_S]
      change (2 * nome z ^ ((1:ℂ)/4) * tail2 (nome z)) ^ 8 = _
      simp only [mul_pow, quarter, Pi.mul_apply, Pi.pow_apply, Function.comp_apply,
        Pi.ofNat_apply]
    rw [he]
    exact ((bpow (const_boundedAtFilter _ (2 : ℂ)) 8).mul (bpow nome_bdd 2)).mul (bpow ht 8)

lemma alt_bdd (γ : SL(2, ℤ)) : Bdd (alt ∣[(4:ℤ)] γ) := by
  rw [← base_T, ← slash_mul]
  exact base_bdd _

lemma stretch_nome (hn : 0 < n) (z : ℍ) : nome (stretch hn z) = nome z ^ n := by
  simp only [nome, stretch, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma stretch_small (hn : 0 < n) (z : ℍ) : ‖(nome ^ n) z‖ ≤ ‖nome z‖ := by
  rw [Pi.pow_apply, norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (nome_le _) hn.ne'

lemma base_good (hn : 0 < n) : Good (base ∘ stretch hn) where
  holo := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z : ℂ => jacobiTheta (n * z) ^ 8)
      (fun z hz => ?_) ?_
    · have hh : 0 < ((n:ℂ) * z).im := by
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast hn) hz
      exact ((differentiableAt_jacobiTheta hh).comp z
        (differentiableAt_const _ |>.mul differentiableAt_id)).pow 8 |>.differentiableWithinAt
    · intro z hz
      simp [base, stretch, ofComplex_apply_of_im_pos hz]
  orbit_fin := stretch_fin hn base_fin
  bdd := stretch_bdd hn base_bdd
  rat := by
    have he : base ∘ stretch hn = (theta3 ∘ (nome ^ n)) ^ 8 := by
      ext z : 1
      simp only [Function.comp_apply, Pi.pow_apply, ← stretch_nome hn, theta3_series, base]
    rw [he]
    exact (theta3_rat (stretch_small hn) (X^n) (aeval_X_pow _)).pow 8

lemma alt_good (hn : 0 < n) : Good (alt ∘ stretch hn) where
  holo := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z : ℂ => jacobiTheta (1 + n * z) ^ 8)
      (fun z hz => ?_) ?_
    · have hh : 0 < ((1:ℂ) + n * z).im := by
        simp only [add_im, one_im, zero_add, mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast hn) hz
      exact ((differentiableAt_jacobiTheta hh).comp z
        (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul
          differentiableAt_id))).pow 8 |>.differentiableWithinAt
    · intro z hz
      simp [alt, stretch, ofComplex_apply_of_im_pos hz]
  orbit_fin := stretch_fin hn alt_fin
  bdd := stretch_bdd hn alt_bdd
  rat := by
    have he : alt ∘ stretch hn = (theta3 ∘ (-(nome ^ n))) ^ 8 := by
      ext z : 1
      simp only [Function.comp_apply, Pi.pow_apply, Pi.neg_apply, ← stretch_nome hn,
        theta3_alt, alt]
    rw [he]
    exact (theta3_rat (fun z => by simpa using stretch_small hn z) (-X^n)
      (by simp)).pow 8

lemma good_lin (hf : Good f) (hg : Good g) (c : ℚ) : Good (f + c • g) where
  holo := by
    rw [Algebra.smul_def]
    exact hf.holo.add ((mdifferentiable_const (c := (c : ℂ))).mul hg.holo)
  orbit_fin := by
    let L := fun p : (ℍ → ℂ) × (ℍ → ℂ) => p.1 + c • p.2
    refine ((hf.orbit_fin.prod hg.orbit_fin).image L).subset ?_
    rintro _ ⟨γ,rfl⟩
    refine ⟨(f ∣[(4:ℤ)] γ, g ∣[(4:ℤ)] γ), ⟨⟨γ,rfl⟩,⟨γ,rfl⟩⟩, ?_⟩
    simp only [L, add_slash, SL_smul_slash]
  bdd := by
    intro γ
    rw [add_slash, SL_smul_slash, Algebra.smul_def]
    exact (hf.bdd γ).add ((bdd_const c).mul (hg.bdd γ))
  rat := by
    rw [Algebra.smul_def]
    exact hf.rat.add ((rational_const c).mul hg.rat)

lemma stretch_one : stretch (show 0 < (1:ℕ) by decide) = id := by
  ext z
  simp [stretch]

lemma good0 : Good base := by
  simpa only [stretch_one, Function.comp_id] using
    base_good (show 0 < (1:ℕ) by decide)

lemma good1 : Good alt := by
  simpa only [stretch_one, Function.comp_id] using
    alt_good (show 0 < (1:ℕ) by decide)

def diff (hn : 0 < n) := base + (-(n : ℚ)^2) • (base ∘ stretch hn)

lemma diff_eval (hn : 0 < n) (z : ℍ) :
    diff hn z = base z - (n:ℂ)^2 * base (stretch hn z) := by
  rw [diff, Pi.add_apply, Pi.smul_apply, Algebra.smul_def, Function.comp_apply]
  simp [sub_eq_add_neg]

lemma base_lim (hn : 0 < n) : Tendsto (base ∘ stretch hn) atImInfty (𝓝 1) := by
  have ht := series_fast _ square_exps (stretch_small hn) 1
  simp only [Finset.sum_range_one, zero_add, one_pow, pow_one] at ht
  have hs : Tendsto (series (fun j => (j+1)^2) (nome ^ n)) atImInfty (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (ht.trans_tendsto nome_lim).add (nome_lim.pow n)
  have he : base ∘ stretch hn =
      fun z => (1 + 2 * (series (fun j => (j+1)^2) (nome ^ n)) z)^8 := by
    ext z : 1
    simp only [base, Function.comp_apply, ← theta3_series, theta3, stretch_nome, series,
      Pi.pow_apply]
  rw [he]
  simpa using (tendsto_const_nhds (x := (1:ℂ)) |>.add (hs.const_mul 2)).pow 8

lemma diff_ne (hn : 0 < n) (h : 1 < n) : diff hn ≠ 0 := by
  have hb : Tendsto base atImInfty (𝓝 1) := by
    simpa only [stretch_one, Function.comp_id] using base_lim (show 0 < (1:ℕ) by decide)
  intro he
  have heq : base = fun z => (n:ℂ)^2 * (base ∘ stretch hn) z := by
    ext z : 1
    exact sub_eq_zero.mp ((diff_eval hn z).symm.trans (congrFun he z))
  have hlim := (base_lim hn).const_mul ((n:ℂ)^2)
  rw [← heq, mul_one] at hlim
  have hbad : (1:ℂ) = (n:ℂ)^2 := tendsto_nhds_unique hb hlim
  have hnat : 1 = n^2 := by exact_mod_cast hbad
  nlinarith

lemma theta3_ne (z : ℍ) (hz : 1 ≤ z.im) : theta3 (-nome z) ≠ 0 := by
  have hq := nome_small z hz
  rw [nome_norm] at hq
  have hp : 0 < (1 + (z : ℂ)).im := by simpa using z.im_pos
  have H := norm_jacobiTheta_sub_one_le hp
  rw [theta3_alt]
  intro he
  simp only [he, zero_sub, norm_neg, norm_one, add_im, one_im, zero_add, coe_im] at H
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at H
  linarith

lemma scaled_algebraic (hn : 0 < n) (z : ℍ) (h4 : (z : ℂ)^4 = (n : ℂ)^2)
    (hz : stretch hn (ModularGroup.S • z) = z) (ha : alt z ≠ 0) :
    IsAlgebraic ℚ (alt (ModularGroup.S • z) / alt z) := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|hne
  · subst n
    rw [stretch_one, id_eq] at hz
    rw [hz, div_self ha]
    exact isAlgebraic_one
  have hd : diff hn (ModularGroup.S • z) = 0 := by
    have he := (slash_action_eq'_iff (4 : ℤ) base ModularGroup.S z).mp (congrFun base_S z)
    norm_num [ModularGroup.S] at he
    change base (ModularGroup.S • z) = (z : ℂ)^4 * base z at he
    rw [diff_eval, hz, he, h4, sub_self]
  have hg : Good (diff hn) := good_lin good0 (base_good hn) _
  have hga : (alt ∘ stretch hn) (ModularGroup.S • z) ≠ 0 := by simpa only [Function.comp_apply, hz] using ha
  simpa only [Function.comp_apply, hz] using
    specialize good1 (alt_good hn) hg (diff_ne hn hne) hd hga

lemma result (hn : 0 < n) (z : ℍ) (h1 : 1 ≤ z.im) (h2 : (z:ℂ)^2 = -(n:ℂ)) :
    theta3 (-nome z) ≠ 0 ∧ IsAlgebraic ℚ (theta2 (-nome z) / theta3 (-nome z)) := by
  have h3 := theta3_ne z h1
  refine ⟨h3, IsAlgebraic.of_pow (show 0 < 8 by decide) ?_⟩
  have h4 : (z : ℂ)^4 = (n : ℂ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, h2, neg_sq]
  have hz : stretch hn (ModularGroup.S • z) = z := by
    apply UpperHalfPlane.coe_injective
    rw [modular_S_smul]
    change (n : ℂ) * (-(z:ℂ))⁻¹ = (z:ℂ)
    rw [← div_eq_mul_inv, div_eq_iff (neg_ne_zero.mpr z.ne_zero)]
    rw [mul_neg, ← sq, h2, neg_neg]
  have ha : alt z ≠ 0 := by
    rw [alt, ← theta3_alt]
    exact pow_ne_zero _ h3
  have halg := scaled_algebraic hn z h4 hz ha
  have hS := alt_S z
  rw [SL_slash_apply, ModularGroup.denom_S, zpow_neg, zpow_ofNat, h4] at hS
  rw [div_pow, theta2_neg, ← hS, theta3_alt, mul_div_right_comm]
  exact halg.mul ((isAlgebraic_natCast (R := ℚ) (A := ℂ) n).pow 2).inv

end SingularTheta

open SingularTheta in
theorem OMA.solution : type_of% @OMA.S_mo_186183.main := by
  intro n hn
  let y := Real.sqrt (n : ℝ)
  have hy : 1 ≤ y := by
    exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using
      (show (1:ℝ) ≤ (n : ℝ) by exact_mod_cast hn))
  let z : ℍ := ⟨y * Complex.I, by simpa using (zero_lt_one.trans_le hy)⟩
  have h1 : 1 ≤ z.im := by
    change 1 ≤ ((y:ℂ) * Complex.I).im
    simpa using hy
  have h2 : (z : ℂ)^2 = -(n:ℂ) := by
    change ((y:ℂ) * Complex.I)^2 = _
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have hq : nome z = (Real.exp (-Real.pi * Real.sqrt (n : ℝ)) : ℂ) := by
    rw [nome, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    change cexp ((π:ℂ) * Complex.I * ((y:ℂ) * Complex.I)) = cexp (-π * (y:ℂ))
    congr 1
    linear_combination ((π:ℂ) * y) * Complex.I_sq
  simpa only [hq, Complex.ofReal_neg] using SingularTheta.result hn z h1 h2

