import OMAStatements.S_mo_403982
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.DFinsupp.BigOperators

namespace OMA.S_mo_403982.Sol

open IsLocalRing

section Local

variable (R : Type) [CommRing R] [IsLocalRing R]
  (M : Type) [AddCommGroup M] [Module R M]

private lemma inclusion : socle R M ≤ localCohomZero R M := by
  intro x hx
  exact ⟨1, by rw [pow_one]; exact hx⟩

private lemma res_one (r : R) : residue R r = r • (1 : ResidueField R) := by
  rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq]

private lemma ev_inj : Function.Injective (evalMap R M) := by
  intro f g h
  change f 1 = g 1 at h
  apply LinearMap.ext
  intro y
  obtain ⟨r, rfl⟩ := residue_surjective y
  rw [res_one, map_smul, map_smul, h]

private lemma ev_range : LinearMap.range (evalMap R M) = socle R M := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩ r hr
    change r • f 1 = 0
    rw [← map_smul, ← res_one, (residue_eq_zero_iff r).mpr hr, map_zero]
  · intro hx
    let φ : R →ₗ[R] M :=
      { toFun := fun r => r • x
        map_add' := fun r s => add_smul r s x
        map_smul' := fun r s => mul_smul r s x }
    refine ⟨Submodule.liftQ (maximalIdeal R) φ (fun r hr => hx r hr), ?_⟩
    change (1 : R) • x = x
    exact one_smul R x

private lemma eval_end :
    Nonempty ((ResidueField R →ₗ[R] ResidueField R) ≃+* ResidueField R) ∧
    Function.Bijective (evalMap R (ResidueField R)) := by
  let m := LinearMap.mul R (ResidueField R)
  have hm (y : ResidueField R) : evalMap R (ResidueField R) (m y) = y := mul_one y
  have hb : Function.Bijective (evalMap R (ResidueField R)) :=
    ⟨ev_inj R _, fun y => ⟨m y, hm y⟩⟩
  let e : (ResidueField R →ₗ[R] ResidueField R) →+* ResidueField R :=
    { toFun := evalMap R (ResidueField R)
      map_one' := rfl
      map_mul' := fun f g => by
        have hf : m (f 1) = f := hb.1 (hm (f 1))
        change f (g 1) = f 1 * g 1
        exact congrArg (fun u : ResidueField R →ₗ[R] ResidueField R => u (g 1)) hf.symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨⟨RingEquiv.ofBijective e hb⟩, hb⟩

end Local

section Koszul

variable {d : ℕ}

private lemma signs_lt {J : Finset (Fin d)} {i j : Fin d}
    (hi : i ∈ J) (h : i < j) :
    koszulSign i J * koszulSign j (J.erase i) +
      koszulSign j J * koszulSign i (J.erase j) = 0 := by
  have hc : (J.filter (· < j)).card =
      ((J.erase i).filter (· < j)).card + 1 := by
    rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, h⟩)]
  have he : (J.erase j).filter (· < i) = J.filter (· < i) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [not_lt_of_ge h.le]
  simp only [koszulSign, hc, he, pow_succ]
  ring

private lemma signs {J : Finset (Fin d)} {i j : Fin d}
    (hi : i ∈ J) (hj : j ∈ J.erase i) :
    koszulSign i J * koszulSign j (J.erase i) +
      koszulSign j J * koszulSign i (J.erase j) = 0 := by
  obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
  rcases hne.lt_or_gt with h | h
  · rw [add_comm]
    exact signs_lt hj' h
  · exact signs_lt hi h

private def swapPair (J : Finset (Fin d))
    (a : (i : ↥J) × ↥(J.erase i.val)) : (i : ↥J) × ↥(J.erase i.val) :=
  ⟨⟨a.2.val, (Finset.mem_erase.mp a.2.property).2⟩,
    ⟨a.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp a.2.property).1.symm, a.1.property⟩⟩⟩

private lemma cancel_pairs {M : Type} [AddCommGroup M] (J : Finset (Fin d))
    (f : ∀ i : ↥J, ↥(J.erase i.val) → M)
    (h : ∀ i j, f i j + f (swapPair J ⟨i, j⟩).1 (swapPair J ⟨i, j⟩).2 = 0) :
    (∑ i ∈ J.attach, ∑ j ∈ (J.erase i.val).attach, f i j) = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_ninvolution (swapPair J) (fun a => h a.1 a.2) ?_ ?_ (fun _ => rfl)
  · intro a _ ha
    exact (Finset.mem_erase.mp a.2.property).1
      (congrArg (fun b => b.1.val) ha)
  · intro a
    exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩

variable {R : Type} [CommRing R] (x : Fin d → R) (M : Type) [AddCommGroup M] [Module R M]

private lemma codiff_apply (p : ℕ) (f : KoszulCochain d M p)
    (I : { J : Finset (Fin d) // J.card = p + 1 }) :
    koszulCodiff x M p f I =
      ∑ i ∈ I.val.attach, koszulSign i.val I.val • (x i.val •
        f ⟨I.val.erase i.val, by rw [Finset.card_erase_of_mem i.property, I.property]; rfl⟩) :=
  rfl

private lemma square_zero (p : ℕ) (f : KoszulCochain d M p) :
    koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0 := by
  funext I
  simp only [codiff_apply, Finset.smul_sum]
  apply cancel_pairs I.val
  intro i j
  dsimp only [swapPair]
  rw [smul_comm (x i.val) (koszulSign j.val _),
      smul_comm (x j.val) (koszulSign i.val _),
      smul_comm (x j.val) (x i.val)]
  have her : (I.val.erase i.val).erase j.val = (I.val.erase j.val).erase i.val := by
    ext a
    simp only [Finset.mem_erase, and_left_comm]
  have he : ∀ (h₁ : ((I.val.erase i.val).erase j.val).card = p)
      (h₂ : ((I.val.erase j.val).erase i.val).card = p),
      f ⟨_, h₁⟩ = f ⟨_, h₂⟩ := by
    intro h₁ h₂
    apply congrArg f
    apply Subtype.ext
    exact her
  rw [he _ (by rw [← her, Finset.card_erase_of_mem j.property,
    Finset.card_erase_of_mem i.property, I.property]; rfl),
    ← mul_smul (koszulSign i.val _), ← mul_smul (koszulSign j.val _),
    ← add_smul, signs i.property j.property, zero_smul]

private lemma vanish [IsLocalRing R] (hx : ∀ i, x i ∈ maximalIdeal R)
    (p : ℕ) (f : KoszulCochain d (ResidueField R) p) :
    koszulCodiff x (ResidueField R) p f = 0 := by
  funext I
  rw [codiff_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Algebra.smul_def (x i.val), ResidueField.algebraMap_eq,
    (residue_eq_zero_iff _).mpr (hx i.val), zero_mul, smul_zero]

private lemma dim (K : Type) [Field K] (d p : ℕ) :
    Module.finrank K (KoszulCochain d K p) = d.choose p := by
  change Module.finrank K ({ I : Finset (Fin d) // I.card = p } → K) = d.choose p
  rw [Module.finrank_pi, Fintype.card_finset_len, Fintype.card_fin]

private lemma singleton_value (f : KoszulCochain d M 0) (i : Fin d) :
    koszulCodiff x M 0 f ⟨{i}, Finset.card_singleton i⟩ =
      x i • f ⟨∅, Finset.card_empty⟩ := by
  have hc : ∀ J, f J = f ⟨∅, Finset.card_empty⟩ :=
    fun J => congrArg f (Subtype.ext (Finset.card_eq_zero.mp J.property))
  rw [codiff_apply]
  simp only [hc]
  rw [Finset.sum_attach ({i} : Finset (Fin d)) (fun j =>
    koszulSign j {i} • (x j • f ⟨∅, Finset.card_empty⟩))]
  have hempty : ({i} : Finset (Fin d)).filter (· < i) = ∅ := by
    ext a
    simp +contextual
  simp [koszulSign, hempty]

private lemma ker_zero [IsLocalRing R] (hx : maximalIdeal R = Ideal.span (Set.range x)) :
    LinearMap.ker (koszulCodiff x M 0) =
      Submodule.comap (LinearMap.proj (R := R)
        (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
        ⟨∅, Finset.card_empty⟩) (socle R M) := by
  ext f
  change koszulCodiff x M 0 f = 0 ↔
    ∀ r ∈ maximalIdeal R, r • f ⟨∅, Finset.card_empty⟩ = 0
  rw [hx]
  constructor
  · intro hf r hr
    refine Submodule.span_induction (p := fun a _ => a • f ⟨∅, Finset.card_empty⟩ = 0)
      ?_ (zero_smul _ _) (fun a b _ _ ha hb => by rw [add_smul, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_eq_mul, mul_smul, ha, smul_zero]) hr
    rintro _ ⟨i, rfl⟩
    rw [← singleton_value, hf]
    rfl
  · intro hf
    funext I
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.property
    have hI : I = ⟨{i}, Finset.card_singleton i⟩ := Subtype.ext hi
    rw [hI, singleton_value]
    exact hf _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma commute (A : Type) [Fintype A] [DecidableEq A] (R ι : Type)
    [CommRing R] [DecidableEq ι] (N : ι → Type)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Nonempty ((Π₀ i : ι, A → N i) ≃ₗ[R] (A → Π₀ i : ι, N i)) := by
  refine ⟨{
    toFun := fun g a => g.mapRange (fun _ f => f a) (fun _ => rfl)
    invFun := fun h => ∑ a : A, (h a).mapRange (fun _ m => Pi.single a m)
      (fun _ => Pi.single_zero a)
    map_add' := fun _ _ => by funext a; ext i; rfl
    map_smul' := fun _ _ => by funext a; ext i; rfl
    left_inv := fun g => by
      ext i a
      simp [DFinsupp.finsetSum_apply, DFinsupp.mapRange_apply, Finset.sum_apply, Pi.single_apply]
    right_inv := fun h => by
      funext a
      ext i
      simp [DFinsupp.finsetSum_apply, DFinsupp.mapRange_apply, Finset.sum_apply, Pi.single_apply]
  }⟩

end Koszul

section Dual

variable {k : Type} [Field k]

private def eps (k : Type) [Field k] : DualNum k := ⟨0, 1⟩

private lemma eps_mul (a : DualNum k) : eps k * a = ⟨0, a.re⟩ := by
  change DualNum.mk (0 * a.re) (0 * a.im + 1 * a.re) = _
  simp

private lemma eps_sq (k : Type) [Field k] : eps k ^ 2 = 0 := by
  rw [sq, eps_mul]
  rfl

private lemma res_re (a : DualNum k) : residue (DualNum k) a =
    algebraMap k (ResidueField (DualNum k)) a.re := by
  change residue (DualNum k) a = residue (DualNum k) ⟨a.re, 0⟩
  rw [← sub_eq_zero, ← map_sub]
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← map_pow]
  have h : a - (⟨a.re, 0⟩ : DualNum k) = eps k * ⟨a.im, 0⟩ := by
    rw [eps_mul]
    change DualNum.mk (a.re - a.re) (a.im - 0) = DualNum.mk 0 a.im
    simp
  rw [h, mul_pow, eps_sq, zero_mul, map_zero]

private lemma mem_max (a : DualNum k) :
    a ∈ maximalIdeal (DualNum k) ↔ a.re = 0 := by
  rw [← residue_eq_zero_iff, res_re, map_eq_zero_iff _ (algebraMap k _).injective]

private lemma mem_eps (a : DualNum k) : a ∈ Ideal.span {eps k} ↔ a.re = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    rw [eps_mul]
  · intro h
    refine ⟨⟨a.im, 0⟩, ?_⟩
    rw [eps_mul]
    exact congrArg₂ DualNum.mk h rfl

private lemma dual_max (k : Type) [Field k] :
    maximalIdeal (DualNum k) = Ideal.span {eps k} := by
  ext a
  rw [mem_max, mem_eps]

private lemma dual_soc (k : Type) [Field k] :
    socle (DualNum k) (DualNum k) = Ideal.span {eps k} := by
  ext a
  rw [mem_eps]
  constructor
  · intro ha
    have hz : eps k * a = 0 := ha _ ((mem_max (eps k)).mpr rfl)
    rw [eps_mul] at hz
    exact congrArg DualNum.im hz
  · intro ha r hr
    have hr' := (mem_max r).mp hr
    change DualNum.mk (r.re * a.re) (r.re * a.im + r.im * a.re) = DualNum.mk 0 0
    simp [hr', ha]

private lemma dual_dim (k : Type) [Field k] : Module.finrank k (DualNum k) = 2 := by
  let e : DualNum k ≃ₗ[k] (k × k) :=
    { toFun := fun a => (a.re, a.im)
      invFun := fun p => ⟨p.1, p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma dual_end (k : Type) [Field k] :
    Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 := by
  rw [(LinearMap.ringLmapEquivSelf (DualNum k) k (DualNum k)).finrank_eq, dual_dim]

private lemma dual_res (k : Type) [Field k] :
    Module.finrank k (ResidueField (DualNum k)) = 1 := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap k _).injective, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := residue_surjective y
  exact ⟨a.re, (res_re a).symm⟩

private lemma dual_range (a : DualNum k) :
    (∃ f : ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
      evalMap (DualNum k) (DualNum k) f = a) ↔ a.re = 0 := by
  change a ∈ LinearMap.range (evalMap (DualNum k) (DualNum k)) ↔ _
  rw [ev_range, dual_soc, mem_eps]

private lemma dual_hom (k : Type) [Field k] :
    Module.finrank k (ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 := by
  let L : (ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) →ₗ[k] k :=
    { toFun := fun f => (f 1).im
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro f g h
      apply ev_inj (DualNum k) (DualNum k)
      have hf : (f 1).re = 0 := (dual_range (f 1)).mp ⟨f, rfl⟩
      have hg : (g 1).re = 0 := (dual_range (g 1)).mp ⟨g, rfl⟩
      exact congrArg₂ DualNum.mk (hf.trans hg.symm) h
    · intro c
      obtain ⟨f, hf⟩ := (dual_range (⟨0, c⟩ : DualNum k)).mpr rfl
      exact ⟨f, congrArg DualNum.im hf⟩
  rw [(LinearEquiv.ofBijective L hb).finrank_eq, Module.finrank_self]

private lemma dual_exact (k : Type) [Field k] :
    LinearMap.ker (LinearMap.mul (DualNum k) (DualNum k) (eps k)) =
    LinearMap.range (LinearMap.mul (DualNum k) (DualNum k) (eps k)) := by
  ext a
  change eps k * a = 0 ↔ ∃ b, eps k * b = a
  rw [eps_mul]
  constructor
  · intro h
    have hr : a.re = 0 := congrArg DualNum.im h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((mem_eps a).mpr hr)
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    rw [eps_mul]
    rfl

end Dual

end OMA.S_mo_403982.Sol

open OMA.S_mo_403982 OMA.S_mo_403982.Sol IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_403982.main := by
  refine ⟨?_, eval_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ M _ _
    have h := inclusion R M
    have e := ev_range R M
    refine ⟨h, ev_inj R M, e, ?_, ?_⟩
    · intro f
      apply h
      rw [← e]
      exact ⟨f, rfl⟩
    · change localCohomZero R M ≤ LinearMap.range (evalMap R M) ↔ _
      rw [e]
      exact ⟨fun hl => le_antisymm hl h, fun he => he.le⟩
  · intro d R _ _ x M _ _ p f
    exact square_zero x M p f
  · intro d R _ _ x hx
    refine ⟨vanish x hx, dim (ResidueField R) d, ?_⟩
    simp_rw [dim]
    exact Nat.sum_range_choose d
  · intro d R _ _ x M _ _ hx
    exact ker_zero x M hx
  · intro d p R ι _ _ M _ _
    exact commute { I : Finset (Fin d) // I.card = p } R ι M
  · intro R _ _ h M _ _
    have hs : socle R M = ⊤ := by
      apply top_unique
      intro a _ r hr
      rw [h, Ideal.mem_bot] at hr
      rw [hr, zero_smul]
    refine ⟨top_unique (hs.symm.le.trans (inclusion R M)), ev_inj R M, ?_⟩
    rw [← LinearMap.range_eq_top, ev_range, hs]
  · intro R _ _ _ h
    have hs : (1 : R) ∈ socle R R := by
      rw [← ev_range]
      exact h 1
    apply bot_unique
    intro r hr
    have hz : r • (1 : R) = 0 := hs r hr
    rw [smul_eq_mul, mul_one] at hz
    exact hz
  · intro k _
    refine ⟨eps_sq k, dual_max k, ?_, dual_soc k, dual_dim k, dual_end k,
      dual_hom k, ?_, fun _ => dual_exact k, dual_res k⟩
    · apply top_unique
      intro a _
      refine ⟨2, fun r hr => ?_⟩
      rw [dual_max, Ideal.span_singleton_pow, eps_sq, Ideal.span_singleton_zero,
        Ideal.mem_bot] at hr
      rw [hr, zero_smul]
    · intro h
      exact one_ne_zero (α := k) ((dual_range _).mp (h 1))
