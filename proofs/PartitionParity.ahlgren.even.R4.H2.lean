import OMAReductions.R_PartitionParity_ahlgren_even_R4

/-!
For a positive modulus d, take a power of two A greater than 9d. The eta quotient
η(3dz)^(8A) / η(3z)^8 is a cusp form on Γ₀(9d). Modulo two, its coefficient at
24n + dA - 1 is the convolution of the partition series with the Euler series dilated
by dA, evaluated at n.

At a prime away from the level, the Hecke recurrence on the finite set of reductions
of integral cusp forms gives a whole progression on which these coefficients vanish.
The bounded-gap counting theorem in the parent reduction gives the desired lower bound.

Sources from the merged main branch, under Apache-2.0:
* Counting and restriction of moduli from PartitionParity.ahlgren.even.R4.
* Cusp order under the norm from WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.
* Hecke representatives and Fourier sums from RamanujanTau.lehmer_ramanujan_tau.R1.H1 by @yhay81.
* Eta transformation and holomorphy arguments adapted from
  CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H1.
* The analytic partition generating function from Erdos1106.erdos_1106.parts.i and its
  formal inverse identity from PartitionParity.kolberg by @LordMike.
-/

open PowerSeries OMA.R_PartitionParity_ahlgren_even_R4
open Filter Asymptotics

private noncomputable def conv (d : ℕ) (hd : 0 < d) (n : ℕ) : ZMod 2 :=
  coeff n (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
    (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)))

private def lb (d r : ℕ) : Prop :=
  (fun X : ℝ => Real.sqrt X) =O[atTop]
    (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))

private lemma affineResidue {d m : ℕ} (hm : 0 < m) (hc : d.Coprime m) (b a : ℕ) :
    ∃ s : ℕ, d * s + b ≡ a [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := (d : ZMod m)⁻¹ * (a - (b : ZMod m))
  refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, show x = _ from rfl, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hc]
  simp

private lemma periodicCover {d m a : ℕ} (hd : 0 < d) (hm : 0 < m) (hc : d.Coprime m)
    (hz : ∀ n, n ≡ a [MOD m] → conv d hd n = 0) (r : ℕ) : lb d r := by
  apply (show lb d (r % d) → lb d r by simp [lb, Nat.ModEq])
  apply boundedGapReal d (r % d) m hd (Nat.mod_lt _ hd) hm
  intro B
  let b := d * B + r % d
  obtain ⟨s, hs⟩ := affineResidue hm hc b a
  refine ⟨s % m, Nat.mod_lt _ hm, hz _ ?_⟩
  rw [show d * (B + s % m) + r % d = d * (s % m) + b by dsimp [b]; ring]
  exact (((Nat.mod_modEq s m).mul_left d).add_right b).trans hs

private lemma primeLayer {ι : Type} [Fintype ι] (p : ℕ) (hp : 0 < p)
    (a : ι → ℕ → ZMod 2) (T : ι → ι)
    (hT : ∀ i n, a (T i) n = a i (p*n) + if p ∣ n then a i (n/p) else 0) :
    ∃ k : ℕ, ∀ i u, ¬p ∣ u → a i (p^k*u) = 0 := by
  classical
  let V := ι → ZMod 2
  let F : V × V → V × V := fun w => (fun i => w.1 (T i) - w.2 i, w.1)
  have hi : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h := congrArg Prod.snd he
    change a = c at h
    subst c
    congr 1
    funext i
    have h' := congrFun (congrArg Prod.fst he) i
    exact sub_right_inj.mp h'
  let L := (Fintype.card (V × V)).factorial
  have hper : F^[L] = id := Function.injective_iff_iterate_factorial_card_eq_id.mp hi
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos _).ne'
  change L = k.succ at hk
  refine ⟨k, fun i u hu => ?_⟩
  let w : V × V := (fun j => a j u, fun _ => 0)
  have orbit (j : ℕ) : (F^[j] w).1 = (fun i => a i (p^j * u)) ∧
      (F^[j] w).2 = (fun i => if j = 0 then 0 else a i (p^(j-1)*u)) := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · change (fun i => (F^[j] w).1 (T i) - (F^[j] w).2 i) = _
        rw [ih.1, ih.2]
        funext i
        cases j with
        | zero => simp [hT, hu]
        | succ j =>
          simp [hT, hp.ne', pow_succ', mul_assoc]
      · change (F^[j] w).1 = _
        simpa using ih.1
  have he := (orbit k.succ).2
  rw [← hk, hper, hk] at he
  simpa [w] using (congrFun he i).symm

private lemma layerFactor {p k N : ℕ} (hp : 1 < p)
    (h : N ≡ p^k [MOD p^k * p]) : ∃ u, ¬p ∣ u ∧ N = p^k*u := by
  obtain ⟨u, hu⟩ := (h.dvd_iff (dvd_mul_right _ _)).2 (dvd_refl _)
  use u
  refine ⟨?_, hu⟩
  rw [hu] at h
  have h1 : u ≡ 1 [MOD p] := Nat.ModEq.mul_left_cancel' (pow_ne_zero _ (by omega))
    (by simpa using h : p^k*u ≡ p^k*1 [MOD p^k*p])
  exact fun hpu => (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((h1.dvd_iff (dvd_refl _)).1 hpu)

private lemma fromFamily {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hcop : d.Coprime p)
    (h24 : Nat.Coprime 24 p) {ι : Type} [Fintype ι] (a : ι → ℕ → ZMod 2) (T : ι → ι)
    (hT : ∀ i n, a (T i) n = a i (p*n) + if p ∣ n then a i (n/p) else 0)
    (i : ι) (c : ℕ) (ha : ∀ n, a i (24*n+c) = conv d hd n) (r : ℕ) : lb d r := by
  obtain ⟨k, hk⟩ := primeLayer p hp.pos a T hT
  let m := p^k*p
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hp.pos
  obtain ⟨b, hb⟩ := affineResidue hm ((h24.pow_right k).mul_right h24) c (p^k)
  refine periodicCover hd hm ((hcop.pow_right k).mul_right hcop) (a := b) ?_ r
  intro n hn
  have hn' : 24*n+c ≡ p^k [MOD m] := (((hn.mul_left 24).add_right c).trans hb)
  obtain ⟨u, hu, eq⟩ := layerFactor hp.one_lt hn'
  rw [← ha, eq]
  exact hk i u hu

private def modTwoMap (M : Submodule ℤ (ℕ → ℤ)) : M →ₗ[ℤ] (ℕ → ZMod 2) where
  toFun v n := (v.1 n : ZMod 2)
  map_add' x y := by ext n; simp
  map_smul' z x := by ext n; simp

private lemma fromLattice {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hcop : d.Coprime p)
    (h24 : Nat.Coprime 24 p) (M : Submodule ℤ (ℕ → ℤ)) {J : ℕ}
    (embed : M →ₗ[ℤ] (Fin J → ℤ)) (hinj : Function.Injective embed)
    (K : ℕ) (hodd : Odd K)
    (hT : ∀ u ∈ M, (fun n => u (p*n) + if p ∣ n then (K:ℤ) * u (n/p) else 0) ∈ M)
    (v : M) (c : ℕ) (ha : ∀ n, (v.1 (24*n+c) : ZMod 2) = conv d hd n) (r : ℕ) : lb d r := by
  classical
  let : IsNoetherian ℤ M := isNoetherian_of_injective embed hinj
  let g := modTwoMap M
  let H := LinearMap.range g
  let : Module.Finite ℤ H := Module.Finite.of_surjective g.rangeRestrict (by rintro ⟨z,u,rfl⟩; exact ⟨u,rfl⟩)
  let : Finite H := Module.finite_of_fg_torsion H (by
    intro x
    refine ⟨⟨2, mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)⟩, ?_⟩
    apply Subtype.ext
    ext n
    change (2:ℤ) • (x.1 n) = 0
    simp [zsmul_eq_mul, show (2 : ZMod 2) = 0 by decide])
  let : Fintype H := Fintype.ofFinite H
  let T (x : H) : H :=
    ⟨(fun n => x.1 (p*n) + if p ∣ n then x.1 (n/p) else 0), by
      rcases x with ⟨x, u, rfl⟩
      refine ⟨⟨_, hT u.1 u.2⟩, ?_⟩
      ext n
      change ((u.1 (p*n) + (if p ∣ n then (K:ℤ) * u.1 (n/p) else 0) : ℤ) : ZMod 2) = _
      by_cases h : p ∣ n <;> simp [g, modTwoMap, h, hodd.natCast_zmod_two]⟩
  exact fromFamily hd hp hcop h24 (fun i : H => i.1) T (fun _ _ => rfl)
    (g.rangeRestrict v) c ha r

section CuspBounds
open Filter Asymptotics Complex UpperHalfPlane Finset Set
open scoped MatrixGroups ModularForm Topology

private theorem qExpansion_order {h : ℝ} (f : ℍ → ℂ) (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    (qExpansion h f).order = analyticOrderAt (cuspFunction h f) 0 := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  constructor
  · intro hn i hi
    have hz := PowerSeries.coeff_of_lt_order (φ := qExpansion h f) i ((by exact_mod_cast hi : (i : ℕ∞) < n).trans_le hn)
    simpa [qExpansion_coeff, Nat.factorial_ne_zero] using hz
  · intro hzero
    apply PowerSeries.nat_le_order
    intro i hi
    simp [qExpansion_coeff, hzero i hi]

/-- Every translated cusp form vanishes at infinity. If the index exceeds one,
at least one translated factor remains after factoring out the identity coset. -/
private theorem norm_div_tendsto_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (hidx : 1 < Γ.relIndex 𝒮ℒ) :
    Tendsto (fun z : ℍ => ModularForm.norm 𝒮ℒ f z / f z) atImInfty (𝓝 0) := by
  classical
  let Q := 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ
  let _ := Fintype.ofFinite Q
  let e : Q := ⟦(1:𝒮ℒ)⟧
  let u (i : Q) := SlashInvariantForm.quotientFunc f i
  have hu (i : Q) : Tendsto (u i) atImInfty (𝓝 0) := by
    induction i using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ,hγ⟩ := r.property
      change IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] r.val⁻¹)
      rw [← hγ, ← map_inv]
      simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using CuspFormClass.zero_at_infty_slash f γ⁻¹
  let S := (univ : Finset Q).erase e
  have hsize : 1 < Fintype.card Q := by rwa [← Nat.card_eq_fintype_card]
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (mem_univ e), card_univ]
    omega
  have hp : Tendsto (fun z => ∏ i ∈ S, u i z) atImInfty (𝓝 0) := by
    obtain ⟨j, hj⟩ := hne
    have hzero : (∏ _ ∈ S, (0:ℂ)) = 0 := Finset.prod_eq_zero hj rfl
    simpa only [hzero] using (tendsto_finsetProd S (fun i _ => hu i))
  apply squeeze_zero_norm' (a := fun z => ‖∏ i ∈ S, u i z‖) _ (by simpa only [norm_zero] using hp.norm)
  filter_upwards with z
  have hs : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = (f : ℍ → ℂ) * ∏ i ∈ S, u i := by
    rw [ModularForm.coe_norm]
    change (∏ i : Q, u i) = _
    rw [← Finset.mul_prod_erase univ u (mem_univ e)]
    congr 1
    simp [u, e]
  have hv := congrFun hs z
  simp only [Pi.mul_apply, Finset.prod_apply] at hv
  rw [hv]
  by_cases hz : f z = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact norm_nonneg _
  · simp [hz]

private theorem cusp_order_strict {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (hidx : 1 < Γ.relIndex 𝒮ℒ) (hp : (1:ℝ) ∈ Γ.strictPeriods)
    (hf : (qExpansion 1 f).order ≠ ⊤) :
    (qExpansion 1 f).order < (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
  let G := ModularForm.norm 𝒮ℒ f
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f one_pos hp
  have hG := ModularFormClass.analyticAt_cuspFunction_zero G one_pos one_mem_strictPeriods_SL
  have ht := tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto (by norm_num : (0:ℝ) < 1))
  have hr : Tendsto (cuspFunction 1 G / cuspFunction 1 f) (𝓝[≠] 0) (𝓝 0) := by
    apply ((norm_div_tendsto_zero f hidx).comp ht).congr'
    filter_upwards [self_mem_nhdsWithin (s := ({0}:Set ℂ)ᶜ)] with z hz
    have hne : z ≠ 0 := hz
    simp only [Pi.div_apply, cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hne, Function.comp_apply]
    rfl
  have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hG.meromorphicAt.div ha.meromorphicAt)).mp hr
  rw [meromorphicOrderAt_div hG.meromorphicAt ha.meromorphicAt, ha.meromorphicOrderAt_eq,
    hG.meromorphicOrderAt_eq] at hpos
  rw [qExpansion_order _ ha] at hf ⊢
  change analyticOrderAt (cuspFunction 1 f) 0 < (qExpansion 1 G).order
  rw [qExpansion_order _ hG]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hf
  cases h : analyticOrderAt (cuspFunction 1 G) 0 with
  | top => exact lt_top_iff_ne_top.mpr hf
  | coe n =>
    rw [← hm, h] at hpos
    rw [← hm]
    have hi : (0:ℤ) < (n:ℤ) - m := WithTop.coe_lt_coe.mp hpos
    exact_mod_cast (show m < n by omega)



private lemma periodOne (N : ℕ) : (1:ℝ) ∈
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples _

private abbrev gammaGroup (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := CongruenceSubgroup.Gamma0 N

private noncomputable def truncLen (N : ℕ) (k : ℤ) : ℕ :=
  (k * ((gammaGroup N).relIndex 𝒮ℒ : ℤ)).toNat / 12 + 1

private lemma determinesCusp {N : ℕ} [NeZero N] {k : ℤ} (hidx : 1 < (gammaGroup N).relIndex 𝒮ℒ)
    (f : CuspForm (gammaGroup N) k)
    (hc : ∀ n < truncLen N k, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  let G := ModularForm.norm 𝒮ℒ f
  suffices hG : G = 0 from DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hG)
  by_cases hf : (qExpansion 1 f).order = ⊤
  · apply (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mpr
    have hz := (ModularForm.qExpansion_eq_zero_iff one_pos (periodOne N)
      (CuspForm.toModularFormₗ f)).mp (PowerSeries.order_eq_top.mp hf)
    exact congrArg (fun A : ModularForm (gammaGroup N) k => (A : ℍ → ℂ)) hz
  apply ModularForm.sturm_bound_levelOne
  have hv : (truncLen N k : ℕ∞) ≤ (qExpansion 1 f).order := PowerSeries.nat_le_order _ _ hc
  have ht := hv.trans_lt (cusp_order_strict f hidx (periodOne N) hf)
  exact lt_trans (by exact_mod_cast Nat.lt_succ_self _) ht

private def cuspLattice (N : ℕ) [NeZero N] (k : ℤ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {a | ∃ f : CuspForm (gammaGroup N) k, ∀ n, (a n : ℂ) = (qExpansion 1 f).coeff n}
  zero_mem' := ⟨0, by simp [qExpansion_zero]⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g, fun n => ?_⟩
    change ((a n + b n : ℤ) : ℂ) = (qExpansion 1 (⇑f + ⇑g)).coeff n
    rw [ModularForm.qExpansion_add one_pos (periodOne N) f g, map_add, Int.cast_add, hf, hg]
  smul_mem' := by
    rintro c a ⟨f,hf⟩
    refine ⟨(c:ℂ) • f, fun n => ?_⟩
    change ((c * a n : ℤ) : ℂ) = (qExpansion 1 ((c:ℂ) • ⇑f)).coeff n
    rw [ModularForm.qExpansion_smul one_pos (periodOne N) (c:ℂ) f, PowerSeries.coeff_smul, smul_eq_mul, Int.cast_mul, hf]

private def truncation (N : ℕ) [NeZero N] (k : ℤ) :
    cuspLattice N k →ₗ[ℤ] (Fin (truncLen N k) → ℤ) where
  toFun a j := a.1 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma truncation_injective {N : ℕ} [NeZero N] {k : ℤ}
    (hidx : 1 < (gammaGroup N).relIndex 𝒮ℒ) : Function.Injective (truncation N k) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro a ha
  obtain ⟨f, hf⟩ := a.2
  have he := determinesCusp hidx f (fun n hn => by
    rw [← hf, show a.1 n = 0 from congrFun (LinearMap.mem_ker.mp ha) ⟨n, hn⟩]
    simp)
  apply Subtype.ext
  funext n
  apply Int.cast_injective (α := ℂ)
  simpa [he, qExpansion_zero] using hf n

end CuspBounds

section Hecke
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Filter Complex Function.Periodic
open PowerSeries PowerSeries.WithPiTopology
open scoped Topology Manifold
private def heckeSet (m : ℕ) : Finset (ℕ × ℕ) :=
  m.divisors.biUnion fun a => (Finset.range (m / a)).image fun b => (a, b)

private lemma mem_heckeSet {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} :
    p ∈ heckeSet m ↔ p.1 ∣ m ∧ p.2 < m / p.1 := by
  simp only [heckeSet, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨ha, _⟩, b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ⟨ha, hm.ne'⟩, p.2, hb, rfl⟩

private lemma heckeSet_pos {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    0 < p.1 ∧ 0 < m / p.1 ∧ p.1 * (m / p.1) = m ∧ p.2 < m / p.1 := by
  rw [mem_heckeSet hm] at hp
  have ha : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1 hm
  have hmul : p.1 * (m / p.1) = m := Nat.mul_div_cancel' hp.1
  have hd : 0 < m / p.1 := by
    by_contra h0
    have hzero : m / p.1 = 0 := by omega
    rw [hzero, mul_zero] at hmul
    omega
  exact ⟨ha, hd, hmul, hp.2⟩

private lemma sum_heckeSet {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ × ℕ → α) :
    ∑ p ∈ heckeSet m, f p = ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a), f (a, b) := by
  unfold heckeSet
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image]
    intro b₁ _ b₂ _ h
    exact (Prod.mk.inj h).2
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

private noncomputable def upperGL (a d b : ℕ) : GL (Fin 2) ℝ :=
  if h : 0 < a ∧ 0 < d then
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(a : ℝ), (b : ℝ)], ![0, (d : ℝ)]]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![(a : ℝ)⁻¹, -((b : ℝ) / ((a : ℝ) * (d : ℝ)))], ![0, (d : ℝ)⁻¹]]
    { val := A
      inv := B
      val_inv := by
        have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.ne'
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [A, B] <;> (field_simp; try ring)
      inv_val := by
        have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.ne'
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [A, B] <;> (field_simp; try ring) }
  else 1

private noncomputable def heckeGL (m : ℕ) (p : ℕ × ℕ) : GL (Fin 2) ℝ :=
  upperGL p.1 (m / p.1) p.2

private lemma upperGL_val {a d b : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ((upperGL a d b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ![![(a : ℝ), (b : ℝ)], ![0, (d : ℝ)]] := by
  have h : 0 < a ∧ 0 < d := ⟨ha, hd⟩
  simp only [upperGL, dif_pos h]
  rfl

private lemma heckeGL_val {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ![![(p.1 : ℝ), (p.2 : ℝ)], ![0, ((m / p.1 : ℕ) : ℝ)]] := by
  obtain ⟨ha, hd, _, _⟩ := heckeSet_pos hm hp
  exact upperGL_val ha hd

private lemma heckeGL_det {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    (heckeGL m p).det.val = (m : ℝ) := by
  obtain ⟨_, _, hmul, _⟩ := heckeSet_pos hm hp
  have hv := heckeGL_val hm hp
  have hdet : (heckeGL m p).det.val = ((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ)).det := rfl
  rw [hdet, Matrix.det_fin_two, hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  exact_mod_cast hmul

private lemma heckeGL_10 {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    (heckeGL m p) 1 0 = 0 := by
  have hv := heckeGL_val hm hp
  change ((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0
  rw [hv]
  rfl

private lemma heckeGL_denom {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) (τ : ℍ) :
    denom (heckeGL m p) τ = ((m / p.1 : ℕ) : ℂ) := by
  have hv := heckeGL_val hm hp
  simp only [denom]
  change (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * τ +
      (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = _
  rw [hv]
  simp

private lemma heckeGL_num {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) (τ : ℍ) :
    num (heckeGL m p) τ = (p.1 : ℂ) * τ + (p.2 : ℂ) := by
  have hv := heckeGL_val hm hp
  simp only [num]
  change (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * τ +
      (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = _
  rw [hv]
  simp

private lemma coe_SL_to_mat (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = γ.1.map (Int.castRingHom ℝ) := rfl

/- Hermite normal form and SL(2, ℤ)-invariance of the Hecke operator -/

private lemma hecke_mul_SL2Z {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m)
    (γ : SL(2, ℤ)) :
    ∃ p' ∈ heckeSet m, ∃ γ' : SL(2, ℤ),
      heckeGL m p * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * heckeGL m p' := by
  obtain ⟨ha, hd, hmul, _⟩ := heckeSet_pos hm hp
  let M : Matrix (Fin 2) (Fin 2) ℤ := ![![(p.1 : ℤ), (p.2 : ℤ)], ![0, ((m / p.1 : ℕ) : ℤ)]]
  have hMdet : M.det = (m : ℤ) := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact_mod_cast hmul
  let N : Matrix (Fin 2) (Fin 2) ℤ := M * γ.1
  have hNdet : N.det = (m : ℤ) := by
    simp [N, Matrix.det_mul, hMdet, γ.2]
  let c0 : ℤ := N 0 0
  let c1 : ℤ := N 1 0
  let g : ℕ := Int.gcd c0 c1
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hc0 : c0 = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    have hc1 : c1 = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
    have hdet0 : N.det = 0 := by
      rw [Matrix.det_fin_two]
      change c0 * N 1 1 - N 0 1 * c1 = 0
      rw [hc0, hc1]; ring
    omega
  obtain ⟨p0, hp0⟩ := Int.gcd_dvd_left (a := c0) (b := c1)
  obtain ⟨p1, hp1⟩ := Int.gcd_dvd_right (a := c0) (b := c1)
  let x : ℤ := Int.gcdA c0 c1
  let y : ℤ := Int.gcdB c0 c1
  have hbez : (g : ℤ) = c0 * x + c1 * y := Int.gcd_eq_gcd_ab c0 c1
  have hdetU : x * p0 + y * p1 = 1 := by
    have h1 : (g : ℤ) * (x * p0 + y * p1) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (x * p0 + y * p1)
          = ((g : ℤ) * p0) * x + ((g : ℤ) * p1) * y := by ring
        _ = c0 * x + c1 * y := by rw [← hp0, ← hp1]
        _ = (g : ℤ) := hbez.symm
        _ = (g : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h1
  let Umat : Matrix (Fin 2) (Fin 2) ℤ := ![![x, y], ![-p1, p0]]
  let U : SL(2, ℤ) := ⟨Umat, by
    rw [Matrix.det_fin_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩
  let UN : Matrix (Fin 2) (Fin 2) ℤ := U.1 * N
  have hUN00 : UN 0 0 = (g : ℤ) := by
    change (Umat * N) 0 0 = (g : ℤ)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    change x * c0 + y * c1 = (g : ℤ)
    linarith
  have hUN10 : UN 1 0 = 0 := by
    change (Umat * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcp0 : c0 = (g : ℤ) * p0 := hp0
    have hcp1 : c1 = (g : ℤ) * p1 := hp1
    change -p1 * c0 + p0 * c1 = 0
    rw [hcp0, hcp1]
    ring
  have hUNdet : (g : ℤ) * UN 1 1 = (m : ℤ) := by
    have h1 : UN.det = (m : ℤ) := by simp [UN, Matrix.det_mul, U.2, hNdet]
    rw [Matrix.det_fin_two, hUN00, hUN10] at h1
    linarith
  have hUN11_pos : 0 < UN 1 1 := by nlinarith
  let d' : ℕ := (UN 1 1).toNat
  have hd'_cast : (d' : ℤ) = UN 1 1 := Int.toNat_of_nonneg hUN11_pos.le
  have hd'_pos : 0 < d' := by omega
  have hgd' : g * d' = m := by
    have : ((g * d' : ℕ) : ℤ) = (m : ℤ) := by
      push_cast; rw [hd'_cast]; exact hUNdet
    exact_mod_cast this
  have hg_dvd : g ∣ m := ⟨d', hgd'.symm⟩
  have hdiv_eq : m / g = d' := by
    rw [← hgd', Nat.mul_div_cancel_left _ hg_pos]
  let r : ℤ := UN 0 1
  let q : ℤ := r / (d' : ℤ)
  let bZ : ℤ := r % (d' : ℤ)
  have hbZ_nn : 0 ≤ bZ := Int.emod_nonneg r (Int.natCast_ne_zero.mpr hd'_pos.ne')
  have hbZ_lt : bZ < (d' : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hd'_pos)
  have hdivmod : bZ + (d' : ℤ) * q = r := Int.emod_add_mul_ediv r (d' : ℤ)
  let b' : ℕ := bZ.toNat
  have hb'_cast : (b' : ℤ) = bZ := Int.toNat_of_nonneg hbZ_nn
  have hb'_lt : b' < m / g := by rw [hdiv_eq]; omega
  have hp'_mem : (g, b') ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨hg_dvd, hb'_lt⟩
  let Tkmat : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -q], ![0, 1]]
  let Tk : SL(2, ℤ) := ⟨Tkmat, by
    rw [Matrix.det_fin_two]
    simp [Tkmat]⟩
  let M' : Matrix (Fin 2) (Fin 2) ℤ := ![![(g : ℤ), (b' : ℤ)], ![0, (d' : ℤ)]]
  have hTkUN : Tk.1 * UN = M' := by
    ext i j
    change (Tkmat * UN) i j = M' i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one, hUN00, hUN10]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        ← hd'_cast]
      change 1 * r + -q * (d' : ℤ) = (b' : ℤ)
      rw [hb'_cast]; linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        hUN00, hUN10]
      ring
    · simp only [Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one, ← hd'_cast]
      ring
  let γ' : SL(2, ℤ) := (Tk * U)⁻¹
  have hMatEq : M * γ.1 = γ'.1 * M' := by
    have h1 : (Tk * U).1 * (M * γ.1) = M' := by
      calc (Tk * U).1 * (M * γ.1)
          = Tk.1 * (U.1 * N) := by simp [N, Matrix.mul_assoc]
        _ = M' := hTkUN
    have hinv : γ'.1 * (Tk * U).1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc M * γ.1
        = (1 : Matrix (Fin 2) (Fin 2) ℤ) * (M * γ.1) := (Matrix.one_mul _).symm
      _ = (γ'.1 * (Tk * U).1) * (M * γ.1) := by rw [hinv]
      _ = γ'.1 * ((Tk * U).1 * (M * γ.1)) := Matrix.mul_assoc _ _ _
      _ = γ'.1 * M' := by rw [h1]
  refine ⟨(g, b'), hp'_mem, γ', ?_⟩
  apply Units.ext
  have hM_eq : ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M.map (Int.castRingHom ℝ) := by
    rw [heckeGL_val hm hp]
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.coe_castRingHom, Int.cast_natCast, Int.cast_zero]
  have hM'_eq : ((heckeGL m (g, b') : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M'.map (Int.castRingHom ℝ) := by
    rw [heckeGL_val hm hp'_mem, hdiv_eq]
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.coe_castRingHom, Int.cast_natCast, Int.cast_zero]
  change ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    ((γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((heckeGL m (g, b') : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hM_eq, hM'_eq, coe_SL_to_mat γ, coe_SL_to_mat γ']
  have hm1 := congrArg (Matrix.map · (Int.castRingHom ℝ)) hMatEq
  simpa only [Matrix.map_mul] using hm1

private lemma hecke_eq_of_SL2Z_mul {m : ℕ} (hm : 0 < m) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ heckeSet m) (hp₂ : p₂ ∈ heckeSet m) (U : SL(2, ℤ))
    (heq : (U : GL (Fin 2) ℝ) * heckeGL m p₁ = heckeGL m p₂) : p₁ = p₂ := by
  obtain ⟨ha₁, hd₁, _, hb₁⟩ := heckeSet_pos hm hp₁
  obtain ⟨ha₂, _, _, hb₂⟩ := heckeSet_pos hm hp₂
  have hmat : ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((heckeGL m p₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg Units.val heq
  have hent (i j : Fin 2) :
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 0 *
          ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 1 *
          ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
        ((heckeGL m p₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) hmat
    rwa [Matrix.mul_apply, Fin.sum_univ_two] at h
  have h10R := hent 1 0
  have h00R := hent 0 0
  have h01R := hent 0 1
  rw [coe_SL_to_mat U, heckeGL_val hm hp₁, heckeGL_val hm hp₂] at h10R h00R h01R
  simp only [Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
    mul_zero, add_zero] at h10R h00R h01R
  have h10 : U.1 1 0 * (p₁.1 : ℤ) = 0 := by exact_mod_cast h10R
  have h00 : U.1 0 0 * (p₁.1 : ℤ) = (p₂.1 : ℤ) := by exact_mod_cast h00R
  have h01 : U.1 0 0 * (p₁.2 : ℤ) + U.1 0 1 * ((m / p₁.1 : ℕ) : ℤ) = (p₂.2 : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact h01R
  have hu10 : U.1 1 0 = 0 := by
    rcases mul_eq_zero.mp h10 with h | h
    · exact h
    · omega
  have hdetU : U.1 0 0 * U.1 1 1 = 1 := by
    have hd := U.2
    rw [Matrix.det_fin_two, hu10] at hd
    linarith
  have hu00_pos : 0 < U.1 0 0 := by nlinarith
  have hu00 : U.1 0 0 = 1 := by
    have hle : U.1 0 0 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ U.1 0 0 := by omega
      have h11 : 1 ≤ U.1 1 1 := by nlinarith
      nlinarith
    omega
  have hp1_eq : p₁.1 = p₂.1 := by
    have : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by rw [hu00, one_mul] at h00; exact h00
    exact_mod_cast this
  rw [hu00, one_mul] at h01
  have hb₂' : p₂.2 < m / p₁.1 := by rw [hp1_eq]; exact hb₂
  have hb1Z : (p₁.2 : ℤ) < ((m / p₁.1 : ℕ) : ℤ) := by exact_mod_cast hb₁
  have hb2Z : (p₂.2 : ℤ) < ((m / p₁.1 : ℕ) : ℤ) := by exact_mod_cast hb₂'
  have hu01 : U.1 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : U.1 0 1 ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ U.1 0 1 := by omega
      nlinarith
  have hp2_eq : p₁.2 = p₂.2 := by
    rw [hu01, zero_mul, add_zero] at h01
    exact_mod_cast h01
  exact Prod.ext hp1_eq hp2_eq


private lemma factorInLevel {N m : ℕ} (hm : 0 < m) (hc : m.Coprime N)
    {x y : ℕ × ℕ} (hx : x ∈ heckeSet m) (hy : y ∈ heckeSet m) {g h : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma0 N)
    (he : heckeGL m x * (g : GL (Fin 2) ℝ) = (h : GL (Fin 2) ℝ) * heckeGL m y) :
    h ∈ CongruenceSubgroup.Gamma0 N := by
  have eq := congrArg (fun A : GL (Fin 2) ℝ => A.val 1 0) he
  change ((heckeGL m x).val * (g : GL (Fin 2) ℝ).val) 1 0 =
    ((h : GL (Fin 2) ℝ).val * (heckeGL m y).val) 1 0 at eq
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at eq
  rw [coe_SL_to_mat, coe_SL_to_mat, heckeGL_val hm hx, heckeGL_val hm hy] at eq
  simp at eq
  have eq' : ((m / x.1 : ℕ) : ℤ) * (g 1 0) = h 1 0 * (y.1 : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast at eq ⊢
    exact eq
  have hz := congrArg (fun v : ℤ => (v : ZMod N)) eq'
  push_cast at hz
  rw [CongruenceSubgroup.Gamma0_mem.mp hg, mul_zero] at hz
  have unit := (ZMod.isUnit_iff_coprime y.1 N).mpr (hc.of_dvd_left ((mem_heckeSet hm).mp hy).1)
  apply (unit.mul_left_inj).mp
  simpa using hz.symm

private noncomputable def heckeFun {N : ℕ} {k : ℤ} (f : CuspForm (gammaGroup N) k) (m : ℕ) :
    ℍ → ℂ := ∑ p ∈ heckeSet m, (⇑f ∣[k] heckeGL m p)

private lemma heckeFun_slash_eq {N m : ℕ} {k : ℤ} (f : CuspForm (gammaGroup N) k)
    (hm : 0 < m) (hc : m.Coprime N) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    heckeFun f m ∣[k] (γ : GL (Fin 2) ℝ) = heckeFun f m := by
  classical
  let φ : ℕ × ℕ → ℕ × ℕ := fun p =>
    if hp : p ∈ heckeSet m then (hecke_mul_SL2Z hm hp γ).choose else p
  have hφ_mem : ∀ p ∈ heckeSet m, φ p ∈ heckeSet m := fun p hp => by
    simp only [φ, dif_pos hp]
    exact (hecke_mul_SL2Z hm hp γ).choose_spec.1
  have hφ_eq : ∀ p ∈ heckeSet m, ∃ γ' : SL(2, ℤ),
      heckeGL m p * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * heckeGL m (φ p) := fun p hp => by
    simp only [φ, dif_pos hp]
    exact (hecke_mul_SL2Z hm hp γ).choose_spec.2
  have hφ_inj : Set.InjOn φ (heckeSet m) := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    obtain ⟨γ₁, h₁⟩ := hφ_eq p₁ hp₁
    obtain ⟨γ₂, h₂⟩ := hφ_eq p₂ hp₂
    rw [hfeq] at h₁
    have hmul : ((γ₂ * γ₁⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) * heckeGL m p₁ = heckeGL m p₂ := by
      have h1' : heckeGL m p₁ = (γ₁ : GL (Fin 2) ℝ) * heckeGL m (φ p₂) * (γ : GL (Fin 2) ℝ)⁻¹ :=
        eq_mul_inv_of_mul_eq h₁
      have h2' : heckeGL m p₂ = (γ₂ : GL (Fin 2) ℝ) * heckeGL m (φ p₂) * (γ : GL (Fin 2) ℝ)⁻¹ :=
        eq_mul_inv_of_mul_eq h₂
      rw [h1', h2', map_mul, map_inv, map_mul, map_inv]
      group
    exact hecke_eq_of_SL2Z_mul hm hp₁ hp₂ (γ₂ * γ₁⁻¹) hmul
  have hφ_surj : Set.SurjOn φ (heckeSet m) (heckeSet m) :=
    Finset.surjOn_of_injOn_of_card_le φ (fun p hp => hφ_mem p hp) hφ_inj le_rfl
  rw [heckeFun, SlashAction.sum_slash]
  have hrewrite :
      ∑ p ∈ heckeSet m, (⇑f ∣[k] heckeGL m p) ∣[k]
          (γ : GL (Fin 2) ℝ) =
        ∑ p ∈ heckeSet m, ⇑f ∣[k] heckeGL m (φ p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨γ', hγ'⟩ := hφ_eq p hp
    rw [← SlashAction.slash_mul, hγ', SlashAction.slash_mul]
    have hinv : ⇑f ∣[k] (γ' : GL (Fin 2) ℝ) =
        ⇑f :=
      f.slash_action_eq' _ ⟨γ', factorInLevel hm hc hp (hφ_mem p hp) hγ hγ', rfl⟩
    rw [hinv]
  rw [hrewrite]
  exact Finset.sum_nbij' φ (fun q => if hq : q ∈ heckeSet m then (hφ_surj hq).choose else q)
    (fun p hp => hφ_mem p hp)
    (fun q hq => by simp only [dif_pos hq]; exact (hφ_surj hq).choose_spec.1)
    (fun p hp => by
      have hmem := hφ_mem p hp
      simp only [dif_pos hmem]
      exact hφ_inj (hφ_surj hmem).choose_spec.1 hp (hφ_surj hmem).choose_spec.2)
    (fun q hq => by simp only [dif_pos hq]; exact (hφ_surj hq).choose_spec.2)
    (fun _ _ => rfl)

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) : MDiff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => mdifferentiableAt_const
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))


private noncomputable def heckeCusp {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (gammaGroup N) k)
    {m : ℕ} (hm : 0 < m) (hc : m.Coprime N) : CuspForm (gammaGroup N) k where
  toFun := heckeFun f m
  slash_action_eq' A hA := by
    obtain ⟨g,hg,rfl⟩ := hA
    exact heckeFun_slash_eq f hm hc g hg
  holo' := mdifferentiable_finset_sum (heckeSet m) _ (fun p _ => f.holo'.slash _ _)
  zero_at_cusps' hcus := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hcus
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hcus]
    intro γ _
    rw [ModularForm.SL_slash, heckeFun, SlashAction.sum_slash]
    change Tendsto _ atImInfty (𝓝 0)
    simp only [Finset.sum_fn]
    rw [show (0:ℂ) = ∑ _p ∈ heckeSet m, (0:ℂ) by simp]
    refine tendsto_finsetSum _ fun p hp => ?_
    obtain ⟨q,hq,g,he⟩ := hecke_mul_SL2Z hm hp γ
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact (CuspFormClass.zero_at_infty_slash f g).slash k (heckeGL_10 hm hq)

private lemma hasSum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasSum_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma sum_exp_div_eq (d : ℕ) (hd : 0 < d) (k : ℕ) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) =
      if d ∣ k then (d : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
  have hpow (b : ℕ) : ζ ^ b =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [← hpow]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * ((d * j : ℕ) : ℂ) / (d : ℂ) =
          (j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hdC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ]
  · have hζd : ζ ^ d = 1 := by
      rw [hpow d]
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (d : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hdC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (k : ℂ) / (d : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (d : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
          _ = (2 * Real.pi * Complex.I) * (t : ℂ) := by ring
      have hmulC : (k : ℂ) = (d : ℂ) * (t : ℂ) := by
        rw [(div_eq_iff hdC).mp hdiv, mul_comm]
      have hmulZ : (k : ℤ) = (d : ℤ) * t := by exact_mod_cast hmulC
      have hdvdZ : (d : ℤ) ∣ (k : ℤ) := ⟨t, hmulZ⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    have hgeom := geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma hasSum_hecke_slice {N : ℕ} [NeZero N] {weightPred : ℕ} (f : CuspForm (gammaGroup N) ((weightPred:ℤ)+1))
    (u : ℕ → ℤ) (hu : ∀ n, (qExpansion 1 f).coeff n = (u n : ℂ)) {m a : ℕ} (hm : 0 < m) (ha_div : a ∈ m.divisors) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (if a ∣ n then (a : ℂ) ^ weightPred * (u ((m / a) * (n / a)) : ℂ) else 0) *
          qParam 1 τ ^ n)
      (∑ b ∈ Finset.range (m / a),
        (⇑f ∣[((weightPred:ℤ)+1)] heckeGL m (a, b)) τ) := by
  have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha_div).1
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hm
  let d : ℕ := m / a
  have had : a * d = m := Nat.mul_div_cancel' ha_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at had
    exact hm.ne' had.symm
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hterm : ∀ b ∈ Finset.range d,
      HasSum
        (fun k : ℕ =>
          ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) *
            ((u k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k))
        ((⇑f ∣[((weightPred:ℤ)+1)] heckeGL m (a, b)) τ) := by
    intro b hb
    have hp : (a, b) ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨ha_dvd, Finset.mem_range.mp hb⟩
    have hdet_pos : 0 < (heckeGL m (a, b)).det.val := by rw [heckeGL_det hm hp]; positivity
    have hs := ModularForm.hasSum_qExpansion (f := f) one_pos
      (periodOne N) (heckeGL m (a, b) • τ)
    simp only [hu] at hs
    have hs' := hs.mul_left ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1))))
    have hval : ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) *
        ⇑f (heckeGL m (a, b) • τ) =
        (⇑f ∣[((weightPred:ℤ)+1)] heckeGL m (a, b)) τ := by
      rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet_pos, heckeGL_det hm hp,
        abs_of_pos (by positivity : (0 : ℝ) < m), heckeGL_denom hm hp τ]
      simp only [ContinuousAlgEquiv.refl_apply]
      rw [show ((weightPred:ℤ)+1) - 1 = (weightPred : ℕ) by ring, zpow_natCast]
      dsimp only [d]
      push_cast
      ring
    rwa [hval] at hs'
  have hsum_k := hasSum_finset_sum (Finset.range d) _ _ hterm
  have hsimp_k : ∀ k : ℕ,
      (∑ b ∈ Finset.range d,
        ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) *
          ((u k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k)) =
      if d ∣ k then
        (a : ℂ) ^ weightPred * (u k : ℂ) * qParam 1 τ ^ (a * (k / d))
      else 0 := by
    intro k
    have hq_split : ∀ b ∈ Finset.range d,
        qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
      intro b hb
      have hp : (a, b) ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨ha_dvd, Finset.mem_range.mp hb⟩
      have hdet_pos : 0 < (heckeGL m (a, b)).det.val := by rw [heckeGL_det hm hp]; positivity
      rw [qParam, ← Complex.exp_nat_mul, coe_smul_of_det_pos hdet_pos,
        heckeGL_num hm hp τ, heckeGL_denom hm hp τ, ← Complex.exp_add]
      congr 1
      dsimp [d]
      ring
    calc ∑ b ∈ Finset.range d,
          ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) *
            ((u k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k)
        = ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) * (u k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
            ∑ b ∈ Finset.range d,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [hq_split b hb]; ring
      _ = ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) * (u k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
            (if d ∣ k then (d : ℂ) else 0) := by rw [sum_exp_div_eq d hd_pos k]
      _ = if d ∣ k then
            (a : ℂ) ^ weightPred * (u k : ℂ) * qParam 1 τ ^ (a * (k / d))
          else 0 := by
          split_ifs with hdvd
          · have hpref : (m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1))) * (d : ℂ) = (a : ℂ) ^ weightPred := by
              have hmC : (m : ℂ) = (a : ℂ) * (d : ℂ) := by exact_mod_cast had.symm
              rw [hmC, mul_pow, zpow_neg, zpow_add_one₀ hdC, zpow_natCast]
              field_simp [hdC]
            have hexp :
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) =
                  qParam 1 τ ^ (a * (k / d)) := by
              rw [qParam, ← Complex.exp_nat_mul]
              congr 1
              have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by
                exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
              rw [hkC]
              push_cast
              field_simp [hdC]
            rw [← hexp]
            calc ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1)))) * (u k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
                    (d : ℂ)
                = ((m : ℂ) ^ weightPred * ((d : ℂ) ^ (-((weightPred:ℤ)+1))) * (d : ℂ)) * (u k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) := by
                  ring
              _ = (a : ℂ) ^ weightPred * (u k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) := by
                  rw [hpref]
          · ring
  simp_rw [hsimp_k] at hsum_k
  -- Reindex k = d * j via Function.Injective.hasSum_iff
  have hinj_d : Function.Injective (fun j : ℕ => d * j) := mul_right_injective₀ hd_pos.ne'
  have hsum_j : HasSum (fun j : ℕ => (a : ℂ) ^ weightPred * (u (d * j) : ℂ) * qParam 1 τ ^ (a * j))
      (∑ b ∈ Finset.range d, (⇑f ∣[((weightPred:ℤ)+1)] heckeGL m (a, b)) τ) := by
    have h1 := (hinj_d.hasSum_iff (f := fun k : ℕ =>
      if d ∣ k then (a : ℂ) ^ weightPred * (u k : ℂ) * qParam 1 τ ^ (a * (k / d)) else 0)
      (by
        intro k hk
        have hnd : ¬ d ∣ k := fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
        simp [hnd])).mpr hsum_k
    refine h1.congr_fun fun j => ?_
    simp [Nat.mul_div_cancel_left j hd_pos]
  -- Reindex n = a * j via Function.Injective.hasSum_iff
  have hinj_a : Function.Injective (fun j : ℕ => a * j) := mul_right_injective₀ ha_pos.ne'
  have hsum_n := (hinj_a.hasSum_iff (f := fun n : ℕ =>
    (if a ∣ n then (a : ℂ) ^ weightPred * (u (d * (n / a)) : ℂ) else 0) * qParam 1 τ ^ n)
    (by
      intro n hn
      have hna : ¬ a ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
      simp [hna])).mp
    (hsum_j.congr_fun fun j => by simp [Nat.mul_div_cancel_left j ha_pos])
  exact hsum_n

private lemma heckeCusp_coeff {N : ℕ} [NeZero N] {weightPred : ℕ} (f : CuspForm (gammaGroup N) ((weightPred:ℤ)+1))
    (u : ℕ → ℤ) (hu : ∀ n, (qExpansion 1 f).coeff n = (u n : ℂ)) (m : ℕ) (hc : m.Coprime N) (hm : 0 < m) (n : ℕ) :
    (qExpansion 1 (heckeCusp f hm hc)).coeff n =
      ∑ a ∈ m.divisors,
        if a ∣ n then (a : ℂ) ^ weightPred * (u ((m / a) * (n / a)) : ℂ) else 0 := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (periodOne N) (f := heckeCusp f hm hc)
    (c := fun n => ∑ a ∈ m.divisors,
      if a ∣ n then (a : ℂ) ^ weightPred * (u ((m / a) * (n / a)) : ℂ) else 0)
    (fun τ => ?_) n
  have h := hasSum_finset_sum m.divisors _ _ fun a ha => hasSum_hecke_slice f u hu hm ha τ
  have hsum_eq :
      (∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        (⇑f ∣[((weightPred:ℤ)+1)] heckeGL m (a, b)) τ) = (heckeCusp f hm hc) τ := by
    change _ = heckeFun f m τ
    simp only [heckeFun, Finset.sum_apply]
    rw [sum_heckeSet]
  rw [hsum_eq] at h
  refine h.congr_fun fun k => ?_
  simp only [smul_eq_mul, Finset.sum_mul]


end Hecke
section Eta
open Complex hiding eta
open ModularForm Matrix MatrixGroups ModularGroup
open UpperHalfPlane hiding I
open scoped Topology ModularForm

private def code3 (a b c d : ZMod 3) : ZMod 3 := if c = 0 then b*a else (a+d)*c

private def exponent3 (g : SL(2,ℤ)) : ZMod 3 := code3 (g 0 0) (g 0 1) (g 1 0) (g 1 1)

private lemma exponent3_mul (g h : SL(2,ℤ)) : exponent3 (g*h) = exponent3 g + exponent3 h := by
  have check : ∀ a b c d : ZMod 3, a*d-b*c=1 → ∀ u v w x : ZMod 3, u*x-v*w=1 →
      code3 (a*u+b*w) (a*v+b*x) (c*u+d*w) (c*v+d*x) =
        code3 a b c d + code3 u v w x := by decide
  have det3 (g : SL(2,ℤ)) :
      (g 0 0 : ZMod 3) * g 1 1 - (g 0 1 : ZMod 3)*g 1 0 = 1 := by
    have e := g.2
    rw [Matrix.det_fin_two] at e
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) e
  simpa [exponent3, Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_mul] using
    check _ _ _ _ (det3 g) _ _ _ _ (det3 h)

private noncomputable def eta8 (z : ℍ) : ℂ := eta z ^ 8

private lemma eta8S : eta8 ∣[(4:ℤ)] ModularGroup.S = eta8 := by
  ext z
  suffices eta (-(↑z)⁻¹) ^ 8 * ((z : ℂ) ^ 4)⁻¹ = eta z ^ 8 by
    rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
    simpa [eta8, ModularGroup.denom_S] using this
  have he : eta (-(↑z)⁻¹) = (sqrt I)⁻¹ * (sqrt z * eta z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  have root8 (w : ℂ) (hw : w ≠ 0) : sqrt w ^ 8 = w ^ 4 := by
    have h2 : sqrt w ^ 2 = w := by
      rw [sqrt_eq_exp hw, ← exp_nat_mul]
      convert exp_log hw using 2
      ring
    rw [show 8=2*4 by decide, pow_mul, h2]
  rw [he, mul_pow, mul_pow, inv_pow, root8 _ I_ne_zero, root8 _ z.ne_zero, I_pow_four]
  field_simp [z.ne_zero]

private lemma eta8T : eta8 ∣[(4:ℤ)] ModularGroup.T = ZMod.stdAddChar (1:ZMod 3) • eta8 := by
  have hch : ZMod.stdAddChar (1:ZMod 3) = exp (2 * Real.pi * I / 3) := by
    simpa using ZMod.stdAddChar_coe (N:=3) 1
  ext z
  have he (w : ℂ) : Function.Periodic.qParam 24 (w+1)^8 =
      exp (2*Real.pi*I/3) * Function.Periodic.qParam 24 w^8 := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← exp_nat_mul, ← exp_nat_mul,
      ← exp_add]
    congr 1
    push_cast
    ring
  have hz : Function.Periodic.qParam 1 ((z:ℂ)+1) = Function.Periodic.qParam 1 z := by
    simp [Function.Periodic.qParam, mul_add, exp_add]
  rw [SL_slash_apply, modular_T_smul, hch]
  have hd : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  rw [hd]
  simp [eta8, eta, eta_q, hz, mul_pow, he, mul_assoc, add_comm 1 (z:ℂ)]

private lemma eta8slash (g : SL(2,ℤ)) :
    eta8 ∣[(4:ℤ)] g = ZMod.stdAddChar (exponent3 g) • eta8 := by
  have hm : g ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hm using Subgroup.closure_induction with
  | one => simp [exponent3, code3]
  | mem g hg =>
    rcases (show g = ModularGroup.S ∨ g = ModularGroup.T by simpa using hg) with rfl | rfl
    · rw [show exponent3 ModularGroup.S = 0 by decide]
      simpa using eta8S
    · rw [show exponent3 ModularGroup.T = 1 by decide]
      exact eta8T
  | mul g h _ _ hg hh =>
    rw [SlashAction.slash_mul, hg, SL_smul_slash, hh, exponent3_mul, AddChar.map_add_eq_mul,
      mul_smul]
  | inv g _ hg =>
    have hin : exponent3 g⁻¹ + exponent3 g = 0 := by
      rw [← exponent3_mul, inv_mul_cancel]
      decide
    have e := congrArg (fun f : ℍ → ℂ => f ∣[(4:ℤ)] g⁻¹) hg
    change (eta8 ∣[(4:ℤ)] g) ∣[(4:ℤ)] g⁻¹ = _ at e
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at e
    change eta8 = (ZMod.stdAddChar (exponent3 g) • eta8) ∣[(4:ℤ)] g⁻¹ at e
    rw [SL_smul_slash] at e
    nth_rw 2 [e]
    rw [smul_smul, ← AddChar.map_add_eq_mul, hin, AddChar.map_zero_eq_one, one_smul]

end Eta
section EtaLevel
open ModularForm Matrix MatrixGroups UpperHalfPlane
open scoped ModularForm

private def conjDil {m : ℕ} {g : SL(2,ℤ)} (u : ℤ) (hu : g 1 0 = m*u) : SL(2,ℤ) :=
  ⟨!![g 0 0, (m : ℤ)*g 0 1; u, g 1 1], by
    have he := g.2
    rw [Matrix.det_fin_two, hu] at he
    simp [Matrix.det_fin_two]
    linarith only [he]⟩

private lemma dilSlash {m : ℕ} (hm : 0 < m) (g : SL(2,ℤ)) (u : ℤ) (hu : g 1 0 = m*u)
    (hcode : exponent3 (conjDil u hu) = 0) (z : ℍ) :
    ModularForm.eta ((m:ℂ) * ((g • z : ℍ):ℂ))^8 =
      ModularForm.eta ((m:ℂ) * (z:ℂ))^8 * denom g z ^ (4:ℕ) := by
  let w : ℍ := ⟨(m:ℂ)*(z:ℂ), by simpa using mul_pos (show 0 < (m:ℝ) by exact_mod_cast hm) z.im_pos⟩
  let h := conjDil u hu
  have hk := congrFun (eta8slash h) w
  rw [show exponent3 h = 0 from hcode, AddChar.map_zero_eq_one, one_smul, SL_slash_apply] at hk
  have ed : denom h w = denom g z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    change (u:ℂ)*((m:ℂ)*(z:ℂ))+(g 1 1:ℂ) = (g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)
    rw [hu]; push_cast; ring
  have ec : ((h • w : ℍ):ℂ) = (m:ℂ)*((g • z : ℍ):ℂ) := by
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    change ((g 0 0:ℂ)*((m:ℂ)*(z:ℂ)) + (((m:ℤ)*g 0 1:ℤ):ℂ)) /
      ((u:ℂ)*((m:ℂ)*(z:ℂ))+(g 1 1:ℂ)) =
      (m:ℂ)*(((g 0 0:ℂ)*(z:ℂ)+(g 0 1:ℂ))/((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)))
    rw [hu]; push_cast; ring
  have hn := denom_ne_zero (g : GL (Fin 2) ℝ) z
  change ModularForm.eta (↑(h • w):ℂ)^8 * _ = ModularForm.eta ((m:ℂ)*(z:ℂ))^8 at hk
  rw [ed, ec] at hk
  simpa [_root_.zpow_neg, ← div_eq_mul_inv] using
    (div_eq_iff (pow_ne_zero 4 hn)).mp (show _ / denom g z ^ (4:ℕ) = _ by
      simpa [div_eq_mul_inv] using hk)

private lemma dilSlashLevel {D n : ℕ} (hn : 0 < n) (hnD : n ∣ D) {g : SL(2,ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma0 (9*D)) (z : ℍ) :
    ModularForm.eta ((3*n:ℕ) * ((g • z : ℍ):ℂ))^8 =
      ModularForm.eta ((3*n:ℕ) * (z:ℂ))^8 * denom g z ^ (4:ℕ) := by
  obtain ⟨k,hk⟩ := ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg)
  obtain ⟨v,hv⟩ := hnD
  have he : g 1 0 = ((3*n:ℕ):ℤ) * (3*(v:ℤ)*k) := by
    rw [hk, hv]; push_cast; ring
  apply dilSlash (by positivity) g _ he
  change code3 (g 0 0) ((((3*n:ℕ):ℤ)*g 0 1:ℤ) : ZMod 3) ((3*(v:ℤ)*k:ℤ):ZMod 3) (g 1 1) = 0
  simp [code3, show (3:ZMod 3)=0 by decide]

end EtaLevel

section
open Nat Finset Filter PowerSeries Complex
open scoped PowerSeries.WithPiTopology Topology

namespace LocalPartitionGen

noncomputable def geoPart (j : ℕ) : ℕ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if j + 1 ∣ n then 1 else 0

noncomputable def row (k : ℕ) : ℕ⟦X⟧ := ∏ j ∈ range k, geoPart j

@[simp] theorem coeff_geoPart (j n : ℕ) :
    (geoPart j).coeff n = if j + 1 ∣ n then 1 else 0 := PowerSeries.coeff_mk _ _

theorem geoPart_eq (j : ℕ) : geoPart j = ∑' l : ℕ, (X : ℕ⟦X⟧) ^ ((j + 1) * l) := by
  have h0 : constantCoeff ((X : ℕ⟦X⟧) ^ (j + 1)) = 0 := by simp
  have hs : Summable fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * l) := by
    simpa [pow_mul] using PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
  ext n
  rw [coeff_geoPart, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℕ n)]
  simp only [coeff_X_pow]
  split_ifs with hd
  · obtain ⟨a, rfl⟩ := hd
    simp
  · have hna (a : ℕ) : n ≠ (j + 1) * a := fun hh ↦ hd ⟨a, hh⟩
    simp only [if_neg (hna _), tsum_zero]

theorem coeff_row_eventually (n : ℕ) : ∀ᶠ k : ℕ in atTop, (row k).coeff n = partitionNumber n := by
  let g := Nat.Partition.genFun (R := ℕ) (fun _ _ ↦ 1)
  have h : HasProd geoPart g := by
    apply (Nat.Partition.hasProd_genFun (R := ℕ) (fun _ _ ↦ 1)).congr_fun
    intro j
    rw [geoPart_eq]
    have hs : Summable fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * (l + 1)) := by
      simpa only [PowerSeries.smul_eq_C_mul, map_one, one_mul] using Nat.Partition.summable_genFun_term (R := ℕ) (fun _ _ ↦ 1) j
    simpa only [Nat.mul_zero, pow_zero, PowerSeries.smul_eq_C_mul, map_one, one_mul] using tsum_eq_zero_add' (f := fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * l)) hs
  have hc := (PowerSeries.WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp h.tendsto_prod_nat
  have hgc : g.coeff n = partitionNumber n := by simp [g, Nat.Partition.coeff_genFun, Finsupp.prod, partitionNumber]
  simpa [row, Function.comp_def, hgc, nhds_discrete, tendsto_pure] using hc

noncomputable def term (f : ℕ⟦X⟧) (z : ℂ) (n : ℕ) := (f.coeff n : ℂ) * z ^ n

structure Evaluates (f : ℕ⟦X⟧) (z y : ℂ) : Prop where
  absolute : Summable fun n ↦ ‖term f z n‖
  value : HasSum (term f z) y

theorem term_mul (f g : ℕ⟦X⟧) (z : ℂ) (n : ℕ) :
    term (f * g) z n = ∑ ij ∈ antidiagonal n, term f z ij.1 * term g z ij.2 := by
  simp only [term, PowerSeries.coeff_mul, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  ring

theorem Evaluates.mul {f g : ℕ⟦X⟧} {z y y' : ℂ} (h : Evaluates f z y) (h' : Evaluates g z y') :
    Evaluates (f * g) z (y * y') := by
  refine ⟨?_, ?_⟩
  · simpa only [term_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm h.absolute h'.absolute
  · rw [← h.value.tsum_eq, ← h'.value.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.absolute h'.absolute]
    change HasSum (fun n ↦ term (f*g) z n) _
    simpa only [term_mul] using (summable_sum_mul_antidiagonal_of_summable_norm' h.absolute h.value.summable h'.absolute h'.value.summable).hasSum

theorem eval_one (z : ℂ) : Evaluates 1 z 1 := by
  have he (n : ℕ) : term 1 z n = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0 <;> simp [term, PowerSeries.coeff_one, hn]
  constructor
  · exact (hasSum_single 0 (fun n hn ↦ by simp [he, hn]) (f := fun n ↦ ‖term 1 z n‖)).summable
  · have hs := hasSum_single 0 (fun n hn ↦ by simp [he, hn]) (f := term 1 z)
    simpa [he] using hs

theorem eval_geoPart {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    Evaluates (geoPart j) z (1 - z ^ (j + 1))⁻¹ := by
  let embed (l : ℕ) := (j + 1) * l
  have inj : Function.Injective embed := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) h
  have ht (l : ℕ) : term (geoPart j) z (embed l) = (z ^ (j + 1)) ^ l := by
    simp [embed, term, pow_mul]
  have hzero (i : ℕ) (hi : i ∉ Set.range embed) : term (geoPart j) z i = 0 := by
    have hd : ¬j + 1 ∣ i := fun ⟨l, hl⟩ ↦ hi ⟨l, hl.symm⟩
    simp [term, hd]
  have hzpow : ‖z ^ (j + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  constructor
  · obtain ⟨v, hv⟩ := (summable_geometric_of_lt_one (norm_nonneg _) hzpow)
    refine ⟨v, (inj.hasSum_iff (fun i hi ↦ by simp [hzero i hi])).mp ?_⟩
    simpa [Function.comp_def, ht, norm_pow] using hv
  · apply (inj.hasSum_iff hzero).mp
    simpa [Function.comp_def, ht] using hasSum_geometric_of_norm_lt_one hzpow

theorem eval_row {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    Evaluates (row k) z (∏ j ∈ range k, (1 - z ^ (j + 1))⁻¹) := by
  induction k with
  | zero => simpa [row] using eval_one z
  | succ k ih => simpa [row, prod_range_succ, mul_comm] using ih.mul (eval_geoPart hz k)

noncomputable def eulerDen (z : ℂ) : ℂ := ∏' j : ℕ, (1 - z ^ (j + 1))

theorem eulerDen_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : eulerDen z ≠ 0 := by
  unfold eulerDen
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro j h
    have heq : z ^ (j + 1) = 1 := by linear_combination -h
    have hlt := pow_lt_one₀ (norm_nonneg _) hz (by omega : j + 1 ≠ 0)
    rw [← norm_pow, heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hz)

theorem tendsto_rows {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun k : ℕ ↦ ∏ j ∈ range k, (1 - z ^ (j + 1))⁻¹) atTop (𝓝 (eulerDen z)⁻¹) := by
  simpa [eulerDen] using (ModularForm.multipliable_one_sub_pow hz).hasProd.tendsto_prod_nat.inv₀ (eulerDen_ne_zero hz)

theorem real_row_term_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (k n : ℕ) :
    ((row k).coeff n : ℝ) * ρ ^ n ≤ ∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ := by
  have ho : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ] using hρ1
  have hs : HasSum (fun i : ℕ ↦ ((row k).coeff i : ℝ) * ρ ^ i) (∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹) := by
    apply Complex.hasSum_ofReal.mp
    have hh := (eval_row ho k).value
    change HasSum (fun n ↦ ((row k).coeff n : ℂ) * (ρ : ℂ) ^ n) _ at hh
    simpa [Complex.ofReal_prod] using hh
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun _ _ ↦ by positivity)

theorem partition_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (partitionNumber n : ℂ) * z ^ n) (eulerDen z)⁻¹ := by
  obtain ⟨ρ, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < ρ := (norm_nonneg _).trans_lt hzr
  have hrZ : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  let B := ‖(eulerDen (ρ : ℂ))⁻¹‖ + 1
  have hB : ∀ᶠ k : ℕ in atTop, (∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹) ≤ B := by
    have h := (tendsto_order.1 (tendsto_rows hrZ).norm).2 B (by dsimp [B]; linarith)
    filter_upwards [h] with k hk
    have hr : 0 ≤ ∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ :=
      prod_nonneg fun j _ ↦ inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ hr0.le hr1.le))
    have heq : (∏ j ∈ range k, (1 - (ρ : ℂ) ^ (j + 1))⁻¹) = ((∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hk
    exact hk.le
  have hbound : ∀ᶠ k in atTop, ∀ n, ‖term (row k) z n‖ ≤ B * (‖z‖ / ρ) ^ n := by
    filter_upwards [hB] with k hk n
    have hh := (real_row_term_le hr0.le hr1 k n).trans hk
    rw [term, norm_mul, Complex.norm_natCast, norm_pow, div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr0 n)).2
    nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg z) n)]
  have hab (n : ℕ) : Tendsto (fun k ↦ term (row k) z n) atTop (𝓝 ((partitionNumber n : ℂ) * z ^ n)) :=
    tendsto_const_nhds.congr' ((coeff_row_eventually n).mono fun k hk ↦ by simp [term, hk])
  have hsum : Summable (fun n : ℕ ↦ B * (‖z‖ / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr0.le) ((div_lt_one hr0).mpr hzr)).mul_left _
  have hlt := tendsto_tsum_of_dominated_convergence hsum hab hbound
  have hlim : Tendsto (fun k ↦ ∑' n, term (row k) z n) atTop (𝓝 (eulerDen z)⁻¹) :=
    (tendsto_rows hz).congr fun k ↦ (eval_row hz k).value.tsum_eq.symm
  have hs : Summable (fun n : ℕ ↦ (partitionNumber n : ℂ) * z ^ n) := by
    apply hsum.of_norm_bounded
    intro n
    exact le_of_tendsto (hab n).norm (hbound.mono fun k hk ↦ hk n)
  exact (tendsto_nhds_unique hlt hlim) ▸ hs.hasSum

end LocalPartitionGen

end

section Coefficients
open Finset Filter PowerSeries PowerSeries.WithPiTopology Complex
open LocalPartitionGen (eulerDen)
open scoped Topology
private theorem peInt :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries (ℤ) = 1 := by
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ℤ)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ℤ) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ℤ)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ℤ) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ℤ)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i+1) : (ℤ)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one


private noncomputable def pInt : PowerSeries ℤ := PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)
private def Ev (f : PowerSeries ℤ) (q v : ℂ) := HasSum (fun n => ((f.coeff n : ℤ):ℂ) * q ^ n) v

private lemma evMul {q u v : ℂ} {f g : PowerSeries ℤ} (h : Ev f q u) (h' : Ev g q v) :
    Ev (f*g) q (u*v) := by
  have ht (n : ℕ) : (((f*g).coeff n : ℤ):ℂ)*q^n = ∑ ij ∈ antidiagonal n,
      ((f.coeff ij.1 : ℂ)*q^ij.1)*((g.coeff ij.2 : ℂ)*q^ij.2) := by
    simp only [coeff_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine sum_congr rfl fun ij hij => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
    ring
  unfold Ev at h h' ⊢
  rw [← h.tsum_eq, ← h'.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.summable.norm h'.summable.norm]
  simpa only [ht] using (summable_sum_mul_antidiagonal_of_summable_norm' h.summable.norm
    h.summable h'.summable.norm h'.summable).hasSum

private lemma evOne (q : ℂ) : Ev 1 q 1 := by
  have h := hasSum_single 0 (f := fun j : ℕ => (((1:PowerSeries ℤ).coeff j : ℤ):ℂ)*q^j)
    (fun n hn => by simp [coeff_one, hn])
  simpa [Ev, coeff_one] using h

private lemma evPow {f : PowerSeries ℤ} {q v : ℂ} (h : Ev f q v) (k : ℕ) : Ev (f^k) q (v^k) := by
  induction k with
  | zero => simpa using evOne q
  | succ k ih => simpa [pow_succ] using evMul ih h

private lemma evXpow (q : ℂ) (n : ℕ) : Ev (PowerSeries.X^n) q (q^n) := by
  have h := hasSum_single n (f := fun j : ℕ => (((PowerSeries.X^n : PowerSeries ℤ).coeff j : ℤ):ℂ)*q^j)
    (fun j hj => by simp [coeff_X_pow, hj])
  simpa [Ev, coeff_X_pow_self] using h

private lemma evExpand {f : PowerSeries ℤ} {m : ℕ} (hm : 0 < m) {q v : ℂ}
    (h : Ev f (q^m) v) : Ev (expand m hm.ne' f) q v := by
  let g := fun n => (((expand m hm.ne' f).coeff n : ℤ):ℂ) * q^n
  apply ((mul_right_injective₀ hm.ne').hasSum_iff (f := g) ?_).mp
  · simpa [Ev, g, Function.comp_def, pow_mul] using h
  · intro i hi
    have hnd : ¬m ∣ i := fun ⟨j,hj⟩ => hi ⟨j,hj.symm⟩
    simp [g, coeff_expand, hnd]

private lemma evEuler {q : ℂ} (hq : ‖q‖ < 1) : Ev (pentagonalSeries ℤ) q (eulerDen q) := by
  have hs : Summable (fun n => ((pentagonalSeries ℤ).coeff n : ℂ)*q^n) := by
    apply (summable_geometric_of_lt_one (norm_nonneg _) hq).of_norm_bounded
    intro n
    simp only [norm_mul, norm_pow, pentagonalSeries, coeff_mk]
    split <;> simp
  have hoch : Ev pInt q (eulerDen q)⁻¹ := by simpa [pInt, Ev] using LocalPartitionGen.partition_hasSum hq
  have hh := evMul hoch (show Ev (pentagonalSeries ℤ) q _ from hs.hasSum)
  rw [show pInt * pentagonalSeries ℤ = 1 from peInt] at hh
  have he := hh.unique (evOne q)
  exact (show (∑' n, ((pentagonalSeries ℤ).coeff n : ℂ)*q^n) = eulerDen q by
    simpa [LocalPartitionGen.eulerDen_ne_zero hq] using congrArg (eulerDen q * ·) he) ▸ hs.hasSum

end Coefficients
section CuspGrowth
open Complex hiding eta
open UpperHalfPlane hiding I
open ModularForm MatrixGroups Filter Function.Periodic
open scoped Manifold Topology

private noncomputable def etaDil (m : ℕ) (z : ℍ) := eta ((m:ℂ) * z)^8

private lemma slopeEstimate (m : ℕ) (hm : 0 < m) (g : SL(2,ℤ)) :
    ∃ l C : ℝ, 1 / (m:ℝ) ≤ l ∧ l ≤ m ∧ 0 < C ∧
      Tendsto (fun z : ℍ => ‖(etaDil m ∣[(4:ℤ)] g) z‖^3 *
        Real.exp (2*Real.pi*l*z.im)) atImInfty (𝓝 C) := by
  let x : ℕ × ℕ := (m,0)
  have hx : x ∈ heckeSet m := (mem_heckeSet hm).2 ⟨dvd_refl _, by simp [x, Nat.div_self hm]⟩
  obtain ⟨y,hy,h,hh⟩ := hecke_mul_SL2Z hm hx g
  let B := heckeGL m y
  let v := m / y.1
  obtain ⟨ha, hv, hav, _⟩ := heckeSet_pos hm hy
  change 0 < v at hv
  change y.1*v = m at hav
  let l := (y.1:ℝ) / v
  have ha' : (1:ℝ) ≤ y.1 := by exact_mod_cast ha
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hprod : (y.1:ℝ)*v = m := by exact_mod_cast hav
  have hdet : 0 < B.det.val := by rw [heckeGL_det hm hy]; positivity
  have him (z : ℍ) : (B • z).im = l*z.im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, heckeGL_denom hm hy, heckeGL_det hm hy,
      abs_of_nonneg hmR.le]
    change (m:ℝ)*z.im / Complex.normSq (v:ℂ) = (y.1:ℝ)/v*z.im
    rw [show Complex.normSq (v:ℂ) = (v:ℝ)^2 by simp [Complex.normSq_apply, pow_two]]
    rw [← hprod]
    field_simp
  have hbase : Tendsto (fun z : ℍ => ‖eta8 (B • z)‖^3 * Real.exp (2*Real.pi*l*z.im))
      atImInfty (𝓝 1) := by
    have he := tendsto_atImInfty_tprod_one_sub_eta_q_pow.norm.comp
      (tendsto_smul_atImInfty (heckeGL_10 hm hy))
    convert he using 1
    · funext z
      change ‖eta ((B • z : ℍ):ℂ)^8‖^3 * _ = _
      rw [← norm_pow, ← pow_mul]
      change ‖ModularForm.discriminant (B • z)‖ * _ = _
      rw [discriminant_eq_q_prod, norm_mul, norm_qParam, div_one, coe_im, him]
      rw [mul_right_comm, ← Real.exp_add, show -2*Real.pi*(l*z.im)+2*Real.pi*l*z.im = 0 by ring]
      simp [B]
    · simp
  have hu {i : ℕ × ℕ} (hi : i ∈ heckeSet m) (z : ℍ) :
      (eta8 ∣[(4:ℤ)] heckeGL m i) z =
        eta8 (heckeGL m i • z) * ((m:ℂ)^3 * ((m/i.1 : ℕ):ℂ)^(-4:ℤ)) := by
    simp [slash_apply, σ, heckeGL_det hm hi, heckeGL_denom hm hi, abs_of_pos hmR, hm, mul_assoc]
  have hdil : etaDil m = ((m:ℂ)^3)⁻¹ • (eta8 ∣[(4:ℤ)] heckeGL m x) := by
    funext z
    have hcoef : ((heckeGL m x • z : ℍ):ℂ) = (m:ℂ)*z := by
      have hp : 0 < (heckeGL m x).det.val := by rw [heckeGL_det hm hx]; positivity
      rw [coe_smul_of_det_pos hp, heckeGL_num hm hx, heckeGL_denom hm hx]
      simp [x, Nat.div_self hm]
    simp [Pi.smul_apply, smul_eq_mul, hu hx, etaDil, eta8, hcoef, x, Nat.div_self hm]
    field_simp [(Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0)]
  let c : ℂ := ((m:ℂ)^3)⁻¹ * ZMod.stdAddChar (exponent3 h) *
    ((m:ℂ)^3 * (v:ℂ)^(-4:ℤ))
  have hc : c ≠ 0 := by
    have hn : ZMod.stdAddChar (exponent3 h) ≠ 0 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
    simp [c, hm.ne', hv.ne', hn]
  have heq (z : ℍ) : (etaDil m ∣[(4:ℤ)] g) z = c * eta8 (B • z) := by
    rw [hdil, SL_smul_slash, SL_slash, ← SlashAction.slash_mul, hh, SlashAction.slash_mul,
      ← SL_slash, eta8slash, smul_slash]
    have hs : σ (heckeGL m y) = ContinuousAlgEquiv.refl ℝ ℂ := if_pos hdet
    simp only [hs, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul, hu hy]
    dsimp [c, v, B]
    ring
  refine ⟨l, ‖c‖^3, ?_, ?_, by positivity, ?_⟩
  · rw [div_le_div_iff₀ hmR hvR]
    nlinarith [mul_le_mul_of_nonneg_right ha' hvR.le,
      mul_le_mul_of_nonneg_right ha' hmR.le]
  · apply (div_le_iff₀ hvR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (y.1:ℝ)),
      mul_le_mul_of_nonneg_left hv' hmR.le]
  · simpa [heq, norm_mul, mul_pow, mul_assoc] using hbase.const_mul (‖c‖^3)

private noncomputable def etaQuot (d A : ℕ) (z : ℍ) := etaDil (3*d) z ^ A / etaDil 3 z

private lemma quotSlash (d A : ℕ) (g : SL(2,ℤ)) (z : ℍ) :
    (etaQuot d A ∣[(4*(A:ℤ)-4)] g) z =
    ((etaDil (3*d) ∣[(4:ℤ)] g) z)^A / ((etaDil 3 ∣[(4:ℤ)] g) z) := by
  simp only [SL_slash_apply, etaQuot, mul_pow]
  have hn := denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [show -(4*(A:ℤ)-4) = (-4)*(A:ℤ)+4 by ring, zpow_add₀ hn, zpow_mul]
  simp only [zpow_natCast]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]


end CuspGrowth
section QuotientCusp
open ModularForm UpperHalfPlane Filter MatrixGroups
open scoped ModularForm Topology Manifold

private lemma quotAtCusp {d A : ℕ} (hd : 0 < d) (hA : 9*d < A) (g : SL(2,ℤ)) :
    IsZeroAtImInfty (etaQuot d A ∣[(4*(A:ℤ)-4)] g) := by
  obtain ⟨l,c,hl,_,hc,ht⟩ := slopeEstimate (3*d) (by positivity) g
  obtain ⟨b,v,_,hb,hv,hu⟩ := slopeEstimate 3 (by decide) g
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hA' : (9:ℝ)*d < A := by exact_mod_cast hA
  have hl' : 1 ≤ l*(3*(d:ℝ)) := (div_le_iff₀ (by positivity)).mp (by simpa using hl)
  have hgap : b < A*l := by
    have hlp : 0 < l := lt_of_lt_of_le (by positivity) hl
    have ht' := mul_lt_mul_of_pos_right hA' hlp
    push_cast at hb
    nlinarith
  let N := etaDil (3*d) ∣[(4:ℤ)] g
  let D := etaDil 3 ∣[(4:ℤ)] g
  have decay : Tendsto (fun z : ℍ => Real.exp ((-2*Real.pi*(A*l-b))*z.im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg
      (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hgap)]))
  have htend := (((ht.pow A).div hu hv.ne').mul decay)
  have hn : Tendsto (fun z : ℍ => ‖(etaQuot d A ∣[(4*(A:ℤ)-4)] g) z‖^3) atImInfty (𝓝 0) := by
    convert htend using 1
    · funext z
      rw [quotSlash, norm_div, norm_pow, div_pow]
      change (‖N z‖^A)^3 / ‖D z‖^3 =
        (‖N z‖^3 * Real.exp (2*Real.pi*l*z.im))^A /
        (‖D z‖^3 * Real.exp (2*Real.pi*b*z.im)) * Real.exp ((-2*Real.pi*(A*l-b))*z.im)
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm A 3]
      simp only [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
      rw [show ((‖N z‖^(3*A)*Real.exp ((A:ℝ)*(2*Real.pi*l*z.im))) *
          ((‖D z‖^3)⁻¹ * Real.exp (-(2*Real.pi*b*z.im)))) *
          Real.exp ((-2*Real.pi*(A*l-b))*z.im) =
          (‖N z‖^(3*A)*(‖D z‖^3)⁻¹) * (Real.exp ((A:ℝ)*(2*Real.pi*l*z.im)) *
          Real.exp (-(2*Real.pi*b*z.im)) * Real.exp ((-2*Real.pi*(A*l-b))*z.im)) by ring]
      rw [← Real.exp_add, ← Real.exp_add, show (A:ℝ)*(2*Real.pi*l*z.im) +
        -(2*Real.pi*b*z.im) + (-2*Real.pi*(A*l-b))*z.im = 0 by ring]
      simp
    · simp
  rw [isZeroAtImInfty_iff]
  intro ε hε
  have he := hn.eventually (gt_mem_nhds (show 0 < ε^3 by positivity))
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp he
  exact ⟨B,fun z hz => (lt_of_pow_lt_pow_left₀ 3 hε.le (hB z hz)).le⟩

private noncomputable def quotientCusp {d A : ℕ} [NeZero (9*d)] (hd : 0 < d) (hA : 9*d < A) :
    CuspForm (gammaGroup (9*d)) (4*(A:ℤ)-4) where
  toFun := etaQuot d A
  slash_action_eq' g hg := by
    obtain ⟨g,hg,rfl⟩ := hg
    ext z
    change (etaQuot d A ∣[(4*(A:ℤ)-4)] g) z = _
    rw [quotSlash]
    have hmod (n : ℕ) (hn : 0 < n) (hnd : n ∣ d) :
        (etaDil (3*n) ∣[(4:ℤ)] g) z = etaDil (3*n) z := by
      rw [SL_slash_apply]
      change ModularForm.eta _^8 * _ = _
      rw [dilSlashLevel hn hnd hg z]
      simp [etaDil, mul_assoc, denom_ne_zero]
    have h3 : (etaDil 3 ∣[(4:ℤ)] g) z = etaDil 3 z := hmod 1 (by decide) (one_dvd d)
    rw [hmod d hd (dvd_refl d), h3]
    rfl
  holo' := by
    have h (m : ℕ) (hm : 0 < m) : MDiff (etaDil m) := by
      apply MDifferentiable.pow
      intro z
      have hz : (m:ℂ)*(z:ℂ) ∈ upperHalfPlaneSet := by
        change 0 < ((m:ℂ)*(z:ℂ)).im
        simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm : 0 < (m:ℝ)) z.im_pos
      exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt.comp z
        (mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe z))
    apply ((h (3*d) (by positivity)).pow A).div (h 3 (by decide))
    intro z
    apply pow_ne_zero
    apply ModularForm.eta_ne_zero
    change 0 < ((3:ℂ)*(z:ℂ)).im
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0:ℝ) < 3) z.im_pos
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro g _
    exact quotAtCusp hd hA g

end QuotientCusp
section FourierBridge
open UpperHalfPlane Complex ModularForm Function.Periodic
open LocalPartitionGen (eulerDen)
open scoped ModularForm

private noncomputable def quotientSeries (d A : ℕ) (hd : 0 < d) : PowerSeries ℤ :=
  PowerSeries.X ^ (d*A-1) * ((expand (3*d) (by positivity) (pentagonalSeries ℤ))^A *
    expand 3 (by decide) pInt)^8

private lemma etaDil_value (d : ℕ) (z : ℍ) : etaDil (3*d) z =
    qParam 1 z ^ d * eulerDen (qParam 1 z ^ (3*d)) ^ 8 := by
  have a : qParam 24 (((3*d:ℕ):ℂ)*z) ^ 8 = qParam 1 z ^ d := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have b : qParam 1 (((3*d:ℕ):ℂ)*z) = qParam 1 z ^ (3*d) := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [etaDil, ModularForm.eta, eta_q, mul_pow, a, b, eulerDen]

private lemma quotientSeries_value {d A : ℕ} (hd : 0 < d) (hA : 0 < A) (z : ℍ) :
    Ev (quotientSeries d A hd) (qParam 1 z) (etaQuot d A z) := by
  let q := qParam 1 z
  have hq : ‖q‖ < 1 := by simpa [q] using z.norm_qParam_lt_one 1
  have hu (n : ℕ) (h : 0 < n) : ‖q^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq h.ne'
  have hE := evExpand (f := pentagonalSeries ℤ) (q:=q) (Nat.mul_pos (by decide : 0<3) hd)
    (evEuler (hu (3*d) (by positivity)))
  have hP := evExpand (f := pInt) (q:=q) (m:=3) (by decide) (show Ev pInt (q^3) (eulerDen (q^3))⁻¹ by
    simpa [Ev, pInt] using LocalPartitionGen.partition_hasSum (hu 3 (by decide)))
  have h := evMul (evXpow q (d*A-1)) (evPow (evMul (evPow hE A) hP) 8)
  change Ev _ q _
  suffices heq : etaQuot d A z = q^(d*A-1) *
      (eulerDen (q^(3*d))^A * (eulerDen (q^3))⁻¹)^8 by rw [heq]; exact h
  dsimp only [etaQuot]
  rw [etaDil_value, show (3:ℕ) = 3*1 by decide, etaDil_value]
  change ((q^d * eulerDen (q^(3*d))^8)^A) / (q^1 * eulerDen (q^(3*1))^8) = _
  have ne : q ≠ 0 := qParam_ne_zero _
  have e := LocalPartitionGen.eulerDen_ne_zero (hu 3 (by decide))
  have he : q^(d*A-1) * q = q^(d*A) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hd hA)]
  simp only [mul_one, pow_one, mul_pow, inv_pow, ← pow_mul, div_eq_mul_inv, mul_inv]
  rw [show (8*A:ℕ)=A*8 by omega]
  field_simp [ne, e]
  linear_combination eulerDen (q^(3*d))^(A*8) * he.symm

private lemma frob (k : ℕ) (f : PowerSeries (ZMod 2)) :
    f^(2^k) = expand (2^k) (by positivity) f := by
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f k
  rw [show iterateFrobenius (ZMod 2) 2 k = RingHom.id _ by exact Subsingleton.elim _ _,
    MvPowerSeries.map_id] at h
  exact h.symm

private lemma modEuler : PowerSeries.map (Int.castRingHom (ZMod 2)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 2) := by
  ext n
  simp only [coeff_map, pentagonalSeries, coeff_mk]
  split <;> simp

private lemma modP : PowerSeries.map (Int.castRingHom (ZMod 2)) pInt =
    PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)) := by
  ext n
  simp [coeff_map, pInt]

private lemma matchConv (d k : ℕ) (hd : 0 < d) (n : ℕ) :
    ((quotientSeries d (2^k) hd |>.coeff (24*n + (d*2^k-1)) : ℤ) : ZMod 2) =
      conv (d*2^k) (by positivity) n := by
  let A := 2^k
  let E := pentagonalSeries (ZMod 2)
  let P := PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)
  change ((Int.castRingHom (ZMod 2)) ((quotientSeries d (2^k) hd).coeff _)) = _
  rw [← coeff_map]
  simp only [quotientSeries, map_mul, map_pow, map_X, map_expand, modEuler, modP]
  rw [coeff_X_pow_mul, show (8:ℕ)=2^3 by decide, frob, frob]
  change (expand 8 (by decide) (expand A (by positivity) (expand (3*d) (by positivity) E) *
      expand 3 (by decide) P)).coeff (24*n) = _
  have hE : expand A (by positivity) (expand (3*d) (by positivity) E) =
      expand 3 (by decide) (expand (d*A) (by positivity) E) := by
    rw [← expand_mul, ← expand_mul]
    congr 1
    ring
  rw [hE, ← map_mul, ← expand_mul]
  exact coeff_expand_mul _ _ _ _

end FourierBridge
section Bridge
open UpperHalfPlane ModularForm MatrixGroups

private lemma latticeStable {N p : ℕ} [NeZero N] (hp : p.Prime) (hc : p.Coprime N) (j : ℕ)
    (u : ℕ → ℤ) (hu : u ∈ cuspLattice N ((j:ℤ)+1)) :
    (fun n => u (p*n) + if p ∣ n then ((p^j:ℕ):ℤ)*u (n/p) else 0) ∈
      cuspLattice N ((j:ℤ)+1) := by
  obtain ⟨f,hf⟩ := hu
  refine ⟨heckeCusp f hp.pos hc, fun n => ?_⟩
  rw [heckeCusp_coeff f u (fun n => (hf n).symm) p hc hp.pos n, hp.divisors]
  have hne := hp.ne_one.symm
  simp [hne, Nat.div_self hp.pos]

private lemma fromCusp {d N : ℕ} [NeZero N] (hd : 0 < d) (hidx : 1 < (gammaGroup N).relIndex 𝒮ℒ)
    (j c : ℕ) (v : cuspLattice N ((j:ℤ)+1)) (ha : ∀ n, (v.1 (24*n+c) : ZMod 2) = conv d hd n)
    (r : ℕ) : lb d r := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max (max d N) 24 + 1)
  have h1 : d < p := by omega
  have h2 : N < p := by omega
  have h3 : 24 < p := by omega
  have hc := Nat.coprime_of_lt_prime (NeZero.ne N) h2 hp
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  exact fromLattice hd hp (Nat.coprime_of_lt_prime hd.ne' h1 hp).symm
    (Nat.coprime_of_lt_prime (by decide) h3 hp).symm _ (truncation N _)
    (truncation_injective hidx) (p^j) ho.pow (latticeStable hp hc j) v c ha r

private lemma descendBound {d D r : ℕ} (hd : d ∣ D) (h : lb D r) : lb d r := by
  apply h.trans
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun X => ?_)
  let S (t : ℕ) : Set ℕ := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}
  have fs : (S d).Finite := (Set.finite_Iic ⌊X⌋₊).subset (fun u hu => Nat.le_floor hu.1)
  have hsub : S D ⊆ S d := fun _ a => ⟨a.1,a.2.1.of_dvd hd,a.2.2⟩
  change ‖((S D).ncard:ℝ)‖ ≤ 1*‖((S d).ncard:ℝ)‖
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Set.ncard_le_ncard hsub fs

end Bridge
section FinalCount
open ModularForm UpperHalfPlane MatrixGroups

private lemma gammaIndex {N : ℕ} [NeZero N] (hN : 1 < N) :
    1 < (gammaGroup N).relIndex 𝒮ℒ := by
  have hp : (gammaGroup N).relIndex 𝒮ℒ ≠ 0 := Subgroup.relIndex_ne_zero
  by_contra! he
  have eq : (gammaGroup N).relIndex 𝒮ℒ = 1 := by omega
  have hs : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S,rfl⟩
  obtain ⟨g,hg,eg⟩ := Subgroup.relIndex_eq_one.mp eq hs
  have es : g = ModularGroup.S := Matrix.SpecialLinearGroup.mapGL_injective eg
  subst g
  have h0 := CongruenceSubgroup.Gamma0_mem.mp hg
  change ((1:ℤ) : ZMod N) = 0 at h0
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd (1:ℤ) N).mp h0
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hN) (by exact_mod_cast hn)

private lemma universalLB (d r : ℕ) (hd : 0 < d) : lb d r := by
  let k := 9*d
  let A := 2^k
  let N := 9*d
  have hA : 9*d < A := Nat.lt_two_pow_self
  have ha : 0 < A := by positivity
  have hN : 1 < N := by dsimp [N]; omega
  let : NeZero N := ⟨by omega⟩
  have hdA : 0 < d*A := Nat.mul_pos hd ha
  let F := quotientCusp hd hA
  let j := 4*A-5
  have hweight : (j:ℤ)+1 = 4*(A:ℤ)-4 := by dsimp [j]; omega
  let a := quotientSeries d A hd
  have hv : (fun n => a.coeff n) ∈ cuspLattice N ((j:ℤ)+1) := by
    rw [hweight]
    refine ⟨F,fun n => ?_⟩
    apply ModularFormClass.qExpansion_coeff_unique one_pos (periodOne N) (f:=F)
      (c:=fun n => (a.coeff n : ℂ)) (fun z => ?_) n
    exact quotientSeries_value hd ha z
  apply descendBound (dvd_mul_right d A)
  exact fromCusp hdA (gammaIndex hN) j (d*A-1) ⟨_,hv⟩ (matchConv d k hd) r

end FinalCount

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R4.H2 := by
  intro t p r ht h16 hp hp2 hparent
  have hd : 0 < t * p := Nat.mul_pos ht hp.pos
  change lb (t * p) r
  exact universalLB _ _ hd
