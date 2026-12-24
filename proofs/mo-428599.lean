import OMAStatements.S_mo_428599

-- Problem: Coherence of the I-adic completion of a local ring of a formal scheme
-- Upstream: formal-conjectures statements/mo-428599.lean:0 (declaration OMA.S_mo_428599.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Submodule

namespace OMA428599


theorem precomplete_pi {S : Type} [CommRing S] (I : Ideal S) [IsPrecomplete I S]
    (ι : Type) [Fintype ι] : IsPrecomplete I (ι → S) := by
  classical
  refine ⟨fun f hf => ?_⟩
  have key : ∀ (n : ℕ) (x : ι → S), x ∈ (I ^ n • ⊤ : Submodule S (ι → S)) ↔
      ∀ i, x i ∈ (I ^ n • ⊤ : Submodule S S) := by
    intro n x
    constructor
    · intro hx i
      have := Submodule.mem_map_of_mem (f := LinearMap.proj i) hx
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    · intro hx
      have : x = ∑ i, x i • (Pi.single i (1:S) : ι → S) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : x i ∈ I ^ n := by simpa using hx i
      exact Submodule.smul_mem_smul hi mem_top
  have hcoord : ∀ i, ∃ L : S, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule S S)] := by
    intro i
    apply IsPrecomplete.prec (I := I) (M := S) inferInstance (f := fun n => f n i)
    intro m n hmn
    have := hf hmn
    rw [SModEq.sub_mem] at this ⊢
    exact (key m _).1 this i
  choose L hL using hcoord
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  refine (key n _).2 fun i => ?_
  have := hL i n
  rwa [SModEq.sub_mem] at this

theorem hausdorff_sub {S : Type} [CommRing S] (I : Ideal S) [IsHausdorff I S]
    (n : ℕ) (N : Submodule S (Fin n → S)) : IsHausdorff I N := by
  refine ⟨fun x hx => ?_⟩
  apply Subtype.ext
  funext i
  show (x : Fin n → S) i = 0
  apply IsHausdorff.haus (I := I) (M := S) inferInstance
  intro m
  have h := hx m
  rw [SModEq.sub_mem, sub_zero] at h ⊢
  have h1 : (x : Fin n → S) ∈ (I ^ m • N : Submodule S (Fin n → S)) :=
    (Submodule.mem_smul_top_iff _ _ _).1 h
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.proj i) h1
  rw [Submodule.map_smul''] at h2
  exact Submodule.smul_mono le_rfl le_top h2


theorem coherent_of_key
    {V Rr S : Type} [CommRing V] [CommRing Rr] [CommRing S]
    (g : V →+* Rr) (o : Rr →+* S) (π : V)
    (hR2 : ∀ a : V, ¬ IsUnit a → ∃ M : ℕ, π ∣ a ^ M)
    (htf : ∀ x : S, o (g π) * x = 0 → x = 0)
    (hdense : ∀ x : S, ∃ r : Rr, ∃ x' : S, x = o r + o (g π) * x')
    (hc : IsAdicComplete (Ideal.span {o (g π)}) S)
    (key : ∀ (n : ℕ) (L : Submodule Rr (Fin n → Rr)),
        (∀ y : Fin n → Rr, g π • y ∈ L) →
        (∀ b c : V, b * c = π → ∀ y : Fin n → Rr, g b • y ∈ L →
          ∃ z : Fin n → Rr, y - g c • z ∈ L) →
        ∃ a : V, ¬ IsUnit a ∧ a ∣ π ∧ ∃ L' : Submodule Rr (Fin n → Rr),
          L' ≤ L ∧ L'.FG ∧ ∀ x ∈ L, ∃ y ∈ L', ∃ z : Fin n → Rr, x = y + g a • z)
    (J : Ideal S) (hJ : J.FG) : Module.FinitePresentation S J := by
  classical
  obtain ⟨n, F, hF⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  set t : S := o (g π) with ht
  let ψ : (Fin n → S) →ₗ[S] S := Fintype.linearCombination S F
  let oo : (Fin n → Rr) → (Fin n → S) := fun r i => o (r i)
  have oo_add : ∀ r s, oo (r + s) = oo r + oo s := fun r s => by funext i; simp [oo]
  have oo_sub : ∀ r s, oo (r - s) = oo r - oo s := fun r s => by funext i; simp [oo]
  have oo_smul : ∀ (c : Rr) r, oo (c • r) = o c • oo r := fun c r => by funext i; simp [oo]
  have oo_zero : oo 0 = 0 := by funext i; simp [oo]
  have htf' : ∀ a : V, a ∣ π → ∀ x : S, o (g a) * x = 0 → x = 0 := by
    rintro a ⟨d, hd⟩ x hx
    apply htf
    rw [ht, hd, map_mul, map_mul, mul_right_comm, hx, zero_mul]
  let L : Submodule Rr (Fin n → Rr) :=
    { carrier := {r | ∃ w : Fin n → S, ψ (oo r) = t * ψ w}
      zero_mem' := ⟨0, by simp [oo_zero]⟩
      add_mem' := by
        rintro r s ⟨w, hw⟩ ⟨w', hw'⟩
        exact ⟨w + w', by rw [oo_add, map_add, map_add, hw, hw', mul_add]⟩
      smul_mem' := by
        rintro c r ⟨w, hw⟩
        exact ⟨o c • w, by
          rw [oo_smul, map_smul, map_smul, hw, smul_eq_mul, smul_eq_mul]; ring⟩ }
  have h1 : ∀ y : Fin n → Rr, g π • y ∈ L := by
    intro y
    exact ⟨oo y, by rw [oo_smul, map_smul, smul_eq_mul]⟩
  have h2 : ∀ b c : V, b * c = π → ∀ y : Fin n → Rr, g b • y ∈ L →
      ∃ z : Fin n → Rr, y - g c • z ∈ L := by
    rintro b c hbc y ⟨w, hw⟩
    have htbc : t = o (g b) * o (g c) := by rw [ht, ← hbc, map_mul, map_mul]
    rw [oo_smul, map_smul, smul_eq_mul, htbc, mul_assoc] at hw
    have hy : ψ (oo y) = o (g c) * ψ w := by
      have : o (g b) * (ψ (oo y) - o (g c) * ψ w) = 0 := by rw [mul_sub, hw, sub_self]
      exact sub_eq_zero.mp (htf' b ⟨c, hbc.symm⟩ _ this)
    choose z w' hzw using fun i => hdense (w i)
    refine ⟨z, o (g c) • w', ?_⟩
    have hw_eq : w = oo z + t • w' := by funext i; simp [oo, hzw i]
    rw [oo_sub, oo_smul, map_sub, map_smul, hy, hw_eq, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨a, hau, ⟨d, hd⟩, L', hL'L, hfg, hcover⟩ := key n L h1 h2
  obtain ⟨T, hT⟩ := hfg
  have hw : ∀ l : (Fin n → Rr), l ∈ L → ∃ w : Fin n → S, ψ (oo l) = t * ψ w := fun l hl => hl
  choose! W hW using hw
  let Λ : (Fin n → Rr) → (Fin n → S) := fun l => oo l - t • W l
  have hΛ : ∀ l ∈ L, ψ (Λ l) = 0 := by
    intro l hl
    simp only [Λ, map_sub, map_smul, smul_eq_mul, hW l hl, sub_self]
  let vT : {l // l ∈ T} → (Fin n → S) := fun l => Λ l.1
  let LS : Submodule S (Fin n → S) := span S (Set.range vT)
  have hTL : ∀ l ∈ T, l ∈ L := fun l hl => hL'L (hT ▸ subset_span (Finset.mem_coe.mpr hl))
  have hLS_le : LS ≤ LinearMap.ker ψ := by
    rw [span_le]
    rintro _ ⟨l, rfl⟩
    exact hΛ l.1 (hTL l.1 l.2)
  have hA : ∀ y ∈ L', ∃ y' ∈ LS, ∃ w : Fin n → S, oo y = y' + t • w := by
    intro y hy
    rw [← hT] at hy
    induction hy using Submodule.span_induction with
    | mem l hl =>
      exact ⟨Λ l, subset_span ⟨⟨l, Finset.mem_coe.mp hl⟩, rfl⟩, W l, by simp [Λ]⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp [oo_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', w, hxw⟩ := hx
      obtain ⟨y', hy', w', hyw⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', w + w', by rw [oo_add, hxw, hyw, smul_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨x', hx', w, hxw⟩ := hx
      exact ⟨o c • x', smul_mem _ _ hx', o c • w, by rw [oo_smul, hxw, smul_add, smul_comm]⟩
  have htad : t = o (g a) * o (g d) := by rw [ht, hd, map_mul, map_mul]
  have hB : ∀ x ∈ LinearMap.ker ψ, ∃ y ∈ LS, ∃ z ∈ LinearMap.ker ψ, x = y + o (g a) • z := by
    intro x hx
    choose r x' hrx using fun i => hdense (x i)
    have hx_eq : x = oo r + t • x' := by funext i; simp [oo, hrx i]
    have hx0 : ψ x = 0 := hx
    have hrL : r ∈ L := by
      refine ⟨-x', ?_⟩
      rw [hx_eq, map_add, map_smul, smul_eq_mul] at hx0
      rw [map_neg, mul_neg]
      exact eq_neg_of_add_eq_zero_left hx0
    obtain ⟨yR, hyR, zR, hr⟩ := hcover r hrL
    obtain ⟨y', hy', w, hyw⟩ := hA yR hyR
    have hxy : x = y' + o (g a) • (o (g d) • w + oo zR + o (g d) • x') := by
      rw [hx_eq, hr, oo_add, oo_smul, hyw, htad]
      simp only [smul_add, smul_smul]
      abel
    refine ⟨y', hy', o (g d) • w + oo zR + o (g d) • x', ?_, hxy⟩
    have hy0 : ψ y' = 0 := hLS_le hy'
    have h3 : ψ x = ψ y' + o (g a) * ψ (o (g d) • w + oo zR + o (g d) • x') := by
      conv_lhs => rw [hxy]
      rw [map_add, map_smul, smul_eq_mul]
    rw [hx0, hy0, zero_add] at h3
    exact htf' a ⟨d, hd⟩ _ h3.symm
  have hC : ∀ M : ℕ, ∀ x ∈ LinearMap.ker ψ,
      ∃ y ∈ LS, ∃ z ∈ LinearMap.ker ψ, x = y + (o (g a)) ^ M • z := by
    intro M
    induction M with
    | zero => intro x hx; exact ⟨0, zero_mem _, x, hx, by simp⟩
    | succ M ih =>
      intro x hx
      obtain ⟨y1, hy1, z1, hz1, e1⟩ := ih x hx
      obtain ⟨y2, hy2, z2, hz2, e2⟩ := hB z1 hz1
      refine ⟨y1 + (o (g a)) ^ M • y2, add_mem hy1 (smul_mem _ _ hy2), z2, hz2, ?_⟩
      rw [e1, e2, smul_add, smul_smul, pow_succ, add_assoc]
  obtain ⟨M, e, he⟩ := hR2 a hau
  have hD : ∀ x ∈ LinearMap.ker ψ, ∃ y ∈ LS, ∃ z ∈ LinearMap.ker ψ, x = y + t • z := by
    intro x hx
    obtain ⟨y, hy, z, hz, h⟩ := hC M x hx
    refine ⟨y, hy, o (g e) • z, smul_mem _ _ hz, ?_⟩
    rw [h, smul_smul, ht, ← map_pow, ← map_pow, he, map_mul, map_mul]
  have hker : LinearMap.ker ψ ≤ LS := by
    have : IsPrecomplete (Ideal.span {t}) ({l // l ∈ T} → S) := precomplete_pi _ _
    have : IsHausdorff (Ideal.span {t}) (LinearMap.ker ψ) := hausdorff_sub _ _ _
    let f : ({l // l ∈ T} → S) →ₗ[S] LinearMap.ker ψ :=
      Fintype.linearCombination S
        (fun l : {l // l ∈ T} => (⟨vT l, hLS_le (subset_span ⟨l, rfl⟩)⟩ : LinearMap.ker ψ))
    have hf : ∀ c, ((f c : LinearMap.ker ψ) : Fin n → S) = ∑ l, c l • vT l := by
      intro c
      simp [f, Fintype.linearCombination_apply]
    have hsurj : Function.Surjective f := by
      apply surjective_of_mkQ_comp_surjective (I := Ideal.span {t})
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨y, hy, z, hz, hxyz⟩ := hD x.1 x.2
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hy
      refine ⟨c, ?_⟩
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have : f c - x = (-t) • (⟨z, hz⟩ : LinearMap.ker ψ) := by
        apply Subtype.ext
        show ((f c : LinearMap.ker ψ) : Fin n → S) - (x : Fin n → S) = (-t) • z
        rw [hf, hc', hxyz]; simp
      rw [this]
      exact Submodule.smul_mem_smul (neg_mem (Ideal.mem_span_singleton_self t)) mem_top
    intro x hx
    obtain ⟨c, hc'⟩ := hsurj ⟨x, hx⟩
    have : x = ∑ l, c l • vT l := by rw [← hf, hc']
    rw [this]
    exact Submodule.sum_mem _ fun l _ => smul_mem _ _ (subset_span ⟨l, rfl⟩)
  have hkerfg : (LinearMap.ker ψ).FG := by
    rw [le_antisymm hker hLS_le]
    exact Submodule.fg_span (Set.finite_range _)
  have hrange : LinearMap.range ψ = J := by
    rw [← hF]; exact Fintype.range_linearCombination S F
  let ψ' : (Fin n → S) →ₗ[S] J :=
    ψ.codRestrict J (fun c => hrange ▸ LinearMap.mem_range_self ψ c)
  have hsurj' : Function.Surjective ψ' := by
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  have hker' : LinearMap.ker ψ' = LinearMap.ker ψ := LinearMap.ker_codRestrict _ _ _
  exact Module.finitePresentation_of_surjective ψ' hsurj' (hker' ▸ hkerfg)



theorem exists_noeth_local {V : Type} [CommRing V] [IsLocalRing V] (s : Finset V) :
    ∃ (V0 : Type) (_ : CommRing V0) (_ : IsNoetherianRing V0) (_ : IsLocalRing V0) (j : V0 →+* V),
      (∀ c ∈ IsLocalRing.maximalIdeal V0, j c ∈ IsLocalRing.maximalIdeal V) ∧
      ∀ c ∈ s, c ∈ Set.range j := by
  classical
  let ev : MvPolynomial s ℤ →+* V := MvPolynomial.eval₂Hom (Int.castRingHom V) (fun c => (c : V))
  let 𝔭 : Ideal (MvPolynomial s ℤ) := (IsLocalRing.maximalIdeal V).comap ev
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime ev _
  have hu : ∀ y : 𝔭.primeCompl, IsUnit (ev y) := by
    intro y
    by_contra h
    exact y.2 ((IsLocalRing.mem_maximalIdeal _).2 h)
  let j : Localization.AtPrime 𝔭 →+* V := IsLocalization.lift (M := 𝔭.primeCompl) hu
  have hN : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
  refine ⟨Localization.AtPrime 𝔭, inferInstance, hN, inferInstance, j, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨z, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl c
    have hz : z ∈ 𝔭 :=
      (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭 z t).1 hc
    have hz' : ev z ∈ IsLocalRing.maximalIdeal V := hz
    have hspec : ev z = ev t * j (IsLocalization.mk' (Localization.AtPrime 𝔭) z t) :=
      (IsLocalization.lift_mk'_spec (S := Localization.AtPrime 𝔭) hu z _ t).1 rfl
    by_contra hv
    have hv' : IsUnit (j (IsLocalization.mk' (Localization.AtPrime 𝔭) z t)) := by
      by_contra h
      exact hv ((IsLocalRing.mem_maximalIdeal _).2 h)
    have h3 : IsUnit (ev z) := by rw [hspec]; exact (hu t).mul hv'
    exact (IsLocalRing.mem_maximalIdeal _).1 hz' h3
  · intro c hc
    refine ⟨algebraMap (MvPolynomial s ℤ) (Localization.AtPrime 𝔭) (MvPolynomial.X (⟨c, hc⟩ : s)), ?_⟩
    show (IsLocalization.lift (M := 𝔭.primeCompl) hu) (algebraMap (MvPolynomial s ℤ) (Localization.AtPrime 𝔭) (MvPolynomial.X (⟨c, hc⟩ : s))) = c
    rw [IsLocalization.lift_eq]
    simp [ev]

theorem chain_min {V : Type} [CommRing V] (hchain : ∀ a b : V, a ∣ b ∨ b ∣ a)
    {ι : Type} (s : Finset ι) (f : ι → V) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ i' ∈ s, f i ∣ f i' := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨i, hi, hall⟩ := ih
    rcases hchain (f a) (f i) with h | h
    · refine ⟨a, by simp, ?_⟩
      intro i' hi'
      rcases Finset.mem_cons.1 hi' with rfl | h'
      · exact dvd_rfl
      · exact h.trans (hall i' h')
    · refine ⟨i, by simp [hi], ?_⟩
      intro i' hi'
      rcases Finset.mem_cons.1 hi' with rfl | h'
      · exact h
      · exact hall i' h'

theorem exists_functional
    {V V0 : Type} [CommRing V] [CommRing V0] [IsLocalRing V] (j : V0 →+* V)
    {σ : Type} (n : ℕ) (k0 : Type) [CommRing k0] (r0 : V0 →+* k0)
    (ι : k0 →+* V ⧸ IsLocalRing.maximalIdeal V)
    (hι : ∀ c, ι (r0 c) = Ideal.Quotient.mk _ (j c))
    (ρ : (Fin n → MvPolynomial σ V0) →+ k0) (hρ : ∀ (c : V0) y, ρ (c • y) = r0 c * ρ y) :
    ∃ ρV : (Fin n → MvPolynomial σ V) →ₗ[V] (V ⧸ IsLocalRing.maximalIdeal V),
      ∀ y0 : Fin n → MvPolynomial σ V0, ρV (fun a => MvPolynomial.map j (y0 a)) = ι (ρ y0) := by
  classical
  let bas := Pi.basis fun _ : Fin n => MvPolynomial.basisMonomials σ V
  let ρV : (Fin n → MvPolynomial σ V) →ₗ[V] (V ⧸ IsLocalRing.maximalIdeal V) :=
    bas.constr V (fun aμ => ι (ρ (Pi.single aμ.1 (MvPolynomial.monomial aμ.2 1))))
  refine ⟨ρV, ?_⟩
  let JJ : (Fin n → MvPolynomial σ V0) →+ (Fin n → MvPolynomial σ V) :=
    (MvPolynomial.map j).toAddMonoidHom.compLeft (Fin n)
  have hJJ : ∀ y0, JJ y0 = fun a => MvPolynomial.map j (y0 a) := fun y0 => rfl
  have key : ∀ (a : Fin n) (f : MvPolynomial σ V0),
      ρV (JJ (Pi.single a f)) = ι (ρ (Pi.single a f)) := by
    intro a f
    induction f using MvPolynomial.induction_on' with
    | monomial u c =>
      have e1 : JJ (Pi.single a (MvPolynomial.monomial u c)) = (j c) • bas ⟨a, u⟩ := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp [hJJ, bas, Pi.basis_apply, MvPolynomial.coe_basisMonomials,
            MvPolynomial.map_monomial, MvPolynomial.smul_monomial]
        · simp [hJJ, bas, Pi.basis_apply, MvPolynomial.coe_basisMonomials, hb]
      have e2 : (Pi.single a (MvPolynomial.monomial u c) : Fin n → MvPolynomial σ V0)
          = c • Pi.single a (MvPolynomial.monomial u 1) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp [MvPolynomial.smul_monomial]
        · simp [hb]
      rw [e1, map_smul, Module.Basis.constr_basis, e2, hρ, map_mul, hι]
      rfl
    | add p q hp hq =>
      rw [Pi.single_add, map_add, map_add, hp, hq, map_add, map_add]
  intro y0
  rw [← hJJ, ← Finset.univ_sum_single y0, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => key a _


set_option maxHeartbeats 1600000 in
theorem art
    {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    (hchain : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (π : V) (hR2 : ∀ a : V, ¬ IsUnit a → ∃ M : ℕ, π ∣ a ^ M)
    {σ : Type} (n : ℕ)
    (𝔏 : Submodule (MvPolynomial σ V) (Fin n → MvPolynomial σ V))
    (Γ : Finset (Fin n → MvPolynomial σ V)) (hΓ : ∀ γ ∈ Γ, γ ∈ 𝔏)
    (h1 : ∀ y : Fin n → MvPolynomial σ V, (MvPolynomial.C π : MvPolynomial σ V) • y ∈ 𝔏)
    (h2 : ∀ b c : V, b * c = π → ¬ IsUnit c → ∀ y : Fin n → MvPolynomial σ V,
        (MvPolynomial.C b : MvPolynomial σ V) • y ∈ 𝔏 →
        y ∈ span (MvPolynomial σ V) (Γ : Set (Fin n → MvPolynomial σ V)) ⊔
          (Ideal.map (MvPolynomial.C : V →+* MvPolynomial σ V) (IsLocalRing.maximalIdeal V)) •
            (⊤ : Submodule (MvPolynomial σ V) (Fin n → MvPolynomial σ V)))
    (x : Fin n → MvPolynomial σ V) (hx : x ∈ 𝔏) :
    ∃ s ∈ span (MvPolynomial σ V) (Γ : Set (Fin n → MvPolynomial σ V)),
      ∃ z : Fin n → MvPolynomial σ V, x = s + (MvPolynomial.C π : MvPolynomial σ V) • z := by
  classical
  let cs : Finset V := (Finset.univ.biUnion fun a => (x a).coeffs) ∪
      Γ.biUnion (fun γ => Finset.univ.biUnion fun a => (γ a).coeffs)
  obtain ⟨V0, _, hN, _, j, hjm, hjr⟩ := exists_noeth_local cs
  have hdesc : ∀ y : Fin n → MvPolynomial σ V, (∀ a, ∀ c ∈ (y a).coeffs, c ∈ cs) →
      ∃ y0 : Fin n → MvPolynomial σ V0, (fun a => MvPolynomial.map j (y0 a)) = y := by
    intro y hy
    have : ∀ a, ∃ f0, MvPolynomial.map j f0 = y a := by
      intro a
      apply MvPolynomial.mem_range_map_iff_coeffs_subset.2
      intro c hc
      exact hjr c (hy a c (Finset.mem_coe.1 hc))
    choose y0 hy0 using this
    exact ⟨y0, funext hy0⟩
  obtain ⟨x0, hx0⟩ := hdesc x (fun a c hc =>
    Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hc⟩)))
  have hG : ∀ γ : {γ // γ ∈ Γ}, ∃ y0 : Fin n → MvPolynomial σ V0,
      (fun a => MvPolynomial.map j (y0 a)) = γ.1 := fun γ =>
    hdesc γ.1 (fun a c hc => Finset.mem_union.2 (Or.inr (Finset.mem_biUnion.2
      ⟨γ.1, γ.2, Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hc⟩⟩)))
  choose G0 hG0 using hG
  let JJ : (Fin n → MvPolynomial σ V0) →+ (Fin n → MvPolynomial σ V) :=
    (MvPolynomial.map j).toAddMonoidHom.compLeft (Fin n)
  have hJJ : ∀ y0, JJ y0 = fun a => MvPolynomial.map j (y0 a) := fun y0 => rfl
  have JJ_smulV0 : ∀ (c : V0) (y : Fin n → MvPolynomial σ V0), JJ (c • y) = (j c) • JJ y := by
    intro c y
    funext a
    simp [hJJ, MvPolynomial.smul_eq_C_mul]
  have JJ_smulP0 : ∀ (f : MvPolynomial σ V0) (y : Fin n → MvPolynomial σ V0),
      JJ (f • y) = (MvPolynomial.map j f) • JJ y := by
    intro f y
    funext a
    simp [hJJ]
  have smulVP : ∀ (c : V) (y : Fin n → MvPolynomial σ V),
      c • y = (MvPolynomial.C c : MvPolynomial σ V) • y := by
    intro c y
    funext a
    simp [MvPolynomial.smul_eq_C_mul]
  let 𝔪0 : Ideal V0 := IsLocalRing.maximalIdeal V0
  let S0 : Submodule (MvPolynomial σ V0) (Fin n → MvPolynomial σ V0) :=
    span (MvPolynomial σ V0) (Set.range G0)
  let W0 : Submodule V0 (Fin n → MvPolynomial σ V0) := S0.restrictScalars V0 ⊔ 𝔪0 • ⊤
  have htors : Module.IsTorsionBySet V0 ((Fin n → MvPolynomial σ V0) ⧸ W0) (𝔪0 : Set V0) := by
    intro q a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective W0 q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_sup_right (Submodule.smul_mem_smul a.2 mem_top)
  let instM : Module (IsLocalRing.ResidueField V0) ((Fin n → MvPolynomial σ V0) ⧸ W0) :=
    Module.IsTorsionBySet.module htors
  let B := Module.Basis.ofVectorSpace (IsLocalRing.ResidueField V0)
    ((Fin n → MvPolynomial σ V0) ⧸ W0)
  have hE' : ∀ i, ∃ e : Fin n → MvPolynomial σ V0, W0.mkQ e = B i :=
    fun i => Submodule.mkQ_surjective W0 _
  choose E hE using hE'
  have hres : ∀ (c : V0) (q : (Fin n → MvPolynomial σ V0) ⧸ W0),
      (IsLocalRing.residue V0 c) • q = c • q := fun c q =>
    Module.IsTorsionBySet.mk_smul htors c q
  let 𝔄 : Submodule V0 (Fin n → MvPolynomial σ V0) :=
    span V0 (Set.range E) ⊔ S0.restrictScalars V0
  -- S1
  have S1 : ∀ y : Fin n → MvPolynomial σ V0, y ∈ 𝔄 ⊔ 𝔪0 • (⊤ : Submodule V0 _) := by
    intro y
    let rep := B.repr (W0.mkQ y)
    let ν : _ → V0 := fun i => Function.surjInv (IsLocalRing.residue_surjective (R := V0)) (rep i)
    have hν : ∀ i, IsLocalRing.residue V0 (ν i) = rep i := fun i => Function.surjInv_eq _ _
    have hrepr : ∑ i ∈ rep.support, rep i • B i = W0.mkQ y := by
      have := B.linearCombination_repr (W0.mkQ y)
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at this
    have hsum : W0.mkQ (∑ i ∈ rep.support, ν i • E i) = W0.mkQ y := by
      rw [map_sum]
      refine Eq.trans ?_ hrepr
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hE, ← hν i, hres]
    have hmem : y - ∑ i ∈ rep.support, ν i • E i ∈ W0 := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 hsum.symm
    obtain ⟨s, hs, m', hm', hsm⟩ := Submodule.mem_sup.1 hmem
    have hy : y = (∑ i ∈ rep.support, ν i • E i + s) + m' := by
      rw [add_assoc, hsm]; abel
    rw [hy]
    exact add_mem (mem_sup_left (add_mem (mem_sup_left (sum_mem fun i _ =>
      smul_mem _ _ (subset_span ⟨i, rfl⟩))) (mem_sup_right hs))) (mem_sup_right hm')
  -- S2
  have S2 : ∀ (M : ℕ) (y : Fin n → MvPolynomial σ V0),
      y ∈ 𝔄 ⊔ (𝔪0 ^ M) • (⊤ : Submodule V0 _) := by
    intro M
    induction M with
    | zero =>
      intro y
      refine mem_sup_right ?_
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      trivial
    | succ M ih =>
      intro y
      obtain ⟨α, hα, β, hβ, rfl⟩ := Submodule.mem_sup.1 (ih y)
      refine add_mem (mem_sup_left hα) ?_
      refine Submodule.smul_induction_on hβ ?_ (fun _ _ hx hy => add_mem hx hy)
      intro r hr y' _
      obtain ⟨α', hα', β', hβ', rfl⟩ := Submodule.mem_sup.1 (S1 y')
      rw [smul_add]
      refine add_mem (mem_sup_left (smul_mem _ _ hα')) (mem_sup_right ?_)
      refine Submodule.smul_induction_on hβ' ?_ ?_
      · intro r' hr' y'' _
        rw [smul_smul]
        exact Submodule.smul_mem_smul (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hr') mem_top
      · intro u v hu hv
        rw [smul_add]
        exact add_mem hu hv
  -- S3
  have hrad : 𝔪0 ≤ (Ideal.comap j (Ideal.span {π})).radical := by
    intro c hc
    have hjc := hjm c hc
    obtain ⟨M, hM⟩ := hR2 (j c) ((IsLocalRing.mem_maximalIdeal _).1 hjc)
    exact ⟨M, by rw [Ideal.mem_comap, map_pow]; exact Ideal.mem_span_singleton.2 hM⟩
  obtain ⟨Mexp, hMexp⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian 𝔪0)
  -- S4: transfer
  let SΓ : Submodule (MvPolynomial σ V) (Fin n → MvPolynomial σ V) :=
    span (MvPolynomial σ V) (Γ : Set (Fin n → MvPolynomial σ V))
  have T1 : ∀ α ∈ span V0 (Set.range E), JJ α ∈ span V (Set.range fun i => JJ (E i)) := by
    intro α hα
    induction hα using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [JJ_smulV0]; exact smul_mem _ _ hu
  have T2 : ∀ α ∈ S0, JJ α ∈ SΓ := by
    intro α hα
    induction hα using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨γ, rfl⟩ := hy
      rw [hJJ, hG0 γ]
      exact subset_span γ.2
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [JJ_smulP0]; exact smul_mem _ _ hu
  have T3 : ∀ β ∈ (𝔪0 ^ Mexp) • (⊤ : Submodule V0 (Fin n → MvPolynomial σ V0)),
      ∃ z : Fin n → MvPolynomial σ V, JJ β = (MvPolynomial.C π : MvPolynomial σ V) • z := by
    intro β hβ
    refine Submodule.smul_induction_on hβ ?_ ?_
    · intro r hr y' _
      have hjr' : j r ∈ Ideal.span {π} := hMexp hr
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 hjr'
      refine ⟨(MvPolynomial.C c' : MvPolynomial σ V) • JJ y', ?_⟩
      rw [JJ_smulV0, smulVP, hc', map_mul, mul_smul]
    · rintro u v ⟨zu, hu⟩ ⟨zv, hv⟩
      exact ⟨zu + zv, by rw [map_add, hu, hv, smul_add]⟩
  -- S5: decompose x
  have hx_dec : ∃ e ∈ span V (Set.range fun i => JJ (E i)), ∃ s ∈ SΓ,
      ∃ z : Fin n → MvPolynomial σ V, x = e + s + (MvPolynomial.C π : MvPolynomial σ V) • z := by
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.1 (S2 Mexp x0)
    obtain ⟨α1, hα1, α2, hα2, hα12⟩ := Submodule.mem_sup.1 hα
    obtain ⟨z, hz⟩ := T3 β hβ
    refine ⟨JJ α1, T1 α1 hα1, JJ α2, T2 α2 hα2, z, ?_⟩
    rw [← hx0, ← hJJ, ← hαβ, ← hα12, map_add, map_add, hz]
  obtain ⟨e, he, s, hs, z, hxe⟩ := hx_dec
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
  rw [Finsupp.sum] at hcf
  by_cases hne : cf.support.Nonempty
  swap
  · have h0 : e = 0 := by
      rw [← hcf, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact ⟨s, hs, z, by rw [hxe, h0, zero_add]⟩
  obtain ⟨i0, hi0, hdiv⟩ := chain_min hchain cf.support (fun i => cf i) hne
  by_cases hπb : π ∣ cf i0
  · have hall : ∀ i, ∃ q : V, i ∈ cf.support → cf i = π * q := by
      intro i
      by_cases hi : i ∈ cf.support
      · obtain ⟨q, hq⟩ := hπb.trans (hdiv i hi)
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose q hq using hall
    refine ⟨s, hs, z + ∑ i ∈ cf.support, q i • JJ (E i), ?_⟩
    rw [hxe, ← hcf, smul_add, Finset.smul_sum]
    have : ∑ i ∈ cf.support, cf i • JJ (E i) =
        ∑ i ∈ cf.support, (MvPolynomial.C π : MvPolynomial σ V) • q i • JJ (E i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hq i hi, mul_smul, smulVP π]
    rw [this]
    abel
  · exfalso
    obtain ⟨c, hc⟩ : cf i0 ∣ π := (hchain (cf i0) π).resolve_right hπb
    have hcu : ¬ IsUnit c := by
      rintro ⟨u, rfl⟩
      exact hπb ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    have hb0 : cf i0 ≠ 0 := by
      intro h
      exact hπb (h ▸ dvd_zero π)
    have hall : ∀ i, ∃ μ : V, i ∈ cf.support → cf i = cf i0 * μ := by
      intro i
      by_cases hi : i ∈ cf.support
      · obtain ⟨μ, hμ⟩ := hdiv i hi
        exact ⟨μ, fun _ => hμ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose μ hμ using hall
    have hμ0 : μ i0 = 1 := by
      have := hμ i0 hi0
      exact mul_left_cancel₀ hb0 (by rw [← this, mul_one])
    let x' : Fin n → MvPolynomial σ V := ∑ i ∈ cf.support, μ i • JJ (E i)
    have hbx' : (MvPolynomial.C (cf i0) : MvPolynomial σ V) • x' = e := by
      rw [← hcf, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hμ i hi, mul_smul, smulVP (cf i0)]
    have hbx'L : (MvPolynomial.C (cf i0) : MvPolynomial σ V) • x' ∈ 𝔏 := by
      have : e = x - s - (MvPolynomial.C π : MvPolynomial σ V) • z := by rw [hxe]; abel
      rw [hbx', this]
      exact sub_mem (sub_mem hx (span_le.2 (fun γ hγ => hΓ γ (Finset.mem_coe.1 hγ)) hs)) (h1 z)
    have hx'mem := h2 (cf i0) c hc.symm hcu x' hbx'L
    -- functional
    let ρ : (Fin n → MvPolynomial σ V0) →+ IsLocalRing.ResidueField V0 :=
      (B.coord i0).toAddMonoidHom.comp W0.mkQ.toAddMonoidHom
    have hρ_apply : ∀ y, ρ y = B.coord i0 (W0.mkQ y) := fun y => rfl
    have hρ : ∀ (c : V0) (y : Fin n → MvPolynomial σ V0),
        ρ (c • y) = IsLocalRing.residue V0 c * ρ y := by
      intro c y
      rw [hρ_apply, hρ_apply, map_smul, ← hres, map_smul, smul_eq_mul]
    let ι : IsLocalRing.ResidueField V0 →+* V ⧸ IsLocalRing.maximalIdeal V :=
      Ideal.quotientMap (IsLocalRing.maximalIdeal V) j (fun c hc => hjm c hc)
    have hι : ∀ c, ι (IsLocalRing.residue V0 c) = Ideal.Quotient.mk _ (j c) := fun c => rfl
    obtain ⟨ρV, hρV⟩ := exists_functional j n (IsLocalRing.ResidueField V0)
      (IsLocalRing.residue V0) ι hι ρ hρ
    have hρE : ∀ i, ρV (JJ (E i)) = if i = i0 then 1 else 0 := by
      intro i
      rw [hJJ, hρV, hρ_apply, hE, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      split_ifs <;> simp
    have hsmulq : ∀ (c : V) (q : V ⧸ IsLocalRing.maximalIdeal V),
        c • q = Ideal.Quotient.mk _ c * q := fun c q => by
      rw [Algebra.smul_def]; rfl
    have v1 : ρV x' = 1 := by
      rw [map_sum, Finset.sum_eq_single i0]
      · rw [map_smul, hρE, if_pos rfl, hμ0, one_smul]
      · intro i _ hi
        rw [map_smul, hρE, if_neg hi, smul_zero]
      · intro h; exact absurd hi0 h
    have v3 : ∀ w : Fin n → MvPolynomial σ V,
        (∀ a, w a ∈ Ideal.map (MvPolynomial.C : V →+* MvPolynomial σ V) (IsLocalRing.maximalIdeal V)) → ρV w = 0 := by
      intro w hw
      rw [← Finset.univ_sum_single w, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsupp := MvPolynomial.support_sum_monomial_coeff (w a)
      have e1 : (Pi.single a (w a) : Fin n → MvPolynomial σ V) =
          ∑ u ∈ (w a).support, (MvPolynomial.coeff u (w a)) •
            (Pi.single a (MvPolynomial.monomial u 1) : Fin n → MvPolynomial σ V) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          exact hsupp.symm
        · simp [Finset.sum_apply, hb]
      rw [e1, map_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [map_smul, hsmulq, Ideal.Quotient.eq_zero_iff_mem.2
        (MvPolynomial.mem_map_C_iff.1 (hw a) u), zero_mul]
    have v2 : ∀ t ∈ SΓ, ∀ h : MvPolynomial σ V, ρV (h • t) = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem γ hγ =>
        intro h
        have hγ' : JJ (G0 ⟨γ, Finset.mem_coe.1 hγ⟩) = γ := by rw [hJJ]; exact hG0 _
        induction h using MvPolynomial.induction_on' with
        | monomial u c =>
          have e2 : (MvPolynomial.monomial u c : MvPolynomial σ V) • γ =
              c • JJ ((MvPolynomial.monomial u (1 : V0)) • G0 ⟨γ, Finset.mem_coe.1 hγ⟩) := by
            rw [JJ_smulP0, hγ', MvPolynomial.map_monomial, map_one, smulVP, smul_smul,
              MvPolynomial.C_mul_monomial, mul_one]
          have hin : (MvPolynomial.monomial u (1 : V0)) • G0 ⟨γ, Finset.mem_coe.1 hγ⟩ ∈ W0 :=
            mem_sup_left (smul_mem S0 _ (subset_span ⟨_, rfl⟩))
          have hq0 : W0.mkQ ((MvPolynomial.monomial u (1 : V0)) •
              G0 ⟨γ, Finset.mem_coe.1 hγ⟩) = 0 :=
            (Submodule.Quotient.mk_eq_zero W0).2 hin
          rw [e2, map_smul, hJJ, hρV, hρ_apply, hq0, map_zero, map_zero, smul_zero]
        | add p q hp hq => rw [add_smul, map_add, hp, hq, add_zero]
      | zero => intro h; rw [smul_zero, map_zero]
      | add u v _ _ hu hv => intro h; rw [smul_add, map_add, hu h, hv h, add_zero]
      | smul c u _ hu => intro h; rw [smul_smul]; exact hu _
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Submodule.mem_sup.1 hx'mem
    have hz1 : ρV t1 = 0 := by simpa using v2 t1 ht1 1
    have hz2 : ρV t2 = 0 := by
      apply v3
      intro a
      refine Submodule.smul_induction_on ht2 ?_ ?_
      · intro r hr y _
        exact Ideal.mul_mem_right _ _ hr
      · intro u v hu hv
        exact Ideal.add_mem _ hu hv
    have : ρV x' = 0 := by rw [← ht12, map_add, hz1, hz2, add_zero]
    rw [v1] at this
    exact one_ne_zero this


theorem single_decomp {R : Type} [CommRing R] (n : ℕ) (v : Fin n → R) :
    v = ∑ a, v a • (Pi.single a 1 : Fin n → R) := by
  classical
  funext b; simp [Finset.sum_apply, Pi.single_apply]

set_option maxHeartbeats 3200000 in
theorem key_poly
    {V Rr : Type} [CommRing V] [IsDomain V] [IsLocalRing V] [CommRing Rr]
    (hchain : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (π : V) (hR2 : ∀ a : V, ¬ IsUnit a → ∃ M : ℕ, π ∣ a ^ M)
    (g : V →+* Rr) (N : ℕ) (θ0 : MvPolynomial (Fin N) V →+* Rr)
    (hθC : ∀ c, θ0 (MvPolynomial.C c) = g c)
    (hfrac : ∀ r : Rr, ∃ f w : MvPolynomial (Fin N) V, IsUnit (θ0 w) ∧ r * θ0 w = θ0 f)
    (n : ℕ) (L : Submodule Rr (Fin n → Rr))
    (hL1 : ∀ y : Fin n → Rr, g π • y ∈ L)
    (hL2 : ∀ b c : V, b * c = π → ∀ y : Fin n → Rr, g b • y ∈ L →
      ∃ z : Fin n → Rr, y - g c • z ∈ L) :
    ∃ L' : Submodule Rr (Fin n → Rr), L' ≤ L ∧ L'.FG ∧
      ∀ x ∈ L, ∃ y ∈ L', ∃ z : Fin n → Rr, x = y + g π • z := by
  classical
  let m : Ideal V := IsLocalRing.maximalIdeal V
  let mP : Ideal (MvPolynomial (Fin N) V) :=
    m.map (MvPolynomial.C : V →+* MvPolynomial (Fin N) V)
  let Θ0 : (Fin n → MvPolynomial (Fin N) V) →+ (Fin n → Rr) :=
    θ0.toAddMonoidHom.compLeft (Fin n)
  have Θ0_smul : ∀ (f : MvPolynomial (Fin N) V) (y : Fin n → MvPolynomial (Fin N) V),
      Θ0 (f • y) = θ0 f • Θ0 y := by
    intro f y; funext a
    show θ0 (f * y a) = θ0 f * θ0 (y a)
    rw [map_mul]
  let 𝔐 : Submodule Rr (Fin n → Rr) :=
    span Rr {e | ∃ c ∈ m, ∃ η : Fin n → Rr, e = g c • η}
  have D0 : ∀ η : Fin n → Rr, ∃ (w : MvPolynomial (Fin N) V)
      (y : Fin n → MvPolynomial (Fin N) V), IsUnit (θ0 w) ∧ θ0 w • η = Θ0 y := by
    intro η
    have aux : ∀ s : Finset (Fin n), ∃ w : MvPolynomial (Fin N) V, IsUnit (θ0 w) ∧
        ∀ a ∈ s, ∃ f : MvPolynomial (Fin N) V, θ0 w * η a = θ0 f := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by simp, by simp⟩
      | insert a s _ ih =>
        obtain ⟨w, hw, hws⟩ := ih
        obtain ⟨fa, wa, hwa, hfa⟩ := hfrac (η a)
        refine ⟨w * wa, by rw [map_mul]; exact hw.mul hwa, ?_⟩
        intro b hb
        rcases Finset.mem_insert.1 hb with hba | hb
        · subst hba
          exact ⟨w * fa, by rw [map_mul, map_mul, ← hfa]; ring⟩
        · obtain ⟨f, hf⟩ := hws b hb
          exact ⟨wa * f, by rw [map_mul, map_mul, ← hf]; ring⟩
    obtain ⟨w, hw, hws⟩ := aux Finset.univ
    choose y hy using fun a => hws a (Finset.mem_univ a)
    refine ⟨w, y, hw, ?_⟩
    funext a
    show θ0 w * η a = θ0 (y a)
    exact hy a
  have D1 : ∀ e ∈ 𝔐, ∃ (w : MvPolynomial (Fin N) V) (y : Fin n → MvPolynomial (Fin N) V),
      IsUnit (θ0 w) ∧ (∀ a, y a ∈ mP) ∧ θ0 w • e = Θ0 y := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨c, hc, η, rfl⟩ := he
      obtain ⟨w, y, hw, hy⟩ := D0 η
      refine ⟨w, (MvPolynomial.C c : MvPolynomial (Fin N) V) • y, hw, ?_, ?_⟩
      · intro a
        show MvPolynomial.C c * y a ∈ mP
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc)
      · rw [Θ0_smul, hθC, ← hy, smul_comm]
    | zero => exact ⟨1, 0, by simp, fun a => Ideal.zero_mem _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨w1, y1, hw1, hy1, e1⟩ := hu
      obtain ⟨w2, y2, hw2, hy2, e2⟩ := hv
      refine ⟨w1 * w2, w2 • y1 + w1 • y2, by rw [map_mul]; exact hw1.mul hw2, ?_, ?_⟩
      · intro a
        show w2 * y1 a + w1 * y2 a ∈ mP
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hy1 a)) (Ideal.mul_mem_left _ _ (hy2 a))
      · rw [map_add, Θ0_smul, Θ0_smul, ← e1, ← e2, map_mul, smul_add, smul_smul, smul_smul,
          mul_comm (θ0 w2) (θ0 w1)]
    | smul r u _ hu =>
      obtain ⟨w1, y1, hw1, hy1, e1⟩ := hu
      obtain ⟨fr, wr, hwr, hfr⟩ := hfrac r
      refine ⟨w1 * wr, fr • y1, by rw [map_mul]; exact hw1.mul hwr, ?_, ?_⟩
      · intro a
        show fr * y1 a ∈ mP
        exact Ideal.mul_mem_left _ _ (hy1 a)
      · rw [Θ0_smul, ← e1, ← hfr, map_mul, smul_smul, smul_smul]
        congr 1; ring
  let Λ1 : Submodule (MvPolynomial (Fin N) V) (Fin n → MvPolynomial (Fin N) V) :=
    { carrier := {y | Θ0 y ∈ L ⊔ 𝔐}
      zero_mem' := by
        show Θ0 0 ∈ L ⊔ 𝔐
        rw [map_zero]; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        show Θ0 (a + b) ∈ L ⊔ 𝔐
        rw [map_add]; exact add_mem ha hb
      smul_mem' := fun f y hy => by
        show Θ0 (f • y) ∈ L ⊔ 𝔐
        rw [Θ0_smul]; exact smul_mem _ _ hy }
  have hΛ1 : ∀ y, y ∈ Λ1 ↔ Θ0 y ∈ L ⊔ 𝔐 := fun y => Iff.rfl
  let red : MvPolynomial (Fin N) V →+* MvPolynomial (Fin N) (IsLocalRing.ResidueField V) :=
    MvPolynomial.map (IsLocalRing.residue V)
  let Red : (Fin n → MvPolynomial (Fin N) V) →+
      (Fin n → MvPolynomial (Fin N) (IsLocalRing.ResidueField V)) :=
    red.toAddMonoidHom.compLeft (Fin n)
  have Red_smul : ∀ (f : MvPolynomial (Fin N) V) (y : Fin n → MvPolynomial (Fin N) V),
      Red (f • y) = red f • Red y := by
    intro f y; funext a
    show red (f * y a) = red f * red (y a)
    rw [map_mul]
  have hredker : ∀ f : MvPolynomial (Fin N) V, red f = 0 → f ∈ mP := by
    intro f hf
    have h : f ∈ RingHom.ker red := hf
    rw [MvPolynomial.ker_map, IsLocalRing.ker_residue] at h
    exact h
  have hfg : (span (MvPolynomial (Fin N) (IsLocalRing.ResidueField V))
      (Red '' (Λ1 : Set (Fin n → MvPolynomial (Fin N) V)))).FG :=
    IsNoetherian.noetherian _
  obtain ⟨T', hT'sub, hT'span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hgen' : ∀ t : {t // t ∈ T'}, ∃ y : Fin n → MvPolynomial (Fin N) V,
      y ∈ Λ1 ∧ Red y = t.1 := by
    intro t
    obtain ⟨y, hy, hyt⟩ := hT'sub (Finset.mem_coe.2 t.2)
    exact ⟨y, hy, hyt⟩
  choose gen hgenΛ hgenR using hgen'
  have S1 : ∀ y ∈ Λ1, ∃ f : {t // t ∈ T'} → MvPolynomial (Fin N) V,
      ∀ a, (y - ∑ t, f t • gen t) a ∈ mP := by
    intro y hy
    have hmem : Red y ∈ span (MvPolynomial (Fin N) (IsLocalRing.ResidueField V))
        (T' : Set (Fin n → MvPolynomial (Fin N) (IsLocalRing.ResidueField V))) := by
      rw [← hT'span]; exact subset_span ⟨y, hy, rfl⟩
    have hrange : (T' : Set (Fin n → MvPolynomial (Fin N) (IsLocalRing.ResidueField V))) =
        Set.range (fun t : {t // t ∈ T'} => t.1) := by
      ext v; simp
    rw [hrange] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    have hsurj : Function.Surjective red :=
      MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
    choose f hf using fun t => hsurj (c t)
    refine ⟨f, fun a => hredker _ ?_⟩
    have h0 : Red (y - ∑ t, f t • gen t) = 0 := by
      rw [map_sub, map_sum, ← hc, sub_eq_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Red_smul, hf, hgenR]
    exact congrFun h0 a
  have D2 : ∀ s : Finset {t // t ∈ T'}, ∃ w : MvPolynomial (Fin N) V, IsUnit (θ0 w) ∧
      ∀ t ∈ s, ∃ G : Fin n → MvPolynomial (Fin N) V, Θ0 G ∈ L ∧
        ∀ a, (G - w • gen t) a ∈ mP := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert t s _ ih =>
      obtain ⟨w, hw, hws⟩ := ih
      obtain ⟨l, hl, e, he, hle⟩ := Submodule.mem_sup.1 ((hΛ1 _).1 (hgenΛ t))
      obtain ⟨wt, yt, hwt, hyt, het⟩ := D1 e he
      refine ⟨w * wt, by rw [map_mul]; exact hw.mul hwt, ?_⟩
      intro t' ht'
      rcases Finset.mem_insert.1 ht' with htt | ht'
      · subst htt
        refine ⟨w • (wt • gen t' - yt), ?_, ?_⟩
        · rw [Θ0_smul, map_sub, Θ0_smul, ← het, ← hle, smul_add, add_sub_cancel_right]
          exact smul_mem _ _ (smul_mem _ _ hl)
        · intro a
          have h3 : (w • (wt • gen t' - yt) - (w * wt) • gen t') a = - (w * yt a) := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h3]
          exact neg_mem (Ideal.mul_mem_left _ _ (hyt a))
      · obtain ⟨G, hG, hGa⟩ := hws t' ht'
        refine ⟨wt • G, by rw [Θ0_smul]; exact smul_mem _ _ hG, ?_⟩
        intro a
        have h3 : (wt • G - (w * wt) • gen t') a = wt * (G - w • gen t') a := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h3]
        exact Ideal.mul_mem_left _ _ (hGa a)
  obtain ⟨w, hw, hG⟩ := D2 Finset.univ
  choose Gt hGtL hGtm using fun t => hG t (Finset.mem_univ t)
  have hwinv : θ0 w * (↑hw.unit⁻¹ : Rr) = 1 := IsUnit.mul_val_inv hw
  let ιP : MvPolynomial (Fin N) V →+* MvPolynomial (Option (Fin N)) V :=
    (MvPolynomial.rename (some : Fin N → Option (Fin N))).toRingHom
  let Y : MvPolynomial (Option (Fin N)) V := MvPolynomial.X none
  let θ : MvPolynomial (Option (Fin N)) V →+* Rr :=
    MvPolynomial.eval₂Hom g
      (fun o => Option.elim o (↑hw.unit⁻¹ : Rr) (fun i => θ0 (MvPolynomial.X i)))
  have hθC' : ∀ c, θ (MvPolynomial.C c) = g c := fun c => by simp [θ]
  have hθY : θ Y = (↑hw.unit⁻¹ : Rr) := by simp [θ, Y]
  have hθι : ∀ f, θ (ιP f) = θ0 f := by
    intro f
    have h : θ.comp ιP = θ0 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ιP, θ, hθC]
      · intro i; simp [ιP, θ]
    exact RingHom.congr_fun h f
  let q : MvPolynomial (Option (Fin N)) V := ιP w * Y - 1
  have hθq : θ q = 0 := by
    show θ (ιP w * Y - 1) = 0
    rw [map_sub, map_mul, hθι, hθY, map_one, hwinv, sub_self]
  let Iq : Ideal (MvPolynomial (Option (Fin N)) V) := Ideal.span {q}
  let mk := Ideal.Quotient.mk Iq
  have hYw : mk (ιP w) * mk Y = 1 := by
    have h : mk (ιP w * Y - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self q)
    rw [map_sub, map_mul, map_one] at h
    exact sub_eq_zero.1 h
  have hpow : ∀ k : ℕ, mk Y ^ k * mk (ιP w) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_comm, hYw, one_pow]
  have F : ∀ f : MvPolynomial (Option (Fin N)) V, ∃ (D : ℕ) (fb : MvPolynomial (Fin N) V),
      mk f = mk Y ^ D * mk (ιP fb) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, MvPolynomial.C a, by simp [ιP]⟩
    | add p r hp hr =>
      obtain ⟨D1, pb, hp⟩ := hp
      obtain ⟨D2, rb, hr⟩ := hr
      refine ⟨D1 + D2, w ^ D2 * pb + w ^ D1 * rb, ?_⟩
      rw [map_add, hp, hr]
      simp only [map_add, map_mul, map_pow]
      have e1 : mk Y ^ (D1 + D2) * (mk (ιP w) ^ D2 * mk (ιP pb) + mk (ιP w) ^ D1 * mk (ιP rb))
          = mk Y ^ D1 * mk (ιP pb) * (mk Y ^ D2 * mk (ιP w) ^ D2)
            + mk Y ^ D2 * mk (ιP rb) * (mk Y ^ D1 * mk (ιP w) ^ D1) := by ring
      rw [e1, hpow, hpow, mul_one, mul_one]
    | mul_X p o hp =>
      obtain ⟨D, pb, hp⟩ := hp
      cases o with
      | none =>
        refine ⟨D + 1, pb, ?_⟩
        show mk (p * Y) = mk Y ^ (D + 1) * mk (ιP pb)
        rw [map_mul, hp, pow_succ]; ring
      | some i =>
        refine ⟨D, pb * MvPolynomial.X i, ?_⟩
        have h : ιP (MvPolynomial.X i) = MvPolynomial.X (some i) := by simp [ιP]
        rw [map_mul, hp, map_mul, map_mul, h]; ring
  have Fraise : ∀ (f : MvPolynomial (Option (Fin N)) V) (D : ℕ) (fb : MvPolynomial (Fin N) V)
      (e : ℕ), mk f = mk Y ^ D * mk (ιP fb) →
      mk f = mk Y ^ (D + e) * mk (ιP (w ^ e * fb)) := by
    intro f D fb e h
    rw [h]
    simp only [map_mul, map_pow]
    have e1 : mk Y ^ (D + e) * (mk (ιP w) ^ e * mk (ιP fb))
        = mk Y ^ D * mk (ιP fb) * (mk Y ^ e * mk (ιP w) ^ e) := by ring
    rw [e1, hpow, mul_one]
  have Fvec : ∀ y : Fin n → MvPolynomial (Option (Fin N)) V, ∃ (D : ℕ)
      (yb : Fin n → MvPolynomial (Fin N) V), ∀ a, mk (y a) = mk Y ^ D * mk (ιP (yb a)) := by
    intro y
    choose Da fa hfa using fun a => F (y a)
    refine ⟨∑ a, Da a, fun a => w ^ (∑ b, Da b - Da a) * fa a, fun a => ?_⟩
    have hle : Da a ≤ ∑ b, Da b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h := Fraise (y a) (Da a) (fa a) (∑ b, Da b - Da a) (hfa a)
    rwa [Nat.add_sub_cancel' hle] at h
  let IP : (Fin n → MvPolynomial (Fin N) V) →+ (Fin n → MvPolynomial (Option (Fin N)) V) :=
    ιP.toAddMonoidHom.compLeft (Fin n)
  let Θ : (Fin n → MvPolynomial (Option (Fin N)) V) →+ (Fin n → Rr) :=
    θ.toAddMonoidHom.compLeft (Fin n)
  have Θ_smul : ∀ (f : MvPolynomial (Option (Fin N)) V)
      (y : Fin n → MvPolynomial (Option (Fin N)) V), Θ (f • y) = θ f • Θ y := by
    intro f y; funext a
    show θ (f * y a) = θ f * θ (y a)
    rw [map_mul]
  have IP_smul : ∀ (f : MvPolynomial (Fin N) V) (y : Fin n → MvPolynomial (Fin N) V),
      IP (f • y) = ιP f • IP y := by
    intro f y; funext a
    show ιP (f * y a) = ιP f * ιP (y a)
    rw [map_mul]
  have hΘIP : ∀ y, Θ (IP y) = Θ0 y := by
    intro y; funext a
    show θ (ιP (y a)) = θ0 (y a)
    exact hθι _
  let mP' : Ideal (MvPolynomial (Option (Fin N)) V) :=
    m.map (MvPolynomial.C : V →+* MvPolynomial (Option (Fin N)) V)
  let Γ : Finset (Fin n → MvPolynomial (Option (Fin N)) V) :=
    (Finset.univ.image fun t : {t // t ∈ T'} => Y • IP (Gt t)) ∪
    (Finset.univ.image fun a : Fin n =>
      q • (Pi.single a 1 : Fin n → MvPolynomial (Option (Fin N)) V))
  let 𝔖 : Submodule (MvPolynomial (Option (Fin N)) V) (Fin n → MvPolynomial (Option (Fin N)) V) :=
    span (MvPolynomial (Option (Fin N)) V)
      (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V)) ⊔
      mP' • (⊤ : Submodule (MvPolynomial (Option (Fin N)) V)
        (Fin n → MvPolynomial (Option (Fin N)) V))
  have H1 : ∀ v : Fin n → MvPolynomial (Option (Fin N)) V, (∀ a, v a ∈ mP') →
      v ∈ mP' • (⊤ : Submodule (MvPolynomial (Option (Fin N)) V)
        (Fin n → MvPolynomial (Option (Fin N)) V)) := by
    intro v hv
    rw [single_decomp n v]
    exact sum_mem fun a _ => Submodule.smul_mem_smul (hv a) mem_top
  have H2 : ∀ v : Fin n → MvPolynomial (Option (Fin N)) V, (∀ a, mk (v a) = 0) →
      v ∈ span (MvPolynomial (Option (Fin N)) V)
        (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V)) := by
    intro v hv
    rw [single_decomp n v]
    refine sum_mem fun a _ => ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 (hv a))
    rw [← hc, mul_smul]
    refine smul_mem _ _ (subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have H3 : ∀ f ∈ mP, ιP f ∈ mP' := by
    intro f hf
    have h := Ideal.mem_map_of_mem ιP hf
    rw [Ideal.map_map] at h
    have hcomp : ιP.comp (MvPolynomial.C : V →+* MvPolynomial (Fin N) V) =
        (MvPolynomial.C : V →+* MvPolynomial (Option (Fin N)) V) := by
      ext c; simp [ιP]
    rw [hcomp] at h
    exact h
  have hθeq : ∀ f f' : MvPolynomial (Option (Fin N)) V, mk f = mk f' → θ f = θ f' := by
    intro f f' h
    have h1 : f - f' ∈ Iq := Ideal.Quotient.eq.1 h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : θ (f - f') = 0 := by rw [← hc, map_mul, hθq, mul_zero]
    rwa [map_sub, sub_eq_zero] at h2
  have star : ∀ y : Fin n → MvPolynomial (Option (Fin N)) V, Θ y ∈ L ⊔ 𝔐 → y ∈ 𝔖 := by
    intro y hy
    obtain ⟨D, yb, hyb⟩ := Fvec y
    have hΘ0yb : Θ0 yb = (θ0 w) ^ D • Θ y := by
      funext a
      have h := hθeq (y a) (Y ^ D * ιP (yb a)) (by rw [hyb a, map_mul, map_pow])
      show θ0 (yb a) = (θ0 w) ^ D * θ (y a)
      rw [h, map_mul, map_pow, hθY, hθι, ← mul_assoc, ← mul_pow, hwinv, one_pow, one_mul]
    have hybΛ : yb ∈ Λ1 := by
      rw [hΛ1, hΘ0yb]; exact smul_mem _ _ hy
    obtain ⟨f, hf⟩ := S1 yb hybΛ
    have hgenS : ∀ t, IP (gen t) ∈ 𝔖 := by
      intro t
      have hid : IP (gen t) = Y • IP (Gt t) - Y • IP (Gt t - w • gen t) - q • IP (gen t) := by
        funext a
        show ιP (gen t a) = Y * ιP (Gt t a) - Y * ιP (Gt t a - w * gen t a)
          - (ιP w * Y - 1) * ιP (gen t a)
        rw [map_sub, map_mul]; ring
      rw [hid]
      refine sub_mem (sub_mem (mem_sup_left (subset_span ?_)) (mem_sup_right ?_))
        (mem_sup_left ?_)
      · exact Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨t, Finset.mem_univ t, rfl⟩))
      · exact smul_mem _ _ (H1 _ fun a => H3 _ (hGtm t a))
      · refine H2 _ fun a => ?_
        show mk (q * ιP (gen t a)) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self q), zero_mul]
    have hrS : IP (yb - ∑ t, f t • gen t) ∈ 𝔖 :=
      mem_sup_right (H1 _ fun a => H3 _ (hf a))
    have hybS : IP yb ∈ 𝔖 := by
      have h : IP yb = IP (yb - ∑ t, f t • gen t) + ∑ t, ιP (f t) • IP (gen t) := by
        rw [map_sub, map_sum]
        simp only [IP_smul]
        abel
      rw [h]
      exact add_mem hrS (sum_mem fun t _ => smul_mem _ _ (hgenS t))
    have hdiff : y - (Y ^ D) • IP yb ∈ 𝔖 := mem_sup_left (H2 _ fun a => by
      show mk (y a - Y ^ D * ιP (yb a)) = 0
      rw [map_sub, hyb a, map_mul, map_pow, sub_self])
    have h : y = (y - (Y ^ D) • IP yb) + (Y ^ D) • IP yb := by abel
    rw [h]
    exact add_mem hdiff (smul_mem _ _ hybS)
  let 𝔏 : Submodule (MvPolynomial (Option (Fin N)) V)
      (Fin n → MvPolynomial (Option (Fin N)) V) :=
    { carrier := {y | Θ y ∈ L}
      zero_mem' := by
        show Θ 0 ∈ L
        rw [map_zero]; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        show Θ (a + b) ∈ L
        rw [map_add]; exact add_mem ha hb
      smul_mem' := fun f y hy => by
        show Θ (f • y) ∈ L
        rw [Θ_smul]; exact smul_mem _ _ hy }
  have h𝔏 : ∀ y, y ∈ 𝔏 ↔ Θ y ∈ L := fun y => Iff.rfl
  have hΓL : ∀ γ ∈ Γ, γ ∈ 𝔏 := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 h
      rw [h𝔏, Θ_smul, hΘIP]; exact smul_mem _ _ (hGtL t)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h
      rw [h𝔏, Θ_smul, hθq, zero_smul]; exact zero_mem _
  have h1 : ∀ y : Fin n → MvPolynomial (Option (Fin N)) V,
      (MvPolynomial.C π : MvPolynomial (Option (Fin N)) V) • y ∈ 𝔏 := fun y => by
    rw [h𝔏, Θ_smul, hθC']; exact hL1 _
  have h2 : ∀ b c : V, b * c = π → ¬ IsUnit c →
      ∀ y : Fin n → MvPolynomial (Option (Fin N)) V,
      (MvPolynomial.C b : MvPolynomial (Option (Fin N)) V) • y ∈ 𝔏 →
      y ∈ span (MvPolynomial (Option (Fin N)) V)
        (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V)) ⊔
        (Ideal.map (MvPolynomial.C : V →+* MvPolynomial (Option (Fin N)) V)
          (IsLocalRing.maximalIdeal V)) •
          (⊤ : Submodule (MvPolynomial (Option (Fin N)) V)
            (Fin n → MvPolynomial (Option (Fin N)) V)) := by
    intro b c hbc hcu y hy
    have hy' : g b • Θ y ∈ L := by
      have h := (h𝔏 _).1 hy
      rwa [Θ_smul, hθC'] at h
    obtain ⟨z, hz⟩ := hL2 b c hbc (Θ y) hy'
    apply star
    have h : Θ y = (Θ y - g c • z) + g c • z := by abel
    rw [h]
    exact add_mem (mem_sup_left hz) (mem_sup_right
      (subset_span ⟨c, (IsLocalRing.mem_maximalIdeal c).2 hcu, z, rfl⟩))
  have hart := art hchain π hR2 n 𝔏 Γ hΓL h1 h2
  refine ⟨span Rr (Θ '' (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V))), ?_, ?_, ?_⟩
  · rw [span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact (h𝔏 _).1 (hΓL γ (Finset.mem_coe.1 hγ))
  · exact Submodule.fg_span ((Finset.finite_toSet Γ).image _)
  · intro x hx
    obtain ⟨w', y, hw', hy⟩ := D0 x
    have hIP : IP y ∈ 𝔏 := by
      rw [h𝔏, hΘIP, ← hy]; exact smul_mem _ _ hx
    have hΘspan : ∀ s' ∈ span (MvPolynomial (Option (Fin N)) V)
        (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V)),
        Θ s' ∈ span Rr (Θ '' (Γ : Set (Fin n → MvPolynomial (Option (Fin N)) V))) := by
      intro s' hs'
      induction hs' using Submodule.span_induction with
      | mem γ hγ => exact subset_span ⟨γ, hγ, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | smul c u _ hu => rw [Θ_smul]; exact smul_mem _ _ hu
    obtain ⟨s, hs, z, hsz⟩ := hart (IP y) hIP
    have hΘs := hΘspan s hs
    have e1 : θ0 w' • x = Θ s + g π • Θ z := by
      rw [hy, ← hΘIP, hsz, map_add, Θ_smul, hθC']
    refine ⟨(↑hw'.unit⁻¹ : Rr) • Θ s, smul_mem _ _ hΘs, (↑hw'.unit⁻¹ : Rr) • Θ z, ?_⟩
    have e2 : x = (↑hw'.unit⁻¹ : Rr) • (θ0 w' • x) := by
      rw [smul_smul, IsUnit.val_inv_mul hw', one_smul]
    rw [e2, e1, smul_add, smul_comm (↑hw'.unit⁻¹ : Rr) (g π)]


theorem completion_facts {R : Type} [CommRing R] (t : R) (ht : ∀ r : R, t * r = 0 → r = 0) :
    IsAdicComplete (Ideal.span {algebraMap R (AdicCompletion (Ideal.span {t}) R) t})
      (AdicCompletion (Ideal.span {t}) R) ∧
    (∀ x : AdicCompletion (Ideal.span {t}) R, ∃ r : R,
      ∃ x' : AdicCompletion (Ideal.span {t}) R,
      x = algebraMap R (AdicCompletion (Ideal.span {t}) R) r +
        algebraMap R (AdicCompletion (Ideal.span {t}) R) t * x') ∧
    (∀ x : AdicCompletion (Ideal.span {t}) R,
      algebraMap R (AdicCompletion (Ideal.span {t}) R) t * x = 0 → x = 0) := by
  have hfg : (Ideal.span {t} : Ideal R).FG := ⟨{t}, by simp⟩
  have ho : ∀ r : R, algebraMap R (AdicCompletion (Ideal.span {t}) R) r =
      AdicCompletion.of (Ideal.span {t}) R r := fun r => rfl
  have hcomp : IsAdicComplete (Ideal.span {algebraMap R (AdicCompletion (Ideal.span {t}) R) t})
      (AdicCompletion (Ideal.span {t}) R) := by
    have h1 : IsAdicComplete (Ideal.span {t}) (AdicCompletion (Ideal.span {t}) R) :=
      AdicCompletion.isAdicComplete hfg
    have h2 := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (Ideal.span {t}) R)
      (Ideal.span {t}) (AdicCompletion (Ideal.span {t}) R)).2 h1
    rwa [Ideal.map_span, Set.image_singleton] at h2
  have hdense : ∀ x : AdicCompletion (Ideal.span {t}) R, ∃ r : R,
      ∃ x' : AdicCompletion (Ideal.span {t}) R,
      x = algebraMap R (AdicCompletion (Ideal.span {t}) R) r +
        algebraMap R (AdicCompletion (Ideal.span {t}) R) t * x' := by
    intro x
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (Ideal.span {t}) R 1 x)
    have hmem : x - AdicCompletion.of (Ideal.span {t}) R r ∈
        ((Ideal.span {t}) ^ 1 • ⊤ : Submodule R (AdicCompletion (Ideal.span {t}) R)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub,
        AdicCompletion.eval_of, hr, sub_self]
    rw [pow_one, Submodule.ideal_span_singleton_smul] at hmem
    obtain ⟨x', _, hx'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hmem
    refine ⟨r, x', ?_⟩
    rw [ho, ← Algebra.smul_def, hx']
    abel
  refine ⟨hcomp, hdense, ?_⟩
  intro x hx
  have hpow : ∀ k : ℕ, ∀ s : R, t ^ k * s = 0 → s = 0 := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hs
    | succ k ihk =>
      intro s hs
      exact ht s (ihk (t * s) (by rw [← hs]; ring))
  have hstep : ∀ n : ℕ, ∃ xn : AdicCompletion (Ideal.span {t}) R,
      x = algebraMap R (AdicCompletion (Ideal.span {t}) R) (t ^ n) * xn := by
    intro n
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨xn, hxn⟩ := ih
      obtain ⟨r, x', hrx⟩ := hdense xn
      have h0 : algebraMap R (AdicCompletion (Ideal.span {t}) R) (t ^ (n + 1) * r) =
          - (t ^ (n + 2) • x') := by
        have h := hx
        rw [hxn, hrx] at h
        rw [Algebra.smul_def]
        simp only [map_mul, map_pow] at h ⊢
        linear_combination h
      have h1 : AdicCompletion.eval (Ideal.span {t}) R (n + 2)
          (algebraMap R (AdicCompletion (Ideal.span {t}) R) (t ^ (n + 1) * r)) = 0 := by
        rw [h0, map_neg, neg_eq_zero, ← LinearMap.mem_ker,
          ← AdicCompletion.pow_smul_top_eq_ker_eval hfg]
        exact Submodule.smul_mem_smul
          (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) _) mem_top
      rw [ho, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      have h2 : t ^ (n + 1) * r ∈ (Ideal.span {t}) ^ (n + 2) := by simpa using h1
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
      obtain ⟨c, hc⟩ := h2
      have hr : r = t * c := by
        have h3 : t ^ (n + 1) * (r - t * c) = 0 := by rw [mul_sub, hc]; ring
        exact sub_eq_zero.1 (hpow _ _ h3)
      refine ⟨algebraMap R _ c + x', ?_⟩
      rw [hxn, hrx, hr]
      simp only [map_mul, map_pow]
      ring
  have hH : IsHausdorff (Ideal.span {algebraMap R (AdicCompletion (Ideal.span {t}) R) t})
      (AdicCompletion (Ideal.span {t}) R) := hcomp.toIsHausdorff
  apply IsHausdorff.haus hH
  intro n
  rw [SModEq.sub_mem, sub_zero]
  obtain ⟨xn, hxn⟩ := hstep n
  rw [hxn, map_pow]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) mem_top

set_option maxHeartbeats 1600000 in
theorem main_thm (K : Type) [Field K] (v : Valuation K NNReal) (π : v.valuationSubring)
    (hπ0 : 0 < v (π : K)) (hπ1 : v (π : K) < 1)
    (A : Type) [CommRing A] [Algebra v.valuationSubring A] [Algebra.Smooth v.valuationSubring A]
    (p : PrimeSpectrum A)
    (J : Ideal (AdicCompletion (Ideal.span {algebraMap A (Localization.AtPrime p.asIdeal)
      (algebraMap v.valuationSubring A π)}) (Localization.AtPrime p.asIdeal)))
    (hJ : J.FG) : Module.FinitePresentation
      (AdicCompletion (Ideal.span {algebraMap A (Localization.AtPrime p.asIdeal)
      (algebraMap v.valuationSubring A π)}) (Localization.AtPrime p.asIdeal)) J := by
  classical
  have hπne : (π : K) ≠ 0 := fun h => by rw [h, map_zero] at hπ0; exact lt_irrefl _ hπ0
  have hπ0' : π ≠ 0 := fun h => hπne (by rw [h]; rfl)
  have hval : ∀ a : v.valuationSubring, ¬ IsUnit a → v (a : K) < 1 := by
    intro a ha
    have hle : v (a : K) ≤ 1 := (Valuation.mem_valuationSubring_iff v _).1 a.2
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply ha
      have hne : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
      have hinv : (a : K)⁻¹ ∈ v.valuationSubring := by
        rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (⟨(a : K)⁻¹, hinv⟩ : v.valuationSubring)
        (Subtype.ext (mul_inv_cancel₀ hne))
  have hR2 : ∀ a : v.valuationSubring, ¬ IsUnit a → ∃ M : ℕ, π ∣ a ^ M := by
    intro a ha
    obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one hπ0 (hval a ha)
    have hmem : (a : K) ^ M / (π : K) ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow]
      exact (div_le_one hπ0).2 hM.le
    refine ⟨M, ⟨⟨(a : K) ^ M / (π : K), hmem⟩, ?_⟩⟩
    apply Subtype.ext
    show ((a ^ M : v.valuationSubring) : K) = (π : K) * ((a : K) ^ M / (π : K))
    push_cast
    field_simp
  have hπnu : ¬ IsUnit π := by
    intro hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have h1 : (π : K) * (c : K) = 1 := by
      have := congrArg (fun x : v.valuationSubring => (x : K)) hc
      simpa using this
    have h2 : v (π : K) * v (c : K) = 1 := by rw [← map_mul, h1, map_one]
    have h3 : v (c : K) ≤ 1 := (Valuation.mem_valuationSubring_iff v _).1 c.2
    have h4 : v (π : K) * v (c : K) ≤ v (π : K) * 1 :=
      mul_le_mul_of_nonneg_left h3 zero_le
    rw [h2, mul_one] at h4
    exact absurd hπ1 (not_lt.2 h4)
  have hchain : ∀ a b : v.valuationSubring, a ∣ b ∨ b ∣ a :=
    fun a b => ValuationRing.dvd_total a b
  -- torsion freeness
  have hπA : ∀ a : A, algebraMap v.valuationSubring A π * a = 0 → a = 0 := by
    intro a ha
    have hreg : IsSMulRegular A π :=
      Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hπ0')
    apply hreg
    show π • a = π • (0 : A)
    rw [smul_zero, Algebra.smul_def]; exact ha
  have htR : ∀ r : Localization.AtPrime p.asIdeal,
      algebraMap A (Localization.AtPrime p.asIdeal) (algebraMap v.valuationSubring A π) * r = 0 →
      r = 0 := by
    intro r hr
    have hmemA : algebraMap v.valuationSubring A π ∈ nonZeroDivisors A := by
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun a ha => hπA a ha, fun a ha => hπA a (by rw [mul_comm]; exact ha)⟩
    have hmemR := IsLocalization.map_nonZeroDivisors_le p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) (Submonoid.mem_map_of_mem _ hmemA)
    rw [mem_nonZeroDivisors_iff] at hmemR
    exact hmemR.1 r hr
  obtain ⟨hc, hdense, htf⟩ := completion_facts _ htR
  -- polynomial model
  obtain ⟨N, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType v.valuationSubring A)
  let g : v.valuationSubring →+* Localization.AtPrime p.asIdeal :=
    (algebraMap A (Localization.AtPrime p.asIdeal)).comp (algebraMap v.valuationSubring A)
  let θ0 : MvPolynomial (Fin N) v.valuationSubring →+* Localization.AtPrime p.asIdeal :=
    (algebraMap A (Localization.AtPrime p.asIdeal)).comp f.toRingHom
  have hθC : ∀ c, θ0 (MvPolynomial.C c) = g c := by
    intro c
    show algebraMap A _ (f (MvPolynomial.C c)) = algebraMap A _ (algebraMap _ A c)
    rw [← MvPolynomial.algebraMap_eq, f.commutes]
  have hfrac : ∀ r : Localization.AtPrime p.asIdeal,
      ∃ fa w : MvPolynomial (Fin N) v.valuationSubring, IsUnit (θ0 w) ∧ r * θ0 w = θ0 fa := by
    intro r
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p.asIdeal.primeCompl r
    obtain ⟨fa, hfa⟩ := hf a
    obtain ⟨fw, hfw⟩ := hf s.1
    refine ⟨fa, fw, ?_, ?_⟩
    · show IsUnit (algebraMap A _ (f fw))
      rw [hfw]; exact IsLocalization.map_units _ s
    · show r * algebraMap A _ (f fw) = algebraMap A _ (f fa)
      rw [hfw, hfa]; exact has
  refine coherent_of_key g (algebraMap (Localization.AtPrime p.asIdeal) _) π hR2 htf hdense hc
    ?_ J hJ
  intro n L hL1 hL2
  obtain ⟨L', hL'L, hL'fg, hcov⟩ := key_poly hchain π hR2 g N θ0 hθC hfrac n L hL1 hL2
  exact ⟨π, hπnu, dvd_rfl, L', hL'L, hL'fg, hcov⟩

end OMA428599

theorem OMA.solution : type_of% @OMA.S_mo_428599.main := by
  intro K _ v π hπ0 hπ1 _ A _ _ _ p _ _ R t J hJ
  exact OMA428599.main_thm K v π hπ0 hπ1 A p J hJ
