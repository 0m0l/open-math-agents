import OMAReductions.R_wpc_nakayama_conjecture_R1

/-!
# Commutative Nakayama Theorem (Bass 1963; Mueller 1968)

We prove `OMA.R_wpc_nakayama_conjecture_R1.H1`: if `A` is a commutative finite-dimensional
`k`-algebra admitting an injective `A`-linear map `d₀ : A →ₗ[A] I 0` into a projective-injective
`A`-module `I 0`, then `A` is a direct summand of `I 0` and hence self-injective
(`Module.Injective A A`).

Proof outline:
1. By Fitting's lemma on the finite-dimensional `k`-vector space `A`, if `A` has no nontrivial
   idempotents, then every element of `A` is either a unit or nilpotent.
2. In that local case, picking a nonzero ideal `J` of minimal `k`-dimension yields a nonzero
   socle element `s ∈ J` annihilated by every nilpotent element of `A`.
3. Strong induction on `Module.finrank k A` splits `A` along nontrivial idempotents `e, 1 - e`
   via `LinearMap.finrank_range_add_finrank_ker`, producing a finite list of idempotents
   `L : List A` summing to `1`, each equipped with a nonzero `s` such that every `a ∈ A` either
   admits `v` with `v * (a * e) = e` or satisfies `a * s = 0`.
4. Projectivity of `I 0` provides an `A`-linear embedding `i : I 0 →ₗ[A] (I 0 →₀ A)`. For each
   `e ∈ L`, injectivity of `i ∘ d₀` forces some coordinate `j` of `i (d₀ e)` to fail to annihilate
   `s`, yielding `v` with `(v * e) * (i (d₀ 1) j) = e`. Summing these coordinate projections gives
   an `A`-linear retraction `r : I 0 →ₗ[A] A` of `d₀`, whence `Module.Injective A A`.
-/

namespace OMA.P_wpc_nakayama_conjecture_R1_H1

open OMA.R_wpc_nakayama_conjecture_R1

/- Part 1: Fitting's lemma and socle existence in the indecomposable (local) case. -/

private def lmulK {k A : Type} [Field k] [CommRing A] [Algebra k A] (a : A) : A →ₗ[k] A where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := by simp only [RingHom.id_apply, mul_smul_comm]

private lemma fitting_unit_or_nilpotent {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A]
    (hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (a : A) :
    (∃ v : A, v * a = 1) ∨ (∃ n : ℕ, a ^ n = 0) := by
  let f : ℕ → Submodule k A := fun n => LinearMap.range (lmulK (k := k) (a ^ n))
  have hf_anti : ∀ n : ℕ, f (n + 1) ≤ f n := by
    intro n _ ⟨x, hx⟩
    refine ⟨a * x, ?_⟩
    rw [← hx]
    change a ^ n * (a * x) = a ^ (n + 1) * x
    rw [pow_succ, mul_assoc]
  have hf_anti_le : ∀ {m n : ℕ}, m ≤ n → f n ≤ f m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (hf_anti _).trans ih
  let g : ℕ → ℕ := fun n => Module.finrank k (f n)
  have hg_anti : ∀ {m n : ℕ}, m ≤ n → g n ≤ g m := fun hmn =>
    Submodule.finrank_mono (hf_anti_le hmn)
  have hex : ∃ d : ℕ, ∃ n : ℕ, g n = d := ⟨g 0, 0, rfl⟩
  classical
  let d₀ : ℕ := Nat.find hex
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hmin : ∀ n : ℕ, d₀ ≤ g n := fun n => Nat.find_min' hex ⟨n, rfl⟩
  let M : ℕ := N + 1
  have hM_ge : N ≤ M := Nat.le_succ N
  have h2M_ge : M ≤ 2 * M := by omega
  have hdim_eq : g (2 * M) = g M := by
    have h1 : g (2 * M) ≤ g M := hg_anti h2M_ge
    have h2 : g M ≤ g N := hg_anti hM_ge
    have h3 : d₀ ≤ g (2 * M) := hmin (2 * M)
    omega
  have hrange_eq : f (2 * M) = f M :=
    Submodule.eq_of_le_of_finrank_eq (hf_anti_le h2M_ge) hdim_eq
  have haM_mem : a ^ M ∈ f (2 * M) := by
    rw [hrange_eq]
    exact ⟨1, by change a ^ M * 1 = a ^ M; exact mul_one _⟩
  rcases haM_mem with ⟨b, hb⟩
  change a ^ (2 * M) * b = a ^ M at hb
  let e : A := a ^ M * b
  have he_idem : e * e = e := by
    dsimp [e]
    calc (a ^ M * b) * (a ^ M * b)
        = (a ^ (2 * M) * b) * b := by rw [two_mul, pow_add]; ring
      _ = a ^ M * b := by rw [hb]
  rcases hidem e he_idem with he0 | he1
  · right
    refine ⟨M, ?_⟩
    calc a ^ M = a ^ (2 * M) * b := hb.symm
      _ = a ^ M * e := by dsimp [e]; rw [two_mul, pow_add]; ring
      _ = 0 := by rw [he0, mul_zero]
  · left
    refine ⟨a ^ N * b, ?_⟩
    calc (a ^ N * b) * a = a ^ (N + 1) * b := by rw [pow_succ]; ring
      _ = e := rfl
      _ = 1 := he1

private lemma exists_socle_of_unit_or_nilpotent {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] [Nontrivial A]
    (hloc : ∀ a : A, (∃ v : A, v * a = 1) ∨ (∃ n : ℕ, a ^ n = 0)) :
    ∃ s : A, s ≠ 0 ∧ ∀ a : A, (∃ v : A, v * a = 1) ∨ a * s = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ J : Ideal A, J ≠ ⊥ ∧ Module.finrank k (J.restrictScalars k) = d := by
    refine ⟨Module.finrank k ((⊤ : Ideal A).restrictScalars k), ⊤, ?_, rfl⟩
    intro htop
    have h1 : (1 : A) ∈ (⊥ : Ideal A) := htop ▸ Submodule.mem_top
    exact one_ne_zero (Ideal.mem_bot.mp h1)
  let d₀ : ℕ := Nat.find hex
  obtain ⟨J, hJne, hJdim⟩ := Nat.find_spec hex
  have hmin : ∀ J' : Ideal A, J' ≠ ⊥ → d₀ ≤ Module.finrank k (J'.restrictScalars k) :=
    fun J' hJ' => Nat.find_min' hex ⟨J', hJ', rfl⟩
  have hJ_exists : ∃ s ∈ J, s ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hJne
    ext x
    simp only [Ideal.mem_bot]
    exact ⟨fun hx => hno x hx, fun hx => hx ▸ J.zero_mem⟩
  obtain ⟨s, hsJ, hs0⟩ := hJ_exists
  refine ⟨s, hs0, fun a => ?_⟩
  rcases hloc a with hunit | ⟨n, han⟩
  · exact Or.inl hunit
  · right
    by_contra has0
    let J' : Ideal A := Submodule.map (LinearMap.mulLeft A a) J
    have hJ'le : J' ≤ J := by
      rintro _ ⟨x, hx, rfl⟩
      exact J.mul_mem_left a hx
    have hJ'ne : J' ≠ ⊥ := by
      intro hbot
      have hmem : a * s ∈ (⊥ : Ideal A) := hbot ▸ Submodule.mem_map.mpr ⟨s, hsJ, rfl⟩
      exact has0 (Ideal.mem_bot.mp hmem)
    have hJ'res_le : J'.restrictScalars k ≤ J.restrictScalars k := fun x hx => hJ'le hx
    have hdim_le : Module.finrank k (J'.restrictScalars k) ≤ Module.finrank k (J.restrictScalars k) :=
      Submodule.finrank_mono hJ'res_le
    have hdim_ge : Module.finrank k (J.restrictScalars k) ≤ Module.finrank k (J'.restrictScalars k) := by
      rw [hJdim]
      exact hmin J' hJ'ne
    have hres_eq : J'.restrictScalars k = J.restrictScalars k :=
      Submodule.eq_of_le_of_finrank_eq hJ'res_le (le_antisymm hdim_le hdim_ge)
    have hstep : ∀ x ∈ J, ∃ y ∈ J, a * y = x := by
      intro x hx
      have hx' : x ∈ J' := by
        change x ∈ J'.restrictScalars k
        rw [hres_eq]
        exact hx
      rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
      exact ⟨y, hy, hyx⟩
    have hpow : ∀ m : ℕ, ∀ x ∈ J, ∃ y ∈ J, a ^ m * y = x := by
      intro m
      induction m with
      | zero =>
        intro x hx
        exact ⟨x, hx, by simp⟩
      | succ m ih =>
        intro x hx
        obtain ⟨z, hzJ, hzx⟩ := hstep x hx
        obtain ⟨y, hyJ, hyz⟩ := ih z hzJ
        exact ⟨y, hyJ, by rw [pow_succ', mul_assoc, hyz, hzx]⟩
    obtain ⟨y, _, hy⟩ := hpow n s hsJ
    rw [han, zero_mul] at hy
    exact hs0 hy.symm

/- Part 2: Idempotent corner subalgebra `Corner e = { x : A // e * x = x }`. -/

private structure Corner {A : Type} [CommRing A] (e : A) where
  val : A
  mul_eq : e * val = val

private lemma Corner.ext {A : Type} [CommRing A] {e : A} {x y : Corner e}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private def cornerCommRing {A : Type} [CommRing A] {e : A} (he : e * e = e) :
    CommRing (Corner e) where
  add x y := ⟨x.val + y.val, by rw [mul_add, x.mul_eq, y.mul_eq]⟩
  add_assoc x y z := Corner.ext (add_assoc _ _ _)
  zero := ⟨0, mul_zero e⟩
  zero_add x := Corner.ext (zero_add _)
  add_zero x := Corner.ext (add_zero _)
  neg x := ⟨-x.val, by rw [mul_neg, x.mul_eq]⟩
  neg_add_cancel x := Corner.ext (neg_add_cancel _)
  add_comm x y := Corner.ext (add_comm _ _)
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.mul_eq]⟩
  nsmul_zero x := Corner.ext (zero_nsmul x.val)
  nsmul_succ n x := Corner.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.mul_eq]⟩
  zsmul_zero' x := Corner.ext (zero_zsmul x.val)
  zsmul_succ' n x := Corner.ext (by
    change (Int.ofNat (n + 1)) • x.val = (Int.ofNat n) • x.val + x.val
    simp [Int.ofNat_eq_natCast, add_smul])
  zsmul_neg' n x := Corner.ext (by
    change (Int.negSucc n) • x.val = -((Int.ofNat (n + 1)) • x.val)
    simp [Int.negSucc_eq]
    ring)
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.mul_eq]⟩
  mul_assoc x y z := Corner.ext (mul_assoc _ _ _)
  one := ⟨e, he⟩
  one_mul x := Corner.ext x.mul_eq
  mul_one x := Corner.ext (by change x.val * e = x.val; rw [mul_comm, x.mul_eq])
  left_distrib x y z := Corner.ext (left_distrib _ _ _)
  right_distrib x y z := Corner.ext (right_distrib _ _ _)
  zero_mul x := Corner.ext (zero_mul _)
  mul_zero x := Corner.ext (mul_zero _)
  mul_comm x y := Corner.ext (mul_comm _ _)

private def cornerAlgebra {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {e : A} (he : e * e = e) :
    letI : CommRing (Corner e) := cornerCommRing he
    Algebra k (Corner e) :=
  letI : CommRing (Corner e) := cornerCommRing he
  { smul := fun c x => ⟨c • x.val, by rw [mul_smul_comm, x.mul_eq]⟩
    algebraMap :=
      { toFun := fun c => ⟨c • e, by rw [mul_smul_comm, he]⟩
        map_one' := Corner.ext (one_smul k e)
        map_mul' := fun c₁ c₂ => Corner.ext (by
          change (c₁ * c₂) • e = (c₁ • e) * (c₂ • e)
          rw [smul_mul_smul_comm, he])
        map_zero' := Corner.ext (zero_smul k e)
        map_add' := fun c₁ c₂ => Corner.ext (add_smul c₁ c₂ e) }
    commutes' := fun _ _ => mul_comm _ _
    smul_def' := fun c x => Corner.ext (by
      change c • x.val = (c • e) * x.val
      rw [smul_mul_assoc, x.mul_eq]) }

private def cornerLinearEquiv {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {e : A} (he : e * e = e) :
    letI : CommRing (Corner e) := cornerCommRing he
    letI : Algebra k (Corner e) := cornerAlgebra he
    Corner e ≃ₗ[k] LinearMap.range (lmulK (k := k) e) :=
  letI : CommRing (Corner e) := cornerCommRing he
  letI : Algebra k (Corner e) := cornerAlgebra he
  { toFun := fun x => ⟨x.val, ⟨x.val, x.mul_eq⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun y => ⟨y.1, by
      rcases y.2 with ⟨z, hz⟩
      rw [← hz]
      change e * (e * z) = e * z
      rw [← mul_assoc, he]⟩
    left_inv := fun _ => Corner.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

/- Part 3: Idempotent decomposition with socle witnesses by strong induction on `finrank k A`. -/

private lemma idem_socle_decomp :
    ∀ (d : ℕ) (k A : Type) [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A],
      Module.finrank k A ≤ d →
      ∃ L : List A,
        L.sum = 1 ∧
        (∀ e ∈ L, e * e = e) ∧
        (∀ e ∈ L, ∃ s : A, s ≠ 0 ∧ e * s = s ∧
          ∀ a : A, (∃ v : A, v * (a * e) = e) ∨ a * s = 0)
  | 0, k, A, _, _, _, _, hdim => by
      have hsub : Subsingleton A := by
        have h0 : Module.finrank k A = 0 := Nat.le_zero.mp hdim
        exact Module.finrank_zero_iff.mp h0
      refine ⟨[], Subsingleton.elim _ _, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | d + 1, k, A, _, _, _, _, hdim => by
      by_cases hsub : Subsingleton A
      · refine ⟨[], Subsingleton.elim _ _, fun _ h => by simp at h, fun _ h => by simp at h⟩
      · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hsplit : ∃ e : A, e * e = e ∧ e ≠ 0 ∧ e ≠ 1
        · rcases hsplit with ⟨e, he, he0, he1⟩
          let e' : A := 1 - e
          have he' : e' * e' = e' := by dsimp [e']; linear_combination he
          have he'0 : e' ≠ 0 := sub_ne_zero.mpr (Ne.symm he1)
          have hker_eq : LinearMap.range (lmulK (k := k) e') = LinearMap.ker (lmulK (k := k) e) := by
            ext x
            simp only [LinearMap.mem_range, LinearMap.mem_ker]
            constructor
            · rintro ⟨y, rfl⟩
              change e * ((1 - e) * y) = 0
              linear_combination -y * he
            · intro hxe
              change e * x = 0 at hxe
              refine ⟨x, ?_⟩
              change (1 - e) * x = x
              linear_combination -hxe
          have hrk := LinearMap.finrank_range_add_finrank_ker (lmulK (k := k) e)
          have hr1_pos : 0 < Module.finrank k (LinearMap.range (lmulK (k := k) e)) := by
            have : Nontrivial (LinearMap.range (lmulK (k := k) e)) :=
              ⟨⟨⟨e, ⟨e, he⟩⟩, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          have hr2_pos : 0 < Module.finrank k (LinearMap.ker (lmulK (k := k) e)) := by
            have : Nontrivial (LinearMap.ker (lmulK (k := k) e)) :=
              ⟨⟨⟨e', by change e * (1 - e) = 0; linear_combination -he⟩,
                0, fun h => he'0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          let _ : CommRing (Corner e) := cornerCommRing he
          let _ : Algebra k (Corner e) := cornerAlgebra he
          let eq1 := cornerLinearEquiv (k := k) he
          have : FiniteDimensional k (Corner e) := eq1.symm.finiteDimensional
          have hdim1 : Module.finrank k (Corner e) ≤ d := by
            rw [eq1.finrank_eq]
            omega
          let _ : CommRing (Corner e') := cornerCommRing he'
          let _ : Algebra k (Corner e') := cornerAlgebra he'
          let eq2 := cornerLinearEquiv (k := k) he'
          have : FiniteDimensional k (Corner e') := eq2.symm.finiteDimensional
          have hdim2 : Module.finrank k (Corner e') ≤ d := by
            rw [eq2.finrank_eq, hker_eq]
            omega
          obtain ⟨L1, hL1_sum, hL1_idem, hL1_soc⟩ := idem_socle_decomp d k (Corner e) hdim1
          obtain ⟨L2, hL2_sum, hL2_idem, hL2_soc⟩ := idem_socle_decomp d k (Corner e') hdim2
          have hsum_val1 : ∀ M : List (Corner e), (M.map Corner.val).sum = M.sum.val := by
            intro M
            induction M with
            | nil => rfl
            | cons x xs ih => simp [ih]; rfl
          have hsum_val2 : ∀ M : List (Corner e'), (M.map Corner.val).sum = M.sum.val := by
            intro M
            induction M with
            | nil => rfl
            | cons x xs ih => simp [ih]; rfl
          refine ⟨L1.map Corner.val ++ L2.map Corner.val, ?_, ?_, ?_⟩
          · rw [List.sum_append, hsum_val1, hsum_val2, hL1_sum, hL2_sum]
            change e + (1 - e) = 1
            ring
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · rcases List.mem_map.mp hx1 with ⟨c, hc, rfl⟩
              exact congrArg Corner.val (hL1_idem c hc)
            · rcases List.mem_map.mp hx2 with ⟨c, hc, rfl⟩
              exact congrArg Corner.val (hL2_idem c hc)
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · rcases List.mem_map.mp hx1 with ⟨c, hc, rfl⟩
              obtain ⟨s, hs0, hcs, hsoc⟩ := hL1_soc c hc
              refine ⟨s.val, fun h => hs0 (Corner.ext h), congrArg Corner.val hcs, fun a => ?_⟩
              let ac : Corner e := ⟨e * a, by rw [← mul_assoc, he]⟩
              rcases hsoc ac with ⟨v, hv⟩ | has
              · left
                refine ⟨v.val, ?_⟩
                have hv' : v.val * ((e * a) * c.val) = c.val := congrArg Corner.val hv
                have hce : (e * a) * c.val = a * c.val := by
                  rw [mul_comm e a, mul_assoc, c.mul_eq]
                rwa [hce] at hv'
              · right
                have has' : (e * a) * s.val = 0 := congrArg Corner.val has
                have hse : (e * a) * s.val = a * s.val := by
                  rw [mul_comm e a, mul_assoc, s.mul_eq]
                rwa [hse] at has'
            · rcases List.mem_map.mp hx2 with ⟨c, hc, rfl⟩
              obtain ⟨s, hs0, hcs, hsoc⟩ := hL2_soc c hc
              refine ⟨s.val, fun h => hs0 (Corner.ext h), congrArg Corner.val hcs, fun a => ?_⟩
              let ac : Corner e' := ⟨e' * a, by rw [← mul_assoc, he']⟩
              rcases hsoc ac with ⟨v, hv⟩ | has
              · left
                refine ⟨v.val, ?_⟩
                have hv' : v.val * ((e' * a) * c.val) = c.val := congrArg Corner.val hv
                have hce : (e' * a) * c.val = a * c.val := by
                  rw [mul_comm e' a, mul_assoc, c.mul_eq]
                rwa [hce] at hv'
              · right
                have has' : (e' * a) * s.val = 0 := congrArg Corner.val has
                have hse : (e' * a) * s.val = a * s.val := by
                  rw [mul_comm e' a, mul_assoc, s.mul_eq]
                rwa [hse] at has'
        · have hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1 := by
            intro e he
            by_contra hno
            push Not at hno
            exact hsplit ⟨e, he, hno.1, hno.2⟩
          obtain ⟨s, hs0, hsoc⟩ :=
            exists_socle_of_unit_or_nilpotent (k := k) (fitting_unit_or_nilpotent (k := k) hidem)
          refine ⟨[1], by simp, by simp, fun e he => ?_⟩
          rcases List.mem_singleton.mp he with rfl
          refine ⟨s, hs0, one_mul s, fun a => ?_⟩
          simpa only [mul_one] using hsoc a

/- Part 4: Retraction from `I 0` to `A` and self-injectivity. -/

private lemma injective_of_retract {A N M : Type} [Ring A]
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [hM : Module.Injective A M]
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : ∀ x : N, r (i x) = x) :
    Module.Injective A N := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := hM.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  dsimp only [LinearMap.comp_apply]
  rw [hh x, LinearMap.comp_apply, hri (g x)]

private lemma self_injective_of_comm {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A]
    (P : Type) [AddCommGroup P] [Module A P]
    [Module.Injective A P] [Module.Projective A P]
    (d₀ : A →ₗ[A] P) (hd₀_inj : Function.Injective d₀) :
    Module.Injective A A := by
  classical
  obtain ⟨i, hi⟩ := Module.projective_def'.mp ‹Module.Projective A P›
  have hi_inj : Function.Injective i := by
    intro x y hxy
    have hx := LinearMap.congr_fun hi x
    have hy := LinearMap.congr_fun hi y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  obtain ⟨L, hL_sum, hL_idem, hL_soc⟩ :=
    idem_socle_decomp (Module.finrank k A) k A le_rfl
  have hex_coord : ∀ e ∈ L, ∃ (j : P) (v : A), (v * e) * (i (d₀ 1) j) = e := by
    intro e he
    have he2 : e * e = e := hL_idem e he
    obtain ⟨s, hs0, hes, hsoc⟩ := hL_soc e he
    have hnot_all : ¬ ∀ j : P, (i (d₀ e)) j * s = 0 := by
      intro hall
      have hzero : i (d₀ s) = 0 := by
        ext j
        have hds : i (d₀ s) = s • i (d₀ e) := by
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_comm s e, hes]
        rw [hds, Finsupp.smul_apply, smul_eq_mul, mul_comm, hall j, Finsupp.zero_apply]
      have hs_eq : d₀ s = d₀ 0 := by
        apply hi_inj
        rw [hzero, map_zero, map_zero]
      exact hs0 (hd₀_inj hs_eq)
    push Not at hnot_all
    obtain ⟨j, hj⟩ := hnot_all
    rcases hsoc ((i (d₀ e)) j) with ⟨v, hv⟩ | h0
    · refine ⟨j, v, ?_⟩
      have hje : (i (d₀ e)) j = e * (i (d₀ 1) j) := by
        have hde : i (d₀ e) = e • i (d₀ 1) := by
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
        rw [hde, Finsupp.smul_apply, smul_eq_mul]
      calc (v * e) * (i (d₀ 1) j)
          = v * (e * (i (d₀ 1) j)) := by ring
        _ = v * (i (d₀ e)) j := by rw [← hje]
        _ = v * ((i (d₀ e)) j * e) := by
            rw [hje]
            linear_combination v * (i (d₀ 1) j) * he2.symm
        _ = e := hv
    · exact absurd h0 hj
  let term : {e : A // e ∈ L} → (P →ₗ[A] A) := fun x =>
    let j := Classical.choose (hex_coord x.1 x.2)
    let v := Classical.choose (Classical.choose_spec (hex_coord x.1 x.2))
    (v * x.1) • ((Finsupp.lapply j).comp i)
  let r : P →ₗ[A] A := (L.attach.map term).sum
  have hterm_val : ∀ x : {e : A // e ∈ L}, term x (d₀ 1) = x.1 := by
    intro x
    dsimp [term]
    exact Classical.choose_spec (Classical.choose_spec (hex_coord x.1 x.2))
  have hsum_eval : ∀ (M : List (P →ₗ[A] A)) (y : P), M.sum y = (M.map fun φ => φ y).sum := by
    intro M y
    induction M with
    | nil => simp
    | cons φ Ms ih => simp [ih]
  have hr1 : r (d₀ 1) = 1 := by
    dsimp [r]
    rw [hsum_eval, List.map_map]
    have hmap : List.map ((fun φ : P →ₗ[A] A => φ (d₀ 1)) ∘ term) L.attach = L := by
      calc List.map ((fun φ : P →ₗ[A] A => φ (d₀ 1)) ∘ term) L.attach
          = List.map Subtype.val L.attach := by
            apply List.map_congr_left
            intro x _
            exact hterm_val x
        _ = L := by simp
    rw [hmap, hL_sum]
  refine injective_of_retract d₀ r (fun a => ?_)
  calc r (d₀ a) = r (a • d₀ 1) := by rw [← map_smul, smul_eq_mul, mul_one]
    _ = a • r (d₀ 1) := map_smul r a (d₀ 1)
    _ = a := by rw [hr1, smul_eq_mul, mul_one]

end OMA.P_wpc_nakayama_conjecture_R1_H1

open OMA.P_wpc_nakayama_conjecture_R1_H1 in
theorem OMA.solution : OMA.R_wpc_nakayama_conjecture_R1.H1 := by
  intro k A _ _ _ _ I _ _ _ _ d₀ d _ hcomm _ _ hd₀_inj _ _
  let _ : CommRing A := { ‹Ring A› with mul_comm := hcomm }
  exact self_injective_of_comm (k := k) (A := A) (I 0) d₀ hd₀_inj
