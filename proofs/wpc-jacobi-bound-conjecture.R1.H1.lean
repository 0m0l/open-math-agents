import OMAReductions.R_wpc_jacobi_bound_conjecture_R1
import Mathlib

open OMA.S_wpc_jacobi_bound_conjecture MvPolynomial

namespace WpcJacobiBoundH1

/-! ### Part 1: Basic properties of `diffDeriv`, `ord`, `vars`, and `pderiv` -/

private lemma coeff_coeffPart {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) (m : (Fin n × ℕ) →₀ ℕ) :
    coeff m (∑ s ∈ f.support, monomial s (δ (f.coeff s))) = δ (coeff m f) := by
  classical
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm, map_zero]

private lemma diffDeriv_zero {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K) :
    diffDeriv δ (0 : MvPolynomial (Fin n × ℕ) K) = 0 := by
  unfold diffDeriv
  rw [support_zero, Finset.sum_empty, map_zero, add_zero]

private lemma diffDeriv_add {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f + g) = diffDeriv δ f + diffDeriv δ g := by
  unfold diffDeriv
  rw [map_add]
  have hc : (∑ s ∈ (f + g).support, monomial s (δ ((f + g).coeff s))) =
      (∑ s ∈ f.support, monomial s (δ (f.coeff s))) +
      (∑ s ∈ g.support, monomial s (δ (g.coeff s))) := by
    ext m
    rw [coeff_add, coeff_coeffPart, coeff_coeffPart, coeff_coeffPart, coeff_add, map_add]
  rw [hc]
  ring

private lemma diffDeriv_mul {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f * g) = f * diffDeriv δ g + diffDeriv δ f * g := by
  unfold diffDeriv
  have hc : (∑ s ∈ (f * g).support, monomial s (δ ((f * g).coeff s))) =
      f * (∑ s ∈ g.support, monomial s (δ (g.coeff s))) +
      (∑ s ∈ f.support, monomial s (δ (f.coeff s))) * g := by
    classical
    ext m
    rw [coeff_coeffPart, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, coeff_coeffPart, coeff_coeffPart]
    ring
  rw [hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma diffDeriv_X {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K) (v : Fin n × ℕ) :
    diffDeriv δ (X v : MvPolynomial (Fin n × ℕ) K) = X (v.1, v.2 + 1) := by
  unfold diffDeriv
  have hc : (∑ s ∈ (X v : MvPolynomial (Fin n × ℕ) K).support,
      monomial s (δ ((X v : MvPolynomial (Fin n × ℕ) K).coeff s))) = 0 := by
    ext m
    rw [coeff_coeffPart, coeff_zero, coeff_X]
    split_ifs
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  rw [hc, zero_add, mkDerivation_X]

private lemma ord_eq_bot_iff {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (f : MvPolynomial (Fin n × ℕ) K) :
    ord j f = ⊥ ↔ ∀ k : ℕ, (j, k) ∉ f.vars := by
  unfold ord
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h k hk
    have hbot := h (j, k) (Finset.mem_filter.mpr ⟨hk, rfl⟩)
    exact WithBot.coe_ne_bot hbot
  · intro h v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_vars, hv_eq⟩
    exact absurd (by rwa [← hv_eq] : (j, v.2) ∈ f.vars) (h v.2)

private lemma ord_le_coe_iff {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (f : MvPolynomial (Fin n × ℕ) K) (k : ℕ) :
    ord j f ≤ (k : WithBot ℕ) ↔ ∀ t : ℕ, (j, t) ∈ f.vars → t ≤ k := by
  unfold ord
  rw [Finset.sup_le_iff]
  constructor
  · intro h t ht
    have := h (j, t) (Finset.mem_filter.mpr ⟨ht, rfl⟩)
    exact WithBot.coe_le_coe.mp this
  · intro h v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_vars, hv_eq⟩
    exact WithBot.coe_le_coe.mpr (h v.2 (by rwa [← hv_eq]))

private lemma mem_vars_of_ord_eq_coe {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (f : MvPolynomial (Fin n × ℕ) K) (k : ℕ) (h : ord j f = (k : WithBot ℕ)) :
    (j, k) ∈ f.vars := by
  have hne : (f.vars.filter (fun v => v.1 = j)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    unfold ord at h
    rw [hemp, Finset.sup_empty] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨v, hv, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun v : Fin n × ℕ => (v.2 : WithBot ℕ))
  unfold ord at h
  rw [h] at hsup
  rcases Finset.mem_filter.mp hv with ⟨hv_vars, hv_eq⟩
  have hk : v.2 = k := WithBot.coe_injective hsup.symm
  have hv_pair : v = (j, k) := Prod.ext hv_eq hk
  rwa [← hv_pair]

private lemma ord_mono_of_vars_subset {K : Type} [Field K] {n : ℕ} (j : Fin n)
    {f g : MvPolynomial (Fin n × ℕ) K} (h : f.vars ⊆ g.vars) :
    ord j f ≤ ord j g :=
  Finset.sup_mono (Finset.filter_subset_filter _ h)

private lemma ord_add_le {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    ord j (f + g) ≤ max (ord j f) (ord j g) := by
  unfold ord
  rw [Finset.sup_le_iff]
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hv_vars, hv_eq⟩
  rcases Finset.mem_union.mp (vars_add_subset f g hv_vars) with hf | hg
  · exact le_trans (Finset.le_sup (f := fun w : Fin n × ℕ => (w.2 : WithBot ℕ))
      (Finset.mem_filter.mpr ⟨hf, hv_eq⟩)) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun w : Fin n × ℕ => (w.2 : WithBot ℕ))
      (Finset.mem_filter.mpr ⟨hg, hv_eq⟩)) (le_max_right _ _)

private lemma ord_mul_le {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    ord j (f * g) ≤ max (ord j f) (ord j g) := by
  unfold ord
  rw [Finset.sup_le_iff]
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hv_vars, hv_eq⟩
  rcases Finset.mem_union.mp (vars_mul f g hv_vars) with hf | hg
  · exact le_trans (Finset.le_sup (f := fun w : Fin n × ℕ => (w.2 : WithBot ℕ))
      (Finset.mem_filter.mpr ⟨hf, hv_eq⟩)) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun w : Fin n × ℕ => (w.2 : WithBot ℕ))
      (Finset.mem_filter.mpr ⟨hg, hv_eq⟩)) (le_max_right _ _)

private lemma ord_X_self {K : Type} [Field K] {n : ℕ} (j : Fin n) (k : ℕ) :
    ord j (X (j, k) : MvPolynomial (Fin n × ℕ) K) = (k : WithBot ℕ) := by
  unfold ord
  rw [vars_X, Finset.filter_singleton, if_pos rfl, Finset.sup_singleton]

private lemma ord_X_ne {K : Type} [Field K] {n : ℕ} {j j' : Fin n} (h : j ≠ j') (k : ℕ) :
    ord j (X (j', k) : MvPolynomial (Fin n × ℕ) K) = ⊥ := by
  rw [ord_eq_bot_iff]
  intro t ht
  rw [vars_X, Finset.mem_singleton] at ht
  exact h (congrArg Prod.fst ht)

private lemma vars_pderiv_subset {K : Type} [Field K] {σ : Type*} [DecidableEq σ]
    (v : σ) (f : MvPolynomial σ K) :
    (pderiv v f).vars ⊆ f.vars := by
  intro w hw
  rw [mem_vars_iff_mem_support] at hw ⊢
  obtain ⟨m, hm, hmw⟩ := hw
  rw [mem_support_iff, coeff_pderiv] at hm
  have hne : coeff (m + Finsupp.single v 1) f ≠ 0 := left_ne_zero_of_mul hm
  refine ⟨m + Finsupp.single v 1, mem_support_iff.mpr hne, ?_⟩
  rw [Finsupp.mem_support_iff] at hmw ⊢
  rw [Finsupp.add_apply]
  omega

private lemma vars_coeffPart_subset {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) :
    (∑ s ∈ f.support, monomial s (δ (f.coeff s))).vars ⊆ f.vars := by
  intro w hw
  rw [mem_vars_iff_mem_support] at hw ⊢
  obtain ⟨m, hm, hmw⟩ := hw
  rw [mem_support_iff, coeff_coeffPart] at hm
  have hne : coeff m f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hm
    exact hm rfl
  exact ⟨m, mem_support_iff.mpr hne, hmw⟩

private lemma mkDerivation_eq_sum_pderiv {K : Type} [Field K] {σ : Type*} [DecidableEq σ]
    (g : σ → MvPolynomial σ K) (S : Finset σ) (f : MvPolynomial σ K) (hf : f.vars ⊆ S) :
    mkDerivation K g f = ∑ v ∈ S, pderiv v f * g v := by
  have hsupp : f ∈ supported K (S : Set σ) := by
    rw [mem_supported]
    exact_mod_cast hf
  rw [supported_eq_adjoin_X] at hsupp
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsupp
  · rintro _ ⟨w, hw, rfl⟩
    rw [mkDerivation_X]
    have hterm : ∀ v ∈ S, pderiv v (X w : MvPolynomial σ K) * g v =
        if v = w then g w else 0 := by
      intro v _
      rw [pderiv_X, Pi.single_apply]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hwv : w ≠ v := Ne.symm hvw
        simp [hvw, hwv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_coe.mp hw]
  · intro c
    change mkDerivation K g (C c) = ∑ v ∈ S, pderiv v (C c) * g v
    rw [derivation_C]
    simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [map_add]; ring
  · intro p q _ _ hp hq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

private lemma vars_sum_subset {K : Type} [Field K] {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (F : ι → MvPolynomial σ K) :
    (∑ i ∈ s, F i).vars ⊆ s.biUnion (fun i => (F i).vars) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.biUnion_insert]
    exact (vars_add_subset _ _).trans (Finset.union_subset_union_right ih)

private lemma diffDeriv_ord_bot {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {j : Fin n} {f : MvPolynomial (Fin n × ℕ) K} (hf : ord j f = ⊥) :
    ord j (diffDeriv δ f) = ⊥ := by
  classical
  unfold diffDeriv
  rw [mkDerivation_eq_sum_pderiv _ f.vars f Finset.Subset.rfl]
  rw [ord_eq_bot_iff] at hf ⊢
  intro k hk
  rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with hc | hs
  · exact hf k (vars_coeffPart_subset δ f hc)
  · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hs)
    rcases Finset.mem_union.mp (vars_mul _ _ hvw) with hp | hx
    · exact hf k (vars_pderiv_subset v f hp)
    · rw [vars_X, Finset.mem_singleton] at hx
      have hv1 : v.1 = j := (congrArg Prod.fst hx).symm
      exact hf v.2 (by rwa [← hv1])

private lemma diffDeriv_ord_le {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {j : Fin n} {f : MvPolynomial (Fin n × ℕ) K} {k : ℕ} (hf : ord j f ≤ (k : WithBot ℕ)) :
    ord j (diffDeriv δ f) ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
  classical
  unfold diffDeriv
  rw [mkDerivation_eq_sum_pderiv _ f.vars f Finset.Subset.rfl]
  rw [ord_le_coe_iff] at hf ⊢
  intro t ht
  rcases Finset.mem_union.mp (vars_add_subset _ _ ht) with hc | hs
  · exact le_trans (hf t (vars_coeffPart_subset δ f hc)) (Nat.le_succ k)
  · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hs)
    rcases Finset.mem_union.mp (vars_mul _ _ hvw) with hp | hx
    · exact le_trans (hf t (vars_pderiv_subset v f hp)) (Nat.le_succ k)
    · rw [vars_X, Finset.mem_singleton] at hx
      have hv1 : v.1 = j := (congrArg Prod.fst hx).symm
      have hv2 : t = v.2 + 1 := congrArg Prod.snd hx
      have hle : v.2 ≤ k := hf v.2 (by rwa [← hv1])
      omega

private lemma diffDeriv_iterate_eq {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {j : Fin n} {f : MvPolynomial (Fin n × ℕ) K} {k : ℕ} (hf : ord j f = (k : WithBot ℕ)) :
    ∀ r : ℕ, ∃ h : MvPolynomial (Fin n × ℕ) K,
      (diffDeriv δ)^[r + 1] f = pderiv (j, k) f * X (j, k + r + 1) + h ∧
      ord j h ≤ ((k + r : ℕ) : WithBot ℕ) ∧
      (∀ j' : Fin n, ord j' f = ⊥ → ord j' h = ⊥) := by
  classical
  intro r
  induction r with
  | zero =>
    have hmem : (j, k) ∈ f.vars := mem_vars_of_ord_eq_coe j f k hf
    let h₀ : MvPolynomial (Fin n × ℕ) K :=
      (∑ s ∈ f.support, monomial s (δ (f.coeff s))) +
        ∑ v ∈ f.vars.erase (j, k), pderiv v f * X (v.1, v.2 + 1)
    refine ⟨h₀, ?_, ?_, ?_⟩
    · rw [Nat.zero_add, Function.iterate_one, Nat.add_zero]
      unfold diffDeriv
      rw [mkDerivation_eq_sum_pderiv _ f.vars f Finset.Subset.rfl, ← Finset.add_sum_erase _ _ hmem]
      dsimp only [h₀]
      ring
    · rw [Nat.add_zero, ord_le_coe_iff]
      intro t ht
      have hfle : ∀ s, (j, s) ∈ f.vars → s ≤ k := (ord_le_coe_iff j f k).mp hf.le
      rcases Finset.mem_union.mp (vars_add_subset _ _ ht) with hc | hs
      · exact hfle t (vars_coeffPart_subset δ f hc)
      · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hs)
        rcases Finset.mem_union.mp (vars_mul _ _ hvw) with hp | hx
        · exact hfle t (vars_pderiv_subset v f hp)
        · rw [vars_X, Finset.mem_singleton] at hx
          rcases Finset.mem_erase.mp hv with ⟨hne, hv_vars⟩
          have hv1 : v.1 = j := (congrArg Prod.fst hx).symm
          have hv2 : t = v.2 + 1 := congrArg Prod.snd hx
          have hvle : v.2 ≤ k := hfle v.2 (by rwa [← hv1])
          have hvne : v.2 ≠ k := fun h2 => hne (Prod.ext hv1 h2)
          omega
    · intro j' hj'
      rw [ord_eq_bot_iff] at hj' ⊢
      intro t ht
      rcases Finset.mem_union.mp (vars_add_subset _ _ ht) with hc | hs
      · exact hj' t (vars_coeffPart_subset δ f hc)
      · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hs)
        have hv_vars : v ∈ f.vars := Finset.mem_of_mem_erase hv
        rcases Finset.mem_union.mp (vars_mul _ _ hvw) with hp | hx
        · exact hj' t (vars_pderiv_subset v f hp)
        · rw [vars_X, Finset.mem_singleton] at hx
          have hv1 : v.1 = j' := (congrArg Prod.fst hx).symm
          exact hj' v.2 (by rwa [← hv1])
  | succ r ih =>
    obtain ⟨h, heq, hhle, hhbot⟩ := ih
    let s : MvPolynomial (Fin n × ℕ) K := pderiv (j, k) f
    let h' : MvPolynomial (Fin n × ℕ) K := diffDeriv δ s * X (j, k + r + 1) + diffDeriv δ h
    refine ⟨h', ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', heq, diffDeriv_add, diffDeriv_mul, diffDeriv_X]
      dsimp only [s, h']
      have hidx : k + r + 1 + 1 = k + (r + 1) + 1 := by omega
      rw [hidx]
      ring
    · have hsle : ord j s ≤ (k : WithBot ℕ) :=
        (ord_mono_of_vars_subset j (vars_pderiv_subset (j, k) f)).trans hf.le
      have hdsle : ord j (diffDeriv δ s) ≤ ((k + (r + 1) : ℕ) : WithBot ℕ) :=
        (diffDeriv_ord_le δ hsle).trans
          (WithBot.coe_le_coe.mpr (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) k))
      have heq_idx : k + r + 1 = k + (r + 1) := by omega
      have hxle : ord j (X (j, k + r + 1) : MvPolynomial (Fin n × ℕ) K) ≤
          ((k + (r + 1) : ℕ) : WithBot ℕ) := by
        rw [ord_X_self, heq_idx]
      have hdhle : ord j (diffDeriv δ h) ≤ ((k + (r + 1) : ℕ) : WithBot ℕ) := by
        have h1 : ord j (diffDeriv δ h) ≤ ((k + r + 1 : ℕ) : WithBot ℕ) := diffDeriv_ord_le δ hhle
        rwa [heq_idx] at h1
      exact (ord_add_le j _ _).trans (max_le ((ord_mul_le j _ _).trans (max_le hdsle hxle)) hdhle)
    · intro j' hj'
      have hjne : j' ≠ j := by
        intro hjj
        rw [hjj, hf] at hj'
        exact WithBot.coe_ne_bot hj'
      have hsbot : ord j' s = ⊥ :=
        le_bot_iff.mp ((ord_mono_of_vars_subset j' (vars_pderiv_subset (j, k) f)).trans hj'.le)
      have hdsbot : ord j' (diffDeriv δ s) = ⊥ := diffDeriv_ord_bot δ hsbot
      have hxbot : ord j' (X (j, k + r + 1) : MvPolynomial (Fin n × ℕ) K) = ⊥ :=
        ord_X_ne hjne _
      have hdhbot : ord j' (diffDeriv δ h) = ⊥ := diffDeriv_ord_bot δ (hhbot j' hj')
      exact le_bot_iff.mp ((ord_add_le j' _ _).trans
        (max_le ((ord_mul_le j' _ _).trans (max_le hdsbot.le hxbot.le)) hdhbot.le))

/-! ### Part 2: Algebraicity and the unified triangular transcendence-degree bound -/

private lemma mem_algebraicClosure_of_isAlgebraic {R A : Type} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] {x : A}
    (hx : IsAlgebraic (Subalgebra.algebraicClosure R A) x) :
    x ∈ Subalgebra.algebraicClosure R A := by
  let T : Subalgebra R A := Subalgebra.algebraicClosure R A
  have hRT : Algebra.IsAlgebraic R T := by
    refine ⟨fun y => ?_⟩
    obtain ⟨q, hq_ne, hq_ev⟩ := (Subalgebra.mem_algebraicClosure R A).mp y.2
    refine ⟨q, hq_ne, ?_⟩
    apply Subtype.ext
    have hcomp : T.val (Polynomial.aeval y q) = Polynomial.aeval y.1 q :=
      (Polynomial.aeval_algHom_apply T.val y q).symm
    change T.val (Polynomial.aeval y q) = 0
    rw [hcomp, hq_ev]
  let U : Subalgebra T A := Algebra.adjoin T ({x} : Set A)
  have hU_le : U ≤ Subalgebra.algebraicClosure T A := by
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    exact (Subalgebra.mem_algebraicClosure T A).mpr hx
  have hTU : Algebra.IsAlgebraic T U := by
    refine ⟨fun z => ?_⟩
    obtain ⟨q, hq_ne, hq_ev⟩ := (Subalgebra.mem_algebraicClosure T A).mp (hU_le z.2)
    refine ⟨q, hq_ne, ?_⟩
    apply Subtype.ext
    have hcomp : U.val (Polynomial.aeval z q) = Polynomial.aeval z.1 q :=
      (Polynomial.aeval_algHom_apply U.val z q).symm
    change U.val (Polynomial.aeval z q) = 0
    rw [hcomp, hq_ev]
  have hRU : Algebra.IsAlgebraic R U := Algebra.IsAlgebraic.trans R T U
  let xU : U := ⟨x, Algebra.subset_adjoin rfl⟩
  obtain ⟨q, hq_ne, hq_ev⟩ := hRU.1 xU
  rw [Subalgebra.mem_algebraicClosure]
  refine ⟨q, hq_ne, ?_⟩
  have hcomp : (U.val.restrictScalars R) (Polynomial.aeval xU q) = Polynomial.aeval x q :=
    (Polynomial.aeval_algHom_apply (U.val.restrictScalars R) xU q).symm
  rw [← hcomp, hq_ev, map_zero]

private lemma isAlgebraic_X_of_pderiv_notMem {K : Type} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (T : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P))
    (v : Fin n × ℕ) (f : MvPolynomial (Fin n × ℕ) K)
    (hfP : f ∈ P) (hsp : pderiv v f ∉ P)
    (hvars : ∀ w ∈ f.vars, w ≠ v → Ideal.Quotient.mk P (X w) ∈ T) :
    IsAlgebraic T (Ideal.Quotient.mk P (X v)) := by
  classical
  let φ : Fin n × ℕ → Polynomial T := fun w =>
    if w = v then Polynomial.X
    else if h : Ideal.Quotient.mk P (X w) ∈ T then Polynomial.C ⟨Ideal.Quotient.mk P (X w), h⟩
    else 0
  let q : Polynomial T := MvPolynomial.aeval φ f
  have heval : ∀ p : MvPolynomial (Fin n × ℕ) K,
      (∀ w ∈ p.vars, w = v ∨ Ideal.Quotient.mk P (X w) ∈ T) →
      Polynomial.aeval (Ideal.Quotient.mk P (X v)) (MvPolynomial.aeval φ p) =
        Ideal.Quotient.mk P p := by
    intro p hp
    have hsupp : p ∈ supported K {w : Fin n × ℕ | w = v ∨ Ideal.Quotient.mk P (X w) ∈ T} := by
      rw [mem_supported]
      intro w hw
      exact hp w (Finset.mem_coe.mp hw)
    rw [supported_eq_adjoin_X] at hsupp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsupp
    · rintro _ ⟨w, hw, rfl⟩
      rw [aeval_X]
      dsimp only [φ]
      by_cases hwv : w = v
      · subst hwv; simp
      · have hmem : Ideal.Quotient.mk P (X w) ∈ T := hw.resolve_left hwv
        simp [hwv, hmem]
    · intro c
      change Polynomial.aeval (Ideal.Quotient.mk P (X v)) (MvPolynomial.aeval φ (C c)) =
        Ideal.Quotient.mk P (C c)
      rw [aeval_C]
      change Polynomial.aeval (Ideal.Quotient.mk P (X v))
          (Polynomial.C (algebraMap K T c)) = Ideal.Quotient.mk P (C c)
      rw [Polynomial.aeval_C]
      rfl
    · intro p₁ p₂ _ _ h₁ h₂
      rw [map_add, map_add, map_add, h₁, h₂]
    · intro p₁ p₂ _ _ h₁ h₂
      rw [map_mul, map_mul, map_mul, h₁, h₂]
  have hderiv : ∀ p : MvPolynomial (Fin n × ℕ) K,
      Polynomial.derivative (MvPolynomial.aeval φ p) = MvPolynomial.aeval φ (pderiv v p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, pderiv_C, map_zero]
      change Polynomial.derivative (Polynomial.C (algebraMap K T a)) = 0
      exact Polynomial.derivative_C
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ w h₁ =>
      rw [map_mul, aeval_X, Polynomial.derivative_mul, h₁, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X]
      have hdw : Polynomial.derivative (φ w) =
          MvPolynomial.aeval φ (Pi.single (M := fun _ => MvPolynomial (Fin n × ℕ) K) v 1 w) := by
        dsimp only [φ]
        by_cases hwv : w = v
        · subst hwv
          simp [Pi.single_eq_same]
        · rw [if_neg hwv, Pi.single_eq_of_ne hwv, map_zero]
          split_ifs
          · exact Polynomial.derivative_C
          · exact Polynomial.derivative_zero
      rw [hdw]
      ring
  have hf_ok : ∀ w ∈ f.vars, w = v ∨ Ideal.Quotient.mk P (X w) ∈ T := fun w hw =>
    if hwv : w = v then Or.inl hwv else Or.inr (hvars w hw hwv)
  have hq_ev : Polynomial.aeval (Ideal.Quotient.mk P (X v)) q = 0 := by
    rw [heval f hf_ok, Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hsp_ev : Polynomial.aeval (Ideal.Quotient.mk P (X v)) (Polynomial.derivative q) = 0 := by
      rw [hq0, Polynomial.derivative_zero, map_zero]
    rw [hderiv f, heval (pderiv v f) (fun w hw => hf_ok w (vars_pderiv_subset v f hw)),
      Ideal.Quotient.eq_zero_iff_mem] at hsp_ev
    exact hsp hsp_ev
  exact ⟨q, hq_ne, hq_ev⟩

private lemma trdeg_le_of_triangular {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [P.IsPrime]
    (hPdiff : ∀ p ∈ P, diffDeriv δ p ∈ P)
    (τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n × ℕ) K)
    (hgP : ∀ i : Fin n, g i ∈ P)
    (hgord : ∀ i : Fin n, ord (τ i) (g i) = (m i : WithBot ℕ))
    (hgtri : ∀ i j : Fin n, i < j → ord (τ j) (g i) = ⊥)
    (hgsep : ∀ i : Fin n, pderiv (τ i, m i) (g i) ∉ P) :
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ ((∑ i : Fin n, m i : ℕ) : Cardinal) := by
  classical
  let A := MvPolynomial (Fin n × ℕ) K ⧸ P
  let B : Set A := Set.range (fun p : (i : Fin n) × Fin (m i) =>
    Ideal.Quotient.mk P (X (τ p.1, p.2.1)))
  let S : Subalgebra K A := Algebra.adjoin K B
  let T : Subalgebra S A := Subalgebra.algebraicClosure S A
  let TK : Subalgebra K A := T.restrictScalars K
  have h_mem_TK_of_alg : ∀ x : A, IsAlgebraic TK x → x ∈ TK := fun x hx =>
    mem_algebraicClosure_of_isAlgebraic hx
  have hPiter : ∀ (i : Fin n) (r : ℕ), (diffDeriv δ)^[r] (g i) ∈ P := by
    intro i r
    induction r with
    | zero => exact hgP i
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hPdiff _ ih
  have hX_in_TK : ∀ (i : Fin n) (t : ℕ), Ideal.Quotient.mk P (X (τ i, t)) ∈ TK := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih_i =>
    intro t
    refine Nat.strongRecOn t ?_
    intro t ih_t
    rcases lt_trichotomy t (m i) with hlt | rfl | hgt
    · have hB : Ideal.Quotient.mk P (X (τ i, t)) ∈ B := ⟨⟨i, ⟨t, hlt⟩⟩, rfl⟩
      have hS : Ideal.Quotient.mk P (X (τ i, t)) ∈ S := Algebra.subset_adjoin hB
      exact T.algebraMap_mem ⟨Ideal.Quotient.mk P (X (τ i, t)), hS⟩
    · apply h_mem_TK_of_alg
      refine isAlgebraic_X_of_pderiv_notMem P TK (τ i, m i) (g i) (hgP i) (hgsep i) ?_
      intro w hw hwne
      let j := τ.symm w.1
      have hw_eq : w = (τ j, w.2) := Prod.ext (τ.apply_symm_apply w.1).symm rfl
      rw [hw_eq]
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact ih_i j hji w.2
      · have hle : w.2 ≤ m j :=
          (ord_le_coe_iff (τ j) (g j) (m j)).mp (hgord j).le w.2 (by rwa [← hw_eq])
        have hne2 : w.2 ≠ m j := fun h2 => hwne (hw_eq.trans (Prod.ext rfl h2))
        exact ih_t w.2 (lt_of_le_of_ne hle hne2)
      · exfalso
        exact (ord_eq_bot_iff (τ j) (g i)).mp (hgtri i j hij) w.2 (by rwa [← hw_eq])
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, t = m i + r + 1 := ⟨t - m i - 1, by omega⟩
      subst hr
      obtain ⟨h, hform, hhle, hhbot⟩ := diffDeriv_iterate_eq δ (hgord i) r
      let s : MvPolynomial (Fin n × ℕ) K := pderiv (τ i, m i) (g i)
      have hs_ord : ord (τ i) s ≤ (m i : WithBot ℕ) :=
        (ord_mono_of_vars_subset (τ i) (vars_pderiv_subset _ _)).trans (hgord i).le
      have hs_not : (τ i, m i + r + 1) ∉ s.vars := by
        intro hm
        have hle : m i + r + 1 ≤ m i := (ord_le_coe_iff (τ i) s (m i)).mp hs_ord _ hm
        omega
      have hh_not : (τ i, m i + r + 1) ∉ h.vars := by
        intro hm
        have hle : m i + r + 1 ≤ m i + r := (ord_le_coe_iff (τ i) h (m i + r)).mp hhle _ hm
        omega
      have hsep_r : pderiv (τ i, m i + r + 1) ((diffDeriv δ)^[r + 1] (g i)) ∉ P := by
        rw [hform, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_X_self, pderiv_eq_zero_of_notMem_vars hs_not,
          pderiv_eq_zero_of_notMem_vars hh_not]
        simp only [mul_one, mul_zero, add_zero]
        exact hgsep i
      apply h_mem_TK_of_alg
      refine isAlgebraic_X_of_pderiv_notMem P TK (τ i, m i + r + 1)
        ((diffDeriv δ)^[r + 1] (g i)) (hPiter i (r + 1)) hsep_r ?_
      intro w hw hwne
      let j := τ.symm w.1
      have hw_eq : w = (τ j, w.2) := Prod.ext (τ.apply_symm_apply w.1).symm rfl
      rw [hw_eq]
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact ih_i j hji w.2
      · rw [hform] at hw
        have hw_le : w.2 ≤ m j + r := by
          rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with hm | hh
          · rcases Finset.mem_union.mp (vars_mul _ _ hm) with hs_w | hx_w
            · have hle : w.2 ≤ m j :=
                (ord_le_coe_iff (τ j) s (m j)).mp hs_ord w.2 (by rwa [← hw_eq])
              omega
            · rw [vars_X, Finset.mem_singleton] at hx_w
              exact absurd hx_w hwne
          · exact (ord_le_coe_iff (τ j) h (m j + r)).mp hhle w.2 (by rwa [← hw_eq])
        exact ih_t w.2 (by omega)
      · exfalso
        rw [hform] at hw
        have hbot_g : ord (τ j) (g i) = ⊥ := hgtri i j hij
        have hbot_s : ord (τ j) s = ⊥ :=
          le_bot_iff.mp ((ord_mono_of_vars_subset (τ j) (vars_pderiv_subset _ _)).trans hbot_g.le)
        have hbot_h : ord (τ j) h = ⊥ := hhbot (τ j) hbot_g
        rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with hm | hh
        · rcases Finset.mem_union.mp (vars_mul _ _ hm) with hs_w | hx_w
          · exact (ord_eq_bot_iff (τ j) s).mp hbot_s w.2 (by rwa [← hw_eq])
          · rw [vars_X, Finset.mem_singleton] at hx_w
            have h1 : τ j = τ i := by
              rw [hw_eq] at hx_w
              exact congrArg Prod.fst hx_w
            exact absurd (τ.injective h1) (ne_of_gt hij)
        · exact (ord_eq_bot_iff (τ j) h).mp hbot_h w.2 (by rwa [← hw_eq])
  have halg : Algebra.IsAlgebraic S A := by
    refine ⟨fun a => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmap : (⊤ : Subalgebra K (MvPolynomial (Fin n × ℕ) K)) ≤
        TK.comap (Ideal.Quotient.mkₐ K P) := by
      rw [← supported_univ, supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, _, rfl⟩
      change Ideal.Quotient.mk P (X v) ∈ TK
      have hv : Ideal.Quotient.mk P (X v) = Ideal.Quotient.mk P (X (τ (τ.symm v.1), v.2)) := by
        rw [τ.apply_symm_apply]
      rw [hv]
      exact hX_in_TK (τ.symm v.1) v.2
    exact (Subalgebra.mem_algebraicClosure S A).mp (hmap (Algebra.mem_top : f ∈ ⊤))
  have h1 : Algebra.trdeg K A ≤ Cardinal.mk B := Algebra.IsAlgebraic.trdeg_le_cardinalMk K B
  have h2 : Cardinal.mk B ≤ Cardinal.mk ((i : Fin n) × Fin (m i)) := Cardinal.mk_range_le
  have h3 : Cardinal.mk ((i : Fin n) × Fin (m i)) = ((∑ i : Fin n, m i : ℕ) : Cardinal) := by
    rw [Cardinal.mk_fintype, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  exact h1.trans (h2.trans h3.le)

/-! ### Part 3: Regime 3 (Permuted-decoupled, including `n = 0` and `n = 1`) -/

private lemma eq_C_of_vars_empty {K : Type} [Field K] {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} (h : f.vars = ∅) :
    f = C (coeff 0 f) := by
  rw [← totalDegree_eq_zero_iff_eq_C]
  unfold totalDegree
  rw [← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  intro m hm
  change m.sum (fun _ e => e) = 0
  have hm0 : m = 0 := by
    ext v
    by_contra hmv
    have hv : v ∈ f.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩
    rw [h] at hv
    exact Finset.notMem_empty v hv
  rw [hm0]
  simp

private lemma eq_zero_of_all_ord_bot_of_mem_prime {K : Type} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hP : P.IsPrime)
    {f : MvPolynomial (Fin n × ℕ) K} (hfP : f ∈ P) (hbot : ∀ j : Fin n, ord j f = ⊥) :
    f = 0 := by
  have hv : f.vars = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    exact (ord_eq_bot_iff v.1 f).mp (hbot v.1) v.2
  have hC : f = C (coeff 0 f) := eq_C_of_vars_empty hv
  by_cases hc : coeff 0 f = 0
  · rw [hC, hc, map_zero]
  · exfalso
    rw [hC] at hfP
    have hu : IsUnit (C (coeff 0 f) : MvPolynomial (Fin n × ℕ) K) :=
      (isUnit_iff_ne_zero.mpr hc).map C
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hfP hu)

private lemma decoupled_ord_ne_bot {K : Type} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0)
    (σ : Equiv.Perm (Fin n)) (hdec : ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥)
    (i₀ : Fin n) :
    ord i₀ (U (σ i₀)) ≠ ⊥ := by
  classical
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  intro hbot₀
  have hU₀_zero : U (σ i₀) = 0 := by
    refine eq_zero_of_all_ord_bot_of_mem_prime hP_prime (hP_U (σ i₀)) fun j => ?_
    by_cases hj : j = i₀
    · rwa [hj]
    · exact hdec i₀ j (Ne.symm hj)
  let α := {j : Fin n // j ≠ i₀} × ℕ
  let R₀ := MvPolynomial α K
  let ι : R₀ →ₐ[K] MvPolynomial (Fin n × ℕ) K := rename (fun v : α => (v.1.1, v.2))
  let P₀ : Ideal R₀ := Ideal.comap ι.toRingHom P
  let Q : Ideal (MvPolynomial (Fin n × ℕ) K) := Ideal.map ι.toRingHom P₀
  let splitEquiv : (Fin n × ℕ) ≃ ℕ ⊕ α :=
    { toFun := fun v => if h : v.1 = i₀ then Sum.inl v.2 else Sum.inr (⟨v.1, h⟩, v.2)
      invFun := fun s => Sum.elim (fun k => (i₀, k)) (fun v => (v.1.1, v.2)) s
      left_inv := fun v => by
        dsimp only
        split_ifs with h
        · exact Prod.ext h.symm rfl
        · rfl
      right_inv := fun s => by
        cases s with
        | inl k => simp
        | inr v =>
          dsimp only [Sum.elim_inr]
          rw [dif_neg v.1.2] }
  let e : MvPolynomial (Fin n × ℕ) K ≃ₐ[K] MvPolynomial ℕ R₀ :=
    (renameEquiv K splitEquiv).trans (sumAlgEquiv K ℕ α)
  have he_ι : ∀ p : R₀, e (ι p) = C p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      dsimp only [ι]
      rw [rename_C]
      exact e.commutes a
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add]
    | mul_X p₁ v h₁ =>
      rw [map_mul, map_mul, h₁, map_mul]
      congr 1
      dsimp only [e, ι, AlgEquiv.trans_apply]
      rw [rename_X, renameEquiv_apply, rename_X]
      dsimp only [splitEquiv, Equiv.coe_fn_mk]
      rw [dif_neg v.1.2]
      have hv_eq : (⟨v.1.1, v.1.2⟩, v.2) = v := Prod.ext (Subtype.eta v.1 v.1.2) rfl
      rw [hv_eq]
      exact sumRingEquiv_X_inr K ℕ α v
  have he_X_i₀ : ∀ k : ℕ, e (X (i₀, k)) = X k := by
    intro k
    dsimp only [e, AlgEquiv.trans_apply]
    rw [renameEquiv_apply, rename_X]
    dsimp only [splitEquiv, Equiv.coe_fn_mk]
    rw [dif_pos rfl]
    exact sumRingEquiv_X_inl K ℕ α k
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap ι.toRingHom
  have : IsDomain (R₀ ⧸ P₀) := Ideal.Quotient.isDomain P₀
  let π : MvPolynomial (Fin n × ℕ) K →+* MvPolynomial ℕ (R₀ ⧸ P₀) :=
    (MvPolynomial.map (Ideal.Quotient.mk P₀)).comp e.toRingHom
  have hQ_eq_ker : Q = RingHom.ker π := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change π (ι p) = 0
      dsimp only [π, RingHom.comp_apply]
      change MvPolynomial.map (Ideal.Quotient.mk P₀) (e (ι p)) = 0
      rw [he_ι p, map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · intro f hf
      change MvPolynomial.map (Ideal.Quotient.mk P₀) (e f) = 0 at hf
      have hcoeff : ∀ d : ℕ →₀ ℕ, (e f).coeff d ∈ P₀ := by
        intro d
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hf, coeff_zero]
      have hdecomp : e f = ∑ d ∈ (e f).support, C ((e f).coeff d) * monomial d (1 : R₀) := by
        conv_lhs => rw [as_sum (e f)]
        refine Finset.sum_congr rfl fun d _ => by rw [C_mul_monomial, mul_one]
      have hf_eq : f = ∑ d ∈ (e f).support, ι ((e f).coeff d) * e.symm (monomial d (1 : R₀)) := by
        apply e.injective
        rw [map_sum]
        conv_lhs => rw [hdecomp]
        refine Finset.sum_congr rfl fun d _ => by
          rw [map_mul, he_ι, e.apply_symm_apply]
      rw [hf_eq]
      exact Q.sum_mem fun d _ =>
        Q.mul_mem_right _ (Ideal.mem_map_of_mem ι.toRingHom (hcoeff d))
  have hQ_prime : Q.IsPrime := by
    rw [hQ_eq_ker]
    exact RingHom.ker_isPrime π
  have hQ_le_P : Q ≤ P := Ideal.map_comap_le
  have hQ_U : ∀ r : Fin n, U r ∈ Q := by
    intro r
    let j := σ.symm r
    have hr : r = σ j := (σ.apply_symm_apply r).symm
    rw [hr]
    by_cases hj : j = i₀
    · rw [hj, hU₀_zero]; exact Q.zero_mem
    · have hsupp : U (σ j) ∈ supported K (Set.range (fun v : α => (v.1.1, v.2))) := by
        rw [mem_supported]
        intro v hv
        have hv1 : v.1 = j := by
          by_contra hne
          exact (ord_eq_bot_iff v.1 (U (σ j))).mp (hdec j v.1 (Ne.symm hne)) v.2
            (Finset.mem_coe.mp hv)
        exact ⟨(⟨j, hj⟩, v.2), Prod.ext hv1.symm rfl⟩
      rw [supported_eq_adjoin_X] at hsupp
      have hrange : U (σ j) ∈ Set.range ι := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsupp
        · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
          exact ⟨X v, by dsimp only [ι]; rw [rename_X]⟩
        · intro c
          exact ⟨C c, by dsimp only [ι]; rw [rename_C]; rfl⟩
        · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
          exact ⟨p₁ + p₂, map_add ι p₁ p₂⟩
        · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
          exact ⟨p₁ * p₂, map_mul ι p₁ p₂⟩
      obtain ⟨u₀, hu₀⟩ := hrange
      have hu₀_mem : u₀ ∈ P₀ := by
        change ι u₀ ∈ P
        rw [hu₀]
        exact hP_U (σ j)
      rw [← hu₀]
      exact Ideal.mem_map_of_mem ι.toRingHom hu₀_mem
  let diffDeriv₀ : R₀ → R₀ := fun f =>
    (∑ m ∈ f.support, monomial m (δ (f.coeff m))) +
      mkDerivation K (fun v : α => (X (v.1, v.2 + 1) : R₀)) f
  have hι_diff : ∀ p : R₀, ι (diffDeriv₀ p) = diffDeriv δ (ι p) := by
    intro p
    have hι_inj : Function.Injective (fun v : α => (v.1.1, v.2)) := fun a b h => by
      cases a; cases b
      have h1 : _ = _ := congrArg Prod.fst h
      have h2 : _ = _ := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) h2
    dsimp only [diffDeriv₀, diffDeriv]
    rw [map_add]
    congr 1
    · ext m
      rw [coeff_coeffPart]
      dsimp only [ι]
      rw [map_sum, coeff_sum]
      have hsum_eq : ∑ x ∈ p.support, coeff m ((rename fun v : α => (v.1.1, v.2)) (monomial x (δ (p.coeff x)))) =
          ∑ x ∈ p.support, if Finsupp.mapDomain (fun v : α => (v.1.1, v.2)) x = m then δ (p.coeff x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [rename_monomial, coeff_monomial]
      rw [hsum_eq]
      by_cases hex : ∃ m₀ : α →₀ ℕ, Finsupp.mapDomain (fun v : α => (v.1.1, v.2)) m₀ = m
      · obtain ⟨m₀, rfl⟩ := hex
        have h1 : ∑ x ∈ p.support,
            (if Finsupp.mapDomain (fun v : α => (v.1.1, v.2)) x =
                Finsupp.mapDomain (fun v : α => (v.1.1, v.2)) m₀
              then δ (p.coeff x) else 0) =
            ∑ x ∈ p.support, (if x = m₀ then δ (p.coeff x) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [(Finsupp.mapDomain_injective hι_inj).eq_iff]
        rw [h1, Finset.sum_ite_eq', coeff_rename_mapDomain _ hι_inj]
        split_ifs with hm₀
        · rfl
        · rw [mem_support_iff, not_not] at hm₀
          rw [hm₀, map_zero]
      · have hzero_l : ∑ x ∈ p.support,
            (if Finsupp.mapDomain (fun v : α => (v.1.1, v.2)) x = m then δ (p.coeff x) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => if_neg fun hxm => hex ⟨x, hxm⟩
        have hzero_r : coeff m (rename (fun v : α => (v.1.1, v.2)) p) = 0 := by
          rw [coeff_rename_eq_zero]
          intro x hxm
          exact absurd ⟨x, hxm⟩ hex
        rw [hzero_l, hzero_r, map_zero]
    · induction p using MvPolynomial.induction_on with
      | C a =>
        dsimp only [ι]
        rw [derivation_C, map_zero, rename_C, derivation_C]
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X p₁ v h₁ =>
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mkDerivation_X, map_add, map_mul,
          map_mul, h₁, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        dsimp only [ι]
        rw [rename_X, rename_X, mkDerivation_X]
  have hQ_diff : ∀ f ∈ Q, diffDeriv δ f ∈ Q := by
    intro f hf
    change f ∈ Ideal.span (ι.toRingHom '' (P₀ : Set R₀)) at hf
    refine Submodule.span_induction (p := fun y _ => diffDeriv δ y ∈ Q) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨p₀, hp₀, rfl⟩
      change diffDeriv δ (ι p₀) ∈ Q
      rw [← hι_diff p₀]
      have hdp₀ : diffDeriv₀ p₀ ∈ P₀ := by
        change ι (diffDeriv₀ p₀) ∈ P
        rw [hι_diff p₀]
        exact hP_diff _ hp₀
      exact Ideal.mem_map_of_mem ι.toRingHom hdp₀
    · rw [diffDeriv_zero]; exact Q.zero_mem
    · intro a b _ _ ha hb; rw [diffDeriv_add]; exact Q.add_mem ha hb
    · intro r a haQ ha
      rw [smul_eq_mul, diffDeriv_mul]
      exact Q.add_mem (Q.mul_mem_left r ha) (Q.mul_mem_left (diffDeriv δ r) haQ)
  have hPQ : P = Q := le_antisymm (hcomp.2 ⟨hQ_prime, hQ_diff, hQ_U⟩ hQ_le_P) hQ_le_P
  let π_quot : (MvPolynomial (Fin n × ℕ) K ⧸ P) →+* MvPolynomial ℕ (R₀ ⧸ P₀) :=
    Ideal.Quotient.lift P π (fun f hf => by
      rw [hPQ, hQ_eq_ker] at hf
      exact hf)
  have hind : AlgebraicIndependent K (fun k : ℕ => Ideal.Quotient.mk P (X (i₀, k))) := by
    rw [algebraicIndependent_iff]
    intro F hF
    have hmap_F : ∀ G : MvPolynomial ℕ K,
        π_quot (aeval (fun k : ℕ => Ideal.Quotient.mk P (X (i₀, k))) G) =
          MvPolynomial.map (algebraMap K (R₀ ⧸ P₀)) G := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C, map_C]
        change π (C a) = C (Ideal.Quotient.mk P₀ (C a))
        dsimp only [π, RingHom.comp_apply]
        change MvPolynomial.map (Ideal.Quotient.mk P₀) (e (C a)) = C (Ideal.Quotient.mk P₀ (C a))
        have heC : e (C a) = C (C a) := e.commutes a
        rw [heC, map_C]
      | add G₁ G₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X G₁ k h₁ =>
        rw [map_mul, aeval_X, map_mul, h₁, map_mul, map_X]
        congr 1
        change π (X (i₀, k)) = X k
        dsimp only [π, RingHom.comp_apply]
        change MvPolynomial.map (Ideal.Quotient.mk P₀) (e (X (i₀, k))) = X k
        rw [he_X_i₀ k, map_X]
    have h0 : MvPolynomial.map (algebraMap K (R₀ ⧸ P₀)) F = 0 := by
      rw [← hmap_F F, hF, map_zero]
    have hinj : Function.Injective (algebraMap K (R₀ ⧸ P₀)) := RingHom.injective _
    exact (MvPolynomial.map_injective _ hinj) (by rw [h0, map_zero])
  have hle : Cardinal.aleph0 ≤ Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) := by
    have h1 := hind.lift_cardinalMk_le_trdeg
    simpa only [Cardinal.lift_id, Cardinal.mk_nat] using h1
  exact not_lt_of_ge hle hfin

private lemma exists_minimal_univariate_poly {K : Type} [Field K] [CharZero K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (hP : P.IsPrime)
    (i : Fin n) (u : MvPolynomial (Fin n × ℕ) K) (m : ℕ)
    (huP : u ∈ P) (hu_ord : ord i u = (m : WithBot ℕ))
    (hu_dec : ∀ j : Fin n, j ≠ i → ord j u = ⊥) :
    ∃ (k : ℕ) (g : MvPolynomial (Fin n × ℕ) K),
      k ≤ m ∧ g ∈ P ∧ ord i g = (k : WithBot ℕ) ∧
      (∀ j : Fin n, j ≠ i → ord j g = ⊥) ∧ pderiv (i, k) g ∉ P := by
  classical
  let hasOrd : ℕ → Prop := fun k =>
    ∃ g : MvPolynomial (Fin n × ℕ) K,
      g ∈ P ∧ ord i g = (k : WithBot ℕ) ∧ ∀ j : Fin n, j ≠ i → ord j g = ⊥
  have hex_k : ∃ k, hasOrd k := ⟨m, u, huP, hu_ord, hu_dec⟩
  let k := Nat.find hex_k
  have hk_le : k ≤ m := Nat.find_min' hex_k ⟨u, huP, hu_ord, hu_dec⟩
  have hk_spec : hasOrd k := Nat.find_spec hex_k
  let hasDeg : ℕ → Prop := fun d =>
    ∃ g : MvPolynomial (Fin n × ℕ) K,
      g ∈ P ∧ ord i g = (k : WithBot ℕ) ∧
      (∀ j : Fin n, j ≠ i → ord j g = ⊥) ∧ degreeOf (i, k) g = d
  obtain ⟨g₀, hg₀P, hg₀ord, hg₀dec⟩ := hk_spec
  have hex_d : ∃ d, hasDeg d := ⟨degreeOf (i, k) g₀, g₀, hg₀P, hg₀ord, hg₀dec, rfl⟩
  let d := Nat.find hex_d
  obtain ⟨g, hgP, hgord, hgdec, hgdeg⟩ := Nat.find_spec hex_d
  change degreeOf (i, k) g = d at hgdeg
  refine ⟨k, g, hk_le, hgP, hgord, hgdec, ?_⟩
  intro hsepP
  let v : Fin n × ℕ := (i, k)
  let s : MvPolynomial (Fin n × ℕ) K := pderiv v g
  have hv_mem : v ∈ g.vars := mem_vars_of_ord_eq_coe i g k hgord
  obtain ⟨mon₀, hmon₀_supp, hmon₀_v⟩ := (mem_vars_iff_mem_support v).mp hv_mem
  have hd_pos : 0 < d := by
    rw [← hgdeg, degreeOf_eq_sup]
    have h1 : mon₀ v ≤ g.support.sup (fun mon => mon v) :=
      Finset.le_sup (f := fun mon : (Fin n × ℕ) →₀ ℕ => mon v) hmon₀_supp
    have h2 : 0 < mon₀ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmon₀_v)
    exact lt_of_lt_of_le h2 h1
  have hsupp_ne : g.support.Nonempty := ⟨mon₀, hmon₀_supp⟩
  obtain ⟨mon, hmon_supp, hmon_sup⟩ := Finset.exists_mem_eq_sup g.support hsupp_ne (fun m => m v)
  have hmon_v : mon v = d := by
    rw [← hgdeg, degreeOf_eq_sup]
    exact hmon_sup.symm
  let mon' : (Fin n × ℕ) →₀ ℕ := mon - Finsupp.single v 1
  have hmon'_add : mon' + Finsupp.single v 1 = mon := by
    ext w
    simp only [mon', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hw
    · subst hw; omega
    · omega
  have hmon'_v : mon' v + 1 = d := by
    have : (mon' + Finsupp.single v (1 : ℕ)) v = mon v := congrArg (fun f => f v) hmon'_add
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    have h0 : coeff mon' s = 0 := by rw [hs0, coeff_zero]
    rw [coeff_pderiv, hmon'_add] at h0
    have hc1 : coeff mon g ≠ 0 := mem_support_iff.mp hmon_supp
    have hc2 : ((mon' v : K) + 1) ≠ 0 := by
      have : ((mon' v : K) + 1) = ((d : ℕ) : K) := by
        rw [← hmon'_v]; push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    exact mul_ne_zero hc1 hc2 h0
  have hs_dec : ∀ j : Fin n, j ≠ i → ord j s = ⊥ := fun j hj =>
    le_bot_iff.mp ((ord_mono_of_vars_subset j (vars_pderiv_subset v g)).trans (hgdec j hj).le)
  have hs_ord_le : ord i s ≤ (k : WithBot ℕ) :=
    (ord_mono_of_vars_subset i (vars_pderiv_subset v g)).trans hgord.le
  cases hs_ord : ord i s with
  | bot =>
    have hs0 : s = 0 := eq_zero_of_all_ord_bot_of_mem_prime hP hsepP fun j => by
      by_cases hj : j = i
      · rwa [hj]
      · exact hs_dec j hj
    exact hs_ne hs0
  | coe k' =>
    rw [hs_ord] at hs_ord_le
    have hk'le : k' ≤ k := WithBot.coe_le_coe.mp hs_ord_le
    rcases lt_or_eq_of_le hk'le with hk'lt | rfl
    · exact Nat.find_min hex_k hk'lt ⟨s, hsepP, hs_ord, hs_dec⟩
    · have hs_deg_lt : degreeOf v s < d := by
        rw [degreeOf_eq_sup]
        have hle : s.support.sup (fun m => m v) ≤ d - 1 := by
          rw [Finset.sup_le_iff]
          intro m hm
          rw [mem_support_iff, coeff_pderiv] at hm
          have hsupp_m : m + Finsupp.single v 1 ∈ g.support :=
            mem_support_iff.mpr (left_ne_zero_of_mul hm)
          have hmv : (m + Finsupp.single v (1 : ℕ)) v ≤ d := by
            rw [← hgdeg, degreeOf_eq_sup]
            exact Finset.le_sup (f := fun mon : (Fin n × ℕ) →₀ ℕ => mon v) hsupp_m
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hmv
          omega
        omega
      exact Nat.find_min hex_d hs_deg_lt ⟨s, hsepP, hs_ord, hs_dec, rfl⟩

private lemma withBot_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : WithBot ℕ) = ∑ i ∈ s, (f i : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
    rfl

private lemma regime_decoupled {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0)
    (σ : Equiv.Perm (Fin n)) (hdec : ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) :
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal) := by
  classical
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  have hne_bot : ∀ i : Fin n, ∃ m : ℕ, ord i (U (σ i)) = (m : WithBot ℕ) := by
    intro i
    have h := decoupled_ord_ne_bot δ U P hcomp hfin σ hdec i
    cases hord : ord i (U (σ i)) with
    | bot => exact absurd hord h
    | coe m => exact ⟨m, rfl⟩
  choose m hm using hne_bot
  have hJ : jacobiNumber U = ((∑ i : Fin n, m i : ℕ) : WithBot ℕ) := by
    unfold jacobiNumber
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro τ _
      by_cases hτσ : τ = σ
      · subst hτσ
        simp only [hm]
        exact le_of_eq (withBot_coe_sum Finset.univ m).symm
      · have hex : ∃ i : Fin n, τ i ≠ σ i := by
          by_contra hall
          push Not at hall
          exact hτσ (Equiv.ext hall)
        obtain ⟨i, hi⟩ := hex
        let j := σ.symm (τ i)
        have hji : j ≠ i := fun h => hi ((σ.apply_symm_apply (τ i)).symm.trans (congrArg σ h))
        have hbot_i : ord i (U (τ i)) = ⊥ := by
          have : τ i = σ j := (σ.apply_symm_apply (τ i)).symm
          rw [this]
          exact hdec j i hji
        have hsum_bot : ∑ i' : Fin n, ord i' (U (τ i')) = ⊥ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hbot_i, WithBot.bot_add]
        rw [hsum_bot]
        exact bot_le
    · have hle : ∑ i : Fin n, ord i (U (σ i)) ≤
          Finset.univ.sup (fun τ : Equiv.Perm (Fin n) => ∑ i, ord i (U (τ i))) :=
        Finset.le_sup (f := fun τ : Equiv.Perm (Fin n) => ∑ i, ord i (U (τ i))) (Finset.mem_univ σ)
      refine le_trans ?_ hle
      simp only [hm]
      exact le_of_eq (withBot_coe_sum Finset.univ m)
  have hmin : ∀ i : Fin n, ∃ k : ℕ, ∃ g : MvPolynomial (Fin n × ℕ) K,
      k ≤ m i ∧ g ∈ P ∧ ord i g = (k : WithBot ℕ) ∧
      (∀ j : Fin n, j ≠ i → ord j g = ⊥) ∧ pderiv (i, k) g ∉ P := fun i =>
    exists_minimal_univariate_poly P hP_prime i (U (σ i)) (m i) (hP_U (σ i)) (hm i)
      (fun j hj => hdec i j (Ne.symm hj))
  choose k g hkle hgP hgord hgdec hgsep using hmin
  have htr : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤
      ((∑ i : Fin n, k i : ℕ) : Cardinal) :=
    trdeg_le_of_triangular δ P hP_diff (Equiv.refl (Fin n)) k g hgP hgord
      (fun i j hij => hgdec i j (ne_of_gt hij)) hgsep
  have hsum_le : ∑ i : Fin n, k i ≤ ∑ i : Fin n, m i := Finset.sum_le_sum fun i _ => hkle i
  exact ⟨∑ i : Fin n, m i, hJ, htr.trans (Nat.cast_le.mpr hsum_le)⟩

/-! ### Part 4: Regime 4 (Non-singular permuted-triangular) -/

private lemma regime_triangular {K : Type} [Field K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ)
    (htri : ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
      (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
      pderiv (τ i, m i) (U (σ i)) ∉ P) :
    ∃ M : ℕ, jacobiNumber U = (M : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (M : Cardinal) := by
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  let π : Equiv.Perm (Fin n) := τ.symm.trans σ
  have hJ_ge : ((∑ i : Fin n, m i : ℕ) : WithBot ℕ) ≤ jacobiNumber U := by
    unfold jacobiNumber
    have hle : ∑ a : Fin n, ord a (U (π a)) ≤
        Finset.univ.sup (fun ρ : Equiv.Perm (Fin n) => ∑ a, ord a (U (ρ a))) :=
      Finset.le_sup (f := fun ρ : Equiv.Perm (Fin n) => ∑ a, ord a (U (ρ a))) (Finset.mem_univ π)
    refine le_trans ?_ hle
    have hterm : ∀ a : Fin n, ord a (U (π a)) = (m (τ.symm a) : WithBot ℕ) := by
      intro a
      have h1 := (htri (τ.symm a)).1
      rwa [τ.apply_symm_apply] at h1
    simp_rw [hterm]
    rw [← withBot_coe_sum Finset.univ (fun a => m (τ.symm a)), Equiv.sum_comp τ.symm m]
  cases hJ : jacobiNumber U with
  | bot =>
    rw [hJ] at hJ_ge
    exact absurd (le_bot_iff.mp hJ_ge) WithBot.coe_ne_bot
  | coe M =>
    rw [hJ] at hJ_ge
    have hM_ge : ∑ i : Fin n, m i ≤ M := WithBot.coe_le_coe.mp hJ_ge
    have htr : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤
        ((∑ i : Fin n, m i : ℕ) : Cardinal) :=
      trdeg_le_of_triangular δ P hP_diff τ m (fun i => U (σ i))
        (fun i => hP_U (σ i)) (fun i => (htri i).1) (fun i j hij => (htri i).2.1 j hij)
        (fun i => (htri i).2.2)
    exact ⟨M, rfl, htr.trans (Nat.cast_le.mpr hM_ge)⟩

end WpcJacobiBoundH1

theorem OMA.solution : OMA.R_wpc_jacobi_bound_conjecture_R1.H1 := by
  intro K _ _ δ n U P hcomp hfin hcase
  rcases hcase with rfl | rfl | ⟨σ, hdec⟩ | ⟨σ, τ, m, htri⟩
  · exact WpcJacobiBoundH1.regime_decoupled δ 0 U P hcomp hfin (Equiv.refl (Fin 0))
      (fun i => Fin.elim0 i)
  · exact WpcJacobiBoundH1.regime_decoupled δ 1 U P hcomp hfin (Equiv.refl (Fin 1))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · exact WpcJacobiBoundH1.regime_decoupled δ n U P hcomp hfin σ hdec
  · exact WpcJacobiBoundH1.regime_triangular δ n U P hcomp σ τ m htri
