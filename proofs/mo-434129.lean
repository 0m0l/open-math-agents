import OMAStatements.S_mo_434129
import Mathlib

private lemma isDC_of_isAdicComplete {R : Type*} [CommRing R] (f : R)
    (M : Type*) [AddCommGroup M] [Module R M] (hM : IsAdicComplete (Ideal.span {f}) M) :
    Function.Bijective (fun x : ℕ → M => fun n => x n - f • x (n + 1)) := by
  have hmem : ∀ (k : ℕ) (m : M), m ∈ (Ideal.span {f}) ^ k • (⊤ : Submodule R M) ↔
      ∃ y : M, m = f ^ k • y := by
    intro k m
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩
  constructor
  · intro x y hxy
    have hdiff : ∀ n, x n - y n = f • (x (n + 1) - y (n + 1)) := fun n => by
      have h := congrFun hxy n
      have h1 : x n - f • x (n + 1) = y n - f • y (n + 1) := h
      rw [smul_sub]
      calc x n - y n = (x n - f • x (n + 1)) + f • x (n + 1) - y n := by abel
        _ = (y n - f • y (n + 1)) + f • x (n + 1) - y n := by rw [h1]
        _ = f • x (n + 1) - f • y (n + 1) := by abel
    have hpow : ∀ k n, x n - y n = f ^ k • (x (n + k) - y (n + k)) := by
      intro k
      induction k with
      | zero => intro n; simp
      | succ k ih =>
        intro n
        rw [ih n, hdiff (n + k), ← mul_smul, ← pow_succ, Nat.add_assoc]
    funext n
    have hsub : x n - y n = 0 :=
      (hM.toIsHausdorff.haus (x n - y n)) fun k => by
        rw [SModEq.zero, hmem]
        exact ⟨x (n + k) - y (n + k), hpow k n⟩
    exact sub_eq_zero.mp hsub
  · intro y
    -- x n = ∑_{k=0}^∞ f^k • y (n + k)
    have hconv : ∀ n : ℕ, ∃ z : M, ∀ k : ℕ,
        z ≡ ∑ j ∈ Finset.range k, f ^ j • y (n + j)
          [SMOD (Ideal.span {f}) ^ k • (⊤ : Submodule R M)] := by
      intro n
      refine (hM.toIsPrecomplete.prec (f := fun k => ∑ j ∈ Finset.range k, f ^ j • y (n + j))
        (fun {m k} hmk => ?_)).imp fun z hz k => (hz k).symm
      rw [SModEq.sub_mem, hmem]
      have hsplit : ∑ j ∈ Finset.range k, f ^ j • y (n + j) -
          ∑ j ∈ Finset.range m, f ^ j • y (n + j) =
          ∑ j ∈ Finset.Ico m k, f ^ j • y (n + j) := by
        rw [← Finset.sum_range_add_sum_Ico _ hmk]; abel
      rw [← neg_sub, hsplit]
      refine ⟨-(∑ j ∈ Finset.Ico m k, f ^ (j - m) • y (n + j)), ?_⟩
      rw [smul_neg, neg_inj, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hj.1]
    choose x hx using hconv
    refine ⟨x, ?_⟩
    funext n
    have hzero : (x n - f • x (n + 1)) - y n = 0 :=
      hM.toIsHausdorff.haus _ fun k => by
        rw [SModEq.zero]
        have h1 := hx n (k + 1)
        have h2 := hx (n + 1) k
        rw [SModEq.sub_mem, hmem] at h1 h2
        obtain ⟨u, hu⟩ := h1
        obtain ⟨v, hv⟩ := h2
        have hsum : ∑ j ∈ Finset.range (k + 1), f ^ j • y (n + j) =
            y n + f • ∑ j ∈ Finset.range k, f ^ j • y (n + 1 + j) := by
          rw [Finset.sum_range_succ', pow_zero, one_smul, Nat.add_zero, Finset.smul_sum,
            add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', mul_smul, Nat.add_right_comm, Nat.add_assoc]
        rw [hmem]
        refine ⟨f • u - f • v, ?_⟩
        calc (x n - f • x (n + 1)) - y n
            = (x n - ∑ j ∈ Finset.range (k + 1), f ^ j • y (n + j)) -
              f • (x (n + 1) - ∑ j ∈ Finset.range k, f ^ j • y (n + 1 + j)) := by
              rw [hsum, smul_sub]; abel
          _ = f ^ (k + 1) • u - f • (f ^ k • v) := by rw [hu, hv]
          _ = f ^ k • (f • u - f • v) := by
              rw [smul_sub, ← mul_smul f (f ^ k) v, ← mul_smul (f ^ k) f v, mul_comm (f ^ k) f,
                ← mul_smul (f ^ k) f u, mul_comm (f ^ k) f, ← pow_succ']
    exact sub_eq_zero.mp hzero

private lemma isDC_two_of_three {R : Type*} [CommRing R] (f : R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (i : M₁ →ₗ[R] M₂) (p : M₂ →ₗ[R] M₃)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p) :
    (Function.Bijective (fun x : ℕ → M₁ => fun n => x n - f • x (n + 1)) ∧
     Function.Bijective (fun x : ℕ → M₃ => fun n => x n - f • x (n + 1)) →
     Function.Bijective (fun x : ℕ → M₂ => fun n => x n - f • x (n + 1))) ∧
    (Function.Bijective (fun x : ℕ → M₁ => fun n => x n - f • x (n + 1)) ∧
     Function.Bijective (fun x : ℕ → M₂ => fun n => x n - f • x (n + 1)) →
     Function.Bijective (fun x : ℕ → M₃ => fun n => x n - f • x (n + 1))) ∧
    (Function.Bijective (fun x : ℕ → M₂ => fun n => x n - f • x (n + 1)) ∧
     Function.Bijective (fun x : ℕ → M₃ => fun n => x n - f • x (n + 1)) →
     Function.Bijective (fun x : ℕ → M₁ => fun n => x n - f • x (n + 1))) := by
  let δ₁ : (ℕ → M₁) → (ℕ → M₁) := fun x n => x n - f • x (n + 1)
  let δ₂ : (ℕ → M₂) → (ℕ → M₂) := fun x n => x n - f • x (n + 1)
  let δ₃ : (ℕ → M₃) → (ℕ → M₃) := fun x n => x n - f • x (n + 1)
  have hδi : ∀ x n, δ₂ (i ∘ x) n = i (δ₁ x n) := fun x n => by
    simp [δ₁, δ₂, map_sub, map_smul]
  have hδp : ∀ x n, δ₃ (p ∘ x) n = p (δ₂ x n) := fun x n => by
    simp [δ₂, δ₃, map_sub, map_smul]
  have hker_eq : ∀ y : M₂, p y = 0 → ∃ x : M₁, i x = y := fun y hy => by
    have : y ∈ LinearMap.range i := by rw [hex]; exact hy
    exact this
  have hpi : ∀ x : M₁, p (i x) = 0 := fun x => by
    have : i x ∈ LinearMap.ker p := by rw [← hex]; exact ⟨x, rfl⟩
    exact this
  have hδ₁_zero : δ₁ 0 = 0 := by funext n; simp [δ₁]
  have hδ₂_zero : δ₂ 0 = 0 := by funext n; simp [δ₂]
  have hδ₃_zero : δ₃ 0 = 0 := by funext n; simp [δ₃]
  refine ⟨?_, ?_, ?_⟩
  · -- (M1, M3) -> M2
    rintro ⟨⟨h1i, h1s⟩, ⟨h3i, h3s⟩⟩
    have h1i' : ∀ a b, δ₁ a = δ₁ b → a = b := h1i
    have h1s' : ∀ a, ∃ b, δ₁ b = a := h1s
    have h3i' : ∀ a b, δ₃ a = δ₃ b → a = b := h3i
    have h3s' : ∀ a, ∃ b, δ₃ b = a := h3s
    constructor
    · intro x y hxy
      have hxy' : δ₂ x = δ₂ y := hxy
      have hp_eq : δ₃ (p ∘ x) = δ₃ (p ∘ y) := by
        funext n; rw [hδp, hδp, congrFun hxy' n]
      have hpx : p ∘ x = p ∘ y := h3i' _ _ hp_eq
      have hpre : ∀ n, ∃ a : M₁, i a = x n - y n := fun n =>
        hker_eq _ (by rw [map_sub, sub_eq_zero]; exact congrFun hpx n)
      choose a ha using hpre
      have hda : δ₁ a = 0 := by
        funext n; apply hi
        change i (δ₁ a n) = i 0
        rw [map_zero, ← hδi]
        have : δ₂ (i ∘ a) n = δ₂ x n - δ₂ y n := by
          dsimp [δ₂]; rw [ha n, ha (n + 1), smul_sub]; abel
        rw [this, congrFun hxy' n, sub_self]
      have ha0 : a = 0 := h1i' a 0 (by rw [hda, hδ₁_zero])
      funext n
      have := ha n; rw [ha0] at this; simp at this
      exact sub_eq_zero.mp this.symm
    · intro y
      obtain ⟨z3, hz3⟩ := h3s' (p ∘ y)
      have hlift : ∀ n, ∃ x : M₂, p x = z3 n := fun n => hp (z3 n)
      choose x hx using hlift
      have hpre : ∀ n, ∃ a : M₁, i a = y n - δ₂ x n := fun n =>
        hker_eq _ (by
          rw [map_sub, ← hδp]
          have : p ∘ x = z3 := funext hx
          rw [this, congrFun hz3 n]; exact sub_self _)
      choose a ha using hpre
      obtain ⟨b, hb⟩ := h1s' a
      refine ⟨x + i ∘ b, ?_⟩
      change δ₂ (x + i ∘ b) = y
      funext n
      have : δ₂ (x + i ∘ b) n = δ₂ x n + δ₂ (i ∘ b) n := by
        dsimp [δ₂]; simp [smul_add]; abel
      rw [this, hδi, congrFun hb n, ha n]; abel
  · -- (M1, M2) -> M3
    rintro ⟨⟨h1i, h1s⟩, ⟨h2i, h2s⟩⟩
    have h1s' : ∀ a, ∃ b, δ₁ b = a := h1s
    have h2i' : ∀ a b, δ₂ a = δ₂ b → a = b := h2i
    have h2s' : ∀ a, ∃ b, δ₂ b = a := h2s
    constructor
    · intro z1 z2 hz
      have hz' : δ₃ z1 = δ₃ z2 := hz
      have hpre : ∀ n, ∃ x : M₂, p x = z1 n - z2 n := fun n => hp _
      choose x hx using hpre
      have hdx_ker : ∀ n, p (δ₂ x n) = 0 := fun n => by
        rw [← hδp]
        have : δ₃ (p ∘ x) n = δ₃ z1 n - δ₃ z2 n := by
          dsimp [δ₃]; rw [hx n, hx (n + 1), smul_sub]; abel
        rw [this, congrFun hz' n, sub_self]
      choose a ha using fun n => hker_eq _ (hdx_ker n)
      obtain ⟨b, hb⟩ := h1s' a
      have heq : x - i ∘ b = 0 := h2i' _ 0 (by
        rw [hδ₂_zero]; funext n
        have : δ₂ (x - i ∘ b) n = δ₂ x n - δ₂ (i ∘ b) n := by
          dsimp [δ₂]; simp [smul_sub]; abel
        rw [this, hδi, congrFun hb n, ha n, sub_self]; rfl)
      funext n
      have hxn : x n = i (b n) := sub_eq_zero.mp (congrFun heq n)
      have := hx n; rw [hxn, hpi] at this
      exact sub_eq_zero.mp this.symm
    · intro z
      choose y hy using fun n => hp (z n)
      obtain ⟨x, hx⟩ := h2s' y
      refine ⟨p ∘ x, ?_⟩
      change δ₃ (p ∘ x) = z
      funext n; rw [hδp, congrFun hx n, hy n]
  · -- (M2, M3) -> M1
    rintro ⟨⟨h2i, h2s⟩, ⟨h3i, h3s⟩⟩
    have h2i' : ∀ a b, δ₂ a = δ₂ b → a = b := h2i
    have h2s' : ∀ a, ∃ b, δ₂ b = a := h2s
    have h3i' : ∀ a b, δ₃ a = δ₃ b → a = b := h3i
    constructor
    · intro a b hab
      have hab' : δ₁ a = δ₁ b := hab
      have hia : i ∘ a = i ∘ b := h2i' _ _ (by funext n; rw [hδi, hδi, congrFun hab' n])
      funext n; exact hi (congrFun hia n)
    · intro a
      obtain ⟨x, hx⟩ := h2s' (i ∘ a)
      have hpx0 : p ∘ x = 0 := h3i' _ 0 (by
        rw [hδ₃_zero]; funext n; rw [hδp, congrFun hx n]; exact hpi (a n))
      choose b hb using fun n => hker_eq _ (congrFun hpx0 n)
      refine ⟨b, ?_⟩
      change δ₁ b = a
      funext n; apply hi; rw [← hδi]
      have : i ∘ b = x := funext hb
      rw [this, congrFun hx n]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_434129.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact free resolution 0 → (ℕ →₀ R) → (ℕ →₀ R) → Localization.Away f → 0
    intro R _ f
    let d : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
      Finsupp.linearCombination R fun n => Finsupp.single n (1 : R) - f • Finsupp.single (n + 1) 1
    let ε : (ℕ →₀ R) →ₗ[R] Localization.Away f :=
      Finsupp.linearCombination R fun n => Localization.mk (1 : R) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    have hd_single : ∀ n : ℕ,
        d (Finsupp.single n 1) = Finsupp.single n 1 - f • Finsupp.single (n + 1) 1 := fun n => by
      simp [d]
    have hε_single : ∀ n : ℕ,
        ε (Finsupp.single n 1) = Localization.mk 1 (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := fun n => by
      simp [ε]
    have hd_coeff : ∀ (x : ℕ →₀ R) (n : ℕ),
        d x n = match n with | 0 => x 0 | k + 1 => x (k + 1) - f * x k := by
      intro x n
      induction x using Finsupp.induction_linear with
      | zero => cases n <;> simp
      | add a b iha ihb =>
        rw [map_add, Finsupp.add_apply, iha, ihb]
        cases n <;> simp [Finsupp.add_apply]; ring
      | single m r =>
        have hsmul : d (Finsupp.single m r) = r • d (Finsupp.single m 1) := by
          rw [← Finsupp.smul_single_one, map_smul]
        rw [hsmul, hd_single, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.smul_apply]
        cases n with
        | zero =>
          simp [Finsupp.single_apply]
        | succ k =>
          simp [Finsupp.single_apply]
          by_cases h1 : m = k + 1 <;> by_cases h2 : m = k <;> simp [h1, h2, mul_comm]
    refine ⟨d, ε, hd_single, hε_single, ?_, ?_, ?_⟩
    · -- d injective
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Finsupp.ext; intro n
      induction n with
      | zero =>
        have := hd_coeff x 0; rw [hx] at this; simpa using this.symm
      | succ k ih =>
        have := hd_coeff x (k + 1); rw [hx] at this
        dsimp only at this
        have h0 : x k = 0 := by simpa using ih
        rw [h0] at this
        simpa using this.symm
    · -- ε surjective
      intro z
      refine Localization.induction_on z fun ⟨a, ⟨s, n, hs⟩⟩ => ?_
      refine ⟨Finsupp.single n a, ?_⟩
      have ha : Finsupp.single n a = a • Finsupp.single n (1 : R) := by
        rw [Finsupp.smul_single_one]
      rw [ha, map_smul, hε_single]
      rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      dsimp; rw [← hs]; ring
    · -- range d = ker ε
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change ε (d x) = 0
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => rw [map_add, map_add, iha, ihb, add_zero]
        | single n r =>
          have h1 : Finsupp.single n r = r • Finsupp.single n (1 : R) := by
            rw [Finsupp.smul_single_one]
          rw [h1, map_smul, map_smul, hd_single, map_sub, map_smul, hε_single, hε_single]
          have heq : f • Localization.mk (1 : R) (⟨f ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers f) =
              Localization.mk 1 (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
            rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; dsimp; ring
          rw [heq, sub_self, smul_zero]
      · intro x hx
        change ε x = 0 at hx
        -- Write x = ∑_{n ≤ N} c_n e_n; telescope via d(e_k) = e_k - f e_{k+1}
        let N := x.support.sup id
        have hsupp : ∀ n, N < n → x n = 0 := fun n hn => by
          by_contra hne
          have hmem : n ∈ x.support := Finsupp.mem_support_iff.mpr hne
          have : n ≤ N := Finset.le_sup (f := id) hmem
          omega
        have hsum_eq : x = ∑ n ∈ Finset.range (N + 1), x n • Finsupp.single n (1 : R) := by
          apply Finsupp.ext; intro m
          rw [Finsupp.finsetSum_apply]
          by_cases hm : m ≤ N
          · rw [Finset.sum_eq_single m]
            · simp
            · intro b _ hbm; simp [hbm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [hsupp m (by omega)]
            symm; apply Finset.sum_eq_zero; intro b hb
            have : b ≠ m := by rw [Finset.mem_range] at hb; omega
            simp [this]
        -- Partial sum y_k := ∑_{j=0}^k f^{k-j} x_j
        let psum : ℕ → R := fun k => ∑ j ∈ Finset.range (k + 1), f ^ (k - j) * x j
        have hpsum_rec : ∀ k : ℕ, psum (k + 1) = x (k + 1) + f * psum k := fun k => by
          dsimp [psum]
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [← mul_assoc, ← pow_succ', show k + 1 - j = k - j + 1 by omega]
        -- ε(x) = psum N / f^N = 0 ⇒ ∃ m, f^m * psum N = 0
        have hεx : ε x = Localization.mk (psum N) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f) := by
          rw [hsum_eq, map_sum]
          have : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), x n • ε (Finsupp.single n 1) =
              Localization.mk (psum k) (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := by
            intro k
            induction k with
            | zero =>
              simp [psum, hε_single]
              rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, mul_one]
              exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by simp⟩)
            | succ k ih =>
              rw [Finset.sum_range_succ, ih, hε_single, hpsum_rec]
              rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
                Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
              refine ⟨1, ?_⟩; dsimp; ring
          exact (Finset.sum_congr rfl fun n _ => map_smul ε (x n) (Finsupp.single n 1)).trans (this N)
        rw [hεx, show (0 : Localization.Away f) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hx
        obtain ⟨⟨s, m, hm⟩, hzero⟩ := hx
        dsimp at hzero
        simp only [one_mul, mul_zero] at hzero
        subst hm
        have hpsum_zero : ∀ k, N + m ≤ k → psum k = 0 := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            have hstep : ∀ t, psum (N + t) = f ^ t * psum N := by
              intro t
              induction t with
              | zero => simp
              | succ t iht =>
                rw [Nat.add_succ, hpsum_rec, hsupp (N + t + 1) (by omega), zero_add, iht,
                  ← mul_assoc, ← pow_succ']
            rw [hstep m, hzero]
          | succ k hk ihk =>
            rw [hpsum_rec, hsupp (k + 1) (by omega), zero_add, ihk, mul_zero]
        let y : ℕ →₀ R := ∑ k ∈ Finset.range (N + m), Finsupp.single k (psum k)
        refine ⟨y, ?_⟩
        apply Finsupp.ext; intro n
        rw [hd_coeff]
        have hy_app : ∀ k, y k = if k < N + m then psum k else 0 := fun k => by
          dsimp [y]
          rw [Finsupp.finsetSum_apply]
          by_cases hk : k < N + m
          · rw [if_pos hk, Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
          · rw [if_neg hk]; apply Finset.sum_eq_zero; intro b hb
            have : b ≠ k := by rw [Finset.mem_range] at hb; omega
            simp [this]
        cases n with
        | zero =>
          rw [hy_app 0]
          by_cases h0 : 0 < N + m
          · rw [if_pos h0]; dsimp [psum]; simp
          · rw [if_neg h0]
            have hN0 : N = 0 := by omega
            have hm0 : m = 0 := by omega
            have := hpsum_zero 0 (by omega)
            simpa [psum] using this.symm
        | succ k =>
          dsimp only
          rw [hy_app (k + 1), hy_app k]
          by_cases hk1 : k + 1 < N + m
          · rw [if_pos hk1, if_pos (by omega), hpsum_rec]; ring
          · rw [if_neg hk1]
            by_cases hk : k < N + m
            · rw [if_pos hk]
              have hkeq : k + 1 = N + m := by omega
              have h0 : psum (k + 1) = 0 := hpsum_zero (k + 1) (by omega)
              rw [hpsum_rec] at h0
              have : x (k + 1) = -(f * psum k) := eq_neg_of_add_eq_zero_left h0
              rw [this]; ring
            · rw [if_neg hk, mul_zero, sub_zero, hsupp (k + 1) (by omega)]
  · -- Part 2: Hom equivalence and IsAdicComplete -> derived f-complete
    intro R _ f M _ _
    dsimp only
    constructor
    · -- Injective δM ↔ Subsingleton (Localization.Away f →ₗ[R] M)
      constructor
      · intro hinj
        refine ⟨fun α β => ?_⟩
        apply LinearMap.ext; intro z
        refine Localization.induction_on z fun ⟨a, ⟨s, n, hs⟩⟩ => ?_
        let x : ℕ → M := fun k => (α - β) (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f))
        have hxker : (fun k => x k - f • x (k + 1)) = 0 := by
          funext k
          change (α - β) (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) -
            f • (α - β) (Localization.mk 1 (⟨f ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers f)) = 0
          rw [← map_smul (α - β), ← map_sub (α - β)]
          have heq : f • Localization.mk (1 : R) (⟨f ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers f) =
              Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := by
            rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; dsimp; ring
          rw [heq, sub_self, map_zero]
        have hx0 : x = 0 := hinj (by
          change (fun k => x k - f • x (k + 1)) = fun k => (0 : ℕ → M) k - f • (0 : ℕ → M) (k + 1)
          rw [hxker]; funext k; simp)
        have hn : (α - β) (Localization.mk 1 (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)) = 0 := congrFun hx0 n
        have hpair : (⟨s, n, hs⟩ : Submonoid.powers f) = ⟨f ^ n, n, rfl⟩ := Subtype.ext hs.symm
        have hmk : Localization.mk a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) =
            a • Localization.mk (1 : R) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
          rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
          exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by simp⟩)
        have h0 : (α - β) (Localization.mk a (⟨s, n, hs⟩ : Submonoid.powers f)) = 0 := by
          rw [hpair, hmk, map_smul, hn, smul_zero]
        exact sub_eq_zero.mp h0
      · intro hsub x y hxy
        have hdiff : ∀ k, (x k - y k) = f • (x (k + 1) - y (k + 1)) := fun k => by
          have h1 : x k - f • x (k + 1) = y k - f • y (k + 1) := congrFun hxy k
          rw [smul_sub]
          calc x k - y k = (x k - f • x (k + 1)) + f • x (k + 1) - y k := by abel
            _ = (y k - f • y (k + 1)) + f • x (k + 1) - y k := by rw [h1]
            _ = f • x (k + 1) - f • y (k + 1) := by abel
        -- Build R-linear map Localization.Away f →ₗ[R] M sending 1/f^k ↦ x k - y k
        let ε : (ℕ →₀ R) →ₗ[R] Localization.Away f :=
          Finsupp.linearCombination R fun n => Localization.mk 1 (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
        let ψ0 : (ℕ →₀ R) →ₗ[R] M := Finsupp.linearCombination R fun n => x n - y n
        have hε_surj : Function.Surjective ε := fun z =>
          Localization.induction_on z fun ⟨a, ⟨s, n, hs⟩⟩ => by
            refine ⟨Finsupp.single n a, ?_⟩
            subst hs
            rw [← Finsupp.smul_single_one, map_smul]; simp [ε]
            rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]; simp
        have hker : ∀ u : ℕ →₀ R, ε u = 0 → ψ0 u = 0 := by
          intro u hu
          let N := u.support.sup id
          have hsupp : ∀ n, N < n → u n = 0 := fun n hn => by
            by_contra hne
            have : n ≤ N := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
            omega
          have hsum_u : u = ∑ n ∈ Finset.range (N + 1), u n • Finsupp.single n (1 : R) := by
            apply Finsupp.ext; intro m
            rw [Finsupp.finsetSum_apply]
            by_cases hm : m ≤ N
            · rw [Finset.sum_eq_single m]
              · simp
              · intro b _ hbm; simp [hbm]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · rw [hsupp m (by omega)]; symm; apply Finset.sum_eq_zero; intro b hb
              have : b ≠ m := by rw [Finset.mem_range] at hb; omega
              simp [this]
          let psum : ℕ → R := fun k => ∑ j ∈ Finset.range (k + 1), f ^ (k - j) * u j
          have hpsum_rec : ∀ k, psum (k + 1) = u (k + 1) + f * psum k := fun k => by
            dsimp [psum]
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [← mul_assoc, ← pow_succ', show k + 1 - j = k - j + 1 by omega]
          have hεu : ε u = Localization.mk (psum N) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f) := by
            rw [hsum_u, map_sum]
            have : ∀ k, ∑ n ∈ Finset.range (k + 1), u n • ε (Finsupp.single n 1) =
                Localization.mk (psum k) (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := fun k => by
              induction k with
              | zero =>
                simp [psum, ε]
                rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, mul_one]
                exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by simp⟩)
              | succ k ih =>
                rw [Finset.sum_range_succ, ih, hpsum_rec]; simp [ε]
                rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
                  Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
                refine ⟨1, ?_⟩; dsimp; ring
            exact (Finset.sum_congr rfl fun n _ => map_smul ε (u n) (Finsupp.single n 1)).trans (this N)
          rw [hεu, show (0 : Localization.Away f) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hu
          obtain ⟨⟨s, m, hm⟩, hzero⟩ := hu
          dsimp at hzero
          simp only [one_mul, mul_zero] at hzero
          subst hm
          have hψu : ψ0 u = psum N • (x N - y N) := by
            rw [hsum_u, map_sum]
            have : ∀ k, ∑ n ∈ Finset.range (k + 1), u n • ψ0 (Finsupp.single n 1) =
                psum k • (x k - y k) := fun k => by
              induction k with
              | zero => simp [psum, ψ0]
              | succ k ih =>
                rw [Finset.sum_range_succ, ih, hpsum_rec, add_smul, add_comm, mul_comm f (psum k),
                  mul_smul, ← hdiff k]
                simp [ψ0]
            exact (Finset.sum_congr rfl fun n _ => map_smul ψ0 (u n) (Finsupp.single n 1)).trans (this N)
          have hpow : ∀ t, x N - y N = f ^ t • (x (N + t) - y (N + t)) := fun t => by
            induction t with
            | zero => simp
            | succ t iht =>
              rw [iht, hdiff (N + t), ← mul_smul, ← pow_succ, Nat.add_assoc]
          rw [hψu, hpow m, ← mul_smul, mul_comm (psum N) (f ^ m), hzero, zero_smul]
        let hker_le : ε.ker ≤ ψ0.ker := fun u hu => LinearMap.mem_ker.mpr (hker u (LinearMap.mem_ker.mp hu))
        let ψ : Localization.Away f →ₗ[R] M :=
          (Submodule.liftQ ε.ker ψ0 hker_le) ∘ₗ
            (LinearMap.quotKerEquivOfSurjective ε hε_surj).symm.toLinearMap
        have hψ0 : ψ = 0 := hsub.elim ψ 0
        funext n
        have hval : ψ (ε (Finsupp.single n 1)) = x n - y n := by
          have : (LinearMap.quotKerEquivOfSurjective ε hε_surj).symm (ε (Finsupp.single n 1)) =
              Submodule.Quotient.mk (Finsupp.single n 1) := by
            apply (LinearMap.quotKerEquivOfSurjective ε hε_surj).injective
            simp
          change (Submodule.liftQ ε.ker ψ0 hker_le)
            ((LinearMap.quotKerEquivOfSurjective ε hε_surj).symm (ε (Finsupp.single n 1))) = _
          rw [this, Submodule.liftQ_apply]; simp [ψ0]
        rw [hψ0] at hval; simp at hval
        exact sub_eq_zero.mp hval.symm
    · exact isDC_of_isAdicComplete f M
  · -- Part 3: Closure properties (2-out-of-3, ker/coker, products)
    intro R _ f
    refine ⟨?_, ?_, ?_⟩
    · intro M₁ M₂ M₃ _ _ _ _ _ _ i p hi hp hex
      exact isDC_two_of_three f i p hi hp hex
    · intro M N _ _ _ _ g
      dsimp only
      intro hM hN
      have him : Function.Bijective (fun x : ℕ → LinearMap.range g => fun n => x n - f • x (n + 1)) := by
        constructor
        · intro x y hxy
          have hxy' : (fun n => (x n).1 - f • (x (n + 1)).1) =
              (fun n => (y n).1 - f • (y (n + 1)).1) := by
            funext n; exact congrArg Subtype.val (congrFun hxy n)
          have heq := hN.1 hxy'
          funext n; exact Subtype.ext (congrFun heq n)
        · intro y
          choose a ha using fun n => (y n).2
          obtain ⟨b, hb⟩ := hM.2 a
          refine ⟨fun n => ⟨g (b n), ⟨b n, rfl⟩⟩, ?_⟩
          funext n; apply Subtype.ext
          change g (b n) - f • g (b (n + 1)) = (y n).1
          have hbn : b n - f • b (n + 1) = a n := congrFun hb n
          rw [← map_smul, ← map_sub, hbn, ha n]
      have hker' := (isDC_two_of_three f (LinearMap.ker g).subtype g.rangeRestrict
        Subtype.val_injective g.surjective_rangeRestrict
        (by ext x; simp [LinearMap.mem_ker])).2.2 ⟨hM, him⟩
      have hcoker := (isDC_two_of_three f (LinearMap.range g).subtype (LinearMap.range g).mkQ
        Subtype.val_injective (Submodule.mkQ_surjective _)
        (by ext x; simp [LinearMap.mem_range])).2.1 ⟨him, hN⟩
      exact ⟨hker', hcoker⟩
    · intro ι M _ _ hM
      constructor
      · intro x y hxy
        funext n i
        have hi : (fun k => x k i - f • x (k + 1) i) = (fun k => y k i - f • y (k + 1) i) := by
          funext k; exact congrFun (congrFun hxy k) i
        exact congrFun ((hM i).1 hi) n
      · intro y
        choose x hx using fun i => (hM i).2 (fun n => y n i)
        refine ⟨fun n i => x i n, ?_⟩
        funext n i; exact congrFun (hx i) n
  · -- Part 4: ℚ is not derived 2-complete
    intro ⟨hinj, _⟩
    let x : ℕ → ℚ := fun n => (2⁻¹ : ℚ) ^ n
    have h0 : (fun n : ℕ => x n - (2 : ℤ) • x (n + 1)) = (fun n : ℕ => (0 : ℚ) - (2 : ℤ) • 0) := by
      funext n
      dsimp [x]
      rw [pow_succ', zsmul_eq_mul]
      norm_num
      ring
    have hx := congrFun (hinj h0) 0
    norm_num [x] at hx
  · -- Part 5: Stacks Project Tag 091R: derived 2-complete ℤ-module that is not 2-adically Hausdorff
    let c0 : Submodule ℤ (ℕ → PadicInt 2) :=
      { carrier := { a | ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (2 : PadicInt 2) ^ k ∣ a n }
        zero_mem' := fun k => ⟨0, fun n _ => dvd_zero _⟩
        add_mem' := fun {a b} ha hb k => by
          obtain ⟨Na, hNa⟩ := ha k
          obtain ⟨Nb, hNb⟩ := hb k
          exact ⟨max Na Nb, fun n hn => dvd_add (hNa n (le_trans (le_max_left _ _) hn))
            (hNb n (le_trans (le_max_right _ _) hn))⟩
        smul_mem' := fun r {a} ha k => by
          obtain ⟨N, hN⟩ := ha k
          refine ⟨N, fun n hn => ?_⟩
          change (2 : PadicInt 2) ^ k ∣ r • a n
          rw [zsmul_eq_mul]
          exact dvd_mul_of_dvd_right (hN n hn) _ }
    have hc0_adic : IsAdicComplete (Ideal.span {(2 : ℤ)}) c0 := by
      have hmem : ∀ (k : ℕ) (a : c0), a ∈ (Ideal.span {(2 : ℤ)}) ^ k • (⊤ : Submodule ℤ c0) ↔
          ∃ b : c0, a = (2 : ℤ) ^ k • b := by
        intro k a
        rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
          Submodule.mem_smul_pointwise_iff_exists]
        constructor
        · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
        · rintro ⟨b, rfl⟩; exact ⟨b, trivial, rfl⟩
      have hnorm2 : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := by
        simpa using (PadicInt.norm_p (p := 2))
      have hdvd_norm : ∀ (k : ℕ) (z : PadicInt 2),
          (2 : PadicInt 2) ^ k ∣ z ↔ ‖z‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
        intro k z
        constructor
        · rintro ⟨w, rfl⟩
          calc ‖(2 : PadicInt 2) ^ k * w‖ = ‖(2 : PadicInt 2) ^ k‖ * ‖w‖ := norm_mul _ _
            _ ≤ ‖(2 : PadicInt 2) ^ k‖ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (norm_nonneg _)
            _ = ((2 : ℝ) ^ k)⁻¹ := by
              rw [mul_one, norm_pow, hnorm2, inv_pow]
        · induction k generalizing z with
          | zero => intro _; simp
          | succ k ih =>
            intro hnorm
            have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt hnorm (by
              rw [inv_lt_one_iff₀]; right; exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))
            have hd2 : (2 : PadicInt 2) ∣ z := by
              simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) z).1 hlt1
            obtain ⟨w, rfl⟩ := hd2
            have hw : ‖w‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
              rw [norm_mul, hnorm2, pow_succ', mul_inv] at hnorm
              exact le_of_mul_le_mul_left hnorm (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
            exact (pow_succ' (2 : PadicInt 2) k).symm ▸ mul_dvd_mul_left _ (ih w hw)
      refine { haus' := fun a ha => ?_, prec' := fun x hx => ?_ }
      · apply Subtype.ext; funext n
        by_contra hne
        have hpos : 0 < ‖a.1 n‖ := norm_pos_iff.mpr hne
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
        have ham := ha k
        rw [SModEq.zero, hmem] at ham
        obtain ⟨b, hb⟩ := ham
        have hbn : a.1 n = (2 : PadicInt 2) ^ k * b.1 n := by
          have := congrFun (congrArg Subtype.val hb) n
          simpa [zsmul_eq_mul] using this
        have hle : ‖a.1 n‖ ≤ ((2 : ℝ) ^ k)⁻¹ := (hdvd_norm k (a.1 n)).1 ⟨b.1 n, hbn⟩
        have hlt : ((2 : ℝ) ^ k)⁻¹ < ‖a.1 n‖ := by simpa [inv_pow] using hk
        linarith
      · have hcauchy : ∀ n : ℕ, CauchySeq (fun k => (x k).1 n) := by
          intro n
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
          refine ⟨K, fun m hm k hk => ?_⟩
          wlog hmk : m ≤ k generalizing m k
          · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hmk)
          have hsub := hx hmk
          rw [SModEq.sub_mem, hmem] at hsub
          obtain ⟨b, hb⟩ := hsub
          have hbn : (x m).1 n - (x k).1 n = (2 : PadicInt 2) ^ m * b.1 n := by
            have := congrFun (congrArg Subtype.val hb) n
            simpa [zsmul_eq_mul] using this
          rw [dist_eq_norm]
          calc ‖(x m).1 n - (x k).1 n‖ ≤ ((2 : ℝ) ^ m)⁻¹ :=
                (hdvd_norm m _).1 ⟨b.1 n, hbn⟩
            _ ≤ ((2 : ℝ) ^ K)⁻¹ := by
                apply inv_anti₀ (by positivity)
                exact pow_le_pow_right₀ (by norm_num) hm
            _ < ε := by simpa [inv_pow] using hK
        choose L hL using fun n => cauchySeq_tendsto_of_complete (hcauchy n)
        have hL_dvd : ∀ k n, (2 : PadicInt 2) ^ k ∣ L n - (x k).1 n := by
          intro k n
          rw [hdvd_norm]
          refine le_of_tendsto (tendsto_norm.comp ((hL n).sub tendsto_const_nhds)) ?_
          filter_upwards [Filter.eventually_ge_atTop k] with m hm
          have hsub := hx hm
          rw [SModEq.sub_mem, hmem] at hsub
          obtain ⟨b, hb⟩ := hsub
          have hbn : (x m).1 n - (x k).1 n = (2 : PadicInt 2) ^ k * (-b.1 n) := by
            have := congrFun (congrArg Subtype.val hb) n
            simp [zsmul_eq_mul] at this
            calc (x m).1 n - (x k).1 n = -((x k).1 n - (x m).1 n) := by ring
              _ = -((2 : PadicInt 2) ^ k * b.1 n) := by rw [this]
              _ = (2 : PadicInt 2) ^ k * (-b.1 n) := by ring
          exact (hdvd_norm k _).1 ⟨-b.1 n, hbn⟩
        have hLc0 : L ∈ c0 := fun k => by
          obtain ⟨N, hN⟩ := (x k).2 k
          exact ⟨N, fun n hn => by
            have h1 := hL_dvd k n
            have h2 := hN n hn
            have : L n = (L n - (x k).1 n) + (x k).1 n := by ring
            rw [this]; exact dvd_add h1 h2⟩
        refine ⟨⟨L, hLc0⟩, fun k => ?_⟩
        rw [SModEq.sub_mem, hmem]
        have hquot : ∀ n, ∃ q : PadicInt 2, L n - (x k).1 n = (2 : PadicInt 2) ^ k * q :=
          fun n => hL_dvd k n
        choose q hq using hquot
        have hqc0 : q ∈ c0 := fun m => by
          obtain ⟨N1, hN1⟩ := (x k).2 (k + m)
          obtain ⟨N2, hN2⟩ := (x (k + m)).2 (k + m)
          refine ⟨max N1 N2, fun n hn => ?_⟩
          have hd1 := hL_dvd (k + m) n
          have hd2 := hN2 n (le_trans (le_max_right _ _) hn)
          have hd3 := hN1 n (le_trans (le_max_left _ _) hn)
          have htot : (2 : PadicInt 2) ^ (k + m) ∣ L n - (x k).1 n := by
            have : L n - (x k).1 n = (L n - (x (k + m)).1 n) + (x (k + m)).1 n - (x k).1 n := by ring
            rw [this]; exact dvd_sub (dvd_add hd1 hd2) hd3
          rw [hq n, pow_add] at htot
          exact (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2 : PadicInt 2) ≠ 0))).1 htot
        refine ⟨⟨-q, c0.neg_mem hqc0⟩, ?_⟩
        apply Subtype.ext; funext n
        change (x k).1 n - L n = (2 : ℤ) ^ k • (-q n)
        rw [zsmul_eq_mul]
        push_cast
        have h := hq n
        calc (x k).1 n - L n = -(L n - (x k).1 n) := by ring
          _ = -((2 : PadicInt 2) ^ k * q n) := by rw [h]
          _ = (2 : PadicInt 2) ^ k * (-q n) := by ring
    have hsumm : ∀ a : c0, Summable (fun n : ℕ => a.1 (n + 1)) := by
      have hultra : ∀ (g : ℕ → PadicInt 2),
          Filter.Tendsto g Filter.atTop (nhds 0) → Summable g := by
        intro g hg
        rw [summable_iff_vanishing_norm]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg ε hε
        refine ⟨Finset.range N, fun s hs => ?_⟩
        by_cases hne : s.Nonempty
        · have hsup : ‖∑ i ∈ s, g i‖ ≤ s.sup' hne (fun i => ‖g i‖) := by
            classical
            clear hs hN
            induction hne using Finset.Nonempty.cons_induction with
            | singleton a => simp
            | cons a t hat ht ih =>
              rw [Finset.sum_cons, Finset.sup'_cons ht]
              exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max_left _ ih)
          obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖g i‖)
          have hge : N ≤ i := by
            by_contra hlt
            exact Finset.disjoint_left.mp hs hi (Finset.mem_range.mpr (by omega))
          have hlt := hN i hge
          rw [dist_zero_right] at hlt
          exact lt_of_le_of_lt (by rwa [himax] at hsup) hlt
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
          exact hε
      intro a
      refine hultra _ ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨N, hN⟩ := a.2 k
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right]
      obtain ⟨w, hw⟩ := hN (n + 1) (by omega)
      calc ‖a.1 (n + 1)‖ = ‖(2 : PadicInt 2) ^ k * w‖ := by rw [hw]
        _ = ‖(2 : PadicInt 2) ^ k‖ * ‖w‖ := norm_mul _ _
        _ ≤ ‖(2 : PadicInt 2) ^ k‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (norm_nonneg _)
        _ = ((2 : ℝ) ^ k)⁻¹ := by
          have hnorm2 : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
          rw [mul_one, norm_pow, hnorm2, inv_pow]
        _ < ε := by simpa [inv_pow] using hk
    let φFun : c0 → ℕ → PadicInt 2 := fun a n =>
      match n with
      | 0 => ∑' m : ℕ, a.1 (m + 1)
      | m + 1 => -((2 : PadicInt 2) ^ (m + 1) * a.1 (m + 1))
    have hφ_mem : ∀ a : c0, φFun a ∈ c0 := fun a k => by
      refine ⟨k, fun n hn => ?_⟩
      cases n with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp
      | succ m =>
        dsimp [φFun]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    let φ : c0 →ₗ[ℤ] c0 :=
      { toFun := fun a => ⟨φFun a, hφ_mem a⟩
        map_add' := fun a b => by
          apply Subtype.ext; funext n
          cases n with
          | zero => exact (hsumm a).tsum_add (hsumm b)
          | succ m => dsimp [φFun]; ring
        map_smul' := fun r a => by
          apply Subtype.ext; funext n
          cases n with
          | zero =>
            dsimp [φFun]
            simpa [zsmul_eq_mul] using (hsumm a).tsum_const_smul r
          | succ m => dsimp [φFun]; simp [zsmul_eq_mul]; ring }
    let M := c0 ⧸ LinearMap.range φ
    have hc0_dc := isDC_of_isAdicComplete (2 : ℤ) c0 hc0_adic
    refine ⟨M, inferInstance, ?_, ?_⟩
    · exact (isDC_two_of_three (2 : ℤ) (LinearMap.range φ).subtype (LinearMap.range φ).mkQ
        Subtype.val_injective (Submodule.mkQ_surjective _)
        (by ext x; simp [LinearMap.mem_range])).2.1
        ⟨by
          constructor
          · intro x y hxy
            have := hc0_dc.1 (by funext n; exact congrArg Subtype.val (congrFun hxy n))
            funext n; exact Subtype.ext (congrFun this n)
          · intro y
            choose a ha using fun n => (y n).2
            obtain ⟨b, hb⟩ := hc0_dc.2 a
            refine ⟨fun n => ⟨φ (b n), ⟨b n, rfl⟩⟩, ?_⟩
            funext n; apply Subtype.ext
            change φ (b n) - (2 : ℤ) • φ (b (n + 1)) = (y n).1
            have hbn : b n - (2 : ℤ) • b (n + 1) = a n := congrFun hb n
            rw [← map_smul, ← map_sub, hbn, ha n],
          hc0_dc⟩
    · intro hM
      let e0 : c0 := ⟨fun n => if n = 0 then 1 else 0, fun k => ⟨1, fun n hn => by
        have : n ≠ 0 := by omega
        simp [this]⟩⟩
      let e : ℕ → c0 := fun m => ⟨fun n => if n = m then 1 else 0, fun k => ⟨m + 1, fun n hn => by
        have : n ≠ m := by omega
        simp [this]⟩⟩
      have hdiv : ∀ k : ℕ, Submodule.Quotient.mk e0 ∈
          (Ideal.span {(2 : ℤ)}) ^ k • (⊤ : Submodule ℤ M) := fun k => by
        rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
          Submodule.mem_smul_pointwise_iff_exists]
        cases k with
        | zero => exact ⟨Submodule.Quotient.mk e0, trivial, by simp⟩
        | succ k =>
          refine ⟨Submodule.Quotient.mk (e (k + 1)), trivial, ?_⟩
          have hφe : φ (e (k + 1)) = e0 - (2 : ℤ) ^ (k + 1) • e (k + 1) := by
            apply Subtype.ext; funext n
            cases n with
            | zero =>
              dsimp [φ, φFun, e0, e]
              rw [tsum_eq_single k]
              · simp
              · intro m hm; simp [hm]
            | succ m =>
              dsimp [φ, φFun, e0, e]
              by_cases hm : m = k
              · subst hm; simp [zsmul_eq_mul]
              · simp [hm]
          have hq0 : (Submodule.Quotient.mk (φ (e (k + 1))) : M) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).2 ⟨e (k + 1), rfl⟩
          rw [hφe, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at hq0
          exact hq0.symm
      have he0_zero : (Submodule.Quotient.mk e0 : M) = 0 :=
        hM.toIsHausdorff.haus _ fun k => by rw [SModEq.zero]; exact hdiv k
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 he0_zero
      have ha_pos : ∀ m : ℕ, a.1 (m + 1) = 0 := fun m => by
        have hm := congrFun (congrArg Subtype.val ha) (m + 1)
        dsimp [φ, φFun, e0] at hm
        have hmul : (2 : PadicInt 2) ^ (m + 1) * a.1 (m + 1) = 0 := neg_eq_zero.mp hm
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (by norm_num))
      have h0 := congrFun (congrArg Subtype.val ha) 0
      dsimp [φ, φFun, e0] at h0
      simp [ha_pos] at h0
