import OMAReductions.R_wpc_nakayama_conjecture_R1

/-!
# Commutative Nakayama Theorem (`wpc-nakayama-conjecture.R1.H1`)

Proves self-injectivity (`Module.Injective A A`) for any nontrivial commutative
finite-dimensional `k`-algebra `A` admitting an injective linear map `d₀ : A →ₗ[A] P` into a
projective and injective left `A`-module `P = I 0` (the dominant dimension `≥ 1` criterion for
commutative Artinian rings).

The proof is completely elementary and avoids localization, maximal ideals, and quotient rings:
1. **Primitive orthogonal idempotent decomposition (`exists_primitive_decomp_aux`)**:
   By strong induction on `Module.finrank k (e A)`, `1 : A` splits as a finite sum `∑ i, e i` of
   nonzero pairwise-orthogonal primitive idempotents (`c² = c ∧ c * e i = c → c = 0 ∨ c = e i`).
2. **Local Fitting dichotomy (`fitting_dichotomy`)**:
   For a primitive idempotent `e` and any `a : A`, descending `k`-dimensions of `e * a^n * A`
   yield `N ≥ 1` and `b` with `e * a^N = e * a^(2N) * b`. The idempotent `c = e * a^N * b`
   satisfies `c * e = c`, so either `c = 0` (`(e * a)^N = 0`) or `c = e` (`e * a` has a
   multiplicative inverse on `e A`).
3. **Nilpotency of the local radical (`list_prod_nilpotent`)**:
   The local radical `J = {a : A | ∃ N, (e * a)^N = 0}` is closed under addition, `A`-scaling, and
   `k`-scaling; a finite `k`-basis of `e J` gives a uniform exponent `M` such that
   `∏ t : Fin M, (e * f t) = 0` whenever every `f t ∈ J`.
4. **Local retraction (`exists_local_retract`)**:
   Lifting `id : P →ₗ[A] P` through the canonical surjection `r : (P →₀ A) →ₗ[A] P` yields
   `i : P →ₗ[A] (P →₀ A)` with `r ∘ i = id`. If `(i (e • x)) s ∈ J` for all `x, s`, induction on
   `t` shows every `e • x` lies in `span_A { (e * ∏_{j < t} (e * a j)) • y | a j ∈ J }`, which
   vanishes at `t = M`, forcing `e • d₀ 1 = d₀ e = 0`, contradicting injectivity of `d₀` and `e ≠ 0`.
   Hence some `u = (i (e • x)) s ∉ J` is invertible on `e A`, giving `ι : A →ₗ[A] P` and
   `ρ : P →ₗ[A] A` with `ρ (ι a) = e * a`.
5. **Global assembly**:
   Combining the local retractions across `e : Fin m → A` extends any `A`-linear map from a
   submodule into `A` by summing extensions into `I 0` along the idempotent decomposition.
-/

namespace CommNakayama

private lemma idemp_pow {A : Type} [CommRing A] {e : A} (he : e * e = e) :
    ∀ n : ℕ, 1 ≤ n → e ^ n = e := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, ih (by omega), he]

private lemma add_nilpotent {A : Type} [CommRing A]
    {x y : A} {m n : ℕ} (hx : x ^ m = 0) (hy : y ^ n = 0) :
    (x + y) ^ (m + n) = 0 := by
  rw [add_pow]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkm : m ≤ k
  · have hxk : x ^ k = 0 := by
      rw [show k = m + (k - m) by omega, pow_add, hx, zero_mul]
    rw [hxk, zero_mul, zero_mul]
  · have hyn : y ^ (m + n - k) = 0 := by
      rw [show m + n - k = n + (m - k) by omega, pow_add, hy, zero_mul]
    rw [hyn, mul_zero, zero_mul]

private lemma list_prod_nilpotent {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [DecidableEq A] :
    ∀ L : List A, (∀ a ∈ L, ∃ N : ℕ, a ^ N = 0) →
      ∃ M : ℕ, ∀ (f : Fin M → A),
        (∀ t : Fin M, f t ∈ Submodule.span k (L.toFinset : Set A)) →
        (Finset.univ.prod fun t : Fin M => f t) = 0 := by
  classical
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨1, fun f hf => ?_⟩
    have h0 : f ⟨0, by omega⟩ = 0 := by
      have hm := hf ⟨0, by omega⟩
      simpa using hm
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin 1)) h0
  | cons a L ih =>
    intro hnil
    obtain ⟨Na, hNa⟩ := hnil a List.mem_cons_self
    obtain ⟨M₀, hM₀⟩ := ih (fun b hb => hnil b (List.mem_cons_of_mem a hb))
    refine ⟨Na + M₀, fun f hf => ?_⟩
    have hdecomp : ∀ t : Fin (Na + M₀),
        ∃ (c : k) (w : A), w ∈ Submodule.span k (L.toFinset : Set A) ∧ f t = c • a + w := by
      intro t
      have ht := hf t
      have hset : ((a :: L).toFinset : Set A) = insert a (L.toFinset : Set A) := by
        ext x; simp
      rw [hset, Submodule.span_insert] at ht
      rcases Submodule.mem_sup.mp ht with ⟨u, hu, w, hw, huw⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      exact ⟨c, w, hw, huw.symm⟩
    choose c w hw hfw using hdecomp
    have hrew : (∏ t : Fin (Na + M₀), f t) = ∏ t : Fin (Na + M₀), (c t • a + w t) :=
      Finset.prod_congr rfl fun t _ => hfw t
    rw [hrew, Finset.prod_add]
    refine Finset.sum_eq_zero fun T hT => ?_
    by_cases hTcard : Na ≤ T.card
    · have hpa : ∀ U : Finset (Fin (Na + M₀)),
          (∏ t ∈ U, c t • a) = (∏ t ∈ U, c t) • a ^ U.card := fun U => by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert x s hxs ihu =>
          rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs,
            ihu, pow_succ', smul_mul_smul_comm]
      have ha0 : a ^ T.card = 0 := by
        rw [show T.card = Na + (T.card - Na) by omega, pow_add, hNa, zero_mul]
      rw [hpa T, ha0, smul_zero, zero_mul]
    · have hscard : M₀ ≤ (Finset.univ \ T).card := by
        have h1 : (Finset.univ \ T).card + T.card = (Finset.univ : Finset (Fin (Na + M₀))).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      let eSub : Fin (Finset.univ \ T).card ≃ ↥(Finset.univ \ T) :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      let g : Fin M₀ → A := fun j => w (eSub ⟨j.1, by omega⟩).1
      have hg : ∀ j : Fin M₀, g j ∈ Submodule.span k (L.toFinset : Set A) :=
        fun j => hw (eSub ⟨j.1, by omega⟩).1
      have hg0 : (∏ j : Fin M₀, g j) = 0 := hM₀ g hg
      let U : Finset (Fin (Na + M₀)) := Finset.univ.image fun j : Fin M₀ => (eSub ⟨j.1, by omega⟩).1
      have hUsub : U ⊆ Finset.univ \ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact (eSub ⟨j.1, by omega⟩).2
      have hUprod : (∏ t ∈ U, w t) = ∏ j : Fin M₀, g j := by
        rw [Finset.prod_image]
        intro j₁ _ j₂ _ heq
        have h1 := eSub.injective (Subtype.ext heq)
        exact Fin.ext (Fin.mk.inj h1)
      have hsplit : (∏ t ∈ Finset.univ \ T, w t) = (∏ t ∈ U, w t) * (∏ t ∈ (Finset.univ \ T) \ U, w t) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUsub]
      rw [hsplit, hUprod, hg0, zero_mul, mul_zero]

/-- Subspace `e A` of `A` as a `k`-submodule, for an idempotent `e : A`. -/
private def idempSub {k A : Type} [Field k] [CommRing A] [Algebra k A] (e : A) : Submodule k A where
  carrier := {x : A | e * x = x}
  add_mem' := fun {x y} hx hy => by
    change e * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero e
  smul_mem' := fun c {x} hx => by
    change e * (c • x) = c • x
    rw [Algebra.mul_smul_comm, hx]

/-- Decomposition of any idempotent `e : A` into primitive orthogonal idempotents. -/
private lemma exists_primitive_decomp_aux {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] :
    ∀ (d : ℕ) (e : A), e * e = e → Module.finrank k (idempSub (k := k) e) ≤ d →
      ∃ (m : ℕ) (f : Fin m → A),
        (∀ i, f i * f i = f i) ∧
        (∀ i, f i * e = f i) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧
        (∑ i, f i = e) ∧
        (∀ i, f i ≠ 0) ∧
        (∀ i, ∀ c : A, c * c = c → c * f i = c → c = 0 ∨ c = f i) := by
  intro d
  induction d with
  | zero =>
    intro e he hd
    have he0 : e = 0 := by
      have hsub : Subsingleton (idempSub (k := k) e) :=
        Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
      have hmem : e ∈ idempSub (k := k) e := he
      have : (⟨e, hmem⟩ : idempSub (k := k) e) = 0 := hsub.elim _ _
      exact congrArg Subtype.val this
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp [he0], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro e he hd
    by_cases he0 : e = 0
    · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp [he0], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    by_cases hprim : ∀ c : A, c * c = c → c * e = c → c = 0 ∨ c = e
    · refine ⟨1, fun _ => e, fun _ => he, fun _ => he,
        fun i j hij => absurd (Subsingleton.elim i j) hij, by simp, fun _ => he0, fun _ => hprim⟩
    · have hex : ∃ c : A, c * c = c ∧ c * e = c ∧ c ≠ 0 ∧ c ≠ e := by
        by_contra hno
        apply hprim
        intro c hc hce
        by_contra hne
        exact hno ⟨c, hc, hce, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
      obtain ⟨c, hc, hce, hc0, hce_ne⟩ := hex
      let e' : A := e - c
      have he' : e' * e' = e' := by
        dsimp only [e']
        calc
          (e - c) * (e - c) = e * e - 2 * (c * e) + c * c := by ring
          _ = e - 2 * c + c := by rw [he, hce, hc]
          _ = e - c := by ring
      have he'e : e' * e = e' := by
        dsimp only [e']
        rw [sub_mul, he, hce]
      have hce' : c * e' = 0 := by
        dsimp only [e']
        rw [mul_sub, hce, hc, sub_self]
      have he'0 : e' ≠ 0 := fun h => hce_ne (sub_eq_zero.mp h).symm
      have hsub1 : idempSub (k := k) c ≤ idempSub (k := k) e := by
        intro x hx
        change e * x = x
        change c * x = x at hx
        calc
          e * x = e * (c * x) := by rw [hx]
          _ = (c * e) * x := by ring
          _ = c * x := by rw [hce]
          _ = x := hx
      have hsub2 : idempSub (k := k) e' ≤ idempSub (k := k) e := by
        intro x hx
        change e * x = x
        change e' * x = x at hx
        calc
          e * x = e * (e' * x) := by rw [hx]
          _ = (e' * e) * x := by ring
          _ = e' * x := by rw [he'e]
          _ = x := hx
      have hlt1 : idempSub (k := k) c < idempSub (k := k) e := by
        refine lt_of_le_of_ne hsub1 fun heq => ?_
        have hm : e' ∈ idempSub (k := k) e := by change e * e' = e'; rw [mul_comm, he'e]
        rw [← heq] at hm
        change c * e' = e' at hm
        rw [hce'] at hm
        exact he'0 hm.symm
      have hlt2 : idempSub (k := k) e' < idempSub (k := k) e := by
        refine lt_of_le_of_ne hsub2 fun heq => ?_
        have hm : c ∈ idempSub (k := k) e := by change e * c = c; rw [mul_comm, hce]
        rw [← heq] at hm
        change e' * c = c at hm
        rw [mul_comm, hce'] at hm
        exact hc0 hm.symm
      have hdim1 : Module.finrank k (idempSub (k := k) c) ≤ d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt1
        omega
      have hdim2 : Module.finrank k (idempSub (k := k) e') ≤ d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt2
        omega
      obtain ⟨m₁, f₁, hf₁_id, hf₁_e, hf₁_orth, hf₁_sum, hf₁_ne, hf₁_prim⟩ := ih c hc hdim1
      obtain ⟨m₂, f₂, hf₂_id, hf₂_e, hf₂_orth, hf₂_sum, hf₂_ne, hf₂_prim⟩ := ih e' he' hdim2
      let f : Fin (m₁ + m₂) → A := Fin.append f₁ f₂
      refine ⟨m₁ + m₂, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [f] using hf₁_id i₁
        · simpa [f] using hf₂_id i₂
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp only [f, Fin.append_left]
          calc
            f₁ i₁ * e = (f₁ i₁ * c) * e := by rw [hf₁_e i₁]
            _ = f₁ i₁ * (c * e) := by ring
            _ = f₁ i₁ * c := by rw [hce]
            _ = f₁ i₁ := hf₁_e i₁
        · simp only [f, Fin.append_right]
          calc
            f₂ i₂ * e = (f₂ i₂ * e') * e := by rw [hf₂_e i₂]
            _ = f₂ i₂ * (e' * e) := by ring
            _ = f₂ i₂ * e' := by rw [he'e]
            _ = f₂ i₂ := hf₂_e i₂
      · intro i j
        refine Fin.addCases (fun i₁ => Fin.addCases (fun j₁ hij => ?_) (fun j₂ _ => ?_) j)
          (fun i₂ => Fin.addCases (fun j₁ _ => ?_) (fun j₂ hij => ?_) j) i
        · simp only [f, Fin.append_left]
          exact hf₁_orth i₁ j₁ (fun heq => hij (congrArg _ heq))
        · simp only [f, Fin.append_left, Fin.append_right]
          calc
            f₁ i₁ * f₂ j₂ = (f₁ i₁ * c) * (f₂ j₂ * e') := by rw [hf₁_e, hf₂_e]
            _ = (f₁ i₁ * f₂ j₂) * (c * e') := by ring
            _ = 0 := by rw [hce', mul_zero]
        · simp only [f, Fin.append_right, Fin.append_left]
          calc
            f₂ i₂ * f₁ j₁ = (f₁ j₁ * c) * (f₂ i₂ * e') := by rw [hf₁_e, hf₂_e, mul_comm]
            _ = (f₁ j₁ * f₂ i₂) * (c * e') := by ring
            _ = 0 := by rw [hce', mul_zero]
        · simp only [f, Fin.append_right]
          exact hf₂_orth i₂ j₂ (fun heq => hij (congrArg _ heq))
      · rw [Fin.sum_univ_add]
        simp only [f, Fin.append_left, Fin.append_right, hf₁_sum, hf₂_sum, e']
        abel
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [f] using hf₁_ne i₁
        · simpa [f] using hf₂_ne i₂
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [f] using hf₁_prim i₁
        · simpa [f] using hf₂_prim i₂

/-- Fitting dichotomy for a primitive idempotent `e : A`: every `a : A` is either nilpotent on `e A`
or invertible on `e A`. -/
private lemma fitting_dichotomy {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] {e : A} (he : e * e = e)
    (hprim : ∀ c : A, c * c = c → c * e = c → c = 0 ∨ c = e) (a : A) :
    (∃ N : ℕ, (e * a) ^ N = 0) ∨ (∃ v : A, (e * a) * (e * v) = e) := by
  let V : ℕ → Submodule k A := fun n => LinearMap.range (Algebra.lmul k A (e * a ^ n))
  have hanti : ∀ n : ℕ, V (n + 1) ≤ V n := by
    intro n x hx
    rcases hx with ⟨y, rfl⟩
    refine ⟨a * y, ?_⟩
    change (e * a ^ n) * (a * y) = (e * a ^ (n + 1)) * y
    rw [pow_succ]; ring
  have hstab : ∃ N : ℕ, 1 ≤ N ∧ V N = V (2 * N) := by
    let D : ℕ → ℕ := fun n => Module.finrank k (V (n + 1))
    obtain ⟨m, hm⟩ := WellFounded.has_min Nat.lt_wfRel.wf (Set.range D) ⟨D 0, 0, rfl⟩
    rcases hm.1 with ⟨n₀, rfl⟩
    have hle_sub : V (2 * (n₀ + 1)) ≤ V (n₀ + 1) := by
      have hstep : ∀ t : ℕ, V (n₀ + 1 + t) ≤ V (n₀ + 1) := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact (hanti _).trans iht
      simpa [two_mul] using hstep (n₀ + 1)
    have hdim_le : Module.finrank k (V (n₀ + 1)) ≤ Module.finrank k (V (2 * (n₀ + 1))) := by
      have hnotlt := hm.2 (D (2 * n₀ + 1)) ⟨2 * n₀ + 1, rfl⟩
      have heq_idx : 2 * n₀ + 1 + 1 = 2 * (n₀ + 1) := by omega
      dsimp only [D] at hnotlt
      rw [heq_idx] at hnotlt
      exact Nat.le_of_not_lt hnotlt
    exact ⟨n₀ + 1, by omega, (Submodule.eq_of_le_of_finrank_le hle_sub hdim_le).symm⟩
  obtain ⟨N, hN1, hVN⟩ := hstab
  have hmem : e * a ^ N ∈ V (2 * N) := by
    rw [← hVN]
    exact ⟨1, by change (e * a ^ N) * 1 = e * a ^ N; rw [mul_one]⟩
  rcases hmem with ⟨b, hb⟩
  change (e * a ^ (2 * N)) * b = e * a ^ N at hb
  let c : A := e * a ^ N * b
  have hce : c * e = c := by
    dsimp only [c]
    calc
      e * a ^ N * b * e = (e * e) * a ^ N * b := by ring
      _ = e * a ^ N * b := by rw [he]
  have hc2 : c * c = c := by
    dsimp only [c]
    calc
      (e * a ^ N * b) * (e * a ^ N * b) = ((e * e) * (a ^ N * a ^ N) * b) * b := by ring
      _ = (e * a ^ (2 * N) * b) * b := by rw [he, ← pow_add, ← two_mul]
      _ = (e * a ^ N) * b := by rw [hb]
  rcases hprim c hc2 hce with hc0 | hce_eq
  · left
    refine ⟨N, ?_⟩
    rw [mul_pow, idemp_pow he N hN1, ← hb]
    calc
      e * a ^ (2 * N) * b = e * (a ^ N * a ^ N) * b := by rw [two_mul, pow_add]
      _ = c * a ^ N := by dsimp only [c]; ring
      _ = 0 := by rw [hc0, zero_mul]
  · right
    refine ⟨a ^ (N - 1) * b, ?_⟩
    calc
      (e * a) * (e * (a ^ (N - 1) * b)) = (e * e) * (a * a ^ (N - 1)) * b := by ring
      _ = e * a ^ N * b := by rw [he, ← pow_succ', show N - 1 + 1 = N by omega]
      _ = e := hce_eq

/-- Local retraction: for any primitive idempotent `e ≠ 0`, `e A` retracts from `P = I 0`. -/
private lemma exists_local_retract {k A P : Type} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup P] [Module A P] [Module.Projective A P]
    (d₀ : A →ₗ[A] P) (hd₀ : Function.Injective d₀)
    {e : A} (he : e * e = e) (he0 : e ≠ 0)
    (hprim : ∀ c : A, c * c = c → c * e = c → c = 0 ∨ c = e) :
    ∃ (ι : A →ₗ[A] P) (ρ : P →ₗ[A] A), ∀ a : A, ρ (ι a) = e * a := by
  classical
  let J : Set A := {a : A | ∃ N : ℕ, (e * a) ^ N = 0}
  let Je : Submodule k A :=
    { carrier := {x : A | e * x = x ∧ ∃ N : ℕ, x ^ N = 0}
      zero_mem' := ⟨mul_zero e, 1, pow_one 0⟩
      add_mem' := fun {x y} ⟨hx1, m, hxm⟩ ⟨hy1, n, hyn⟩ =>
        ⟨by rw [mul_add, hx1, hy1], m + n, add_nilpotent hxm hyn⟩
      smul_mem' := fun c {x} ⟨hx1, m, hxm⟩ =>
        ⟨by rw [Algebra.mul_smul_comm, hx1], m, by rw [smul_pow, hxm, smul_zero]⟩ }
  let B := Module.finBasis k Je
  let L : List A := (List.finRange (Module.finrank k Je)).map fun idx => (B idx : A)
  have hL_nil : ∀ a ∈ L, ∃ N : ℕ, a ^ N = 0 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨idx, _, rfl⟩
    exact (B idx).2.2
  obtain ⟨M, hM⟩ := list_prod_nilpotent (k := k) L hL_nil
  have hJe_sub : (Je : Set A) ⊆ (Submodule.span k (L.toFinset : Set A) : Set A) := by
    intro x hx
    have hrep := B.sum_repr ⟨x, hx⟩
    have hval : x = ∑ idx : Fin (Module.finrank k Je), (B.repr ⟨x, hx⟩ idx) • (B idx : A) := by
      have := congrArg Subtype.val hrep
      rw [AddSubmonoidClass.coe_finsetSum] at this
      exact this.symm
    rw [hval]
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
  have hJ_prod_zero : ∀ f : Fin M → A, (∀ t : Fin M, f t ∈ J) →
      (Finset.univ.prod fun t : Fin M => e * f t) = 0 := fun f hf =>
    hM (fun t => e * f t) fun t => hJe_sub ⟨by rw [← mul_assoc, he], hf t⟩
  let r : (P →₀ A) →ₗ[A] P := Finsupp.linearCombination A (id : P → P)
  have hr_surj : Function.Surjective r := fun y =>
    ⟨Finsupp.single y 1, by simp [r]⟩
  obtain ⟨i, hi⟩ := Module.projective_lifting_property r LinearMap.id hr_surj
  have hri : ∀ z : P, r (i z) = z := fun z => congrArg (fun φ : P →ₗ[A] P => φ z) hi
  have hex_unit : ∃ (x : P) (s : P), (i (e • x)) s ∉ J := by
    by_contra hno
    have hall : ∀ (x s : P), (i (e • x)) s ∈ J := fun x s => by
      by_contra hnot; exact hno ⟨x, s, hnot⟩
    let N : ℕ → Submodule A P := fun t =>
      Submodule.span A {z : P | ∃ (a : Fin t → A) (y : P),
        (∀ j, a j ∈ J) ∧ z = (e * ∏ j : Fin t, (e * a j)) • y}
    have hmemN : ∀ t : ℕ, ∀ x : P, e • x ∈ N t := by
      intro t
      induction t with
      | zero =>
        intro x
        refine Submodule.subset_span ⟨Fin.elim0, x, fun j => Fin.elim0 j, ?_⟩
        simp
      | succ t iht =>
        have hle : N t ≤ N (t + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro z ⟨a, y, ha, rfl⟩
          have hey : e • y = ∑ s ∈ (i (e • y)).support, ((i (e • y)) s) • s := by
            conv_lhs => rw [← hri (e • y)]
            simp only [r, Finsupp.linearCombination_apply, Finsupp.sum, id_eq]
          have hrew : (e * ∏ j : Fin t, (e * a j)) • y =
              (e * ∏ j : Fin t, (e * a j)) • (e • y) := by
            rw [smul_smul]
            congr 1
            calc
              e * ∏ j : Fin t, (e * a j) = (e * e) * ∏ j : Fin t, (e * a j) := by rw [he]
              _ = (e * ∏ j : Fin t, (e * a j)) * e := by ring
          rw [hrew, hey, Finset.smul_sum]
          refine Submodule.sum_mem _ fun s _ => ?_
          let a' : Fin (t + 1) → A := Fin.snoc a ((i (e • y)) s)
          have ha' : ∀ j : Fin (t + 1), a' j ∈ J := fun j => by
            refine Fin.lastCases ?_ (fun j₀ => ?_) j
            · dsimp only [a']; rw [Fin.snoc_last]; exact hall y s
            · dsimp only [a']; rw [Fin.snoc_castSucc]; exact ha j₀
          refine Submodule.subset_span ⟨a', s, ha', ?_⟩
          rw [smul_smul, Fin.prod_univ_castSucc]
          congr 1
          have hcast : (∏ j : Fin t, e * a' j.castSucc) =
              ∏ j : Fin t, (e * a j) :=
            Finset.prod_congr rfl fun j _ => by dsimp only [a']; rw [Fin.snoc_castSucc]
          rw [hcast]
          dsimp only [a']
          rw [Fin.snoc_last]
          calc
            (e * ∏ j : Fin t, (e * a j)) * (i (e • y)) s
                = ((e * e) * ∏ j : Fin t, (e * a j)) * (i (e • y)) s := by rw [he]
            _ = e * ((∏ j : Fin t, (e * a j)) * (e * (i (e • y)) s)) := by ring
        intro x
        exact hle (iht x)
    have hNM_bot : N M = ⊥ := by
      rw [eq_bot_iff]
      refine Submodule.span_le.mpr ?_
      rintro z ⟨a, y, ha, rfl⟩
      rw [hJ_prod_zero a ha, mul_zero, zero_smul]
      exact Submodule.zero_mem ⊥
    have hed0 : e • d₀ 1 = 0 := by
      have hm := hmemN M (d₀ 1)
      rw [hNM_bot] at hm
      exact (Submodule.mem_bot A).mp hm
    have he_eq0 : e = 0 := by
      apply hd₀
      rw [map_zero, ← mul_one e, ← smul_eq_mul, map_smul, hed0]
    exact he0 he_eq0
  obtain ⟨x, s, hnotJ⟩ := hex_unit
  rcases fitting_dichotomy (k := k) he hprim ((i (e • x)) s) with hnil | ⟨v, hv⟩
  · exact absurd hnil hnotJ
  · let ι : A →ₗ[A] P :=
      { toFun := fun a => a • (e • x)
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a b => by simp [mul_smul] }
    let ρ : P →ₗ[A] A :=
      { toFun := fun z => (e * v) * (i z) s
        map_add' := fun z₁ z₂ => by simp [map_add, mul_add]
        map_smul' := fun a z => by
          change (e * v) * (i (a • z)) s = a * ((e * v) * (i z) s)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          ring }
    refine ⟨ι, ρ, fun a => ?_⟩
    change (e * v) * (i (a • (e • x))) s = e * a
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    calc
      (e * v) * (a * (i (e • x)) s) = a * ((e * (i (e • x)) s) * (e * v)) := by
        have h1 : (e * e) * v = e * v := by rw [he]
        calc
          (e * v) * (a * (i (e • x)) s) = ((e * e) * v) * (a * (i (e • x)) s) := by rw [h1]
          _ = a * ((e * (i (e • x)) s) * (e * v)) := by ring
      _ = a * e := by rw [hv]
      _ = e * a := mul_comm a e

end CommNakayama

theorem OMA.solution : OMA.R_wpc_nakayama_conjecture_R1.H1 := by
  intro k A _ _ _ _ I _ _ _ _ d₀ _ _ hcomm _ _ hd₀ _ _
  let cRing : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm }
  obtain ⟨m, f, hf_id, _, _, hf_sum, hf_ne, hf_prim⟩ :=
    @CommNakayama.exists_primitive_decomp_aux k A _ cRing _ _
      (Module.finrank k (@CommNakayama.idempSub k A _ cRing _ (1 : A)))
      1 (one_mul 1) le_rfl
  have hloc : ∀ idx : Fin m,
      ∃ (ι : A →ₗ[A] I 0) (ρ : I 0 →ₗ[A] A), ∀ a : A, ρ (ι a) = f idx * a := fun idx =>
    @CommNakayama.exists_local_retract k A (I 0) _ cRing _ _ _ _ _ d₀ hd₀
      (f idx) (hf_id idx) (hf_ne idx) (hf_prim idx)
  choose ι ρ hρι using hloc
  refine ⟨fun X Y _ _ _ _ inc hinc g => ?_⟩
  have hext : ∀ idx : Fin m, ∃ h : Y →ₗ[A] I 0, ∀ x : X, h (inc x) = ι idx (g x) := fun idx =>
    (inferInstance : Module.Injective A (I 0)).out inc hinc ((ι idx).comp g)
  choose h hh using hext
  let H : Y →ₗ[A] A := ∑ idx : Fin m, (ρ idx).comp (h idx)
  refine ⟨H, fun x => ?_⟩
  dsimp only [H]
  rw [LinearMap.sum_apply]
  have hterm : ∀ idx : Fin m, ((ρ idx).comp (h idx)) (inc x) = f idx * g x := fun idx => by
    rw [LinearMap.comp_apply, hh idx x, hρι idx (g x)]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hf_sum, one_mul]
