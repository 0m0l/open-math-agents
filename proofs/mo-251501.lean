import OMAStatements.S_mo_251501

/-!
# Proof of MO 251501: Breuil-Kisin modules with `O_F`-coefficients are free

For every prime `p`, every finite extension `K / ℚ_[p]` (with ring of integers `O_K`, finite
residue field `k`, canonical Witt ring `W(k) → O_K`, uniformizer `π`, Eisenstein polynomial
`E(u) = minpoly_{W(k)} π`, and Breuil–Kisin Frobenius `φ` on `W(k)⟦u⟧`), and every finite
extension `F / ℚ_[p]` with ring of integers `R = O_F`, we prove that every Breuil–Kisin module
`(M, φ_M)` over `W(k)⟦u⟧` with a compatible `R`-action is free over `(R ⊗_{ℤ_[p]} W(k))⟦u⟧`:

1. Using `p`-adic completeness of `R` and `W(k)` together with Newton idempotent lifting from the
   finite reduced tensor product `k_F ⊗_{𝔽_p} k`, we decompose `B = R ⊗_{ℤ_[p]} W(k)` into a
   finite product of complete discrete valuation rings `D_i` (`i ∈ Fin m`) transitively permuted
   by the coefficient Frobenius `τ = id_R ⊗ frob_{W(k)}`.
2. Each idempotent factor `M_i = ε_i M` is finitely generated over `D_i⟦u⟧`, `u`-torsion-free,
   and satisfies `D_i`-torsion-freeness of `M_i / u M_i` (since `M / u M` is finite free over
   `W(k)` and every nonzero `d ∈ D_i` divides a power of `p`); two-sided Nakayama over `D_i⟦u⟧`
   shows `M_i ≃ (D_i⟦u⟧)^{r_i}` for some `r_i : ℕ`.
3. Extending `φ` to `B⟦u⟧` along `τ`, `φ_M` maps `M_i` into `M_{σ(i)}` and the `E(u)`-cokernel
   condition with monic `E(u)` gives `r_{σ(i)} ≤ r_i` over `Frac(D_{σ(i)}⟦u⟧)`. Transitivity of
   `σ` forces all `r_i = r_0`, assembling a `B⟦u⟧`-linear isomorphism `B⟦u⟧^{r_0} ≃ M`.
-/

namespace Mo251501Proof

open Polynomial PowerSeries TensorProduct OMA.S_mo_251501
open scoped BigOperators

/-! ### Part 1: Adic completeness for finite free modules and Newton idempotent lifting -/

lemma isAdicComplete_of_finite_free {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Free A B] (a : A)
    (hA : IsAdicComplete (Ideal.span {a}) A) :
    IsAdicComplete (Ideal.span {algebraMap A B a}) B := by
  let b := Module.Free.chooseBasis A B
  let _ : Fintype (Module.Free.ChooseBasisIndex A B) :=
    Module.Free.ChooseBasisIndex.fintype A B
  set I : Ideal A := Ideal.span {a}
  set J : Ideal B := Ideal.span {algebraMap A B a}
  have hpow_mem : ∀ (n : ℕ) (x : B),
      x ∈ J ^ n ↔ ∀ i, b.repr x i ∈ I ^ n := by
    intro n x
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← map_pow]
    refine ⟨?_, fun h => ?_⟩
    · rw [Ideal.mem_span_singleton]
      rintro ⟨y, rfl⟩ i
      rw [Ideal.mem_span_singleton]
      refine ⟨b.repr y i, ?_⟩
      have hsm : algebraMap A B (a ^ n) * y = (a ^ n) • y := (Algebra.smul_def _ _).symm
      rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    · choose c hc using fun i => Ideal.mem_span_singleton.mp (h i)
      rw [Ideal.mem_span_singleton]
      refine ⟨∑ i, c i • b i, ?_⟩
      conv_lhs => rw [← b.sum_repr x]
      rw [(Algebra.smul_def (a ^ n) (∑ i, c i • b i)).symm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, smul_smul]
  have hprec : IsPrecomplete J B := ⟨fun f hf => by
    have hcoord : ∀ i, ∃ ci : A, ∀ n : ℕ,
        b.repr (f n) i ≡ ci [SMOD (I ^ n • (⊤ : Submodule A A))] := fun i =>
      hA.toIsPrecomplete.prec (f := fun n => b.repr (f n) i) fun {m n} hmn => by
        have hsub : f m - f n ∈ J ^ m := by
          have := SModEq.sub_mem.mp (hf hmn)
          simpa [Ideal.smul_eq_mul] using this
        rw [SModEq.sub_mem]
        have hi := (hpow_mem m (f m - f n)).mp hsub i
        rw [map_sub, Finsupp.sub_apply] at hi
        simpa [Ideal.smul_eq_mul] using hi
    choose c hc using hcoord
    refine ⟨∑ i, c i • b i, fun n => ?_⟩
    rw [SModEq.sub_mem]
    suffices f n - ∑ i, c i • b i ∈ J ^ n by simpa [Ideal.smul_eq_mul] using this
    rw [hpow_mem]
    intro i
    have hci := SModEq.sub_mem.mp (hc i n)
    have hrep : b.repr (f n - ∑ j, c j • b j) i = b.repr (f n) i - c i := by
      simp [map_sub, map_sum, map_smul, b.repr_self, Finsupp.single_apply]
    rw [hrep]
    simpa [Ideal.smul_eq_mul] using hci⟩
  have hhaus : IsHausdorff J B := ⟨fun x hx => by
    apply b.repr.injective
    ext i
    simp only [map_zero, Finsupp.zero_apply]
    refine hA.toIsHausdorff.haus' (b.repr x i) fun n => ?_
    rw [SModEq.sub_mem, sub_zero]
    have hxn : x ∈ J ^ n := by
      have := SModEq.sub_mem.mp (hx n)
      simpa [Ideal.smul_eq_mul] using this
    have hi := (hpow_mem n x).mp hxn i
    simpa [Ideal.smul_eq_mul] using hi⟩
  exact {}

def newtonStep {B : Type*} [CommRing B] (x : B) : B :=
  3 * x ^ 2 - 2 * x ^ 3

lemma newtonIter_props {B : Type*} [CommRing B] (J : Ideal B) {a : B}
    (ha : a ^ 2 - a ∈ J) :
    ∀ n : ℕ,
      ((newtonStep^[n]) a) ^ 2 - (newtonStep^[n]) a ∈ J ^ (2 ^ n) ∧
      (newtonStep^[n + 1]) a - (newtonStep^[n]) a ∈ J ^ (2 ^ n) ∧
      (newtonStep^[n]) a - a ∈ J
  | 0 => by
      have h2 : 3 * a ^ 2 - 2 * a ^ 3 - a ∈ J := by
        have : 3 * a ^ 2 - 2 * a ^ 3 - a = (a ^ 2 - a) * (1 - 2 * a) := by ring
        rw [this]
        exact J.mul_mem_right _ ha
      simpa [newtonStep] using And.intro ha h2
  | n + 1 => by
      rcases newtonIter_props J ha n with ⟨h1, h2, h3⟩
      set x := (newtonStep^[n]) a
      have hx_eq : (newtonStep^[n + 1]) a = 3 * x ^ 2 - 2 * x ^ 3 := by
        rw [Function.iterate_succ_apply']; rfl
      have hsq : (3 * x ^ 2 - 2 * x ^ 3) ^ 2 - (3 * x ^ 2 - 2 * x ^ 3) ∈ J ^ (2 ^ (n + 1)) := by
        have hid : (3 * x ^ 2 - 2 * x ^ 3) ^ 2 - (3 * x ^ 2 - 2 * x ^ 3) =
            (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by ring
        rw [hid, pow_succ, mul_two, pow_add]
        exact Ideal.mul_mem_right _ _ (by rw [sq]; exact Ideal.mul_mem_mul h1 h1)
      have hstep : newtonStep (3 * x ^ 2 - 2 * x ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) ∈
          J ^ (2 ^ (n + 1)) := by
        have hid : newtonStep (3 * x ^ 2 - 2 * x ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) =
            ((3 * x ^ 2 - 2 * x ^ 3) ^ 2 - (3 * x ^ 2 - 2 * x ^ 3)) *
              (1 - 2 * (3 * x ^ 2 - 2 * x ^ 3)) := by unfold newtonStep; ring
        rw [hid]
        exact Ideal.mul_mem_right _ _ hsq
      have hdiff : (newtonStep^[n + 1]) a - a ∈ J := by
        have hsub : (newtonStep^[n + 1]) a - x ∈ J :=
          Ideal.pow_le_self (by positivity) h2
        have := J.add_mem hsub h3
        convert this using 1; ring
      refine ⟨by rwa [hx_eq], ?_, hdiff⟩
      rw [Function.iterate_succ_apply', hx_eq]
      exact hstep

lemma idempotent_eq_of_sub_mem {B : Type*} [CommRing B] {I J : Ideal B}
    (hB : IsAdicComplete I B) (e : ℕ) (hJe : J ^ e ≤ I)
    {x y : B} (hx : x ^ 2 = x) (hy : y ^ 2 = y) (hxy : x - y ∈ J) : x = y := by
  have hcube : (x - y) ^ 3 = x - y := by
    calc (x - y) ^ 3 = x * x ^ 2 - 3 * x ^ 2 * y + 3 * x * y ^ 2 - y * y ^ 2 := by ring
      _ = x * x - 3 * x * y + 3 * x * y - y * y := by rw [hx, hy]
      _ = x ^ 2 - y ^ 2 := by ring
      _ = x - y := by rw [hx, hy]
  have hpow : ∀ m : ℕ, x - y ∈ J ^ (3 ^ m) := by
    intro m
    induction m with
    | zero => simpa using hxy
    | succ m ih =>
        rw [← hcube, pow_succ]
        have : (x - y) ^ 3 ∈ (J ^ (3 ^ m)) ^ 3 := Ideal.pow_mem_pow ih 3
        rwa [← pow_mul] at this
  suffices x - y = 0 from sub_eq_zero.mp this
  refine hB.toIsHausdorff.haus' (x - y) fun n => ?_
  rw [SModEq.sub_mem, sub_zero]
  have hle : n * e ≤ 3 ^ (n * e) := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hmem : x - y ∈ I ^ n :=
    (pow_le_pow_left' hJe n) <| by
      rw [← pow_mul, mul_comm]
      exact Ideal.pow_le_pow_right hle (hpow (n * e))
  simpa [Ideal.smul_eq_mul] using hmem

lemma exists_idempotent_lift {B : Type*} [CommRing B] {I J : Ideal B}
    (hB : IsAdicComplete I B) (hIJ : I ≤ J) (e : ℕ) (hJe : J ^ e ≤ I)
    (a : B) (ha : a ^ 2 - a ∈ J) :
    ∃ ε : B, ε ^ 2 = ε ∧ ε - a ∈ J := by
  have hJpow := newtonIter_props J ha
  have hstep_ge : ∀ m n : ℕ, m ≤ n →
      (newtonStep^[m]) a - (newtonStep^[n]) a ∈ J ^ (2 ^ m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
        have h1 : (newtonStep^[n + 1]) a - (newtonStep^[n]) a ∈ J ^ (2 ^ m) :=
          Ideal.pow_le_pow_right (Nat.pow_le_pow_right (by norm_num) hmn) (hJpow n).2.1
        have := (J ^ (2 ^ m)).sub_mem ih h1
        convert this using 1; ring
  let g : ℕ → B := fun n => (newtonStep^[n * e]) a
  have hJtoI : ∀ n : ℕ, J ^ (2 ^ (n * e)) ≤ I ^ n := fun n => by
    have hle : e * n ≤ 2 ^ (n * e) := by
      rw [mul_comm]
      exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    exact (Ideal.pow_le_pow_right hle).trans (by rw [pow_mul]; exact pow_le_pow_left' hJe n)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (I ^ m • (⊤ : Submodule B B))] := by
    intro m n hmn
    rw [SModEq.sub_mem]
    have hmem : g m - g n ∈ I ^ m :=
      hJtoI m (hstep_ge (m * e) (n * e) (Nat.mul_le_mul_right e hmn))
    simpa [Ideal.smul_eq_mul] using hmem
  rcases hB.toIsPrecomplete.prec (f := g) hcauchy with ⟨ε, hε⟩
  have hε_mem : ∀ n : ℕ, g n - ε ∈ I ^ n := fun n => by
    have := SModEq.sub_mem.mp (hε n)
    simpa [Ideal.smul_eq_mul] using this
  have hidem : ε ^ 2 = ε := by
    suffices ε ^ 2 - ε = 0 from sub_eq_zero.mp this
    refine hB.toIsHausdorff.haus' (ε ^ 2 - ε) fun n => ?_
    rw [SModEq.sub_mem, sub_zero]
    have hd : g n - ε ∈ I ^ n := hε_mem n
    have hgsq : (g n) ^ 2 - g n ∈ I ^ n := hJtoI n (hJpow (n * e)).1
    have hid : ε ^ 2 - ε = ((g n) ^ 2 - g n) + (g n - ε) * (1 - g n - ε) := by ring
    have hmem : ε ^ 2 - ε ∈ I ^ n := by
      rw [hid]
      exact (I ^ n).add_mem hgsq (Ideal.mul_mem_right _ _ hd)
    simpa [Ideal.smul_eq_mul] using hmem
  have hmod : ε - a ∈ J := by
    have h1 : ε - g 1 ∈ J := by
      have hg1 : g 1 - ε ∈ I := by simpa using hε_mem 1
      have : ε - g 1 ∈ I := by simpa using I.neg_mem hg1
      exact hIJ this
    have h2 : g 1 - a ∈ J := (hJpow (1 * e)).2.2
    have := J.add_mem h1 h2
    convert this using 1; ring
  exact ⟨ε, hidem, hmod⟩

lemma isUnit_one_add_of_mem {B : Type*} [CommRing B] {I J : Ideal B}
    (hB : IsAdicComplete I B) (e : ℕ) (hJe : J ^ e ≤ I)
    {x : B} (hx : x ∈ J) : IsUnit (1 + x) := by
  let y : B := -x
  have hy : y ∈ J := J.neg_mem hx
  let s : ℕ → B := fun n => ∑ k ∈ Finset.range (n * e), y ^ k
  have hyI : ∀ {m k : ℕ}, m * e ≤ k → y ^ k ∈ I ^ m := by
    intro m k hmk
    have : y ^ k ∈ J ^ (e * m) := by
      rw [mul_comm]
      exact Ideal.pow_le_pow_right hmk (Ideal.pow_mem_pow hy k)
    rw [pow_mul] at this
    exact pow_le_pow_left' hJe m this
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD (I ^ m • (⊤ : Submodule B B))] := by
    intro m n hmn
    rw [SModEq.sub_mem]
    have hsub : s n - s m = ∑ k ∈ Finset.Ico (m * e) (n * e), y ^ k :=
      (Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right e hmn)).symm
    have hmem : s n - s m ∈ I ^ m := by
      rw [hsub]
      exact (I ^ m).sum_mem fun k hk => hyI (Finset.mem_Ico.mp hk).1
    have hneg : s m - s n ∈ I ^ m := by convert (I ^ m).neg_mem hmem using 1; ring
    simpa [Ideal.smul_eq_mul] using hneg
  rcases hB.toIsPrecomplete.prec (f := s) hcauchy with ⟨inv, hinv⟩
  have hmul : (1 + x) * inv = 1 := by
    suffices (1 + x) * inv - 1 = 0 from sub_eq_zero.mp this
    refine hB.toIsHausdorff.haus' ((1 + x) * inv - 1) fun n => ?_
    rw [SModEq.sub_mem, sub_zero]
    have hd : s n - inv ∈ I ^ n := by
      have := SModEq.sub_mem.mp (hinv n)
      simpa [Ideal.smul_eq_mul] using this
    have hgeom : (1 - y) * s n - 1 = -(y ^ (n * e)) := by
      have := mul_neg_geom_sum y (n * e)
      linear_combination this
    have h1x : 1 + x = 1 - y := by simp [y]
    have hid : (1 + x) * inv - 1 = -(y ^ (n * e)) - (1 - y) * (s n - inv) := by
      rw [h1x]; linear_combination hgeom
    have hmem : (1 + x) * inv - 1 ∈ I ^ n := by
      rw [hid]
      exact (I ^ n).sub_mem ((I ^ n).neg_mem (hyI le_rfl)) (Ideal.mul_mem_left _ _ hd)
    simpa [Ideal.smul_eq_mul] using hmem
  exact IsUnit.of_mul_eq_one inv hmul

/-! ### Part 2: `O_F = integralClosure ℤ_[p] F` is a finite free DVR with finite residue field -/

lemma padicInt_adicComplete (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  have hmax : Ideal.span {(p : ℤ_[p])} = IsLocalRing.maximalIdeal ℤ_[p] :=
    (PadicInt.maximalIdeal_eq_span_p (p := p)).symm
  rw [hmax]
  infer_instance

lemma isLocalRing_of_complete_finite_quot {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (π₀ : R) (hcomp : IsAdicComplete (Ideal.span {π₀}) R)
    (hfin : Finite (R ⧸ Ideal.span {π₀}))
    (hmem_max : ∀ M : Ideal R, M.IsMaximal → π₀ ∈ M) :
    IsLocalRing R := by
  have hle_max : ∀ M : Ideal R, M.IsMaximal → Ideal.span {π₀} ≤ M :=
    fun M hM => (M.span_singleton_le_iff_mem).mpr (hmem_max M hM)
  have hprod_le : ∀ (s : Finset (Ideal (R ⧸ Ideal.span {π₀})))
      (a : Ideal (R ⧸ Ideal.span {π₀})), a ∈ s → (∏ x ∈ s, x) ≤ a := by
    classical
    intro s a ha
    induction s using Finset.induction_on with
    | empty => exact (Finset.notMem_empty a ha).elim
    | @insert b t hb ih =>
        rw [Finset.prod_insert hb]
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact Ideal.mul_le_left
        · exact Ideal.mul_le_right.trans (ih hat)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro r
  by_contra hnu
  push Not at hnu
  rcases Ideal.exists_le_maximal (Ideal.span {r})
    (Ideal.span_singleton_ne_top hnu.1) with ⟨M₁, hM₁, hr₁⟩
  rcases Ideal.exists_le_maximal (Ideal.span {1 - r})
    (Ideal.span_singleton_ne_top hnu.2) with ⟨M₂, hM₂, hr₂⟩
  have hMne : M₁ ≠ M₂ := by
    intro heq
    have h1 : r ∈ M₁ := hr₁ (Ideal.mem_span_singleton_self r)
    have h2 : 1 - r ∈ M₁ := heq ▸ hr₂ (Ideal.mem_span_singleton_self (1 - r))
    exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁ (by simpa using M₁.add_mem h1 h2) isUnit_one)
  let Q := R ⧸ Ideal.span {π₀}
  let mkQ : R →+* Q := Ideal.Quotient.mk _
  have hpull : ∀ {M : Ideal R}, M.IsMaximal → ∀ {x : R}, mkQ x ∈ Ideal.map mkQ M → x ∈ M := by
    intro M hM x hx
    rcases (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hx
      with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ M := hle_max M hM (Ideal.Quotient.eq.mp hyx.symm)
    simpa using M.add_mem hdiff hy
  have hmax_map : ∀ M : Ideal R, M.IsMaximal → (Ideal.map mkQ M).IsMaximal := fun M hM => by
    refine ⟨⟨fun htop => hM.ne_top ?_, fun N hlt => eq_top_iff.mpr fun _ _ => ?_⟩⟩
    · have h1 : mkQ 1 ∈ Ideal.map mkQ M := htop.symm ▸ Submodule.mem_top
      exact Ideal.eq_top_of_isUnit_mem M (hpull hM h1) isUnit_one
    · rcases SetLike.exists_of_lt hlt with ⟨q, hqN, hqM⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
      have hxM : x ∉ M := fun h => hqM (Ideal.mem_map_of_mem mkQ h)
      have hsup : M ⊔ Ideal.span {x} = ⊤ := by
        by_contra hne'
        exact hxM ((hM.eq_of_le hne' le_sup_left) ▸
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
      have h1sup : (1 : R) ∈ M ⊔ Ideal.span {x} := (Ideal.eq_top_iff_one _).mp hsup
      rcases Submodule.mem_sup.mp h1sup with ⟨a, ha, b, hb, hab⟩
      rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
      have h1Q : (1 : Q) = mkQ a + mkQ x * mkQ c := by
        rw [← map_mul, ← map_add, hab, map_one]
      have h1N : (1 : Q) ∈ N := by
        rw [h1Q]
        exact N.add_mem (hlt.le (Ideal.mem_map_of_mem mkQ ha)) (N.mul_mem_right _ hqN)
      exact (Ideal.eq_top_of_isUnit_mem N h1N isUnit_one).symm ▸ Submodule.mem_top
  let qM₁ : Ideal Q := Ideal.map mkQ M₁
  have hqM₁_max : qM₁.IsMaximal := hmax_map M₁ hM₁
  let others : Set (Ideal Q) := {N : Ideal Q | N.IsMaximal ∧ N ≠ qM₁}
  let _ : Fintype others := Set.Finite.fintype (Set.toFinite others)
  have hcop : IsCoprime qM₁ (∏ N ∈ others.toFinset, N) :=
    IsCoprime.prod_right fun N hN =>
      Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne hqM₁_max (Set.mem_toFinset.mp hN).1
          (Set.mem_toFinset.mp hN).2.symm)
  rcases Ideal.isCoprime_iff_exists.mp hcop with ⟨u, hu, v, hv, huv⟩
  let Jbar : Ideal Q := ⨅ (N : Ideal Q) (_ : N.IsMaximal), N
  have husq : u ^ 2 - u ∈ Jbar := by
    rw [Ideal.mem_iInf]; intro N; rw [Ideal.mem_iInf]; intro hN
    have hfac : u ^ 2 - u = -(u * v) := by
      have hv' : v = 1 - u := eq_sub_of_add_eq' huv
      rw [hv']; ring
    rw [hfac]
    refine N.neg_mem ?_
    by_cases hNq : N = qM₁
    · subst hNq; exact Ideal.mul_mem_right _ _ hu
    · exact Ideal.mul_mem_left _ _
        (hprod_le others.toFinset N (Set.mem_toFinset.mpr ⟨hN, hNq⟩) hv)
  have hJbar_nil : ∃ e : ℕ, Jbar ^ e = ⊥ := by
    have hnil : ∀ z ∈ Jbar, IsNilpotent z := fun z hz => by
      obtain ⟨a, b, hab, hpow⟩ : ∃ a b : ℕ, a < b ∧ z ^ a = z ^ b := by
        obtain ⟨a, b, hne, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => z ^ n)
        exact hne.lt_or_gt.elim (fun h => ⟨a, b, h, hpow⟩) (fun h => ⟨b, a, h, hpow.symm⟩)
      refine ⟨a, ?_⟩
      have hunit : IsUnit (1 - z ^ (b - a)) := by
        by_contra hnu'
        rcases Ideal.exists_le_maximal (Ideal.span {1 - z ^ (b - a)})
          (Ideal.span_singleton_ne_top hnu') with ⟨N, hN, hle⟩
        have hzN : z ^ (b - a) ∈ N :=
          N.pow_mem_of_mem (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hz N) hN) (b - a)
            (Nat.sub_pos_of_lt hab)
        have h1N : 1 - z ^ (b - a) ∈ N := hle (Ideal.mem_span_singleton_self _)
        exact hN.ne_top (Ideal.eq_top_of_isUnit_mem N (by simpa using N.add_mem h1N hzN) isUnit_one)
      exact hunit.mul_left_eq_zero.mp
        (by rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le, hpow, sub_self])
    classical
    rcases (IsNoetherian.noetherian Jbar : Jbar.FG) with ⟨S, hS⟩
    have hsub : ∀ (T : Finset Q), (↑T : Set Q) ⊆ Jbar →
        ∃ k : ℕ, (Ideal.span (↑T : Set Q)) ^ k = ⊥ := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | @insert z s _ ih =>
          rcases hnil z (hT (Finset.mem_coe.mpr (Finset.mem_insert_self z s))) with ⟨kz, hkz⟩
          rcases ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert z s)) hT)
            with ⟨ks, hks⟩
          refine ⟨kz + ks + 1, eq_bot_iff.mpr ?_⟩
          rw [Finset.coe_insert, Ideal.span_insert, ← Ideal.add_eq_sup, add_pow]
          refine Finset.sum_induction _ (fun K : Ideal Q => K ≤ ⊥)
            (fun _ _ h₁ h₂ => sup_le h₁ h₂) bot_le fun j _ => ?_
          by_cases hjz : kz ≤ j
          · have h0 : (Ideal.span {z}) ^ j = ⊥ := by
              rw [Ideal.span_singleton_pow, pow_eq_zero_of_le hjz hkz, Ideal.span_singleton_zero]
            simp [h0]
          · have hjs : ks ≤ kz + ks + 1 - j := by omega
            have h0 : (Ideal.span (↑s : Set Q)) ^ (kz + ks + 1 - j) = ⊥ :=
              eq_bot_iff.mpr ((Ideal.pow_le_pow_right hjs).trans hks.le)
            simp [h0]
    rcases hsub S (by rw [← hS]; exact Ideal.subset_span) with ⟨k, hk⟩
    have hS' : Ideal.span (↑S : Set Q) = Jbar := hS
    exact ⟨k, by rwa [hS'] at hk⟩
  rcases hJbar_nil with ⟨e, hJe0⟩
  let J : Ideal R := Ideal.comap mkQ Jbar
  have hIJ : Ideal.span {π₀} ≤ J := fun x hx => by
    change mkQ x ∈ Jbar
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Jbar.zero_mem
  have hJe : J ^ e ≤ Ideal.span {π₀} := fun x hx => by
    have hmap : Ideal.map mkQ (J ^ e) ≤ Jbar ^ e := by
      rw [Ideal.map_pow]; exact pow_le_pow_left' Ideal.map_comap_le e
    have : mkQ x ∈ Jbar ^ e := hmap (Ideal.mem_map_of_mem mkQ hx)
    rw [hJe0, Ideal.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  rcases Ideal.Quotient.mk_surjective u with ⟨a, rfl⟩
  have haJ : a ^ 2 - a ∈ J := by simpa [J, map_sub, map_pow] using husq
  rcases exists_idempotent_lift hcomp hIJ e hJe a haJ with ⟨ε, hε_idem, hε_mod⟩
  have hJM₁ : J ≤ M₁ := fun x hx =>
    hpull hM₁ (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx qM₁) hqM₁_max)
  let qM₂ : Ideal Q := Ideal.map mkQ M₂
  have hqM₂_max : qM₂.IsMaximal := hmax_map M₂ hM₂
  have hqM_ne : qM₂ ≠ qM₁ := fun heq => hMne <| Ideal.ext fun x =>
    ⟨fun hx => hpull hM₂ (by
       have h1 : mkQ x ∈ qM₁ := Ideal.mem_map_of_mem mkQ hx
       rwa [← heq] at h1),
     fun hx => hpull hM₁ (by
       have h2 : mkQ x ∈ qM₂ := Ideal.mem_map_of_mem mkQ hx
       rwa [heq] at h2)⟩
  have hJM₂ : J ≤ M₂ := fun x hx =>
    hpull hM₂ (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx qM₂) hqM₂_max)
  have hεM₁ : ε ∈ M₁ := by simpa using M₁.add_mem (hJM₁ hε_mod) (hpull hM₁ hu)
  have h1εM₂ : 1 - ε ∈ M₂ := by
    have hvM₂ : mkQ (1 - a) ∈ qM₂ := by
      have hv_eq : mkQ (1 - a) = v := by
        rw [map_sub, map_one]; exact (eq_sub_of_add_eq' huv).symm
      rw [hv_eq]
      exact hprod_le others.toFinset qM₂ (Set.mem_toFinset.mpr ⟨hqM₂_max, hqM_ne⟩) hv
    have := M₂.sub_mem (hpull hM₂ hvM₂) (hJM₂ hε_mod)
    convert this using 1; ring
  have hfac : ε * (ε - 1) = 0 := by linear_combination hε_idem
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact hM₂.ne_top (Ideal.eq_top_of_isUnit_mem M₂ (by simpa using h1εM₂) isUnit_one)
  · have hε1 : ε = 1 := sub_eq_zero.mp h1
    rw [hε1] at hεM₁
    exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁ hεM₁ isUnit_one)

lemma ringOfIntegers_props (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra ℤ_[p] F] [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    let R := ↥(integralClosure ℤ_[p] F)
    Module.Finite ℤ_[p] R ∧ Module.Free ℤ_[p] R ∧
      ∃ (hdvr : IsDiscreteValuationRing R),
        let _ : IsLocalRing R := hdvr.toIsLocalRing
        Finite (IsLocalRing.ResidueField R) ∧ CharP (IsLocalRing.ResidueField R) p := by
  intro R
  have : Algebra.IsSeparable ℚ_[p] F := Algebra.IsSeparable.of_integral ℚ_[p] F
  have hnoeth : IsNoetherian ℤ_[p] R :=
    IsIntegralClosure.isNoetherian ℤ_[p] ℚ_[p] F R
  have : Module.Finite ℤ_[p] R := Module.IsNoetherian.finite ℤ_[p] R
  have hR_tf : Module.IsTorsionFree ℤ_[p] R := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro z r hzr
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      apply Subtype.ext
      have hv : algebraMap ℤ_[p] F z * (r : F) = 0 := by
        have : z • (r : F) = 0 := congrArg Subtype.val hzr
        rwa [Algebra.smul_def] at this
      have hzne : algebraMap ℤ_[p] F z ≠ 0 := by
        intro h0
        rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] F] at h0
        have hq : algebraMap ℤ_[p] ℚ_[p] z = 0 :=
          (RingHom.injective (algebraMap ℚ_[p] F)) (by simpa using h0)
        exact hz ((IsFractionRing.injective ℤ_[p] ℚ_[p]) (by simpa using hq))
      exact (mul_eq_zero.mp hv).resolve_left hzne
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  have : IsDedekindDomain R :=
    IsIntegralClosure.isDedekindDomain ℤ_[p] ℚ_[p] F R
  have hcomp : IsAdicComplete (Ideal.span {(p : R)}) R := by
    simpa using isAdicComplete_of_finite_free (B := R) (p : ℤ_[p]) (padicInt_adicComplete p)
  have hp_mem_max : ∀ M : Ideal R, M.IsMaximal → (p : R) ∈ M := by
    intro M hM
    let m0 : Ideal ℤ_[p] := Ideal.comap (algebraMap ℤ_[p] R) M
    have hm0 : m0.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
    have heq : m0 = IsLocalRing.maximalIdeal ℤ_[p] := IsLocalRing.eq_maximalIdeal hm0
    have hp0 : (p : ℤ_[p]) ∈ m0 := by
      rw [heq, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _
    simpa [m0] using hp0
  have hp_not_unit : ¬ IsUnit (p : R) := by
    rcases Ideal.exists_maximal R with ⟨M, hM⟩
    exact fun hu => hM.ne_top (Ideal.eq_top_of_isUnit_mem M (hp_mem_max M hM) hu)
  have hp_ne : (p : R) ≠ 0 := by
    intro h0
    have h1 : ((p : ℕ) : F) = 0 := by
      simpa using congrArg (algebraMap R F) h0
    have h2 : ((p : ℕ) : ℚ_[p]) = 0 :=
      (RingHom.injective (algebraMap ℚ_[p] F)) (by simpa using h1)
    exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp h2)
  have hfin_quot : Finite (R ⧸ Ideal.span {(p : R)}) := by
    let b := Module.Free.chooseBasis ℤ_[p] R
    let _ : Fintype (Module.Free.ChooseBasisIndex ℤ_[p] R) :=
      Module.Free.ChooseBasisIndex.fintype ℤ_[p] R
    let f : (Module.Free.ChooseBasisIndex ℤ_[p] R → Fin p) → R ⧸ Ideal.span {(p : R)} :=
      fun g => Ideal.Quotient.mk _ (∑ i, (g i).1 • b i)
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    refine Finite.of_surjective f fun q => ?_
    rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
    have hdvd : ∀ i, ∃ (m : Fin p) (c : ℤ_[p]),
        (m.1 : ℤ_[p]) - b.repr r i = (p : ℤ_[p]) * c := fun i => by
      let a : ℕ := PadicInt.appr (b.repr r i) 1
      rcases Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (b.repr r i)) with ⟨c₀, hc₀⟩
      rw [pow_one] at hc₀
      refine ⟨⟨a % p, Nat.mod_lt a hp_pos⟩, -(c₀ + (a / p : ℕ)), ?_⟩
      have hdiv : (a : ℤ_[p]) = (p : ℤ_[p]) * (a / p : ℕ) + ((a % p : ℕ) : ℤ_[p]) := by
        exact_mod_cast (Nat.div_add_mod a p).symm
      linear_combination -hc₀ - hdiv
    choose g c hc using hdvd
    refine ⟨g, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨∑ i, c i • b i, ?_⟩)⟩
    have hsum : (∑ i, (g i).1 • b i) - r =
        ∑ i, (((g i).1 : ℤ_[p]) - b.repr r i) • b i := by
      conv_lhs => rw [← b.sum_repr r]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul, Nat.cast_smul_eq_nsmul]
    have hmul : (p : R) * ∑ i, c i • b i = ∑ i, ((p : ℤ_[p]) * c i) • b i := by
      have h1 : (p : R) * ∑ i, c i • b i = (p : ℤ_[p]) • ∑ i, c i • b i := by
        rw [← map_natCast (algebraMap ℤ_[p] R) p, Algebra.smul_def]
      rw [h1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    rw [hsum, hmul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]
  have : IsLocalRing R := isLocalRing_of_complete_finite_quot (p : R) hcomp hfin_quot hp_mem_max
  have hnot_field : ¬ IsField R := fun hf => by
    rcases hf.mul_inv_cancel hp_ne with ⟨inv, hinv⟩
    exact hp_not_unit (IsUnit.of_mul_eq_one inv hinv)
  have hdvr : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hnot_field).out 2 0).mp ‹IsDedekindDomain R›
  have hp_max : Ideal.span {(p : R)} ≤ IsLocalRing.maximalIdeal R :=
    ((IsLocalRing.maximalIdeal R).span_singleton_le_iff_mem).mpr
      (hp_mem_max _ (IsLocalRing.maximalIdeal.isMaximal R))
  have hfin_res : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (Ideal.Quotient.factor hp_max) (Ideal.Quotient.factor_surjective hp_max)
  have hchar_res : CharP (IsLocalRing.ResidueField R) p := by
    have hp0 : (p : IsLocalRing.ResidueField R) = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (p : R) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hp_mem_max _ (IsLocalRing.maximalIdeal.isMaximal R))
    rcases CharP.exists (IsLocalRing.ResidueField R) with ⟨q, hq⟩
    have hdvd : q ∣ p := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) q p).mp hp0
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd q hdvd with rfl | rfl
    · have h10 := CharP.cast_eq_zero (IsLocalRing.ResidueField R) 1
      rw [Nat.cast_one] at h10
      exact (one_ne_zero h10).elim
    · exact hq
  exact ⟨inferInstance, inferInstance, hdvr, hfin_res, hchar_res⟩

/-! ### Part 3: Orthogonal primitive idempotents of `k_F ⊗_{𝔽_p} k` and Frobenius transitivity -/

lemma finite_reduced_decomp :
    ∀ (n : ℕ) (A : Type*) [CommRing A] [Finite A] [IsReduced A],
      Nat.card A = n →
      ∃ (m : ℕ) (e : Fin m → A),
        (∀ i, e i ^ 2 = e i) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∑ i, e i = 1) ∧
        (∀ i, (Ideal.span {1 - e i}).IsMaximal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A _ hfin hred hcard
      let _ : Fintype A := Fintype.ofFinite A
      by_cases hsub : Subsingleton A
      · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          Subsingleton.elim _ _, fun i => i.elim0⟩
      · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hfld : IsField A
        · let _ : Field A := hfld.toField
          refine ⟨1, fun _ => 1, by simp, fun i j h => absurd (Subsingleton.elim i j) h,
            by simp, fun _ => ?_⟩
          rw [sub_self, Ideal.span_singleton_zero]
          exact Ideal.bot_isMaximal
        · obtain ⟨x, hx0, hxnu⟩ : ∃ x : A, x ≠ 0 ∧ ¬ IsUnit x := by
            by_contra hall
            push Not at hall
            exact hfld
              { exists_pair_ne := exists_pair_ne A
                mul_comm := mul_comm
                mul_inv_cancel := fun {a} ha => by
                  rcases hall a ha with ⟨u, rfl⟩
                  exact ⟨↑u⁻¹, u.mul_inv⟩ }
          obtain ⟨a, b, ha1, hab, hpow⟩ : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ x ^ a = x ^ b := by
            obtain ⟨a, b, hne, hp⟩ :=
              Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ (k + 1))
            rcases hne.lt_or_gt with h | h
            · exact ⟨a + 1, b + 1, by omega, by omega, hp⟩
            · exact ⟨b + 1, a + 1, by omega, by omega, hp.symm⟩
          let d : ℕ := b - a
          have hd : 1 ≤ d := by omega
          have hiter : ∀ k : ℕ, x ^ (a + k * d) = x ^ a := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
                have : a + (k + 1) * d = a + k * d + d := by ring
                rw [this, pow_add, ihk, ← pow_add, show a + d = b by omega, hpow.symm]
          let r : ℕ := a * d
          have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos ha1 hd).ne'
          have hε_idem : (x ^ r) ^ 2 = x ^ r := by
            have hle : a ≤ r := Nat.le_mul_of_pos_right a hd
            calc (x ^ r) ^ 2 = x ^ (r + a * d) := by dsimp [r]; rw [sq, ← pow_add]
              _ = x ^ (r - a + (a + a * d)) := by congr 1; omega
              _ = x ^ (r - a) * x ^ (a + a * d) := pow_add _ _ _
              _ = x ^ (r - a) * x ^ a := by rw [hiter a]
              _ = x ^ r := by rw [← pow_add, Nat.sub_add_cancel hle]
          set ε : A := x ^ r
          have hε0 : ε ≠ 0 := fun h0 => hx0 (IsNilpotent.eq_zero ⟨r, h0⟩)
          have hε1 : ε ≠ 1 := fun h1 =>
            hxnu (IsUnit.of_mul_eq_one (x ^ (r - 1)) (by
              rw [← pow_succ', Nat.sub_add_cancel hr1]; exact h1))
          let I₁ : Ideal A := Ideal.span {1 - ε}
          let I₂ : Ideal A := Ideal.span {ε}
          have hcop : IsCoprime I₁ I₂ :=
            Ideal.isCoprime_iff_exists.mpr
              ⟨1 - ε, Ideal.mem_span_singleton_self _, ε, Ideal.mem_span_singleton_self _, by ring⟩
          have hinter : I₁ ⊓ I₂ = ⊥ := by
            rw [eq_bot_iff]
            intro z ⟨hz1, hz2⟩
            rcases Ideal.mem_span_singleton.mp hz1 with ⟨u1, rfl⟩
            rcases Ideal.mem_span_singleton.mp hz2 with ⟨u2, hu2⟩
            have h0 : (1 - ε) * (ε * u2) = 0 := by
              calc (1 - ε) * (ε * u2) = (ε - ε ^ 2) * u2 := by ring
                _ = 0 := by rw [hε_idem, sub_self, zero_mul]
            have h1 : (1 - ε) * u1 = (ε - ε ^ 2) * u1 + (1 - ε) * ((1 - ε) * u1) := by ring
            rw [Ideal.mem_bot, h1, hε_idem, sub_self, zero_mul, zero_add, hu2, h0]
          let eqv : A ≃+* (A ⧸ I₁) × (A ⧸ I₂) :=
            (RingEquiv.quotientBot A).symm.trans
              ((Ideal.quotEquivOfEq hinter.symm).trans
                (Ideal.quotientInfEquivQuotientProd I₁ I₂ hcop))
          have hred1 : IsReduced (A ⧸ I₁) :=
            ⟨fun q ⟨k, hk⟩ => by
              rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
              have hyk : y ^ k ∈ I₁ := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_pow] at hk)
              rcases Ideal.mem_span_singleton.mp hyk with ⟨c, hc⟩
              have hnil1 : (ε * y) ^ (k + 1) = 0 := by
                calc (ε * y) ^ (k + 1) = ε ^ k * (ε * y ^ k) * y := by
                      rw [mul_pow, pow_succ]; ring
                  _ = ε ^ k * ((ε - ε ^ 2) * c) * y := by rw [hc]; ring
                  _ = 0 := by rw [hε_idem, sub_self]; ring
              have hey : ε * y = 0 := IsNilpotent.eq_zero ⟨k + 1, hnil1⟩
              apply Ideal.Quotient.eq_zero_iff_mem.mpr
              exact Ideal.mem_span_singleton.mpr ⟨y, by linear_combination hey⟩⟩
          have hred2 : IsReduced (A ⧸ I₂) :=
            ⟨fun q ⟨k, hk⟩ => by
              rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
              have hyk : y ^ k ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_pow] at hk)
              rcases Ideal.mem_span_singleton.mp hyk with ⟨c, hc⟩
              have hnil2 : ((1 - ε) * y) ^ (k + 1) = 0 := by
                calc ((1 - ε) * y) ^ (k + 1) = (1 - ε) ^ k * ((1 - ε) * y ^ k) * y := by
                      rw [mul_pow, pow_succ]; ring
                  _ = (1 - ε) ^ k * ((ε - ε ^ 2) * c) * y := by rw [hc]; ring
                  _ = 0 := by rw [hε_idem, sub_self]; ring
              have hey : (1 - ε) * y = 0 := IsNilpotent.eq_zero ⟨k + 1, hnil2⟩
              apply Ideal.Quotient.eq_zero_iff_mem.mpr
              have hye : y = ε * y := by linear_combination hey
              exact Ideal.mem_span_singleton.mpr ⟨y, hye⟩⟩
          have hnt1 : Nontrivial (A ⧸ I₁) := Ideal.Quotient.nontrivial_iff.mpr (by
            intro htop
            rcases Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop) with ⟨c, hc⟩
            have : ε = (ε - ε ^ 2) * c := by
              calc ε = ε * 1 := (mul_one ε).symm
                _ = ε * ((1 - ε) * c) := by rw [← hc]
                _ = (ε - ε ^ 2) * c := by ring
            rw [hε_idem, sub_self, zero_mul] at this
            exact hε0 this)
          have hnt2 : Nontrivial (A ⧸ I₂) := Ideal.Quotient.nontrivial_iff.mpr (by
            intro htop
            rcases Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop) with ⟨c, hc⟩
            have : 1 - ε = (ε - ε ^ 2) * c := by
              calc 1 - ε = (1 - ε) * 1 := (mul_one _).symm
                _ = (1 - ε) * (ε * c) := by rw [← hc]
                _ = (ε - ε ^ 2) * c := by ring
            rw [hε_idem, sub_self, zero_mul] at this
            exact hε1 (sub_eq_zero.mp this).symm)
          have hc_prod : Nat.card (A ⧸ I₁) * Nat.card (A ⧸ I₂) = n := by
            rw [← Nat.card_prod, ← Nat.card_congr eqv.toEquiv, hcard]
          have hgt1 : 1 < Nat.card (A ⧸ I₁) := Finite.one_lt_card
          have hgt2 : 1 < Nat.card (A ⧸ I₂) := Finite.one_lt_card
          have hlt1 : Nat.card (A ⧸ I₁) < n := by nlinarith
          have hlt2 : Nat.card (A ⧸ I₂) < n := by nlinarith
          rcases ih _ hlt1 (A ⧸ I₁) rfl with ⟨m₁, e₁, hid₁, hor₁, hsum₁, hmax₁⟩
          rcases ih _ hlt2 (A ⧸ I₂) rfl with ⟨m₂, e₂, hid₂, hor₂, hsum₂, hmax₂⟩
          let eSum : Fin m₁ ⊕ Fin m₂ → A := fun s =>
            match s with
            | Sum.inl i => eqv.symm (e₁ i, 0)
            | Sum.inr j => eqv.symm (0, e₂ j)
          have hidS : ∀ s, eSum s ^ 2 = eSum s := by
            rintro (i | j) <;> apply eqv.injective <;> simp [eSum, map_pow, hid₁, hid₂]
          have horS : ∀ s t, s ≠ t → eSum s * eSum t = 0 := by
            intro s t hne
            apply eqv.injective
            cases s with
            | inl i =>
                cases t with
                | inl i' => simp [eSum, hor₁ i i' (fun h => hne (h ▸ rfl))]
                | inr j' => simp [eSum]
            | inr j =>
                cases t with
                | inl i' => simp [eSum]
                | inr j' => simp [eSum, hor₂ j j' (fun h => hne (h ▸ rfl))]
          have hsumS : (∑ s, eSum s) = 1 := by
            apply eqv.injective
            rw [Fintype.sum_sum_type, map_add, map_sum, map_sum, map_one]
            simp [eSum, Prod.fst_sum, Prod.snd_sum, Prod.ext_iff, hsum₁, hsum₂]
          have hmaxS : ∀ s, (Ideal.span {1 - eSum s}).IsMaximal := by
            rintro (i | j)
            · let p1 : A →+* A ⧸ I₁ := (RingHom.fst _ _).comp eqv.toRingHom
              have hsurj : Function.Surjective p1 :=
                Prod.fst_surjective.comp eqv.surjective
              have hcomap : Ideal.comap p1 (Ideal.span {1 - e₁ i}) =
                  Ideal.span {1 - eSum (Sum.inl i)} := by
                ext z
                simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
                refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨c, hc⟩ => ⟨p1 c, by
                  rw [hc, map_mul, map_sub, map_one]; simp [p1, eSum]⟩⟩
                refine ⟨eqv.symm (q, (eqv z).2), eqv.injective ?_⟩
                ext
                · simp [eSum]; exact hq
                · simp [eSum]
              rw [← hcomap]
              exact Ideal.comap_isMaximal_of_surjective p1 hsurj (K := Ideal.span {1 - e₁ i})
            · let p2 : A →+* A ⧸ I₂ := (RingHom.snd _ _).comp eqv.toRingHom
              have hsurj : Function.Surjective p2 :=
                Prod.snd_surjective.comp eqv.surjective
              have hcomap : Ideal.comap p2 (Ideal.span {1 - e₂ j}) =
                  Ideal.span {1 - eSum (Sum.inr j)} := by
                ext z
                simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
                refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨c, hc⟩ => ⟨p2 c, by
                  rw [hc, map_mul, map_sub, map_one]; simp [p2, eSum]⟩⟩
                refine ⟨eqv.symm ((eqv z).1, q), eqv.injective ?_⟩
                ext
                · simp [eSum]
                · simp [eSum]; exact hq
              rw [← hcomap]
              exact Ideal.comap_isMaximal_of_surjective p2 hsurj (K := Ideal.span {1 - e₂ j})
          let fe := finSumFinEquiv (m := m₁) (n := m₂)
          refine ⟨m₁ + m₂, eSum ∘ fe.symm, fun i => hidS _,
            fun i j h => horS _ _ (fe.symm.injective.ne h), ?_, fun i => hmaxS _⟩
          simpa [Function.comp_def] using (Equiv.sum_comp fe.symm eSum).trans hsumS

lemma tensor_finite_fields_idempotents (p : ℕ) [Fact p.Prime]
    (kF k : Type) [Field kF] [Finite kF] [CharP kF p] [Field k] [Finite k] [CharP k p] :
    letI : Algebra (ZMod p) kF := ZMod.algebra kF p
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    let A := kF ⊗[ZMod p] k
    let frobK : k →ₐ[ZMod p] k :=
      { frobenius k p with
        commutes' := fun z => by
          change (algebraMap (ZMod p) k z) ^ p = algebraMap (ZMod p) k z
          rw [← map_pow, ZMod.pow_card] }
    let τ : A →ₐ[ZMod p] A := Algebra.TensorProduct.map (AlgHom.id (ZMod p) kF) frobK
    ∃ (m : ℕ) (_ : 0 < m) (e : Fin m → A) (σ : Equiv.Perm (Fin m)),
      (∀ i, e i ^ 2 = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i, e i = 1) ∧
      (∀ i, (Ideal.span {1 - e i}).IsMaximal) ∧
      (∀ i, τ (e i) = e (σ i)) ∧
      (∀ i j : Fin m, ∃ n : ℕ, (σ^[n]) i = j) := by
  classical
  let _ : Algebra (ZMod p) kF := ZMod.algebra kF p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Fintype kF := Fintype.ofFinite kF
  let _ : Fintype k := Fintype.ofFinite k
  let A := kF ⊗[ZMod p] k
  let frobK : k →ₐ[ZMod p] k :=
    { frobenius k p with
      commutes' := fun z => by
        change (algebraMap (ZMod p) k z) ^ p = algebraMap (ZMod p) k z
        rw [← map_pow, ZMod.pow_card] }
  let τ : A →ₐ[ZMod p] A := Algebra.TensorProduct.map (AlgHom.id (ZMod p) kF) frobK
  have : Nontrivial A := inferInstance
  have : CharP A p := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) A)) p
  have : Finite A := by
    have : Module.Finite (ZMod p) kF := Module.Finite.of_basis (Module.Basis.ofVectorSpace (ZMod p) kF)
    have : Module.Finite (ZMod p) k := Module.Finite.of_basis (Module.Basis.ofVectorSpace (ZMod p) k)
    have : Module.Finite (ZMod p) A := Module.Finite.tensorProduct (ZMod p) kF k
    exact Module.finite_of_finite (ZMod p)
  have : IsReduced A := by
    obtain ⟨n₁, hn₁, hcard₁⟩ : ∃ n₁ : ℕ, 1 ≤ n₁ ∧ Fintype.card kF = p ^ n₁ := by
      rcases FiniteField.card kF p with ⟨n₁, _, h⟩
      exact ⟨(n₁ : ℕ), n₁.2, h⟩
    obtain ⟨n₂, hn₂, hcard₂⟩ : ∃ n₂ : ℕ, 1 ≤ n₂ ∧ Fintype.card k = p ^ n₂ := by
      rcases FiniteField.card k p with ⟨n₂, _, h⟩
      exact ⟨(n₂ : ℕ), n₂.2, h⟩
    have hpow_self : ∀ (F' : Type) [Field F'] [Fintype F'] (a b : ℕ),
        1 ≤ a → 1 ≤ b → Fintype.card F' = p ^ a → ∀ x : F', x ^ (p ^ (a * b)) = x := by
      intro F' _ _ a b _ hb hF' x
      induction b, hb using Nat.le_induction with
      | base => rw [mul_one, ← hF', FiniteField.pow_card]
      | succ b _ ih =>
          rw [mul_add, mul_one, pow_add, pow_mul, ih, ← hF', FiniteField.pow_card]
    let N : ℕ := n₁ * n₂
    have hpN_pos : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
    have hA_pow : ∀ z : A, z ^ (p ^ N) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [zero_pow hpN_pos.ne']
      | tmul x y =>
          have h1 : x ^ (p ^ N) = x := hpow_self kF n₁ n₂ hn₁ hn₂ hcard₁ x
          have h2 : y ^ (p ^ N) = y := by
            dsimp [N]; rw [mul_comm]; exact hpow_self k n₂ n₁ hn₂ hn₁ hcard₂ y
          rw [Algebra.TensorProduct.tmul_pow, h1, h2]
      | add z₁ z₂ ih₁ ih₂ =>
          rw [add_pow_char_pow, ih₁, ih₂]
    refine ⟨fun z ⟨r, hzr⟩ => ?_⟩
    have hiter : ∀ t : ℕ, z ^ ((p ^ N) ^ t) = z := by
      intro t
      induction t with
      | zero => simp
      | succ t iht => rw [pow_succ, pow_mul, iht, hA_pow]
    have hpN : 1 < p ^ N := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hn₁ hn₂).ne'
    have hle : r ≤ (p ^ N) ^ r := (Nat.lt_pow_self hpN).le
    rw [← hiter r]
    exact pow_eq_zero_of_le hle hzr
  rcases finite_reduced_decomp (Nat.card A) A rfl with ⟨m, e, hid, hor, hsum, hmax⟩
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hsum
  have he_ne : ∀ i, e i ≠ 0 := fun i h0 =>
    (hmax i).ne_top (by simp [h0])
  have hmin : ∀ (i : Fin m) (z : A), z ^ 2 = z → e i * z = z → z = 0 ∨ z = e i := by
    intro i z hz hez
    let mkI : A →+* A ⧸ Ideal.span {1 - e i} := Ideal.Quotient.mk _
    let _ : Field (A ⧸ Ideal.span {1 - e i}) := Ideal.Quotient.field _
    have hq : mkI z * (mkI z - 1) = 0 := by
      rw [mul_sub, mul_one, ← sq, ← map_pow, hz, sub_self]
    rcases mul_eq_zero.mp hq with h0 | h1
    · left
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨c, hc⟩
      calc z = e i * z := hez.symm
        _ = (e i - e i ^ 2) * c := by rw [hc]; ring
        _ = 0 := by rw [hid i, sub_self, zero_mul]
    · right
      have : z - 1 ∈ Ideal.span {1 - e i} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_sub, map_one])
      rcases Ideal.mem_span_singleton.mp this with ⟨c, hc⟩
      have : e i * (z - 1) = 0 := by
        rw [hc]; calc e i * ((1 - e i) * c) = (e i - e i ^ 2) * c := by ring
          _ = 0 := by rw [hid i, sub_self, zero_mul]
      linear_combination this - hez
  let bF := Module.Basis.ofVectorSpace (ZMod p) kF
  have hbF_rep : ∀ z : A,
      z = ∑ s, bF s ⊗ₜ[ZMod p]
        (TensorProduct.lid (ZMod p) k (TensorProduct.map (bF.coord s) LinearMap.id z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        have hx : x = ∑ s, bF.repr x s • bF s := (bF.sum_repr x).symm
        conv_lhs => rw [hx]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [TensorProduct.smul_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
        conv_lhs => rw [ih₁, ih₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← TensorProduct.tmul_add, map_add, map_add]
  have hbF_uniq : ∀ (c : _ → k), (∑ s, bF s ⊗ₜ[ZMod p] c s : A) = 0 → ∀ s, c s = 0 := by
    intro c h0 s
    have := congrArg (fun z => TensorProduct.lid (ZMod p) k
      (TensorProduct.map (bF.coord s) LinearMap.id z)) h0
    simpa [bF.coord_apply, bF.repr_self] using this
  have hτ_inj : Function.Injective τ := by
    intro z₁ z₂ heq
    have h0 : τ (z₁ - z₂) = 0 := by rw [map_sub, heq, sub_self]
    set c := fun s => TensorProduct.lid (ZMod p) k
      (TensorProduct.map (bF.coord s) LinearMap.id (z₁ - z₂))
    have hc : z₁ - z₂ = ∑ s, bF s ⊗ₜ[ZMod p] c s := hbF_rep (z₁ - z₂)
    have h0' : (∑ s, bF s ⊗ₜ[ZMod p] frobK (c s) : A) = 0 := by
      rw [← h0, hc, map_sum]; rfl
    have hc0 : ∀ s, c s = 0 := fun s => by
      have hs : frobenius k p (c s) = frobenius k p 0 := by
        simpa [frobK] using hbF_uniq _ h0' s
      exact frobenius_inj k p hs
    apply sub_eq_zero.mp
    rw [hc]; simp [hc0]
  have hτ_perm : ∀ i : Fin m, ∃ j : Fin m, τ (e i) = e j := by
    intro i
    have hne : τ (e i) ≠ 0 := fun h => he_ne i (hτ_inj (by rw [h, map_zero]))
    have hex : ∃ j : Fin m, e j * τ (e i) ≠ 0 := by
      by_contra hall
      push Not at hall
      have : τ (e i) = (∑ j, e j) * τ (e i) := by rw [hsum, one_mul]
      rw [Finset.sum_mul] at this
      simp [hall] at this
      exact hne this
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hz : (e j * τ (e i)) ^ 2 = e j * τ (e i) := by
      rw [mul_pow, hid j, ← map_pow, hid i]
    have hej : e j * τ (e i) = e j :=
      (hmin j _ hz (by rw [← mul_assoc, ← sq, hid j])).resolve_left hj
    have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
    obtain ⟨w, hw⟩ : ∃ w : A, τ w = e j := hbij.2 (e j)
    have hw_idem : w ^ 2 = w := hτ_inj (by rw [map_pow, hw, hid j])
    have hwi : e i * w = w := hτ_inj (by rw [map_mul, hw, mul_comm, hej])
    have hw0 : w ≠ 0 := fun h0 => he_ne j (by rw [← hw, h0, map_zero])
    have hweq : w = e i := (hmin i w hw_idem hwi).resolve_left hw0
    rw [← hweq, hw]
  choose σf hσf using hτ_perm
  have hσ_inj : Function.Injective σf := by
    intro i₁ i₂ heq
    by_contra hne
    have heq' : e i₁ = e i₂ := hτ_inj (by rw [hσf, hσf, heq])
    have := hor i₁ i₂ hne
    rw [← heq', ← sq, hid i₁] at this
    exact he_ne i₁ this
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ : ∀ i, τ (e i) = e (σ i) := hσf
  have hfixed_idem : ∀ z : A, z ^ 2 = z → τ z = z → z = 0 ∨ z = 1 := by
    intro z hz hτz
    set c := fun s => TensorProduct.lid (ZMod p) k
      (TensorProduct.map (bF.coord s) LinearMap.id z)
    have hc : z = ∑ s, bF s ⊗ₜ[ZMod p] c s := hbF_rep z
    have hcp : ∀ s, (c s) ^ p = c s := by
      intro s
      have heq : (∑ t, bF t ⊗ₜ[ZMod p] ((c t) ^ p - c t) : A) = 0 := by
        have h1 : τ z - z = 0 := sub_eq_zero.mpr hτz
        rw [hc, map_sum, ← Finset.sum_sub_distrib] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun t _ => TensorProduct.tmul_sub _ _ _
      exact sub_eq_zero.mp (hbF_uniq _ heq s)
    have hfp : ∀ y : k, y ^ p = y → ∃ a : ZMod p, algebraMap (ZMod p) k a = y := by
      intro y hy
      let P : Polynomial k := Polynomial.X ^ p - Polynomial.X
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hdeg : P.natDegree = p := by
        dsimp [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow p
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp1
      have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hdeg; omega
      let Sfp : Finset k := Finset.univ.image (algebraMap (ZMod p) k)
      have hsub : Sfp ⊆ P.roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
        simp [P, ← map_pow, ZMod.pow_card]
      have hcardS : Sfp.card = p := by
        rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
      have hcardR : P.roots.toFinset.card ≤ p :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg.le)
      have hEq : Sfp = P.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hyR : y ∈ Sfp := by
        rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
        simp [P, hy]
      rcases Finset.mem_image.mp hyR with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    choose a ha using fun s => hfp (c s) (hcp s)
    let x : kF := ∑ s, a s • bF s
    have hzx : z = x ⊗ₜ[ZMod p] 1 := by
      rw [hc]
      dsimp [x]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha s]
    have hx_idem : x * (x - 1) = 0 := by
      apply (RingHom.injective (Algebra.TensorProduct.includeLeftRingHom : kF →+* A))
      rw [map_mul, map_sub, map_one, map_zero]
      change (x ⊗ₜ[ZMod p] (1 : k)) * (x ⊗ₜ[ZMod p] 1 - 1) = 0
      rw [← hzx, mul_sub, mul_one, ← sq, hz, sub_self]
    rcases mul_eq_zero.mp hx_idem with hx0 | hx1
    · left; rw [hzx, hx0, TensorProduct.zero_tmul]
    · right; rw [hzx, sub_eq_zero.mp hx1]; rfl
  refine ⟨m, hm, e, σ, hid, hor, hsum, hmax, hσ, fun i j => ?_⟩
  let orb : Finset (Fin m) := Finset.univ.filter fun l => ∃ n : ℕ, (σ^[n]) i = l
  have hmem_orb : ∀ l, l ∈ orb ↔ ∃ n : ℕ, (σ^[n]) i = l := fun l => by
    simp [orb]
  have hmap : ∀ l, l ∈ orb ↔ σ l ∈ orb := by
    intro l
    rw [hmem_orb, hmem_orb]
    refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩, fun ⟨n, hn⟩ => ?_⟩
    obtain ⟨d, hd, hpow⟩ : ∃ d : ℕ, 1 ≤ d ∧ σ ^ d = 1 :=
      ⟨Fintype.card (Equiv.Perm (Fin m)), Fintype.card_pos, pow_card_eq_one⟩
    cases n with
    | zero =>
        refine ⟨d - 1, σ.injective ?_⟩
        have hsucc : σ ((σ^[d - 1]) i) = (σ^[d]) i := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, Function.iterate_succ_apply']
        rw [hsucc]
        have hd_eq : (σ^[d]) i = (σ ^ d) i := by rw [Equiv.Perm.coe_pow]
        rw [hd_eq, hpow, Equiv.Perm.one_apply]
        exact hn
    | succ n' =>
        rw [Function.iterate_succ_apply'] at hn
        exact ⟨n', σ.injective hn⟩
  let z : A := ∑ l ∈ orb, e l
  have hz_idem : z ^ 2 = z := by
    dsimp [z]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_eq_single l (fun l' _ hne => hor l l' hne.symm)
      (fun h => (h hl).elim), ← sq, hid l]
  have hz_fix : τ z = z := by
    dsimp [z]
    rw [map_sum]
    simp_rw [hσ]
    exact Finset.sum_bij (fun l _ => σ l) (fun l hl => (hmap l).mp hl)
      (fun _ _ _ _ h => σ.injective h)
      (fun l hl => ⟨σ.symm l, (hmap _).mpr (by simpa using hl), by simp⟩)
      (fun _ _ => rfl)
  have hi_orb : i ∈ orb := (hmem_orb i).mpr ⟨0, rfl⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have : e i * z = e i := by
      dsimp [z]
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun l _ hne => hor i l hne.symm)
        (fun h => (h hi_orb).elim), ← sq, hid i]
    rw [h0, mul_zero] at this
    exact he_ne i this.symm
  have hz1 : z = 1 := (hfixed_idem z hz_idem hz_fix).resolve_left hz_ne
  have hj_orb : j ∈ orb := by
    by_contra hj
    have : e j * z = 0 := by
      dsimp [z]
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l hl => hor j l (fun h => hj (h ▸ hl))
    rw [hz1, mul_one] at this
    exact he_ne j this
  exact (hmem_orb j).mp hj_orb

/-! ### Part 4: Freeness over `D⟦X⟧` for a PID domain `D` via two-sided Nakayama -/

lemma free_over_powerSeries_pid {D : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    {N : Type*} [AddCommGroup N] [Module (PowerSeries D) N] [Module.Finite (PowerSeries D) N]
    (hX_reg : ∀ x : N, (PowerSeries.X : PowerSeries D) • x = 0 → x = 0)
    (hD_tf : ∀ (d : D) (x : N), d ≠ 0 →
      (PowerSeries.C d : PowerSeries D) • x ∈
        Ideal.span {(PowerSeries.X : PowerSeries D)} • (⊤ : Submodule (PowerSeries D) N) →
      x ∈ Ideal.span {(PowerSeries.X : PowerSeries D)} • (⊤ : Submodule (PowerSeries D) N)) :
    ∃ r : ℕ, Nonempty ((Fin r → PowerSeries D) ≃ₗ[PowerSeries D] N) := by
  set A := PowerSeries D
  set IX : Ideal A := Ideal.span {(PowerSeries.X : A)}
  set XN : Submodule A N := IX • ⊤
  have hX_jac : IX ≤ (⊥ : Ideal A).jacobson := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro g
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  let Q := N ⧸ XN
  let _ : Module D N := Module.compHom N (PowerSeries.C : D →+* A)
  let _ : Module D Q := Module.compHom Q (PowerSeries.C : D →+* A)
  have hmem_XN : ∀ x : N, x ∈ XN ↔ ∃ y : N, x = (PowerSeries.X : A) • y := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨y, hy⟩ =>
      hy ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial⟩
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_)
      (fun u v ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => ⟨y₁ + y₂, by rw [h₁, h₂, smul_add]⟩)
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    exact ⟨c • y, mul_smul _ _ _⟩
  have hQ_fin : Module.Finite D Q := by
    classical
    rcases Module.Finite.fg_top (R := A) (M := N) with ⟨S, hS⟩
    refine ⟨⟨S.image (Submodule.mkQ XN), eq_top_iff.mpr fun q _ => ?_⟩⟩
    rcases Submodule.Quotient.mk_surjective XN q with ⟨x, rfl⟩
    have hx : x ∈ Submodule.span A (↑S : Set N) := hS ▸ trivial
    refine Submodule.span_induction (p := fun y _ =>
        Submodule.mkQ XN y ∈ Submodule.span D (↑(S.image (Submodule.mkQ XN)) : Set Q))
      (fun y hy => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun f y _ hy => ?_) hx
    have hf : ∃ g : A, f - PowerSeries.C (PowerSeries.constantCoeff f) = PowerSeries.X * g :=
      PowerSeries.X_dvd_iff.mpr (by simp)
    rcases hf with ⟨g, hg⟩
    have hdiff : Submodule.mkQ XN (f • y) =
        @SMul.smul D Q _ (PowerSeries.constantCoeff f) (Submodule.mkQ XN y) := by
      change Submodule.mkQ XN (f • y) =
        Submodule.mkQ XN ((PowerSeries.C (PowerSeries.constantCoeff f) : A) • y)
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← sub_smul, hg, mul_smul]
      exact (hmem_XN _).mpr ⟨g • y, rfl⟩
    rw [hdiff]
    exact Submodule.smul_mem _ _ hy
  have hQ_tf : Module.IsTorsionFree D Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro d q hdq
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      rcases Submodule.Quotient.mk_surjective XN q with ⟨x, rfl⟩
      have hmem : (PowerSeries.C d : A) • x ∈ XN :=
        (Submodule.Quotient.mk_eq_zero XN).mp hdq
      exact (Submodule.Quotient.mk_eq_zero XN).mpr (hD_tf d x hd hmem)
  have : Module.Free D Q := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis D Q
  let _ : Fintype (Module.Free.ChooseBasisIndex D Q) :=
    Module.Free.ChooseBasisIndex.fintype D Q
  let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex D Q)
  let bQr : Module.Basis (Fin r) D Q := bQ.reindex (Fintype.equivFin _)
  choose v hv using fun i : Fin r => Submodule.Quotient.mk_surjective XN (bQr i)
  let α : (Fin r → A) →ₗ[A] N :=
    { toFun := fun g => ∑ i : Fin r, g i • v i
      map_add' := fun g₁ g₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f g => by simp [Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective α := by
    let Cmod := N ⧸ LinearMap.range α
    have hC_smul : (⊤ : Submodule A Cmod) ≤ IX • ⊤ := by
      intro c _
      rcases Submodule.Quotient.mk_surjective _ c with ⟨x, rfl⟩
      let rep := bQr.repr (Submodule.mkQ XN x)
      let x₀ : N := α (fun i => PowerSeries.C (rep i))
      have hsub : x - x₀ ∈ XN := by
        apply (Submodule.Quotient.mk_eq_zero XN).mp
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        have hx₀ : Submodule.mkQ XN x₀ = ∑ i : Fin r, @SMul.smul D Q _ (rep i) (bQr i) := by
          change Submodule.mkQ XN (∑ i : Fin r, (PowerSeries.C (rep i) : A) • v i) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Submodule.mkQ_apply, hv i]; rfl
        exact (bQr.sum_repr _).symm.trans hx₀.symm
      rcases (hmem_XN _).mp hsub with ⟨y, hy⟩
      have hceq : (Submodule.Quotient.mk x : Cmod) =
          (PowerSeries.X : A) • (Submodule.Quotient.mk y : Cmod) := by
        change Submodule.mkQ (LinearMap.range α) x =
          (PowerSeries.X : A) • Submodule.mkQ (LinearMap.range α) y
        rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero (LinearMap.range α)]
        have h' : x - (PowerSeries.X : A) • y = x₀ := by
          calc x - (PowerSeries.X : A) • y = (x - x₀) + x₀ - (PowerSeries.X : A) • y := by abel
            _ = (PowerSeries.X : A) • y + x₀ - (PowerSeries.X : A) • y := by rw [hy]
            _ = x₀ := by abel
        rw [h']
        exact ⟨fun i => PowerSeries.C (rep i), rfl⟩
      rw [hceq]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    have htop_bot : (⊤ : Submodule A Cmod) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot IX (⊤ : Submodule A Cmod)
        (Module.Finite.fg_top (R := A) (M := Cmod)) hC_smul hX_jac
    intro x
    have hmem : (Submodule.Quotient.mk x : Cmod) ∈ (⊤ : Submodule A Cmod) := Submodule.mem_top
    rw [htop_bot] at hmem
    have h0 : (Submodule.Quotient.mk x : Cmod) = 0 := (Submodule.mem_bot A).mp hmem
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range α)).mp h0
  have hinj : Function.Injective α := by
    have : IsNoetherianRing A := PowerSeries.instIsNoetherianRing
    set K : Submodule A (Fin r → A) := LinearMap.ker α
    have hK_fg : K.FG := IsNoetherian.noetherian K
    have hK_le : K ≤ IX • K := by
      intro g hg
      have h0Q : Submodule.mkQ XN (α g) = 0 := by
        rw [LinearMap.mem_ker.mp hg, map_zero]
      have hsumQ : (∑ i : Fin r,
          @SMul.smul D Q _ (PowerSeries.constantCoeff (g i)) (bQr i)) = 0 := by
        rw [← h0Q]
        change _ = Submodule.mkQ XN (∑ i : Fin r, g i • v i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hgi : PowerSeries.X ∣ g i - PowerSeries.C (PowerSeries.constantCoeff (g i)) := by
          rw [PowerSeries.X_dvd_iff]; simp
        rcases hgi with ⟨hi, hhi⟩
        symm
        rw [← hv i]
        change Submodule.mkQ XN (g i • v i) =
          Submodule.mkQ XN ((PowerSeries.C (PowerSeries.constantCoeff (g i)) : A) • v i)
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          ← sub_smul, hhi, mul_smul]
        exact (hmem_XN _).mpr ⟨hi • v i, rfl⟩
      have hc0 : ∀ i : Fin r, PowerSeries.constantCoeff (g i) = 0 :=
        Fintype.linearIndependent_iff.mp bQr.linearIndependent _ hsumQ
      choose h hh using fun i : Fin r => (PowerSeries.X_dvd_iff.mpr (hc0 i))
      have hgX : g = (PowerSeries.X : A) • h := funext fun i => hh i
      have hhK : h ∈ K := by
        rw [LinearMap.mem_ker]
        apply hX_reg
        rw [← map_smul, ← hgX]
        exact LinearMap.mem_ker.mp hg
      rw [hgX]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hhK
    have hK_bot : K = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot IX K hK_fg hK_le hX_jac
    exact LinearMap.ker_eq_bot.mp hK_bot
  exact ⟨r, ⟨LinearEquiv.ofBijective α ⟨hinj, hsurj⟩⟩⟩

/-! ### Part 5: Decomposition of `R ⊗_{ℤ_p} W(k)` into Frobenius-permuted DVRs -/

lemma witt_p_adicComplete (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p] :
    IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) := by
  have : PerfectRing k p :=
    PerfectRing.ofSurjective k p (Finite.injective_iff_bijective.mp (frobenius_inj k p)).2
  infer_instance

lemma padicInt_ringHom_eq {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (hB : IsHausdorff (Ideal.span {(p : B)}) B) (f g : ℤ_[p] →+* B) : f = g := by
  ext z
  suffices f z - g z = 0 from sub_eq_zero.mp this
  refine hB.haus' (f z - g z) fun n => ?_
  rw [SModEq.sub_mem, sub_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (p : ℤ_[p]) ^ n ∣ z - (m : ℤ_[p]) :=
    ⟨PadicInt.appr z n, Ideal.mem_span_singleton.mp (PadicInt.appr_spec n z)⟩
  rcases hm with ⟨c, hc⟩
  have hmem : f z - g z ∈ (Ideal.span {(p : B)}) ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨f c - g c, ?_⟩
    have hz : z = (m : ℤ_[p]) + (p : ℤ_[p]) ^ n * c := eq_add_of_sub_eq' hc
    conv_lhs => rw [hz]
    simp [map_add, map_mul, map_pow, map_natCast, mul_sub]
  simpa [Ideal.smul_eq_mul] using hmem

lemma witt_frobenius_algHom (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p]
    [Algebra ℤ_[p] (WittVector p k)] :
    ∀ z : ℤ_[p], WittVector.frobenius (algebraMap ℤ_[p] (WittVector p k) z) =
      algebraMap ℤ_[p] (WittVector p k) z := by
  have hB := (witt_p_adicComplete p k).toIsHausdorff
  have heq := padicInt_ringHom_eq hB
    (WittVector.frobenius.comp (algebraMap ℤ_[p] (WittVector p k)))
    (algebraMap ℤ_[p] (WittVector p k))
  exact fun z => RingHom.congr_fun heq z

lemma dvr_of_local_complete_factor {D : Type*} [CommRing D] [Nontrivial D] [IsNoetherianRing D]
    (p : ℕ) [Fact p.Prime]
    (hcomp : IsAdicComplete (Ideal.span {(p : D)}) D)
    (hptf : ∀ x : D, (p : D) * x = 0 → x = 0)
    (ϖ : D) (hmax : (Ideal.span {ϖ}).IsMaximal)
    {e : ℕ} (he : 1 ≤ e) (hϖe : ∃ u : Dˣ, (p : D) = u * ϖ ^ e) :
    IsDomain D ∧ IsPrincipalIdealRing D ∧
      ∀ d : D, d ≠ 0 → ∃ (a : ℕ) (c : D), (p : D) ^ a = d * c := by
  rcases hϖe with ⟨up, hup⟩
  have hJe : (Ideal.span {ϖ}) ^ e ≤ Ideal.span {(p : D)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨↑up⁻¹, by
      rw [hup]
      calc ϖ ^ e = ((↑up : D) * ↑up⁻¹) * ϖ ^ e := by rw [up.mul_inv, one_mul]
        _ = ↑up * ϖ ^ e * ↑up⁻¹ := by ring⟩
  have hunit : ∀ x : D, x ∉ Ideal.span {ϖ} → IsUnit x := by
    intro x hx
    have hcop : Ideal.span {ϖ} ⊔ Ideal.span {x} = ⊤ := by
      by_contra hne
      exact hx ((hmax.eq_of_le hne le_sup_left) ▸
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
    rcases Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop) with ⟨a, ha, b, hb, hab⟩
    rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
    have h1 : x * c = 1 + (-a) := by linear_combination hab
    have hu : IsUnit (x * c) := h1 ▸ isUnit_one_add_of_mem hcomp e hJe ((Ideal.span {ϖ}).neg_mem ha)
    exact isUnit_of_mul_isUnit_left hu
  have : IsLocalRing D := IsLocalRing.of_nonunits_add fun a b ha hb hab => by
    have ha' : a ∈ Ideal.span {ϖ} := by by_contra h; exact ha (hunit a h)
    have hb' : b ∈ Ideal.span {ϖ} := by by_contra h; exact hb (hunit b h)
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ ((Ideal.span {ϖ}).add_mem ha' hb') hab)
  have hmax_eq : IsLocalRing.maximalIdeal D = Ideal.span {ϖ} :=
    (IsLocalRing.eq_maximalIdeal hmax).symm
  have hkrull : (⨅ n : ℕ, (Ideal.span {ϖ}) ^ n) = ⊥ := by
    rw [← hmax_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal D).ne_top
  have hfactor : ∀ x : D, x ≠ 0 → ∃ (n : ℕ) (u : Dˣ), x = ↑u * ϖ ^ n := by
    intro x hx
    have hnot : ∃ n : ℕ, x ∉ (Ideal.span {ϖ}) ^ n := by
      by_contra hall
      push Not at hall
      exact hx (Ideal.mem_bot.mp (hkrull ▸ Ideal.mem_iInf.mpr hall))
    classical
    let m := Nat.find hnot
    have hm_not : x ∉ (Ideal.span {ϖ}) ^ m := Nat.find_spec hnot
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, pow_zero, Ideal.one_eq_top] at hm_not
      exact hm_not Submodule.mem_top
    have hm_mem : x ∈ (Ideal.span {ϖ}) ^ (m - 1) :=
      not_not.mp (Nat.find_min hnot (by omega))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm_mem
    rcases hm_mem with ⟨v, hv⟩
    have hv_not : v ∉ Ideal.span {ϖ} := by
      intro hvm
      rcases Ideal.mem_span_singleton.mp hvm with ⟨w, rfl⟩
      apply hm_not
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      have hm1 : m = m - 1 + 1 := by omega
      calc x = ϖ ^ (m - 1) * (ϖ * w) := hv
        _ = (ϖ ^ (m - 1) * ϖ) * w := by ring
        _ = ϖ ^ (m - 1 + 1) * w := by rw [← pow_succ]
        _ = ϖ ^ m * w := by rw [← hm1]
    rcases hunit v hv_not with ⟨u, rfl⟩
    exact ⟨m - 1, u, by rw [hv, mul_comm]⟩
  have hp_pow_ne : ∀ k : ℕ, (p : D) ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ']; exact fun h => ih (hptf _ h)
  have hϖ_pow_ne : ∀ n : ℕ, ϖ ^ n ≠ 0 := by
    intro n h0
    apply hp_pow_ne n
    rw [hup, mul_pow, ← pow_mul, mul_comm e n, pow_mul, h0, zero_pow (by omega), mul_zero]
  have : NoZeroDivisors D := ⟨fun {x y} hxy => by
    by_contra hne
    push Not at hne
    rcases hfactor x hne.1 with ⟨a, u₁, rfl⟩
    rcases hfactor y hne.2 with ⟨b, u₂, rfl⟩
    have hmul : (↑(u₁ * u₂) : D) * ϖ ^ (a + b) = 0 := by
      rw [Units.val_mul, pow_add]; linear_combination hxy
    exact hϖ_pow_ne (a + b) ((u₁ * u₂).isUnit.mul_right_eq_zero.mp hmul)⟩
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  have hpid : IsPrincipalIdealRing D :=
    ⟨fun I => by
      classical
      by_cases hI : I = ⊥
      · exact ⟨0, by simp [hI]⟩
      · have hex : ∃ n : ℕ, ϖ ^ n ∈ I := by
          obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
          rcases hfactor x hx0 with ⟨n, u, rfl⟩
          exact ⟨n, by simpa [mul_assoc] using I.mul_mem_left (↑u⁻¹ : D) hxI⟩
        let n₀ := Nat.find hex
        refine ⟨ϖ ^ n₀, le_antisymm (fun x hxI => ?_)
          ((I.span_singleton_le_iff_mem).mpr (Nat.find_spec hex))⟩
        by_cases hx0 : x = 0
        · simp [hx0]
        · rcases hfactor x hx0 with ⟨n, u, rfl⟩
          have hmem : ϖ ^ n ∈ I := by simpa [mul_assoc] using I.mul_mem_left (↑u⁻¹ : D) hxI
          have hle : n₀ ≤ n := Nat.find_min' hex hmem
          rw [Ideal.mem_span_singleton]
          refine ⟨↑u * ϖ ^ (n - n₀), ?_⟩
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]⟩
  refine ⟨inferInstance, hpid, fun d hd => ?_⟩
  rcases hfactor d hd with ⟨a, u, rfl⟩
  refine ⟨a, ↑u⁻¹ * (↑up : D) ^ a * ϖ ^ (a * (e - 1)), ?_⟩
  rw [hup, mul_pow, ← pow_mul]
  have hexp : e * a = a + a * (e - 1) := by
    cases e with
    | zero => omega
    | succ e' => simp; ring
  rw [hexp, pow_add]
  have hu : (↑u : D) * ↑u⁻¹ = 1 := u.mul_inv
  calc (↑up : D) ^ a * (ϖ ^ a * ϖ ^ (a * (e - 1)))
      = ((↑u : D) * ↑u⁻¹) * ((↑up : D) ^ a * (ϖ ^ a * ϖ ^ (a * (e - 1)))) := by rw [hu, one_mul]
    _ = ↑u * ϖ ^ a * (↑u⁻¹ * ↑up ^ a * ϖ ^ (a * (e - 1))) := by ring

lemma dvr_quotient_of_idempotent (p : ℕ) [Fact p.Prime]
    {B A : Type} [CommRing B] [IsNoetherianRing B] [CommRing A]
    (hB_comp : IsAdicComplete (Ideal.span {(p : B)}) B)
    (hB_ptf : ∀ x : B, (p : B) * x = 0 → x = 0)
    (qB : B →+* A) (hqB_surj : Function.Surjective qB)
    (ϖB : B) (hker_qB : RingHom.ker qB = Ideal.span {ϖB})
    {e : ℕ} (he : 1 ≤ e) (uB : Bˣ) (huB : (p : B) = ↑uB * ϖB ^ e)
    (εi : B) (eAi : A) (hε_id : εi ^ 2 = εi) (hε_q : qB εi = eAi)
    (heA_max : (Ideal.span {1 - eAi}).IsMaximal) :
    let Di := B ⧸ Ideal.span {1 - εi}
    Nontrivial Di ∧ IsDomain Di ∧ IsPrincipalIdealRing Di ∧
      (∀ d : Di, d ≠ 0 → ∃ (a : ℕ) (c : Di), (p : Di) ^ a = d * c) := by
  let Di := B ⧸ Ideal.span {1 - εi}
  let πi : B →+* Di := Ideal.Quotient.mk _
  have hπi_surj : Function.Surjective πi := Ideal.Quotient.mk_surjective
  have hεi_one : πi εi = 1 := by
    have : πi (1 - εi) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one] at this
    exact (sub_eq_zero.mp this).symm
  have hker_πi : ∀ b : B, πi b = 0 ↔ εi * b = 0 := by
    intro b
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨b, by linear_combination h⟩⟩
    rw [hc]
    calc εi * ((1 - εi) * c) = (εi - εi ^ 2) * c := by ring
      _ = 0 := by rw [hε_id, sub_self, zero_mul]
  have hmaxDi : (Ideal.span {πi ϖB}).IsMaximal := by
    let Ai := A ⧸ Ideal.span {1 - eAi}
    let _ : Field Ai := @Ideal.Quotient.field _ _ _ heA_max
    let fB : B →+* Ai := (Ideal.Quotient.mk _).comp qB
    have hfB_kill : Ideal.span {1 - εi} ≤ RingHom.ker fB := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [fB, hε_q, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    let fD : Di →+* Ai := Ideal.Quotient.lift _ fB hfB_kill
    have hfD_surj : Function.Surjective fD := fun y => by
      rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
      rcases hqB_surj a with ⟨b, rfl⟩
      exact ⟨πi b, rfl⟩
    have hfD_ker : RingHom.ker fD = Ideal.span {πi ϖB} := by
      ext d
      rcases hπi_surj d with ⟨b, rfl⟩
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {1 - eAi}) (qB b) = 0 ↔ πi b ∈ Ideal.span {πi ϖB}
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨d', hd'⟩ => ?_⟩
      · rcases hqB_surj c with ⟨cb, rfl⟩
        have hmem : b - (1 - εi) * cb ∈ Ideal.span {ϖB} := by
          rw [← hker_qB, RingHom.mem_ker, map_sub, map_mul, map_sub, map_one, hε_q, hc, sub_self]
        rcases Ideal.mem_span_singleton.mp hmem with ⟨t, ht⟩
        refine ⟨πi t, ?_⟩
        have h1 : πi (b - (1 - εi) * cb) = πi (ϖB * t) := congrArg πi ht
        simpa [hεi_one, map_mul] using h1
      · rcases hπi_surj d' with ⟨t, rfl⟩
        have hmem : qB (εi * (b - ϖB * t)) = 0 := by
          rw [(hker_πi (b - ϖB * t)).mp (by rw [map_sub, map_mul, hd', sub_self]), map_zero]
        have hqϖ : qB ϖB = 0 := by
          rw [← RingHom.mem_ker, hker_qB]; exact Ideal.mem_span_singleton_self _
        rw [map_mul, map_sub, map_mul, hqϖ, zero_mul, sub_zero, hε_q] at hmem
        exact ⟨qB b, by linear_combination hmem⟩
    have hbot : (⊥ : Ideal Ai).IsMaximal := Ideal.bot_isMaximal
    rw [← hfD_ker]
    exact Ideal.comap_isMaximal_of_surjective fD hfD_surj (K := ⊥)
  have : Nontrivial Di := Ideal.Quotient.nontrivial_iff.mpr fun htop => by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    rcases htop with ⟨c, hc⟩
    have h0 : εi = 0 := by
      calc εi = εi * 1 := (mul_one _).symm
        _ = εi * ((1 - εi) * c) := by rw [← hc]
        _ = (εi - εi ^ 2) * c := by ring
        _ = 0 := by rw [hε_id, sub_self, zero_mul]
    have : eAi = 0 := by rw [← hε_q, h0, map_zero]
    exact heA_max.ne_top (by simp [this])
  have hDi_comp : IsAdicComplete (Ideal.span {(p : Di)}) Di := by
    have hprecDi : IsPrecomplete (Ideal.span {(p : Di)}) Di := ⟨fun f hf => by
      choose g hg using fun n => hπi_surj (f n)
      let g' : ℕ → B := fun n => εi * g n
      have hcauchy : ∀ {m n : ℕ}, m ≤ n →
          g' m ≡ g' n [SMOD ((Ideal.span {(p : B)}) ^ m • (⊤ : Submodule B B))] := by
        intro m n hmn
        rw [SModEq.sub_mem]
        have hsub : f m - f n ∈ (Ideal.span {(p : Di)}) ^ m := by
          have := SModEq.sub_mem.mp (hf hmn); simpa [Ideal.smul_eq_mul] using this
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsub
        rcases hsub with ⟨c, hc⟩
        rcases hπi_surj c with ⟨cb, rfl⟩
        have h0 : εi * (g m - g n - (p : B) ^ m * cb) = 0 :=
          (hker_πi _).mp (by simp [map_sub, map_mul, map_pow, hg, hc])
        have hmem : g' m - g' n ∈ (Ideal.span {(p : B)}) ^ m := by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨εi * cb, by dsimp [g']; linear_combination h0⟩
        simpa [Ideal.smul_eq_mul] using hmem
      rcases hB_comp.toIsPrecomplete.prec (f := g') hcauchy with ⟨L, hL⟩
      refine ⟨πi L, fun n => ?_⟩
      rw [SModEq.sub_mem]
      have hsub : g' n - L ∈ (Ideal.span {(p : B)}) ^ n := by
        have := SModEq.sub_mem.mp (hL n); simpa [Ideal.smul_eq_mul] using this
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsub
      rcases hsub with ⟨cb, hcb⟩
      have hmem : f n - πi L ∈ (Ideal.span {(p : Di)}) ^ n := by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨πi cb, ?_⟩
        have := congrArg πi hcb
        simpa [g', map_sub, map_mul, map_pow, hεi_one, hg] using this
      simpa [Ideal.smul_eq_mul] using hmem⟩
    have hhausDi : IsHausdorff (Ideal.span {(p : Di)}) Di := ⟨fun d hd => by
      rcases hπi_surj d with ⟨b, rfl⟩
      apply (hker_πi b).mpr
      refine hB_comp.toIsHausdorff.haus' (εi * b) fun n => ?_
      rw [SModEq.sub_mem, sub_zero]
      have hdn : πi b ∈ (Ideal.span {(p : Di)}) ^ n := by
        have := SModEq.sub_mem.mp (hd n); simpa [Ideal.smul_eq_mul] using this
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdn
      rcases hdn with ⟨c, hc⟩
      rcases hπi_surj c with ⟨cb, rfl⟩
      have h0 : εi * (b - (p : B) ^ n * cb) = 0 :=
        (hker_πi _).mp (by simp [map_sub, map_mul, map_pow, hc])
      have hmem : εi * b ∈ (Ideal.span {(p : B)}) ^ n := by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨εi * cb, by linear_combination h0⟩
      simpa [Ideal.smul_eq_mul] using hmem⟩
    exact {}
  have hDi_ptf : ∀ d : Di, (p : Di) * d = 0 → d = 0 := by
    intro d hd
    rcases hπi_surj d with ⟨b, rfl⟩
    have h0 : (p : B) * (εi * b) = 0 := by
      have := (hker_πi ((p : B) * b)).mp (by simpa using hd)
      linear_combination this
    exact (hker_πi b).mpr (hB_ptf _ h0)
  have hDi_ϖe : ∃ uD : Diˣ, (p : Di) = ↑uD * (πi ϖB) ^ e :=
    ⟨Units.map πi.toMonoidHom uB, by
      have := congrArg πi huB
      simpa [map_mul, map_pow] using this⟩
  rcases dvr_of_local_complete_factor (D := Di) p hDi_comp hDi_ptf (πi ϖB) hmaxDi he hDi_ϖe
    with ⟨hdom, hpid, hpdvd⟩
  exact ⟨inferInstance, hdom, hpid, hpdvd⟩

lemma coeff_ring_decomp (p : ℕ) [Fact p.Prime]
    (R : Type) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R] [IsDiscreteValuationRing R]
    (hfinR : Finite (IsLocalRing.ResidueField R))
    (hcharR : CharP (IsLocalRing.ResidueField R) p)
    (k : Type) [Field k] [Finite k] [CharP k p] [Algebra ℤ_[p] (WittVector p k)] :
    let W := WittVector p k
    let B := R ⊗[ℤ_[p]] W
    let frobW : W →ₐ[ℤ_[p]] W :=
      { WittVector.frobenius with commutes' := witt_frobenius_algHom p k }
    let τ : B →ₐ[ℤ_[p]] B := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] R) frobW
    ∃ (m : ℕ) (_ : 0 < m) (ε : Fin m → B) (σ : Equiv.Perm (Fin m)),
      (∀ i, ε i ^ 2 = ε i) ∧
      (∀ i j, i ≠ j → ε i * ε j = 0) ∧
      (∑ i, ε i = 1) ∧
      (∀ i, τ (ε i) = ε (σ i)) ∧
      (∀ i j : Fin m, ∃ n : ℕ, (σ^[n]) i = j) ∧
      (∀ i : Fin m,
        let Di := B ⧸ Ideal.span {1 - ε i}
        Nontrivial Di ∧ IsDomain Di ∧ IsPrincipalIdealRing Di ∧
          (∀ d : Di, d ≠ 0 → ∃ (a : ℕ) (c : Di), (p : Di) ^ a = d * c)) := by
  let W := WittVector p k
  let B := R ⊗[ℤ_[p]] W
  let frobW : W →ₐ[ℤ_[p]] W :=
    { WittVector.frobenius with commutes' := witt_frobenius_algHom p k }
  let τ : B →ₐ[ℤ_[p]] B := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] R) frobW
  let kF := IsLocalRing.ResidueField R
  have : Finite kF := hfinR
  have : CharP kF p := hcharR
  -- Uniformizer `ϖ` of `R` and `(p : R) = up * ϖ ^ e` with `e ≥ 1`
  rcases IsDiscreteValuationRing.exists_irreducible R with ⟨ϖ, hϖ⟩
  have hmaxR : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hp_neR : (p : R) ≠ 0 := by
    intro h0
    have hsm : (p : ℤ_[p]) • (1 : R) = 0 := by
      rw [Algebra.smul_def, mul_one, map_natCast]; exact h0
    have hp0 : (p : ℤ_[p]) = 0 := (smul_eq_zero.mp hsm).resolve_right one_ne_zero
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp0
  rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp_neR hϖ with ⟨e, up, hup⟩
  have he : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, mul_one] at hup
    have hp_res : (p : kF) = 0 := CharP.cast_eq_zero kF p
    have : IsUnit (p : kF) := (hup ▸ up.isUnit).map (IsLocalRing.residue R)
    rw [hp_res] at this
    exact not_isUnit_zero this
  -- `B` is finite free over `W`, hence `p`-adically complete, Noetherian, and `p`-torsion-free
  let _ : Algebra W B := Algebra.TensorProduct.rightAlgebra
  let bR := Module.Free.chooseBasis ℤ_[p] R
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ_[p] R) :=
    Module.Free.ChooseBasisIndex.fintype ℤ_[p] R
  let commWB : W ⊗[ℤ_[p]] R ≃ₗ[W] B :=
    { toFun := fun z => TensorProduct.comm ℤ_[p] W R z
      invFun := fun z => (TensorProduct.comm ℤ_[p] W R).symm z
      left_inv := (TensorProduct.comm ℤ_[p] W R).left_inv
      right_inv := (TensorProduct.comm ℤ_[p] W R).right_inv
      map_add' := fun x y => map_add (TensorProduct.comm ℤ_[p] W R) x y
      map_smul' := fun w z => by
        dsimp
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul w' r =>
            change r ⊗ₜ[ℤ_[p]] (w * w') = ((1 : R) ⊗ₜ[ℤ_[p]] w) * (r ⊗ₜ[ℤ_[p]] w')
            simp
        | add _ _ ih1 ih2 => rw [smul_add, map_add, map_add, smul_add, ih1, ih2] }
  let bBW : Module.Basis (Module.Free.ChooseBasisIndex ℤ_[p] R) W B :=
    (bR.baseChange W).map commWB
  have hbBW_apply : ∀ s, bBW s = bR s ⊗ₜ[ℤ_[p]] (1 : W) := fun s => by
    simp [bBW, commWB]
  have : Module.Finite W B := Module.Finite.of_basis bBW
  have : Module.Free W B := Module.Free.of_basis bBW
  have hB_comp : IsAdicComplete (Ideal.span {(p : B)}) B := by
    have := isAdicComplete_of_finite_free (A := W) (B := B) (p : W) (witt_p_adicComplete p k)
    rwa [map_natCast] at this
  have : IsNoetherianRing W := inferInstance
  have : IsNoetherian W (⊤ : Submodule W B) := isNoetherian_of_fg_of_noetherian ⊤ Module.Finite.fg_top
  have : IsNoetherian W B := isNoetherian_of_linearEquiv (LinearEquiv.ofTop (⊤ : Submodule W B) rfl)
  have : IsNoetherianRing B := ⟨fun I => by
    let IW : Submodule W B := I.restrictScalars W
    rcases IsNoetherian.noetherian IW with ⟨S, hS⟩
    refine ⟨S, le_antisymm ?_ (fun x hx => ?_)⟩
    · rw [Submodule.span_le]
      intro s hs
      have : s ∈ IW := hS ▸ Submodule.subset_span hs
      exact this
    · have hxW : x ∈ Submodule.span W (↑S : Set B) := hS ▸ hx
      exact Submodule.span_induction (fun _ hy => Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ => Submodule.add_mem _)
        (fun w _ _ hy => by
          rw [Algebra.smul_def]; exact Submodule.smul_mem _ (algebraMap W B w) hy) hxW⟩
  have hpW_ne : (p : W) ≠ 0 := WittVector.p_nonzero p k
  have hB_ptf : ∀ x : B, (p : B) * x = 0 → x = 0 := by
    intro x hx
    apply bBW.repr.injective
    refine Finsupp.ext fun s => ?_
    simp only [map_zero, Finsupp.zero_apply]
    have hsm : (p : W) • x = 0 := by
      rw [Algebra.smul_def, map_natCast]; exact hx
    have := congrArg (fun z => bBW.repr z s) hsm
    simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hpW_ne
  -- Quotient map `qB : B →+* kF ⊗[ZMod p] k` with kernel `J = span {ϖ ⊗ₜ 1}`
  let _ : Algebra (ZMod p) kF := ZMod.algebra kF p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let A := kF ⊗[ZMod p] k
  have : CharP A p := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) A)) p
  let resR : R →+* A :=
    (Algebra.TensorProduct.includeLeftRingHom : kF →+* A).comp (IsLocalRing.residue R)
  let resW : W →+* A :=
    (Algebra.TensorProduct.includeRight.toRingHom : k →+* A).comp (WittVector.constantCoeff)
  have hres_comm : ∀ z : ℤ_[p], resR (algebraMap ℤ_[p] R z) = resW (algebraMap ℤ_[p] W z) := by
    intro z
    obtain ⟨m, c, rfl⟩ : ∃ (m : ℕ) (c : ℤ_[p]), z = (m : ℤ_[p]) + (p : ℤ_[p]) ^ 1 * c := by
      rcases Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 z) with ⟨c, hc⟩
      exact ⟨PadicInt.appr z 1, c, eq_add_of_sub_eq' hc⟩
    have _ : (p : A) = 0 := CharP.cast_eq_zero A p
    simp [pow_one, map_add, map_mul]
  let _ : Algebra ℤ_[p] A := RingHom.toAlgebra (resW.comp (algebraMap ℤ_[p] W))
  have hsmulA : ∀ (z : ℤ_[p]) (a : A), z • a = resW (algebraMap ℤ_[p] W z) * a := by
    intro z a
    rcases Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 z) with ⟨c, hc⟩
    rw [pow_one] at hc
    have hz : z = (PadicInt.appr z 1 : ℤ_[p]) + (p : ℤ_[p]) * c := eq_add_of_sub_eq' hc
    have hpA : (p : A) = 0 := CharP.cast_eq_zero A p
    rw [hz, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, map_add, map_add, map_mul, map_mul,
      map_natCast, map_natCast, map_natCast, map_natCast, hpA,
      zero_mul, zero_mul, add_zero, add_zero]
  let qB_bilin : R →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] A :=
    { toFun := fun r =>
        { toFun := fun w => resR r * resW w
          map_add' := fun _ _ => by rw [map_add, mul_add]
          map_smul' := fun z w => by
            dsimp
            rw [Algebra.smul_def z w, map_mul, hsmulA]
            exact mul_left_comm (resR r) (resW (algebraMap ℤ_[p] W z)) (resW w) }
      map_add' := fun _ _ => LinearMap.ext fun _ => by dsimp; rw [map_add, add_mul]
      map_smul' := fun z r => LinearMap.ext fun w => by
        dsimp
        rw [Algebra.smul_def z r, map_mul, hres_comm z, hsmulA]
        exact mul_assoc (resW (algebraMap ℤ_[p] W z)) (resR r) (resW w) }
  let qB : B →+* A :=
    { toFun := fun b => TensorProduct.lift qB_bilin b
      map_zero' := map_zero _
      map_add' := map_add _
      map_one' := by
        change resR 1 * resW 1 = 1
        rw [map_one, map_one, one_mul]
      map_mul' := fun x y => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul r₁ w₁ =>
            induction y using TensorProduct.induction_on with
            | zero => simp
            | tmul r₂ w₂ =>
                rw [Algebra.TensorProduct.tmul_mul_tmul]
                change resR (r₁ * r₂) * resW (w₁ * w₂) =
                  (resR r₁ * resW w₁) * (resR r₂ * resW w₂)
                rw [map_mul, map_mul]; ring
            | add _ _ ih1 ih2 => rw [mul_add, map_add, map_add, mul_add, ih1, ih2]
        | add _ _ ih1 ih2 => rw [add_mul, map_add, map_add, add_mul, ih1, ih2] }
  have hqB_tmul : ∀ (r : R) (w : W),
      qB (r ⊗ₜ[ℤ_[p]] w) = IsLocalRing.residue R r ⊗ₜ[ZMod p] WittVector.constantCoeff w := by
    intro r w
    change resR r * resW w = _
    dsimp [resR, resW]
    rw [Algebra.TensorProduct.includeLeftRingHom_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hqB_surj : Function.Surjective qB := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero qB⟩
    | tmul x y =>
        rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
        refine ⟨r ⊗ₜ[ℤ_[p]] WittVector.teichmuller p y, ?_⟩
        rw [hqB_tmul]
        exact congrArg (IsLocalRing.residue R r ⊗ₜ[ZMod p] ·)
          (WittVector.teichmuller_coeff_zero p y)
    | add z₁ z₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨b₁, rfl⟩
        rcases ih₂ with ⟨b₂, rfl⟩
        exact ⟨b₁ + b₂, map_add qB b₁ b₂⟩
  let ϖB : B := ϖ ⊗ₜ[ℤ_[p]] 1
  let J : Ideal B := Ideal.span {ϖB}
  have hupB : ∃ uB : Bˣ, (p : B) = ↑uB * ϖB ^ e := by
    let uB : Bˣ := Units.map (Algebra.TensorProduct.includeLeftRingHom : R →+* B).toMonoidHom up
    refine ⟨uB, ?_⟩
    change algebraMap R B (p : R) = algebraMap R B (↑up) * (algebraMap R B ϖ) ^ e
    rw [← map_pow, ← map_mul, hup]
  rcases hupB with ⟨uB, huB⟩
  have hIJ : Ideal.span {(p : B)} ≤ J := by
    rw [Ideal.span_singleton_le_iff_mem, huB, Ideal.mem_span_singleton]
    exact ⟨↑uB * ϖB ^ (e - 1), by
      cases e with
      | zero => omega
      | succ e' => simp [pow_succ]; ring⟩
  have hJe : J ^ e ≤ Ideal.span {(p : B)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨↑uB⁻¹, by
      rw [huB]
      calc ϖB ^ e = ((↑uB : B) * ↑uB⁻¹) * ϖB ^ e := by rw [uB.mul_inv, one_mul]
        _ = ↑uB * ϖB ^ e * ↑uB⁻¹ := by ring⟩
  have hker_qB : RingHom.ker qB = J := by
    refine le_antisymm (fun b hb => ?_) ?_
    · have hkerW : ∀ w : W, WittVector.constantCoeff w = 0 → ∃ w' : W, w = (p : W) * w' := by
        intro w hw
        have hmem : w ∈ Ideal.span {(p : W)} := by
          rw [← WittVector.ker_constantCoeff]; exact hw
        exact Ideal.mem_span_singleton.mp hmem
      have hcc_teich : ∀ x : k, WittVector.constantCoeff (WittVector.teichmuller p x) = x :=
        fun x => WittVector.teichmuller_coeff_zero p x
      let bK := Module.Basis.ofVectorSpace (ZMod p) k
      let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) k) := Fintype.ofFinite _
      have hdecompW : ∀ w : W, ∃ (c : _ → ZMod p) (w' : W),
          w = (∑ t, (c t).val • (WittVector.teichmuller p (bK t))) + (p : W) * w' := by
        intro w
        let rep := bK.repr (WittVector.constantCoeff w)
        refine ⟨fun t => rep t, ?_⟩
        rcases hkerW (w - ∑ t, (rep t).val • WittVector.teichmuller p (bK t)) (by
          simp only [map_sub, map_sum, map_nsmul, hcc_teich]
          have hsum_eq : (∑ t, (rep t).val • bK t) = ∑ t, rep t • bK t :=
            Finset.sum_congr rfl fun t _ => by
              rw [← Nat.cast_smul_eq_nsmul k, Algebra.smul_def, Algebra.smul_def]
              congr 1
              conv_rhs => rw [← ZMod.natCast_zmod_val (rep t)]
              exact (map_natCast (algebraMap (ZMod p) k) (rep t).val).symm
          rw [hsum_eq, bK.sum_repr, sub_self]) with ⟨w', hw'⟩
        exact ⟨w', eq_add_of_sub_eq' hw'⟩
      have hsumB : ∃ (r : _ → R) (b' : B),
          b = (∑ t, r t ⊗ₜ[ℤ_[p]] WittVector.teichmuller p (bK t)) + (p : B) * b' := by
        have hb_eq : b = ∑ s, bR s ⊗ₜ[ℤ_[p]] bBW.repr b s := by
          conv_lhs => rw [← bBW.sum_repr b]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hbBW_apply, Algebra.smul_def]
          change ((1 : R) ⊗ₜ[ℤ_[p]] bBW.repr b s) * (bR s ⊗ₜ[ℤ_[p]] 1) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        choose c w' hcw using fun s => hdecompW (bBW.repr b s)
        refine ⟨fun t => ∑ s, (c s t).val • bR s, ∑ s, bR s ⊗ₜ[ℤ_[p]] w' s, ?_⟩
        rw [hb_eq]
        have h1 : (∑ s, bR s ⊗ₜ[ℤ_[p]] bBW.repr b s) =
            (∑ s, ∑ t, ((c s t).val • bR s) ⊗ₜ[ℤ_[p]] WittVector.teichmuller p (bK t)) +
              ∑ s, bR s ⊗ₜ[ℤ_[p]] ((p : W) * w' s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hcw s, TensorProduct.tmul_add, TensorProduct.tmul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [h1, Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [TensorProduct.sum_tmul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hpB : (p : B) = (1 : R) ⊗ₜ[ℤ_[p]] (p : W) := by
            rw [← map_natCast (Algebra.TensorProduct.includeRight.toRingHom : W →+* B) p]
            rfl
          rw [hpB, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rcases hsumB with ⟨r, b', hb_eq⟩
      have hq0 : (∑ t, IsLocalRing.residue R (r t) ⊗ₜ[ZMod p] bK t : A) = 0 := by
        have h1 : qB b = 0 := hb
        have hpA : qB (p : B) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero A p
        rw [hb_eq, map_add, map_mul, hpA, zero_mul, add_zero, map_sum] at h1
        simpa [hqB_tmul, hcc_teich] using h1
      have hr_mem : ∀ t, r t ∈ Ideal.span {ϖ} := by
        intro t
        have hlin := congrArg (fun z => TensorProduct.rid (ZMod p) kF
          (TensorProduct.map LinearMap.id (bK.coord t) z)) hq0
        simp only [map_sum, map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
          bK.coord_apply, bK.repr_self, TensorProduct.rid_tmul] at hlin
        rw [Finset.sum_eq_single t
          (fun x _ hne => by rw [Finsupp.single_eq_of_ne (Ne.symm hne), zero_smul])
          (fun h => (h (Finset.mem_univ t)).elim),
          Finsupp.single_eq_same, one_smul] at hlin
        have hmem_max : r t ∈ IsLocalRing.maximalIdeal R :=
          Ideal.Quotient.eq_zero_iff_mem.mp hlin
        rwa [hmaxR] at hmem_max
      rw [hb_eq]
      refine J.add_mem (J.sum_mem fun t _ => ?_)
        (hIJ (Ideal.mem_span_singleton.mpr ⟨b', rfl⟩))
      rcases Ideal.mem_span_singleton.mp (hr_mem t) with ⟨rt, hrt⟩
      rw [hrt]
      refine Ideal.mem_span_singleton.mpr ⟨rt ⊗ₜ[ℤ_[p]] WittVector.teichmuller p (bK t), ?_⟩
      change (ϖ * rt) ⊗ₜ[ℤ_[p]] WittVector.teichmuller p (bK t) =
        (ϖ ⊗ₜ[ℤ_[p]] (1 : W)) * (rt ⊗ₜ[ℤ_[p]] WittVector.teichmuller p (bK t))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hqB_tmul]
      have h0 : IsLocalRing.residue R ϖ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hmaxR]; exact Ideal.mem_span_singleton_self ϖ)
      simp [h0]
  -- Decompose `A = kF ⊗[ZMod p] k` and lift idempotents to `B`
  let frobK : k →ₐ[ZMod p] k :=
    { frobenius k p with
      commutes' := fun z => by
        change (algebraMap (ZMod p) k z) ^ p = algebraMap (ZMod p) k z
        rw [← map_pow, ZMod.pow_card] }
  let τA : A →ₐ[ZMod p] A := Algebra.TensorProduct.map (AlgHom.id (ZMod p) kF) frobK
  have hcc_frob : ∀ w : W, WittVector.constantCoeff (WittVector.frobenius w) =
      (WittVector.constantCoeff w) ^ p := fun w => WittVector.coeff_frobenius_charP (p := p) w 0
  have hqB_τ : ∀ b : B, qB (τ b) = τA (qB b) := fun b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
        change qB (r ⊗ₜ[ℤ_[p]] WittVector.frobenius w) = _
        rw [hqB_tmul, hqB_tmul, hcc_frob]
        rfl
    | add b₁ b₂ ih₁ ih₂ => simp [ih₁, ih₂]
  rcases tensor_finite_fields_idempotents p kF k with
    ⟨m, hm, eA, σ, heA_id, heA_or, heA_sum, heA_max, heA_τ, hσ_trans⟩
  have hlift : ∀ i : Fin m, ∃ εi : B, εi ^ 2 = εi ∧ qB εi = eA i := by
    intro i
    rcases hqB_surj (eA i) with ⟨a, ha⟩
    have haJ : a ^ 2 - a ∈ J := by
      rw [← hker_qB, RingHom.mem_ker, map_sub, map_pow, ha, heA_id i, sub_self]
    rcases exists_idempotent_lift hB_comp hIJ e hJe a haJ with ⟨εi, hε_id, hε_mod⟩
    refine ⟨εi, hε_id, ?_⟩
    have : qB (εi - a) = 0 := by rw [← RingHom.mem_ker, hker_qB]; exact hε_mod
    rw [map_sub, ha] at this
    exact sub_eq_zero.mp this
  choose ε hε_id hε_q using hlift
  have huniq := fun {x y : B} (hx : x ^ 2 = x) (hy : y ^ 2 = y) (hq : qB x = qB y) =>
    idempotent_eq_of_sub_mem hB_comp e hJe hx hy
      (by rw [← hker_qB, RingHom.mem_ker, map_sub, hq, sub_self])
  have hε_or : ∀ i j, i ≠ j → ε i * ε j = 0 := fun i j hij =>
    huniq (by rw [mul_pow, hε_id, hε_id]) (by simp)
      (by rw [map_mul, map_zero, hε_q, hε_q, heA_or i j hij])
  have hε_sum : (∑ i, ε i) = 1 :=
    huniq
      (by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hne => hε_or i j hne.symm) (by simp), ← sq, hε_id i])
      (one_pow 2)
      (by rw [map_sum, map_one]; simp_rw [hε_q]; exact heA_sum)
  have hε_τ : ∀ i, τ (ε i) = ε (σ i) := fun i =>
    huniq (by rw [← map_pow, hε_id]) (hε_id _) (by rw [hqB_τ, hε_q, hε_q, heA_τ])
  exact ⟨m, hm, ε, σ, hε_id, hε_or, hε_sum, hε_τ, hσ_trans, fun i =>
    dvr_quotient_of_idempotent p hB_comp hB_ptf qB hqB_surj ϖB hker_qB he uB huB
      (ε i) (eA i) (hε_id i) (hε_q i) (heA_max i)⟩

/-! ### Part 6: Main Breuil–Kisin freeness theorem -/

lemma free_of_bk_decomp (p : ℕ) [Fact p.Prime]
    {W B : Type} [CommRing W] [IsDomain W] (hpW_ne : (p : W) ≠ 0) [CommRing B] (iWB : W →+* B)
    (m : ℕ) (hm : 0 < m) (ε : Fin m → B) (σ : Equiv.Perm (Fin m))
    (hε_id : ∀ i, ε i ^ 2 = ε i)
    (hε_or : ∀ i j, i ≠ j → ε i * ε j = 0)
    (hε_sum : (∑ i, ε i) = 1)
    (hσ_trans : ∀ i j : Fin m, ∃ n : ℕ, (σ^[n]) i = j)
    (hDprops : ∀ i : Fin m,
      let Di := B ⧸ Ideal.span {1 - ε i}
      Nontrivial Di ∧ IsDomain Di ∧ IsPrincipalIdealRing Di ∧
        (∀ d : Di, d ≠ 0 → ∃ (a : ℕ) (c : Di), (p : Di) ^ a = d * c))
    {M : Type} [AddCommGroup M] [Module (PowerSeries B) M]
    (hMfin : let _ : Module (PowerSeries W) M := Module.compHom M (PowerSeries.map iWB)
      Module.Finite (PowerSeries W) M)
    (hMfree : let _ : Module (PowerSeries W) M := Module.compHom M (PowerSeries.map iWB)
      Module.Free (PowerSeries W) M)
    (φSR_fun : PowerSeries B → PowerSeries B)
    (hφSR_ε : ∀ i, φSR_fun (PowerSeries.C (ε i)) = PowerSeries.C (ε (σ i)))
    (φM : M →+ M)
    (hφM_SR : ∀ (f : PowerSeries B) (x : M), φM (f • x) = φSR_fun f • φM x)
    (ES : PowerSeries W) (degE : ℕ) (hES_coeff : PowerSeries.coeff degE ES = 1)
    (hE : let _ : Module (PowerSeries W) M := Module.compHom M (PowerSeries.map iWB)
      ∀ x : M, ES • x ∈ Submodule.span (PowerSeries W) (Set.range φM)) :
    Module.Free (PowerSeries B) M := by
  let S := PowerSeries W
  let SR := PowerSeries B
  let algS : S →+* SR := PowerSeries.map iWB
  let _ : Module S M := Module.compHom M algS
  have : Module.Finite S M := hMfin
  have : Module.Free S M := hMfree
  let D : Fin m → Type := fun i => B ⧸ Ideal.span {1 - ε i}
  let πD : ∀ i, B →+* D i := fun i => Ideal.Quotient.mk _
  let A : Fin m → Type := fun i => PowerSeries (D i)
  let πA : ∀ i, SR →+* A i := fun i => PowerSeries.map (πD i)
  have hπD_ε : ∀ i j, πD i (ε j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have h0 : πD i (1 - ε i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [RingHom.map_sub, RingHom.map_one] at h0
      exact (sub_eq_zero.mp h0).symm
    · rw [if_neg hij]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ⟨ε j, by linear_combination hε_or i j hij⟩
  let E_id : Fin m → SR := fun i => PowerSeries.C (ε i)
  have hEid_id : ∀ i, E_id i * E_id i = E_id i := fun i => by
    change PowerSeries.C (ε i) * PowerSeries.C (ε i) = PowerSeries.C (ε i)
    rw [← map_mul, ← sq, hε_id]
  have hEid_or : ∀ i j, i ≠ j → E_id i * E_id j = 0 := fun i j hij => by
    change PowerSeries.C (ε i) * PowerSeries.C (ε j) = 0
    rw [← map_mul, hε_or i j hij, map_zero]
  have hEid_sum : (∑ i, E_id i) = 1 := by
    change (∑ i, PowerSeries.C (ε i)) = 1
    rw [← map_sum, hε_sum, map_one]
  have hEid_φ : ∀ i, φSR_fun (E_id i) = E_id (σ i) := hφSR_ε
  let liftD : ∀ i, D i → B := fun i d => ε i * Function.surjInv Ideal.Quotient.mk_surjective d
  have hπD_lift : ∀ i d, πD i (liftD i d) = d := fun i d => by
    change πD i (ε i * Function.surjInv Ideal.Quotient.mk_surjective d) = d
    rw [map_mul, hπD_ε i i, if_pos rfl, one_mul]
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective d
  have hε_lift : ∀ i b, ε i * (liftD i (πD i b) - b) = 0 := fun i b => by
    have : liftD i (πD i b) - b ∈ Ideal.span {1 - ε i} :=
      Ideal.Quotient.eq.mp (hπD_lift i (πD i b))
    rcases Ideal.mem_span_singleton.mp this with ⟨c, hc⟩
    rw [hc]
    calc ε i * ((1 - ε i) * c) = (ε i - ε i ^ 2) * c := by ring
      _ = 0 := by rw [hε_id, sub_self, zero_mul]
  let liftA : ∀ i, A i → SR := fun i g =>
    PowerSeries.mk fun n => liftD i (PowerSeries.coeff n g)
  have hπA_lift : ∀ i g, πA i (liftA i g) = g := fun i g => by
    ext n
    dsimp only [πA, liftA]
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hπD_lift i _
  have hπA_lift_ne : ∀ i j g, i ≠ j → πA i (liftA j g) = 0 := fun i j g hij => by
    ext n
    dsimp only [πA, liftA, liftD]
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_zero, map_mul, hπD_ε i j,
      if_neg hij, zero_mul]
  have hEid_lift_eq : ∀ i (f : SR), E_id i * liftA i (πA i f) = E_id i * f := by
    intro i f
    ext n
    dsimp only [E_id, liftA, πA]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_map]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hε_lift i (PowerSeries.coeff n f))
  have hEid_mul_lift : ∀ i g, E_id i * liftA i g = liftA i g := by
    intro i g
    ext n
    dsimp only [E_id, liftA, liftD]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← mul_assoc, ← sq, hε_id]
  let Mi : Fin m → Type := fun i => {x : M // E_id i • x = x}
  let instAG : ∀ i, AddCommGroup (Mi i) := fun i =>
    { add := fun x y => ⟨x.1 + y.1, by rw [smul_add, x.2, y.2]⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero := ⟨0, smul_zero _⟩
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      nsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      neg := fun x => ⟨-x.1, by rw [smul_neg, x.2]⟩
      sub := fun x y => ⟨x.1 - y.1, by rw [smul_sub, x.2, y.2]⟩
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      zsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun _ _ => Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ => Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _) }
  let _ := instAG
  have hlift_act : ∀ i (f : SR) (x : Mi i), liftA i (πA i f) • x.1 = f • x.1 := by
    intro i f x
    calc liftA i (πA i f) • x.1 = liftA i (πA i f) • (E_id i • x.1) := by rw [x.2]
      _ = (E_id i * liftA i (πA i f)) • x.1 := by rw [← mul_smul, mul_comm]
      _ = (E_id i * f) • x.1 := by rw [hEid_lift_eq]
      _ = f • x.1 := by rw [mul_comm, mul_smul, x.2]
  let instMod : ∀ i, Module (A i) (Mi i) := fun i =>
    { smul := fun g x => ⟨liftA i g • x.1, by rw [← mul_smul, hEid_mul_lift]⟩
      one_smul := fun x => Subtype.ext (by
        change liftA i 1 • x.1 = x.1
        have := hlift_act i 1 x; rw [map_one] at this; rw [this, one_smul])
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change liftA i (g₁ * g₂) • x.1 = liftA i g₁ • (liftA i g₂ • x.1)
        rw [← mul_smul, ← hlift_act i (liftA i g₁ * liftA i g₂) x, map_mul, hπA_lift, hπA_lift])
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun g₁ g₂ x => Subtype.ext (by
        change liftA i (g₁ + g₂) • x.1 = liftA i g₁ • x.1 + liftA i g₂ • x.1
        rw [← add_smul, ← hlift_act i (liftA i g₁ + liftA i g₂) x, map_add, hπA_lift, hπA_lift])
      zero_smul := fun x => Subtype.ext (by
        change liftA i 0 • x.1 = 0
        have := hlift_act i 0 x; rw [map_zero] at this; rw [this, zero_smul]) }
  let _ := instMod
  have hsmul_πA : ∀ i (f : SR) (x : Mi i), ((πA i f) • x).1 = f • x.1 := hlift_act
  have hX_eq : ∀ i, πA i (algS PowerSeries.X) = (PowerSeries.X : A i) := fun i => by
    change PowerSeries.map (πD i) (PowerSeries.map iWB PowerSeries.X) = PowerSeries.X
    rw [PowerSeries.map_X, PowerSeries.map_X]
  let bM := Module.Free.chooseBasis S M
  have hM_X_reg : ∀ y : M, (PowerSeries.X : S) • y = 0 → y = 0 := by
    intro y hy
    apply bM.repr.injective
    refine Finsupp.ext fun j => ?_
    simp only [map_zero, Finsupp.zero_apply]
    have := congrArg (fun z => bM.repr z j) hy
    simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at this
    ext n
    have hc := congrArg (PowerSeries.coeff (n + 1)) this
    simpa [PowerSeries.coeff_succ_X_mul] using hc
  have hM_p_tf : ∀ (a : ℕ) (y : M),
      (∃ z : M, ((p : S) ^ a) • y = (PowerSeries.X : S) • z) →
      ∃ z : M, y = (PowerSeries.X : S) • z := by
    intro a y ⟨z, hz⟩
    have hc0 : ∀ j, PowerSeries.constantCoeff (bM.repr y j) = 0 := by
      intro j
      have := congrArg (fun u => PowerSeries.constantCoeff (bM.repr u j)) hz
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast,
        PowerSeries.constantCoeff_X, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero a hpW_ne)
    choose gj hgj using fun j => PowerSeries.X_dvd_iff.mpr (hc0 j)
    let rep' : _ →₀ S :=
      Finsupp.onFinset (bM.repr y).support
        (fun j => if j ∈ (bM.repr y).support then gj j else 0)
        (fun j hj => by by_contra h; simp [h] at hj)
    refine ⟨bM.repr.symm rep', bM.repr.injective (Finsupp.ext fun j => ?_)⟩
    simp only [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul,
      rep', Finsupp.onFinset_apply]
    split_ifs with hj
    · exact hgj j
    · rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
  have hMi_free : ∀ i : Fin m, ∃ ri : ℕ, Nonempty ((Fin ri → A i) ≃ₗ[A i] Mi i) := by
    classical
    intro i
    rcases hDprops i with ⟨_, hdom, hpid, hpdvd⟩
    have : Module.Finite (A i) (Mi i) := by
      rcases Module.Finite.fg_top (R := S) (M := M) with ⟨G, hG⟩
      let Gi : Finset (Mi i) :=
        G.image fun y => (⟨E_id i • y, by rw [← mul_smul, hEid_id]⟩ : Mi i)
      refine ⟨⟨Gi, eq_top_iff.mpr fun x _ => ?_⟩⟩
      have hx : x.1 ∈ Submodule.span S (↑G : Set M) := hG ▸ Submodule.mem_top
      have hproj : ∀ y ∈ Submodule.span S (↑G : Set M),
          (⟨E_id i • y, by rw [← mul_smul, hEid_id]⟩ : Mi i) ∈
            Submodule.span (A i) (↑Gi : Set (Mi i)) := fun y hy =>
        Submodule.span_induction
          (fun y hyG => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyG)))
          (by convert Submodule.zero_mem _; exact smul_zero _)
          (fun y₁ y₂ _ _ h₁ h₂ => by
            convert Submodule.add_mem _ h₁ h₂ using 1; exact Subtype.ext (smul_add _ _ _))
          (fun s y _ hy' => by
            convert Submodule.smul_mem _ (πA i (algS s)) hy' using 1
            apply Subtype.ext
            rw [hsmul_πA]
            change E_id i • (algS s • y) = algS s • (E_id i • y)
            rw [← mul_smul, ← mul_smul, mul_comm]) hy
      convert hproj x.1 hx using 1
      exact Subtype.ext x.2.symm
    refine @free_over_powerSeries_pid (D i) _ hdom hpid (Mi i) _ _ inferInstance ?_ ?_
    · intro x hx
      apply Subtype.ext
      apply hM_X_reg
      have := congrArg Subtype.val hx
      rw [← hX_eq i, hsmul_πA] at this
      exact this
    · intro d x hd hmem
      have hy_ex : ∃ y : Mi i, (PowerSeries.C d : A i) • x = (PowerSeries.X : A i) • y :=
        Submodule.smul_induction_on hmem
          (fun f hf u _ => by
            rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
            exact ⟨g • u, mul_smul _ _ _⟩)
          (fun _ _ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => ⟨y₁ + y₂, by rw [h₁, h₂, smul_add]⟩)
      rcases hy_ex with ⟨y, hy⟩
      rcases hpdvd d hd with ⟨a, c, hpa⟩
      have hCd : PowerSeries.C (p : D i) ^ a = PowerSeries.C c * PowerSeries.C d := by
        rw [← map_mul, ← map_pow, hpa, mul_comm]
      have hsm : ((PowerSeries.C (p : D i) ^ a : A i) • x) =
          (PowerSeries.X : A i) • ((PowerSeries.C c : A i) • y) := by
        rw [hCd, mul_smul, hy, smul_comm]
      have hval : ((p : S) ^ a) • x.1 = (PowerSeries.X : S) • ((PowerSeries.C c : A i) • y).1 := by
        have hv := congrArg Subtype.val hsm
        have hp_eq : πA i (algS ((p : S) ^ a)) = (PowerSeries.C (p : D i) ^ a : A i) := by
          rw [map_pow, map_pow, map_natCast, map_natCast]; rfl
        rw [← hp_eq, ← hX_eq i, hsmul_πA, hsmul_πA] at hv
        exact hv
      rcases hM_p_tf a x.1 ⟨_, hval⟩ with ⟨z, hz⟩
      let zi : Mi i := ⟨E_id i • z, by rw [← mul_smul, hEid_id]⟩
      have hxzi : x = (PowerSeries.X : A i) • zi := by
        apply Subtype.ext
        rw [← hX_eq i, hsmul_πA]
        change x.1 = algS PowerSeries.X • (E_id i • z)
        rw [smul_comm, ← show (PowerSeries.X : S) • z = algS PowerSeries.X • z from rfl,
          ← hz, x.2]
      rw [hxzi]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  choose r hr_eqv using hMi_free
  have hr_le : ∀ i : Fin m, r (σ i) ≤ r i := by
    intro i
    rcases hDprops (σ i) with ⟨_, hdom', _, _⟩
    have : IsDomain (D (σ i)) := hdom'
    let eqvi : (Fin (r i) → A i) ≃ₗ[A i] Mi i := (hr_eqv i).some
    let eqvj : (Fin (r (σ i)) → A (σ i)) ≃ₗ[A (σ i)] Mi (σ i) := (hr_eqv (σ i)).some
    have hφ_mem : ∀ x : Mi i, E_id (σ i) • φM x.1 = φM x.1 := fun x => by
      rw [← hEid_φ i, ← hφM_SR, x.2]
    let φMi : Mi i → Mi (σ i) := fun x => ⟨φM x.1, hφ_mem x⟩
    let v : Fin (r i) → Mi i := fun l => eqvi (Pi.single l 1)
    let w : Fin (r i) → Mi (σ i) := fun l => φMi (v l)
    have hsum_val : ∀ (j : Fin m) {ι : Type} (S' : Finset ι) (fn : ι → Mi j),
        (∑ l ∈ S', fn l).1 = ∑ l ∈ S', (fn l).1 := fun j _ S' fn => by
      classical
      induction S' using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have hφ_span : ∀ x : Mi i, φMi x ∈ Submodule.span (A (σ i)) (Set.range w) := by
      intro x
      let g : Fin (r i) → A i := eqvi.symm x
      have hxg : x = ∑ l : Fin (r i), g l • v l := by
        apply eqvi.symm.injective
        rw [map_sum]
        refine funext fun l => ?_
        rw [Finset.sum_apply]
        have hterm : ∀ t : Fin (r i), eqvi.symm (g t • v t) l = if t = l then g l else 0 := by
          intro t
          rw [map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, Pi.single_apply]
          by_cases htl : t = l
          · subst htl; simp
          · rw [if_neg (Ne.symm htl), if_neg htl, smul_zero]
        simp [hterm, g]
      have hval : φM x.1 = ∑ l : Fin (r i), φSR_fun (liftA i (g l)) • (w l).1 := by
        have hx1 : x.1 = ∑ l : Fin (r i), liftA i (g l) • (v l).1 := by
          rw [congrArg Subtype.val hxg, hsum_val i]; rfl
        rw [hx1, map_sum]
        exact Finset.sum_congr rfl fun l _ => hφM_SR _ _
      have heq : φMi x = ∑ l : Fin (r i), πA (σ i) (φSR_fun (liftA i (g l))) • w l := by
        apply Subtype.ext
        change φM x.1 = _
        rw [hsum_val (σ i), hval]
        exact Finset.sum_congr rfl fun l _ => (hsmul_πA (σ i) _ (w l)).symm
      rw [heq]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    set Ej : A (σ i) := πA (σ i) (algS ES)
    have hEj_span : ∀ y : Mi (σ i), Ej • y ∈ Submodule.span (A (σ i)) (Set.range w) := by
      intro y
      have hproj : ∀ z ∈ Submodule.span S (Set.range φM),
          (⟨E_id (σ i) • z, by rw [← mul_smul, hEid_id]⟩ : Mi (σ i)) ∈
            Submodule.span (A (σ i)) (Set.range w) := fun z hz =>
        Submodule.span_induction
          (by
            rintro _ ⟨u, rfl⟩
            let ui : Mi i := ⟨E_id i • u, by rw [← mul_smul, hEid_id]⟩
            have : (⟨E_id (σ i) • φM u, by rw [← mul_smul, hEid_id]⟩ : Mi (σ i)) = φMi ui :=
              Subtype.ext (by change E_id (σ i) • φM u = φM (E_id i • u); rw [hφM_SR, hEid_φ])
            rw [this]
            exact hφ_span ui)
          (by convert Submodule.zero_mem _; exact smul_zero _)
          (fun z₁ z₂ _ _ h₁ h₂ => by
            convert Submodule.add_mem _ h₁ h₂ using 1; exact Subtype.ext (smul_add _ _ _))
          (fun s z _ hz' => by
            convert Submodule.smul_mem _ (πA (σ i) (algS s)) hz' using 1
            apply Subtype.ext
            rw [hsmul_πA]
            change E_id (σ i) • (algS s • z) = algS s • (E_id (σ i) • z)
            rw [← mul_smul, ← mul_smul, mul_comm]) hz
      convert hproj _ (hE y.1) using 1
      apply Subtype.ext
      rw [hsmul_πA]
      change algS ES • y.1 = E_id (σ i) • (algS ES • y.1)
      rw [smul_comm, y.2]
    have hEj_ne : Ej ≠ 0 := by
      intro h0
      have hc : PowerSeries.coeff degE Ej = 0 := by rw [h0, map_zero]
      have h1 : PowerSeries.coeff degE Ej = 1 := by
        change πD (σ i) (iWB (PowerSeries.coeff degE ES)) = 1
        rw [hES_coeff, map_one, map_one]
      exact one_ne_zero (h1.symm.trans hc)
    have : IsDomain (A (σ i)) := inferInstance
    let L := FractionRing (A (σ i))
    have hEjL : algebraMap (A (σ i)) L Ej ≠ 0 := fun h0 =>
      hEj_ne ((IsFractionRing.injective (A (σ i)) L) (by rw [h0, map_zero]))
    let wCoord : Fin (r i) → Fin (r (σ i)) → A (σ i) := fun l => eqvj.symm (w l)
    let ψ : (Fin (r i) → L) →ₗ[L] (Fin (r (σ i)) → L) :=
      { toFun := fun c t => ∑ l : Fin (r i), c l * algebraMap (A (σ i)) L (wCoord l t)
        map_add' := fun c₁ c₂ => funext fun t => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => funext fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_assoc] }
    have hψ_surj : Function.Surjective ψ := by
      have hspanL : ∀ t : Fin (r (σ i)), (Pi.single t (1 : L) : Fin (r (σ i)) → L) ∈
          LinearMap.range ψ := by
        intro t
        have hmem := hEj_span (eqvj (Pi.single t 1))
        have hmem' : Ej • (Pi.single t (1 : A (σ i)) : Fin (r (σ i)) → A (σ i)) ∈
            Submodule.span (A (σ i)) (Set.range wCoord) := by
          have := Submodule.apply_mem_span_image_of_mem_span eqvj.symm.toLinearMap hmem
          rw [map_smul] at this
          change Ej • eqvj.symm (eqvj (Pi.single t 1)) ∈ _ at this
          rw [LinearEquiv.symm_apply_apply] at this
          convert this using 2
          ext x; simp [wCoord]
        have hinRange : ∀ u ∈ Submodule.span (A (σ i)) (Set.range wCoord),
            (fun s => algebraMap (A (σ i)) L (u s)) ∈ LinearMap.range ψ := fun u hu =>
          Submodule.span_induction
            (by
              rintro _ ⟨l, rfl⟩
              exact ⟨Pi.single l 1, funext fun s => by simp [ψ, Pi.single_apply]⟩)
            ⟨0, funext fun s => by simp [ψ]⟩
            (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
              ⟨c₁ + c₂, funext fun s => by
                rw [map_add, Pi.add_apply, hc₁, hc₂, Pi.add_apply, map_add]⟩)
            (fun a _ _ ⟨c, hc⟩ =>
              ⟨algebraMap (A (σ i)) L a • c, funext fun s => by
                rw [map_smul, Pi.smul_apply, hc, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul]⟩)
            hu
        rcases hinRange _ hmem' with ⟨c, hc⟩
        refine ⟨(algebraMap (A (σ i)) L Ej)⁻¹ • c, funext fun s => ?_⟩
        have hs := congrFun hc s
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, hs, Pi.single_apply]
        split_ifs
        · simp [inv_mul_cancel₀ hEjL]
        · simp
      intro y
      have hy : y = ∑ t : Fin (r (σ i)), y t • Pi.single t (1 : L) :=
        funext fun s => by simp [Pi.single_apply]
      rw [hy]
      exact Submodule.sum_mem (LinearMap.range ψ) fun t _ =>
        Submodule.smul_mem _ (y t) (hspanL t)
    have := LinearMap.finrank_le_finrank_of_surjective hψ_surj
    simpa [Module.finrank_fintype_fun_eq_card] using this
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ r ⟨i₀, Finset.mem_univ i₀⟩
  let r₀ : ℕ := r imin
  have hr_eq : ∀ i : Fin m, r i = r₀ := by
    intro i
    rcases hσ_trans imin i with ⟨n, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact le_antisymm ((hr_le _).trans ih.le) (himin _ (Finset.mem_univ _))
  let eqvR : ∀ i : Fin m, (Fin r₀ → A i) ≃ₗ[A i] Mi i := fun i =>
    (LinearEquiv.funCongrLeft (A i) (A i) (finCongr (hr_eq i))).trans (hr_eqv i).some
  let toM : (Fin r₀ → SR) →ₗ[SR] M :=
    { toFun := fun g => ∑ i : Fin m, (eqvR i (fun l => πA i (g l))).1
      map_add' := fun g₁ g₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (fun l => πA i ((g₁ + g₂) l)) =
            (fun l => πA i (g₁ l)) + (fun l => πA i (g₂ l)) := funext fun l => by simp
        rw [this, map_add]; rfl
      map_smul' := fun f g => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (fun l => πA i ((f • g) l)) = πA i f • (fun l => πA i (g l)) :=
          funext fun l => by simp
        rw [this, map_smul, hsmul_πA] }
  let fromM : M → (Fin r₀ → SR) := fun x l =>
    ∑ i : Fin m, liftA i ((eqvR i).symm ⟨E_id i • x, by rw [← mul_smul, hEid_id]⟩ l)
  have hleft : Function.LeftInverse fromM toM := by
    intro g
    refine funext fun l => ?_
    have hproj : ∀ i, E_id i • toM g = (eqvR i (fun t => πA i (g t))).1 := by
      intro i
      dsimp [toM]
      rw [Finset.smul_sum, Finset.sum_eq_single i
        (fun j _ hne => by
          have hj := (eqvR j (fun t => πA j (g t))).2
          rw [← hj, ← mul_smul, hEid_or i j hne.symm, zero_smul])
        (by simp)]
      exact (eqvR i (fun t => πA i (g t))).2
    dsimp [fromM]
    have hsimp : ∀ i,
        ((eqvR i).symm ⟨E_id i • toM g, by rw [← mul_smul, hEid_id]⟩) =
          fun t => πA i (g t) := fun i => by
      have : (⟨E_id i • toM g, by rw [← mul_smul, hEid_id]⟩ : Mi i) =
          eqvR i (fun t => πA i (g t)) := Subtype.ext (hproj i)
      rw [this, LinearEquiv.symm_apply_apply]
    simp_rw [hsimp]
    calc (∑ i : Fin m, liftA i (πA i (g l)))
        = ∑ i : Fin m, E_id i * liftA i (πA i (g l)) :=
            Finset.sum_congr rfl fun i _ => (hEid_mul_lift i _).symm
      _ = ∑ i : Fin m, E_id i * g l :=
            Finset.sum_congr rfl fun i _ => hEid_lift_eq i (g l)
      _ = (∑ i : Fin m, E_id i) * g l := (Finset.sum_mul _ _ _).symm
      _ = g l := by rw [hEid_sum, one_mul]
  have hright : Function.RightInverse fromM toM := by
    intro x
    dsimp [toM]
    have hπ_from : ∀ i,
        (fun l => πA i (fromM x l)) =
          (eqvR i).symm ⟨E_id i • x, by rw [← mul_smul, hEid_id]⟩ := fun i =>
      funext fun l => by
        dsimp [fromM]
        rw [map_sum, Finset.sum_eq_single i
          (fun j _ hne => hπA_lift_ne i j _ hne.symm) (by simp), hπA_lift]
    simp_rw [hπ_from, LinearEquiv.apply_symm_apply]
    calc (∑ i : Fin m, E_id i • x) = (∑ i : Fin m, E_id i) • x := (Finset.sum_smul).symm
      _ = x := by rw [hEid_sum, one_smul]
  exact Module.Free.of_equiv (LinearEquiv.ofBijective toM ⟨hleft.injective, hright.surjective⟩)

lemma extend_bk_frobenius (p : ℕ) [Fact p.Prime]
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
    {k : Type} [Field k] [Finite k] [CharP k p] [Algebra ℤ_[p] (WittVector p k)]
    (φ : PowerSeries (WittVector p k) →+* PowerSeries (WittVector p k))
    (hφ : IsBKFrobenius p φ)
    (frobW : WittVector p k →ₐ[ℤ_[p]] WittVector p k)
    (hfrobW : ∀ w, frobW w = WittVector.frobenius w)
    {M : Type} [AddCommGroup M] [Module (PowerSeries (R ⊗[ℤ_[p]] WittVector p k)) M]
    (φM : M →+ M)
    (hφS : ∀ (s : PowerSeries (WittVector p k)) (x : M),
      φM ((PowerSeries.map
        (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := R)
          (B := WittVector p k)).toRingHom s) • x) =
        (PowerSeries.map
          (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := R)
            (B := WittVector p k)).toRingHom (φ s)) • φM x)
    (hφR : ∀ (r : R) (x : M),
      φM ((PowerSeries.C (r ⊗ₜ[ℤ_[p]] (1 : WittVector p k))) • x) =
        (PowerSeries.C (r ⊗ₜ[ℤ_[p]] (1 : WittVector p k))) • φM x) :
    let τ : R ⊗[ℤ_[p]] WittVector p k →ₐ[ℤ_[p]] R ⊗[ℤ_[p]] WittVector p k :=
      Algebra.TensorProduct.map (AlgHom.id ℤ_[p] R) frobW
    ∃ φSR_fun : PowerSeries (R ⊗[ℤ_[p]] WittVector p k) →
        PowerSeries (R ⊗[ℤ_[p]] WittVector p k),
      (∀ b, φSR_fun (PowerSeries.C b) = PowerSeries.C (τ b)) ∧
      (∀ f (x : M), φM (f • x) = φSR_fun f • φM x) := by
  let W := WittVector p k
  let B := R ⊗[ℤ_[p]] W
  let S := PowerSeries W
  let SR := PowerSeries B
  let τ : B →ₐ[ℤ_[p]] B := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] R) frobW
  let iS : S →+* SR := PowerSeries.map Algebra.TensorProduct.includeRight.toRingHom
  let iR : R → SR := fun r => PowerSeries.C (r ⊗ₜ[ℤ_[p]] (1 : W))
  let _ : Algebra W B := Algebra.TensorProduct.rightAlgebra
  let bR := Module.Free.chooseBasis ℤ_[p] R
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ_[p] R) :=
    Module.Free.ChooseBasisIndex.fintype ℤ_[p] R
  let commWB : W ⊗[ℤ_[p]] R ≃ₗ[W] B :=
    { toFun := fun z => TensorProduct.comm ℤ_[p] W R z
      invFun := fun z => (TensorProduct.comm ℤ_[p] W R).symm z
      left_inv := (TensorProduct.comm ℤ_[p] W R).left_inv
      right_inv := (TensorProduct.comm ℤ_[p] W R).right_inv
      map_add' := fun x y => map_add (TensorProduct.comm ℤ_[p] W R) x y
      map_smul' := fun w z => by
        dsimp
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul w' r =>
            change r ⊗ₜ[ℤ_[p]] (w * w') = ((1 : R) ⊗ₜ[ℤ_[p]] w) * (r ⊗ₜ[ℤ_[p]] w')
            simp
        | add _ _ ih1 ih2 => rw [smul_add, map_add, map_add, smul_add, ih1, ih2] }
  let bBW : Module.Basis (Module.Free.ChooseBasisIndex ℤ_[p] R) W B :=
    (bR.baseChange W).map commWB
  have hbBW_apply : ∀ t, bBW t = bR t ⊗ₜ[ℤ_[p]] (1 : W) := fun t => by simp [bBW, commWB]
  have hSR_decomp : ∀ f : SR,
      f = ∑ t, iR (bR t) * iS (PowerSeries.mk fun n => bBW.repr (PowerSeries.coeff n f) t) := by
    intro f
    ext n
    rw [map_sum]
    conv_lhs => rw [← bBW.sum_repr (PowerSeries.coeff n f)]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [iR, iS]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      hbBW_apply, Algebra.smul_def]
    change ((1 : R) ⊗ₜ[ℤ_[p]] bBW.repr (PowerSeries.coeff n f) t) * (bR t ⊗ₜ[ℤ_[p]] 1) =
      (bR t ⊗ₜ[ℤ_[p]] 1) * ((1 : R) ⊗ₜ[ℤ_[p]] bBW.repr (PowerSeries.coeff n f) t)
    exact mul_comm _ _
  have hφ_coeff : ∀ (s : S) (n : ℕ),
      PowerSeries.coeff n (φ s) =
        if p ∣ n then WittVector.frobenius (PowerSeries.coeff (n / p) s) else 0 := by
    intro s n
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hdvd : PowerSeries.X ^ (n + 1) ∣
        s - ∑ j ∈ Finset.range (n + 1),
          PowerSeries.C (PowerSeries.coeff j s) * PowerSeries.X ^ j := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hm]
    rcases hdvd with ⟨t, ht⟩
    have htail : PowerSeries.coeff n (φ (PowerSeries.X ^ (n + 1) * t)) = 0 := by
      rw [map_mul, map_pow, hφ.2, ← pow_mul]
      exact (PowerSeries.X_pow_dvd_iff.mp ⟨φ t, rfl⟩) n
        (by nlinarith [(Fact.out : p.Prime).one_lt])
    conv_lhs => rw [eq_add_of_sub_eq' ht]
    rw [map_add, map_add, htail, add_zero, map_sum, map_sum]
    simp_rw [map_mul, map_pow, hφ.1, hφ.2, ← pow_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    by_cases hd : p ∣ n
    · rcases hd with ⟨q, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left q hp_pos]
      have hq_mem : q ∈ Finset.range (p * q + 1) :=
        Finset.mem_range.mpr (by nlinarith [(Fact.out : p.Prime).one_lt])
      rw [Finset.sum_eq_single q
        (fun j _ hne => by
          have : p * q ≠ p * j := fun h => hne ((Nat.mul_right_inj hp_pos.ne').mp h).symm
          simp [this])
        (fun h => (h hq_mem).elim)]
      simp
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : n ≠ p * j := fun h => hd ⟨j, h⟩
      simp [this]
  let φSR_fun : SR → SR := fun f =>
    PowerSeries.mk fun n => if p ∣ n then τ (PowerSeries.coeff (n / p) f) else 0
  have hφSR_eq : ∀ f : SR,
      φSR_fun f = ∑ t, iR (bR t) *
        iS (φ (PowerSeries.mk fun n => bBW.repr (PowerSeries.coeff n f) t)) := by
    intro f
    ext n
    dsimp only [φSR_fun]
    rw [PowerSeries.coeff_mk, map_sum]
    have hterm : ∀ t, PowerSeries.coeff n
        (iR (bR t) * iS (φ (PowerSeries.mk fun m => bBW.repr (PowerSeries.coeff m f) t))) =
        if p ∣ n then (bR t ⊗ₜ[ℤ_[p]] (1 : W)) *
          ((1 : R) ⊗ₜ[ℤ_[p]] WittVector.frobenius (bBW.repr (PowerSeries.coeff (n / p) f) t))
        else 0 := fun t => by
      dsimp only [iR, iS]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, hφ_coeff]
      by_cases hd : p ∣ n
      · simp only [hd, ↓reduceIte, PowerSeries.coeff_mk]
        rfl
      · simp [hd]
    simp_rw [hterm]
    by_cases hd : p ∣ n
    · simp only [hd, ↓reduceIte]
      conv_lhs => rw [← bBW.sum_repr (PowerSeries.coeff (n / p) f)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hbBW_apply, Algebra.smul_def, map_mul]
      change τ ((1 : R) ⊗ₜ[ℤ_[p]] bBW.repr (PowerSeries.coeff (n / p) f) t) *
          τ (bR t ⊗ₜ[ℤ_[p]] (1 : W)) =
        (bR t ⊗ₜ[ℤ_[p]] (1 : W)) *
          ((1 : R) ⊗ₜ[ℤ_[p]] WittVector.frobenius (bBW.repr (PowerSeries.coeff (n / p) f) t))
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgHom.id_apply, hfrobW, map_one, mul_comm]
    · simp [hd]
  refine ⟨φSR_fun, fun b => ?_, fun f x => ?_⟩
  · ext n
    dsimp only [φSR_fun]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C]
    by_cases hn : n = 0
    · subst hn; simp; rfl
    · rw [if_neg hn]
      by_cases hd : p ∣ n
      · have hnp : n / p ≠ 0 := by
          rcases hd with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q (Fact.out : p.Prime).pos]
          rintro rfl; exact hn (mul_zero p)
        rw [if_pos hd, if_neg hnp, map_zero]
      · rw [if_neg hd]
  · conv_lhs => rw [hSR_decomp f]
    rw [hφSR_eq f, Finset.sum_smul, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_smul, mul_smul, hφR, hφS]

theorem prove_main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [Algebra ℤ_[p] K] [Algebra ℚ_[p] K]
      [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
      let OK := RingOfIntegers p K
      ∀ [IsLocalRing OK],
        let k := IsLocalRing.ResidueField OK
        let W := WittVector p k
        ∀ [CharP k p] [Algebra ℤ_[p] W] [Algebra W OK] [IsScalarTower ℤ_[p] W OK]
          (_ : ∀ w : W, IsLocalRing.residue OK (algebraMap W OK w) = WittVector.constantCoeff w)
          (π : OK) (_ : Irreducible π)
          (φ : PowerSeries W →+* PowerSeries W) (_ : IsBKFrobenius p φ)
          (F : Type) [Field F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
          [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
          let R := RingOfIntegers p F
          let S := PowerSeries W
          let SR := PowerSeries (R ⊗[ℤ_[p]] W)
          letI : Algebra S SR :=
            RingHom.toAlgebra (PowerSeries.map Algebra.TensorProduct.includeRight.toRingHom)
          letI : Algebra R SR :=
            RingHom.toAlgebra
              (PowerSeries.C.comp
                (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℤ_[p]] W))
          ∀ (M : Type) [AddCommGroup M] [Module SR M],
            letI : Module S M := Module.compHom M (algebraMap S SR)
            letI : Module R M := Module.compHom M (algebraMap R SR)
            Module.Finite S M →
            Module.Free S M →
            ∀ (φM : M →+ M),
              (∀ (s : S) (m : M), φM (s • m) = φ s • φM m) →
              (∀ (r : R) (m : M), φM (r • m) = r • φM m) →
              (∀ m : M,
                (Polynomial.aeval (PowerSeries.X : S) (minpoly W π)) • m ∈
                  Submodule.span S (Set.range φM)) →
              Module.Free SR M := by
  intro p _ K _ _ _ _ _ OK hlocOK k W _ _ _ _ _ π _ φ hφ F _ _ _ _ _ R S SR M _ _
    hMfin hMfree φM hφS hφR hE
  have hfink : Finite k := by
    rcases ringOfIntegers_props p K with ⟨_, _, hdvrK, hfink', _⟩
    have hsub : hdvrK.toIsLocalRing = hlocOK := Subsingleton.elim _ _
    exact @Eq.rec (IsLocalRing OK) hdvrK.toIsLocalRing
      (fun inst _ => Finite (@IsLocalRing.ResidueField OK _ inst)) hfink' hlocOK hsub
  have : Finite k := hfink
  rcases ringOfIntegers_props p F with ⟨hRfin, hRfree, hRdvr, hfinR, hcharR⟩
  let _ : IsLocalRing R := hRdvr.toIsLocalRing
  have hπ_int : IsIntegral W π :=
    IsIntegral.tower_top (R := ℤ_[p]) (IsIntegralClosure.isIntegral ℤ_[p] K π)
  let E : Polynomial W := minpoly W π
  have hE_monic : E.Monic := minpoly.monic hπ_int
  let ES : S := Polynomial.aeval (PowerSeries.X : S) E
  have hES_coeff : PowerSeries.coeff E.natDegree ES = 1 := by
    have heq : ∀ P : Polynomial W,
        Polynomial.aeval (PowerSeries.X : S) P = (P : PowerSeries W) := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q ihP ihQ => rw [map_add, ihP, ihQ, Polynomial.coe_add]
      | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.coe_monomial, PowerSeries.algebraMap_eq,
            PowerSeries.monomial_eq_C_mul_X_pow]
    change PowerSeries.coeff E.natDegree (Polynomial.aeval (PowerSeries.X : S) E) = 1
    rw [heq E, Polynomial.coeff_coe]
    exact hE_monic.leadingCoeff
  let frobW : W →ₐ[ℤ_[p]] W :=
    { WittVector.frobenius with commutes' := witt_frobenius_algHom p k }
  rcases @extend_bk_frobenius p _ R _ _ hRfin hRfree k _ hfink _ _ φ hφ frobW (fun _ => rfl)
      M _ _ φM hφS hφR with ⟨φSR_fun, hφSR_C, hφM_SR⟩
  rcases @coeff_ring_decomp p _ R _ _ _ hRfin hRfree hRdvr hfinR hcharR k _ hfink _ _ with
    ⟨m, hm, ε, σ, hε_id, hε_or, hε_sum, hε_τ, hσ_trans, hDprops⟩
  exact free_of_bk_decomp p (WittVector.p_nonzero p k)
    (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := R) (B := W)).toRingHom
    m hm ε σ hε_id hε_or hε_sum hσ_trans hDprops
    hMfin hMfree φSR_fun (fun i => (hφSR_C (ε i)).trans (congrArg PowerSeries.C (hε_τ i)))
    φM hφM_SR ES E.natDegree hES_coeff hE

end Mo251501Proof

theorem OMA.solution : type_of% @OMA.S_mo_251501.main :=
  Mo251501Proof.prove_main
