import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1
import Mathlib

/-!
# Finite interpolation and Hall mass identity for abelian p-groups

Proves `OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1.H2`:
for any odd prime `p`, integer `k ≥ 2`, and finite abelian `p`-group `G` of order `p^k`, there exists a
finite linear combination of lower-order surjection counts `A ↦ |Sur(A, B_i)|` (`|B_i| = p^{b_i}`, `b_i < k`)
that:
1. equals `1` if the `p`-Sylow subgroup of `A` is isomorphic to `G` and `0` otherwise, for every finite
   abelian group `A` with `v_p(|A|) = k`, and
2. satisfies the Cohen–Lenstra / Hall mass equation
   `∑ i, a i * (scale p k / scale p (k - b i)) = scale p k / |Aut(G)|`.

Proof outline:
1. **Sylow reduction**: for any finite abelian group `A` with `v_p(|A|) = k`, its unique `p`-Sylow
   subgroup `P` has order `p^k` and `|Sur(A, B)| = |Sur(P, B)|` for every `p`-group `B` of order dividing `p^k`.
2. **Isomorphism-class representatives**: using `CommGroup.equiv_prod_multiplicative_zmod_of_finite`,
   quotient `Nat.Partition k` by isomorphism of the corresponding model groups to obtain a finite type
   `PClass p k` indexing all isomorphism classes of abelian `p`-groups of order `p^k`.
3. **Interpolation by lower-order quotients**: by downward induction on the exponent `p^m` of `G`
   (writing `G ≃* C_{p^m} × H` with `|H| = p^{k-m} < p^k`), the difference
   `P ↦ |Hom(P, G)| - p^k * |Hom(P, H)|` vanishes whenever `exp(P) ≤ p^m` and hence lies in the span of
   lower-order surjection counts; peeling proper subgroups of `G` yields `1_G` in that span.
4. **Hall–Cohen–Lenstra mass identity**: double-counting symmetric `2`-cocycles `Z^2_ab(B, K)` yields
   `∑_{P ∈ PClass p k} |Sur(P, B)| / |Aut(P)| = ∑_{K ∈ PClass p (k - b)} 1 / |Aut(K)|`, since
   `|H^2_ab(B, K)| = |Hom(B, K)|` (proved via direct-product splitting and the cyclic case `ZMod m`).
   Summing `p^k = |Hom(P, ZMod (p^k))| = ∑_{j=0}^k |Sur(P, ZMod (p^j))|` gives Hall's recursion
   `M(k) = M(k - 1) / (p - p^{-(k - 1)}) = 1 / scale p k`, and weighting the interpolation identity by
   `scale p k / |Aut(P)|` yields the mass equation.
-/

open scoped Classical BigOperators

namespace CLInterp

noncomputable local instance instFintypeSubgroup {G : Type*} [Group G] [Finite G] :
    Fintype (Subgroup G) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective)

noncomputable local instance instFiniteMonoidHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/- ### Section 1: Basic cardinality and Hom/Sur helpers -/

noncomputable def surCount (A B : Type*) [Group A] [Group B] : ℕ :=
  Nat.card {f : A →* B // Function.Surjective f}

noncomputable def homCount (A B : Type*) [Group A] [Group B] : ℕ :=
  Nat.card (A →* B)

lemma surCount_congr {A₁ A₂ B₁ B₂ : Type*} [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) :
    surCount A₁ B₁ = surCount A₂ B₂ := by
  unfold surCount
  refine Nat.card_congr
    { toFun := fun f =>
        ⟨(eB.toMonoidHom.comp f.1).comp eA.symm.toMonoidHom,
          eB.surjective.comp (f.2.comp eA.symm.surjective)⟩
      invFun := fun g =>
        ⟨(eB.symm.toMonoidHom.comp g.1).comp eA.toMonoidHom,
          eB.symm.surjective.comp (g.2.comp eA.surjective)⟩
      left_inv := fun f => Subtype.ext (MonoidHom.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (MonoidHom.ext fun x => by simp) }

lemma homCount_congr {A₁ A₂ B₁ B₂ : Type*} [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) :
    homCount A₁ B₁ = homCount A₂ B₂ := by
  unfold homCount
  refine Nat.card_congr
    { toFun := fun f => (eB.toMonoidHom.comp f).comp eA.symm.toMonoidHom
      invFun := fun g => (eB.symm.toMonoidHom.comp g).comp eA.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun x => by simp
      right_inv := fun g => MonoidHom.ext fun x => by simp }

lemma homCount_prod_right (A B₁ B₂ : Type*) [Group A] [Group B₁] [Group B₂] :
    homCount A (B₁ × B₂) = homCount A B₁ * homCount A B₂ := by
  unfold homCount
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun f => ((MonoidHom.fst B₁ B₂).comp f, (MonoidHom.snd B₁ B₂).comp f)
      invFun := fun p => p.1.prod p.2
      left_inv := fun f => MonoidHom.ext fun x => by simp
      right_inv := fun p => Prod.ext (MonoidHom.ext fun x => by simp) (MonoidHom.ext fun x => by simp) }

lemma homCount_pi_left {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, CommGroup (A i)]
    (B : Type*) [CommGroup B] :
    homCount ((i : ι) → A i) B = ∏ i : ι, homCount (A i) B := by
  unfold homCount
  rw [← Nat.card_pi]
  let singleHom (i : ι) : A i →* ((j : ι) → A j) :=
    { toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one i
      map_mul' := fun a b => Pi.mulSingle_mul i a b }
  refine Nat.card_congr
    { toFun := fun f i => f.comp (singleHom i)
      invFun := fun g =>
        { toFun := fun x => ∏ i : ι, g i (x i)
          map_one' := by simp
          map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
      left_inv := fun f => by
        refine MonoidHom.ext fun x => ?_
        change (∏ i : ι, f (Pi.mulSingle i (x i))) = f x
        rw [← map_prod]
        congr 1
        ext j
        simp [Finset.prod_apply, Pi.mulSingle_apply]
      right_inv := fun g => by
        funext i
        refine MonoidHom.ext fun a => ?_
        change (∏ j : ι, g j (Pi.mulSingle i a j)) = g i a
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.mulSingle_eq_of_ne hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi }

lemma homCount_zmod_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    homCount (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) = a := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  unfold homCount
  let toZ (x : Multiplicative (ZMod a)) : ZMod a := Multiplicative.toAdd x
  let e : (Multiplicative (ZMod a) →* Multiplicative (ZMod b)) ≃
      {y : ZMod b // a • y = 0} :=
    { toFun := fun f => ⟨Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ZMod a))), by
        have h1 : (a : ℕ) • (1 : ZMod a) = 0 := by simp
        have h2 : (f (Multiplicative.ofAdd (1 : ZMod a))) ^ a = 1 := by
          rw [← map_pow]
          change f (Multiplicative.ofAdd (a • (1 : ZMod a))) = 1
          rw [h1]
          exact map_one f
        exact h2⟩
      invFun := fun y =>
        { toFun := fun x => Multiplicative.ofAdd ((toZ x).val • y.1)
          map_one' := by simp [toZ]
          map_mul' := fun x₁ x₂ => by
            change Multiplicative.ofAdd ((toZ x₁ + toZ x₂).val • y.1) =
              Multiplicative.ofAdd ((toZ x₁).val • y.1 + (toZ x₂).val • y.1)
            congr 1
            have hdiv : ((toZ x₁).val + (toZ x₂).val) % a +
                a * (((toZ x₁).val + (toZ x₂).val) / a) =
                (toZ x₁).val + (toZ x₂).val :=
              Nat.mod_add_div _ _
            have hval : (toZ x₁ + toZ x₂).val = ((toZ x₁).val + (toZ x₂).val) % a :=
              ZMod.val_add _ _
            rw [hval, ← add_smul]
            have hmul : (a * (((toZ x₁).val + (toZ x₂).val) / a)) • y.1 = 0 := by
              rw [mul_comm, mul_smul, y.2, smul_zero]
            have hadd := congrArg (fun k : ℕ => k • y.1) hdiv
            rw [add_smul, hmul, add_zero] at hadd
            exact hadd }
      left_inv := fun f => by
        refine MonoidHom.ext fun x => ?_
        change Multiplicative.ofAdd
          ((toZ x).val • Multiplicative.toAdd (f (Multiplicative.ofAdd 1))) = f x
        have hx : x = (Multiplicative.ofAdd (1 : ZMod a)) ^ (toZ x).val := by
          change toZ x = (toZ x).val • (1 : ZMod a)
          simp
        conv_rhs => rw [hx, map_pow]
        rfl
      right_inv := fun y => by
        apply Subtype.ext
        change ((1 : ZMod a).val) • y.1 = y.1
        by_cases ha1 : a = 1
        · subst ha1
          have hy : y.1 = 0 := by simpa using y.2
          simp [hy]
        · have : Fact (1 < a) := ⟨by omega⟩
          rw [ZMod.val_one, one_smul] }
  rw [Nat.card_congr e]
  obtain ⟨q, hq⟩ := hab
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  let e2 : Fin a ≃ {y : ZMod b // a • y = 0} :=
    { toFun := fun i => ⟨((i.val * q : ℕ) : ZMod b), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, show a * (i.val * q) = i.val * b by rw [hq]; ring]
        simp⟩
      invFun := fun y => ⟨y.1.val / q, by
        have hlt : y.1.val < a * q := hq ▸ ZMod.val_lt y.1
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      left_inv := fun i => by
        ext
        dsimp only
        have hlt : i.val * q < b := by
          rw [hq]
          exact Nat.mul_lt_mul_of_pos_right i.isLt hq_pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        have hdvd_b : b ∣ a * y.1.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have h := y.2
          rw [nsmul_eq_mul] at h
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          exact h
        have hdvd_aq : a * q ∣ a * y.1.val := hq ▸ hdvd_b
        have hdvd_q : q ∣ y.1.val := (Nat.mul_dvd_mul_iff_left ha).mp hdvd_aq
        rw [Nat.div_mul_cancel hdvd_q, ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e2, Nat.card_fin]

lemma homCount_eq_sum_surCount (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    homCount A B = ∑ H : Subgroup B, surCount A H := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  unfold homCount surCount
  let e : (A →* B) ≃ Σ H : Subgroup B, {f : A →* H // Function.Surjective f} :=
    { toFun := fun f => ⟨f.range, ⟨f.rangeRestrict, f.rangeRestrict_surjective⟩⟩
      invFun := fun p => p.1.subtype.comp p.2.1
      left_inv := fun f => by ext x; rfl
      right_inv := fun ⟨H, ⟨f, hf⟩⟩ => by
        have hr : (H.subtype.comp f).range = H := by
          ext y
          simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
          constructor
          · rintro ⟨x, rfl⟩
            exact (f x).2
          · intro hy
            obtain ⟨x, hx⟩ := hf ⟨y, hy⟩
            exact ⟨x, congrArg Subtype.val hx⟩
        refine Sigma.ext hr ?_
        have hrec : ∀ (K : Subgroup B) (hK : K = H) (g : A →* K) (hg : Function.Surjective g),
            (∀ x, (g x).1 = (f x).1) →
            HEq (⟨g, hg⟩ : {u : A →* K // Function.Surjective u})
              (⟨f, hf⟩ : {u : A →* H // Function.Surjective u}) := by
          rintro K rfl g hg hgx
          exact heq_of_eq (Subtype.ext (MonoidHom.ext fun x => Subtype.ext (hgx x)))
        exact hrec _ hr _ _ (fun _ => rfl) }
  rw [Nat.card_congr e, Nat.card_sigma]

lemma surCount_eq_card_mulEquiv_of_card_eq {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B) :
    surCount A B = Nat.card (A ≃* B) := by
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  have hfc : Fintype.card A = Fintype.card B := by
    simpa [Nat.card_eq_fintype_card] using hcard
  unfold surCount
  refine Nat.card_congr
    { toFun := fun f =>
        MulEquiv.ofBijective f.1
          ⟨(Finite.injective_iff_surjective_of_equiv
              (Fintype.equivOfCardEq hfc)).mpr f.2, f.2⟩
      invFun := fun e => ⟨e.toMonoidHom, e.surjective⟩
      left_inv := fun f => Subtype.ext (MonoidHom.ext fun _ => rfl)
      right_inv := fun e => MulEquiv.ext fun _ => rfl }

lemma surCount_eq_zero_of_not_iso {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B) (hni : IsEmpty (A ≃* B)) :
    surCount A B = 0 := by
  rw [surCount_eq_card_mulEquiv_of_card_eq hcard]
  exact Nat.card_eq_zero.mpr (Or.inl hni)

lemma surCount_eq_aut_of_iso {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (e : A ≃* B) :
    surCount A B = Nat.card (B ≃* B) := by
  rw [surCount_congr e (MulEquiv.refl B), surCount_eq_card_mulEquiv_of_card_eq rfl]

/- ### Section 2: Sylow reduction for finite abelian groups -/

lemma sylow_card_of_factorization {p k : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] [Finite A]
    (hfac : (Nat.card A).factorization p = k) (P : Sylow p A) :
    Nat.card P = p ^ k := by
  have h1 := P.card_eq_multiplicity
  rw [h1, hfac]

lemma sylow_unique_comm {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] [Finite A]
    (P Q : Sylow p A) : P = Q := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A P Q
  exact (Sylow.smul_eq_of_normal).symm

lemma surCount_eq_sylow {p k b : ℕ} [Fact p.Prime] {A B : Type*}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (hfac : (Nat.card A).factorization p = k) (P : Sylow p A)
    (hBp : IsPGroup p B) (hBcard : Nat.card B = p ^ b) (hb : b ≤ k) :
    surCount A B = surCount P B := by
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  have hPcard : Nat.card P = p ^ k := sylow_card_of_factorization hfac P
  have hApos : 0 < Nat.card A := Nat.card_pos
  have hpdvd : p ^ k ∣ Nat.card A := by
    rw [← hfac]
    exact Nat.ordProj_dvd (Nat.card A) p
  set m : ℕ := Nat.card A / p ^ k
  have hm_mul : p ^ k * m = Nat.card A := Nat.mul_div_cancel' hpdvd
  have hcop : Nat.Coprime (p ^ k) m := by
    have hnot : ¬ p ∣ m := by
      intro hpm
      have h1 : p ^ (k + 1) ∣ Nat.card A := by
        obtain ⟨t, ht⟩ := hpm
        refine ⟨t, ?_⟩
        rw [← hm_mul, ht, pow_succ]
        ring
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization Fact.out hApos.ne').mp h1
      omega
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnot |>.pow_left k
  -- Find r : ℕ with m * r ≡ 1 [MOD p ^ k]
  have hr_ex : ∃ r : ℕ, (m * r) % p ^ k = 1 % p ^ k := by
    let u := (m : ZMod (p ^ k))
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    have hu : IsUnit u := (ZMod.isUnit_iff_coprime m (p ^ k)).mpr hcop.symm
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨v.val, ?_⟩
    have h1 : ((m * v.val : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by
      simpa [u, Nat.cast_mul, ZMod.natCast_zmod_val] using hv
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  obtain ⟨r, hr⟩ := hr_ex
  have hmemP : ∀ a : A, a ^ m ∈ (P : Subgroup A) := by
    intro a
    have hpow : (a ^ m) ^ (p ^ k) = 1 := by
      rw [← pow_mul, mul_comm m (p ^ k), hm_mul, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    -- The subgroup generated by a^m is a p-group, hence contained in the unique p-Sylow P
    have hpg : IsPGroup p (Subgroup.zpowers (a ^ m)) := by
      rw [isPGroup_iff_pow_pow_eq_one]
      intro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨k, Subtype.ext ?_⟩
      change ((a ^ m) ^ z) ^ (p ^ k) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm z _, zpow_mul, zpow_natCast, hpow, one_zpow]
    obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
    rw [sylow_unique_comm Q P] at hQ
    exact hQ (Subgroup.mem_zpowers (a ^ m))
  let π : A →* P :=
    { toFun := fun a => ⟨(a ^ m) ^ r, Subgroup.pow_mem _ (hmemP a) r⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_pow] }
  have hπ_comp : ∀ x : P, π (P.toSubgroup.subtype x) = x := by
    intro x
    ext
    change ((x.1 ^ m) ^ r) = x.1
    have hxpk : x.1 ^ (p ^ k) = 1 := by
      have h1 : x ^ Nat.card P = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [hPcard] at h1
      exact congrArg Subtype.val h1
    rw [← pow_mul, ← Nat.mod_add_div (m * r) (p ^ k), pow_add, pow_mul, hxpk, one_pow, mul_one, hr]
    by_cases hpk1 : p ^ k = 1
    · rw [hpk1, pow_one] at hxpk
      simp [hpk1, hxpk]
    · have hlt : 1 < p ^ k := by
        have := (Fact.out : p.Prime).pos
        have := Nat.one_le_pow k p this
        omega
      rw [Nat.mod_eq_of_lt hlt, pow_one]
  have hBpk : ∀ y : B, y ^ (p ^ k) = 1 := by
    intro y
    have hy : y ^ Nat.card B = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [hBcard] at hy
    have hdiv : p ^ b ∣ p ^ k := pow_dvd_pow p hb
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul, hy, one_pow]
  have hcomp_π : ∀ (f : A →* B) (a : A), f (P.toSubgroup.subtype (π a)) = f a := by
    intro f a
    change f ((a ^ m) ^ r) = f a
    rw [map_pow, map_pow, ← pow_mul, ← Nat.mod_add_div (m * r) (p ^ k), pow_add, pow_mul,
      hBpk (f a), one_pow, mul_one, hr]
    by_cases hpk1 : p ^ k = 1
    · have h1 : f a = 1 := by simpa [hpk1] using hBpk (f a)
      simp [hpk1, h1]
    · have hlt : 1 < p ^ k := by
        have := Nat.one_le_pow k p (Fact.out : p.Prime).pos
        omega
      rw [Nat.mod_eq_of_lt hlt, pow_one]
  unfold surCount
  refine Nat.card_congr
    { toFun := fun f =>
        ⟨f.1.comp P.toSubgroup.subtype, fun y => by
          obtain ⟨a, ha⟩ := f.2 y
          exact ⟨π a, by rw [MonoidHom.comp_apply, hcomp_π, ha]⟩⟩
      invFun := fun g =>
        ⟨g.1.comp π, fun y => by
          obtain ⟨x, hx⟩ := g.2 y
          exact ⟨P.toSubgroup.subtype x, by rw [MonoidHom.comp_apply, hπ_comp, hx]⟩⟩
      left_inv := fun f => Subtype.ext (MonoidHom.ext fun a => hcomp_π f.1 a)
      right_inv := fun g => Subtype.ext (MonoidHom.ext fun x => by
        change g.1 (π (P.toSubgroup.subtype x)) = g.1 x
        rw [hπ_comp]) }

/- ### Section 3: Model p-groups, isomorphism classes, and exponent decomposition -/

def ModelGrp (p : ℕ) {k : ℕ} (lam : Nat.Partition k) : Type :=
  (i : Fin (lam.parts.sort (· ≥ ·)).length) →
    Multiplicative (ZMod (p ^ (lam.parts.sort (· ≥ ·))[i]))

instance (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Nat.Partition k) :
    CommGroup (ModelGrp p lam) := by
  unfold ModelGrp
  infer_instance

instance (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Nat.Partition k) :
    Fintype (ModelGrp p lam) := by
  unfold ModelGrp
  haveI : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ (lam.parts.sort (· ≥ ·))[i]) :=
    fun i => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  infer_instance

lemma card_modelGrp (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Nat.Partition k) :
    Nat.card (ModelGrp p lam) = p ^ k := by
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ (lam.parts.sort (· ≥ ·))[i]) :=
    fun i => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ModelGrp
  rw [Nat.card_pi]
  have h1 : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      Nat.card (Multiplicative (ZMod (p ^ (lam.parts.sort (· ≥ ·))[i]))) =
        p ^ (lam.parts.sort (· ≥ ·))[i] := fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp_rw [Fin.getElem_fin]
  rw [Fin.sum_univ_getElem]
  have hperm : (lam.parts.sort (· ≥ ·) : Multiset ℕ) = lam.parts := Multiset.sort_eq _ _
  have hsum : (lam.parts.sort (· ≥ ·)).sum = lam.parts.sum := by
    rw [← Multiset.sum_coe, hperm]
  rw [hsum, lam.parts_sum]

lemma isPGroup_modelGrp (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Nat.Partition k) :
    IsPGroup p (ModelGrp p lam) :=
  IsPGroup.of_card (card_modelGrp p lam)

private lemma list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨Equiv.ofBijective (Fin.cases 0 (fun i => (σ i).succ))
      ⟨fun a b hab => by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
            simp only [Fin.cases_zero, Fin.cases_succ] at hab
            exact absurd hab.symm (Fin.succ_ne_zero _)
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            simp only [Fin.cases_zero, Fin.cases_succ] at hab
            exact absurd hab (Fin.succ_ne_zero _)
          | succ b' =>
            simp only [Fin.cases_succ] at hab
            exact congrArg Fin.succ (σ.injective (Fin.succ_injective _ hab)),
       fun j => Fin.cases ⟨0, rfl⟩ (fun j' => ⟨(σ.symm j').succ, by simp⟩) j⟩, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' =>
      simpa [Equiv.ofBijective] using hσ i'
  | @swap x y l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap i0 i1, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h0 : (⟨0, hn⟩ : Fin (l.length + 2)) = i0 := rfl
      simp only [Fin.getElem_fin, h0, Equiv.swap_apply_left]; rfl
    | 1 =>
      have h1 : (⟨1, hn⟩ : Fin (l.length + 2)) = i1 := rfl
      simp only [Fin.getElem_fin, h1, Equiv.swap_apply_right]; rfl
    | n + 2 =>
      have hne0 : (⟨n + 2, hn⟩ : Fin (l.length + 2)) ≠ i0 := by
        intro h; have h' : n + 2 = 0 := congrArg Fin.val h; omega
      have hne1 : (⟨n + 2, hn⟩ : Fin (l.length + 2)) ≠ i1 := by
        intro h; have h' : n + 2 = 1 := congrArg Fin.val h; omega
      simp only [Fin.getElem_fin, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

lemma exists_iso_modelGrp {p k : ℕ} [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hcard : Nat.card G = p ^ k) :
    ∃ lam : Nat.Partition k, Nonempty (G ≃* ModelGrp p lam) := by
  obtain ⟨ι, hfin, n, hn1, ⟨eG⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  letI : Fintype ι := hfin
  have : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn1 i; omega⟩
  have hprod : ∏ i : ι, n i = p ^ k := by
    have h1 := Nat.card_congr eG.toEquiv
    rw [hcard, Nat.card_pi] at h1
    have h2 : ∀ i : ι, Nat.card (Multiplicative (ZMod (n i))) = n i := fun i => by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    simp_rw [h2] at h1
    exact h1.symm
  have hpow : ∀ i : ι, ∃ e : ℕ, 0 < e ∧ n i = p ^ e := by
    intro i
    have hdvd : n i ∣ p ^ k := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
    have hpos : 0 < e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he
      have := hn1 i
      omega
    exact ⟨e, hpos, he⟩
  choose e he_pos he_eq using hpow
  have hsum : ∑ i : ι, e i = k := by
    have h1 : p ^ (∑ i : ι, e i) = p ^ k := by
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [← he_eq] using hprod
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h1
  let lam : Nat.Partition k :=
    { parts := Finset.univ.val.map e
      parts_pos := fun hx => by
        rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact he_pos i
      parts_sum := hsum }
  refine ⟨lam, ?_⟩
  let L₁ : List ι := Finset.univ.toList
  have hperm1 : (L₁.map e : Multiset ℕ) = lam.parts := by
    dsimp only [L₁, lam]
    rw [← Multiset.map_coe, Finset.coe_toList]
  have hperm2 : (lam.parts.sort (· ≥ ·) : Multiset ℕ) = lam.parts := Multiset.sort_eq _ _
  have hlistPerm : (L₁.map e).Perm (lam.parts.sort (· ≥ ·)) :=
    Multiset.coe_eq_coe.mp (hperm1.trans hperm2.symm)
  obtain ⟨σ, hσ⟩ := list_perm_exists_equiv hlistPerm
  have hL1_nodup : L₁.Nodup := Finset.nodup_toList Finset.univ
  let e₀ : Fin L₁.length ≃ ι :=
    Equiv.ofBijective (fun i : Fin L₁.length => L₁[i])
      ⟨fun i j hij => List.nodup_iff_injective_getElem.mp hL1_nodup hij,
        fun x => by
          have hx : x ∈ L₁ := Finset.mem_toList.mpr (Finset.mem_univ x)
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
          exact ⟨⟨m, hm⟩, rfl⟩⟩
  let eι : ι ≃ Fin (L₁.map e).length := e₀.symm.trans (finCongr (List.length_map e).symm)
  let eIdx : ι ≃ Fin (lam.parts.sort (· ≥ ·)).length := eι.trans σ
  have hmatch : ∀ i : ι, n i = p ^ (lam.parts.sort (· ≥ ·))[eIdx i] := by
    intro i
    rw [he_eq i]
    congr 1
    have h1 := hσ (eι i)
    simp only [Fin.getElem_fin, List.getElem_map] at h1
    change e i = (lam.parts.sort (· ≥ ·))[σ (eι i)]
    rw [Fin.getElem_fin, ← h1]
    congr 1
    have h2 : L₁[(eι i).val]'(by have := (eι i).isLt; simpa using this) = i := by
      change e₀ (e₀.symm i) = i
      exact e₀.apply_symm_apply i
    exact h2.symm
  have hmatch' : ∀ j : Fin (lam.parts.sort (· ≥ ·)).length,
      n (eIdx.symm j) = p ^ (lam.parts.sort (· ≥ ·))[j] := fun j => by
    simpa [Equiv.apply_symm_apply] using hmatch (eIdx.symm j)
  let ePi : ((i : ι) → Multiplicative (ZMod (n i))) ≃* ModelGrp p lam :=
    { toFun := fun f j =>
        Multiplicative.ofAdd ((ZMod.castHom (dvd_of_eq (hmatch' j).symm) _
          (Multiplicative.toAdd (f (eIdx.symm j)))))
      invFun := fun g i =>
        Multiplicative.ofAdd ((ZMod.castHom (dvd_of_eq (hmatch i)) _
          (Multiplicative.toAdd (g (eIdx i)))))
      left_inv := fun f => by
        funext i
        dsimp only
        have hcast : ∀ {a b : ℕ} (h : a = b) (x : ZMod a),
            ZMod.castHom (dvd_of_eq h) (ZMod a) (ZMod.castHom (dvd_of_eq h.symm) (ZMod b) x) = x := by
          rintro a _ rfl x; simp
        have hidx : eIdx.symm (eIdx i) = i := eIdx.symm_apply_apply i
        have h1 : ∀ {j : ι} (hj : j = i) (h1 : n j = p ^ (lam.parts.sort (· ≥ ·))[eIdx i]),
            ZMod.castHom (dvd_of_eq (hmatch i)) (ZMod (n i))
              (ZMod.castHom (dvd_of_eq h1.symm) _ (Multiplicative.toAdd (f j))) =
            Multiplicative.toAdd (f i) := by
          rintro j rfl h1
          exact hcast (hmatch j) (Multiplicative.toAdd (f j))
        exact congrArg Multiplicative.ofAdd (h1 hidx (hmatch' (eIdx i)))
      right_inv := fun g => by
        funext j
        dsimp only
        have hcast : ∀ {a b : ℕ} (h : a = b) (x : ZMod b),
            ZMod.castHom (dvd_of_eq h.symm) (ZMod b) (ZMod.castHom (dvd_of_eq h) (ZMod a) x) = x := by
          rintro a _ rfl x; simp
        have hidx : eIdx (eIdx.symm j) = j := eIdx.apply_symm_apply j
        have h1 : ∀ {k : Fin (lam.parts.sort (· ≥ ·)).length} (hk : k = j)
            (h1 : n (eIdx.symm j) = p ^ (lam.parts.sort (· ≥ ·))[k]),
            ZMod.castHom (dvd_of_eq (hmatch' j).symm) (ZMod (p ^ (lam.parts.sort (· ≥ ·))[j]))
              (ZMod.castHom (dvd_of_eq h1) _ (Multiplicative.toAdd (g k))) =
            Multiplicative.toAdd (g j) := by
          rintro k rfl h1
          exact hcast (hmatch' k) (Multiplicative.toAdd (g k))
        exact congrArg Multiplicative.ofAdd (h1 hidx (hmatch (eIdx.symm j)))
      map_mul' := fun f₁ f₂ => by
        funext j
        dsimp only [Pi.mul_apply]
        rw [toAdd_mul, map_add]
        rfl }
  exact ⟨eG.trans ePi⟩

def isoSetoid (p k : ℕ) [Fact p.Prime] : Setoid (Nat.Partition k) where
  r lam mu := Nonempty (ModelGrp p lam ≃* ModelGrp p mu)
  iseqv :=
    ⟨fun lam => ⟨MulEquiv.refl _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

def PClass (p k : ℕ) [Fact p.Prime] : Type := Quotient (isoSetoid p k)

noncomputable instance (p k : ℕ) [Fact p.Prime] : Fintype (PClass p k) := by
  unfold PClass
  infer_instance

noncomputable def repGrp {p k : ℕ} [Fact p.Prime] (c : PClass p k) : Type :=
  ModelGrp p (Quotient.out c)

noncomputable instance {p k : ℕ} [Fact p.Prime] (c : PClass p k) : CommGroup (repGrp c) := by
  unfold repGrp; infer_instance

noncomputable instance {p k : ℕ} [Fact p.Prime] (c : PClass p k) : Fintype (repGrp c) := by
  unfold repGrp; infer_instance

lemma card_repGrp {p k : ℕ} [Fact p.Prime] (c : PClass p k) :
    Nat.card (repGrp c) = p ^ k :=
  card_modelGrp p (Quotient.out c)

lemma isPGroup_repGrp {p k : ℕ} [Fact p.Prime] (c : PClass p k) :
    IsPGroup p (repGrp c) :=
  isPGroup_modelGrp p (Quotient.out c)

lemma existsUnique_repGrp {p k : ℕ} [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hcard : Nat.card G = p ^ k) :
    ∃! c : PClass p k, Nonempty (G ≃* repGrp c) := by
  obtain ⟨lam, ⟨e⟩⟩ := exists_iso_modelGrp (p := p) (k := k) G hcard
  let c : PClass p k := Quotient.mk (isoSetoid p k) lam
  have hrel : (isoSetoid p k).r lam (Quotient.out c) :=
    Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨eout⟩ := hrel
  refine ⟨c, ⟨e.trans eout⟩, fun c' ⟨e'⟩ => ?_⟩
  have hrr : (isoSetoid p k).r (Quotient.out c') (Quotient.out c) :=
    ⟨e'.symm.trans (e.trans eout)⟩
  rw [← Quotient.out_eq c', ← Quotient.out_eq c]
  exact Quotient.sound hrr

lemma repGrp_iso_iff_eq {p k : ℕ} [Fact p.Prime] (c₁ c₂ : PClass p k) :
    Nonempty (repGrp c₁ ≃* repGrp c₂) ↔ c₁ = c₂ := by
  constructor
  · intro h
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound h
  · rintro rfl
    exact ⟨MulEquiv.refl _⟩

lemma exists_max_factor_decomp {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (G : Type*) [CommGroup G] [Finite G] (hcard : Nat.card G = p ^ k) :
    ∃ (m : ℕ) (H : Type) (_ : CommGroup H) (_ : Fintype H),
      1 ≤ m ∧ m ≤ k ∧
      Nat.card H = p ^ (k - m) ∧
      (∀ x : G, x ^ (p ^ m) = 1) ∧
      (∃ x : G, orderOf x = p ^ m) ∧
      Nonempty (G ≃* Multiplicative (ZMod (p ^ m)) × H) := by
  obtain ⟨lam, ⟨eG⟩⟩ := exists_iso_modelGrp (p := p) (k := k) G hcard
  let L := lam.parts.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = lam.parts := Multiset.sort_eq _ _
  have hL_sum : L.sum = k := by
    rw [← Multiset.sum_coe, hL_perm, lam.parts_sum]
  have hL_pos : ∀ i : Fin L.length, 1 ≤ L[i] := fun i => by
    have hmem : L[i] ∈ (L : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem i.isLt)
    rw [hL_perm] at hmem
    exact lam.parts_pos hmem
  have hL_ne : 0 < L.length := by
    by_contra h0
    have hl0 : L.length = 0 := by omega
    have : L = [] := List.eq_nil_of_length_eq_zero hl0
    rw [this] at hL_sum
    simp at hL_sum
    omega
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin L.length)) (fun i => L[i])
      ⟨⟨0, hL_ne⟩, Finset.mem_univ _⟩
  let m : ℕ := L[i₀]
  have hm1 : 1 ≤ m := hL_pos i₀
  have hmk : m ≤ k := by
    have h1 : m ≤ ∑ i : Fin L.length, L[i] :=
      Finset.single_le_sum (f := fun i : Fin L.length => L[i]) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i₀)
    simp_rw [Fin.getElem_fin] at h1
    rwa [Fin.sum_univ_getElem, hL_sum] at h1
  let H : Type := (j : {i : Fin L.length // i ≠ i₀}) → Multiplicative (ZMod (p ^ L[j.1]))
  have : ∀ i : Fin L.length, NeZero (p ^ L[i]) :=
    fun i => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hH_card : Nat.card H = p ^ (k - m) := by
    unfold H
    rw [Nat.card_pi]
    have h1 : ∀ j : {i : Fin L.length // i ≠ i₀},
        Nat.card (Multiplicative (ZMod (p ^ L[j.1]))) = p ^ L[j.1] := fun j => by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    simp_rw [h1, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin L.length))
      (fun i => L[i]) (Finset.mem_univ i₀)
    have hsum_all : ∑ i : Fin L.length, L[i] = k := by
      simp_rw [Fin.getElem_fin]; rw [Fin.sum_univ_getElem, hL_sum]
    have hsub_eq : ∑ j : {i : Fin L.length // i ≠ i₀}, L[j.1] =
        ∑ i ∈ Finset.univ.erase i₀, L[i] := by
      refine Finset.sum_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub_eq]
    dsimp only [m]
    omega
  let eSplit : ModelGrp p lam ≃* Multiplicative (ZMod (p ^ m)) × H :=
    { toFun := fun f => (f i₀, fun j => f j.1)
      invFun := fun p i => if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (by simp) (funext fun j => by simp [j.2])
      map_mul' := fun _ _ => rfl }
  have hall_pow : ∀ x : G, x ^ (p ^ m) = 1 := by
    intro x
    apply eG.injective
    rw [map_pow, map_one]
    funext i
    have hle : L[i] ≤ m := hi₀_max i (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := pow_dvd_pow p hle
    change (eG x i) ^ (p ^ m) = 1
    have hord : (eG x i) ^ (p ^ L[i]) = 1 := by
      change (p ^ L[i]) • Multiplicative.toAdd (eG x i) = 0
      simp
    rw [ht, pow_mul, hord, one_pow]
  have hex_ord : ∃ x : G, orderOf x = p ^ m := by
    let g₁ : Multiplicative (ZMod (p ^ m)) := Multiplicative.ofAdd (1 : ZMod (p ^ m))
    let x : G := eG.symm (eSplit.symm (g₁, 1))
    refine ⟨x, ?_⟩
    have h1 : orderOf x = orderOf (g₁, (1 : H)) := by
      have hinj := orderOf_injective (eG.trans eSplit).toMonoidHom (eG.trans eSplit).injective x
      simpa [x] using hinj.symm
    rw [h1, orderOf_eq_iff (pow_pos (Fact.out : p.Prime).pos m)]
    refine ⟨?_, fun n hlt hn hpow => ?_⟩
    · refine Prod.ext ?_ (by simp)
      change (p ^ m) • (1 : ZMod (p ^ m)) = 0
      simp
    · have hfst : g₁ ^ n = 1 := congrArg Prod.fst hpow
      have h0 : (n : ZMod (p ^ m)) = 0 := by
        change n • (1 : ZMod (p ^ m)) = 0 at hfst
        simpa using hfst
      have hdvd : p ^ m ∣ n := (ZMod.natCast_eq_zero_iff n (p ^ m)).mp h0
      exact absurd (Nat.le_of_dvd hn hdvd) (not_le_of_gt hlt)
  exact ⟨m, H, inferInstance, inferInstance, hm1, hmk, hH_card, hall_pow, hex_ord,
    ⟨eG.trans eSplit⟩⟩

lemma homCount_cyclic_of_pow_eq_one {p k m : ℕ} [Fact p.Prime]
    (P : Type*) [CommGroup P] [Finite P]
    (hcard : Nat.card P = p ^ k) (hpow : ∀ x : P, x ^ (p ^ m) = 1) :
    homCount P (Multiplicative (ZMod (p ^ m))) = p ^ k := by
  obtain ⟨lam, ⟨eP⟩⟩ := exists_iso_modelGrp (p := p) (k := k) P hcard
  rw [homCount_congr eP (MulEquiv.refl _)]
  let L := lam.parts.sort (· ≥ ·)
  have : ∀ i : Fin L.length, NeZero (p ^ L[i]) :=
    fun i => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hle : ∀ i : Fin L.length, L[i] ≤ m := by
    intro i
    let g : ModelGrp p lam := Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ L[i])))
    have hg : g ^ (p ^ m) = 1 := by
      have := congrArg eP (hpow (eP.symm g))
      simpa using this
    have hi : (Multiplicative.ofAdd (1 : ZMod (p ^ L[i]))) ^ (p ^ m) = 1 := by
      have h1 := congrFun hg i
      change (g i) ^ (p ^ m) = 1 at h1
      simpa [g] using h1
    have h0 : ((p ^ m : ℕ) : ZMod (p ^ L[i])) = 0 := by
      change (p ^ m) • (1 : ZMod (p ^ L[i])) = 0 at hi
      simpa using hi
    have hdvd : p ^ L[i] ∣ p ^ m := (ZMod.natCast_eq_zero_iff (p ^ m) (p ^ L[i])).mp h0
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
  unfold ModelGrp
  rw [homCount_pi_left]
  have hfac : ∀ i : Fin L.length,
      homCount (Multiplicative (ZMod (p ^ L[i]))) (Multiplicative (ZMod (p ^ m))) = p ^ L[i] :=
    fun i => homCount_zmod_zmod (pow_pos (Fact.out : p.Prime).pos _)
      (pow_pos (Fact.out : p.Prime).pos _) (pow_dvd_pow p (hle i))
  change (∏ i : Fin L.length,
      homCount (Multiplicative (ZMod (p ^ L[i]))) (Multiplicative (ZMod (p ^ m)))) = p ^ k
  simp_rw [hfac]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hperm : (L : Multiset ℕ) = lam.parts := Multiset.sort_eq _ _
  have hsum : ∑ i : Fin L.length, L[i.val] = L.sum := Fin.sum_univ_getElem L
  exact hsum.trans ((Multiset.sum_coe L).symm.trans (by rw [hperm, lam.parts_sum]))

/- ### Section 4: Interpolation of indicators by lower-order surjection counts -/

def lowerSpan (p k : ℕ) [Fact p.Prime] : Submodule ℝ (PClass p k → ℝ) :=
  Submodule.span ℝ {f : PClass p k → ℝ |
    ∃ (b : ℕ) (B : PClass p b), b < k ∧ ∀ c : PClass p k, f c = (surCount (repGrp c) (repGrp B) : ℝ)}

lemma surCount_mem_lowerSpan {p k : ℕ} [Fact p.Prime] (B : Type*) [CommGroup B] [Finite B]
    (b : ℕ) (hBcard : Nat.card B = p ^ b) (hb : b < k) :
    (fun c : PClass p k => (surCount (repGrp c) B : ℝ)) ∈ lowerSpan p k := by
  obtain ⟨cB, ⟨eB⟩, -⟩ := existsUnique_repGrp (p := p) (k := b) B hBcard
  apply Submodule.subset_span
  refine ⟨b, cB, hb, fun c => ?_⟩
  exact congrArg Nat.cast (surCount_congr (MulEquiv.refl (repGrp c)) eB)

lemma homCount_mem_lowerSpan {p k : ℕ} [Fact p.Prime] (H : Type*) [CommGroup H] [Finite H]
    (b : ℕ) (hHcard : Nat.card H = p ^ b) (hb : b < k) :
    (fun c : PClass p k => (homCount (repGrp c) H : ℝ)) ∈ lowerSpan p k := by
  haveI : Fintype H := Fintype.ofFinite H
  have heq : (fun c : PClass p k => (homCount (repGrp c) H : ℝ)) =
      ∑ K : Subgroup H, fun c : PClass p k => (surCount (repGrp c) K : ℝ) := by
    funext c
    rw [Finset.sum_apply, homCount_eq_sum_surCount, Nat.cast_sum]
  rw [heq]
  refine Submodule.sum_mem _ fun K _ => ?_
  have hKdvd : Nat.card K ∣ p ^ b := by
    rw [← hHcard]
    exact Subgroup.card_subgroup_dvd_card K
  obtain ⟨bK, hbK_le, hKcard⟩ := (Nat.dvd_prime_pow Fact.out).mp hKdvd
  exact surCount_mem_lowerSpan K bK hKcard (lt_of_le_of_lt hbK_le hb)

noncomputable def expLog {p k : ℕ} [Fact p.Prime] (c : PClass p k) : ℕ :=
  (Monoid.exponent (repGrp c)).factorization p

lemma pow_expLog_eq_one {p k : ℕ} [Fact p.Prime] (c : PClass p k) (x : repGrp c) :
    x ^ (p ^ expLog c) = 1 := by
  have hexp : ∃ e : ℕ, Monoid.exponent (repGrp c) = p ^ e :=
    (isPGroup_iff_exponent_eq_pow (p := p)).mp (isPGroup_repGrp c)
  obtain ⟨e, he⟩ := hexp
  have heq : expLog c = e := by
    unfold expLog
    rw [he, Nat.factorization_pow_self Fact.out]
  rw [heq, ← he]
  exact Monoid.pow_exponent_eq_one x

lemma expLog_eq_of_max {p k m : ℕ} [Fact p.Prime] (c : PClass p k)
    (hall : ∀ x : repGrp c, x ^ (p ^ m) = 1)
    (hex : ∃ x : repGrp c, orderOf x = p ^ m) :
    expLog c = m := by
  have hdvd1 : Monoid.exponent (repGrp c) ∣ p ^ m :=
    Monoid.exponent_dvd.mpr (fun x => orderOf_dvd_iff_pow_eq_one.mpr (hall x))
  obtain ⟨x, hx⟩ := hex
  have hdvd2 : p ^ m ∣ Monoid.exponent (repGrp c) := hx ▸ Monoid.order_dvd_exponent x
  have heq : Monoid.exponent (repGrp c) = p ^ m := Nat.dvd_antisymm hdvd1 hdvd2
  unfold expLog
  rw [heq, Nat.factorization_pow_self Fact.out]

lemma indicator_mem_lowerSpan {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ∀ c : PClass p k, (fun d : PClass p k => if d = c then (1 : ℝ) else 0) ∈ lowerSpan p k := by
  have haux : ∀ t : ℕ, ∀ c : PClass p k, k - expLog c ≤ t →
      (fun d : PClass p k => if d = c then (1 : ℝ) else 0) ∈ lowerSpan p k := by
    intro t
    induction t with
    | zero =>
      intro c hc
      obtain ⟨m, H, _, _, hm1, hmk, hHcard, hall, hex, ⟨eGH⟩⟩ :=
        exists_max_factor_decomp (p := p) (k := k) hk (repGrp c) (card_repGrp c)
      have hlog : expLog c = m := expLog_eq_of_max c hall hex
      have hmeq : m = k := by omega
      rw [hmeq] at hHcard eGH
      -- Here every d has expLog d ≤ k, so homCount (repGrp d) (repGrp c) = p^k * homCount (repGrp d) H
      have hhom_eq : (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) =
          ((p ^ k : ℕ) : ℝ) • (fun d : PClass p k => (homCount (repGrp d) H : ℝ)) := by
        funext d
        rw [Pi.smul_apply, smul_eq_mul, homCount_congr (MulEquiv.refl (repGrp d)) eGH,
          homCount_prod_right, Nat.cast_mul]
        have hpow_d : ∀ x : repGrp d, x ^ (p ^ k) = 1 := fun x => by
          rw [← card_repGrp d, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        rw [homCount_cyclic_of_pow_eq_one (repGrp d) (card_repGrp d) hpow_d]
      have hhom_mem : (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) ∈ lowerSpan p k := by
        rw [hhom_eq]
        exact Submodule.smul_mem _ _ (homCount_mem_lowerSpan H (k - k) hHcard (by omega))
      -- Peel proper subgroups of repGrp c
      have hsur_mem : (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) ∈ lowerSpan p k := by
        have hdecomp : (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) =
            (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) -
              ∑ K ∈ (Finset.univ : Finset (Subgroup (repGrp c))).erase ⊤,
                fun d : PClass p k => (surCount (repGrp d) K : ℝ) := by
          funext d
          rw [Pi.sub_apply, Finset.sum_apply, homCount_eq_sum_surCount, Nat.cast_sum]
          have hadd := Finset.add_sum_erase (Finset.univ : Finset (Subgroup (repGrp c)))
            (fun K : Subgroup (repGrp c) => (surCount (repGrp d) K : ℝ)) (Finset.mem_univ ⊤)
          have htop : surCount (repGrp d) (⊤ : Subgroup (repGrp c)) =
              surCount (repGrp d) (repGrp c) :=
            surCount_congr (MulEquiv.refl _) Subgroup.topEquiv
          linarith [congrArg (Nat.cast (R := ℝ)) htop]
        rw [hdecomp]
        refine Submodule.sub_mem _ hhom_mem (Submodule.sum_mem _ fun K hK => ?_)
        have hKne : K ≠ ⊤ := (Finset.mem_erase.mp hK).1
        have hKdvd : Nat.card K ∣ p ^ k := by
          rw [← card_repGrp c]
          exact Subgroup.card_subgroup_dvd_card K
        obtain ⟨bK, hbK_le, hKcard⟩ := (Nat.dvd_prime_pow Fact.out).mp hKdvd
        have hbK_lt : bK < k := by
          by_contra hge
          have hbeq : bK = k := by omega
          rw [hbeq, ← card_repGrp c] at hKcard
          exact hKne (Subgroup.eq_top_of_card_eq K hKcard)
        exact surCount_mem_lowerSpan K bK hKcard hbK_lt
      have haut_pos : (0 : ℝ) < (Nat.card (repGrp c ≃* repGrp c) : ℝ) := by
        have : Nonempty (repGrp c ≃* repGrp c) := ⟨MulEquiv.refl _⟩
        exact Nat.cast_pos.mpr Nat.card_pos
      have hind_eq : (fun d : PClass p k => if d = c then (1 : ℝ) else 0) =
          ((Nat.card (repGrp c ≃* repGrp c) : ℝ)⁻¹) •
            (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) := by
        funext d
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hdc : d = c
        · subst hdc
          rw [if_pos rfl, surCount_eq_aut_of_iso (MulEquiv.refl _), inv_mul_cancel₀ haut_pos.ne']
        · rw [if_neg hdc, surCount_eq_zero_of_not_iso ((card_repGrp d).trans (card_repGrp c).symm)
            ⟨fun e => hdc ((repGrp_iso_iff_eq d c).mp ⟨e⟩)⟩, Nat.cast_zero, mul_zero]
      rw [hind_eq]
      exact Submodule.smul_mem _ _ hsur_mem
    | succ t ih =>
      intro c hc
      obtain ⟨m, H, _, _, hm1, hmk, hHcard, hall, hex, ⟨eGH⟩⟩ :=
        exists_max_factor_decomp (p := p) (k := k) hk (repGrp c) (card_repGrp c)
      have hlog : expLog c = m := expLog_eq_of_max c hall hex
      let diff : PClass p k → ℝ := fun d =>
        (homCount (repGrp d) (repGrp c) : ℝ) - ((p ^ k : ℕ) : ℝ) * (homCount (repGrp d) H : ℝ)
      have hdiff_zero : ∀ d : PClass p k, expLog d ≤ m → diff d = 0 := by
        intro d hd
        dsimp only [diff]
        rw [homCount_congr (MulEquiv.refl (repGrp d)) eGH, homCount_prod_right, Nat.cast_mul]
        have hpow_d : ∀ x : repGrp d, x ^ (p ^ m) = 1 := fun x => by
          obtain ⟨q, hq⟩ := pow_dvd_pow p hd
          rw [hq, pow_mul, pow_expLog_eq_one d x, one_pow]
        rw [homCount_cyclic_of_pow_eq_one (repGrp d) (card_repGrp d) hpow_d, sub_self]
      have hdiff_mem : diff ∈ lowerSpan p k := by
        have hsum_eq : diff =
            ∑ d ∈ Finset.univ.filter (fun d : PClass p k => m < expLog d),
              diff d • (fun x : PClass p k => if x = d then (1 : ℝ) else 0) := by
          funext x
          rw [Finset.sum_apply]
          by_cases hx : m < expLog x
          · rw [Finset.sum_eq_single x]
            · simp
            · intro d _ hdx; simp [Ne.symm hdx]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) hnot
          · rw [hdiff_zero x (by omega)]
            symm
            refine Finset.sum_eq_zero fun d hd => ?_
            have hmd : m < expLog d := (Finset.mem_filter.mp hd).2
            have hxd : x ≠ d := fun h => hx (h ▸ hmd)
            simp [hxd]
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun d hd => ?_
        have hmd : m < expLog d := (Finset.mem_filter.mp hd).2
        refine Submodule.smul_mem _ _ (ih d (by omega))
      have hhom_H : (fun d : PClass p k => ((p ^ k : ℕ) : ℝ) * (homCount (repGrp d) H : ℝ)) ∈
          lowerSpan p k := by
        have : (fun d : PClass p k => ((p ^ k : ℕ) : ℝ) * (homCount (repGrp d) H : ℝ)) =
            ((p ^ k : ℕ) : ℝ) • (fun d : PClass p k => (homCount (repGrp d) H : ℝ)) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ (homCount_mem_lowerSpan H (k - m) hHcard (by omega))
      have hhom_mem : (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) ∈ lowerSpan p k := by
        have heq : (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) =
            diff + (fun d : PClass p k => ((p ^ k : ℕ) : ℝ) * (homCount (repGrp d) H : ℝ)) := by
          funext d; dsimp only [diff, Pi.add_apply]; ring
        rw [heq]
        exact Submodule.add_mem _ hdiff_mem hhom_H
      have hsur_mem : (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) ∈ lowerSpan p k := by
        have hdecomp : (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) =
            (fun d : PClass p k => (homCount (repGrp d) (repGrp c) : ℝ)) -
              ∑ K ∈ (Finset.univ : Finset (Subgroup (repGrp c))).erase ⊤,
                fun d : PClass p k => (surCount (repGrp d) K : ℝ) := by
          funext d
          rw [Pi.sub_apply, Finset.sum_apply, homCount_eq_sum_surCount, Nat.cast_sum]
          have hadd := Finset.add_sum_erase (Finset.univ : Finset (Subgroup (repGrp c)))
            (fun K : Subgroup (repGrp c) => (surCount (repGrp d) K : ℝ)) (Finset.mem_univ ⊤)
          have htop : surCount (repGrp d) (⊤ : Subgroup (repGrp c)) =
              surCount (repGrp d) (repGrp c) :=
            surCount_congr (MulEquiv.refl _) Subgroup.topEquiv
          linarith [congrArg (Nat.cast (R := ℝ)) htop]
        rw [hdecomp]
        refine Submodule.sub_mem _ hhom_mem (Submodule.sum_mem _ fun K hK => ?_)
        have hKne : K ≠ ⊤ := (Finset.mem_erase.mp hK).1
        have hKdvd : Nat.card K ∣ p ^ k := by
          rw [← card_repGrp c]
          exact Subgroup.card_subgroup_dvd_card K
        obtain ⟨bK, hbK_le, hKcard⟩ := (Nat.dvd_prime_pow Fact.out).mp hKdvd
        have hbK_lt : bK < k := by
          by_contra hge
          have hbeq : bK = k := by omega
          rw [hbeq, ← card_repGrp c] at hKcard
          exact hKne (Subgroup.eq_top_of_card_eq K hKcard)
        exact surCount_mem_lowerSpan K bK hKcard hbK_lt
      have haut_pos : (0 : ℝ) < (Nat.card (repGrp c ≃* repGrp c) : ℝ) := by
        have : Nonempty (repGrp c ≃* repGrp c) := ⟨MulEquiv.refl _⟩
        exact Nat.cast_pos.mpr Nat.card_pos
      have hind_eq : (fun d : PClass p k => if d = c then (1 : ℝ) else 0) =
          ((Nat.card (repGrp c ≃* repGrp c) : ℝ)⁻¹) •
            (fun d : PClass p k => (surCount (repGrp d) (repGrp c) : ℝ)) := by
        funext d
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hdc : d = c
        · subst hdc
          rw [if_pos rfl, surCount_eq_aut_of_iso (MulEquiv.refl _), inv_mul_cancel₀ haut_pos.ne']
        · rw [if_neg hdc, surCount_eq_zero_of_not_iso ((card_repGrp d).trans (card_repGrp c).symm)
            ⟨fun e => hdc ((repGrp_iso_iff_eq d c).mp ⟨e⟩)⟩, Nat.cast_zero, mul_zero]
      rw [hind_eq]
      exact Submodule.smul_mem _ _ hsur_mem
  intro c
  exact haux k c (Nat.sub_le k _)

/- ### Section 5: Symmetric 2-cocycles and `|H^2_ab(B, K)| = |Hom(B, K)|` -/

def SymCocycle (B K : Type*) [AddCommGroup B] [AddCommGroup K] : AddSubgroup (B × B → K) where
  carrier := {c | c (0, 0) = 0 ∧ (∀ x y, c (x, y) = c (y, x)) ∧
    ∀ x y z, c (y, z) + c (x, y + z) = c (x + y, z) + c (x, y)}
  zero_mem' := ⟨rfl, fun _ _ => rfl, fun _ _ _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1],
    fun x y => by simp [ha.2.1 x y, hb.2.1 x y],
    fun x y z => by
      have h1 := ha.2.2 x y z
      have h2 := hb.2.2 x y z
      simp only [Pi.add_apply]
      calc
        a (y, z) + b (y, z) + (a (x, y + z) + b (x, y + z))
            = (a (y, z) + a (x, y + z)) + (b (y, z) + b (x, y + z)) := by abel
        _ = (a (x + y, z) + a (x, y)) + (b (x + y, z) + b (x, y)) := by rw [h1, h2]
        _ = a (x + y, z) + b (x + y, z) + (a (x, y) + b (x, y)) := by abel⟩
  neg_mem' := fun {a} ha => ⟨by simp [ha.1],
    fun x y => by simp [ha.2.1 x y],
    fun x y z => by
      have h1 := ha.2.2 x y z
      simp only [Pi.neg_apply]
      calc
        -a (y, z) + -a (x, y + z) = -(a (y, z) + a (x, y + z)) := by abel
        _ = -(a (x + y, z) + a (x, y)) := by rw [h1]
        _ = -a (x + y, z) + -a (x, y) := by abel⟩

lemma symCocycle_zero_left {B K : Type*} [AddCommGroup B] [AddCommGroup K]
    (c : SymCocycle B K) (y : B) : c.1 (0, y) = 0 := by
  have h := c.2.2.2 0 0 y
  simp only [zero_add, c.2.1] at h
  exact add_left_cancel h

lemma symCocycle_zero_right {B K : Type*} [AddCommGroup B] [AddCommGroup K]
    (c : SymCocycle B K) (x : B) : c.1 (x, 0) = 0 := by
  rw [c.2.2.1, symCocycle_zero_left]

def ZeroMap (B K : Type*) [AddCommGroup B] [AddCommGroup K] : AddSubgroup (B → K) where
  carrier := {h | h 0 = 0}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb => show a 0 + b 0 = 0 by rw [ha, hb, add_zero]
  neg_mem' := fun {a} ha => show -a 0 = 0 by rw [ha, neg_zero]

def coboundary (B K : Type*) [AddCommGroup B] [AddCommGroup K] :
    ZeroMap B K →+ SymCocycle B K where
  toFun h := ⟨fun p => h.1 p.1 + h.1 p.2 - h.1 (p.1 + p.2),
    ⟨show h.1 0 + h.1 0 - h.1 (0 + 0) = 0 by rw [add_zero, h.2, add_zero, sub_self],
     fun x y => by dsimp only; rw [add_comm (h.1 x), add_comm x y],
     fun x y z => by dsimp only; rw [add_assoc x y z]; abel⟩⟩
  map_zero' := by ext p; simp
  map_add' := fun h₁ h₂ => by ext p; simp only [AddSubgroup.coe_add, Pi.add_apply]; abel

abbrev H2Ab (B K : Type*) [AddCommGroup B] [AddCommGroup K] : Type _ :=
  SymCocycle B K ⧸ (coboundary B K).range

lemma card_zeroMap (B K : Type*) [AddCommGroup B] [AddCommGroup K] [Finite B] [Finite K] :
    Nat.card (ZeroMap B K) = Nat.card K ^ (Nat.card B - 1) := by
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Fintype K := Fintype.ofFinite K
  let e : ZeroMap B K ≃ ({b : B // b ≠ 0} → K) :=
    { toFun := fun h b => h.1 b.1
      invFun := fun f => ⟨fun b => if hb : b = 0 then 0 else f ⟨b, hb⟩,
        show (if hb : (0 : B) = 0 then 0 else f ⟨0, hb⟩) = 0 by simp⟩
      left_inv := fun h => Subtype.ext (funext fun b => by
        by_cases hb : b = 0
        · subst hb; simp [show h.1 0 = 0 from h.2]
        · simp [hb])
      right_inv := fun f => funext fun b => by simp [b.2] }
  rw [Nat.card_congr e, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card]
  congr 1
  have h1 : Fintype.card {b : B // b = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl (p := fun b : B => b = 0), h1]

lemma card_coboundary_ker (B K : Type*) [AddCommGroup B] [AddCommGroup K] :
    Nat.card (coboundary B K).ker = Nat.card (B →+ K) := by
  refine Nat.card_congr
    { toFun := fun h =>
        { toFun := h.1.1
          map_zero' := h.1.2
          map_add' := fun x y => by
            have h0 : h.1.1 x + h.1.1 y - h.1.1 (x + y) = 0 :=
              congrFun (congrArg Subtype.val h.2) (x, y)
            exact (sub_eq_zero.mp h0).symm }
      invFun := fun f => ⟨⟨f, f.map_zero⟩, by
        ext ⟨x, y⟩
        change f x + f y - f (x + y) = 0
        rw [f.map_add, sub_self]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext rfl)
      right_inv := fun f => AddMonoidHom.ext fun _ => rfl }

lemma card_symCocycle_eq (B K : Type*) [AddCommGroup B] [AddCommGroup K] [Finite B] [Finite K] :
    Nat.card (SymCocycle B K) * Nat.card (B →+ K) =
      Nat.card (H2Ab B K) * Nat.card K ^ (Nat.card B - 1) := by
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Fintype K := Fintype.ofFinite K
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (coboundary B K).range.toSubgroup
  have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (coboundary B K)).toEquiv
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (coboundary B K).ker.toSubgroup
  change Nat.card (SymCocycle B K) = Nat.card (H2Ab B K) * Nat.card (coboundary B K).range at h1
  change Nat.card (ZeroMap B K) =
    Nat.card (ZeroMap B K ⧸ (coboundary B K).ker) * Nat.card (coboundary B K).ker at h3
  rw [h2, card_coboundary_ker, card_zeroMap] at h3
  calc
    Nat.card (SymCocycle B K) * Nat.card (B →+ K)
        = Nat.card (H2Ab B K) * (Nat.card (coboundary B K).range * Nat.card (B →+ K)) := by
          rw [h1, mul_assoc]
    _ = Nat.card (H2Ab B K) * Nat.card K ^ (Nat.card B - 1) := by rw [← h3]

def h2AbCongrLeft {B₁ B₂ K : Type*} [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup K]
    (e : B₁ ≃+ B₂) : H2Ab B₁ K ≃+ H2Ab B₂ K := by
  let pull : SymCocycle B₁ K ≃+ SymCocycle B₂ K :=
    { toFun := fun c => ⟨fun p => c.1 (e.symm p.1, e.symm p.2),
        ⟨show c.1 (e.symm 0, e.symm 0) = 0 by rw [map_zero, c.2.1],
         fun x y => c.2.2.1 _ _,
         fun x y z => by simpa [map_add] using c.2.2.2 (e.symm x) (e.symm y) (e.symm z)⟩⟩
      invFun := fun c => ⟨fun p => c.1 (e p.1, e p.2),
        ⟨show c.1 (e 0, e 0) = 0 by rw [map_zero, c.2.1],
         fun x y => c.2.2.1 _ _,
         fun x y z => by simpa [map_add] using c.2.2.2 (e x) (e y) (e z)⟩⟩
      left_inv := fun c => Subtype.ext (funext fun ⟨x, y⟩ => by simp)
      right_inv := fun c => Subtype.ext (funext fun ⟨x, y⟩ => by simp)
      map_add' := fun _ _ => rfl }
  refine QuotientAddGroup.congr (coboundary B₁ K).range (coboundary B₂ K).range pull ?_
  ext c
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨⟨fun b => h.1 (e.symm b), show h.1 (e.symm 0) = 0 by rw [map_zero]; exact h.2⟩, ?_⟩
    ext ⟨x, y⟩
    simp [pull, coboundary, map_add]
  · rintro ⟨h, rfl⟩
    refine ⟨coboundary B₁ K ⟨fun b => h.1 (e b), show h.1 (e 0) = 0 by rw [map_zero]; exact h.2⟩, ⟨_, rfl⟩, ?_⟩
    ext ⟨x, y⟩
    simp [pull, coboundary, map_add]

def h2AbProdLeft (B₁ B₂ K : Type*) [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup K] :
    H2Ab (B₁ × B₂) K ≃+ H2Ab B₁ K × H2Ab B₂ K := by
  let res₁ : SymCocycle (B₁ × B₂) K →+ SymCocycle B₁ K :=
    { toFun := fun c => ⟨fun p => c.1 ((p.1, 0), (p.2, 0)),
        ⟨c.2.1, fun x y => c.2.2.1 _ _, fun x y z => by simpa using c.2.2.2 (x, 0) (y, 0) (z, 0)⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let res₂ : SymCocycle (B₁ × B₂) K →+ SymCocycle B₂ K :=
    { toFun := fun c => ⟨fun p => c.1 ((0, p.1), (0, p.2)),
        ⟨c.2.1, fun x y => c.2.2.1 _ _, fun x y z => by simpa using c.2.2.2 (0, x) (0, y) (0, z)⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let merge : SymCocycle B₁ K × SymCocycle B₂ K →+ SymCocycle (B₁ × B₂) K :=
    { toFun := fun p => ⟨fun q => p.1.1 (q.1.1, q.2.1) + p.2.1 (q.1.2, q.2.2),
        ⟨by simp [p.1.2.1, p.2.2.1],
         fun x y => by dsimp only; rw [p.1.2.2.1, p.2.2.2.1],
         fun x y z => by
           have h1 := p.1.2.2.2 x.1 y.1 z.1
           have h2 := p.2.2.2.2 x.2 y.2 z.2
           simp only [Prod.fst_add, Prod.snd_add]
           calc
             p.1.1 (y.1, z.1) + p.2.1 (y.2, z.2) +
                 (p.1.1 (x.1, y.1 + z.1) + p.2.1 (x.2, y.2 + z.2))
                 = (p.1.1 (y.1, z.1) + p.1.1 (x.1, y.1 + z.1)) +
                   (p.2.1 (y.2, z.2) + p.2.1 (x.2, y.2 + z.2)) := by abel
             _ = (p.1.1 (x.1 + y.1, z.1) + p.1.1 (x.1, y.1)) +
                 (p.2.1 (x.2 + y.2, z.2) + p.2.1 (x.2, y.2)) := by rw [h1, h2]
             _ = p.1.1 (x.1 + y.1, z.1) + p.2.1 (x.2 + y.2, z.2) +
                 (p.1.1 (x.1, y.1) + p.2.1 (x.2, y.2)) := by abel⟩⟩
      map_zero' := by ext q; simp
      map_add' := fun p q => by
        ext r
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Pi.add_apply]
        abel }
  let toF : H2Ab (B₁ × B₂) K →+ H2Ab B₁ K × H2Ab B₂ K :=
    QuotientAddGroup.lift (coboundary (B₁ × B₂) K).range
      (((QuotientAddGroup.mk' _).comp res₁).prod ((QuotientAddGroup.mk' _).comp res₂))
      (fun c hc => by
        obtain ⟨h, rfl⟩ := hc
        ext
        · change QuotientAddGroup.mk (res₁ (coboundary (B₁ × B₂) K h)) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨⟨fun x => h.1 (x, 0), h.2⟩, by ext ⟨x, y⟩; simp [res₁, coboundary]⟩
        · change QuotientAddGroup.mk (res₂ (coboundary (B₁ × B₂) K h)) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨⟨fun y => h.1 (0, y), h.2⟩, by ext ⟨x, y⟩; simp [res₂, coboundary]⟩)
  let invF : H2Ab B₁ K × H2Ab B₂ K →+ H2Ab (B₁ × B₂) K :=
    (QuotientAddGroup.lift (coboundary B₁ K).range
      ((QuotientAddGroup.mk' _).comp (merge.comp (AddMonoidHom.inl _ _)))
      (fun c₁ hc₁ => by
        obtain ⟨h₁, rfl⟩ := hc₁
        change QuotientAddGroup.mk _ = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨⟨fun p => h₁.1 p.1, h₁.2⟩, by ext ⟨x, y⟩; simp [merge, coboundary]⟩)).coprod
    (QuotientAddGroup.lift (coboundary B₂ K).range
      ((QuotientAddGroup.mk' _).comp (merge.comp (AddMonoidHom.inr _ _)))
      (fun c₂ hc₂ => by
        obtain ⟨h₂, rfl⟩ := hc₂
        change QuotientAddGroup.mk _ = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨⟨fun p => h₂.1 p.2, h₂.2⟩, by ext ⟨x, y⟩; simp [merge, coboundary]⟩))
  refine
    { toFun := toF
      invFun := invF
      map_add' := toF.map_add
      left_inv := fun q => ?_
      right_inv := fun ⟨q₁, q₂⟩ => ?_ }
  · refine QuotientAddGroup.induction_on q fun c => ?_
    change invF (toF (QuotientAddGroup.mk c)) = QuotientAddGroup.mk c
    have h1 : invF (toF (QuotientAddGroup.mk c)) =
        QuotientAddGroup.mk (merge (res₁ c, res₂ c)) := by
      change QuotientAddGroup.mk (merge (res₁ c, 0)) +
          QuotientAddGroup.mk (merge (0, res₂ c)) = _
      rw [← QuotientAddGroup.mk_add, ← map_add]
      simp
    rw [h1, QuotientAddGroup.eq]
    let h : ZeroMap (B₁ × B₂) K :=
      ⟨fun p => -c.1 ((p.1, 0), (0, p.2)), show -c.1 (0, 0) = 0 by rw [c.2.1, neg_zero]⟩
    refine ⟨h, ?_⟩
    let c' : SymCocycle (B₁ × B₂) K := c - coboundary (B₁ × B₂) K h
    have hzR : ∀ x : B₁ × B₂, c.1 (x, (0, 0)) = 0 := symCocycle_zero_right c
    have hzL : ∀ y : B₁ × B₂, c.1 ((0, 0), y) = 0 := symCocycle_zero_left c
    have hc'_cross : ∀ (a : B₁) (b : B₂), c'.1 ((a, 0), (0, b)) = 0 := by
      intro a b
      change c.1 ((a, 0), (0, b)) -
        (-c.1 ((a, 0), (0, 0)) + -c.1 ((0, 0), (0, b)) - -c.1 ((a + 0, 0), (0, 0 + b))) = 0
      rw [add_zero, zero_add, hzR, hzL]
      abel
    have hc'_cross' : ∀ (a : B₁) (b : B₂), c'.1 ((0, b), (a, 0)) = 0 := fun a b => by
      rw [c'.2.2.1]; exact hc'_cross a b
    have hc'_step1 : ∀ (x₁ y₁ : B₁) (x₂ : B₂),
        c'.1 ((x₁, x₂), (y₁, 0)) = c'.1 ((x₁, 0), (y₁, 0)) := by
      intro x₁ y₁ x₂
      have e1 := c'.2.2.2 (x₁, 0) (0, x₂) (y₁, 0)
      have e2 := c'.2.2.2 (x₁, 0) (y₁, 0) (0, x₂)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at e1 e2
      rw [hc'_cross', hc'_cross, zero_add, add_zero] at e1
      rw [hc'_cross, hc'_cross, zero_add, zero_add] at e2
      exact e1.symm.trans e2
    have hc'_step2 : ∀ (x₁ : B₁) (x₂ y₂ : B₂),
        c'.1 ((x₁, x₂), (0, y₂)) = c'.1 ((0, x₂), (0, y₂)) := by
      intro x₁ x₂ y₂
      have e1 := c'.2.2.2 (0, x₂) (x₁, 0) (0, y₂)
      have e2 := c'.2.2.2 (0, x₂) (0, y₂) (x₁, 0)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at e1 e2
      rw [hc'_cross, hc'_cross', zero_add, add_zero] at e1
      rw [hc'_cross', hc'_cross', zero_add, zero_add] at e2
      exact e1.symm.trans e2
    have hc'_eq : ∀ (x y : B₁ × B₂),
        c'.1 (x, y) = c.1 ((x.1, 0), (y.1, 0)) + c.1 ((0, x.2), (0, y.2)) := by
      intro x y
      have e3 := c'.2.2.2 (x.1, x.2) (y.1, 0) (0, y.2)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at e3
      rw [hc'_cross, zero_add, hc'_step2, hc'_step1] at e3
      have h1' : c'.1 ((x.1, 0), (y.1, 0)) = c.1 ((x.1, 0), (y.1, 0)) := by
        change c.1 ((x.1, 0), (y.1, 0)) -
          (-c.1 ((x.1, 0), (0, 0)) + -c.1 ((y.1, 0), (0, 0)) - -c.1 ((x.1 + y.1, 0), (0, 0 + 0))) = _
        rw [add_zero, hzR, hzR, hzR]
        abel
      have h2' : c'.1 ((0, x.2), (0, y.2)) = c.1 ((0, x.2), (0, y.2)) := by
        change c.1 ((0, x.2), (0, y.2)) -
          (-c.1 ((0, 0), (0, x.2)) + -c.1 ((0, 0), (0, y.2)) - -c.1 ((0 + 0, 0), (0, x.2 + y.2))) = _
        rw [add_zero, hzL, hzL, hzL]
        abel
      rw [h1', h2'] at e3
      simpa [add_comm] using e3
    ext ⟨x, y⟩
    have hx := hc'_eq x y
    change (coboundary (B₁ × B₂) K h).1 (x, y) =
      -(c.1 ((x.1, 0), (y.1, 0)) + c.1 ((0, x.2), (0, y.2))) + c.1 (x, y)
    calc
      (coboundary (B₁ × B₂) K h).1 (x, y) = c.1 (x, y) - c'.1 (x, y) := by
        dsimp only [c', AddSubgroup.coe_sub, Pi.sub_apply]; abel
      _ = c.1 (x, y) - (c.1 ((x.1, 0), (y.1, 0)) + c.1 ((0, x.2), (0, y.2))) := by rw [hx]
      _ = -(c.1 ((x.1, 0), (y.1, 0)) + c.1 ((0, x.2), (0, y.2))) + c.1 (x, y) := by abel
  · refine QuotientAddGroup.induction_on q₁ fun c₁ => QuotientAddGroup.induction_on q₂ fun c₂ => ?_
    have hinv : invF (QuotientAddGroup.mk c₁, QuotientAddGroup.mk c₂) =
        QuotientAddGroup.mk (merge (c₁, c₂)) := by
      change QuotientAddGroup.mk (merge (c₁, 0)) + QuotientAddGroup.mk (merge (0, c₂)) = _
      rw [← QuotientAddGroup.mk_add, ← map_add]
      simp
    rw [hinv]
    refine Prod.ext ?_ ?_
    · change QuotientAddGroup.mk (res₁ (merge (c₁, c₂))) = QuotientAddGroup.mk c₁
      congr 1; ext ⟨x, y⟩; simp [res₁, merge, c₂.2.1]
    · change QuotientAddGroup.mk (res₂ (merge (c₁, c₂))) = QuotientAddGroup.mk c₂
      congr 1; ext ⟨x, y⟩; simp [res₂, merge, c₁.2.1]

lemma card_h2Ab_zmod (m : ℕ) (hm : 0 < m) (K : Type*) [AddCommGroup K] [Finite K] :
    Nat.card (H2Ab (ZMod m) K) = Nat.card (ZMod m →+ K) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Fintype K := Fintype.ofFinite K
  by_cases hm1 : m = 1
  · subst hm1
    have hsub1 : Subsingleton (H2Ab (ZMod 1) K) := by
      refine ⟨fun a b => ?_⟩
      refine QuotientAddGroup.induction_on a fun c₁ => QuotientAddGroup.induction_on b fun c₂ => ?_
      congr 1
      ext ⟨x, y⟩
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0, c₁.2.1, c₂.2.1]
    have hsub2 : Subsingleton (ZMod 1 →+ K) := ⟨fun f g => by
      ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub1, inferInstance⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨hsub2, inferInstance⟩]
  have hm2 : 2 ≤ m := by omega
  haveI : Fact (1 < m) := ⟨by omega⟩
  let mMul : K →+ K := nsmulAddMonoidHom m
  let Q := K ⧸ mMul.range
  -- Step 1: H2Ab (ZMod m) K ≃+ K ⧸ (m • K)
  let Φ₀ : SymCocycle (ZMod m) K →+ K :=
    { toFun := fun c => ∑ j ∈ Finset.range m, c.1 (1, (j : ZMod m))
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        simp only [AddSubgroup.coe_add, Pi.add_apply, Finset.sum_add_distrib] }
  have hΦ_cob : ∀ h : ZeroMap (ZMod m) K, Φ₀ (coboundary (ZMod m) K h) = m • h.1 1 := by
    intro h
    dsimp only [Φ₀, coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have htele : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, (h.1 1 + h.1 (j : ZMod m) - h.1 ((1 : ZMod m) + (j : ZMod m))) =
          n • h.1 1 + h.1 0 - h.1 (n : ZMod m) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, succ_nsmul]
        have hcast : ((n + 1 : ℕ) : ZMod m) = (1 : ZMod m) + (n : ZMod m) := by
          push_cast; ring
        rw [hcast]
        abel
    rw [htele m, h.2, ZMod.natCast_self, h.2]
    abel
  let Φ : H2Ab (ZMod m) K →+ Q :=
    QuotientAddGroup.lift (coboundary (ZMod m) K).range ((QuotientAddGroup.mk' mMul.range).comp Φ₀)
      (fun c hc => by
        obtain ⟨h, rfl⟩ := hc
        change QuotientAddGroup.mk (Φ₀ (coboundary (ZMod m) K h)) = 0
        rw [hΦ_cob, QuotientAddGroup.eq_zero_iff]
        exact ⟨h.1 1, rfl⟩)
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    refine QuotientAddGroup.induction_on q fun k₀ => ?_
    let c₀ : SymCocycle (ZMod m) K :=
      ⟨fun p => if p.1.val + p.2.val < m then 0 else k₀,
       ⟨by dsimp only; rw [ZMod.val_zero, add_zero, if_pos hm],
        fun x y => by dsimp only; rw [add_comm x.val y.val],
        fun x y z => by
          dsimp only
          have hx := ZMod.val_lt x
          have hy := ZMod.val_lt y
          have hz := ZMod.val_lt z
          have hxy : (x + y).val = if x.val + y.val < m then x.val + y.val else x.val + y.val - m := by
            rw [ZMod.val_add]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have hlt : x.val + y.val - m < m := by omega
              rw [← Nat.mod_eq_of_lt hlt]
              conv_lhs => rw [show x.val + y.val = (x.val + y.val - m) + m by omega]
              exact Nat.add_mod_right _ m
          have hyz : (y + z).val = if y.val + z.val < m then y.val + z.val else y.val + z.val - m := by
            rw [ZMod.val_add]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have hlt : y.val + z.val - m < m := by omega
              rw [← Nat.mod_eq_of_lt hlt]
              conv_lhs => rw [show y.val + z.val = (y.val + z.val - m) + m by omega]
              exact Nat.add_mod_right _ m
          rw [hxy, hyz]
          by_cases h1 : y.val + z.val < m
          · by_cases h2 : x.val + y.val < m
            · simp only [if_pos h1, if_pos h2]; split_ifs <;> first | omega | abel
            · simp only [if_pos h1, if_neg h2]; split_ifs <;> first | omega | abel
          · by_cases h2 : x.val + y.val < m
            · simp only [if_neg h1, if_pos h2]; split_ifs <;> first | omega | abel
            · simp only [if_neg h1, if_neg h2]; split_ifs <;> first | omega | abel⟩⟩
    refine ⟨QuotientAddGroup.mk c₀, ?_⟩
    change QuotientAddGroup.mk (Φ₀ c₀) = QuotientAddGroup.mk k₀
    congr 1
    dsimp only [Φ₀, c₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single (m - 1)]
    · have hv1 : (1 : ZMod m).val = 1 := ZMod.val_one m
      have hvm : ((m - 1 : ℕ) : ZMod m).val = m - 1 := ZMod.val_natCast_of_lt (by omega)
      rw [hv1, hvm, if_neg (by omega)]
    · intro j hj hne
      have hlt : j < m := Finset.mem_range.mp hj
      have hv1 : (1 : ZMod m).val = 1 := ZMod.val_one m
      have hvj : (j : ZMod m).val = j := ZMod.val_natCast_of_lt hlt
      rw [hv1, hvj, if_pos (by omega)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    refine QuotientAddGroup.induction_on q (fun c hc => ?_) hq
    change QuotientAddGroup.mk (Φ₀ c) = 0 at hc
    rw [QuotientAddGroup.eq_zero_iff] at hc
    obtain ⟨x, hx⟩ := hc
    -- Define g : ℕ → K by g 0 = 0, g (j+1) = g j + x - c (1, j)
    let g : ℕ → K := fun n => n • x - ∑ j ∈ Finset.range n, c.1 (1, (j : ZMod m))
    have hg0 : g 0 = 0 := by simp [g]
    have hgm : g m = 0 := by
      dsimp only [g]
      have hx' : m • x = ∑ j ∈ Finset.range m, c.1 (1, (j : ZMod m)) := hx
      rw [hx', sub_self]
    have hg_succ : ∀ n : ℕ, g (n + 1) = g n + x - c.1 (1, (n : ZMod m)) := by
      intro n
      dsimp only [g]
      rw [succ_nsmul, Finset.sum_range_succ]
      abel
    let h : ZeroMap (ZMod m) K := ⟨fun a => g a.val, show g (0 : ZMod m).val = 0 by rw [ZMod.val_zero, hg0]⟩
    have hh1 : h.1 1 = x := by
      dsimp only [h]
      rw [ZMod.val_one m, hg_succ 0, hg0, Nat.cast_zero, symCocycle_zero_right]
      abel
    have hstep1 : ∀ b : ZMod m, c.1 (1, b) = h.1 1 + h.1 b - h.1 (1 + b) := by
      intro b
      have hb_lt : b.val < m := ZMod.val_lt b
      have hsucc := hg_succ b.val
      rw [ZMod.natCast_zmod_val] at hsucc
      by_cases hlast : b.val + 1 < m
      · have hv : (1 + b).val = b.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one m, Nat.mod_eq_of_lt (by omega)]
          omega
        have hh_add : h.1 (1 + b) = g (b.val + 1) := by dsimp only [h]; rw [hv]
        rw [hh_add, hsucc, hh1]
        dsimp only [h]
        abel
      · have hbm : b.val + 1 = m := by omega
        have h1b : (1 : ZMod m) + b = 0 := by
          have : ((1 + b.val : ℕ) : ZMod m) = 0 := by
            rw [show 1 + b.val = m by omega, ZMod.natCast_self]
          simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
        have hh_add : h.1 (1 + b) = g (b.val + 1) := by
          rw [h1b, h.2, hbm, hgm]
        rw [hh_add, hsucc, hh1]
        dsimp only [h]
        abel
    have hall : ∀ (n : ℕ) (b : ZMod m),
        c.1 ((n : ZMod m), b) = h.1 (n : ZMod m) + h.1 b - h.1 ((n : ZMod m) + b) := by
      intro n
      induction n with
      | zero =>
        intro b
        rw [Nat.cast_zero, symCocycle_zero_left, h.2, zero_add, zero_add, sub_self]
      | succ n ih =>
        intro b
        have hcoc := c.2.2.2 1 (n : ZMod m) b
        have h1 := hstep1 ((n : ZMod m) + b)
        have h2 := hstep1 (n : ZMod m)
        have h3 := ih b
        have hcast : ((n + 1 : ℕ) : ZMod m) = (1 : ZMod m) + (n : ZMod m) := by
          push_cast; ring
        rw [hcast]
        have hcalc : c.1 ((1 : ZMod m) + (n : ZMod m), b) =
            c.1 ((n : ZMod m), b) + c.1 (1, (n : ZMod m) + b) - c.1 (1, (n : ZMod m)) :=
          eq_sub_of_add_eq hcoc.symm
        rw [hcalc, h3, h1, h2]
        have h4 : (1 : ZMod m) + ((n : ZMod m) + b) = (1 : ZMod m) + (n : ZMod m) + b := by abel
        rw [h4]
        abel
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨h, ?_⟩
    ext ⟨a, b⟩
    have := hall a.val b
    rw [ZMod.natCast_zmod_val] at this
    exact this.symm
  have hcard1 : Nat.card (H2Ab (ZMod m) K) = Nat.card Q :=
    Nat.card_congr (AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).toEquiv
  -- Step 2: |K / (m • K)| = |ker (m • ·)| = |ZMod m →+ K|
  have hcard2 : Nat.card Q = Nat.card mMul.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup mMul.range.toSubgroup
    have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange mMul).toEquiv
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup mMul.ker.toSubgroup
    change Nat.card K = Nat.card Q * Nat.card mMul.range at h1
    change Nat.card K = Nat.card (K ⧸ mMul.ker) * Nat.card mMul.ker at h3
    rw [h2] at h3
    have hr_pos : 0 < Nat.card mMul.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hr_pos (by rw [← h1, mul_comm, ← h3])
  have hcard3 : Nat.card mMul.ker = Nat.card (ZMod m →+ K) := by
    refine Nat.card_congr
      { toFun := fun y =>
          { toFun := fun x => x.val • y.1
            map_zero' := by simp
            map_add' := fun x₁ x₂ => by
              have hdiv : (x₁.val + x₂.val) % m + m * ((x₁.val + x₂.val) / m) = x₁.val + x₂.val :=
                Nat.mod_add_div _ _
              have hval : (x₁ + x₂).val = (x₁.val + x₂.val) % m := ZMod.val_add _ _
              rw [hval, ← add_smul]
              have hmul : (m * ((x₁.val + x₂.val) / m)) • y.1 = 0 := by
                rw [mul_comm, mul_smul]
                have hy : m • y.1 = 0 := y.2
                rw [hy, smul_zero]
              have hadd := congrArg (fun t : ℕ => t • y.1) hdiv
              rw [add_smul, hmul, add_zero] at hadd
              exact hadd }
        invFun := fun f => ⟨f 1, by
          change m • f 1 = 0
          rw [← map_nsmul]
          have : m • (1 : ZMod m) = 0 := by simp
          rw [this, map_zero]⟩
        left_inv := fun y => by ext; simp [ZMod.val_one m]
        right_inv := fun f => by
          ext x
          change x.val • f 1 = f x
          rw [← map_nsmul]
          congr 1
          simp }
  rw [hcard1, hcard2, hcard3]

lemma card_h2Ab_eq_card_hom (B K : Type*) [AddCommGroup B] [Finite B]
    [AddCommGroup K] [Finite K] :
    Nat.card (H2Ab B K) = Nat.card (B →+ K) := by
  have hpi : ∀ (r : ℕ) (ι : Type _) [Fintype ι], Fintype.card ι = r →
      ∀ (m : ι → ℕ), (∀ i, 0 < m i) →
        Nat.card (H2Ab ((i : ι) → ZMod (m i)) K) =
          Nat.card (((i : ι) → ZMod (m i)) →+ K) := by
    intro r
    induction r with
    | zero =>
      intro ι _ hcard m _
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      have hsub1 : Subsingleton (H2Ab ((i : ι) → ZMod (m i)) K) := by
        refine ⟨fun a b => ?_⟩
        refine QuotientAddGroup.induction_on a fun c₁ => QuotientAddGroup.induction_on b fun c₂ => ?_
        congr 1; ext ⟨x, y⟩
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0, c₁.2.1, c₂.2.1]
      have hsub2 : Subsingleton (((i : ι) → ZMod (m i)) →+ K) :=
        ⟨fun f g => AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub1, inferInstance⟩,
        Nat.card_eq_one_iff_unique.mpr ⟨hsub2, inferInstance⟩]
    | succ r ih =>
      intro ι _ hcard m hm
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hne
      let ι' := {i : ι // i ≠ i₀}
      have hcard' : Fintype.card ι' = r := by
        dsimp only [ι']
        have h1 : Fintype.card {i : ι // i = i₀} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl (p := fun i : ι => i = i₀), h1, hcard]
        omega
      let eSplit : ((i : ι) → ZMod (m i)) ≃+ ZMod (m i₀) × ((i : ι') → ZMod (m i.1)) :=
        { toFun := fun f => (f i₀, fun i => f i.1)
          invFun := fun p i => if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
          left_inv := fun f => by
            funext i
            by_cases h : i = i₀
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext ?_ (funext fun ⟨i, hi⟩ => ?_)
            · simp
            · simp [hi]
          map_add' := fun _ _ => rfl }
      have h1 : Nat.card (H2Ab ((i : ι) → ZMod (m i)) K) =
          Nat.card (H2Ab (ZMod (m i₀)) K) *
            Nat.card (H2Ab ((i : ι') → ZMod (m i.1)) K) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr ((h2AbCongrLeft eSplit).trans (h2AbProdLeft _ _ K)).toEquiv
      have h2 : Nat.card (((i : ι) → ZMod (m i)) →+ K) =
          Nat.card (ZMod (m i₀) →+ K) *
            Nat.card (((i : ι') → ZMod (m i.1)) →+ K) := by
        rw [← Nat.card_prod]
        refine Nat.card_congr
          { toFun := fun f =>
              ((f.comp eSplit.symm.toAddMonoidHom).comp (AddMonoidHom.inl _ _),
               (f.comp eSplit.symm.toAddMonoidHom).comp (AddMonoidHom.inr _ _))
            invFun := fun p => (p.1.coprod p.2).comp eSplit.toAddMonoidHom
            left_inv := fun f => AddMonoidHom.ext fun x => by
              change f (eSplit.symm ((eSplit x).1, 0)) + f (eSplit.symm (0, (eSplit x).2)) = f x
              simpa [← map_add] using congrArg f (eSplit.symm_apply_apply x)
            right_inv := fun ⟨f₁, f₂⟩ => Prod.ext
              (AddMonoidHom.ext fun x => by simp)
              (AddMonoidHom.ext fun y => by simp) }
      rw [h1, h2, card_h2Ab_zmod (m i₀) (hm i₀) K, ih ι' hcard' (fun i => m i.1) (fun i => hm i.1)]
  obtain ⟨ι, hfin, n, hn1, ⟨eB⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative B)
  haveI : Fintype ι := hfin
  let eAdd : B ≃+ ((i : ι) → ZMod (n i)) :=
    { toFun := fun b i => Multiplicative.toAdd (eB (Multiplicative.ofAdd b) i)
      invFun := fun f => Multiplicative.toAdd (eB.symm (fun i => Multiplicative.ofAdd (f i)))
      left_inv := fun b => by
        dsimp only
        have h : (fun i : ι => Multiplicative.ofAdd (Multiplicative.toAdd (eB (Multiplicative.ofAdd b) i))) =
            eB (Multiplicative.ofAdd b) := funext fun i => rfl
        rw [h]
        simp
      right_inv := fun f => by
        funext i
        simp
      map_add' := fun x y => by
        funext i
        dsimp only [Pi.add_apply]
        change Multiplicative.toAdd (eB (Multiplicative.ofAdd x * Multiplicative.ofAdd y) i) = _
        rw [map_mul, Pi.mul_apply, toAdd_mul] }
  have h1 := Nat.card_congr (h2AbCongrLeft eAdd (K := K)).toEquiv
  have h2 : Nat.card (B →+ K) = Nat.card (((i : ι) → ZMod (n i)) →+ K) :=
    Nat.card_congr
      { toFun := fun f => f.comp eAdd.symm.toAddMonoidHom
        invFun := fun g => g.comp eAdd.toAddMonoidHom
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
  rw [h1, h2]
  exact hpi (Fintype.card ι) ι rfl n (fun i => by have := hn1 i; omega)

/- ### Section 6: Extension group `ExtGrp c` and the Hall–Cohen–Lenstra mass identity -/

structure ExtGrp {B K : Type*} [AddCommGroup B] [AddCommGroup K] (c : SymCocycle B K) where
  val : K × B

instance {B K : Type*} [AddCommGroup B] [AddCommGroup K] (c : SymCocycle B K) :
    AddCommGroup (ExtGrp c) where
  zero := ⟨(0, 0)⟩
  add u v := ⟨(u.val.1 + v.val.1 + c.1 (u.val.2, v.val.2), u.val.2 + v.val.2)⟩
  neg u := ⟨(-u.val.1 - c.1 (u.val.2, -u.val.2), -u.val.2)⟩
  zero_add u := by
    cases u with | mk p =>
    rcases p with ⟨k, b⟩
    change ExtGrp.mk (0 + k + c.1 (0, b), 0 + b) = ExtGrp.mk (k, b)
    rw [symCocycle_zero_left, zero_add, add_zero, zero_add]
  add_zero u := by
    cases u with | mk p =>
    rcases p with ⟨k, b⟩
    change ExtGrp.mk (k + 0 + c.1 (b, 0), b + 0) = ExtGrp.mk (k, b)
    rw [symCocycle_zero_right, add_zero, add_zero, add_zero]
  add_assoc u v w := by
    cases u with | mk pu => cases v with | mk pv => cases w with | mk pw =>
    rcases pu with ⟨ku, bu⟩; rcases pv with ⟨kv, bv⟩; rcases pw with ⟨kw, bw⟩
    change ExtGrp.mk (_, _) = ExtGrp.mk (_, _)
    congr 1
    refine Prod.ext ?_ (add_assoc bu bv bw)
    have hcoc := c.2.2.2 bu bv bw
    calc
      ku + kv + c.1 (bu, bv) + kw + c.1 (bu + bv, bw)
          = ku + kv + kw + (c.1 (bu + bv, bw) + c.1 (bu, bv)) := by abel
      _ = ku + kv + kw + (c.1 (bv, bw) + c.1 (bu, bv + bw)) := by rw [← hcoc]
      _ = ku + (kv + kw + c.1 (bv, bw)) + c.1 (bu, bv + bw) := by abel
  add_comm u v := by
    cases u with | mk pu => cases v with | mk pv =>
    rcases pu with ⟨ku, bu⟩; rcases pv with ⟨kv, bv⟩
    change ExtGrp.mk (_, _) = ExtGrp.mk (_, _)
    congr 1
    refine Prod.ext ?_ (add_comm bu bv)
    rw [add_comm ku kv, c.2.2.1 bu bv]
  neg_add_cancel u := by
    cases u with | mk p =>
    rcases p with ⟨k, b⟩
    change ExtGrp.mk (-k - c.1 (b, -b) + k + c.1 (-b, b), -b + b) = ExtGrp.mk (0, 0)
    rw [c.2.2.1 (-b) b, neg_add_cancel]
    congr 1
    refine Prod.ext (by abel) rfl
  nsmul := @nsmulRec _ ⟨⟨(0, 0)⟩⟩ ⟨fun u v => ⟨(u.val.1 + v.val.1 + c.1 (u.val.2, v.val.2), u.val.2 + v.val.2)⟩⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨⟨(0, 0)⟩⟩ ⟨fun u v => ⟨(u.val.1 + v.val.1 + c.1 (u.val.2, v.val.2), u.val.2 + v.val.2)⟩⟩
    ⟨fun u => ⟨(-u.val.1 - c.1 (u.val.2, -u.val.2), -u.val.2)⟩⟩
    (@nsmulRec _ ⟨⟨(0, 0)⟩⟩ ⟨fun u v => ⟨(u.val.1 + v.val.1 + c.1 (u.val.2, v.val.2), u.val.2 + v.val.2)⟩⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance {B K : Type*} [AddCommGroup B] [AddCommGroup K] [Finite B] [Finite K]
    (c : SymCocycle B K) : Finite (ExtGrp c) :=
  Finite.of_equiv (K × B) ⟨ExtGrp.mk, ExtGrp.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

lemma card_extGrp {B K : Type*} [AddCommGroup B] [AddCommGroup K] (c : SymCocycle B K) :
    Nat.card (ExtGrp c) = Nat.card K * Nat.card B := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨ExtGrp.val, ExtGrp.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

/-- Exact sequences `0 → K → P → B → 0` of additive abelian groups. -/
def ExactSeq (K P B : Type*) [AddCommGroup K] [AddCommGroup P] [AddCommGroup B] : Type _ :=
  {q : (K →+ P) × (P →+ B) //
    Function.Injective q.1 ∧ Function.Surjective q.2 ∧ q.1.range = q.2.ker}

/-- Exact sequences equipped with a normalized set-theoretic section `s : B → P`. -/
def ExactSeqSec (K P B : Type*) [AddCommGroup K] [AddCommGroup P] [AddCommGroup B] : Type _ :=
  {t : ExactSeq K P B × (B → P) // t.2 0 = 0 ∧ ∀ b : B, t.1.1.2 (t.2 b) = b}

lemma card_exactSeqSec (K P B : Type*) [AddCommGroup K] [AddCommGroup P] [AddCommGroup B]
    [Finite K] [Finite P] [Finite B] :
    Nat.card (ExactSeqSec K P B) = Nat.card (ExactSeq K P B) * Nat.card K ^ (Nat.card B - 1) := by
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype P := Fintype.ofFinite P
  haveI : Fintype B := Fintype.ofFinite B
  -- Pick one base section for each exact sequence
  have hbase : ∀ q : ExactSeq K P B, ∃ s₀ : B → P, s₀ 0 = 0 ∧ ∀ b, q.1.2 (s₀ b) = b := by
    intro q
    choose s hs using q.2.2.1
    refine ⟨fun b => if b = 0 then 0 else s b, by simp, fun b => ?_⟩
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb, hs b]
  choose s₀ hs₀_zero hs₀_sec using hbase
  -- Every normalized section differs from s₀ q by a ZeroMap B K (pushed via q.1.1)
  let e : ExactSeqSec K P B ≃ ExactSeq K P B × ZeroMap B K :=
    { toFun := fun t =>
        ⟨t.1.1, ⟨fun b =>
          let d : P := t.1.2 b - s₀ t.1.1 b
          have hd : d ∈ t.1.1.1.1.range := by
            rw [t.1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, t.2.2 b, hs₀_sec t.1.1 b, sub_self]
          Classical.choose hd,
          by
            have h0 : t.1.2 0 - s₀ t.1.1 0 = 0 := by rw [t.2.1, hs₀_zero, sub_self]
            apply t.1.1.2.1
            rw [map_zero]
            exact (Classical.choose_spec (show t.1.2 0 - s₀ t.1.1 0 ∈ t.1.1.1.1.range by
              rw [h0]; exact zero_mem _)).trans h0⟩⟩
      invFun := fun p =>
        ⟨⟨p.1, fun b => s₀ p.1 b + p.1.1.1 (p.2.1 b)⟩,
          ⟨by dsimp only; rw [hs₀_zero, show p.2.1 0 = 0 from p.2.2, map_zero, add_zero],
           fun b => by
             dsimp only
             rw [map_add, hs₀_sec]
             have hker : p.1.1.1 (p.2.1 b) ∈ p.1.1.2.ker := by
               rw [← p.1.2.2.2]; exact ⟨p.2.1 b, rfl⟩
             rw [AddMonoidHom.mem_ker.mp hker, add_zero]⟩⟩
      left_inv := fun t => by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun b => ?_)
        dsimp only
        have hd : t.1.2 b - s₀ t.1.1 b ∈ t.1.1.1.1.range := by
          rw [t.1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, t.2.2 b, hs₀_sec t.1.1 b, sub_self]
        rw [Classical.choose_spec hd]
        abel
      right_inv := fun p => by
        refine Prod.ext rfl (Subtype.ext (funext fun b => ?_))
        dsimp only
        have hd : s₀ p.1 b + p.1.1.1 (p.2.1 b) - s₀ p.1 b ∈ p.1.1.1.range := by
          rw [add_sub_cancel_left]; exact ⟨p.2.1 b, rfl⟩
        apply p.1.2.1
        rw [Classical.choose_spec hd, add_sub_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod, card_zeroMap]

lemma card_cocycle_iso_mul_aut {B K P : Type*} [AddCommGroup B] [AddCommGroup K] [AddCommGroup P]
    [Finite B] [Finite K] [Finite P] :
    Nat.card {c : SymCocycle B K // Nonempty (ExtGrp c ≃+ P)} * Nat.card (P ≃+ P) =
      Nat.card (ExactSeqSec K P B) := by
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype P := Fintype.ofFinite P
  -- Bijection between (Σ c : SymCocycle B K, ExtGrp c ≃+ P) and ExactSeqSec K P B
  let toF : (Σ c : SymCocycle B K, ExtGrp c ≃+ P) → ExactSeqSec K P B := fun ⟨c, Φ⟩ =>
    let ι : K →+ P :=
      { toFun := fun k => Φ ⟨(k, 0)⟩
        map_zero' := map_zero Φ
        map_add' := fun k₁ k₂ => by
          rw [← map_add]
          congr 1
          change ExtGrp.mk (k₁ + k₂, 0) = ExtGrp.mk (k₁ + k₂ + c.1 (0, 0), 0 + 0)
          rw [c.2.1, add_zero, zero_add] }
    let π : P →+ B :=
      { toFun := fun x => (Φ.symm x).val.2
        map_zero' := by simp; rfl
        map_add' := fun x y => by simp [map_add]; rfl }
    let s : B → P := fun b => Φ ⟨(0, b)⟩
    ⟨⟨⟨(ι, π),
      ⟨fun k₁ k₂ h => by
        have := Φ.injective h
        exact congrArg (fun u : ExtGrp c => u.val.1) this,
       fun b => ⟨Φ ⟨(0, b)⟩, by simp [π]⟩,
       by
         ext x
         simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, ι, π,
           AddMonoidHom.coe_mk, ZeroHom.coe_mk]
         constructor
         · rintro ⟨k, rfl⟩
           simp
         · intro hx
           refine ⟨(Φ.symm x).val.1, ?_⟩
           have hpair : (⟨((Φ.symm x).val.1, 0)⟩ : ExtGrp c) = Φ.symm x := by
             cases hφ : Φ.symm x with | mk p =>
             rcases p with ⟨k, b⟩
             rw [hφ] at hx
             dsimp only at hx ⊢
             rw [hx]
           rw [hpair, Φ.apply_symm_apply]⟩⟩, s⟩,
      ⟨map_zero Φ, fun b => by simp [π, s]⟩⟩
  let invF : ExactSeqSec K P B → (Σ c : SymCocycle B K, ExtGrp c ≃+ P) := fun t =>
    let ι := t.1.1.1.1
    let π := t.1.1.1.2
    let s := t.1.2
    have hmem : ∀ x y : B, s x + s y - s (x + y) ∈ ι.range := fun x y => by
      rw [t.1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, map_add, t.2.2, t.2.2, t.2.2, sub_self]
    let cf : B × B → K := fun p => Classical.choose (hmem p.1 p.2)
    have hcf : ∀ x y : B, ι (cf (x, y)) = s x + s y - s (x + y) :=
      fun x y => Classical.choose_spec (hmem x y)
    let c : SymCocycle B K :=
      ⟨cf,
       ⟨t.1.1.2.1 (by rw [hcf, map_zero, add_zero, show s 0 = 0 from t.2.1, add_zero, sub_self]),
        fun x y => t.1.1.2.1 (by rw [hcf, hcf, add_comm (s x), add_comm x y]),
        fun x y z => t.1.1.2.1 (by
          rw [map_add, map_add, hcf, hcf, hcf, hcf, add_assoc x y z]
          abel)⟩⟩
    let Φ : ExtGrp c ≃+ P :=
      { toFun := fun u => ι u.val.1 + s u.val.2
        invFun := fun x =>
          have hx : x - s (π x) ∈ ι.range := by
            rw [t.1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, t.2.2, sub_self]
          ⟨(Classical.choose hx, π x)⟩
        left_inv := fun ⟨(k, b)⟩ => by
          have hπ : π (ι k + s b) = b := by
            rw [map_add, t.2.2]
            have hk : ι k ∈ π.ker := by rw [← t.1.1.2.2.2]; exact ⟨k, rfl⟩
            rw [AddMonoidHom.mem_ker.mp hk, zero_add]
          have hch : Classical.choose (show ι k + s b - s (π (ι k + s b)) ∈ ι.range by
              rw [hπ, add_sub_cancel_right]; exact ⟨k, rfl⟩) = k := by
            apply t.1.1.2.1
            rw [Classical.choose_spec (show ι k + s b - s (π (ι k + s b)) ∈ ι.range by
              rw [hπ, add_sub_cancel_right]; exact ⟨k, rfl⟩), hπ, add_sub_cancel_right]
          exact congrArg ExtGrp.mk (Prod.ext hch hπ)
        right_inv := fun x => by
          dsimp only
          have hx : x - s (π x) ∈ ι.range := by
            rw [t.1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, t.2.2, sub_self]
          rw [Classical.choose_spec hx]
          abel
        map_add' := fun ⟨(k₁, b₁)⟩ ⟨(k₂, b₂)⟩ => by
          change ι (k₁ + k₂ + cf (b₁, b₂)) + s (b₁ + b₂) = (ι k₁ + s b₁) + (ι k₂ + s b₂)
          rw [map_add, map_add, hcf]
          abel }
    ⟨c, Φ⟩
  let e1 : (Σ c : SymCocycle B K, ExtGrp c ≃+ P) ≃ ExactSeqSec K P B :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨c, Φ⟩ => by
        have hc_eq : (invF (toF ⟨c, Φ⟩)).1 = c := by
          ext ⟨x, y⟩
          have hadd : (⟨(0, x)⟩ : ExtGrp c) + ⟨(0, y)⟩ =
              ⟨(c.1 (x, y), (0 : B))⟩ + ⟨(0, x + y)⟩ := by
            change ExtGrp.mk (0 + 0 + c.1 (x, y), x + y) =
              ExtGrp.mk (c.1 (x, y) + 0 + c.1 (0, x + y), 0 + (x + y))
            rw [symCocycle_zero_left, zero_add, zero_add, add_zero, add_zero, zero_add]
          have hΦadd : Φ ⟨(0, x)⟩ + Φ ⟨(0, y)⟩ - Φ ⟨(0, x + y)⟩ = Φ ⟨(c.1 (x, y), (0 : B))⟩ := by
            rw [← map_add, hadd, map_add]; abel
          have hspec : Φ ⟨((invF (toF ⟨c, Φ⟩)).1.1 (x, y), (0 : B))⟩ =
              Φ ⟨(0, x)⟩ + Φ ⟨(0, y)⟩ - Φ ⟨(0, x + y)⟩ :=
            Classical.choose_spec (show (toF ⟨c, Φ⟩).1.2 x + (toF ⟨c, Φ⟩).1.2 y -
              (toF ⟨c, Φ⟩).1.2 (x + y) ∈ (toF ⟨c, Φ⟩).1.1.1.1.range by
              rw [(toF ⟨c, Φ⟩).1.1.2.2.2, AddMonoidHom.mem_ker, map_sub, map_add,
                (toF ⟨c, Φ⟩).2.2, (toF ⟨c, Φ⟩).2.2, (toF ⟨c, Φ⟩).2.2, sub_self])
          exact congrArg (fun u : ExtGrp c => u.val.1) (Φ.injective (hspec.trans hΦadd))
        have hheq : ∀ (c₁ c₂ : SymCocycle B K) (hc : c₁ = c₂)
            (ψ₁ : ExtGrp c₁ ≃+ P) (ψ₂ : ExtGrp c₂ ≃+ P),
            (∀ k b, ψ₁ ⟨(k, b)⟩ = ψ₂ ⟨(k, b)⟩) → HEq ψ₁ ψ₂ := by
          rintro d _ rfl ψ₁ ψ₂ h
          exact heq_of_eq (AddEquiv.ext fun u => by rcases u with ⟨⟨k, b⟩⟩; exact h k b)
        refine Sigma.ext hc_eq (hheq _ c hc_eq _ Φ fun k b => ?_)
        change Φ ⟨(k, 0)⟩ + Φ ⟨(0, b)⟩ = Φ ⟨(k, b)⟩
        rw [← map_add]
        congr 1
        change ExtGrp.mk (k + 0 + c.1 (0, b), 0 + b) = ExtGrp.mk (k, b)
        rw [symCocycle_zero_left, add_zero, add_zero, zero_add]
      right_inv := fun t => by
        apply Subtype.ext
        refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
        · ext k
          change t.1.1.1.1 k + t.1.2 0 = t.1.1.1.1 k
          rw [t.2.1, add_zero]
        · ext x; rfl
        · funext b
          change t.1.1.1.1 0 + t.1.2 b = t.1.2 b
          rw [map_zero, zero_add] }
  rw [← Nat.card_congr e1, Nat.card_sigma]
  -- Each fiber over c has card |P ≃+ P| if Nonempty (ExtGrp c ≃+ P), else 0
  have hfib : ∀ c : SymCocycle B K,
      Nat.card (ExtGrp c ≃+ P) =
        if Nonempty (ExtGrp c ≃+ P) then Nat.card (P ≃+ P) else 0 := by
    intro c
    by_cases hne : Nonempty (ExtGrp c ≃+ P)
    · rw [if_pos hne]
      obtain ⟨e0⟩ := hne
      exact Nat.card_congr
        { toFun := fun e => e0.symm.trans e
          invFun := fun a => e0.trans a
          left_inv := fun e => by ext x; simp
          right_inv := fun a => by ext x; simp }
    · rw [if_neg hne]
      haveI : IsEmpty (ExtGrp c ≃+ P) := not_nonempty_iff.mp hne
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  simp_rw [hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma mass_extension_step {p k b : ℕ} [Fact p.Prime] (hb : b ≤ k)
    (B : Type) [CommGroup B] [Fintype B] (hBcard : Nat.card B = p ^ b) :
    (∑ c : PClass p k, (surCount (repGrp c) B : ℝ) / (Nat.card (repGrp c ≃* repGrp c) : ℝ)) =
      ∑ d : PClass p (k - b), (1 : ℝ) / (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
  -- For each d : PClass p (k - b), show ∑ c, |ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)| / |Aut c| = 1
  have hfixedK : ∀ d : PClass p (k - b),
      (∑ c : PClass p k,
        (Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) : ℝ) /
          (Nat.card (repGrp c ≃* repGrp c) : ℝ)) = 1 := by
    intro d
    let K := Additive (repGrp d)
    let B' := Additive B
    have hKB_card : Nat.card K * Nat.card B' = p ^ k := by
      have hK : Nat.card K = p ^ (k - b) := by
        rw [Nat.card_congr Additive.toMul, card_repGrp d]
      have hB : Nat.card B' = p ^ b := by
        rw [Nat.card_congr Additive.toMul, hBcard]
      rw [hK, hB, ← pow_add, Nat.sub_add_cancel hb]
    have hpart : ∑ c : PClass p k,
        Nat.card {z : SymCocycle B' K // Nonempty (ExtGrp z ≃+ Additive (repGrp c))} =
        Nat.card (SymCocycle B' K) := by
      have hbij : (Σ c : PClass p k,
          {z : SymCocycle B' K // Nonempty (ExtGrp z ≃+ Additive (repGrp c))}) ≃
          SymCocycle B' K :=
        Equiv.ofBijective (fun p => p.2.1)
          ⟨fun ⟨c₁, ⟨z₁, h₁⟩⟩ ⟨c₂, ⟨z₂, h₂⟩⟩ hz => by
            dsimp only at hz
            subst hz
            obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
            have heq : c₁ = c₂ := (repGrp_iso_iff_eq c₁ c₂).mp
              ⟨(MulEquiv.toAdditive.symm (e₁.symm.trans e₂))⟩
            subst heq
            rfl,
           fun z => by
            have hz_card : Nat.card (Multiplicative (ExtGrp z)) = p ^ k := by
              rw [Nat.card_congr Multiplicative.toAdd, card_extGrp, hKB_card]
            obtain ⟨c, ⟨ec⟩, -⟩ := existsUnique_repGrp (p := p) (k := k)
              (Multiplicative (ExtGrp z)) hz_card
            exact ⟨⟨c, ⟨z, ⟨ec.toAdditive⟩⟩⟩, rfl⟩⟩
      rw [← Nat.card_congr hbij, Nat.card_sigma]
    have hKpow_pos : (0 : ℝ) < (Nat.card K ^ (Nat.card B' - 1) : ℝ) := by
      have : 0 < Nat.card K := Nat.card_pos
      positivity
    have htot : (Nat.card (SymCocycle B' K) : ℝ) = (Nat.card K ^ (Nat.card B' - 1) : ℝ) := by
      haveI : Finite (B' →+ K) := Finite.of_injective (fun f : B' →+ K => (f : B' → K)) DFunLike.coe_injective
      have h1 := card_symCocycle_eq B' K
      rw [card_h2Ab_eq_card_hom B' K] at h1
      have hhom_pos : 0 < Nat.card (B' →+ K) := Nat.card_pos
      have h2 : Nat.card (SymCocycle B' K) = Nat.card K ^ (Nat.card B' - 1) :=
        Nat.eq_of_mul_eq_mul_right hhom_pos (h1.trans (mul_comm _ _))
      exact_mod_cast h2
    have hterm : ∀ c : PClass p k,
        (Nat.card (ExactSeq K (Additive (repGrp c)) B') : ℝ) /
          (Nat.card (repGrp c ≃* repGrp c) : ℝ) =
        (Nat.card {z : SymCocycle B' K // Nonempty (ExtGrp z ≃+ Additive (repGrp c))} : ℝ) /
          (Nat.card K ^ (Nat.card B' - 1) : ℝ) := by
      intro c
      have haut_eq : Nat.card (repGrp c ≃* repGrp c) =
          Nat.card (Additive (repGrp c) ≃+ Additive (repGrp c)) :=
        Nat.card_congr MulEquiv.toAdditive
      have haut_pos : (0 : ℝ) < (Nat.card (repGrp c ≃* repGrp c) : ℝ) := by
        have : Nonempty (repGrp c ≃* repGrp c) := ⟨MulEquiv.refl _⟩
        exact Nat.cast_pos.mpr Nat.card_pos
      have hmul : (Nat.card {z : SymCocycle B' K // Nonempty (ExtGrp z ≃+ Additive (repGrp c))} : ℝ) *
          (Nat.card (repGrp c ≃* repGrp c) : ℝ) =
          (Nat.card (ExactSeq K (Additive (repGrp c)) B') : ℝ) *
          (Nat.card K ^ (Nat.card B' - 1) : ℝ) := by
        have h1 := card_cocycle_iso_mul_aut (B := B') (K := K) (P := Additive (repGrp c))
        rw [card_exactSeqSec, ← haut_eq] at h1
        exact_mod_cast h1
      rw [div_eq_div_iff haut_pos.ne' hKpow_pos.ne']
      linarith
    change (∑ c : PClass p k,
        (Nat.card (ExactSeq K (Additive (repGrp c)) B') : ℝ) /
          (Nat.card (repGrp c ≃* repGrp c) : ℝ)) = 1
    simp_rw [hterm]
    rw [← Finset.sum_div]
    have hnum : (∑ c : PClass p k,
        (Nat.card {z : SymCocycle B' K // Nonempty (ExtGrp z ≃+ Additive (repGrp c))} : ℝ)) =
        (Nat.card (SymCocycle B' K) : ℝ) := by
      rw [← Nat.cast_sum, hpart]
    rw [hnum, htot, div_self hKpow_pos.ne']
  -- Now relate surCount (repGrp c) B to ∑ d, |ExactSeq (repGrp d) (repGrp c) B| / |Aut d|
  have hsur_split : ∀ c : PClass p k,
      (surCount (repGrp c) B : ℝ) =
        ∑ d : PClass p (k - b),
          (Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) : ℝ) /
            (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
    intro c
    -- Bijection: {π : Additive (repGrp c) →+ Additive B // Surj π} ≃
    --   Σ d : PClass p (k - b), {π // Surj π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))}
    have hsur_add : surCount (repGrp c) B =
        Nat.card {π : Additive (repGrp c) →+ Additive B // Function.Surjective π} :=
      Nat.card_congr
        { toFun := fun f => ⟨f.1.toAdditive, f.2⟩
          invFun := fun g => ⟨g.1.toMultiplicative, g.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    haveI : Finite (Additive (repGrp c) →+ Additive B) :=
      Finite.of_injective (fun f : Additive (repGrp c) →+ Additive B => (f : Additive (repGrp c) → Additive B))
        DFunLike.coe_injective
    have hpart_sur :
        Nat.card {π : Additive (repGrp c) →+ Additive B // Function.Surjective π} =
        ∑ d : PClass p (k - b),
          Nat.card {π : Additive (repGrp c) →+ Additive B //
            Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))} := by
      let e : (Σ d : PClass p (k - b),
          {π : Additive (repGrp c) →+ Additive B //
            Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))}) ≃
          {π : Additive (repGrp c) →+ Additive B // Function.Surjective π} :=
        Equiv.ofBijective (fun x => ⟨x.2.1, x.2.2.1⟩)
          ⟨fun ⟨d₁, ⟨π₁, h₁, ⟨e₁⟩⟩⟩ ⟨d₂, ⟨π₂, h₂, ⟨e₂⟩⟩⟩ hπ => by
            have hπeq : π₁ = π₂ := congrArg Subtype.val hπ
            subst hπeq
            have hd : d₁ = d₂ := (repGrp_iso_iff_eq d₁ d₂).mp
              ⟨MulEquiv.toAdditive.symm (e₁.symm.trans e₂)⟩
            subst hd
            rfl,
           fun ⟨π, hπ⟩ => by
            have hker_card : Nat.card (Multiplicative π.ker) = p ^ (k - b) := by
              have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker.toSubgroup
              have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
              change Nat.card (Additive (repGrp c)) =
                Nat.card (Additive (repGrp c) ⧸ π.ker) * Nat.card π.ker at h1
              rw [h2, Nat.card_congr Additive.toMul, Nat.card_congr Additive.toMul,
                card_repGrp c, hBcard] at h1
              have hp_pos : 0 < p ^ b := pow_pos (Fact.out : p.Prime).pos b
              rw [Nat.card_congr Multiplicative.toAdd]
              exact Nat.eq_of_mul_eq_mul_left hp_pos
                (by rw [← h1, ← pow_add, Nat.add_sub_cancel' hb])
            obtain ⟨d, ⟨ed⟩, -⟩ := existsUnique_repGrp (p := p) (k := k - b)
              (Multiplicative π.ker) hker_card
            exact ⟨⟨d, ⟨π, hπ, ⟨ed.toAdditive⟩⟩⟩, rfl⟩⟩
      rw [← Nat.card_congr e, Nat.card_sigma]
    have hfib_exact : ∀ d : PClass p (k - b),
        Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) =
        Nat.card {π : Additive (repGrp c) →+ Additive B //
          Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))} *
        Nat.card (repGrp d ≃* repGrp d) := by
      intro d
      let e : ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B) ≃
          Σ π : {π : Additive (repGrp c) →+ Additive B //
            Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))},
          (Additive (repGrp d) ≃+ π.1.ker) :=
        { toFun := fun q =>
            let eι : Additive (repGrp d) ≃+ q.1.2.ker :=
              AddEquiv.ofBijective
                ({ toFun := fun x => ⟨q.1.1 x, q.2.2.2 ▸ ⟨x, rfl⟩⟩
                   map_zero' := Subtype.ext (map_zero q.1.1)
                   map_add' := fun x y => Subtype.ext (map_add q.1.1 x y) } :
                   Additive (repGrp d) →+ q.1.2.ker)
                ⟨fun x y h => q.2.1 (congrArg Subtype.val h),
                 fun ⟨y, hy⟩ => by
                   have hy' : y ∈ q.1.1.range := q.2.2.2.symm ▸ hy
                   obtain ⟨x, hx⟩ := hy'
                   exact ⟨x, Subtype.ext hx⟩⟩
            ⟨⟨q.1.2, q.2.2.1, ⟨eι.symm⟩⟩, eι⟩
          invFun := fun ⟨⟨π, hπ, _⟩, eι⟩ =>
            ⟨(π.ker.subtype.comp eι.toAddMonoidHom, π),
              ⟨Subtype.val_injective.comp eι.injective, hπ, by
                ext x
                simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply,
                  AddSubgroup.coe_subtype, AddEquiv.coe_toAddMonoidHom]
                constructor
                · rintro ⟨a, rfl⟩; exact (eι a).2
                · intro hx; exact ⟨eι.symm ⟨x, hx⟩, by simp⟩⟩⟩
          left_inv := fun q => by
            apply Subtype.ext
            refine Prod.ext ?_ rfl
            ext a; rfl
          right_inv := fun ⟨⟨π, hπ, hne⟩, eι⟩ => by
            have hheq : ∀ (p₁ p₂ : {π : Additive (repGrp c) →+ Additive B //
                Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))})
                (hp : p₁ = p₂) (ψ₁ : Additive (repGrp d) ≃+ p₁.1.ker)
                (ψ₂ : Additive (repGrp d) ≃+ p₂.1.ker),
                (∀ a, (ψ₁ a).1 = (ψ₂ a).1) → HEq ψ₁ ψ₂ := by
              rintro p _ rfl ψ₁ ψ₂ h
              exact heq_of_eq (AddEquiv.ext fun a => Subtype.ext (h a))
            refine Sigma.ext (Subtype.ext rfl) (hheq _ _ (Subtype.ext rfl) _ eι fun a => rfl) }
      haveI : Fintype {π : Additive (repGrp c) →+ Additive B //
          Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))} := Fintype.ofFinite _
      haveI : ∀ π : {π : Additive (repGrp c) →+ Additive B //
          Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))},
          Finite (Additive (repGrp d) ≃+ π.1.ker) :=
        fun _ => Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
      rw [Nat.card_congr e, Nat.card_sigma]
      have hcard_each : ∀ π : {π : Additive (repGrp c) →+ Additive B //
          Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))},
          Nat.card (Additive (repGrp d) ≃+ π.1.ker) = Nat.card (repGrp d ≃* repGrp d) := by
        intro π
        obtain ⟨e0⟩ := π.2.2
        rw [Nat.card_congr MulEquiv.toAdditive]
        exact Nat.card_congr
          { toFun := fun f => f.trans e0
            invFun := fun g => g.trans e0.symm
            left_inv := fun f => by ext x; simp
            right_inv := fun g => by ext x; simp }
      simp_rw [hcard_each, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [hsur_add, hpart_sur, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have haut_pos : (0 : ℝ) < (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
      have : Nonempty (repGrp d ≃* repGrp d) := ⟨MulEquiv.refl _⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hmul : (Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) : ℝ) =
        (Nat.card {π : Additive (repGrp c) →+ Additive B //
          Function.Surjective π ∧ Nonempty (π.ker ≃+ Additive (repGrp d))} : ℝ) *
        (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by exact_mod_cast hfib_exact d
    rw [hmul, mul_div_cancel_right₀ _ haut_pos.ne']
  -- Assemble the double sum!
  calc
    (∑ c : PClass p k, (surCount (repGrp c) B : ℝ) / (Nat.card (repGrp c ≃* repGrp c) : ℝ))
        = ∑ c : PClass p k, ∑ d : PClass p (k - b),
            ((Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) : ℝ) /
              (Nat.card (repGrp c ≃* repGrp c) : ℝ)) /
              (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hsur_split c, Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [div_right_comm]
    _ = ∑ d : PClass p (k - b),
          (∑ c : PClass p k,
            (Nat.card (ExactSeq (Additive (repGrp d)) (Additive (repGrp c)) (Additive B)) : ℝ) /
              (Nat.card (repGrp c ≃* repGrp c) : ℝ)) /
            (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => (Finset.sum_div _ _ _).symm
    _ = ∑ d : PClass p (k - b), (1 : ℝ) / (Nat.card (repGrp d ≃* repGrp d) : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hfixedK d]

noncomputable def scaleVal (p k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((p : ℝ) - ((p : ℝ)⁻¹) ^ i)

lemma scaleVal_pos {p : ℕ} [Fact p.Prime] (k : ℕ) : 0 < scaleVal p k := by
  unfold scaleVal
  refine Finset.prod_pos fun i _ => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hinv_le : ((p : ℝ)⁻¹) ^ i ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [inv_le_one₀ (by linarith)]
    linarith
  linarith

noncomputable def totalMass (p k : ℕ) [Fact p.Prime] : ℝ :=
  ∑ c : PClass p k, (1 : ℝ) / (Nat.card (repGrp c ≃* repGrp c) : ℝ)

lemma totalMass_zero (p : ℕ) [Fact p.Prime] : totalMass p 0 = 1 := by
  obtain ⟨c0, _, huc⟩ := existsUnique_repGrp (p := p) (k := 0) Unit (by simp)
  have huniq : ∀ c : PClass p 0, c = c0 := fun c => huc c ⟨
    { toFun := fun _ => 1
      invFun := fun _ => ()
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => by
        have hcard : Nat.card (repGrp c) = 1 := by simpa using card_repGrp c
        have hsub : Subsingleton (repGrp c) := (Nat.card_eq_one_iff_unique.mp hcard).1
        exact hsub.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm }⟩
  unfold totalMass
  rw [Finset.sum_eq_single c0]
  · have hcard : Nat.card (repGrp c0) = 1 := by simpa using card_repGrp c0
    have hsub : Subsingleton (repGrp c0) := (Nat.card_eq_one_iff_unique.mp hcard).1
    have hsubAut : Subsingleton (repGrp c0 ≃* repGrp c0) :=
      ⟨fun e₁ e₂ => MulEquiv.ext fun x => hsub.elim _ _⟩
    have haut : Nat.card (repGrp c0 ≃* repGrp c0) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsubAut, ⟨MulEquiv.refl _⟩⟩
    rw [haut]
    simp
  · intro c _ hne; exact absurd (huniq c) hne
  · intro h; exact absurd (Finset.mem_univ c0) h

lemma hall_sum_identity (p k : ℕ) [Fact p.Prime] :
    ((p : ℝ) ^ k) * totalMass p k = ∑ j ∈ Finset.range (k + 1), totalMass p (k - j) := by
  have hhom_decomp : ∀ c : PClass p k,
      ((p ^ k : ℕ) : ℝ) = ∑ j ∈ Finset.range (k + 1),
        (surCount (repGrp c) (Multiplicative (ZMod (p ^ j))) : ℝ) := by
    intro c
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    have hpow : ∀ x : repGrp c, x ^ (p ^ k) = 1 := fun x => by
      rw [← card_repGrp c, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hlhs : homCount (repGrp c) (Multiplicative (ZMod (p ^ k))) = p ^ k :=
      homCount_cyclic_of_pow_eq_one (repGrp c) (card_repGrp c) hpow
    rw [← hlhs, homCount_eq_sum_surCount]
    -- Every subgroup H of Multiplicative (ZMod (p^k)) has order p^j for unique j ∈ range (k + 1),
    -- and is isomorphic to Multiplicative (ZMod (p^j))
    have hsub_bij : ∀ j ∈ Finset.range (k + 1),
        ∃! H : Subgroup (Multiplicative (ZMod (p ^ k))), Nat.card H = p ^ j := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      haveI : NeZero (p ^ j) := ⟨pow_ne_zero j (Fact.out : p.Prime).ne_zero⟩
      let gen : Multiplicative (ZMod (p ^ k)) := Multiplicative.ofAdd ((p ^ (k - j) : ℕ) : ZMod (p ^ k))
      let H₀ : Subgroup (Multiplicative (ZMod (p ^ k))) := Subgroup.zpowers gen
      have hord : orderOf gen = p ^ j := by
        rw [orderOf_eq_iff (pow_pos (Fact.out : p.Prime).pos j)]
        refine ⟨?_, fun n hlt hn => ?_⟩
        · apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul,
            ← pow_add, Nat.add_sub_cancel' hjk, ZMod.natCast_self]
        · intro h0
          have h0' := congrArg Multiplicative.toAdd h0
          rw [toAdd_pow, toAdd_one, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul] at h0'
          have hdvd : p ^ k ∣ n * p ^ (k - j) := (ZMod.natCast_eq_zero_iff _ _).mp h0'
          have hpk : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
          have hdvd' : p ^ j * p ^ (k - j) ∣ n * p ^ (k - j) := hpk ▸ hdvd
          have hdvd2 : p ^ j ∣ n :=
            (Nat.mul_dvd_mul_iff_right (pow_pos (Fact.out : p.Prime).pos _)).mp hdvd'
          exact absurd (Nat.le_of_dvd hn hdvd2) (not_le_of_gt hlt)
      have hH₀_card : Nat.card H₀ = p ^ j := by
        rw [Nat.card_zpowers, hord]
      refine ⟨H₀, hH₀_card, fun H hH => ?_⟩
      -- Every element of H has order dividing p^j, hence is a multiple of p^(k-j) in ZMod (p^k)
      have hle : H ≤ H₀ := by
        intro x hx
        have hxpow : x ^ (p ^ j) = 1 := by
          have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [hH] at h1
          exact congrArg Subtype.val h1
        have hz' := congrArg Multiplicative.toAdd hxpow
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (Multiplicative.toAdd x),
          ← Nat.cast_mul] at hz'
        have hdvd : p ^ k ∣ p ^ j * (Multiplicative.toAdd x).val :=
          (ZMod.natCast_eq_zero_iff _ _).mp hz'
        have hpk : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
        have hdvd' : p ^ j * p ^ (k - j) ∣ p ^ j * (Multiplicative.toAdd x).val := hpk ▸ hdvd
        obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).mp hdvd'
        refine Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), ?_⟩
        rw [zpow_natCast]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hq, ZMod.natCast_zmod_val]
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [hH₀_card, hH])
    have hsub_iso : ∀ (H : Subgroup (Multiplicative (ZMod (p ^ k)))) (j : ℕ),
        j ≤ k → Nat.card H = p ^ j →
        Nonempty (H ≃* Multiplicative (ZMod (p ^ j))) := by
      intro H j hjk hH
      haveI : NeZero (p ^ j) := ⟨pow_ne_zero j (Fact.out : p.Prime).ne_zero⟩
      obtain ⟨H₀, hH₀, huniq⟩ := hsub_bij j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
      let gen : Multiplicative (ZMod (p ^ k)) := Multiplicative.ofAdd ((p ^ (k - j) : ℕ) : ZMod (p ^ k))
      have hord : orderOf gen = p ^ j := by
        rw [orderOf_eq_iff (pow_pos (Fact.out : p.Prime).pos j)]
        refine ⟨?_, fun n hlt hn => ?_⟩
        · apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul,
            ← pow_add, Nat.add_sub_cancel' hjk, ZMod.natCast_self]
        · intro h0
          have h0' := congrArg Multiplicative.toAdd h0
          rw [toAdd_pow, toAdd_one, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul] at h0'
          have hdvd : p ^ k ∣ n * p ^ (k - j) := (ZMod.natCast_eq_zero_iff _ _).mp h0'
          have hpk : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
          have hdvd' : p ^ j * p ^ (k - j) ∣ n * p ^ (k - j) := hpk ▸ hdvd
          have hdvd2 : p ^ j ∣ n :=
            (Nat.mul_dvd_mul_iff_right (pow_pos (Fact.out : p.Prime).pos _)).mp hdvd'
          exact absurd (Nat.le_of_dvd hn hdvd2) (not_le_of_gt hlt)
      have hH_eq : H = Subgroup.zpowers gen := by
        have h1 := huniq H hH
        have h2 := huniq (Subgroup.zpowers gen) (by dsimp only; rw [Nat.card_zpowers, hord])
        exact h1.trans h2.symm
      subst hH_eq
      have hpow_one : gen ^ (p ^ j) = 1 := hord ▸ pow_orderOf_eq_one gen
      let φ : Multiplicative (ZMod (p ^ j)) →* Subgroup.zpowers gen :=
        { toFun := fun x => ⟨gen ^ (Multiplicative.toAdd x).val,
            Subgroup.pow_mem _ (Subgroup.mem_zpowers gen) _⟩
          map_one' := by ext; simp
          map_mul' := fun x₁ x₂ => by
            ext
            change gen ^ (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂).val =
              gen ^ (Multiplicative.toAdd x₁).val * gen ^ (Multiplicative.toAdd x₂).val
            rw [← pow_add, ZMod.val_add]
            have hdiv : ((Multiplicative.toAdd x₁).val + (Multiplicative.toAdd x₂).val) % p ^ j +
                p ^ j * (((Multiplicative.toAdd x₁).val + (Multiplicative.toAdd x₂).val) / p ^ j) =
                (Multiplicative.toAdd x₁).val + (Multiplicative.toAdd x₂).val :=
              Nat.mod_add_div _ _
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow_one, one_pow, mul_one] }
      have hφ_inj : Function.Injective φ := by
        intro x₁ x₂ h
        have heq : gen ^ (Multiplicative.toAdd x₁).val = gen ^ (Multiplicative.toAdd x₂).val :=
          congrArg Subtype.val h
        have hmod : (Multiplicative.toAdd x₁).val ≡ (Multiplicative.toAdd x₂).val [MOD orderOf gen] :=
          pow_eq_pow_iff_modEq.mp heq
        rw [hord] at hmod
        have hval : (Multiplicative.toAdd x₁).val = (Multiplicative.toAdd x₂).val :=
          Eq.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
            (Eq.trans hmod (Nat.mod_eq_of_lt (ZMod.val_lt _)))
        exact Multiplicative.toAdd.injective (ZMod.val_injective _ hval)
      have hφ_bij : Function.Bijective φ := by
        haveI : Fintype (Subgroup.zpowers gen) := Fintype.ofFinite _
        refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_zpowers, hord, Nat.card_eq_fintype_card,
          Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun H _ => (Nat.card H).factorization p) ?_ ?_ ?_ ?_
    · intro H _
      have hdvd : Nat.card H ∣ p ^ k := by
        have h := Subgroup.card_subgroup_dvd_card H
        simpa [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card] using h
      obtain ⟨j, hjk, hHj⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
      rw [hHj, Nat.factorization_pow_self Fact.out]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
    · intro H₁ _ H₂ _ hfac
      have hdvd₁ : Nat.card H₁ ∣ p ^ k := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card] using
          Subgroup.card_subgroup_dvd_card H₁
      have hdvd₂ : Nat.card H₂ ∣ p ^ k := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card] using
          Subgroup.card_subgroup_dvd_card H₂
      obtain ⟨j₁, hj₁, hH₁⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd₁
      obtain ⟨j₂, hj₂, hH₂⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd₂
      rw [hH₁, hH₂, Nat.factorization_pow_self Fact.out,
        Nat.factorization_pow_self Fact.out] at hfac
      subst hfac
      obtain ⟨H₀, _, huniq⟩ := hsub_bij j₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁))
      exact (huniq H₁ hH₁).trans (huniq H₂ hH₂).symm
    · intro j hj
      obtain ⟨H₀, hH₀, _⟩ := hsub_bij j hj
      exact ⟨H₀, Finset.mem_univ _, by rw [hH₀, Nat.factorization_pow_self Fact.out]⟩
    · intro H _
      have hdvd : Nat.card H ∣ p ^ k := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card] using
          Subgroup.card_subgroup_dvd_card H
      obtain ⟨j, hjk, hHj⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
      rw [hHj, Nat.factorization_pow_self Fact.out]
      obtain ⟨eH⟩ := hsub_iso H j hjk hHj
      exact congrArg Nat.cast (surCount_congr (MulEquiv.refl _) eH)
  calc
    ((p : ℝ) ^ k) * totalMass p k
        = ∑ c : PClass p k, ((p ^ k : ℕ) : ℝ) / (Nat.card (repGrp c ≃* repGrp c) : ℝ) := by
          unfold totalMass
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          push_cast; ring
    _ = ∑ c : PClass p k, ∑ j ∈ Finset.range (k + 1),
          (surCount (repGrp c) (Multiplicative (ZMod (p ^ j))) : ℝ) /
            (Nat.card (repGrp c ≃* repGrp c) : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hhom_decomp c, Finset.sum_div]
    _ = ∑ j ∈ Finset.range (k + 1), ∑ c : PClass p k,
          (surCount (repGrp c) (Multiplicative (ZMod (p ^ j))) : ℝ) /
            (Nat.card (repGrp c ≃* repGrp c) : ℝ) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (k + 1), totalMass p (k - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          haveI : NeZero (p ^ j) := ⟨pow_ne_zero j (Fact.out : p.Prime).ne_zero⟩
          have hcardj : Nat.card (Multiplicative (ZMod (p ^ j))) = p ^ j := by
            rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
          exact mass_extension_step hjk (Multiplicative (ZMod (p ^ j))) hcardj

lemma totalMass_eq_inv_scale (p k : ℕ) [Fact p.Prime] :
    totalMass p k = (scaleVal p k)⁻¹ := by
  induction k with
  | zero =>
    rw [totalMass_zero]
    simp [scaleVal]
  | succ k ih =>
    have h1 := hall_sum_identity p (k + 1)
    have h2 := hall_sum_identity p k
    have hsplit : ∑ j ∈ Finset.range (k + 2), totalMass p (k + 1 - j) =
        totalMass p (k + 1) + ∑ j ∈ Finset.range (k + 1), totalMass p (k - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
    rw [hsplit, ← h2] at h1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hfac_pos : (0 : ℝ) < (p : ℝ) - ((p : ℝ)⁻¹) ^ k := by
      have h := scaleVal_pos (p := p) (k + 1)
      have hscale : scaleVal p (k + 1) = scaleVal p k * ((p : ℝ) - ((p : ℝ)⁻¹) ^ k) :=
        Finset.prod_range_succ _ k
      have hk_pos := scaleVal_pos (p := p) k
      nlinarith
    have hscale_succ : scaleVal p (k + 1) = scaleVal p k * ((p : ℝ) - ((p : ℝ)⁻¹) ^ k) :=
      Finset.prod_range_succ _ k
    have hpk_sub : ((p : ℝ) ^ (k + 1) - 1) * totalMass p (k + 1) = (p : ℝ) ^ k * totalMass p k := by
      linarith
    have hrel : (p : ℝ) ^ (k + 1) - 1 = (p : ℝ) ^ k * ((p : ℝ) - ((p : ℝ)⁻¹) ^ k) := by
      rw [mul_sub, ← pow_succ, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hp_pos.ne')]
    rw [hrel, mul_assoc] at hpk_sub
    have hcancel := mul_left_cancel₀ (pow_ne_zero k hp_pos.ne') hpk_sub
    rw [ih] at hcancel
    rw [hscale_succ, mul_inv]
    have hne : ((p : ℝ) - ((p : ℝ)⁻¹) ^ k) ≠ 0 := hfac_pos.ne'
    calc
      totalMass p (k + 1) = ((p : ℝ) - ((p : ℝ)⁻¹) ^ k)⁻¹ *
          (((p : ℝ) - ((p : ℝ)⁻¹) ^ k) * totalMass p (k + 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = ((p : ℝ) - ((p : ℝ)⁻¹) ^ k)⁻¹ * (scaleVal p k)⁻¹ := by rw [hcancel]
      _ = (scaleVal p k)⁻¹ * ((p : ℝ) - ((p : ℝ)⁻¹) ^ k)⁻¹ := mul_comm _ _

end CLInterp

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1.H2 := by
  intro p inst hp G _ _ hGp k hGcard hk2
  let mapsOnto (A B : CommGrpCat.{0}) : ℝ :=
    Nat.card {f : A →* B // Function.Surjective f}
  let scale (p k : ℕ) : ℝ :=
    ∏ i ∈ Finset.range k, ((p : ℝ) - ((p : ℝ)⁻¹) ^ i)
  obtain ⟨cG, ⟨eG⟩, _⟩ := CLInterp.existsUnique_repGrp (p := p) (k := k) G hGcard
  have hind : (fun d : CLInterp.PClass p k => if d = cG then (1 : ℝ) else 0) ∈
      CLInterp.lowerSpan p k :=
    CLInterp.indicator_mem_lowerSpan (by omega) cG
  -- Express hind as a finite linear combination of elements of the generating set
  rw [CLInterp.lowerSpan, Finsupp.mem_span_iff_linearCombination] at hind
  obtain ⟨lc, hlc⟩ := hind
  let S : Finset {f : CLInterp.PClass p k → ℝ //
      ∃ (b : ℕ) (B : CLInterp.PClass p b), b < k ∧
        ∀ c : CLInterp.PClass p k, f c = (CLInterp.surCount (CLInterp.repGrp c) (CLInterp.repGrp B) : ℝ)} :=
    lc.support
  let eS : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let bFn : Fin S.card → ℕ := fun i => Classical.choose (eS i).1.2
  let Bcls : ∀ i : Fin S.card, CLInterp.PClass p (bFn i) :=
    fun i => Classical.choose (Classical.choose_spec (eS i).1.2)
  have hBspec : ∀ i : Fin S.card, bFn i < k ∧
      ∀ c : CLInterp.PClass p k, (eS i).1.1 c =
        (CLInterp.surCount (CLInterp.repGrp c) (CLInterp.repGrp (Bcls i)) : ℝ) :=
    fun i => Classical.choose_spec (Classical.choose_spec (eS i).1.2)
  let B : Fin S.card → CommGrpCat.{0} := fun i => CommGrpCat.of (CLInterp.repGrp (Bcls i))
  let a : Fin S.card → ℝ := fun i => lc (eS i).1
  have hpt : ∀ c : CLInterp.PClass p k,
      (if c = cG then (1 : ℝ) else 0) =
        ∑ i : Fin S.card, a i * (CLInterp.surCount (CLInterp.repGrp c) (B i) : ℝ) := by
    intro c
    have h1 := congrFun hlc.symm c
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at h1
    rw [h1]
    refine Finset.sum_bij (fun x hx => eS.symm ⟨x, hx⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val (eS.symm.injective h))
      (fun i _ => ⟨(eS i).1, (eS i).2, by simp⟩)
      (fun x hx => ?_)
    have hidx : eS (eS.symm ⟨x, hx⟩) = ⟨x, hx⟩ := eS.apply_symm_apply _
    dsimp only [a, B]
    rw [hidx, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [← (hBspec (eS.symm ⟨x, hx⟩)).2 c, hidx]
  refine ⟨S.card, B, bFn, a, ?_, ?_, ?_⟩
  · intro i
    exact ⟨inferInstance, CLInterp.isPGroup_repGrp (Bcls i),
      CLInterp.card_repGrp (Bcls i), (hBspec i).1⟩
  · -- Mass equation: weight hpt by scale p k / |Aut(repGrp c)| and sum over c : PClass p k
    have hscale_eq : ∀ m, scale p m = CLInterp.scaleVal p m := fun _ => rfl
    have hautG : Nat.card (G ≃* G) = Nat.card (CLInterp.repGrp cG ≃* CLInterp.repGrp cG) :=
      Nat.card_congr
        { toFun := fun φ => (eG.symm.trans φ).trans eG
          invFun := fun ψ => (eG.trans ψ).trans eG.symm
          left_inv := fun φ => by ext x; simp
          right_inv := fun ψ => by ext x; simp }
    have hL : ∑ c : CLInterp.PClass p k,
        (if c = cG then (1 : ℝ) else 0) *
          (scale p k / (Nat.card (CLInterp.repGrp c ≃* CLInterp.repGrp c) : ℝ)) =
        scale p k / (Nat.card (G ≃* G) : ℝ) := by
      rw [Finset.sum_eq_single cG]
      · simp only [↓reduceIte, one_mul, hautG]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ cG) h
    have hR : ∑ c : CLInterp.PClass p k,
        (∑ i : Fin S.card, a i * (CLInterp.surCount (CLInterp.repGrp c) (B i) : ℝ)) *
          (scale p k / (Nat.card (CLInterp.repGrp c ≃* CLInterp.repGrp c) : ℝ)) =
        ∑ i : Fin S.card, a i * (scale p k / scale p (k - bFn i)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfactor : ∑ c : CLInterp.PClass p k,
          a i * (CLInterp.surCount (CLInterp.repGrp c) (B i) : ℝ) *
            (scale p k / (Nat.card (CLInterp.repGrp c ≃* CLInterp.repGrp c) : ℝ)) =
          (a i * scale p k) * ∑ c : CLInterp.PClass p k,
            (CLInterp.surCount (CLInterp.repGrp c) (B i) : ℝ) /
              (Nat.card (CLInterp.repGrp c ≃* CLInterp.repGrp c) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfactor, CLInterp.mass_extension_step (le_of_lt (hBspec i).1)
        (CLInterp.repGrp (Bcls i)) (CLInterp.card_repGrp (Bcls i))]
      change (a i * scale p k) * CLInterp.totalMass p (k - bFn i) = _
      rw [CLInterp.totalMass_eq_inv_scale, ← hscale_eq, div_eq_mul_inv]
      ring
    rw [← hR, ← hL]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpt c]
  · -- Pointwise identity on any finite CommGrpCat A with v_p(|A|) = k
    intro A hAfin hAfac
    haveI : Finite A := hAfin
    obtain ⟨P⟩ : Nonempty (Sylow p A) := inferInstance
    have hPcard : Nat.card P = p ^ k := CLInterp.sylow_card_of_factorization hAfac P
    obtain ⟨cP, ⟨eP⟩, _⟩ := CLInterp.existsUnique_repGrp (p := p) (k := k) P hPcard
    have hcond : (∃ Q : Sylow p A, Nonempty (Q ≃* G)) ↔ cP = cG := by
      constructor
      · rintro ⟨Q, ⟨eQ⟩⟩
        rw [CLInterp.sylow_unique_comm Q P] at eQ
        exact (CLInterp.repGrp_iso_iff_eq cP cG).mp ⟨eP.symm.trans (eQ.trans eG)⟩
      · rintro rfl
        exact ⟨P, ⟨eP.trans eG.symm⟩⟩
    rw [if_congr hcond rfl rfl, hpt cP]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change (CLInterp.surCount (CLInterp.repGrp cP) (B i) : ℝ) =
      (CLInterp.surCount A (B i) : ℝ)
    congr 1
    rw [CLInterp.surCount_eq_sylow hAfac P (CLInterp.isPGroup_repGrp (Bcls i))
      (CLInterp.card_repGrp (Bcls i)) (le_of_lt (hBspec i).1)]
    exact CLInterp.surCount_congr eP.symm (MulEquiv.refl _)
