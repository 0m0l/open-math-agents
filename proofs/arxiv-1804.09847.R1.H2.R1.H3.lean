import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

/-!
# Quadratic Reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)` (`arxiv-1804.09847.R1.H2.R1.H3`)

Proves `OMA.R_arxiv_1804_09847_R1_H2_R1.H3` (Rosen Theorem 3.5; Lumley (2.6)):
for every finite field `K` with `Fintype.card K ≡ 1 [MOD 4]` and all monic polynomials
`A, B : K[X]`, `chi A B = chi B A`.

## Proof outline
1. Prove Euler's criterion in `L = AdjoinRoot P`: for monic irreducible `P` of degree `m`,
   `(AdjoinRoot.mk P D) ^ ((q^m - 1) / 2) = ((residueSymbol D P : ℤ) : L)`.
   Deduce multiplicativity of `residueSymbol (·) P`.
2. For distinct monic irreducibles `P, Q` of degrees `m, n`, work in `(P * Q).SplittingField`.
   Show the roots of `P` form a single Frobenius orbit `{α₀, α₀^q, ..., α₀^{q^{m-1}}}`,
   identifying `Res(P, Q) = ∏_{α ∈ RP} Q(α)` with the norm `(aeval α₀ Q)^{(q^m - 1)/(q - 1)}`.
   Then `Res(P, Q)^((q-1)/2) = residueSymbol Q P`, while `Res(P, Q) = (-1)^{mn} Res(Q, P)`.
   Since `q ≡ 1 (mod 4)`, `(q - 1) / 2` is even, so `residueSymbol Q P = residueSymbol P Q`.
3. Factor monic `A, B` via `UniqueFactorizationMonoid.normalizedFactors` into monic irreducibles
   and swap the double product.
-/

namespace OMA.P_arxiv_1804_09847_R1_H2_R1_H3

open OMA.S_arxiv_1804_09847 OMA.R_arxiv_1804_09847_R1 Polynomial

/-! ### Part 1: Basic finite-field and polynomial helper lemmas -/

private lemma card_ge_five {K : Type} [Field K] [Fintype K] (hq4 : Fintype.card K % 4 = 1) :
    5 ≤ Fintype.card K := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private lemma two_ne_zero_of_card_mod_four {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) : (2 : K) ≠ 0 := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hq_eq
    have hn0 : (n : ℕ) ≠ 0 := n.pos.ne'
    have hdvd2 : 2 ∣ Fintype.card K := by
      rw [hq_eq]
      exact dvd_pow_self 2 hn0
    omega
  intro h2z
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2z
  have h2p : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp_prime.ne_one
  exact hp_ne2 h2p

private lemma irred_natDegree_pos {K : Type} [Field K] {P : K[X]} (hP : Irreducible P) :
    0 < P.natDegree := by
  by_contra h0
  have hdeg : P.natDegree = 0 := by omega
  have hP0 : P ≠ 0 := hP.ne_zero
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    rw [hC, hc, map_zero] at hP0
    exact hP0 rfl
  exact hP.not_isUnit (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))

private lemma irred_dvd_X_pow_sub_X_imp_deg_dvd {K : Type} [Field K] [Fintype K]
    {d : ℕ} (hd : 0 < d) {P : K[X]} (hPi : Irreducible P)
    (hdvd : P ∣ X ^ ((Fintype.card K) ^ d) - X) : P.natDegree ∣ d := by
  classical
  set q := Fintype.card K
  set k := P.natDegree
  have hk_pos : 0 < k := irred_natDegree_pos hPi
  have hq_gt : 1 < q := Fintype.one_lt_card
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  let e : AdjoinRoot P ≃ (Fin pb.dim → K) := pb.basis.equivFun.toEquiv
  letI : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin pb.dim → K) e.symm
  have hcardL : Fintype.card (AdjoinRoot P) = q ^ k := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have hroot : (AdjoinRoot.root P) ^ (q ^ d) = AdjoinRoot.root P := by
    have hmk : AdjoinRoot.mk P (X ^ (q ^ d) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at hmk
    exact hmk
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP (AdjoinRoot P) p := ⟨fun x => by
    rw [← map_natCast (algebraMap K (AdjoinRoot P)),
      ← map_zero (algebraMap K (AdjoinRoot P)),
      (algebraMap K (AdjoinRoot P)).injective.eq_iff, CharP.cast_eq_zero_iff K p]⟩
  have hpow_char : ∀ x y : AdjoinRoot P,
      (x + y) ^ (q ^ d) = x ^ (q ^ d) + y ^ (q ^ d) := by
    intro x y
    have hqd : q ^ d = p ^ ((n : ℕ) * d) := by
      dsimp only [q] at hq_eq ⊢
      rw [hq_eq, ← pow_mul]
    rw [hqd]
    exact add_pow_char_pow x y p ((n : ℕ) * d)
  have hcomm : ∀ a : K, (algebraMap K (AdjoinRoot P) a) ^ (q ^ d) = algebraMap K (AdjoinRoot P) a := by
    intro a
    rw [← map_pow, FiniteField.pow_card_pow d a]
  let φ : AdjoinRoot P →ₐ[K] AdjoinRoot P :=
    { toFun := fun y => y ^ (q ^ d)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y (q ^ d)
      map_zero' := zero_pow (by positivity)
      map_add' := hpow_char
      commutes' := hcomm }
  have hφ_eq : φ = AlgHom.id K (AdjoinRoot P) := by
    apply AdjoinRoot.algHom_ext
    simpa [φ] using hroot
  have hall : ∀ y : AdjoinRoot P, y ^ (q ^ d) = y := fun y => by
    have := congr_arg (fun f : AdjoinRoot P →ₐ[K] AdjoinRoot P => f y) hφ_eq
    simpa [φ] using this
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot P)ˣ)
  have hord : orderOf g = q ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardL]
  have hgp : g ^ (q ^ d - 1) = 1 := by
    have hg_val : (g : AdjoinRoot P) ^ (q ^ d) = (g : AdjoinRoot P) := hall g
    have hqd_ge : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    have hg_split : (g : AdjoinRoot P) * (g : AdjoinRoot P) ^ (q ^ d - 1) =
        (g : AdjoinRoot P) * 1 := by
      calc (g : AdjoinRoot P) * (g : AdjoinRoot P) ^ (q ^ d - 1)
          = (g : AdjoinRoot P) ^ (1 + (q ^ d - 1)) := by rw [pow_add, pow_one]
        _ = (g : AdjoinRoot P) ^ (q ^ d) := by rw [Nat.add_sub_cancel' hqd_ge]
        _ = (g : AdjoinRoot P) * 1 := by rw [hg_val, mul_one]
    have hval1 : ((g ^ (q ^ d - 1) : (AdjoinRoot P)ˣ) : AdjoinRoot P) = 1 := by
      simpa using mul_left_cancel₀ g.ne_zero hg_split
    exact Units.ext hval1
  have hdvd_pow : q ^ k - 1 ∣ q ^ d - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hgp
  set r := d % k
  have hr_lt : r < k := Nat.mod_lt d hk_pos
  have hkm : d = k * (d / k) + r := (Nat.div_add_mod d k).symm
  have hdvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ d - 1) := by
    have h1 : ((q ^ k - 1 : ℕ) : ℤ) ∣ ((q ^ d - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd_pow
    have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    rw [Int.ofNat_sub hqk1, Int.ofNat_sub hqd1] at h1
    push_cast at h1
    exact h1
  have hmul_dvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ (k * (d / k)) - 1) := by
    simpa [pow_mul] using sub_dvd_pow_sub_pow ((q : ℤ) ^ k) 1 (d / k)
  have hr_dvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ r - 1) := by
    have hq_d : (q : ℤ) ^ d = (q : ℤ) ^ (k * (d / k)) * (q : ℤ) ^ r := by
      conv_lhs => rw [hkm, pow_add]
    have hdecomp : ((q : ℤ) ^ d - 1) - (q : ℤ) ^ r * ((q : ℤ) ^ (k * (d / k)) - 1) =
        (q : ℤ) ^ r - 1 := by
      rw [hq_d]
      ring
    rw [← hdecomp]
    exact Int.dvd_sub hdvd_z (hmul_dvd_z.mul_left ((q : ℤ) ^ r))
  have hqr_lt : (q : ℤ) ^ r < (q : ℤ) ^ k := by exact_mod_cast Nat.pow_lt_pow_right hq_gt hr_lt
  have hqr_ge : (1 : ℤ) ≤ (q : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r q (by omega)
  have hr0 : (q : ℤ) ^ r - 1 = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hr_dvd_z
  have hqr_eq1 : q ^ r = 1 := by exact_mod_cast (show ((q : ℤ) ^ r) = 1 by linarith)
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have : 1 < q ^ r := one_lt_pow₀ (by omega : 1 < q) hr_ne
    omega
  exact Nat.dvd_of_mod_eq_zero hr_zero

private lemma int_cast_inj_sym {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (heq : (a : R) = (b : R)) : a = b := by
  have hneg1_ne1 : (-1 : R) ≠ (1 : R) := by
    intro h
    apply h2
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (by simpa using heq) (zero_ne_one (α := R))
  · exact absurd (by simpa using heq) (neg_ne_zero.mpr (one_ne_zero (α := R))).symm
  · exact absurd (by simpa using heq) (one_ne_zero (α := R))
  · rfl
  · exact absurd (by simpa using heq) hneg1_ne1.symm
  · exact absurd (by simpa using heq) (neg_ne_zero.mpr (one_ne_zero (α := R)))
  · exact absurd (by simpa using heq) hneg1_ne1
  · rfl

private lemma residueSymbol_cases {K : Type} [Field K] (D P : K[X]) :
    residueSymbol D P = 0 ∨ residueSymbol D P = 1 ∨ residueSymbol D P = -1 := by
  classical
  unfold residueSymbol
  split_ifs <;> simp

/-! ### Part 2: Euler's criterion and multiplicativity of `residueSymbol` -/

private lemma euler_criterion_adjoinRoot {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) {P : K[X]} (hPi : Irreducible P) (D : K[X]) :
    letI : Fact (Irreducible P) := ⟨hPi⟩
    (AdjoinRoot.mk P D) ^ (((Fintype.card K) ^ P.natDegree - 1) / 2) =
      ((residueSymbol D P : ℤ) : AdjoinRoot P) := by
  classical
  set q := Fintype.card K
  set k := P.natDegree
  have hq5 : 5 ≤ q := card_ge_five hq4
  have hk_pos : 0 < k := irred_natDegree_pos hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  let e : AdjoinRoot P ≃ (Fin pb.dim → K) := pb.basis.equivFun.toEquiv
  letI : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin pb.dim → K) e.symm
  have hcardL : Fintype.card (AdjoinRoot P) = q ^ k := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have hqk_ge5 : 5 ≤ q ^ k := by
    calc 5 ≤ q := hq5
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk_pos
  have hqk_odd : q ^ k % 2 = 1 := by
    rw [Nat.pow_mod, show q % 2 = 1 by omega, one_pow]
    norm_num
  set M := (q ^ k - 1) / 2
  have h2M : 2 * M = q ^ k - 1 := by omega
  have hM_pos : 0 < M := by omega
  unfold residueSymbol
  by_cases hdiv : P ∣ D
  · rw [if_pos hdiv]
    have hmk0 : AdjoinRoot.mk P D = 0 := AdjoinRoot.mk_eq_zero.mpr hdiv
    rw [hmk0, zero_pow hM_pos.ne', Int.cast_zero]
  · rw [if_neg hdiv]
    have hx_ne : AdjoinRoot.mk P D ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp hdiv
    by_cases hsq : ∃ g : K[X], P ∣ g ^ 2 - D
    · rw [if_pos hsq, Int.cast_one]
      rcases hsq with ⟨g, hg⟩
      have hy2 : (AdjoinRoot.mk P g) ^ 2 = AdjoinRoot.mk P D := by
        have h0 : AdjoinRoot.mk P (g ^ 2 - D) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
        rw [map_sub, map_pow, sub_eq_zero] at h0
        exact h0
      have hy_ne : AdjoinRoot.mk P g ≠ 0 := by
        intro hy0
        rw [hy0, zero_pow (by norm_num)] at hy2
        exact hx_ne hy2.symm
      calc (AdjoinRoot.mk P D) ^ M
          = ((AdjoinRoot.mk P g) ^ 2) ^ M := by rw [hy2]
        _ = (AdjoinRoot.mk P g) ^ (2 * M) := by rw [← pow_mul]
        _ = (AdjoinRoot.mk P g) ^ (Fintype.card (AdjoinRoot P) - 1) := by rw [h2M, hcardL]
        _ = 1 := FiniteField.pow_card_sub_one_eq_one _ hy_ne
    · rw [if_neg hsq, Int.cast_neg, Int.cast_one]
      have hsq_eq1 : ((AdjoinRoot.mk P D) ^ M) ^ 2 = 1 := by
        calc ((AdjoinRoot.mk P D) ^ M) ^ 2
            = (AdjoinRoot.mk P D) ^ (2 * M) := by rw [← pow_mul, mul_comm]
          _ = (AdjoinRoot.mk P D) ^ (Fintype.card (AdjoinRoot P) - 1) := by rw [h2M, hcardL]
          _ = 1 := FiniteField.pow_card_sub_one_eq_one _ hx_ne
      rcases sq_eq_one_iff.mp hsq_eq1 with h1 | hneg1
      · exfalso
        let u : (AdjoinRoot P)ˣ := Units.mk0 (AdjoinRoot.mk P D) hx_ne
        have huM : u ^ M = 1 := by
          ext
          simpa [u] using h1
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot P)ˣ)
        have hord : orderOf g = q ^ k - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            Fintype.card_units, hcardL]
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        rw [← zpow_mod_orderOf] at hz
        have hord_pos : 0 < orderOf g := orderOf_pos g
        have hz_nonneg : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
        set eNat : ℕ := (z % (orderOf g : ℤ)).toNat
        have he_eq : (eNat : ℤ) = z % (orderOf g : ℤ) := Int.toNat_of_nonneg hz_nonneg
        have hge : g ^ eNat = u := by
          rw [← zpow_natCast, he_eq]
          exact hz
        have hgeM : g ^ (eNat * M) = 1 := by
          rw [pow_mul, hge, huM]
        have hdvd_ord : orderOf g ∣ eNat * M := orderOf_dvd_of_pow_eq_one hgeM
        rw [hord, ← h2M] at hdvd_ord
        have h2dvd : 2 ∣ eNat := Nat.dvd_of_mul_dvd_mul_right hM_pos hdvd_ord
        rcases h2dvd with ⟨e', he'⟩
        have hsq_u : (g ^ e') ^ 2 = u := by
          rw [← pow_mul, mul_comm e' 2, ← he', hge]
        have hsq_L : ((g ^ e' : (AdjoinRoot P)ˣ) : AdjoinRoot P) ^ 2 = AdjoinRoot.mk P D := by
          have := congr_arg (fun w : (AdjoinRoot P)ˣ => (w : AdjoinRoot P)) hsq_u
          simpa [u] using this
        obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective ((g ^ e' : (AdjoinRoot P)ˣ) : AdjoinRoot P)
        apply hsq
        refine ⟨h, AdjoinRoot.mk_eq_zero.mp ?_⟩
        rw [map_sub, map_pow, hh, hsq_L, sub_self]
      · exact hneg1

private lemma residueSymbol_mul_left {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) {P : K[X]} (hPi : Irreducible P) (D₁ D₂ : K[X]) :
    residueSymbol (D₁ * D₂) P = residueSymbol D₁ P * residueSymbol D₂ P := by
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_card_mod_four hq4
  have h2L : (2 : AdjoinRoot P) ≠ 0 := by
    intro h
    apply h2K
    apply (algebraMap K (AdjoinRoot P)).injective
    rw [map_ofNat, map_zero]
    exact h
  have hcast : ((residueSymbol (D₁ * D₂) P : ℤ) : AdjoinRoot P) =
      ((residueSymbol D₁ P * residueSymbol D₂ P : ℤ) : AdjoinRoot P) := by
    rw [← euler_criterion_adjoinRoot hq4 hPi (D₁ * D₂), map_mul, mul_pow,
      euler_criterion_adjoinRoot hq4 hPi D₁, euler_criterion_adjoinRoot hq4 hPi D₂, Int.cast_mul]
  have hprod_vals : residueSymbol D₁ P * residueSymbol D₂ P = 0 ∨
      residueSymbol D₁ P * residueSymbol D₂ P = 1 ∨
      residueSymbol D₁ P * residueSymbol D₂ P = -1 := by
    rcases residueSymbol_cases D₁ P with h1 | h1 | h1 <;>
      rcases residueSymbol_cases D₂ P with h2 | h2 | h2 <;>
      simp [h1, h2]
  exact int_cast_inj_sym h2L (residueSymbol_cases (D₁ * D₂) P) hprod_vals hcast

private lemma residueSymbol_one_left {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) {P : K[X]} (hPi : Irreducible P) :
    residueSymbol 1 P = 1 := by
  classical
  unfold residueSymbol
  rw [if_neg (fun h => hPi.not_isUnit (isUnit_of_dvd_one h)),
    if_pos ⟨1, by simp⟩]

/-! ### Part 3: Quadratic reciprocity for distinct monic irreducibles via splitting fields -/

private lemma multiset_prod_eval_X_sub_C {E : Type*} [CommRing E] (B : Multiset E) (α : E) :
    (B.map (fun β => X - C β)).prod.eval α = (B.map (fun β => α - β)).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons β bs ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, ih]

private lemma multiset_prod_map_mul {β E : Type*} [CommMonoid E] (B : Multiset β) (f g : β → E) :
    (B.map (fun β => f β * g β)).prod = (B.map f).prod * (B.map g).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons β bs ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    ac_rfl

private lemma multiset_res_swap {E : Type*} [CommRing E] (A B : Multiset E) :
    (A.map (fun α => (B.map (fun β => β - α)).prod)).prod =
      (B.map (fun β => (A.map (fun α => β - α)).prod)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α as ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    rw [← multiset_prod_map_mul B (fun β => β - α) (fun β => (as.map (fun a => β - a)).prod)]

private lemma multiset_res_flip {E : Type*} [CommRing E] (A B : Multiset E) :
    (A.map (fun α => (B.map (fun β => α - β)).prod)).prod =
      (-1 : E) ^ (A.card * B.card) * (B.map (fun β => (A.map (fun α => β - α)).prod)).prod := by
  have hrow : ∀ α : E, (B.map (fun β => α - β)).prod =
      (-1 : E) ^ B.card * (B.map (fun β => β - α)).prod := by
    intro α
    induction B using Multiset.induction_on with
    | empty => simp
    | cons β bs ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
      ring
  have hfull : (A.map (fun α => (B.map (fun β => α - β)).prod)).prod =
      (-1 : E) ^ (A.card * B.card) * (A.map (fun α => (B.map (fun β => β - α)).prod)).prod := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons α as ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [hrow α, ih, Nat.succ_mul, pow_add]
      ring
  rw [hfull, multiset_res_swap]

private lemma aeval_pow_card {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (f : K[X]) (x : E) : aeval (x ^ Fintype.card K) f = (aeval x f) ^ Fintype.card K := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP E p := ⟨fun m => by
    rw [← map_natCast (algebraMap K E), ← map_zero (algebraMap K E),
      (algebraMap K E).injective.eq_iff, CharP.cast_eq_zero_iff K p]⟩
  have hadd : ∀ a b : E, (a + b) ^ Fintype.card K = a ^ Fintype.card K + b ^ Fintype.card K := by
    intro a b
    rw [hq_eq]
    exact add_pow_char_pow a b p n
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, ihg, ihh, map_add, hadd]
  | monomial k c =>
    simp only [aeval_monomial]
    rw [mul_pow, ← map_pow, FiniteField.pow_card c, ← pow_mul, mul_comm (Fintype.card K) k, pow_mul]

private lemma aeval_pow_card_pow {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (f : K[X]) (x : E) (j : ℕ) :
    aeval (x ^ (Fintype.card K) ^ j) f = (aeval x f) ^ (Fintype.card K) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, aeval_pow_card, ih, ← pow_mul]

private lemma pow_card_injective {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] :
    Function.Injective (fun x : E => x ^ Fintype.card K) := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP E p := ⟨fun m => by
    rw [← map_natCast (algebraMap K E), ← map_zero (algebraMap K E),
      (algebraMap K E).injective.eq_iff, CharP.cast_eq_zero_iff K p]⟩
  intro x y hxy
  dsimp only at hxy
  have hsum : ((x - y) + y) ^ Fintype.card K = (x - y) ^ Fintype.card K + y ^ Fintype.card K := by
    rw [hq_eq]
    exact add_pow_char_pow (x - y) y p n
  rw [sub_add_cancel, hxy] at hsum
  have hzero : (x - y) ^ Fintype.card K = 0 := by
    rw [eq_sub_of_add_eq hsum.symm, sub_self]
  have hxy0 : x - y = 0 := by
    by_contra hne
    exact pow_ne_zero (Fintype.card K) hne hzero
  exact sub_eq_zero.mp hxy0

private lemma resultant_pow_eq_residueSymbol {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (E : Type) [Field E] [Algebra K E]
    (hPs : (P.map (algebraMap K E)).Splits) :
    ((P.map (algebraMap K E)).roots.map (fun α => aeval α Q)).prod ^ ((Fintype.card K - 1) / 2) =
      ((residueSymbol Q P : ℤ) : E) := by
  classical
  set q := Fintype.card K
  set m := P.natDegree
  have hm_pos : 0 < m := irred_natDegree_pos hPi
  have hq5 : 5 ≤ q := card_ge_five hq4
  set RP := (P.map (algebraMap K E)).roots
  have hPmap_monic : (P.map (algebraMap K E)).Monic := hPm.map (algebraMap K E)
  have hRP_card : RP.card = m := by
    dsimp [RP]
    rw [← hPs.natDegree_eq_card_roots, natDegree_map]
  have hRP_ne0 : RP ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hRP_card
    omega
  obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hRP_ne0
  have haeval0 : aeval α₀ P = 0 := by
    have hr := (mem_roots hPmap_monic.ne_zero).mp hα₀
    rwa [IsRoot, ← eval₂_eq_eval_map, ← aeval_def] at hr
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let ψ : AdjoinRoot P →+* E := AdjoinRoot.lift (algebraMap K E) α₀ (by rwa [← aeval_def])
  have hψ_root : ψ (AdjoinRoot.root P) = α₀ := by
    rw [← AdjoinRoot.mk_X, AdjoinRoot.lift_mk, eval₂_X]
  have hmem_orb : ∀ j : ℕ, α₀ ^ (q ^ j) ∈ RP := by
    intro j
    rw [mem_roots hPmap_monic.ne_zero, IsRoot, ← eval₂_eq_eval_map, ← aeval_def,
      aeval_pow_card_pow, haeval0, zero_pow (pow_ne_zero j (by omega))]
  have hinj_orb : Set.InjOn (fun j => α₀ ^ (q ^ j)) ↑(Finset.range m) := by
    intro i₀ hi₀ j₀ hj₀ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₀ hj₀
    wlog hij : i₀ ≤ j₀ generalizing i₀ j₀
    · exact (this hj₀ hi₀ heq.symm (by omega)).symm
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    have hiter_eq : (fun x : E => x ^ q)^[i₀] α₀ =
        (fun x : E => x ^ q)^[i₀] (α₀ ^ (q ^ (j₀ - i₀))) := by
      have hiter_pow : ∀ (a : ℕ) (x : E), (fun y : E => y ^ q)^[a] x = x ^ (q ^ a) := by
        intro a x
        induction a generalizing x with
        | zero => simp
        | succ a ih =>
          rw [Function.iterate_succ_apply, ih, ← pow_mul, show q * q ^ a = q ^ (a + 1) by ring]
      rw [hiter_pow, hiter_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact heq
    have hfixE : α₀ = α₀ ^ (q ^ (j₀ - i₀)) :=
      (pow_card_injective (K := K) (E := E)).iterate i₀ hiter_eq
    have hfixL : (AdjoinRoot.root P) ^ (q ^ (j₀ - i₀)) = AdjoinRoot.root P := by
      apply ψ.injective
      rw [map_pow, hψ_root]
      exact hfixE.symm
    have hdvdP : P ∣ X ^ (q ^ (j₀ - i₀)) - X := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
      exact hfixL
    have hm_dvd : m ∣ j₀ - i₀ := irred_dvd_X_pow_sub_X_imp_deg_dvd (by omega) hPi hdvdP
    have hle := Nat.le_of_dvd (by omega) hm_dvd
    omega
  let T : Finset E := (Finset.range m).image (fun j => α₀ ^ (q ^ j))
  have hT_sub : T ⊆ RP.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hmem_orb j)
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injOn hinj_orb, Finset.card_range]
  have hRP_toFinset_card : RP.toFinset.card = m := by
    have h1 : m ≤ RP.toFinset.card := hT_card ▸ Finset.card_le_card hT_sub
    have h2 : RP.toFinset.card ≤ RP.card := Multiset.toFinset_card_le RP
    omega
  have hRP_dedup : RP.dedup = RP := by
    have hle : RP.dedup ≤ RP := Multiset.dedup_le RP
    have hcard_dedup : RP.dedup.card = RP.card := by
      change RP.toFinset.card = RP.card
      rw [hRP_toFinset_card, hRP_card]
    have hsub0 : RP - RP.dedup = 0 :=
      Multiset.card_eq_zero.mp (by rw [Multiset.card_sub hle, hcard_dedup, tsub_self])
    simpa [hsub0] using add_tsub_cancel_of_le hle
  have hRP_eq_T : RP.toFinset = T := (Finset.eq_of_subset_of_card_le hT_sub (by rw [hT_card, hRP_toFinset_card])).symm
  have hT_val : T.val = (Finset.range m).val.map (fun j => α₀ ^ (q ^ j)) := by
    have h1 : T.val = ((Finset.range m).val.map (fun j => α₀ ^ (q ^ j))).dedup := rfl
    have hle : T.val ≤ (Finset.range m).val.map (fun j => α₀ ^ (q ^ j)) := by
      rw [h1]; exact Multiset.dedup_le _
    have hsub0 : ((Finset.range m).val.map (fun j => α₀ ^ (q ^ j))) - T.val = 0 := by
      refine Multiset.card_eq_zero.mp ?_
      rw [Multiset.card_sub hle, Multiset.card_map]
      change (Finset.range m).card - T.card = 0
      rw [hT_card, Finset.card_range, tsub_self]
    have hadd := add_tsub_cancel_of_le hle
    change T.val + (((Finset.range m).val.map (fun j => α₀ ^ (q ^ j))) - T.val) =
      (Finset.range m).val.map (fun j => α₀ ^ (q ^ j)) at hadd
    rwa [hsub0, add_zero] at hadd
  have hRP_val : RP = (Finset.range m).val.map (fun j => α₀ ^ (q ^ j)) := by
    calc RP = RP.dedup := hRP_dedup.symm
      _ = RP.toFinset.val := rfl
      _ = T.val := by rw [hRP_eq_T]
      _ = (Finset.range m).val.map (fun j => α₀ ^ (q ^ j)) := hT_val
  have hres_eq : (RP.map (fun α => aeval α Q)).prod =
      (aeval α₀ Q) ^ (∑ j ∈ Finset.range m, q ^ j) := by
    rw [hRP_val, Multiset.map_map]
    dsimp only [Function.comp_def]
    have hcongr : ((Finset.range m).val.map (fun j => aeval (α₀ ^ (q ^ j)) Q)) =
        (Finset.range m).val.map (fun j => (aeval α₀ Q) ^ (q ^ j)) := by
      refine Multiset.map_congr rfl fun j _ => ?_
      exact aeval_pow_card_pow Q α₀ j
    rw [hcongr]
    change ∏ j ∈ Finset.range m, (aeval α₀ Q) ^ (q ^ j) = _
    exact Finset.prod_pow_eq_pow_sum (Finset.range m) (fun j => q ^ j) (aeval α₀ Q)
  have hexp_eq : (∑ j ∈ Finset.range m, q ^ j) * ((q - 1) / 2) = (q ^ m - 1) / 2 := by
    have hgeom_z : ((∑ j ∈ Finset.range m, (q : ℤ) ^ j) * ((q : ℤ) - 1)) = (q : ℤ) ^ m - 1 :=
      geom_sum_mul (q : ℤ) m
    have hgeom_nat : (∑ j ∈ Finset.range m, q ^ j) * (q - 1) = q ^ m - 1 := by
      have h1 : 1 ≤ q := by omega
      have h2 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      zify [h1, h2]
      exact hgeom_z
    have hq_sub : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hq_sub] at hgeom_nat
    calc (∑ j ∈ Finset.range m, q ^ j) * ((q - 1) / 2)
        = (2 * ((∑ j ∈ Finset.range m, q ^ j) * ((q - 1) / 2))) / 2 := by
          rw [Nat.mul_div_cancel_left _ (by omega)]
      _ = ((∑ j ∈ Finset.range m, q ^ j) * (2 * ((q - 1) / 2))) / 2 := by
          congr 1; ring
      _ = (q ^ m - 1) / 2 := by rw [hgeom_nat]
  rw [hres_eq, ← pow_mul, hexp_eq]
  have hψ_eval : ψ (AdjoinRoot.mk P Q) = aeval α₀ Q := by
    rw [AdjoinRoot.lift_mk, aeval_def]
  rw [← hψ_eval, ← map_pow, euler_criterion_adjoinRoot hq4 hPi Q, map_intCast]

private lemma residueSymbol_comm_irred {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) :
    residueSymbol P Q = residueSymbol Q P := by
  classical
  let E := (P * Q).SplittingField
  have hPmE : (P.map (algebraMap K E)).Monic := hPm.map (algebraMap K E)
  have hQmE : (Q.map (algebraMap K E)).Monic := hQm.map (algebraMap K E)
  have hPQ_splits : ((P * Q).map (algebraMap K E)).Splits := Polynomial.SplittingField.splits (P * Q)
  rw [Polynomial.map_mul] at hPQ_splits
  obtain ⟨hPs, hQs⟩ := (Polynomial.splits_mul_iff hPmE.ne_zero hQmE.ne_zero).mp hPQ_splits
  have hP_prod : P.map (algebraMap K E) =
      ((P.map (algebraMap K E)).roots.map (fun α => X - C α)).prod := by
    have h1 := hPs.eq_prod_roots
    rw [hPmE.leadingCoeff, map_one, one_mul] at h1
    exact h1
  have hQ_prod : Q.map (algebraMap K E) =
      ((Q.map (algebraMap K E)).roots.map (fun β => X - C β)).prod := by
    have h1 := hQs.eq_prod_roots
    rw [hQmE.leadingCoeff, map_one, one_mul] at h1
    exact h1
  have haeval_Q : ∀ α : E, aeval α Q =
      ((Q.map (algebraMap K E)).roots.map (fun β => α - β)).prod := by
    intro α
    conv_lhs => rw [aeval_def, eval₂_eq_eval_map, hQ_prod, multiset_prod_eval_X_sub_C]
  have haeval_P : ∀ β : E, aeval β P =
      ((P.map (algebraMap K E)).roots.map (fun α => β - α)).prod := by
    intro β
    conv_lhs => rw [aeval_def, eval₂_eq_eval_map, hP_prod, multiset_prod_eval_X_sub_C]
  have hflip : ((P.map (algebraMap K E)).roots.map (fun α => aeval α Q)).prod =
      (-1 : E) ^ ((P.map (algebraMap K E)).roots.card * (Q.map (algebraMap K E)).roots.card) *
        ((Q.map (algebraMap K E)).roots.map (fun β => aeval β P)).prod := by
    have h1 : ((P.map (algebraMap K E)).roots.map (fun α => aeval α Q)) =
        (P.map (algebraMap K E)).roots.map (fun α =>
          ((Q.map (algebraMap K E)).roots.map (fun β => α - β)).prod) :=
      Multiset.map_congr rfl fun α _ => haeval_Q α
    have h2 : ((Q.map (algebraMap K E)).roots.map (fun β => aeval β P)) =
        (Q.map (algebraMap K E)).roots.map (fun β =>
          ((P.map (algebraMap K E)).roots.map (fun α => β - α)).prod) :=
      Multiset.map_congr rfl fun β _ => haeval_P β
    rw [h1, h2]
    exact multiset_res_flip _ _
  let h := (Fintype.card K - 1) / 2
  have hpow_flip := congr_arg (fun x : E => x ^ h) hflip
  rw [mul_pow, resultant_pow_eq_residueSymbol hq4 hPm hPi E hPs,
    resultant_pow_eq_residueSymbol hq4 hQm hQi E hQs] at hpow_flip
  have heven : h = 2 * ((Fintype.card K - 1) / 4) := by omega
  have hsign1 : ((-1 : E) ^ ((P.map (algebraMap K E)).roots.card *
      (Q.map (algebraMap K E)).roots.card)) ^ h = 1 := by
    rw [← pow_mul, heven, show (P.map (algebraMap K E)).roots.card *
      (Q.map (algebraMap K E)).roots.card * (2 * ((Fintype.card K - 1) / 4)) =
      2 * ((P.map (algebraMap K E)).roots.card * (Q.map (algebraMap K E)).roots.card *
        ((Fintype.card K - 1) / 4)) by ring, pow_mul, neg_one_sq, one_pow]
  rw [hsign1, one_mul] at hpow_flip
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_card_mod_four hq4
  have h2E : (2 : E) ≠ 0 := by
    intro h2z
    apply h2K
    apply (algebraMap K E).injective
    rw [map_ofNat, map_zero]
    exact h2z
  exact (int_cast_inj_sym h2E (residueSymbol_cases Q P) (residueSymbol_cases P Q) hpow_flip).symm

/-! ### Part 4: Factorization into monic irreducibles and multiplicativity of `chi` -/

private lemma eq_of_monic_of_associated {K : Type} [Field K] {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (h : Associated P Q) : P = Q := by
  rcases h with ⟨u, rfl⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, -, hr⟩
  rw [← hr] at hQ ⊢
  have hlc := hQ.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP.leadingCoeff, one_mul] at hlc
  rw [hlc, map_one, mul_one]

open Classical in
private lemma monic_of_mem_normalizedFactors {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0)
    {P : K[X]} (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors f) : P.Monic := by
  obtain ⟨hPi, hnorm, _⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf).mp hP
  exact (Polynomial.normalize_eq_self_iff_monic hPi.ne_zero).mp hnorm

open Classical in
private lemma prod_normalizedFactors_eq_of_monic {K : Type} [Field K] {f : K[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  have hmonic : ∀ m : Multiset K[X], (∀ P ∈ m, P.Monic) → m.prod.Monic := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P ps ih =>
      rw [Multiset.prod_cons]
      exact (hm P (Multiset.mem_cons_self P ps)).mul
        (ih fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
  have hprod_m : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic :=
    hmonic _ fun P hP => monic_of_mem_normalizedFactors hf.ne_zero hP
  exact eq_of_monic_of_associated hprod_m hf
    (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero)

private lemma multiset_double_prod_comm {α : Type*} (L₁ L₂ : Multiset α) (f : α → α → ℤ) :
    (L₁.map (fun x => (L₂.map (fun y => f x y)).prod)).prod =
      (L₂.map (fun y => (L₁.map (fun x => f x y)).prod)).prod := by
  induction L₁ using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    rw [← multiset_prod_map_mul L₂ (fun y => f x y) (fun y => (xs.map (fun z => f z y)).prod)]

private lemma prod_residueSymbol_mul_left {K : Type} [Field K] [Fintype K]
    (hq4 : Fintype.card K % 4 = 1) (L M : Multiset K[X])
    (hM : ∀ Q ∈ M, Irreducible Q) :
    (M.map (residueSymbol L.prod)).prod =
      (L.map (fun P => (M.map (residueSymbol P)).prod)).prod := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero]
    induction M using Multiset.induction_on with
    | empty => simp
    | cons Q qs ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,
        residueSymbol_one_left hq4 (hM Q (Multiset.mem_cons_self Q qs)), one_mul]
      exact ih fun R hR => hM R (Multiset.mem_cons_of_mem hR)
  | cons P ps ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons]
    have hmul : (M.map (residueSymbol (P * ps.prod))).prod =
        (M.map (fun Q => residueSymbol P Q * residueSymbol ps.prod Q)).prod := by
      refine congr_arg Multiset.prod (Multiset.map_congr rfl fun Q hQ => ?_)
      exact residueSymbol_mul_left hq4 (hM Q hQ) P ps.prod
    rw [hmul, multiset_prod_map_mul, ih]

theorem solution_aux : OMA.R_arxiv_1804_09847_R1_H2_R1.H3 := by
  intro K _ _ hq4 A B hAm hBm
  classical
  let LA := UniqueFactorizationMonoid.normalizedFactors A
  let LB := UniqueFactorizationMonoid.normalizedFactors B
  have hLA_irred : ∀ P ∈ LA, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hLB_irred : ∀ Q ∈ LB, Irreducible Q := fun Q hQ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
  have hLA_monic : ∀ P ∈ LA, P.Monic := fun P hP =>
    monic_of_mem_normalizedFactors hAm.ne_zero hP
  have hLB_monic : ∀ Q ∈ LB, Q.Monic := fun Q hQ =>
    monic_of_mem_normalizedFactors hBm.ne_zero hQ
  unfold chi
  calc (LB.map (residueSymbol A)).prod
      = (LB.map (residueSymbol LA.prod)).prod := by
          rw [prod_normalizedFactors_eq_of_monic hAm]
    _ = (LA.map (fun P => (LB.map (residueSymbol P)).prod)).prod :=
          prod_residueSymbol_mul_left hq4 LA LB hLB_irred
    _ = (LA.map (fun P => (LB.map (fun Q => residueSymbol Q P)).prod)).prod := by
          refine congr_arg Multiset.prod (Multiset.map_congr rfl fun P hP => ?_)
          refine congr_arg Multiset.prod (Multiset.map_congr rfl fun Q hQ => ?_)
          exact residueSymbol_comm_irred hq4 (hLA_monic P hP) (hLA_irred P hP)
            (hLB_monic Q hQ) (hLB_irred Q hQ)
    _ = (LB.map (fun Q => (LA.map (fun P => residueSymbol Q P)).prod)).prod :=
          multiset_double_prod_comm LA LB (fun P Q => residueSymbol Q P)
    _ = (LA.map (residueSymbol LB.prod)).prod :=
          (prod_residueSymbol_mul_left hq4 LB LA hLA_irred).symm
    _ = (LA.map (residueSymbol B)).prod := by
          rw [prod_normalizedFactors_eq_of_monic hBm]

end OMA.P_arxiv_1804_09847_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H3 :=
  OMA.P_arxiv_1804_09847_R1_H2_R1_H3.solution_aux
