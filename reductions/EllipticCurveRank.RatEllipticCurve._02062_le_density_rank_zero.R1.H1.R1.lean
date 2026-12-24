import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1

-- Reduction EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H1.R1 of step EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H1
-- Credit: @gearashi

/- The Kummer exact sequence gives the order of Sel₅ as the product of
the orders of E(ℚ)/5E(ℚ) and Sha(E)[5]. Use the product directly, without
assuming a splitting of the sequence. The two factors have exponent
dividing five. A product of order one forces [5] to be onto on E(ℚ). -/

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1

/-- Finiteness of the two Kummer factors. This only asks for finiteness
of the subgroup of Sha killed by five. -/
def H1 : Prop := ∀ E : RatEllipticCurve,
  Finite (E.toWeierstrass.Point ⧸ (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range) ∧
  Finite ↥(nsmulAddMonoidHom (α := ↥E.toWeierstrass.tateShafarevich) 5).ker

/-- Upper bound from Bhargava and Shankar, arXiv:1312.7859, Theorem 31.
The modulus, residue conditions and real sign test are fixed before H
tends to infinity. Only families occupying at least 54.999% are needed. -/
def H2 : Prop :=
  let D := fun E : RatEllipticCurve =>
    Nat.card (E.toWeierstrass.Point ⧸ (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range) *
      Nat.card (nsmulAddMonoidHom (α := ↥E.toWeierstrass.tateShafarevich) 5).ker
  ∀ m : ℤ, 0 < m → ∀ P : ℤ → ℤ → ℤ → Bool,
    ∀ᶠ H : ℕ in atTop, ∀ U : Finset RatEllipticCurve, (U : Set RatEllipticCurve) = heightLE H →
      let F := U.filter fun E => P (E.A % m) (E.B % m) (Int.sign (4 * E.A ^ 3 + 27 * E.B ^ 2))
      54999 * U.card ≤ 100000 * F.card →
        100000 * (∑ E ∈ F, D E) ≤ 600001 * F.card

/-- Twist pairing input from Theorems 6 and 39 of the same paper.
Allow a small excess X when approximating the large families by fixed
congruence conditions (Proposition 34). The parity theorem involves
rational five-torsion, so require injectivity on both curves. -/
def H3 : Prop :=
  let D := fun E : RatEllipticCurve =>
    Nat.card (E.toWeierstrass.Point ⧸ (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range) *
      Nat.card (nsmulAddMonoidHom (α := ↥E.toWeierstrass.tateShafarevich) 5).ker
  ∀ s : RatEllipticCurve → ℕ, (∀ E, D E = 5 ^ s E) →
    ∃ (m : ℤ) (P : ℤ → ℤ → ℤ → Bool), 0 < m ∧
    ∀ᶠ H : ℕ in atTop, ∀ U : Finset RatEllipticCurve, (U : Set RatEllipticCurve) = heightLE H →
      let F := U.filter fun E => P (E.A % m) (E.B % m) (Int.sign (4 * E.A ^ 3 + 27 * E.B ^ 2))
      54999 * U.card ≤ 100000 * F.card ∧
      ∃ X : Finset RatEllipticCurve, 1000000 * X.card ≤ U.card ∧
        ∀ E ∈ F, ∀ E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B →
          E' ∈ F ∧ (E ∉ X →
            Function.Injective (fun Q : E.toWeierstrass.Point => 5 • Q) →
            Function.Injective (fun Q : E'.toWeierstrass.Point => 5 • Q) →
            (Even (s E') ↔ ¬ Even (s E)))

/-- Sparsity of rational five-torsion. A fixed error allowance suffices
here. See Harron and Snowden, arXiv:1311.4920, Theorem 1.5. -/
def H4 : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ U : Finset RatEllipticCurve, (U : Set RatEllipticCurve) = heightLE H →
    ∃ T : Finset RatEllipticCurve, 1000000 * T.card ≤ U.card ∧
      ∀ E ∈ U, E ∉ T → Function.Injective (fun Q : E.toWeierstrass.Point => 5 • Q)

lemma card_five_power {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ x : G, (5 : ℕ) • x = 0) : ∃ n : ℕ, Nat.card G = 5 ^ n := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : IsPGroup 5 (Multiplicative G) := by
    intro x
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact h x.toAdd
  exact hp.exists_card_eq

lemma kummer_power {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (hq : Finite (G ⧸ (nsmulAddMonoidHom (α := G) 5).range))
    (hk : Finite ↥(nsmulAddMonoidHom (α := A) 5).ker) :
    ∃ n : ℕ, Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 5).range) *
      Nat.card (nsmulAddMonoidHom (α := A) 5).ker = 5 ^ n := by
  have q : ∀ x : G ⧸ (nsmulAddMonoidHom (α := G) 5).range, (5 : ℕ) • x = 0 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (↑((5 : ℕ) • g) : G ⧸ (nsmulAddMonoidHom (α := G) 5).range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨g, rfl⟩
  have k : ∀ x : (nsmulAddMonoidHom (α := A) 5).ker, (5 : ℕ) • x = 0 := by
    intro x
    exact Subtype.ext x.property
  obtain ⟨a, ha⟩ := card_five_power q
  obtain ⟨b, hb⟩ := card_five_power k
  exact ⟨a + b, by rw [ha, hb, pow_add]⟩

lemma quotient_one {G : Type*} [AddCommGroup G]
    (h : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 5).range) = 1) :
    Function.Surjective (fun x : G => 5 • x) := by
  intro g
  have he : (↑g : G ⧸ (nsmulAddMonoidHom (α := G) 5).range) = 0 :=
    (Nat.card_eq_one_iff_unique.mp h).1.elim _ _
  rw [QuotientAddGroup.eq_zero_iff] at he
  exact he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H1.lean#L14-L23 (via LTS Wiki)
lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  refine (((Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)).preimage
    (f := fun E : RatEllipticCurve => (E.A, E.B)) ?_).subset fun E hE => ?_
  · rintro ⟨_, _, _, _⟩ - ⟨_, _, _, _⟩ - h
    simp_all
  · simp only [heightLE, Set.mem_setOf_eq, naiveHeight, max_le_iff] at hE
    have := Nat.le_self_pow (n := 3) (by norm_num) E.A.natAbs
    have := Nat.le_self_pow (n := 2) (by norm_num) E.B.natAbs
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    omega

lemma height_nonempty (H : ℕ) (h : 4 ≤ H) : (heightLE H).Nonempty := by
  have hr : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ 1 ∧ (p ^ 6 : ℤ) ∣ 0) := by
    intro p hp hd
    have hd' : p ^ 4 ∣ 1 := by exact_mod_cast hd.1
    have := Nat.le_of_dvd Nat.one_pos hd'
    have := Nat.le_self_pow (n := 4) (by decide) p
    have := hp.two_le
    omega
  exact ⟨⟨1, 0, hr, by norm_num⟩, h⟩

/-- Counting only. Every curve is even, is the twist of an even curve,
or belongs to X, T or the twist of T. No freeness assumption is needed. -/
lemma pair_count {α : Type*} (F X T : Finset α) (s : α → ℕ)
    (τ : α → α) (inv : Function.Involutive τ)
    (good : ∀ x ∈ F, x ∉ X → x ∉ T → τ x ∉ T → ¬ Even (s x) →
      τ x ∈ F ∧ Even (s (τ x))) :
    F.card ≤ 2 * (F.filter fun x => Even (s x)).card + X.card + 2 * T.card := by
  classical
  let A := F.filter fun x => Even (s x)
  have cover : F ⊆ ((A ∪ A.image τ) ∪ X) ∪ (T ∪ T.image τ) := by
    intro x hx
    rw [mem_union, mem_union, mem_union, mem_union]
    by_cases hX : x ∈ X
    · exact Or.inl (Or.inr hX)
    by_cases hT : x ∈ T
    · exact Or.inr (Or.inl hT)
    by_cases ht : τ x ∈ T
    · exact Or.inr (Or.inr (mem_image.mpr ⟨τ x, ht, inv x⟩))
    refine Or.inl (Or.inl ?_)
    by_cases he : Even (s x)
    · exact Or.inl (mem_filter.mpr ⟨hx, he⟩)
    · exact Or.inr (mem_image.mpr ⟨τ x, mem_filter.mpr (good x hx hX hT ht he), inv x⟩)
  have pair (S : Finset α) : (S ∪ S.image τ).card ≤ 2 * S.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right (pair A) _)) (pair T)))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1.H1 := by
  classical
  intro fin avg parity sparse
  let D := fun E : RatEllipticCurve =>
    Nat.card (E.toWeierstrass.Point ⧸ (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range) *
      Nat.card (nsmulAddMonoidHom (α := ↥E.toWeierstrass.tateShafarevich) 5).ker
  have powers (E : RatEllipticCurve) : ∃ n : ℕ, D E = 5 ^ n :=
    kummer_power (G := E.toWeierstrass.Point) (A := ↥E.toWeierstrass.tateShafarevich)
      (fin E).1 (fin E).2
  choose s hs using powers
  have descent (E : RatEllipticCurve) (hz : s E = 0) :
      Function.Surjective (fun Q : E.toWeierstrass.Point => 5 • Q) := by
    have h : D E = 1 := by rw [hs E, hz, pow_zero]
    unfold D at h
    exact quotient_one (Nat.eq_one_of_dvd_one ⟨_, h.symm⟩)
  obtain ⟨m, P, hm, family⟩ := parity s hs
  filter_upwards [eventually_ge_atTop 4, avg m hm P, family, sparse] with H hH mean fam thin
  let U := (heightLE_finite H).toFinset
  have hU : (U : Set RatEllipticCurve) = heightLE H := Set.Finite.coe_toFinset _
  have hu : U.Nonempty :=
    (heightLE_finite H).toFinset_nonempty.mpr (height_nonempty H hH)
  let F := U.filter fun E => P (E.A % m) (E.B % m) (Int.sign (4 * E.A ^ 3 + 27 * E.B ^ 2))
  have sub : F ⊆ U := filter_subset _ _
  obtain ⟨size, X, hx, flip⟩ := fam U hU
  obtain ⟨T, ht, free⟩ := thin U hU
  refine ⟨U, F, s, hU, hu, sub, size, ?_, ?_, fun E _ => descent E⟩
  · let τ : RatEllipticCurve → RatEllipticCurve := fun E =>
      ⟨E.A, -E.B, fun p hp hd => E.reduced p hp ⟨hd.1, dvd_neg.mp hd.2⟩,
        by simpa only [neg_sq] using E.Δ_ne_zero⟩
    have inv : Function.Involutive τ := by
      rintro ⟨a, b, r, d⟩
      simp [τ]
    have cnt : F.card ≤ 2 * (F.filter fun E => Even (s E)).card + X.card + 2 * T.card := by
      apply pair_count F X T s τ inv
      intro E he ne nt nt' odd
      obtain ⟨htw, hop⟩ := flip E he (τ E) rfl rfl
      exact ⟨htw, (hop ne (free E (sub he) nt) (free (τ E) (sub htw) nt')).mpr odd⟩
    change 54999 * U.card ≤ 100000 * F.card at size
    linarith only [size, hx, ht, cnt]
  · have eq : (∑ E ∈ F, 5 ^ s E) = ∑ E ∈ F, D E :=
      sum_congr rfl fun E _ => (hs E).symm
    rw [eq]
    exact mean U hU size

end OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1
