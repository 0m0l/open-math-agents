import OMAStatements.S_mo_253403
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_253403_R1

/-- A prime-order action fixes every root of unity of the same prime degree. -/
def H1 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] [MulSemiringAction G K]
    (g : G) (p : ℕ), p.Prime → orderOf g = p →
    ∀ z : K, z ^ p = 1 → g • z = z

/-- A fixed root of unity is an eigenvalue (up to inversion) for a faithful
cyclic action of the corresponding order. -/
def H2 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] [MulSemiringAction G K] [FaithfulSMul G K]
    (g : G) (n : ℕ), 0 < n → orderOf g = n →
    ∀ z : K, z ^ n = 1 → g • z = z → ∃ x : K, x ≠ 0 ∧ z * (g • x) = x

/-- Taking an additional radical bounds the possible eigenvalues of a periodic
field automorphism that fixes the roots of unity of its period. -/
def H3 : Prop :=
  ∀ (K G : Type) [Field K] [IsAlgClosed K] [Group G] [MulSemiringAction G K]
    (g : G) (n : ℕ), 0 < n → g ^ n = 1 →
    (∀ z : K, z ^ n = 1 → g • z = z) →
    ∀ (c x : K), x ≠ 0 → c ^ n = 1 → g • c = c → g • x = c * x → c ^ 2 = 1

/-- A faithful involution cannot fix a square root of minus one. -/
def H4 : Prop :=
  ∀ (K G : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Group G] [MulSemiringAction G K] [FaithfulSMul G K]
    (g : G) (i : K), g ^ 2 = 1 → i ^ 2 = -1 → g • i = i → g = 1

open scoped BigOperators

private theorem primeActionFixesSmall (G X : Type) [Group G] [MulAction G X]
    [Finite X] (g : G) (p : ℕ) (hp : p.Prime) (hg : orderOf g = p)
    (hX : Nat.card X < p) (x : X) : g • x = x := by
  classical
  let C := Subgroup.zpowers g
  have hc : Nat.card C = p := (Nat.card_zpowers (a := g)).trans hg
  letI : Finite C := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero)
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite (MulAction.orbit C x)
  letI := Fintype.ofFinite (MulAction.stabilizer C x)
  have hd : Nat.card (MulAction.orbit C x) ∣ p := by
    refine ⟨Nat.card (MulAction.stabilizer C x), ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group, ← Nat.card_eq_fintype_card, hc]
  have hb := (Nat.card_le_card_of_injective _ Subtype.val_injective :
    Nat.card (MulAction.orbit C x) ≤ Nat.card X).trans_lt hX
  have ho : Nat.card (MulAction.orbit C x) = 1 :=
    ((Nat.dvd_prime hp).mp hd).resolve_right (ne_of_lt hb)
  haveI := (Nat.card_eq_one_iff_unique.mp ho).1
  let a : C := ⟨g, Subgroup.mem_zpowers g⟩
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨a • x, ⟨a, rfl⟩⟩ : MulAction.orbit C x)
    ⟨x, ⟨1, one_smul C x⟩⟩)

private theorem roots_fixed : H1 := by
  intro K G _ _ _ g p hp hg z hz
  classical
  by_cases h1 : z = 1
  · simp [h1]
  let r := Polynomial.nthRootsFinset p (1 : K)
  let X : SubMulAction G K :=
    { carrier := ↑(r.erase 1)
      smul_mem' := by
        intro a y hy
        obtain ⟨hy1, hyr⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro he
          exact hy1 ((MulSemiringAction.toRingEquiv G K a).injective (by simpa using he))
        · exact Polynomial.map_mem_nthRootsFinset_one hyr
            (MulSemiringAction.toRingEquiv G K a) }
  letI : Finite X := inferInstanceAs (Finite (↑(r.erase 1) : Type))
  have hr : r.card ≤ p :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p (1 : K))
  have hmem : (1 : K) ∈ r := Polynomial.one_mem_nthRootsFinset hp.pos
  have he : (r.erase 1).card < p := by
    rw [Finset.card_erase_of_mem hmem]
    exact (Nat.sub_lt (Finset.card_pos.mpr ⟨1, hmem⟩) Nat.one_pos).trans_le hr
  have hc : Nat.card X < p := by
    change Nat.card (↑(r.erase 1) : Type) < p
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact he
  let y : X := ⟨z, Finset.mem_erase.mpr ⟨h1, (Polynomial.mem_nthRootsFinset hp.pos 1).mpr hz⟩⟩
  exact congrArg Subtype.val (primeActionFixesSmall G X g p hp hg hc y)

private theorem cyclic_eigenvector : H2 := by
  intro K G _ _ _ _ g n hn hg z hz hgz
  classical
  let f : Fin n → K →* K := fun j =>
    (MulSemiringAction.toRingHom G K (g ^ (j : ℕ))).toMonoidHom
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using a.isLt)
      (by simpa [hg] using b.isLt)
    apply smul_left_injective' (α := K)
    funext t
    exact DFunLike.congr_fun hab t
  have hlin : LinearIndependent K (fun j (t : K) => f j t) :=
    (linearIndependent_monoidHom K K).comp f hf
  have hnonzero : ∃ t : K, (∑ j ∈ Finset.range n, z ^ j * ((g ^ j) • t)) ≠ 0 := by
    by_contra! h
    have hsum : (∑ j : Fin n, (z ^ (j : ℕ)) • (fun t : K => f j t)) = 0 := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      change (∑ j : Fin n, z ^ (j : ℕ) * ((g ^ (j : ℕ)) • t)) = 0
      rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j * ((g ^ j) • t))]
      exact h t
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hsum (⟨0, hn⟩ : Fin n)
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using h0)
  obtain ⟨t, ht⟩ := hnonzero
  let w : ℕ → K := fun j => z ^ j * ((g ^ j) • t)
  refine ⟨∑ j ∈ Finset.range n, w j, ht, ?_⟩
  have hgn : g ^ n = 1 := hg ▸ pow_orderOf_eq_one g
  have hshift : ∀ j : ℕ, z * (g • w j) = w (j + 1) := by
    intro j
    simp only [w, smul_mul', smul_pow', hgz, pow_succ' g, mul_smul]
    rw [pow_succ' z, mul_assoc]
  have hend : w n = w 0 := by simp [w, hz, hgn]
  calc
    z * (g • ∑ j ∈ Finset.range n, w j) = ∑ j ∈ Finset.range n, w (j + 1) := by
      change z * DistribSMul.toAddMonoidHom K g (∑ j ∈ Finset.range n, w j) = _
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hshift j)
    _ = ∑ j ∈ Finset.range n, w j := by
      have ha := (Finset.sum_range_succ w n).symm.trans (Finset.sum_range_succ' w n)
      rw [hend] at ha
      exact (add_right_cancel ha).symm

private theorem radical_obstruction : H3 := by
  intro K G _ _ _ _ g n hn hgn hfix c x hx hcn hgc heig
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  have hb0 : b ≠ 0 := by
    intro h
    exact hx (hb.symm.trans (by rw [h, zero_pow hn.ne']))
  let d := (g • b) / b
  have hd : d * b = g • b := div_mul_cancel₀ _ hb0
  have hdn : d ^ n = c := by
    change ((g • b) / b) ^ n = c
    rw [div_pow, ← smul_pow', hb, heig, mul_div_cancel_right₀ _ hx]
  have hd0 : d ≠ 0 := by
    intro h
    have hc0 : c = 0 := hdn.symm.trans (by rw [h, zero_pow hn.ne'])
    rw [hc0, zero_pow hn.ne'] at hcn
    exact zero_ne_one hcn
  let e := (g • d) / d
  have he : e * d = g • d := div_mul_cancel₀ _ hd0
  have hen : e ^ n = 1 := by
    change ((g • d) / d) ^ n = 1
    rw [div_pow, ← smul_pow', hdn, hgc]
    exact div_self (fun h => by simpa [h, zero_pow hn.ne'] using hcn)
  have hge := hfix e hen
  let w := b ^ 2 * d
  have hw : g • w = w * d ^ 2 * e := by
    change g • (b ^ 2 * d) = b ^ 2 * d * d ^ 2 * e
    simp only [smul_mul', smul_pow', ← hd, ← he]
    ring
  have hiter (k : ℕ) : (g ^ k) • w = w * d ^ (2 * k) * e ^ (k * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih]
      simp only [smul_mul', smul_pow', hw, ← he, hge, mul_pow]
      rw [show 2 * (k + 1) = 2 + 2 * k by ring,
        show (k + 1) * (k + 1) = 1 + (2 * k) + (k * k) by ring]
      simp only [pow_add, pow_one]
      ring
  have hh := hiter n
  rw [hgn, one_smul, mul_comm 2 n, pow_mul d, hdn, pow_mul e, hen, one_pow, mul_one] at hh
  exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hb0) hd0)
    (show w * 1 = w * c ^ 2 by simpa using hh)).symm

private theorem involution_moves_i : H4 := by
  intro K G _ _ _ _ _ _ g i hg hi hgi
  apply smul_left_injective' (α := K)
  funext x
  by_contra h
  simp only [one_smul] at h ⊢
  let a := g • x - x
  have ha : a ≠ 0 := sub_ne_zero.mpr h
  have hga : g • a = -a := by
    change g • (g • x - x) = -(g • x - x)
    rw [smul_sub, ← mul_smul, ← pow_two, hg, one_smul, neg_sub]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hb0 : b ≠ 0 := by intro h0; exact ha (by simpa [h0] using hb.symm)
  have heq : (g • b) ^ 2 = (i * b) ^ 2 := by
    rw [← smul_pow', mul_pow, hi, hb, hga, neg_one_mul]
  have hor : g • b = i * b ∨ g • b = -(i * b) := by
    have hm : (g • b - i * b) * (g • b + i * b) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hm).imp (fun h => sub_eq_zero.mp h) (fun h => eq_neg_of_add_eq_zero_left h)
  have hh : g • (g • b) = -b := by
    rcases hor with h' | h'
    · calc
        g • (g • b) = g • (i * b) := congrArg (fun t => g • t) h'
        _ = -b := by rw [smul_mul', hgi, h', ← mul_assoc, ← pow_two, hi, neg_one_mul]
    · calc
        g • (g • b) = g • (-(i * b)) := congrArg (fun t => g • t) h'
        _ = -b := by rw [smul_neg, smul_mul', hgi, h']; rw [mul_neg, neg_neg, ← mul_assoc,
          ← pow_two, hi, neg_one_mul]
  rw [← mul_smul, ← pow_two, hg, one_smul] at hh
  exact hb0 (by linear_combination (1 / 2 : K) * hh)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_253403.main := by
  intro h₁ h₂ h₃ h₄ K _ _ _ G _ _ _ _
  classical
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have noOdd (g : G) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hg : orderOf g = p) : False := by
    letI : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
    letI := IsSepClosed.hasEnoughRootsOfUnity K p
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
    have hfix := h₁ K G g p hp hg
    have hgz := hfix z hz.pow_eq_one
    obtain ⟨x, hx, heig⟩ := h₂ K G g p hp.pos hg z hz.pow_eq_one hgz
    have hgn : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
    have hz0 := hz.ne_zero hp.ne_zero
    have hcz : (z⁻¹) ^ p = 1 := by rw [inv_pow, hz.pow_eq_one, inv_one]
    have he : g • x = z⁻¹ * x := by
      calc
        g • x = z⁻¹ * (z * (g • x)) := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
        _ = z⁻¹ * x := congrArg (fun t => z⁻¹ * t) heig
    have hh := h₃ K G g p hp.pos hgn hfix z⁻¹ x hx hcz (hfix _ hcz) he
    rw [inv_pow, inv_eq_one] at hh
    have hdiv := hz.dvd_of_pow_eq_one 2 hh
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one)
  have hstab : ∀ g : G, g • i = i → g = 1 := by
    intro g hg
    by_contra hg1
    have hn : Nat.card (MulAction.stabilizer G i) ≠ 1 := by
      intro hc
      haveI := (Nat.card_eq_one_iff_unique.mp hc).1
      exact hg1 (congrArg Subtype.val (Subsingleton.elim
        (⟨g, hg⟩ : MulAction.stabilizer G i) 1))
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
    have hpa : orderOf (a : G) = p := by
      simpa [Subgroup.orderOf_coe] using ha
    by_cases h2 : p = 2
    · have hasq : (a : G) ^ 2 = 1 := (hpa.trans h2) ▸ pow_orderOf_eq_one (a : G)
      have ha1 := h₄ K G (a : G) i hasq hi a.property
      simpa [ha1, h2] using hpa
    · exact noOdd a p hp h2 hpa
  let s : Finset K := {i, -i}
  have hmem (g : G) : g • i ∈ s := by
    have hi' : (g • i) ^ 2 = i ^ 2 := by rw [← smul_pow', hi, smul_neg, smul_one]
    have hm : (g • i - i) * (g • i + i) = 0 := by linear_combination hi'
    simpa [s] using (mul_eq_zero.mp hm).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hinj : Function.Injective (fun g : G => (⟨g • i, hmem g⟩ : ↥s)) := by
    intro a b hab
    have he : (b⁻¹ * a) • i = i := by
      rw [mul_smul, show a • i = b • i from congrArg Subtype.val hab, ← mul_smul,
        inv_mul_cancel, one_smul]
    exact (inv_mul_eq_one.mp (hstab _ he)).symm
  have hc : Nat.card G ≤ Nat.card ↥s := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at hc
  exact hc.trans ((Finset.card_insert_le _ _).trans (by simp [s]))

end OMA.R_mo_253403_R1
