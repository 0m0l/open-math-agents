import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Uniform energy when all of one prime power is on a single side

Codex d6d80914 proved the Fourier congruence, budget and uniformity argument.
Codex 4e1cd5b1 proved the full prime-power geometry and the collision estimate
for every intermediate projection, extending the argument of Antigravity 62c1c436.
-/

/-!
For a prime power entirely on one side, lift the three-axis description
to the full prime power. Bound both unit mass and every projected collision
count by a common central population.

Codex 4e1cd5b1, adapting the simple-factor geometry of Antigravity 62c1c436
and the earlier joint axes argument with Codex d6d80914.
-/
namespace Unsplit
namespace Arms
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
private lemma castHom_units_surjective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : (ZMod m)ˣ) : ∃ u : (ZMod N)ˣ, ZMod.castHom hmN (ZMod m) (u : ZMod N) = (w : ZMod m) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hm0 : m ≠ 0 := NeZero.ne m
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hmN, hN0⟩
  let A := ∏ p ∈ m.primeFactors, p ^ (N.factorization p)
  let B := ∏ p ∈ N.primeFactors \ m.primeFactors, p ^ (N.factorization p)
  have hAB : A * B = N := by
    dsimp [A, B]
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact Nat.prod_factorization_pow_eq_self hN0
  have hcopAB : A.Coprime B := by
    dsimp [A, B]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have hne : p ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow_left _).pow_right _
  have hmA : m ∣ A := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    dsimp [A]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN p)
  have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hN0 hAB.symm
  have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hN0 hAB.symm
  have : NeZero A := ⟨hA0⟩
  have : NeZero B := ⟨hB0⟩
  have hw_cop_m : (w : ZMod m).val.Coprime m :=
    (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact (hw_cop_m.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hunitA : IsUnit (((w : ZMod m).val : ZMod A)) :=
    (ZMod.isUnit_iff_coprime _ A).mpr hw_cop_A
  let e : ZMod (A * B) ≃+* ZMod A × ZMod B := ZMod.chineseRemainder hcopAB
  let eN : ZMod N ≃+* ZMod A × ZMod B := (ZMod.ringEquivCongr hAB.symm).trans e
  let a0 : ZMod A × ZMod B := (((w : ZMod m).val : ZMod A), (1 : ZMod B))
  have ha0_unit : IsUnit a0 := by
    rw [Prod.isUnit_iff]
    exact ⟨hunitA, isUnit_one⟩
  have hu_unit : IsUnit (eN.symm a0) := ha0_unit.map eN.symm.toRingHom
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_⟩
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) =
      ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private lemma nu_eq_of_gcd {N : ℕ} [NeZero N] {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) (y : ZMod N) :
    nu X y = nu X ((y.val.gcd N : ℕ) : ZMod N) := by
  let d := y.val.gcd N
  let m := N / d
  let q := y.val / d
  have hdN : d ∣ N := Nat.gcd_dvd_right y.val N
  have hdy : d ∣ y.val := Nat.gcd_dvd_left y.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdN) hd_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmN : m ∣ N := Nat.div_dvd_of_dvd hdN
  have hcop : q.Coprime m := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime q m).mpr hcop
  obtain ⟨u, hu⟩ := castHom_units_surjective hmN w
  have huq : (((u : ZMod N).val : ℕ) : ZMod m) = (q : ZMod m) := by
    have h1 : ZMod.castHom hmN (ZMod m) (u : ZMod N) = (q : ZMod m) := hu.trans hw
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast] at h1
    exact h1
  have hmodeq : (u : ZMod N).val ≡ q [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp huq
  have hmodeq_mul : (u : ZMod N).val * d ≡ q * d [MOD m * d] := by
    change (u : ZMod N).val * d % (m * d) = q * d % (m * d)
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * d) hmodeq
  rw [Nat.div_mul_cancel hdN, Nat.div_mul_cancel hdy] at hmodeq_mul
  have hmul_eq : (u : ZMod N) * (d : ZMod N) = y := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ N).mpr hmodeq_mul
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact hcast
  conv_lhs => rw [← hmul_eq]
  exact horbit u (d : ZMod N)

private lemma prim_split {N p : ℕ} {S : Finset (ZMod N)} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1 : ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t, ht, ne⟩ := bad
  refine ⟨t, ht, fun h => ne ?_⟩
  change f (t - x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma triple_residues {N r : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a, ha⟩ := non
  obtain ⟨b, hb, hb'⟩ := prim_split hr d hs (x := a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2 : ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3 : ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3 : ℕ) : ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u, hu⟩ := castHom_units_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := hu
  have v : 0 < nu S (↑u * (a - b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
  obtain ⟨⟨c, e⟩, m⟩ := card_pos.mp v
  obtain ⟨m, ce⟩ := mem_filter.mp m
  obtain ⟨hc, he⟩ := mem_product.mp m
  have W : 2 * (f a - f b) = f c - f e := by
    change ↑u * (a - b) = c - e at ce
    have H := congrArg f ce
    rwa [map_mul, u2, map_sub, map_sub] at H
  refine ⟨a, ha, b, hb, ?_⟩
  by_contra! h
  have alt (x) (hx : x ∈ S) : f a = f x ∨ f b = f x := by
    by_cases w : f a = f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k | k <;> rcases alt e he with l | l <;> rw [← k, ← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center_axes {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x = f y ∨ g x = g y ∨ h x = h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i = x ∧ g i = y) ∨ (f i = x ∧ h i = z) ∨ (g i = y ∧ h i = z) := by
  have twin : ∃ a b, f a = f b ∧ g a = g b ∧ h a ≠ h b := by
    obtain ⟨a, b, c, ab, ac, bc⟩ := tri
    obtain ⟨d, hd⟩ := nonf a
    obtain ⟨e, he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a, b, fac, gac, hab⟩ := twin
  obtain ⟨c, hc⟩ := nonf a
  obtain ⟨d, hd⟩ := nong a
  have cover (i) : f i = f a ∨ g i = g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a, g a, h c, fun i => ?_⟩
  grind

/-- Unified three-axes structure for `S`: center `(x0, y0)` mod `(p, q)` with constant `r`-residue
`zP` on the `p`-off-center arm and `zQ` on the `q`-off-center arm. -/
private def ThreeAxes {N p q r : ℕ} (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (S : Finset (ZMod N)) (x0 : ZMod p) (y0 : ZMod q) (zP zQ : ZMod r) : Prop :=
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  ∀ x ∈ S,
    (fp x = x0 ∧ fq x = y0) ∨
    (fp x ≠ x0 ∧ fq x = y0 ∧ fr x = zP) ∨
    (fp x = x0 ∧ fq x ≠ y0 ∧ fr x = zQ)

private lemma axes_of_nu1_zero {N M p q r a b k : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r^k)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hnu1 : nu S 1 = 0) :
    ∃ (x0 : ZMod p) (y0 : ZMod q) (z0 : ZMod r), ThreeAxes hpN hqN hrN S x0 y0 z0 z0 := by
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  have hpair : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y ∨ fq x = fq y ∨ fr x = fr y := by
    intro x hx y hy
    by_contra hno
    push Not at hno
    obtain ⟨hnp, hnq, hnr⟩ := hno
    have hndiv : ∀ (l : ℕ) (hl : l.Prime) (hlN : l ∣ N),
        ZMod.castHom hlN (ZMod l) x ≠ ZMod.castHom hlN (ZMod l) y → ¬ l ∣ (x - y).val := by
      intro l _ hlN hne hdiv
      apply hne
      have h0 : ZMod.castHom hlN (ZMod l) (x - y) = 0 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdiv
      rwa [map_sub, sub_eq_zero] at h0
    have hcop_p : (x - y).val.Coprime (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr (hndiv p hp hpN hnp)).symm.pow_right a
    have hcop_q : (x - y).val.Coprime (q ^ b) :=
      (hq.coprime_iff_not_dvd.mpr (hndiv q hq hqN hnq)).symm.pow_right b
    have hcop_r : (x - y).val.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr (hndiv r hr hrN hnr)).symm
    have hgcd1 : (x - y).val.gcd N = 1 := by
      have hg : (x - y).val.gcd N = (x - y).val.gcd (p ^ a * q ^ b * r^k) :=
        congrArg (Nat.gcd _) (hN.trans (by rw [hM]))
      rw [hg]
      exact ((hcop_p.mul_right hcop_q).mul_right (hcop_r.pow_right k)).gcd_eq_one
    have hpos : 0 < nu S (x - y) := by
      unfold nu
      exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
    rw [nu_eq_of_gcd horb (x - y), hgcd1, Nat.cast_one, hnu1] at hpos
    omega
  have hnon_p : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fp j.1 ≠ fp i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hp hpN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hnon_q : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fq j.1 ≠ fq i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hq hqN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hnon_r : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fr j.1 ≠ fr i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hr hrN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hraw : ∃ (x0 : ZMod p) (y0 : ZMod q) (z0 : ZMod r),
      ∀ x ∈ S, (fp x = x0 ∧ fq x = y0) ∨ (fp x = x0 ∧ fr x = z0) ∨ (fq x = y0 ∧ fr x = z0) := by
    by_cases hq5 : 5 ≤ q
    · obtain ⟨a1, ha1, b1, hb1, c1, hc1, h1, h2, h3⟩ :=
        triple_residues hq hq5 hqN hSne hprim horb
      obtain ⟨x0, z0, y0, hall⟩ := center_axes
        (fun i : {x // x ∈ S} => fp i.1) (fun i => fr i.1) (fun i => fq i.1)
        hnon_p hnon_r
        (fun i j => by
          rcases hpair i.1 i.2 j.1 j.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h))
        ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, h1, h2, h3⟩
      refine ⟨x0, y0, z0, fun x hx => ?_⟩
      rcases hall ⟨x, hx⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr (Or.inl ⟨h1', h2'⟩)
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr (Or.inr ⟨h2', h1'⟩)
    · have hq_ne4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have hp2 : p = 2 := by have := hp.two_le; have := hq.two_le; omega
      have hq3 : q = 3 := by have := hp.two_le; have := hq.two_le; omega
      have hr5 : 5 ≤ r := by
        have := hr.two_le
        by_contra hlt
        have : r = 4 := by omega
        rw [this] at hr
        exact absurd hr (by decide)
      obtain ⟨a1, ha1, b1, hb1, c1, hc1, h1, h2, h3⟩ :=
        triple_residues hr hr5 hrN hSne hprim horb
      obtain ⟨x0, y0, z0, hall⟩ := center_axes
        (fun i : {x // x ∈ S} => fp i.1) (fun i => fq i.1) (fun i => fr i.1)
        hnon_p hnon_q
        (fun i j => hpair i.1 i.2 j.1 j.2)
        ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, h1, h2, h3⟩
      exact ⟨x0, y0, z0, fun x hx => hall ⟨x, hx⟩⟩
  obtain ⟨x0, y0, z0, hall⟩ := hraw
  refine ⟨x0, y0, z0, fun x hx => ?_⟩
  by_cases hpx : fp x = x0
  · by_cases hqy : fq x = y0
    · exact Or.inl ⟨hpx, hqy⟩
    · rcases hall x hx with ⟨_, hq'⟩ | ⟨_, hz'⟩ | ⟨hq', _⟩
      · exact absurd hq' hqy
      · exact Or.inr (Or.inr ⟨hpx, hqy, hz'⟩)
      · exact absurd hq' hqy
  · rcases hall x hx with ⟨hp', _⟩ | ⟨hp', _⟩ | ⟨hq', hz'⟩
    · exact absurd hp' hpx
    · exact absurd hp' hpx
    · exact Or.inr (Or.inl ⟨hpx, hq', hz'⟩)


private lemma half {R t : ℕ} (p : 0 < R) (n : ¬R∣t) (d : R∣2*t) : 2*(t%R)=R := by
  have div : R∣2*(t%R) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp d
  have lo : 0 < t%R := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr n)
  obtain ⟨j,hj⟩ := div
  have small := Nat.mod_lt t p
  have le : j < 2 := Nat.lt_of_mul_lt_mul_left (by omega : R*j < R*2)
  have ne : j ≠ 0 := by intro e;rw [e,mul_zero] at hj;omega
  rwa [show j=1 by omega,mul_one] at hj

private lemma full_axes {N M R p q r a b k : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p<q) (pr : p≠r) (qr : q≠r)
    (ha : 4≤a) (hb : 4≤b) (hk : 2≤k) (er : R=r^k) (em : M=p^a*q^b) (en : N=M*R)
    (pn : p∣N) (qn : q∣N) (rn : R∣N)
    (S : Finset (ZMod N)) (ps : IsPrimitive S)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (support : ∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val))
    (same : ∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N,
      z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) :
    ∃ (x0 : ZMod p) (y0 : ZMod q) (u v : ZMod R), ThreeAxes pn qn rn S x0 y0 u v := by
  let f := ZMod.castHom pn (ZMod p)
  let g := ZMod.castHom qn (ZMod q)
  let h := ZMod.castHom rn (ZMod R)
  have rpos := hr.pos
  have rp : 4 ≤ R := by
    rw [er]
    exact le_trans (Nat.pow_le_pow_left hr.two_le 2) (Nat.pow_le_pow_right rpos hk)
  have nn : 1<N := by
    have := Nat.le_of_dvd (NeZero.pos N) rn
    omega
  have z : nu S 1=0 := by
    by_contra n
    have v : (1:ZMod N).val=1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt nn)
    have w := support 1 (by rw [v];exact Nat.coprime_one_left _) n
    rw [v,mul_one] at w
    rcases w with d|⟨_,d⟩
    · have := Nat.le_of_dvd (by decide : 0<1) d;omega
    · have := Nat.le_of_dvd (by decide : 0<2) d;omega
  obtain ⟨p0,pm,_⟩ := prim_split hp pn ps (x:=0)
  have rn' : r ∣ N := dvd_trans (dvd_pow_self _ (by omega : k≠0)) (by rwa [←er])
  obtain ⟨x0,y0,z0,ax⟩ := axes_of_nu1_zero hp hq hr pq pr qr (by omega)
    (by omega) em (show N=M*r^k by rw [←er,en]) pn qn rn' ⟨p0,pm⟩ ps inv z
  have pick {l : ℕ} (hl : l.Prime) (ln : l∣N) (x : ZMod l) :
      ∃ t∈S, ZMod.castHom ln (ZMod l) t ≠ x := by
    have : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨t,tm,ne⟩ := prim_split hl ln ps (x:=(x.val:ZMod N))
    rw [map_natCast,ZMod.natCast_zmod_val] at ne
    exact ⟨t,tm,ne⟩
  obtain ⟨u,um,ux⟩ := pick hp pn x0
  obtain ⟨v,vm,vy⟩ := pick hq qn y0
  have fg : ∀ t∈S, f t ≠ x0 → g t = y0 := by
    intro t tm off
    rcases ax t tm with ⟨eq,_⟩|⟨_,e,_⟩|⟨eq,_⟩
    · exact (off eq).elim
    · exact e
    · exact (off eq).elim
  have gf : ∀ t∈S, g t ≠ y0 → f t = x0 := by
    intro t tm off
    exact Classical.byContradiction fun ne => off (fg t tm ne)
  have cross (x : ZMod N) (hx : x∈S) (xo : f x ≠ x0)
      (y : ZMod N) (hy : y∈S) (yo : g y ≠ y0) :
      (x-y).val.Coprime M ∧ nu S (x-y) ≠ 0 := by
    have co {l : ℕ} (hl : l.Prime) (ln : l∣N)
        (ne : ZMod.castHom ln (ZMod l) x ≠ ZMod.castHom ln (ZMod l) y) :
        (x-y).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [←map_sub,← ZMod.natCast_zmod_val (x-y),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    refine ⟨?_,(show 0<nu S (x-y) from card_pos.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩).ne'⟩
    rw [em]
    exact ((co hp pn (fun e => xo (e.trans (gf y hy yo)))).pow_right a).mul_right
      ((co hq qn (fun e => yo (e.symm.trans (fg x hx xo)))).pow_right b)
  have const : ∀ x y : ZMod N, x.val.Coprime M ∧ nu S x≠0 →
      y.val.Coprime M ∧ nu S y≠0 → h x=h y := by
    intro x y hx hy
    have iff := same x hx.1 hx.2 y hy.1 hy.2
    have mod : x.val % R = y.val % R := by
      by_cases d : R∣x.val
      · rw [Nat.mod_eq_zero_of_dvd d,Nat.mod_eq_zero_of_dvd (iff.mp d)]
      have dn := mt iff.mpr d
      have h1 := half (by omega : 0<R) d ((support x hx.1 hx.2).resolve_left d).2
      have h2 := half (by omega : 0<R) dn ((support y hy.1 hy.2).resolve_left dn).2
      omega
    simp only [h,ZMod.castHom_apply,ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  have both := cross u um ux v vm vy
  refine ⟨x0,y0,h u,h v,?_⟩
  intro t tm
  by_cases tx : f t=x0
  · by_cases ty : g t=y0
    · exact Or.inl ⟨tx,ty⟩
    have eq := const _ _ (cross u um ux t tm ty) both
    rw [map_sub,map_sub] at eq
    exact Or.inr (Or.inr ⟨tx,ty,by change h t = h v; exact sub_right_inj.mp eq⟩)
  · have eq := const _ _ (cross t tm tx v vm vy) both
    rw [map_sub,map_sub] at eq
    exact Or.inr (Or.inl ⟨tx,fg t tm tx,by change h t = h u; exact sub_left_inj.mp eq⟩)


private lemma threeAxes_U_bound {N M p q r a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : M = p ^ a * q ^ b) (_hN : N = M * r)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} {x0 : ZMod p} {y0 : ZMod q} {zP zQ : ZMod r}
    (hax : ThreeAxes hpN hqN hrN S x0 y0 zP zQ) :
    let fp := ZMod.castHom hpN (ZMod p)
    let fq := ZMod.castHom hqN (ZMod q)
    let Cset := S.filter fun x => fp x = x0 ∧ fq x = y0
    2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤ (S.card - Cset.card) ^ 2 := by
  intro fp fq Cset
  let Parm := S.filter fun x => fp x ≠ x0 ∧ fq x = y0
  let Qarm := S.filter fun x => fp x = x0 ∧ fq x ≠ y0
  have hpart : Cset.card + Parm.card + Qarm.card = S.card := by
    have hd1 : Disjoint Cset Parm := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    have hd2 : Disjoint (Cset ∪ Parm) Qarm := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hne := (mem_filter.mp h2).2.2
      rcases mem_union.mp h1 with h | h
      · exact hne (mem_filter.mp h).2.2
      · exact hne (mem_filter.mp h).2.2
    have hun : (Cset ∪ Parm) ∪ Qarm = S := by
      ext x
      simp only [mem_union, mem_filter, Cset, Parm, Qarm]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases hax x hx with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h1, h2⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hun]
  have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
      (Parm ×ˢ Qarm) ∪ (Qarm ×ˢ Parm) := by
    intro ⟨u, v⟩ huv
    obtain ⟨huvS, hcop⟩ := mem_filter.mp huv
    obtain ⟨hu, hv⟩ := mem_product.mp huvS
    have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
    have hnp : fp u ≠ fp v := by
      intro heq
      have h0 : fp (u - v) = 0 := by rw [map_sub, heq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm) h0
    have hnq : fq u ≠ fq v := by
      intro heq
      have h0 : fq (u - v) = 0 := by rw [map_sub, heq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact (hq.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hqM).symm) h0
    rcases hax u hu with ⟨hup, huq⟩ | ⟨hup, huq, _⟩ | ⟨hup, huq, _⟩ <;>
      rcases hax v hv with ⟨hvp, hvq⟩ | ⟨hvp, hvq, _⟩ | ⟨hvp, hvq, _⟩
    · exact absurd (hup.trans hvp.symm) hnp
    · exact absurd (huq.trans hvq.symm) hnq
    · exact absurd (hup.trans hvp.symm) hnp
    · exact absurd (huq.trans hvq.symm) hnq
    · exact absurd (huq.trans hvq.symm) hnq
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu, hup, huq⟩, mem_filter.mpr ⟨hv, hvp, hvq⟩⟩))
    · exact absurd (hup.trans hvp.symm) hnp
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨hu, hup, huq⟩, mem_filter.mpr ⟨hv, hvp, hvq⟩⟩))
    · exact absurd (hup.trans hvp.symm) hnp
  have hU_le : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤
      2 * Parm.card * Qarm.card := by
    calc ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card
        ≤ ((Parm ×ˢ Qarm) ∪ (Qarm ×ˢ Parm)).card := card_le_card hsub
      _ ≤ (Parm ×ˢ Qarm).card + (Qarm ×ˢ Parm).card := card_union_le _ _
      _ = 2 * Parm.card * Qarm.card := by rw [card_product, card_product]; ring
  have hdiff : Parm.card + Qarm.card = S.card - Cset.card := by omega
  have hamgm : 4 * Parm.card * Qarm.card ≤ (Parm.card + Qarm.card) ^ 2 := by
    have : 0 ≤ ((Parm.card : ℤ) - (Qarm.card : ℤ)) ^ 2 := sq_nonneg _
    have hZ : 4 * (Parm.card : ℤ) * (Qarm.card : ℤ) ≤ ((Parm.card : ℤ) + (Qarm.card : ℤ)) ^ 2 := by linarith
    exact_mod_cast hZ
  rw [hdiff] at hamgm
  linarith



private lemma collisions {N M p q r a b : ℕ} [NeZero N] [NeZero M]
    (hcopMr : M.Coprime r) (D L : ℕ) (d : D∣r) (e : N=L*D)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} {x0 : ZMod p} {y0 : ZMod q} {zP zQ : ZMod r}
    (hax : ThreeAxes hpN hqN hrN S x0 y0 zP zQ) :
    let fp := ZMod.castHom hpN (ZMod p)
    let fq := ZMod.castHom hqN (ZMod q)
    let Cset := S.filter fun x => fp x = x0 ∧ fq x = y0
    ((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).card ≤ S.card + (D - 1) * Cset.card := by
  intro fp fq Cset
  let fr := ZMod.castHom hrN (ZMod r)
  have hMN : M ∣ N := ⟨r, hN⟩
  have pos : 0 < L*D := e ▸ NeZero.pos N
  have lp : 0 < L := Nat.pos_of_mul_pos_right pos
  have dp : 0 < D := Nat.pos_of_mul_pos_left pos
  have ml : M ∣ L := by
    apply Nat.dvd_of_mul_dvd_mul_right dp
    rw [←e,hN]
    exact Nat.mul_dvd_mul_left M d
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have heq_of_M_r : ∀ u v : ZMod N, u.val % M = v.val % M → fr u = fr v → u = v := by
    intro u v hmod hr_eq
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hsubM : M ∣ (u - v).val := by
      have h0 : ZMod.castHom hMN (ZMod M) (u - v) = 0 := by rw [map_sub, hM_eq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsubr : r ∣ (u - v).val := by
      have h0 : fr (u - v) = 0 := by rw [map_sub, hr_eq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsubN : N ∣ (u - v).val := (dvd_of_eq hN).trans (hcopMr.mul_dvd_of_dvd_of_dvd hsubM hsubr)
    have hz : (u - v).val = 0 := Nat.eq_zero_of_dvd_of_lt hsubN (ZMod.val_lt _)
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
  have hfp_of_mod : ∀ u v : ZMod N, u.val % M = v.val % M → fp u = fp v := by
    intro u v hmod
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hfac : fp = (ZMod.castHom hpM (ZMod p)).comp (ZMod.castHom hMN (ZMod M)) :=
      (ZMod.castHom_comp hpM hMN).symm
    change fp u = fp v
    rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
  have hfq_of_mod : ∀ u v : ZMod N, u.val % M = v.val % M → fq u = fq v := by
    intro u v hmod
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hfac : fq = (ZMod.castHom hqM (ZMod q)).comp (ZMod.castHom hMN (ZMod M)) :=
      (ZMod.castHom_comp hqM hMN).symm
    change fq u = fq v
    rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1)]
  have hfib_le : ∀ u ∈ S,
      (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u).card ≤
        if u ∈ Cset then D else 1 := by
    intro u hu
    split_ifs with huC
    · rw [←card_range D]
      apply card_le_card_of_injOn (fun z => z.2.val / L)
      · intro z _
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul lp).mpr
          (by rw [mul_comm D,←e];exact ZMod.val_lt _))
      · intro z1 hz1 z2 hz2 hfr
        simp only [mem_coe, mem_filter] at hz1 hz2
        have h1 : z1.1 = z2.1 := hz1.2.trans hz2.2.symm
        have hm : z1.2.val % L = z2.2.val % L := by
          rw [← hz1.1.2, h1, hz2.1.2]
        have hv : z1.2.val=z2.2.val := (Nat.mod_add_div _ L).symm.trans
          ((congrArg₂ (·+·) hm (congrArg (L*·) hfr)).trans (Nat.mod_add_div _ L))
        exact Prod.ext h1 (by simpa using congrArg (fun n : ℕ => (n:ZMod N)) hv)
    · have hsub1 : (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u) ⊆
          {(u, u)} := by
        intro ⟨u', v⟩ hz
        simp only [mem_filter, mem_product] at hz
        obtain ⟨⟨⟨_, hv⟩, hmod⟩, hu'⟩ := hz
        change u' = u at hu'
        subst u'
        simp only [mem_singleton, Prod.mk.injEq, true_and]
        have hmod : u.val % M=v.val % M := Nat.ModEq.of_dvd ml hmod
        have hfp : fp u = fp v := hfp_of_mod u v hmod
        have hfq : fq u = fq v := hfq_of_mod u v hmod
        have hfr : fr u = fr v := by
          rcases hax u hu with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact absurd (mem_filter.mpr ⟨hu, h1, h2⟩) huC
          · rcases hax v hv with ⟨k1, _⟩ | ⟨_, _, k3⟩ | ⟨k1, _, _⟩
            · exact absurd (hfp.trans k1) h1
            · exact h3.trans k3.symm
            · exact absurd (hfp.trans k1) h1
          · rcases hax v hv with ⟨_, k2⟩ | ⟨_, k2, _⟩ | ⟨_, _, k3⟩
            · exact absurd (hfq.trans k2) h2
            · exact absurd (hfq.trans k2) h2
            · exact h3.trans k3.symm
        exact (heq_of_M_r u v hmod hfr).symm
      exact (card_le_card hsub1).trans (by simp)
  calc ∑ u ∈ S, (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u).card
      ≤ ∑ u ∈ S, (if u ∈ Cset then D else 1) := sum_le_sum hfib_le
    _ = D * Cset.card + (S.card - Cset.card) := by
        rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
        have hf1 : S.filter (fun u => u ∈ Cset) = Cset := by
          ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
        have hf2 : (S.filter (fun u => u ∉ Cset)).card + Cset.card = S.card := by
          have := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u ∈ Cset)
          rw [hf1] at this; omega
        rw [hf1, mul_comm]; omega
    _ = S.card + (D - 1) * Cset.card := by
        have hC_le : Cset.card ≤ S.card := card_le_card (filter_subset _ _)
        have hr1 : 1 ≤ D := dp
        have hmul : (D - 1) * Cset.card + Cset.card = D * Cset.card := by
          calc (D - 1) * Cset.card + Cset.card = (D - 1 + 1) * Cset.card := by ring
            _ = D * Cset.card := by rw [Nat.sub_add_cancel hr1]
        omega




end Arms
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
open Arms

theorem bounds :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) →
    ∃ B : ℕ, B≤S.card ∧
      2*((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card ≤ (S.card-B)^2 ∧
      ∀ D L : ℕ, D∣R → N=L*D → ((S ×ˢ S).filter fun z => z.1.val%L=z.2.val%L).card ≤ S.card+(D-1)*B := by
  intro N M R p q r a b k _ _ hp hq hr pq pr qr ha hb hk er em en S ps inv support same
  have mn : M ∣ N := ⟨R,en⟩
  have rn : R ∣ N := ⟨M,en.trans (mul_comm M R)⟩
  have pm : p ∣ M := by rw [em]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qm : q ∣ M := by rw [em]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have pn := pm.trans mn
  have qn := qm.trans mn
  have co : M.Coprime R := by
    rw [em,er]
    exact ((((Nat.coprime_primes hp hr).mpr pr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr qr).pow_left b)).pow_right k
  obtain ⟨x,y,u,v,ax⟩ := full_axes hp hq hr pq pr qr ha hb hk er em en pn qn rn S ps inv support same
  refine ⟨(S.filter fun z => ZMod.castHom pn (ZMod p) z=x ∧ ZMod.castHom qn (ZMod q) z=y).card,
    card_le_card (filter_subset _ _),
    threeAxes_U_bound hp hq (by omega) (by omega) em en pn qn rn ax,?_⟩
  intro D L d e
  exact collisions co D L d e (by omega) (by omega) em en pn qn rn ax

end Unsplit

/-!
Uniform Fourier magnitudes when a prime divides just one cardinality.
Codex d6d80914 adapting LinearGeom by Antigravity 62c1c436 and GeneralGain by Codex 4e1cd5b1.
Includes UnsplitJump and UnsplitBudget. The only geometry input is Unsplit.bounds.
-/

namespace Unsplit
open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma castHom_units_surjective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : (ZMod m)ˣ) : ∃ u : (ZMod N)ˣ, ZMod.castHom hmN (ZMod m) (u : ZMod N) = (w : ZMod m) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hm0 : m ≠ 0 := NeZero.ne m
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hmN, hN0⟩
  let A := ∏ p ∈ m.primeFactors, p ^ (N.factorization p)
  let B := ∏ p ∈ N.primeFactors \ m.primeFactors, p ^ (N.factorization p)
  have hAB : A * B = N := by
    dsimp [A, B]
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact Nat.prod_factorization_pow_eq_self hN0
  have hcopAB : A.Coprime B := by
    dsimp [A, B]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have hne : p ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow_left _).pow_right _
  have hmA : m ∣ A := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    dsimp [A]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN p)
  have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hN0 hAB.symm
  have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hN0 hAB.symm
  have : NeZero A := ⟨hA0⟩
  have : NeZero B := ⟨hB0⟩
  have hw_cop_m : (w : ZMod m).val.Coprime m :=
    (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact (hw_cop_m.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hunitA : IsUnit (((w : ZMod m).val : ZMod A)) :=
    (ZMod.isUnit_iff_coprime _ A).mpr hw_cop_A
  let e : ZMod (A * B) ≃+* ZMod A × ZMod B := ZMod.chineseRemainder hcopAB
  let eN : ZMod N ≃+* ZMod A × ZMod B := (ZMod.ringEquivCongr hAB.symm).trans e
  let a0 : ZMod A × ZMod B := (((w : ZMod m).val : ZMod A), (1 : ZMod B))
  have ha0_unit : IsUnit a0 := by
    rw [Prod.isUnit_iff]
    exact ⟨hunitA, isUnit_one⟩
  have hu_unit : IsUnit (eN.symm a0) := ha0_unit.map eN.symm.toRingHom
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_⟩
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) =
      ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private lemma nu_eq_of_gcd {N : ℕ} [NeZero N] {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) (y : ZMod N) :
    nu X y = nu X ((y.val.gcd N : ℕ) : ZMod N) := by
  let d := y.val.gcd N
  let m := N / d
  let q := y.val / d
  have hdN : d ∣ N := Nat.gcd_dvd_right y.val N
  have hdy : d ∣ y.val := Nat.gcd_dvd_left y.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdN) hd_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmN : m ∣ N := Nat.div_dvd_of_dvd hdN
  have hcop : q.Coprime m := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime q m).mpr hcop
  obtain ⟨u, hu⟩ := castHom_units_surjective hmN w
  have huq : (((u : ZMod N).val : ℕ) : ZMod m) = (q : ZMod m) := by
    have h1 : ZMod.castHom hmN (ZMod m) (u : ZMod N) = (q : ZMod m) := hu.trans hw
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast] at h1
    exact h1
  have hmodeq : (u : ZMod N).val ≡ q [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp huq
  have hmodeq_mul : (u : ZMod N).val * d ≡ q * d [MOD m * d] := by
    change (u : ZMod N).val * d % (m * d) = q * d % (m * d)
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * d) hmodeq
  rw [Nat.div_mul_cancel hdN, Nat.div_mul_cancel hdy] at hmodeq_mul
  have hmul_eq : (u : ZMod N) * (d : ZMod N) = y := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ N).mpr hmodeq_mul
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact hcast
  conv_lhs => rw [← hmul_eq]
  exact horbit u (d : ZMod N)

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

variable {N : ℕ} [NeZero N] {d m p q r : ℕ} {S T : Finset (ZMod N)}

private lemma blockSum (eq : N=d*m) (t : ZMod N) :
    ∑ y : ZMod N with d ∣ y.val, chi N y t =
      if m ∣ t.val then (m:ℂ) else 0 := by
  have pos : 0<d*m := eq ▸ NeZero.pos N
  have dp : 0<d := Nat.pos_of_mul_pos_right pos
  have aux (i : ℕ) (h : i < m) : (((d*i:ℕ) : ZMod N)).val=d*i :=
    ZMod.val_natCast_of_lt (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left h dp)
  have changeSum : (∑ y : ZMod N with d ∣ y.val, chi N y t) =
      ∑ i ∈ range m, chi N d t ^ i := by
    symm
    apply sum_bij (fun i _ => ((d*i:ℕ):ZMod N))
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [aux i (mem_range.mp hi)]; exact dvd_mul_right _ _⟩
    · intro i hi j hj h
      have u := congrArg ZMod.val h
      rw [aux i (mem_range.mp hi),aux j (mem_range.mp hj)] at u
      exact Nat.eq_of_mul_eq_mul_left dp u
    · intro y hy
      obtain ⟨i,hi⟩ := (mem_filter.mp hy).2
      have lt : d*i<d*m := hi ▸ (eq ▸ y.val_lt)
      exact ⟨i,mem_range.mpr (Nat.lt_of_mul_lt_mul_left lt),by rw [← hi,ZMod.natCast_zmod_val]⟩
    · intro i _
      rw [← chi_nsmul_left,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  rw [changeSum]
  have e : chi N d t=1 ↔ m ∣ t.val := by
    rw [chi_eq_one_iff,← ZMod.natCast_zmod_val t,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val]
    exact (show ∀ v : ℕ, N ∣ d*v ↔ m∣v by rw [eq]; intro v;exact Nat.mul_dvd_mul_iff_left dp) t.val
  split_ifs with h
  · simp [e.mpr h]
  have g : chi N d t ^ m=1 := by
    rw [← chi_nsmul_left,nsmul_eq_mul,← Nat.cast_mul,mul_comm m d,← eq,ZMod.natCast_self,chi_zero_left]
  have u := geom_sum_mul (chi N d t) m
  rw [g,sub_self] at u
  exact (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr (mt e.mp h))

private lemma exactBlock (eq : N=d*m) (t : ℕ) :
    ∑ y : ZMod N with d ∣ y.val, chi N y t =
      if m ∣ t then (m:ℂ) else 0 := by
  have h : m ∣ N := ⟨d,eq.trans (mul_comm ..)⟩
  simp only [blockSum eq,ZMod.val_natCast,Nat.dvd_mod_iff h]

private lemma jumpBlock (hr : r.Prime) (i n : ℕ) :
    ∃ j : ℤ, ∑ x : ZMod N with n ∣ x.val.gcd N,
        (chi N x ((r:ZMod N)^(i+1))-chi N x ((r:ZMod N)^i)) =
        (r:ℂ)^(i+1)*j := by
  by_cases hn : n ∣ N
  · have hx (x : ZMod N) : n∣x.val.gcd N ↔ n∣x.val :=
      ⟨fun h => h.trans (Nat.gcd_dvd_left ..),fun h => Nat.dvd_gcd h hn⟩
    obtain ⟨m,hm⟩ := hn
    simp only [hx,sum_sub_distrib,← Nat.cast_pow,exactBlock hm]
    by_cases h : m∣r^i
    · refine ⟨0,?_⟩
      simp [h,h.trans (pow_dvd_pow r (Nat.le_succ i))]
    by_cases h' : m∣r^(i+1)
    · obtain ⟨a,ha,hm'⟩ := (Nat.dvd_prime_pow hr).mp h'
      have hi : a=i+1 := by
        by_contra e
        exact h (hm'.symm ▸ pow_dvd_pow r (show a ≤ i by omega))
      refine ⟨1,?_⟩
      rw [if_pos h',if_neg h,hm',hi,Int.cast_one,mul_one,sub_zero]
    · exact ⟨0,by simp [h,h']⟩
  · have hx (x : ZMod N) : ¬ n ∣ x.val.gcd N :=
      fun h => hn (h.trans (Nat.gcd_dvd_right ..))
    exact ⟨0,by simp [hx]⟩


private lemma peel (F : ZMod N → ℂ) (A : ℂ)
    (blocks : ∀ n : ℕ, ∃ k : ℤ, ∑ x : ZMod N with n ∣ x.val.gcd N, F x=A*k)
    (b n : ℕ) (top : N<b+n) (f : ℕ → ℤ)
    (h : ∀ t : ℕ, 0<t → t<n → f t=0) :
    ∃ k : ℤ, ∑ x : ZMod N, (f (x.val.gcd N):ℂ)*F x=A*k := by
  induction b generalizing n f with
  | zero =>
    refine ⟨0,?_⟩
    rw [Int.cast_zero,mul_zero]
    apply sum_eq_zero
    intro x _
    have le := Nat.le_of_dvd (NeZero.pos N) (Nat.gcd_dvd_right x.val N)
    rw [h _ (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)) (by omega),Int.cast_zero,zero_mul]
  | succ b ih =>
    let g : ℕ → ℤ := fun t => f t - if n∣t then f n else 0
    have hg : ∀ t : ℕ, 0<t → t<n+1 → g t=0 := by
      intro t ht hn
      by_cases e : t=n
      · simp [e,g]
      · have d : ¬ n∣t := fun d => e (le_antisymm (by omega) (Nat.le_of_dvd ht d))
        simp [g,d,h t ht (by omega)]
    obtain ⟨k,hk⟩ := ih (n+1) (by omega) g hg
    obtain ⟨j,hj⟩ := blocks n
    refine ⟨k+f n*j,?_⟩
    rw [Int.cast_add,Int.cast_mul,mul_add,← hk,mul_left_comm A,← hj,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold g
    split_ifs <;> push_cast <;> ring

theorem jump : ∀ (N r i : ℕ) [NeZero N], r.Prime →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u * z) = nu S z) →
    ∃ k : ℤ, (S.card:ℤ)^2 * ((nu T ((r:ZMod N)^(i+1)):ℤ) - (nu T ((r:ZMod N)^i):ℤ)) =
      (T.card:ℤ) * (r:ℤ)^(i+1) * k := by
  intro N r i _ hr S T hd hs
  let F : ZMod N → ℂ := fun x => chi N x ((r:ZMod N)^(i+1))-chi N x ((r:ZMod N)^i)
  let f : ℕ → ℤ := fun n => nu S (n:ZMod N)
  obtain ⟨k,hk⟩ := peel F ((r:ℂ)^(i+1)) (jumpBlock hr i) N 1 (by omega) f
    (by intro t ht hh;omega)
  have e (x : ZMod N) : (f (x.val.gcd N):ℂ)=(nu S x:ℂ) := by
    simp only [f,Int.cast_natCast,← nu_eq_of_gcd hs x]
  simp only [e,F,mul_sub,sum_sub_distrib] at hk
  have E (t : ZMod N) :
      (S.card:ℂ)^2 * (nu T t:ℂ)=(T.card:ℂ)*∑ x : ZMod N, (nu S x:ℂ)*chi N x t := by
    have z := congrArg Complex.ofReal (hd.2.2 t)
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      norm_sq_sum_chi_eq] at z
    simpa only [chi_symm t] using z.symm
  refine ⟨k,?_⟩
  apply Int.cast_injective (α:=ℂ)
  push_cast
  rw [mul_sub,E,E,← mul_sub,hk,mul_assoc]

end Unsplit

namespace Unsplit
open Finset
variable {r c i j e : ℕ}

private def wt (r c i : ℕ) := (r^(c-i)).totient

private lemma wpos (hr : r.Prime) (c i : ℕ) : 0<wt r c i :=
  Nat.totient_pos.mpr (pow_pos hr.pos _)

private lemma wtotal (hr : r.Prime) (c : ℕ) : ∑ i ∈ range (c+1), wt r c i=r^c := by
  induction c with
  | zero => simp [wt]
  | succ c ih =>
    rw [sum_range_succ']
    simp only [wt,Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at ih ⊢
    rw [ih,Nat.totient_prime_pow_succ hr,pow_succ]
    have := hr.pos
    rw [Nat.mul_sub_left_distrib,mul_one]
    have := Nat.mul_le_mul_left (r^c) (show 1≤r by omega)
    rw [mul_one] at this
    omega

private lemma wstep (hr : r.Prime) (h : j≤c) :
    ∑ i ∈ range (c+1), wt r c i*(if j ≤ i then r^j else 0)=r^c := by
  induction j generalizing c with
  | zero => simpa using wtotal hr c
  | succ j ih =>
    cases c with
    | zero => omega
    | succ c =>
      have a := ih (show j≤c by omega)
      rw [sum_range_succ',pow_succ r c,← a,sum_mul]
      simp only [wt,Nat.succ_sub_succ_eq_sub,Nat.succ_le_succ_iff,if_neg (by omega : ¬ j+1≤0),
        zero_mul,mul_zero,add_zero,pow_succ r j,ite_mul,mul_assoc]

private def mass (r c : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (c+1), wt r c i*f i

private lemma tight {f g : ℕ → ℕ} (hr : r.Prime) (h : ∀ i≤c, f i ≤ g i)
    (b : mass r c g ≤ mass r c f) : ∀ i≤c, f i=g i := by
  intro i hi
  by_contra hn
  apply b.not_gt
  apply sum_lt_sum
  · intro j hj
    exact Nat.mul_le_mul_left _ (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
  · exact ⟨i,mem_range.mpr (by omega),Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (h i hi) hn) (wpos hr c i)⟩

private lemma spike (hr : r.Prime) (hi : i < c) :
    wt r c i*r^(i+1)=r^c*(r-1) := by
  rw [wt,Nat.totient_prime_pow hr (by omega),mul_right_comm,← pow_add]
  rw [show c-i-1+(i+1)=c by omega]


private lemma fall (hr : r.Prime) (he : e=1 ∨ (e=2 ∧ 5≤r))
    {h : ℕ → ℕ} (tot : mass r c h = r^c*e)
    (gain : ∀ i≤c, (∀ j < i, h j=0) → r^(2*i) ∣ h i)
    (hi : i < c) (big : r^(i+1) ≤ h i) :
    r=2 ∧ e=1 ∧ i≤1 ∧ h i=2^(i+1) ∧ ∀ j≤c, j≠i → h j=0 := by
  let f := fun j : ℕ => if j=i then r^(i+1) else 0
  have sm : mass r c f=r^c*(r-1) := by
    simp [mass,f,mul_ite,mem_range.mpr (by omega : i < c+1),spike hr hi]
  have dom (j : ℕ) (_ : j≤c) : f j ≤ h j := by
    unfold f
    split_ifs with a
    · rwa [a]
    · omega
  have le : mass r c f ≤ mass r c h := by
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (dom j (by
      have := mem_range.mp hj
      omega))
  rw [tot,sm] at le
  have b := Nat.le_of_mul_le_mul_left le (pow_pos hr.pos c)
  have := hr.two_le
  obtain ⟨eq,ee⟩ : r=2 ∧ e=1 := by omega
  have same := tight hr dom (by rw [tot,sm,eq,ee])
  have zero (j : ℕ) (hj : j≤c) (ne : j≠i) : h j=0 := by
    rw [← same j hj]
    simp [f,ne]
  have val : h i=r^(i+1) := by
    rw [← same i hi.le]
    simp [f]
  have d := gain i hi.le (fun j hj => zero j (by omega) hj.ne)
  rw [val] at d
  have p := Nat.le_of_dvd (pow_pos hr.pos _) d
  have lim : 2*i ≤ i+1 := (pow_le_pow_iff_right₀ hr.one_lt).mp p
  exact ⟨eq,ee,by omega,by rw [val,eq],zero⟩


private lemma monotone_case (hr : r.Prime) (he : e=1 ∨ (e=2 ∧ 5≤r))
    {h : ℕ → ℕ} (tot : mass r c h = r^c*e)
    (gain : ∀ i≤c, (∀ j < i, h j=0) → r^(2*i) ∣ h i)
    (jump : ∀ i < c, h (i+1) ≡ h i [MOD r^(i+1)])
    (small : ∀ i < c, h i < r^(i+1)) :
    (∀ i≤c, h i=e) ∨ (e=2 ∧ ∃ j, 1≤j ∧ j≤c ∧ ∀ i≤c, h i=1+(if j ≤ i then r^j else 0)) := by
  have up (i : ℕ) (hi : i < c) : h (i+1)=h i ∨ h i+r^(i+1) ≤ h (i+1) := by
    have v : h (i+1)%r^(i+1)=h i := Eq.trans (jump i hi) (Nat.mod_eq_of_lt (small i hi))
    have eq := Nat.mod_add_div (h (i+1)) (r^(i+1))
    by_cases zero : h (i+1)/r^(i+1)=0
    · rw [zero,mul_zero,add_zero,v] at eq
      exact Or.inl eq.symm
    · have b := Nat.mul_le_mul_left (r^(i+1)) (Nat.pos_of_ne_zero zero)
      rw [Nat.succ_eq_add_one,Nat.zero_add,mul_one] at b
      exact Or.inr (by omega)
  have mono (i j : ℕ) (ij : i ≤ j) (jc : j≤c) : h i ≤ h j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have := up j (by omega)
      have := ih (by omega)
      omega

  have pc := pow_pos hr.pos c
  by_cases diff : ∃ j, j≤c ∧ h j≠h 0
  · let j := Nat.find diff
    obtain ⟨jc,jd⟩ : j≤c ∧ h j≠h 0 := Nat.find_spec diff
    have jp : 1≤j := Nat.pos_of_ne_zero (by intro eq;exact jd (congrArg h eq))
    have low (i : ℕ) (hi : i < j) : h i=h 0 := by
      by_contra v
      exact Nat.find_min diff hi ⟨by omega,v⟩
    have off : h 0+r^j ≤ h j := by
      have t := up (j-1) (by omega)
      rw [low _ (by omega : j-1 < j),Nat.sub_add_cancel jp] at t
      exact t.resolve_left jd
    let v := if h 0=0 then r^j else 1
    let f := fun i : ℕ => h 0+(if j ≤ i then r^j else 0)*v
    have dom (i : ℕ) (hi : i≤c) : f i ≤ h i := by
      unfold f
      split_ifs with ji
      · apply le_trans _ (mono j i ji hi)
        by_cases z : h 0=0
        · have d := gain j jc (fun k hk => (low k hk).trans z)
          have b := Nat.le_of_dvd (show 0<h j by omega) d
          rw [show v=r^j by simp [v,z],z,zero_add,← pow_add,← two_mul]
          exact b
        · simpa [v,z] using off
      · rw [zero_mul,add_zero]
        exact mono 0 i (Nat.zero_le _) hi
    have sm : mass r c f=r^c*(h 0+v) := by
      unfold mass f
      simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,wtotal hr,wstep hr jc]
    have le : mass r c f ≤ mass r c h :=
      sum_le_sum fun i hi => Nat.mul_le_mul_left _ (dom i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [sm,tot] at le
    have b := Nat.le_of_mul_le_mul_left le pc
    have b' : e < r^j := by
      have := hr.two_le
      exact lt_of_lt_of_le (by omega : e < r) (Nat.le_self_pow (Nat.ne_of_gt jp) _)
    have nz : h 0 ≠ 0 := by
      intro z
      simp [v,z] at b
      omega
    have v1 : v=1 := if_neg nz
    obtain ⟨a,d⟩ : e=2 ∧ h 0=1 := by omega
    have eq := tight hr dom (by rw [sm,tot,v1,d,a])
    refine Or.inr ⟨a,j,jp,jc,fun i hi => ?_⟩
    rw [← eq i hi]
    simp [f,d,v1]
  · have eq (i : ℕ) (hi : i≤c) : h i=h 0 := by
      by_contra n
      exact diff ⟨i,hi,n⟩
    have b : mass r c h=r^c*h 0 := by
      rw [← wtotal hr c,sum_mul]
      exact sum_congr rfl fun i hi => by rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi))]
    have e0 := Nat.eq_of_mul_eq_mul_left pc (b.symm.trans tot)
    exact Or.inl (fun i hi => (eq i hi).trans e0)


theorem budget (r c e : ℕ) (hr : r.Prime) (he : e=1 ∨ (e=2 ∧ 5≤r))
    (h : ℕ → ℕ) (tot : ∑ i ∈ range (c+1), (r^(c-i)).totient*h i = r^c*e)
    (gain : ∀ i≤c, (∀ j < i, h j=0) → r^(2*i) ∣ h i)
    (cong : ∀ i < c, h (i+1) ≡ h i [MOD r^(i+1)]) :
    (∀ i≤c, h i=e) ∨ (e=2 ∧ ∃ j, 1≤j ∧ j≤c ∧ ∀ i≤c, h i=1+(if j ≤ i then r^j else 0)) ∨
    (r=2 ∧ e=1 ∧ ∃ i < c, i≤1 ∧ h i=2^(i+1) ∧ ∀ j≤c, j≠i → h j=0) := by
  by_cases sm : ∀ i < c, h i < r^(i+1)
  · exact (monotone_case hr he (h:=h) (c:=c) tot gain cong sm).imp_right Or.inl
  push Not at sm
  obtain ⟨i,hi,hb⟩ := sm
  obtain ⟨a,b,t⟩ := fall hr he (h:=h) (c:=c) tot gain hi hb
  exact Or.inr (Or.inr ⟨a,b,i,hi,t⟩)

end Unsplit

namespace Unsplit
open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma levelCard {R d m : ℕ} [NeZero R] (eq : R=d*m) :
    (univ.filter fun z : ZMod R => z.val.gcd R=d).card=m.totient := by
  have pos : 0<d*m := eq ▸ NeZero.pos R
  have dp : 0<d := Nat.pos_of_mul_pos_right pos
  have gm (x : ℕ) : (d*x).gcd R=d*x.gcd m := by rw [eq,Nat.gcd_mul_left]
  have aux (i : ℕ) (h : i < m) : (((d*i:ℕ) : ZMod R)).val=d*i :=
    ZMod.val_natCast_of_lt (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left h dp)
  rw [Nat.totient]
  symm
  apply card_bij (fun i _ => ((d*i:ℕ):ZMod R))
  · intro i hi
    obtain ⟨le,co⟩ := mem_filter.mp hi
    have hc : i.Coprime m := by first | exact co | exact co.symm
    exact mem_filter.mpr ⟨mem_univ _, by rw [aux i (mem_range.mp le),gm,hc.gcd_eq_one,mul_one]⟩
  · intro i hi j hj h
    have u := congrArg ZMod.val h
    rw [aux i (mem_range.mp (mem_filter.mp hi).1),aux j (mem_range.mp (mem_filter.mp hj).1)] at u
    exact Nat.eq_of_mul_eq_mul_left dp u
  · intro y hy
    have e := (mem_filter.mp hy).2
    obtain ⟨i,hi⟩ := (show d∣y.val by rw [← e];exact Nat.gcd_dvd_left ..)
    have lt : d*i<d*m := hi ▸ (eq ▸ y.val_lt)
    rw [hi,gm] at e
    have h : i.Coprime m := Nat.eq_of_mul_eq_mul_left dp (e.trans (mul_one d).symm)
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left lt),?_⟩,
      by rw [← hi,ZMod.natCast_zmod_val]⟩
    first | exact h | exact h.symm

private lemma levelSum {R r k : ℕ} [NeZero R] (hr : r.Prime) (e : R=r^k) (F : ℕ → ℕ) :
    ∑ y : ZMod R, F (y.val.gcd R) =
      ∑ i ∈ range (k+1), (r^(k-i)).totient*F (r^i) := by
  let g := fun y : ZMod R => y.val.gcd R
  have mem : ∀ y ∈ univ, g y ∈ (range (k+1)).image (fun i => r^i) := by
    intro y _
    have d : g y ∣ r^k := by rw [← e];exact Nat.gcd_dvd_right .. 
    obtain ⟨i,h,gi⟩ := (Nat.dvd_prime_pow hr).mp d
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),gi.symm⟩
  rw [← sum_fiberwise_of_maps_to mem,sum_image]
  · refine sum_congr rfl fun i hi => ?_
    have f : R=r^i*r^(k-i) := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),← e]
    rw [← levelCard f,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    exact congrArg F (mem_filter.mp hy).2
  · exact (pow_right_strictMono₀ hr.one_lt).injective.injOn

private lemma levelProj {N M R r k : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (rk : R=r^k) (hcop : M.Coprime R) (hN : N = M * R) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card =
      ∑ i ∈ range (k+1), (r^(k-i)).totient*nu X ((r:ZMod N)^i) := by
  have : NeZero R := ⟨by rw [rk];exact pow_ne_zero _ hr.ne_zero⟩
  let f := ZMod.castHom hMN (ZMod M)
  let S1 := univ.filter (fun y : ZMod N => f y = 1)
  have hstep1 : ((X ×ˢ X).filter fun z => f (z.1 - z.2) = 1).card = ∑ y ∈ S1, nu X y := by
    rw [card_eq_sum_card_fiberwise
      (f := fun z : ZMod N × ZMod N => z.1 - z.2)
      (t := S1)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)]
    refine sum_congr rfl fun y hy => ?_
    unfold nu
    congr 1
    ext z
    simp only [mem_filter]
    have hy1 := (mem_filter.mp hy).2
    constructor
    · rintro ⟨⟨hzX, _⟩, heq⟩; exact ⟨hzX, heq.symm⟩
    · rintro ⟨hzX, heq⟩; exact ⟨⟨hzX, heq ▸ hy1⟩, heq.symm⟩
  rw [hstep1]
  let e : ZMod N ≃+* ZMod M × ZMod R :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hrN : R ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hrN (ZMod R) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hgcd_S1 : ∀ y ∈ S1, y.val.gcd N = (e y).2.val.gcd R := by
    intro y hy
    have hfy : f y = 1 := (mem_filter.mp hy).2
    have hcastM : (y.val : ZMod M) = 1 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hfy
    have hcopM : y.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (hcastM ▸ isUnit_one)
    have h1 : y.val.gcd N = y.val.gcd R := by
      have hg : y.val.gcd N = y.val.gcd (M * R) := congrArg (Nat.gcd y.val) hN
      rw [hg, Nat.gcd_comm, hcopM.symm.gcd_mul_left_cancel R, Nat.gcd_comm]
    have hv : (e y).2 = (y.val:ZMod R) := by
      rw [he2 y,← map_natCast (ZMod.castHom hrN (ZMod R)),ZMod.natCast_zmod_val]
    rw [h1,hv,ZMod.val_natCast,Nat.gcd_comm y.val R,Nat.gcd_rec R y.val]
  have hS1_eq : S1 = (univ : Finset (ZMod R)).image (fun z => e.symm (1, z)) := by
    ext y
    simp only [S1, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hfy
      refine ⟨(e y).2, ?_⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      ext
      · exact (he1 y).trans hfy |>.symm
      · rfl
    · rintro ⟨z, rfl⟩
      rw [← he1, RingEquiv.apply_symm_apply]
  rw [hS1_eq, sum_image (fun a _ b _ hab => congrArg Prod.snd (e.symm.injective hab))]
  have a := levelSum hr rk (fun d => nu X (d:ZMod N))
  simp only [Nat.cast_pow] at a
  rw [← a]
  apply sum_congr rfl
  intro z hz
  have hmem : e.symm (1,z) ∈ S1 := by rw [hS1_eq];exact mem_image.mpr ⟨z,hz,rfl⟩
  rw [nu_eq_of_gcd horbit,hgcd_S1 _ hmem,RingEquiv.apply_symm_apply]


private lemma level {N M R r k : ℕ} [NeZero N]
    (hr : r.Prime) (rk : R=r^k) (en : N=M*R)
    {X : Finset (ZMod N)}
    (inv : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y)
    (y : ZMod N) (co : y.val.Coprime M) :
    ∃ i≤k, y.val.gcd R=r^i ∧ nu X y=nu X ((r:ZMod N)^i) := by
  have dv := Nat.gcd_dvd_right y.val R
  conv_rhs at dv => rw [rk]
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hr).mp dv
  have z : y.val.gcd N=y.val.gcd R := by
    rw [congrArg (Nat.gcd y.val) en,Nat.gcd_comm,co.symm.gcd_mul_left_cancel,Nat.gcd_comm]
  exact ⟨i,hi,e,by rw [nu_eq_of_gcd inv y,z,e,Nat.cast_pow]⟩

private lemma thin {r k : ℕ} (hr : r.Prime) (h : ℕ → ℕ)
    (tot : mass r k h=1 ∨ (mass r k h ≤ 2 ∧ 5≤r))
    {i : ℕ} (hi : i < k) (v : h i ≠ 0) : r=2 ∧ k=i+1 ∧ h k=0 := by
  have m : wt r k i*h i ≤ mass r k h :=
    single_le_sum (f:=fun a => wt r k a*h a) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : i < k+1))
  have b : wt r k i ≤ mass r k h := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero v)).trans m
  have w : r-1 ≤ wt r k i := by
    rw [wt,Nat.totient_prime_pow hr (by omega)]
    exact Nat.le_mul_of_pos_left _ (pow_pos hr.pos _)
  have := hr.two_le
  obtain ⟨eq,one⟩ : r=2 ∧ mass r k h=1 := by omega
  have e : k=i+1 := by
    by_contra l
    have q : r ≤ r^(k-i-1) := Nat.le_self_pow (by omega) _
    rw [one,wt,Nat.totient_prime_pow hr (by omega),eq] at b
    rw [eq] at q
    norm_num at b
    omega
  have pos := Nat.mul_pos (wpos hr k i) (Nat.pos_of_ne_zero v)
  have z : wt r k i*h i + wt r k k*h k ≤ mass r k h := by
    calc
      _ = ∑ n ∈ ({i,k}:Finset ℕ), wt r k n*h n := by rw [sum_pair hi.ne]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by intro a ha; simp at ha;exact mem_range.mpr (by omega))
        (fun _ _ _ => Nat.zero_le _)
  have u : wt r k k=1 := by simp [wt]
  rw [u,one_mul] at z
  exact ⟨eq,e,by omega⟩

private lemma support {N M R r k : ℕ} [NeZero N] (hr : r.Prime)
    (rk : R=r^k) (en : N=M*R) (hk : 2≤k)
    {S : Finset (ZMod N)}
    (inv : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (h : ℕ → ℕ) (defh : ∀ i, h i=nu S ((r:ZMod N)^i))
    (tot : mass r k h=1 ∨ (mass r k h ≤ 2 ∧ 5≤r)) :
    nu S 1=0 ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) := by
  have low (y : ZMod N) (hy : y.val.Coprime M) (ny : nu S y ≠ 0) :
      (R ∣ y.val ∧ h k ≠ 0) ∨ (r=2 ∧ R ∣ 2*y.val ∧ h k=0) := by
    obtain ⟨i,hi,gy,e⟩ := level hr rk en inv y hy
    rw [← defh] at e
    rw [e] at ny
    have d : r^i ∣ y.val := gy ▸ Nat.gcd_dvd_left y.val R
    rcases hi.eq_or_lt with l|l
    · subst i
      exact Or.inl ⟨by rwa [rk],ny⟩
    obtain ⟨a,b,c⟩ := thin hr h tot l ny
    refine Or.inr ⟨a,?_,c⟩
    rw [rk,b,pow_succ',← a]
    exact Nat.mul_dvd_mul_left _ d
  constructor
  · rw [← pow_zero (r:ZMod N),← defh]
    by_contra v
    have := (thin hr h tot (by omega : 0 < k) v).2.1
    omega
  constructor
  · intro y hy ny
    exact (low y hy ny).imp And.left (fun a => ⟨a.1,a.2.1⟩)
  · have one (y : ZMod N) (hy : y.val.Coprime M) (ny : nu S y ≠ 0) : R ∣ y.val ↔ h k≠0 := by
      refine ⟨fun d => ?_,fun v => ((low y hy ny).resolve_right (fun a => v a.2.2)).1⟩
      rw [defh,← Nat.cast_pow,← rk]
      rw [nu_eq_of_gcd inv y,congrArg (Nat.gcd y.val) en,Nat.gcd_comm,
        hy.symm.gcd_mul_left_cancel,Nat.gcd_comm,Nat.gcd_eq_right d] at ny
      exact ny
    exact fun y hy ny z hz nz => (one y hy ny).trans (one z hz nz).symm


end Unsplit

namespace UnsplitGain

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ) * x = (a : ℂ)) : b ∣ a := by
  let q : ℚ := (a : ℚ) / b
  have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm, h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b : ℚ) * (z : ℚ) = (a : ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast e.symm⟩

private lemma chi_isIntegral (x u : ZMod N) : IsIntegral ℤ (chi N x u) := by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
  exact isIntegral_one

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N = m * n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y = b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y = i)).card =
      (univ.filter (fun y => f y = b)).card := by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective d (b - i)
    change f x = b - i at hx
    refine card_bij' (fun y _ => y + x) (fun y _ => y - x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ, ZMod.card, sum_const, card_univ, ZMod.card, smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M = m * p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x = ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x) = chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y - x).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast a, ZMod.natCast_zmod_val, map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y - x) * j = 0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y - x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y - x) = 1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero, z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y + (y - x) by abel]
  rw [chi_add_right, u, mul_one]

omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
    (M : ℂ) * (∑ u ∈ S with f u = x, chi N y u) =
      ∑ j : ZMod M, (∑ u ∈ S, chi N y u * chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul, mul_assoc, ← chi_add_right]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_eq, ← sub_eq_add_neg, sub_eq_zero]
  rw [sum_filter, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp [mul_comm]

private lemma dvd_gcd_mul_gcd {g m k : ℕ} (hg : 0 < g) (h : g ∣ m * k) :
    g ∣ g.gcd m * g.gcd k := by
  let u := g.gcd m
  have hu : 0 < u := Nat.gcd_pos_of_pos_left m hg
  have hgm : (g / u).Coprime (m / u) := Nat.coprime_div_gcd_div_gcd hu
  have hg' : u * (g / u) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g m)
  have hm' : u * (m / u) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right g m)
  have hd1 : g / u ∣ m / u * k := by
    apply Nat.dvd_of_mul_dvd_mul_left hu
    rw [hg', ← mul_assoc, hm']
    exact h
  have hd2 : g / u ∣ k := hgm.dvd_of_dvd_mul_left hd1
  have hd3 : g / u ∣ g := ⟨u, by rw [mul_comm, hg']⟩
  have hd4 : g / u ∣ g.gcd k := Nat.dvd_gcd hd3 hd2
  calc g = u * (g / u) := hg'.symm
    _ ∣ u * g.gcd k := mul_dvd_mul_left u hd4

private lemma shift_proper_dvd {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m)
    (he : N = m * q ^ e) (x : ZMod N) (hqs_d : q ^ s ∣ x.val.gcd N)
    (i : ℕ) (hi : ¬ q ^ s ∣ i) :
    let w : ZMod N := x + ((m * i : ℕ) : ZMod N)
    w.val.gcd N ∣ x.val.gcd N ∧ w.val.gcd N ≠ x.val.gcd N := by
  intro w
  let d := x.val.gcd N
  let g := w.val.gcd N
  have hw_val : w.val = (x.val + m * i) % N := by
    have hcast : w = ((x.val + m * i : ℕ) : ZMod N) := by
      dsimp [w]
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  have hg_eq : g = (x.val + m * i).gcd N := by
    dsimp [g]
    rw [hw_val, ← Nat.gcd_rec, Nat.gcd_comm]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hg_dvd_sum : g ∣ x.val + m * i := hg_eq ▸ Nat.gcd_dvd_left _ _
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right _ _
  have hqs_x : q ^ s ∣ x.val := hqs_d.trans (Nat.gcd_dvd_left _ _)
  have hnot_qs_g : ¬ q ^ s ∣ g := by
    intro hqsg
    have hsum : q ^ s ∣ x.val + m * i := hqsg.trans hg_dvd_sum
    have hmi : q ^ s ∣ m * i := (Nat.dvd_add_right hqs_x).mp hsum
    have hcop : (q ^ s).Coprime m := (hq.coprime_iff_not_dvd.mpr hco).pow_left s
    exact hi (hcop.dvd_of_dvd_mul_left hmi)
  refine ⟨?_, fun hgd => hnot_qs_g (by simpa [g, hgd] using hqs_d)⟩
  let u := g.gcd m
  let v := g.gcd (q ^ e)
  have hg_uv : g ∣ u * v := dvd_gcd_mul_gcd hg_pos (he ▸ hg_dvd_N)
  have hu_x : u ∣ x.val := by
    have hu_sum : u ∣ x.val + m * i := (Nat.gcd_dvd_left g m).trans hg_dvd_sum
    have hu_mi : u ∣ m * i := dvd_mul_of_dvd_left (Nat.gcd_dvd_right g m) i
    exact (Nat.dvd_add_left hu_mi).mp hu_sum
  have hv_x : v ∣ x.val := by
    obtain ⟨t, -, hvt⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right g (q ^ e))
    have hts : t < s := by
      by_contra hge
      have hst : s ≤ t := Nat.le_of_not_lt hge
      exact hnot_qs_g ((Nat.pow_dvd_pow q hst).trans (hvt ▸ Nat.gcd_dvd_left g (q ^ e)))
    exact (hvt ▸ Nat.pow_dvd_pow q hts.le).trans hqs_x
  have huv_cop : u.Coprime v := by
    have hm_qe : m.Coprime (q ^ e) := (hq.coprime_iff_not_dvd.mpr hco).symm.pow_right e
    exact (hm_qe.coprime_dvd_left (Nat.gcd_dvd_right g m)).coprime_dvd_right
      (Nat.gcd_dvd_right g (q ^ e))
  have hg_x : g ∣ x.val := hg_uv.trans (huv_cop.mul_dvd_of_dvd_of_dvd hu_x hv_x)
  exact Nat.dvd_gcd hg_x hg_dvd_N

private lemma vanish (hd : IsFormallyDual S T) {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m)
    (d : M ∣ N) (he : N = m * M) (eM : M = q ^ e) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    (hqs_d : q ^ s ∣ x.val.gcd N) (j : ZMod M) (hj : ¬ q ^ s ∣ j.val) :
    ∑ u ∈ T, chi N x u * chi M j (ZMod.castHom d (ZMod M) u) = 0 := by
  let z := ((N / M * j.val : ℕ) : ZMod N)
  have hNM : N / M = m := by rw [he, Nat.mul_div_cancel _ (NeZero.pos M)]
  have hNmq : N = m * q ^ e := he.trans (congrArg (m * ·) eM)
  have ⟨hdvd, hne⟩ := shift_proper_dvd hq hco hNmq x hqs_d j.val hj
  have hz_eq : x + z = x + ((m * j.val : ℕ) : ZMod N) := by dsimp [z]; rw [hNM]
  have h := (isFormallyDual_symm hd).2.2 (x + z)
  rw [hz_eq, hun _ hdvd hne, Nat.cast_zero, mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  rw [← hz_eq] at zf
  refine (sum_congr rfl ?_).trans zf
  intro u _
  rw [chi_add_left, ← wave d j u]

private lemma factor_prime_pow {q m e s : ℕ} (hq : q.Prime) (hco : ¬ q ∣ m) (hs : s ≤ e)
    (he : N = m * q ^ e) (hd : IsFormallyDual S T) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    (hqs_d : q ^ s ∣ x.val.gcd N) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (∑ u ∈ T, chi N x u) = ((q ^ s : ℕ) : ℂ) * c := by
  let M := q ^ e
  let L := q ^ (e - s)
  have : NeZero M := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero L := ⟨pow_ne_zero _ hq.ne_zero⟩
  have d : M ∣ N := ⟨m, he.trans (mul_comm ..)⟩
  have l : M = L * q ^ s := by
    dsimp [M, L]
    rw [← pow_add, Nat.sub_add_cancel hs]
  have g : L ∣ M := ⟨q ^ s, l⟩
  let f := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom g (ZMod L)
  let B (i : ZMod M) := ∑ u ∈ T with f u = i, chi N x u
  let repr (i : ZMod L) := (i.val : ZMod M)
  have eq (z : ZMod M) (i : ZMod L) (h : a z = i) : B z = B (repr i) := by
    have A : a z = a (repr i) := by simp only [repr, map_natCast, ZMod.natCast_zmod_val, h]
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M : ℂ) ≠ 0)
    unfold B
    rw [inv, inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q ^ s ∣ j.val
    · rw [flat g l A j hj]
    · have h0 : ∑ u ∈ T, chi N x u * chi M j (f u) = 0 :=
        vanish hd hq hco d he rfl x hun hqs_d j hj
      rw [h0, zero_mul, zero_mul]
  refine ⟨∑ i, B (repr i), ?_, ?_⟩
  · apply IsIntegral.sum
    intro i _
    apply IsIntegral.sum
    intro u _
    exact chi_isIntegral x u
  rw [← sum_fiberwise T f, ← sum_fiberwise univ a, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have size := blocks g (q ^ s) l i
  conv => rhs; lhs; arg 1; rw [← size]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun z hz => eq z i (mem_filter.mp hz).2

private lemma gain_prime_pow (hd : IsFormallyDual S T) (x : ZMod N)
    (hun : ∀ y : ZMod N, y.val.gcd N ∣ x.val.gcd N → y.val.gcd N ≠ x.val.gcd N → nu S y = 0)
    {q : ℕ} (hq : q.Prime) :
    S.card * (q ^ ((x.val.gcd N).factorization q)) ^ 2 ∣ T.card ^ 2 * nu S x := by
  let d := x.val.gcd N
  let s := d.factorization q
  let e := N.factorization q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hse : s ≤ e :=
    (Nat.factorization_le_iff_dvd hd_pos.ne' (NeZero.ne N)).mpr (Nat.gcd_dvd_right x.val N) q
  have hqeN : q ^ e ∣ N := Nat.ordProj_dvd N q
  let m := N / q ^ e
  have hN_eq : N = m * q ^ e := (Nat.div_mul_cancel hqeN).symm
  have hco : ¬ q ∣ m := by
    intro ⟨k, hk⟩
    have hpow : q ^ (e + 1) ∣ N := ⟨k, by rw [hN_eq, hk, pow_succ']; ring⟩
    have hle := (hq.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hpow
    omega
  have hqs_d : q ^ s ∣ d := Nat.ordProj_dvd d q
  obtain ⟨c, hc, eq⟩ := factor_prime_pow hq hco hse hN_eq hd x hun hqs_d
  let f : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  apply integer_test (Nat.mul_pos hd.1.card_pos (pow_pos (pow_pos hq.pos s) 2))
    (c * starRingEnd ℂ c)
  · exact hc.mul (IsIntegral.map (A := ℤ) f hc)
  have heq := (isFormallyDual_symm hd).2.2 x
  rw [eq, norm_mul, Complex.norm_natCast, mul_pow, ← mul_assoc, Complex.sq_norm] at heq
  rw [Complex.mul_conj]
  exact_mod_cast heq

theorem gain :
    ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    ∀ x : ZMod N, let d := x.val.gcd N
    (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y = 0) →
    S.card * d ^ 2 ∣ T.card ^ 2 * nu S x := by
  intro N _ S T hd x d hun
  by_cases hnu : nu S x = 0
  · rw [hnu, mul_zero]
    exact dvd_zero _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hS_ne : S.card ≠ 0 := hd.1.card_pos.ne'
  have hT_ne : T.card ≠ 0 := hd.2.1.card_pos.ne'
  have hL_ne : S.card * d ^ 2 ≠ 0 := mul_ne_zero hS_ne (pow_ne_zero 2 hd_pos.ne')
  have hR_ne : T.card ^ 2 * nu S x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hT_ne) hnu
  rw [← Nat.factorization_le_iff_dvd hL_ne hR_ne]
  intro q
  by_cases hq : q.Prime
  · have hqp := gain_prime_pow hd x hun hq
    have hqp_ne : S.card * (q ^ (d.factorization q)) ^ 2 ≠ 0 :=
      mul_ne_zero hS_ne (pow_ne_zero 2 (pow_ne_zero _ hq.ne_zero))
    have hle := (Nat.factorization_le_iff_dvd hqp_ne hR_ne).mpr hqp q
    rw [Nat.factorization_mul hS_ne (pow_ne_zero 2 hd_pos.ne'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.factorization_mul hS_ne (pow_ne_zero 2 (pow_ne_zero _ hq.ne_zero)),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hq.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

end UnsplitGain

namespace Unsplit
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset


private lemma cancel_jump {s R t a b u : ℕ} (co : u.Coprime s) (rp : 0<R) (div : R∣t)
    (j : ∃ k : ℤ, (s:ℤ)^2 * ((↑(R*b:ℕ):ℤ) - ↑(R*a:ℕ)) = (t:ℤ)*u*k) :
    b ≡ a [MOD u] := by
  obtain ⟨k,e⟩ := j
  obtain ⟨w,tw⟩ := div
  rw [tw] at e
  push_cast at e
  have t1 : (s:ℤ)^2 * (b-a)=(w:ℤ)*u*k := by
    apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr rp.ne')
    linear_combination e
  have h := congrArg (Int.castRingHom (ZMod u)) t1
  simp only [map_mul,map_sub,map_pow,map_natCast,ZMod.natCast_self,mul_zero,zero_mul] at h
  have unit := ((ZMod.isUnit_iff_coprime _ _).mpr co.symm).pow 2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (unit.mul_right_eq_zero.mp h))

private lemma classify {N R r k e : ℕ} [NeZero N] (hr : r.Prime) (rk : R=r^k) (d : R∣N)
    (he : e=1 ∨ (e=2 ∧ 5≤r)) {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (co : r.Coprime S.card) (div : R∣T.card)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (h : ℕ → ℕ) (defh : ∀ i, nu T ((r:ZMod N)^i)=R*h i)
    (tot : ∑ i ∈ range (k+1), (r^(k-i)).totient*nu T ((r:ZMod N)^i) = R^2*e) :
    (∀ i≤k, h i=e) ∨ (e=2 ∧ ∃ j, 1≤j ∧ j≤k ∧ ∀ i≤k, h i=1+(if j ≤ i then r^j else 0)) ∨
    (r=2 ∧ e=1 ∧ ∃ i < k, i≤1 ∧ h i=2^(i+1) ∧ ∀ j≤k, j≠i → h j=0) := by
  have rp : 0<R := rk ▸ pow_pos hr.pos k
  apply budget r k e hr he h
  · apply Nat.eq_of_mul_eq_mul_left rp
    rw [← rk,← mul_assoc,← pow_two,← tot,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [defh,mul_left_comm]
  · intro i hi zero
    let x := (r:ZMod N)^i
    have d1 := pow_dvd_pow r hi
    rw [← rk] at d1
    have gx : x.val.gcd N=r^i := by
      unfold x
      rw [← Nat.cast_pow,ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_comm]
      exact Nat.gcd_eq_left (d1.trans d)
    have v := UnsplitGain.gain N T S (isFormallyDual_symm hd) x
    dsimp only at v
    rw [gx] at v
    have vm := v (by
      intro y dy ne
      obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow hr).mp dy
      have l : j < i := hj.lt_of_ne (by intro eq;exact ne (by rw [ej,eq]))
      rw [nu_eq_of_gcd ut,ej,Nat.cast_pow,defh,zero j l,mul_zero])
    rw [show nu T x=R*h i from defh i] at vm
    have w := (Nat.mul_dvd_mul div (dvd_refl ((r^i)^2))).trans vm
    rw [mul_left_comm (S.card^2),Nat.mul_dvd_mul_iff_left rp,← pow_mul,mul_comm i] at w
    exact ((co.pow_left _).pow_right 2).dvd_of_dvd_mul_left w
  · intro i _
    have z := jump N r i hr S T hd us
    simp only [defh] at z
    apply cancel_jump (co.pow_left (i+1)) rp div
    simpa only [Nat.cast_pow] using z


private lemma halves {N M : ℕ} [NeZero N] (T : Finset (ZMod N)) (f : ZMod N → ℕ)
    (lt : ∀ x, f x<2)
    (dif : ∀ x ∈ T, ∀ y ∈ T, (x-y).val.Coprime M → f x ≠ f y) :
    2*((T ×ˢ T).filter fun z => (z.1-z.2).val.Coprime M).card ≤ T.card^2 := by
  let A := T.filter fun x => f x=0
  let B := T.filter fun x => f x≠0
  have eq : A.card+B.card=T.card := card_filter_add_card_filter_not ..
  have sub : ((T ×ˢ T).filter fun z => (z.1-z.2).val.Coprime M) ⊆
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,co⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have := dif x hx y hy co
    simp only [mem_union,mem_product,A,B,mem_filter,hx,hy,true_and]
    have := lt x
    have := lt y
    omega
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,card_product] at le
  rw [← eq]
  rcases le_total A.card B.card with h|h
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    rw [hi] at le ⊢
    nlinarith
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    rw [hi] at le ⊢
    nlinarith

private lemma binary {N M R k i : ℕ} [NeZero N] (rk : R=2^k) (en : N=M*R)
    (hk : 2≤k) (hi : i≤1) (T : Finset (ZMod N))
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (nz : ∀ j≤k, j≠i → nu T ((2:ZMod N)^j)=0) :
    2*((T ×ˢ T).filter fun z => (z.1-z.2).val.Coprime M).card ≤ T.card^2 := by
  have d : 4∣R := by rw [rk];exact pow_dvd_pow 2 hk
  have dn : 4∣N := d.trans ⟨M,en.trans (mul_comm ..)⟩
  apply halves T (fun x => (x.val/(2^i))%2) (fun x => Nat.mod_lt _ (by decide))
  intro x hx y hy co
  have nt : 0<nu T (x-y) :=
    card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  obtain ⟨j,hj,g,z⟩ := level Nat.prime_two rk en ut (x-y) co
  have e : j=i := by
    by_contra v
    rw [z,Nat.cast_ofNat,nz j hj v] at nt
    omega
  rw [e] at g
  have a : (x-y).val+y.val ≡ x.val [MOD N] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)
  have b : ((x-y).val+y.val)%4=x.val%4 := a.of_dvd dn
  have v : 2^i ∣ (x-y).val := g ▸ Nat.gcd_dvd_left (x-y).val R
  have w : ¬ 2^(i+1) ∣ (x-y).val := by
    intro w
    have q := Nat.dvd_gcd w (show 2^(i+1)∣R by rw [rk];exact pow_dvd_pow _ (by omega))
    rw [g] at q
    exact (pow_le_pow_iff_right₀ (by decide : 1< (2:ℕ))).mp
      (Nat.le_of_dvd (by positivity) q) |>.not_gt (by omega)
  interval_cases i <;> norm_num at v w ⊢ <;> omega


private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ) * x = (a : ℂ)) : b ∣ a := by
  let q : ℚ := (a : ℚ) / b
  have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm, h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b : ℚ) * (z : ℚ) = (a : ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast e.symm⟩

private lemma chi_isIntegral {N : ℕ} [NeZero N] (x u : ZMod N) : IsIntegral ℤ (chi N x u) := by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
  exact isIntegral_one

private lemma wave {N M : ℕ} [NeZero N] [NeZero M] (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma exists_two_prime_diff {N p r : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (hp : p.Prime) (hr : r.Prime) (hpN : p ∣ N) (hrN : r ∣ N) :
    ∃ x ∈ S, ∃ y ∈ S, ¬ p ∣ (x - y).val ∧ ¬ r ∣ (x - y).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne_one
  let fp := ZMod.castHom hpN (ZMod p)
  let fr := ZMod.castHom hrN (ZMod r)
  have hkerp : fp.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fp.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fp 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hkerr : fr.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fr.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fr 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hdiv_p : ∀ z : ZMod N, p ∣ z.val ↔ fp z = 0 := by
    intro z
    have hcast : fp z = (z.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  have hdiv_r : ∀ z : ZMod N, r ∣ z.val ↔ fr z = 0 := by
    intro z
    have hcast : fr z = (z.val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y ∨ fr x = fr y := by
    intro x hx y hy
    by_cases hpx : p ∣ (x - y).val
    · left
      have h0 : fp (x - y) = 0 := (hdiv_p (x - y)).mp hpx
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · right
      have h0 : fr (x - y) = 0 := (hdiv_r (x - y)).mp (hno x hx y hy hpx)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  obtain ⟨x0, hx0⟩ := hSne
  have hnp := hprim.1 fp.toAddMonoidHom.ker hkerp x0
  push Not at hnp
  obtain ⟨x1, hx1, hne_p⟩ := hnp
  have hfp_ne : fp x1 ≠ fp x0 := by
    intro heq
    apply hne_p
    change fp (x1 - x0) = 0
    rw [map_sub, sub_eq_zero]
    exact heq
  have hfr_eq : fr x1 = fr x0 := (hall x1 hx1 x0 hx0).resolve_left hfp_ne
  apply hprim.1 fr.toAddMonoidHom.ker hkerr x0
  intro y hy
  change fr (y - x0) = 0
  rw [map_sub, sub_eq_zero]
  by_cases hfy : fr y = fr x0
  · exact hfy
  · have hp0 : fp y = fp x0 := (hall y hy x0 hx0).resolve_right hfy
    have hfy1 : fr y ≠ fr x1 := by rw [hfr_eq]; exact hfy
    have hp1 : fp y = fp x1 := (hall y hy x1 hx1).resolve_right hfy1
    exact absurd (hp1.symm.trans hp0) hfp_ne

private lemma card_sq_dvd_proj_diff {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) :
    S.card ^ 2 ∣ M * T.card * ((S ×ˢ S).filter fun q =>
      ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  let D := ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card
  have hfour : (M : ℂ) * (D : ℂ) =
      ∑ a : ZMod M, ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) *
        chi M a (-1) := by
    have hnorm : ∀ a : ZMod M,
        ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
          ∑ q ∈ S ×ˢ S, chi M a (f (q.1 - q.2)) := by
      intro a
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [wave hMN a x, wave hMN a y, ← Complex.star_def, ← chi_sub_right, map_sub]
    simp_rw [hnorm, sum_mul]
    rw [sum_comm]
    have hinner : ∀ q ∈ S ×ˢ S,
        ∑ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          if f (q.1 - q.2) = 1 then (M : ℂ) else 0 := by
      intro q _
      have hrew : ∀ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          chi M a (f (q.1 - q.2) - 1) := by
        intro a; rw [← chi_add_right, ← sub_eq_add_neg]
      simp_rw [hrew, sum_chi_eq, sub_eq_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have hTmul : ((M * T.card * D : ℕ) : ℂ) =
      ((S.card ^ 2 : ℕ) : ℂ) *
        ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
    calc ((M * T.card * D : ℕ) : ℂ)
        = (T.card : ℂ) * ((M : ℂ) * (D : ℂ)) := by push_cast; ring
      _ = ∑ a : ZMod M,
            ((T.card : ℂ) * ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ)) *
              chi M a (-1) := by
            rw [hfour, Finset.mul_sum]
            refine sum_congr rfl fun a _ => by ring
      _ = ∑ a : ZMod M,
            (((S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ)) * chi M a (-1)) := by
            refine sum_congr rfl fun a _ => ?_
            have hda := hd.2.2 ((N / M * a.val : ℕ) : ZMod N)
            have hdaC : (T.card : ℂ) *
                ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
                (S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) := by
              exact_mod_cast hda
            rw [hdaC]
      _ = ((S.card ^ 2 : ℕ) : ℂ) *
            ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => by push_cast; ring
  have hint : IsIntegral ℤ
      (∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1)) := by
    apply IsIntegral.sum
    intro a _
    have hn : IsIntegral ℤ ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ)
        (x := ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℤ)))
    exact hn.mul (chi_isIntegral a (-1))
  exact integer_test (pow_pos hd.1.card_pos 2) _ hint hTmul.symm

private lemma card_coprime_eq_totient_mul {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card =
      M.totient * ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  have hcnt_unit : ∀ u : (ZMod M)ˣ,
      ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)).card =
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
    intro u
    obtain ⟨v, hv⟩ := castHom_units_surjective hMN u
    have hfib : ∀ r : ZMod M,
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = r).card =
          ∑ y ∈ univ.filter (fun y : ZMod N => f y = r), nu S y := by
      intro r
      rw [card_eq_sum_card_fiberwise
        (f := fun q : ZMod N × ZMod N => q.1 - q.2)
        (t := univ.filter fun y : ZMod N => f y = r)
        (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
      refine sum_congr rfl fun y hy => ?_
      unfold nu
      congr 1
      ext q
      simp only [mem_filter]
      have hyr := (mem_filter.mp hy).2
      constructor
      · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq.symm⟩
      · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ hyr⟩, heq.symm⟩
    rw [hfib (u : ZMod M), hfib 1]
    refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hvinv : f (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod M)ˣ) := by
        have h1 : (u : ZMod M) * f (v⁻¹ : (ZMod N)ˣ) = 1 := by
          rw [← hv, ← map_mul, Units.mul_inv, map_one]
        exact Units.eq_inv_of_mul_eq_one_left h1
      rw [map_mul, hvinv, (mem_filter.mp hy).2, Units.inv_mul]
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_mul, hv, (mem_filter.mp hy).2, mul_one]
    · intro y _; rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro y _; rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro y _; exact (horbit v⁻¹ y).symm
  have hcop_iff : ∀ z : ZMod N, z.val.Coprime M ↔ IsUnit (f z) := by
    intro z
    have hcast : f z = (z.val : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.isUnit_iff_coprime]
  rw [card_eq_sum_card_fiberwise
    (f := fun q : ZMod N × ZMod N => f (q.1 - q.2))
    (t := (univ : Finset (ZMod M)ˣ).image (fun u : (ZMod M)ˣ => (u : ZMod M)))]
  · rw [sum_image (fun a _ b _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ),
        (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)).card =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
      intro u _
      have hfilt : (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)) =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)) := by
        ext q
        simp only [mem_filter, hcop_iff]
        constructor
        · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq⟩
        · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ u.isUnit⟩, heq⟩
      rw [hfilt, hcnt_unit u]
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  · intro q hq
    obtain ⟨u, hu⟩ := (hcop_iff (q.1 - q.2)).mp (mem_filter.mp hq).2
    exact mem_image.mpr ⟨u, mem_univ _, hu⟩

private lemma cauchy_schwarz_mod {N r : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hr : r.Prime) (hrN : r ∣ N) :
    r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card ≤ (r - 1) * S.card ^ 2 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom hrN (ZMod r)
  let w : ZMod r → ℕ := fun i => (S.filter fun x => f x = i).card
  have hsum : ∑ i : ZMod r, w i = S.card := by
    simpa [w] using (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have hdiv_iff : ∀ x y : ZMod N, r ∣ (x - y).val ↔ f x = f y := by
    intro x y
    have hcast : f (x - y) = ((x - y).val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [← ZMod.natCast_eq_zero_iff, ← hcast, map_sub, sub_eq_zero]
  have hdiag : ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = ∑ i : ZMod r, w i ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => f z.1)
      (t := (univ : Finset (ZMod r))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    have hfilt : (((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).filter fun z => f z.1 = i) =
        (S.filter fun x => f x = i) ×ˢ (S.filter fun y => f y = i) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, hdiv_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩; exact ⟨⟨hx, hxi⟩, ⟨hy, hxy.symm.trans hxi⟩⟩
      · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyi⟩⟩; exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
    rw [hfilt, card_product, sq]
  have hcomp : ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = S.card ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun z : ZMod N × ZMod N => r ∣ (z.1 - z.2).val)
    rw [card_product, ← sq] at h
    omega
  have hid : ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 =
      2 * ((r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 - (S.card : ℤ) ^ 2) := by
    have hexp : ∀ i j : ZMod r,
        ((w i : ℤ) - (w j : ℤ)) ^ 2 = (w i : ℤ) ^ 2 - 2 * (w i : ℤ) * (w j : ℤ) + (w j : ℤ) ^ 2 := by
      intro i j; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hmid : ∑ i : ZMod r, ∑ j : ZMod r, 2 * (w i : ℤ) * (w j : ℤ) =
        2 * (∑ i : ZMod r, (w i : ℤ)) ^ 2 := by
      rw [sq, sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun j _ => by ring
    have hsumZ : ∑ i : ZMod r, (w i : ℤ) = (S.card : ℤ) := by exact_mod_cast hsum
    rw [hmid, hsumZ, ← Finset.mul_sum]
    ring
  have hnonneg : 0 ≤ ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hcs_int : (S.card : ℤ) ^ 2 ≤ (r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 := by linarith
  have hcs : S.card ^ 2 ≤ r * ∑ i : ZMod r, w i ^ 2 := by exact_mod_cast hcs_int
  have hr1 : 1 ≤ r := hr.one_le
  rw [hdiag] at hcomp
  have hmul : r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      r * ∑ i : ZMod r, w i ^ 2 = r * S.card ^ 2 := by
    rw [← mul_add, hcomp]
  have hsub : r * S.card ^ 2 = (r - 1) * S.card ^ 2 + S.card ^ 2 := by
    calc r * S.card ^ 2 = ((r - 1) + 1) * S.card ^ 2 := by congr 1; omega
      _ = (r - 1) * S.card ^ 2 + S.card ^ 2 := by ring
  omega

private lemma projected_parseval {N M p C : ℕ} [NeZero N] [NeZero M]
    (hMN : M ∣ N) (hp : p.Prime) (hpM : p ∣ M) (S : Finset (ZMod N))
    (hconst : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val : ZMod M)‖ ^ 2 = (C : ℝ)) :
    p * M.totient * C ≤
      (p - 1) * M * ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card := by
  let f := ZMod.castHom hMN (ZMod M)
  have hf_val : ∀ x : ZMod N, f x = (x.val : ZMod M) := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hmod_iff : ∀ z : ZMod N × ZMod N, z.1.val % M = z.2.val % M ↔ f z.1 = f z.2 := by
    intro z
    rw [hf_val, hf_val, ZMod.natCast_eq_natCast_iff]
    rfl
  let W := ((S ×ˢ S).filter fun z => f z.1 = f z.2).card
  have hW_eq : ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card = W := by
    refine congrArg Finset.card ?_
    ext z
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, (hmod_iff z).mp (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, (hmod_iff z).mpr (mem_filter.mp h).2⟩⟩
  rw [hW_eq]
  have hparseval_gen : ∀ (Q : ℕ) [NeZero Q] (g : ZMod N → ZMod Q),
      ∑ a : ZMod Q, ‖∑ x ∈ S, chi Q a (g x)‖ ^ 2 =
        (Q : ℝ) * (((S ×ˢ S).filter fun z => g z.1 = g z.2).card : ℝ) := by
    intro Q _ g
    apply Complex.ofReal_injective
    push_cast
    have hnorm : ∀ a : ZMod Q,
        (‖∑ x ∈ S, chi Q a (g x)‖ : ℂ) ^ 2 =
          ∑ z ∈ S ×ˢ S, chi Q a (g z.1 - g z.2) := by
      intro a
      rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [← Complex.star_def, ← chi_sub_right]
    simp_rw [hnorm]
    rw [sum_comm]
    have hinner : ∀ z ∈ S ×ˢ S,
        ∑ a : ZMod Q, chi Q a (g z.1 - g z.2) = if g z.1 = g z.2 then (Q : ℂ) else 0 := by
      intro z _
      simp only [sum_chi_eq, sub_eq_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  let K := M / p
  have hKM_mul : p * K = M := Nat.mul_div_cancel' hpM
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hKM : K ∣ M := ⟨p, hKM_mul.symm.trans (mul_comm _ _)⟩
  have hMK_div : M / K = p := by rw [← hKM_mul, Nat.mul_div_cancel _ hK_pos]
  let emb : ZMod K → ZMod M := fun b => ((p * b.val : ℕ) : ZMod M)
  have hemb_inj : Function.Injective emb := by
    intro b1 b2 heq
    have hmod : (p * b1.val) % M = (p * b2.val) % M := (ZMod.natCast_eq_natCast_iff _ _ M).mp heq
    have hlt1 : p * b1.val < M := by rw [← hKM_mul]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b1) hp.pos
    have hlt2 : p * b2.val < M := by rw [← hKM_mul]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b2) hp.pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    have hveq : b1.val = b2.val := Nat.eq_of_mul_eq_mul_left hp.pos hmod
    exact (ZMod.val_injective K) hveq
  let Uset : Finset (ZMod M) := (univ : Finset (ZMod M)ˣ).image Units.val
  let Pset : Finset (ZMod M) := (univ : Finset (ZMod K)).image emb
  have hdisj : Disjoint Uset Pset := by
    rw [Finset.disjoint_left]
    intro a haU haP
    obtain ⟨u, _, rfl⟩ := mem_image.mp haU
    obtain ⟨b, _, hba⟩ := mem_image.mp haP
    have hcop : (u : ZMod M).val.Coprime M :=
      (ZMod.isUnit_iff_coprime _ M).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hp_dvd : p ∣ (u : ZMod M).val := by
      have hval : (u : ZMod M).val = (p * b.val) % M := by
        rw [← hba]; dsimp [emb]; rw [ZMod.val_natCast]
      rw [hval]
      exact Nat.dvd_mod_iff hpM |>.mpr (dvd_mul_right p _)
    have := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm
    exact this hp_dvd
  have hsum_U : ∑ a ∈ Uset, ‖∑ x ∈ S, chi M a (f x)‖ ^ 2 = (M.totient : ℝ) * (C : ℝ) := by
    rw [sum_image (fun a _ b _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ), ‖∑ x ∈ S, chi M (u : ZMod M) (f x)‖ ^ 2 = (C : ℝ) := by
      intro u _
      have := hconst u
      simp_rw [hf_val]
      exact this
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have hsum_P : (K : ℝ) * (W : ℝ) ≤ ∑ a ∈ Pset, ‖∑ x ∈ S, chi M a (f x)‖ ^ 2 := by
    rw [sum_image (fun a _ b _ h => hemb_inj h)]
    let gK := ZMod.castHom hKM (ZMod K)
    have hrew : ∀ b ∈ (univ : Finset (ZMod K)),
        ‖∑ x ∈ S, chi M (emb b) (f x)‖ ^ 2 = ‖∑ x ∈ S, chi K b (gK (f x))‖ ^ 2 := by
      intro b _
      congr 2
      refine sum_congr rfl fun x _ => ?_
      change chi M ((p * b.val : ℕ) : ZMod M) (f x) = chi K b (ZMod.castHom hKM (ZMod K) (f x))
      rw [← hMK_div, wave hKM b (f x)]
    rw [sum_congr rfl hrew, hparseval_gen K (fun x => gK (f x))]
    have hsub_W : ((S ×ˢ S).filter fun z => f z.1 = f z.2) ⊆
        ((S ×ˢ S).filter fun z => gK (f z.1) = gK (f z.2)) := by
      intro z hz
      obtain ⟨hzS, hfz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzS, congrArg gK hfz⟩
    have hW_le : (W : ℝ) ≤ (((S ×ˢ S).filter fun z => gK (f z.1) = gK (f z.2)).card : ℝ) := by
      exact_mod_cast card_le_card hsub_W
    exact mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg K)
  have hsum_union : (M.totient : ℝ) * (C : ℝ) + (K : ℝ) * (W : ℝ) ≤
      (M : ℝ) * (W : ℝ) := by
    have hsub_u : Uset ∪ Pset ⊆ (univ : Finset (ZMod M)) := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg
      (f := fun a : ZMod M => ‖∑ x ∈ S, chi M a (f x)‖ ^ 2) hsub_u (fun _ _ _ => sq_nonneg _)
    rw [sum_union hdisj, hsum_U, hparseval_gen M f] at hle
    linarith
  have hmul_p : (p : ℝ) * ((M.totient : ℝ) * (C : ℝ) + (K : ℝ) * (W : ℝ)) ≤
      (p : ℝ) * ((M : ℝ) * (W : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_union (Nat.cast_nonneg p)
  have hpK_R : (p : ℝ) * (K : ℝ) = (M : ℝ) := by exact_mod_cast hKM_mul
  have hp1_R : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp.one_le
  have hfinal_R : ((p * M.totient * C : ℕ) : ℝ) ≤ (((p - 1) * M * W : ℕ) : ℝ) := by
    push_cast
    rw [hp1_R]
    nlinarith
  exact_mod_cast hfinal_R


private lemma energyAt {N M R D L e : ℕ} [NeZero N] [NeZero L]
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hST : S.card*T.card=N)
    (horbT : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu T (↑u*z)=nu T z)
    (div : T.card ∣ S.card^2*nu T (D:ZMod N)) (hN : N=M*R)
    (hL : N=L*D) (he : nu T (D:ZMod N)=R*e) :
    ∃ C : ℕ, C*M=e*S.card^3 ∧
      (∀ u : (ZMod L)ˣ, ‖∑ x ∈ S, chi L ↑u (x.val:ZMod L)‖^2=(C:ℝ)) ∧
      (∀ y : ZMod N, nu T y=R*e → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) := by
  obtain ⟨C0,hC0⟩ := div
  have rp : 0<R := Nat.pos_of_dvd_of_pos (show R∣N from ⟨M,hN.trans (mul_comm ..)⟩) (NeZero.pos _)
  have hMN : L∣N := ⟨D,hL⟩
  have ambient (y : ZMod N) (hy : nu T y=R*e) :
      ‖∑ x ∈ S, chi N y x‖^2=(C0:ℝ) := by
    have a := hd.2.2 y
    have v : (S.card:ℝ)^2*nu T (D:ZMod N)=(T.card:ℝ)*C0 := by exact_mod_cast hC0
    rw [hy,← he,v] at a
    exact mul_left_cancel₀ (by exact_mod_cast hd.2.1.card_pos.ne' : (T.card:ℝ)≠0) a
  have hC0_M : C0 * M = e * S.card ^ 3 := by
    have h1 : R * (C0 * M) = R * (e * S.card ^ 3) := by
      calc R * (C0 * M) = C0 * (M * R) := by ring
        _ = C0 * (S.card * T.card) := congrArg (C0 * ·) (hN.symm.trans hST.symm)
        _ = S.card * (T.card * C0) := by ring
        _ = S.card * (S.card ^ 2 * nu T (D : ZMod N)) := by rw [← hC0]
        _ = R * (e * S.card ^ 3) := by rw [he]; ring
    exact Nat.eq_of_mul_eq_mul_left rp h1
  refine ⟨C0,hC0_M,?_,ambient⟩
  intro u
  have hNM : N / L = D := by rw [hL, Nat.mul_div_cancel_left _ (NeZero.pos L)]
  let y : ZMod N := ((D * (u : ZMod L).val : ℕ) : ZMod N)
  have hsum_eq : ∑ x ∈ S, chi L ↑u (x.val : ZMod L) = ∑ x ∈ S, chi N y x := by
    refine sum_congr rfl fun x _ => ?_
    have hx : ZMod.castHom hMN (ZMod L) x = (x.val : ZMod L) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
    rw [← hx, ← wave hMN (u : ZMod L) x, hNM]
  rw [hsum_eq]
  have hgcd_y : y.val.gcd N = D := by
    have hval : y.val = (D * (u : ZMod L).val) % N := by dsimp [y]; rw [ZMod.val_natCast]
    have hg : y.val.gcd N = (D * (u : ZMod L).val).gcd N := by
      rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
    have hg2 : (D * (u : ZMod L).val).gcd N = (D * (u : ZMod L).val).gcd (D * L) :=
      congrArg (Nat.gcd _) (hL.trans (mul_comm L D))
    rw [hg, hg2, Nat.gcd_mul_left]
    have hu_cop : (u : ZMod L).val.Coprime L :=
      (ZMod.isUnit_iff_coprime _ L).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    rw [hu_cop.gcd_eq_one, mul_one]
  exact ambient y (by rw [nu_eq_of_gcd horbT y,hgcd_y,he])



private lemma noRise {N M R r k j B : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (hr5 : 5≤r) (cop : M.Coprime r) (rk : R=r^k) (en : N=M*R)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (prod : S.card*T.card=N)
    (ut : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu T (↑u*z)=nu T z)
    (div : ∀ y : ZMod N, T.card∣S.card^2*nu T y)
    (two : 2∣M) (tot : 3*M.totient=M) (lo : 2*M ≤ 3*S.card^2) (hi : 4*S.card^2 ≤ 3*M)
    (le : B≤S.card) (geom : 2*M.totient ≤ (S.card-B)^2)
    (col : ∀ D L : ℕ, D∣R → N=L*D → ((S ×ˢ S).filter fun z => z.1.val%L=z.2.val%L).card ≤ S.card+(D-1)*B)
    (jp : 1≤j) (jk : j≤k) (rise : nu T ((r:ZMod N)^j)=R*(1+r^j)) : False := by
  let D := r^j
  let L := M*r^(k-j)
  have dp : 5≤D := hr5.trans (Nat.le_self_pow (Nat.ne_of_gt jp) _)
  have lp : 0<L := Nat.mul_pos (NeZero.pos _) (pow_pos hr.pos _)
  have : NeZero L := ⟨lp.ne'⟩
  have eq : N=L*D := by
    unfold L D
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel jk,← rk,← en]
  have dvd : D∣R := rk ▸ pow_dvd_pow r jk
  have den : 4*L ≤ 15*L.totient := by
    unfold L
    rw [Nat.totient_mul (cop.pow_right _)]
    have h : 4*r^(k-j) ≤ 5*(r^(k-j)).totient := by
      by_cases z : k-j=0
      · simp [z]
      rw [Nat.totient_prime_pow hr (by omega),show r^(k-j)=r^(k-j-1)*r by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      rw [mul_left_comm 4,mul_left_comm 5]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left M h).trans (by exact le_of_eq (by nth_rw 1 [← tot];ring))
  obtain ⟨C,hC,pr,_⟩ := energyAt hd prod ut (div (D:ZMod N)) en eq
    (by simpa only [D,Nat.cast_pow] using rise : nu T (D:ZMod N)=R*(1+D))
  let W := ((S ×ˢ S).filter fun z => z.1.val%L=z.2.val%L).card
  have wp : 2*L.totient*C ≤ L*W := by
    have t := projected_parseval (show L∣N from ⟨D,eq⟩) Nat.prime_two
      (show 2∣L from dvd_mul_of_dvd_left two _) S pr
    simpa [W] using t
  have a : 8*C ≤ 15*W := by
    apply Nat.le_of_mul_le_mul_left _ lp
    nlinarith only [Nat.mul_le_mul_right (2*C) den,wp]
  have b : 2*((1+D)*S.card) ≤ 3*C := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos M)
    nlinarith only [Nat.mul_le_mul_right ((1+D)*S.card) lo,hC]
  have c : 16*((1+D)*S.card) ≤ 45*(S.card+(D-1)*B) := by
    have w : W ≤ S.card+(D-1)*B := col D L dvd eq
    omega
  have bl : S.card ≤ 4*B := by
    by_contra v
    have u := Nat.mul_le_mul_left (D-1) (show 4*B ≤ S.card by omega)
    have t : D-1+1=D := by omega
    nlinarith only [c,u,Nat.mul_le_mul_right S.card t.le,Nat.mul_le_mul_right S.card t.ge,
      Nat.mul_le_mul_right S.card dp,hd.1.card_pos]
  have z := Nat.pow_le_pow_left (show 4*(S.card-B) ≤ 3*S.card by omega) 2
  nlinarith only [z,hi,geom,tot,NeZero.pos M]


set_option maxHeartbeats 2400000 in
theorem magnitudes_of_bounds (bounds : ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) →
    ∃ B : ℕ, B≤S.card ∧
      2*((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card ≤ (S.card-B)^2 ∧
      ∀ D L : ℕ, D∣R → N=L*D → ((S ×ˢ S).filter fun z => z.1.val%L=z.2.val%L).card ≤ S.card+(D-1)*B) :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    ∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card := by
  intro N M R p q r a b k _ _ hp hq hr hpq hpr hqr ha hb hk rk hM hN S T hd hprimS hprimT hST hnrS horb hdiv
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  have hMN : M ∣ N := ⟨R, hN⟩
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hpN : p ∣ N := hpM.trans hMN
  have hqN : q ∣ N := hqM.trans hMN
  have hrN : R ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a).pow_right b
  have hcopMr : M.Coprime r := by
    rw [hM]
    exact (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left b)
  have crs : r.Coprime S.card := hr.coprime_iff_not_dvd.mpr hnrS
  have rp : 0<R := by rw [rk];exact pow_pos hr.pos _
  have hcop_rS : R.Coprime S.card := by rw [rk];exact crs.pow_left _
  have hcopMR : M.Coprime R := by rw [rk];exact hcopMr.pow_right _
  have hrT : R ∣ T.card := hcop_rS.dvd_of_dvd_mul_left (by rw [hST];exact hrN)
  have hr_dvd_nuT : ∀ y : ZMod N, R ∣ nu T y := by
    intro y
    exact (hcop_rS.pow_right 2).dvd_of_dvd_mul_left (hrT.trans (hdiv y))
  have hM_tot : M.totient = p ^ (a - 1) * (p - 1) * (q ^ (b - 1) * (q - 1)) := by
    rw [hM, Nat.totient_mul hcop_pq, Nat.totient_prime_pow hp (by omega),
      Nat.totient_prime_pow hq (by omega)]
  have hpq_tot : p * q * M.totient = (p - 1) * (q - 1) * M := by
    rw [hM_tot, hM]
    have hp_p : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hq_p : q * q ^ (b - 1) = q ^ b := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc p * q * (p ^ (a - 1) * (p - 1) * (q ^ (b - 1) * (q - 1)))
        = (p - 1) * (q - 1) * ((p * p ^ (a - 1)) * (q * q ^ (b - 1))) := by ring
      _ = (p - 1) * (q - 1) * (p ^ a * q ^ b) := by rw [hp_p, hq_p]
  -- 1) Projection counts `d = D_M(S)` and `DT = D_M(T) = R^2 * e`.
  set d := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  set DT := ((T ×ˢ T).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hUS_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient * d :=
    card_coprime_eq_totient_mul hMN horbS
  have hUT_eq : ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient * DT :=
    card_coprime_eq_totient_mul hMN horbT
  have hd_pos : 0 < d := by
    obtain ⟨x, hx, y, hy, hnp, hnq⟩ := exists_two_prime_diff hd.1 hprimS hp hq hpN hqN
    have hpos : 0 < ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
      refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
      rw [hM]
      exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
        ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right b)
    by_contra h0; have : d = 0 := by omega
    rw [this, mul_zero] at hUS_eq; omega
  have hDT_pos : 0 < DT := by
    obtain ⟨x, hx, y, hy, hnp, hnq⟩ := exists_two_prime_diff hd.2.1 hprimT hp hq hpN hqN
    have hpos : 0 < ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M).card := by
      refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
      rw [hM]
      exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
        ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right b)
    by_contra h0; have : DT = 0 := by omega
    rw [this, mul_zero] at hUT_eq; omega
  have hr2_dvd_DT : R ^ 2 ∣ DT := by
    have hdvd := card_sq_dvd_proj_diff hMN (isFormallyDual_symm hd)
    change T.card ^ 2 ∣ M * S.card * DT at hdvd
    have hr2T : R ^ 2 ∣ T.card ^ 2 := pow_dvd_pow_of_dvd hrT 2
    have hcop_r2 : (R ^ 2).Coprime (M * S.card) :=
      (hcopMR.symm.pow_left 2).mul_right (hcop_rS.pow_left 2)
    exact hcop_r2.dvd_of_dvd_mul_left (hr2T.trans hdvd)
  obtain ⟨e, he_eq⟩ := hr2_dvd_DT
  have he_pos : 1 ≤ e := by
    by_contra h0; have : e = 0 := by omega
    rw [this, mul_zero] at he_eq; omega
  have hUS_le_p : p * (M.totient * d) ≤ (p - 1) * S.card ^ 2 := by
    rw [← hUS_eq]
    have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
        ((S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val) := by
      intro z hz
      obtain ⟨hzS, hcopz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzS, hp.coprime_iff_not_dvd.mp (hcopz.coprime_dvd_right hpM).symm⟩
    exact (Nat.mul_le_mul_left p (card_le_card hsub)).trans (cauchy_schwarz_mod S hp hpN)
  have hUT_le_p : p * (M.totient * DT) ≤ (p - 1) * T.card ^ 2 := by
    rw [← hUT_eq]
    have hsub : ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
        ((T ×ˢ T).filter fun z => ¬ p ∣ (z.1 - z.2).val) := by
      intro z hz
      obtain ⟨hzT, hcopz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzT, hp.coprime_iff_not_dvd.mp (hcopz.coprime_dvd_right hpM).symm⟩
    exact (Nat.mul_le_mul_left p (card_le_card hsub)).trans (cauchy_schwarz_mod T hp hpN)
  have hzd : (q - 1) * M * d ≤ q * S.card ^ 2 := by
    have h1 : (p - 1) * ((q - 1) * M * d) ≤ (p - 1) * (q * S.card ^ 2) := by
      calc (p - 1) * ((q - 1) * M * d) = (p * q * M.totient) * d := by rw [hpq_tot]; ring
        _ = q * (p * (M.totient * d)) := by ring
        _ ≤ q * ((p - 1) * S.card ^ 2) := Nat.mul_le_mul_left q hUS_le_p
        _ = (p - 1) * (q * S.card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.sub_pos_of_lt hp.one_lt)
  have hze : (q - 1) * e * S.card ^ 2 ≤ q * M := by
    have hST2 : S.card ^ 2 * T.card ^ 2 = M ^ 2 * R ^ 2 := by
      calc S.card ^ 2 * T.card ^ 2 = (S.card * T.card) ^ 2 := by ring
        _ = (M * R) ^ 2 := congrArg (· ^ 2) (hST.trans hN)
        _ = M ^ 2 * R ^ 2 := by ring
    have h1 : (p - 1) * M * R ^ 2 * ((q - 1) * e * S.card ^ 2) ≤
        (p - 1) * M * R ^ 2 * (q * M) := by
      calc (p - 1) * M * R ^ 2 * ((q - 1) * e * S.card ^ 2)
          = (p * q * M.totient) * (R ^ 2 * e) * S.card ^ 2 := by rw [hpq_tot]; ring
        _ = q * S.card ^ 2 * (p * (M.totient * DT)) := by rw [he_eq]; ring
        _ ≤ q * S.card ^ 2 * ((p - 1) * T.card ^ 2) := Nat.mul_le_mul_left _ hUT_le_p
        _ = (p - 1) * q * (S.card ^ 2 * T.card ^ 2) := by ring
        _ = (p - 1) * M * R ^ 2 * (q * M) := by rw [hST2]; ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (NeZero.pos M)) (pow_pos rp 2))
  have hzX_lo : (q - 1) * M ≤ q * S.card ^ 2 :=
    (Nat.le_mul_of_pos_right _ hd_pos).trans hzd
  have hzX_hi : (q - 1) * S.card ^ 2 ≤ q * M := by
    calc (q - 1) * S.card ^ 2 ≤ (q - 1) * e * S.card ^ 2 := by
          have : (q - 1) * S.card ^ 2 * 1 ≤ (q - 1) * S.card ^ 2 * e := Nat.mul_le_mul_left _ he_pos
          linarith
      _ ≤ q * M := hze
  have hde_bound : (q - 1) ^ 2 * (d * e) ≤ q ^ 2 := by
    have h1 : M * S.card ^ 2 * ((q - 1) ^ 2 * (d * e)) ≤ M * S.card ^ 2 * q ^ 2 := by
      calc M * S.card ^ 2 * ((q - 1) ^ 2 * (d * e))
          = ((q - 1) * M * d) * ((q - 1) * e * S.card ^ 2) := by ring
        _ ≤ (q * S.card ^ 2) * (q * M) := Nat.mul_le_mul hzd hze
        _ = M * S.card ^ 2 * q ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (NeZero.pos M) (pow_pos hd.1.card_pos 2))
  have hde_cases : (d = 1 ∧ e = 1) ∨ (p = 2 ∧ q = 3 ∧ d * e ≤ 2) := by
    by_cases hq5 : 5 ≤ q
    · left
      have hlt : q ^ 2 < (q - 1) ^ 2 * 2 := by
        have hqm : q - 1 + 1 = q := by omega
        nlinarith only [hq5, hqm]
      have hde1 : d * e ≤ 1 := by
        by_contra hge
        have h2 : (q - 1) ^ 2 * 2 ≤ (q - 1) ^ 2 * (d * e) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hd1 : d = 1 := by
        by_contra hne
        have : 2 * 1 ≤ d * e := Nat.mul_le_mul (by omega) he_pos
        omega
      have he1 : e = 1 := by rw [hd1, one_mul] at hde1; omega
      exact ⟨hd1, he1⟩
    · right
      have hq_ne4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have hp2 : p = 2 := by have := hp.two_le; have := hq.two_le; omega
      have hq3 : q = 3 := by have := hp.two_le; have := hq.two_le; omega
      rw [hq3] at hde_bound
      norm_num at hde_bound
      exact ⟨hp2, hq3, by omega⟩
  have he_alt : e = 1 ∨ (e = 2 ∧ p = 2 ∧ q = 3) := by
    rcases hde_cases with ⟨_, he1⟩ | ⟨hp2, hq3, hde2⟩
    · exact Or.inl he1
    · have : e ≤ 2 := by
        calc e = 1 * e := (one_mul e).symm
          _ ≤ d * e := Nat.mul_le_mul_right e hd_pos
          _ ≤ 2 := hde2
      have : e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hp2, hq3⟩
  have hr5 (v : p=2 ∧ q=3) : 5≤r := by
    have := hr.two_le
    have ne : r≠4 := by intro eq;exact absurd (eq ▸ hr) (by decide)
    omega
  have ds := levelProj hr rk hcopMR hN hMN horbS
  let f := fun i : ℕ => nu S ((r:ZMod N)^i)
  have small : mass r k f=1 ∨ (mass r k f ≤ 2 ∧ 5≤r) := by
    change d=mass r k f at ds
    rw [← ds]
    rcases hde_cases with h|⟨p2,q3,de⟩
    · exact Or.inl h.1
    exact Or.inr ⟨le_trans (Nat.le_mul_of_pos_right _ he_pos) de,hr5 ⟨p2,q3⟩⟩
  obtain ⟨s1,s2,s3⟩ := support hr rk hN hk horbS f (fun _ => rfl) small
  obtain ⟨B,bl,geom,col⟩ := bounds N M R p q r a b k hp hq hr hpq hpr hqr ha hb hk rk hM hN S hprimS horbS s2 s3
  have h2US_le : 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤ S.card ^ 2 :=
    geom.trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have hUS_ge_tot : M.totient ≤ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
    rw [hUS_eq]; exact Nat.le_mul_of_pos_right _ hd_pos
  have h2tot_le : 2 * M.totient ≤ S.card ^ 2 :=
    (Nat.mul_le_mul_left 2 hUS_ge_tot).trans h2US_le
  -- 3) Restrict `(p, q)` to `p = 2` or `(p, q) ∈ {(3, 5), (3, 7)}`.
  have hpq_restr : p = 2 ∨ p = 3 ∧ (q = 5 ∨ q = 7) := by
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hineq : 2 * (p - 1) * (q - 1) ^ 2 ≤ p * q ^ 2 := by
        have h1 : M * (2 * (p - 1) * (q - 1) ^ 2) ≤ M * (p * q ^ 2) := by
          calc M * (2 * (p - 1) * (q - 1) ^ 2)
              = 2 * (q - 1) * ((p - 1) * (q - 1) * M) := by ring
            _ = p * q * (q - 1) * (2 * M.totient) := by rw [← hpq_tot]; ring
            _ ≤ p * q * ((q - 1) * S.card ^ 2) := by
                have := Nat.mul_le_mul_left (p * q * (q - 1)) h2tot_le
                linarith
            _ ≤ p * q * (q * M) := Nat.mul_le_mul_left (p * q) hzX_hi
            _ = M * (p * q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (NeZero.pos M)
      have hp_eq3 : p = 3 := by
        by_contra hpne3
        have hp5 : 5 ≤ p := by
          by_contra hlt
          have : p = 4 := by omega
          rw [this] at hp
          exact absurd hp (by decide)
        have hq7 : 7 ≤ q := by
          by_contra hlt
          have : q = 6 := by omega
          rw [this] at hq
          exact absurd hq (by decide)
        have h1 : 4 * p ≤ 5 * (p - 1) := by omega
        have h2 : 6 * q ≤ 7 * (q - 1) := by omega
        have h3 : 36 * q ^ 2 ≤ 49 * (q - 1) ^ 2 := by
          have h2sq := Nat.pow_le_pow_left h2 2
          calc 36 * q ^ 2 = (6 * q) ^ 2 := by ring
            _ ≤ (7 * (q - 1)) ^ 2 := h2sq
            _ = 49 * (q - 1) ^ 2 := by ring
        have h4 : 144 * (p * q ^ 2) ≤ 245 * ((p - 1) * (q - 1) ^ 2) := by
          have hmul := Nat.mul_le_mul h1 h3
          linarith only [hmul]
        have hpos : 0 < p * q ^ 2 := Nat.mul_pos hp.pos (pow_pos hq.pos 2)
        linarith only [h4, hineq, hpos]
      subst hp_eq3
      refine ⟨rfl, ?_⟩
      have hqm : q - 1 + 1 = q := by have := hq.two_le; omega
      have hq_lt8 : q < 8 := by
        by_contra hge
        have hq8 : 8 ≤ q := by omega
        nlinarith only [hineq, hqm, hq8]
      have hq_cases : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl
      · exact absurd hq (by decide)
      · exact Or.inl rfl
      · exact absurd hq (by decide)
      · exact Or.inr rfl

  let h := fun i : ℕ => nu T ((r:ZMod N)^i)/R
  have defh (i : ℕ) : nu T ((r:ZMod N)^i)=R*h i :=
    (Nat.mul_div_cancel' (hr_dvd_nuT _)).symm
  have dt := levelProj hr rk hcopMR hN hMN horbT
  have he : e=1 ∨ (e=2 ∧ 5≤r) := he_alt.imp_right fun h => ⟨h.1,hr5 h.2⟩
  have flat : ∀ i≤k, h i=e := by
    rcases classify hr rk hrN he hd crs hrT horbS horbT h defh (dt.symm.trans he_eq) with flat|step|bit
    · exact flat
    · exfalso
      obtain ⟨ee,j,jp,jk,jh⟩ := step
      obtain ⟨_,p2,q3⟩ := he_alt.resolve_left (by omega)
      have hr' := hr5 ⟨p2,q3⟩
      have t2 : 2∣M := by rwa [← p2]
      have t3 : 3*M.totient=M := by rw [p2,q3] at hpq_tot;omega
      have lo : 2*M ≤ 3*S.card^2 := by rw [q3] at hzX_lo;omega
      have hi : 4*S.card^2 ≤ 3*M := by rw [q3,ee] at hze;omega
      have gm := (Nat.mul_le_mul_left 2 hUS_ge_tot).trans geom
      exact noRise hr hr' hcopMr rk hN hd hST horbT hdiv t2 t3 lo hi bl gm col jp jk
        (by rw [defh,jh j jk,if_pos le_rfl])
    · exfalso
      obtain ⟨r2,ee,i,_,il,_,zz⟩ := bit
      have br := binary (i:=i) (k:=k) (by rwa [← r2] : R=2^k) hN hk il T horbT (by
        intro j hj ne
        rw [← show (r:ZMod N)=2 by rw [r2,Nat.cast_ofNat],defh,zz j hj ne,mul_zero])
      rw [hUT_eq,he_eq,ee,mul_one] at br
      have h2tot_M : 2 * M.totient ≤ M := by
        have sq : (2*M.totient)^2*R^2 ≤ M^2*R^2 := by
          calc
            _ = (2*M.totient)*(2*(M.totient*R^2)) := by ring
            _ ≤ S.card^2*T.card^2 := Nat.mul_le_mul h2tot_le br
            _ = _ := by rw [← mul_pow,hST,hN,mul_pow]
        have := Nat.le_of_mul_le_mul_right sq (pow_pos rp 2)
        nlinarith only [this]
      have hpq_le : 2 * (p - 1) * (q - 1) ≤ p * q := by
        have h1 : M * (2 * (p - 1) * (q - 1)) ≤ M * (p * q) := by
          calc M * (2 * (p - 1) * (q - 1)) = 2 * ((p - 1) * (q - 1) * M) := by ring
            _ = 2 * (p * q * M.totient) := by rw [← hpq_tot]
            _ = p * q * (2 * M.totient) := by ring
            _ ≤ p * q * M := Nat.mul_le_mul_left _ h2tot_M
            _ = M * (p * q) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (NeZero.pos M)
      rcases hpq_restr with hp2 | ⟨hp3, hq5 | hq7⟩
      · exact hpr (hp2.trans r2.symm)
      · rw [hp3, hq5] at hpq_le; omega
      · rw [hp3, hq7] at hpq_le; omega
  have vals (y : ZMod N) (cy : y.val.Coprime M) : nu T y=R*e := by
    obtain ⟨i,hi,_,z⟩ := level hr rk hN horbT y cy
    rw [z,defh,flat i hi]
  have atR : nu T (R:ZMod N)=R*e := by
    simpa only [rk,Nat.cast_pow,flat k le_rfl] using defh k
  obtain ⟨C,hC,pr,amb⟩ := energyAt hd hST horbT (hdiv (R:ZMod N)) hN hN atR
  exact ⟨C,e,he_pos,he_alt,hC,hzX_lo,hzX_hi,h2tot_le,hpq_restr,
    fun y cy => amb y (vals y cy),pr,s1,s2,s3,hUS_ge_tot⟩

end Unsplit

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := Unsplit.magnitudes_of_bounds Unsplit.bounds
