import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Proves `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H2`:
for every odd prime `p` and `m ≥ 5` with `2^(m-1) < 2 * p^2 < 2^m`,
`g (2 * p^2) ≤ g (2^(m-1))`.

Proof:
1. Five abelian groups of order 16 (`C_16`, `C_8 × C_2`, `C_4 × C_4`, `C_4 × C_2^2`,
   `C_2^4`) are pairwise non-isomorphic via `( #{x | x^2 = 1}, #{x | x^4 = 1} )`,
   giving `5 ≤ g 16`. Lovász monotonicity (`g_le_g_two_mul`) lifts this to
   `5 ≤ g (2^(m-1))` for every `m ≥ 5`.
2. Every group `G` of order `2 * p^2` (`p` odd prime) has a normal Sylow `p`-subgroup
   `P` (index 2, hence abelian of order `p^2`) and an involution `t ∉ P`.
   - If `P` is cyclic (`C_{p^2}`), conjugation by `t` acts by `c` with `c^2 = 1` in
     `ZMod (p^2)`, forcing `c = ±1` (`C_{p^2} × C_2` or `D_{p^2}` — 2 classes).
   - If `P` is non-cyclic (`C_p × C_p`), `P` has exponent `p` and decomposes into
     `+1` and `-1` eigenspaces for `t`-conjugation using `half = (p + 1) / 2`
     (since `2 * half = p + 1`). The three cardinality splits `(p^2, 1)`, `(p, p)`,
     `(1, p^2)` yield `C_p^2 × C_2`, `C_p × D_p`, and `C_p^2 ⋊_{-1} C_2` (3 classes).
   Thus `g (2 * p^2) ≤ 5`.
-/

open CategoryTheory Erdos1160

namespace Erdos1160TwoPrimeSq

private abbrev Classes (n : ℕ) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private lemma classes_finite (n : ℕ) : (Classes n).Finite :=
  OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order n

private lemma g_two_pow_mono {k m : ℕ} (hkm : k ≤ m) : g (2 ^ k) ≤ g (2 ^ m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : g (2 ^ (k + d)) ≤ g (2 * 2 ^ (k + d)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (k + d))
    rw [show 2 * 2 ^ (k + d) = 2 ^ (k + (d + 1)) by rw [← pow_succ', Nat.add_assoc]] at hstep
    exact (ih (by omega)).trans hstep

private def inv24 (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ × ℕ :=
  ((Finset.univ.filter (fun x : G => x * x = 1)).card,
   (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card)

private lemma inv24_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃* H) :
    inv24 G = inv24 H := by
  have h2 : (Finset.univ.filter (fun x : G => x * x = 1)).card =
      (Finset.univ.filter (fun x : H => x * x = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_mul, hx, map_one]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_mul, hy], e.apply_symm_apply y⟩
  have h4 : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card =
      (Finset.univ.filter (fun x : H => x ^ 4 = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx, map_one]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_pow, hy], e.apply_symm_apply y⟩
  simp only [inv24, h2, h4]

private lemma five_le_g_16 : 5 ≤ g 16 := by
  let G0 := Multiplicative (ZMod 16)
  let G1 := Multiplicative (ZMod 8 × ZMod 2)
  let G2 := Multiplicative (ZMod 4 × ZMod 4)
  let G3 := Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)
  let G4 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  let fam : Fin 5 → FiniteGrp.{0}
    | 0 => FiniteGrp.of G0
    | 1 => FiniteGrp.of G1
    | 2 => FiniteGrp.of G2
    | 3 => FiniteGrp.of G3
    | 4 => FiniteGrp.of G4
  let iv : Fin 5 → ℕ × ℕ
    | 0 => inv24 G0
    | 1 => inv24 G1
    | 2 => inv24 G2
    | 3 => inv24 G3
    | 4 => inv24 G4
  have hord : ∀ i : Fin 5, Nat.card (fam i) = 16 := by
    intro i; fin_cases i
    · change Nat.card G0 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G1 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G2 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G3 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G4 = 16; rw [Nat.card_eq_fintype_card]; decide
  have hvals : ∀ i j : Fin 5, iv i = iv j → i = j := by decide
  have hinj : Function.Injective (fun i : Fin 5 =>
      (⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (fam i), fam i, hord i, rfl⟩ : Classes 16)) := by
    intro i j hij
    obtain ⟨iso⟩ := Quotient.exact (congrArg Subtype.val hij)
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    apply hvals
    fin_cases i <;> fin_cases j <;> exact inv24_eq_of_mulEquiv e
  let : Finite (Classes 16) := (classes_finite 16).to_subtype
  calc (5 : ℕ) = Nat.card (Fin 5) := by simp
    _ ≤ Nat.card (Classes 16) := Nat.card_le_card_of_injective _ hinj
    _ = g 16 := Nat.card_coe_set_eq _

private lemma g_le_of_surj {n : ℕ} {α : Type*} [Finite α] (f : α → FiniteGrp.{0})
    (hsurj : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, Nonempty (G ≃* f a)) :
    g n ≤ Nat.card α := by
  classical
  let : Finite (Classes n) := (classes_finite n).to_subtype
  choose pick hpick using fun c : Classes n => hsurj c.property.choose c.property.choose_spec.1
  have hinj : Function.Injective pick := by
    intro c d hcd
    obtain ⟨ec⟩ := hpick c
    obtain ⟨ed⟩ := hpick d
    have ef : f (pick c) ≃* f (pick d) := by rw [hcd]
    have e : c.property.choose ≃* d.property.choose :=
      ec.trans (ef.trans ed.symm)
    apply Subtype.ext
    rw [← c.property.choose_spec.2, ← d.property.choose_spec.2]
    exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e)
  rw [show g n = Nat.card (Classes n) from (Nat.card_coe_set_eq _).symm]
  exact Nat.card_le_card_of_injective pick hinj

private lemma prime_sq_comm {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p ^ 2) : ∀ x y : P, x * y = y * x := by
  have hpg : IsPGroup p P := IsPGroup.of_card hP
  have hnt : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial, hP]
    have := hp.out.two_le; nlinarith
  have hznt : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
  have hzc_gt : 1 < Nat.card (Subgroup.center P) :=
    Finite.one_lt_card_iff_nontrivial.mpr hznt
  have hmul : Nat.card (P ⧸ Subgroup.center P) * Nat.card (Subgroup.center P) = p ^ 2 := by
    have hi := Subgroup.index_mul_card (Subgroup.center P)
    rwa [Subgroup.index_eq_card, hP] at hi
  have hzc_dvd : Nat.card (Subgroup.center P) ∣ p ^ 2 := ⟨_, by linarith⟩
  have hq_cyc : IsCyclic (P ⧸ Subgroup.center P) := by
    rw [Nat.dvd_prime_pow hp.out] at hzc_dvd
    obtain ⟨i, hi, hcard⟩ := hzc_dvd
    interval_cases i
    · rw [pow_zero] at hcard; omega
    · have hq : Nat.card (P ⧸ Subgroup.center P) = p := by
        rw [hcard, pow_one, sq] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul
      exact isCyclic_of_prime_card hq
    · have hq : Nat.card (P ⧸ Subgroup.center P) = 1 := by
        rw [hcard] at hmul
        have hpos : 0 < p ^ 2 := pow_pos hp.out.pos 2
        nlinarith
      have : Subsingleton (P ⧸ Subgroup.center P) :=
        (Nat.card_eq_one_iff_unique.mp hq).1
      exact isCyclic_of_subsingleton
  obtain ⟨g0, hg0⟩ := hq_cyc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g0
  intro x y
  obtain ⟨a, ha⟩ := hg0 (QuotientGroup.mk x)
  obtain ⟨b, hb⟩ := hg0 (QuotientGroup.mk y)
  have hx : g ^ a * x⁻¹ ∈ Subgroup.center P := by
    have : (QuotientGroup.mk' (Subgroup.center P)) (g ^ a * x⁻¹) = 1 := by
      rw [map_mul, map_zpow, map_inv]
      have ha' : (QuotientGroup.mk' (Subgroup.center P) g) ^ a = QuotientGroup.mk' (Subgroup.center P) x := ha
      rw [ha', mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  have hy : g ^ b * y⁻¹ ∈ Subgroup.center P := by
    have : (QuotientGroup.mk' (Subgroup.center P)) (g ^ b * y⁻¹) = 1 := by
      rw [map_mul, map_zpow, map_inv]
      have hb' : (QuotientGroup.mk' (Subgroup.center P) g) ^ b = QuotientGroup.mk' (Subgroup.center P) y := hb
      rw [hb', mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  obtain ⟨zx, hzx, ex⟩ : ∃ zx ∈ Subgroup.center P, x = g ^ a * zx :=
    ⟨x * (g ^ a)⁻¹, by
      have h1 := (Subgroup.center P).inv_mem hx
      rwa [mul_inv_rev, inv_inv] at h1, by
      have h1 : x * (g ^ a)⁻¹ ∈ Subgroup.center P := by
        have h0 := (Subgroup.center P).inv_mem hx; rwa [mul_inv_rev, inv_inv] at h0
      rw [Subgroup.mem_center_iff.mp h1 (g ^ a)]; group⟩
  obtain ⟨zy, hzy, ey⟩ : ∃ zy ∈ Subgroup.center P, y = g ^ b * zy :=
    ⟨y * (g ^ b)⁻¹, by
      have h1 := (Subgroup.center P).inv_mem hy
      rwa [mul_inv_rev, inv_inv] at h1, by
      have h1 : y * (g ^ b)⁻¹ ∈ Subgroup.center P := by
        have h0 := (Subgroup.center P).inv_mem hy; rwa [mul_inv_rev, inv_inv] at h0
      rw [Subgroup.mem_center_iff.mp h1 (g ^ b)]; group⟩
  rw [ex, ey]
  have c1 := (Subgroup.mem_center_iff.mp hzx)
  have c2 := (Subgroup.mem_center_iff.mp hzy)
  calc g ^ a * zx * (g ^ b * zy)
      = g ^ a * (zx * g ^ b) * zy := by group
    _ = g ^ a * (g ^ b * zx) * zy := by rw [← c1 (g ^ b)]
    _ = (g ^ a * g ^ b) * (zx * zy) := by group
    _ = (g ^ b * g ^ a) * (zy * zx) := by rw [← zpow_add, ← zpow_add, add_comm a b, c1 zy]
    _ = g ^ b * (g ^ a * zy) * zx := by group
    _ = g ^ b * (zy * g ^ a) * zx := by rw [c2 (g ^ a)]
    _ = g ^ b * zy * (g ^ a * zx) := by group

private lemma zmod_prime_sq_mul_self_eq_one {p : ℕ} [hp : Fact p.Prime] (hpodd : Odd p)
    {c : ZMod (p ^ 2)} (hc : c * c = 1) : c = 1 ∨ c = -1 := by
  have : NeZero (p ^ 2) := ⟨by positivity [hp.out.pos]⟩
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((c.val : ℤ) - 1) * ((c.val : ℤ) + 1) := by
    have h0 : ((((c.val : ℤ) - 1) * ((c.val : ℤ) + 1) : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      calc (c - 1) * (c + 1) = c * c - 1 := by ring
        _ = 0 := by rw [hc, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp h0
  have hnotboth : ¬ ((p : ℤ) ∣ (c.val : ℤ) - 1 ∧ (p : ℤ) ∣ (c.val : ℤ) + 1) := by
    rintro ⟨h1, h2⟩
    have hsub : (p : ℤ) ∣ ((c.val : ℤ) + 1) - ((c.val : ℤ) - 1) := dvd_sub h2 h1
    have h2dvd : (p : ℤ) ∣ 2 := by simpa [show ((c.val : ℤ) + 1) - ((c.val : ℤ) - 1) = 2 by ring] using hsub
    have hnat : p ∣ 2 := Int.ofNat_dvd.mp h2dvd
    have hle := Nat.le_of_dvd (by decide) hnat
    obtain ⟨k, hk⟩ := hpodd
    have := hp.out.two_le
    omega
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  by_cases h1 : (p : ℤ) ∣ (c.val : ℤ) - 1
  · left
    have h2 : ¬ (p : ℤ) ∣ (c.val : ℤ) + 1 := fun h => hnotboth ⟨h1, h⟩
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((c.val : ℤ) + 1) :=
      (hpz.coprime_iff_not_dvd.mpr h2).pow_left
    have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (c.val : ℤ) - 1 := by
      push_cast at hdvd ⊢
      exact hcop.dvd_of_dvd_mul_right hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hd1
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.mp hz
  · right
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((c.val : ℤ) - 1) :=
      (hpz.coprime_iff_not_dvd.mpr h1).pow_left
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (c.val : ℤ) + 1 := by
      push_cast at hdvd ⊢
      exact hcop.dvd_of_dvd_mul_left hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hd2
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    exact eq_neg_of_add_eq_zero_left hz

private lemma elem_abelian_sq {p : ℕ} [hp : Fact p.Prime] {P : Type*} [CommGroup P] [Finite P]
    (hP : Nat.card P = p ^ 2) (hexp : ∀ x : P, x ^ p = 1) :
    Nonempty (Multiplicative (ZMod p × ZMod p) ≃* P) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1lt : 1 < Nat.card P := by rw [hP]; have := hp.out.two_le; nlinarith
  haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp h1lt
  obtain ⟨a, ha1⟩ := exists_ne (1 : P)
  have ha_ord : orderOf a = p :=
    ((hp.out.dvd_iff_eq (fun h => ha1 (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one (hexp a))).symm
  have hza_card : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha_ord]
  have hb_ex : ∃ b : P, b ∉ Subgroup.zpowers a := by
    by_contra! hall
    have htop : Subgroup.zpowers a = ⊤ := by ext x; simp [hall x]
    have htop_c : Nat.card (Subgroup.zpowers a) = p ^ 2 := by
      rw [htop, Nat.card_congr (Subgroup.topEquiv (G := P)).toEquiv, hP]
    have : p = p ^ 2 := hza_card.symm.trans htop_c
    have := hp.out.two_le; nlinarith
  obtain ⟨b, hb⟩ := hb_ex
  have hb1 : b ≠ 1 := fun h => hb (h ▸ (Subgroup.zpowers a).one_mem)
  have hb_ord : orderOf b = p :=
    ((hp.out.dvd_iff_eq (fun h => hb1 (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one (hexp b))).symm
  have hpow_add (u : P) (hu : u ^ p = 1) (i j : ZMod p) :
      u ^ (i + j).val = u ^ i.val * u ^ j.val := by
    rw [← pow_add, ZMod.val_add]
    have hmod : u ^ ((i.val + j.val) % p) * (u ^ p) ^ ((i.val + j.val) / p) =
        u ^ (i.val + j.val) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hu, one_pow, mul_one] at hmod
    exact hmod
  let f : Multiplicative (ZMod p × ZMod p) →* P :=
    { toFun := fun z => a ^ (Multiplicative.toAdd z).1.val * b ^ (Multiplicative.toAdd z).2.val
      map_one' := by simp
      map_mul' := fun x y => by
        rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
        rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
        simp only [toAdd_mul, hx, hy, Prod.mk_add_mk]
        rw [hpow_add a (hexp a) x1 y1, hpow_add b (hexp b) x2 y2]
        ac_rfl }
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro z hz
    rw [MonoidHom.mem_ker] at hz
    rcases hzt : Multiplicative.toAdd z with ⟨i, j⟩
    have heq : a ^ i.val * b ^ j.val = 1 := by simpa [f, hzt] using hz
    have hbj : b ^ j.val ∈ Subgroup.zpowers a := by
      have : b ^ j.val = (a ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right heq
      rw [this]
      exact (Subgroup.zpowers a).inv_mem ((Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers a) _)
    have hj0 : j = 0 := by
      by_contra hjne
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hjne (by
        have := ZMod.natCast_zmod_val j; rw [h] at this; simpa using this.symm))
      have hjlt : j.val < p := ZMod.val_lt j
      have hcop : Nat.Coprime j.val p :=
        (hp.out.coprime_iff_not_dvd.mpr (fun hd => by
          have := Nat.le_of_dvd hjpos hd; omega)).symm
      have hk : (j.val * (j⁻¹ : ZMod p).val) % p = 1 := by
        have hmul_z : j * j⁻¹ = 1 := mul_inv_cancel₀ hjne
        have hval := congrArg ZMod.val hmul_z
        rw [ZMod.val_mul, ZMod.val_one] at hval
        exact hval
      let k := (j⁻¹ : ZMod p).val
      have hbmem : b ∈ Subgroup.zpowers a := by
        have hpow_b : (b ^ j.val) ^ k = b := by
          rw [← pow_mul, ← pow_mod_orderOf, hb_ord, hk, pow_one]
        rw [← hpow_b]
        exact (Subgroup.zpowers a).pow_mem hbj k
      exact hb hbmem
    have hi0 : i = 0 := by
      rw [hj0, ZMod.val_zero, pow_zero, mul_one] at heq
      have hdvd : p ∣ i.val := ha_ord.symm.dvd.trans (orderOf_dvd_of_pow_eq_one heq)
      have hilt : i.val < p := ZMod.val_lt i
      have hival : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hilt
      have := ZMod.natCast_zmod_val i; rw [hival] at this; simpa using this.symm
    exact Multiplicative.toAdd.injective (by simp [hzt, hi0, hj0])
  let : Fintype P := Fintype.ofFinite P
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := P), hP, Fintype.card_congr Multiplicative.toAdd,
        Fintype.card_prod, ZMod.card, sq]
  exact ⟨MulEquiv.ofBijective f hbij⟩

private def semiEquivProd {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} :
    N ⋊[φ] H ≃ N × H where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {N H : Type*} [Group N] [Group H] [Finite N] [Finite H] {φ : H →* MulAut N} :
    Finite (N ⋊[φ] H) :=
  Finite.of_equiv _ semiEquivProd.symm

private lemma zmod2_or (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_11 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide

private def negAut2 (p : ℕ) : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod p × ZMod p)) where
  toFun s :=
    if Multiplicative.toAdd s = 0 then 1
    else
      { toFun := fun x => Multiplicative.ofAdd (-(Multiplicative.toAdd x))
        invFun := fun x => Multiplicative.ofAdd (-(Multiplicative.toAdd x))
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        map_mul' := fun x y => by
          apply Multiplicative.toAdd.injective
          simp [toAdd_mul, neg_add, add_comm] }
  map_one' := by simp
  map_mul' a b := by
    apply MulEquiv.ext; intro x
    rcases zmod2_or (Multiplicative.toAdd a) with h1 | h1 <;>
    rcases zmod2_or (Multiplicative.toAdd b) with h2 | h2 <;>
    simp [toAdd_mul, h1, h2, zmod2_11, ZMod.val_zero, ZMod.val_one]

private lemma g_two_mul_prime_sq_le_five {p : ℕ} [hp : Fact p.Prime] (hpodd : Odd p) :
    g (2 * p ^ 2) ≤ 5 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨by positivity [hp.out.pos]⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hpodd; have := hp.out.two_le; omega
  let M0 := Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod 2)
  let M1 := DihedralGroup (p ^ 2)
  let M2 := Multiplicative (ZMod p × ZMod p) × Multiplicative (ZMod 2)
  let M3 := Multiplicative (ZMod p) × DihedralGroup p
  let M4 := Multiplicative (ZMod p × ZMod p) ⋊[negAut2 p] Multiplicative (ZMod 2)
  let fam : Fin 5 → FiniteGrp.{0}
    | 0 => FiniteGrp.of M0
    | 1 => FiniteGrp.of M1
    | 2 => FiniteGrp.of M2
    | 3 => FiniteGrp.of M3
    | 4 => FiniteGrp.of M4
  have hle : g (2 * p ^ 2) ≤ Nat.card (Fin 5) := by
    refine g_le_of_surj fam fun G hG => ?_
    let : Fintype G := Fintype.ofFinite G
    have hGf : Fintype.card G = 2 * p ^ 2 := by rw [← Nat.card_eq_fintype_card, hG]
    let P : Sylow p G := Classical.arbitrary (Sylow p G)
    have hcardP : Nat.card P.1 = p ^ 2 := by
      change Nat.card P = p ^ 2
      rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul two_ne_zero (by positivity [hp.out.pos]), Finsupp.add_apply,
          Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by
            intro hd; have := Nat.le_of_dvd (by decide) hd; omega),
          zero_add]
    have hindP : P.1.index = 2 := by
      have hm := Subgroup.index_mul_card P.1
      rw [hG, hcardP] at hm
      exact Nat.eq_of_mul_eq_mul_right (by positivity [hp.out.pos]) hm
    have hPN : P.1.Normal := by
      have hnP : Nat.card (Sylow p G) = 1 := by
        have hdvd : Nat.card (Sylow p G) ∣ 2 := hindP ▸ Sylow.card_dvd_index P
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
        · exact h1
        · have hmod := card_sylow_modEq_one p G
          rw [h2] at hmod
          have hdp : p ∣ 1 := (Nat.modEq_iff_dvd' (by decide)).mp hmod.symm
          have := Nat.le_of_dvd (by decide) hdp; omega
      have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnP).1
      exact Sylow.normal_of_subsingleton P
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 _)
    have ht2 : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
    have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
    have htnotP : t ∉ P.1 := by
      intro htP
      have hd : 2 ∣ p ^ 2 := by
        have h := orderOf_dvd_natCard (⟨t, htP⟩ : P.1)
        rw [← Subgroup.orderOf_coe ⟨t, htP⟩, ht] at h
        exact h.trans hcardP.dvd
      exact hpodd.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow hd)
    have hPcomm : ∀ x y : P.1, x * y = y * x := prime_sq_comm hcardP
    by_cases hcyc : IsCyclic P.1
    · -- Case 1: P cyclic of order p^2
      have eP : Multiplicative (ZMod (p ^ 2)) ≃* P.1 :=
        (show Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod (Nat.card P.1)) by
          rw [hcardP]).trans (zmodCyclicMulEquiv hcyc)
      let ρ : ZMod (p ^ 2) → G := fun i => (eP (Multiplicative.ofAdd i) : G)
      have hρ_add (i j : ZMod (p ^ 2)) : ρ (i + j) = ρ i * ρ j := by
        simp [ρ, ofAdd_add, map_mul]
      have hρ_inj : Function.Injective ρ := fun i j hij =>
        Multiplicative.ofAdd.injective (eP.injective (Subtype.ext hij))
      let ψ : ZMod (p ^ 2) →+ ZMod (p ^ 2) :=
        { toFun := fun i => Multiplicative.toAdd
            (eP.symm ⟨t * ρ i * t⁻¹, hPN.conj_mem _ (eP (Multiplicative.ofAdd i)).2 t⟩)
          map_zero' := by simp [ρ]
          map_add' := fun i j => by
            have h : t * (ρ i * ρ j) * t⁻¹ = (t * ρ i * t⁻¹) * (t * ρ j * t⁻¹) := by group
            simp only [hρ_add]
            have hsub : (⟨t * (ρ i * ρ j) * t⁻¹, hPN.conj_mem _ (P.1.mul_mem (eP (Multiplicative.ofAdd i)).2 (eP (Multiplicative.ofAdd j)).2) t⟩ : P.1) =
              ⟨t * ρ i * t⁻¹, hPN.conj_mem _ (eP (Multiplicative.ofAdd i)).2 t⟩ *
              ⟨t * ρ j * t⁻¹, hPN.conj_mem _ (eP (Multiplicative.ofAdd j)).2 t⟩ := Subtype.ext h
            rw [hsub, map_mul, toAdd_mul] }
      have hψ_spec (i : ZMod (p ^ 2)) : ρ (ψ i) = t * ρ i * t⁻¹ :=
        congrArg Subtype.val (eP.apply_symm_apply _)
      have hψ_mul (i : ZMod (p ^ 2)) : ψ i = i * ψ 1 := by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
        calc ψ (k : ZMod (p ^ 2)) = ψ (k • (1 : ZMod (p ^ 2))) := by rw [zsmul_eq_mul, mul_one]
          _ = k • ψ 1 := map_zsmul ψ k 1
          _ = (k : ZMod (p ^ 2)) * ψ 1 := zsmul_eq_mul _ k
      have hsq : ψ 1 * ψ 1 = 1 := by
        rw [← hψ_mul (ψ 1)]
        apply hρ_inj
        rw [hψ_spec, hψ_spec, htinv]
        calc t * (t * ρ 1 * t) * t = (t * t) * ρ 1 * (t * t) := by group
          _ = ρ 1 := by rw [ht2, one_mul, mul_one]
      rcases zmod_prime_sq_mul_self_eq_one hpodd hsq with hc1 | hcm1
      · refine ⟨0, ?_⟩
        have hcomm (i : ZMod (p ^ 2)) : ρ i * t = t * ρ i := by
          have h := hψ_spec i
          rw [hψ_mul i, hc1, mul_one, htinv] at h
          calc ρ i * t = (t * ρ i * t) * t := by rw [← h]
            _ = t * ρ i * (t * t) := by group
            _ = t * ρ i := by rw [ht2, mul_one]
        let f : M0 →* G :=
          { toFun := fun x => ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val
            map_one' := by simp [ρ]
            map_mul' := fun x y => by
              change ρ (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1) *
                  t ^ (Multiplicative.toAdd x.2 + Multiplicative.toAdd y.2).val =
                (ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val) *
                (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd y.2).val)
              rw [hρ_add]
              have htpow : ∀ a b : ZMod 2, t ^ (a + b).val = t ^ a.val * t ^ b.val := by
                intro a b; rcases zmod2_or a with rfl | rfl <;> rcases zmod2_or b with rfl | rfl <;>
                  simp [ht2, zmod2_11, ZMod.val_zero, ZMod.val_one]
              rw [htpow]
              have hc : t ^ (Multiplicative.toAdd x.2).val * ρ (Multiplicative.toAdd y.1) =
                  ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd x.2).val := by
                rcases zmod2_or (Multiplicative.toAdd x.2) with h | h <;>
                  simp [h, ZMod.val_zero, ZMod.val_one, (hcomm _).symm]
              calc ρ (Multiplicative.toAdd x.1) * ρ (Multiplicative.toAdd y.1) *
                      (t ^ (Multiplicative.toAdd x.2).val * t ^ (Multiplicative.toAdd y.2).val)
                  = ρ (Multiplicative.toAdd x.1) *
                      (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd x.2).val) *
                      t ^ (Multiplicative.toAdd y.2).val := by group
                _ = ρ (Multiplicative.toAdd x.1) *
                      (t ^ (Multiplicative.toAdd x.2).val * ρ (Multiplicative.toAdd y.1)) *
                      t ^ (Multiplicative.toAdd y.2).val := by rw [← hc]
                _ = (ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val) *
                      (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd y.2).val) := by group }
        have hinj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro ⟨x1, x2⟩ hx
          rw [MonoidHom.mem_ker] at hx
          change ρ (Multiplicative.toAdd x1) * t ^ (Multiplicative.toAdd x2).val = 1 at hx
          rcases zmod2_or (Multiplicative.toAdd x2) with h2' | h2'
          · simp [h2', ZMod.val_zero] at hx
            have h10 : Multiplicative.toAdd x1 = 0 := hρ_inj (by simpa [ρ] using hx)
            exact Prod.ext (Multiplicative.toAdd.injective h10) (Multiplicative.toAdd.injective h2')
          · simp [h2', ZMod.val_one] at hx
            have : t = (ρ (Multiplicative.toAdd x1))⁻¹ := eq_inv_of_mul_eq_one_right hx
            exact absurd (this ▸ P.1.inv_mem (eP _).2) htnotP
        have hbij : Function.Bijective f := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨hinj, by simp [M0, hGf, mul_comm]⟩
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      · refine ⟨1, ?_⟩
        have hconj (i : ZMod (p ^ 2)) : ρ i * t = t * ρ (-i) := by
          have h := hψ_spec i
          rw [hψ_mul i, hcm1, mul_neg_one, htinv] at h
          calc ρ i * t = (t * t) * (ρ i * t) := by rw [ht2, one_mul]
            _ = t * (t * ρ i * t) := by group
            _ = t * ρ (-i) := by rw [← h]
        let f : M1 →* G :=
          { toFun := fun x => match x with
              | DihedralGroup.r i => ρ i
              | DihedralGroup.sr i => t * ρ i
            map_one' := by change ρ 0 = 1; simp [ρ]
            map_mul' := fun x y => by
              rcases x with i | i <;> rcases y with j | j
              · change ρ (i + j) = ρ i * ρ j; exact hρ_add i j
              · change t * ρ (j - i) = ρ i * (t * ρ j)
                rw [← mul_assoc, hconj i, mul_assoc, ← hρ_add (-i) j, neg_add_eq_sub]
              · change t * ρ (i + j) = (t * ρ i) * ρ j
                rw [mul_assoc, ← hρ_add i j]
              · change ρ (j - i) = (t * ρ i) * (t * ρ j)
                calc ρ (j - i) = ρ (-i + j) := by rw [neg_add_eq_sub]
                  _ = ρ (-i) * ρ j := hρ_add (-i) j
                  _ = (t * t) * (ρ (-i) * ρ j) := by rw [ht2, one_mul]
                  _ = t * (t * ρ (-i)) * ρ j := by group
                  _ = t * (ρ i * t) * ρ j := by rw [← hconj i]
                  _ = (t * ρ i) * (t * ρ j) := by group }
        have hinj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro (i | i) hx
          · rw [MonoidHom.mem_ker] at hx
            have hi : i = 0 := hρ_inj (by simpa [f, ρ] using hx)
            subst hi; rfl
          · rw [MonoidHom.mem_ker] at hx
            have : t = (ρ i)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [f] using hx)
            exact absurd (this ▸ P.1.inv_mem (eP _).2) htnotP
        have hbij : Function.Bijective f := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨hinj, by rw [DihedralGroup.card, hGf]⟩
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · -- Case 2: P elementary abelian of order p^2
      have hexp : ∀ x : P.1, x ^ p = 1 := by
        intro x
        have hdvd : orderOf x ∣ p ^ 2 := hcardP ▸ orderOf_dvd_natCard x
        rw [Nat.dvd_prime_pow hp.out] at hdvd
        obtain ⟨i, hi, ho⟩ := hdvd
        interval_cases i
        · have hx1 : x = 1 := orderOf_eq_one_iff.mp (by simpa using ho)
          simp [hx1]
        · rw [pow_one] at ho
          have hxpow := pow_orderOf_eq_one x
          rwa [ho] at hxpow
        · exact absurd (isCyclic_of_orderOf_eq_card x (ho.trans hcardP.symm)) hcyc
      letI : CommGroup P.1 := { (inferInstance : Group P.1) with mul_comm := hPcomm }
      let conjT : P.1 →* P.1 :=
        { toFun := fun x => ⟨t * x.1 * t⁻¹, hPN.conj_mem x.1 x.2 t⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
      have hT_inv (x : P.1) : conjT (conjT x) = x := by
        apply Subtype.ext
        change t * (t * x.1 * t⁻¹) * t⁻¹ = x.1
        rw [htinv]
        calc t * (t * x.1 * t) * t = (t * t) * x.1 * (t * t) := by group
          _ = x.1 := by rw [ht2, one_mul, mul_one]
      let half : ℕ := (p + 1) / 2
      have h2half : 2 * half = p + 1 := by obtain ⟨k, hk⟩ := hpodd; dsimp [half]; omega
      have hpow2h (x : P.1) : (x ^ 2) ^ half = x := by
        rw [← pow_mul, h2half, pow_succ, hexp x, one_mul]
      let Vp : Subgroup P.1 :=
        { carrier := {x : P.1 | conjT x = x}
          mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
          one_mem' := map_one conjT
          inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_inv] at *; rw [ha] }
      let Vm : Subgroup P.1 :=
        { carrier := {x : P.1 | conjT x = x⁻¹}
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_setOf_eq, map_mul] at *
            rw [ha, hb, mul_inv]
          one_mem' := by simp
          inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_inv] at *; rw [ha] }
      let splitMap : Vp × Vm →* P.1 :=
        { toFun := fun z => z.1.1 * z.2.1
          map_one' := by simp
          map_mul' := fun x y => by dsimp; ac_rfl }
      have hsplit_bij : Function.Bijective splitMap := by
        constructor
        · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
          rw [MonoidHom.mem_ker] at h
          change a * b = 1 at h
          have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
          have hTa : conjT a = a := ha
          have hTa' : conjT a = a⁻¹ := by
            have := congrArg Inv.inv (show conjT b = b⁻¹ from hb)
            simpa [hba, map_inv] using this
          have ha2 : a ^ 2 = 1 := by
            rw [sq]
            calc a * a = a * conjT a := by rw [hTa]
              _ = a * a⁻¹ := by rw [hTa']
              _ = 1 := mul_inv_cancel a
          have ha1 : a = 1 := by rw [← hpow2h a, ha2, one_pow]
          have hb1 : b = 1 := by rw [hba, ha1, inv_one]
          exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)
        · intro x
          let xp : P.1 := (x * conjT x) ^ half
          let xm : P.1 := (x * (conjT x)⁻¹) ^ half
          have hxp : xp ∈ Vp := by
            show conjT xp = xp
            simp only [xp, map_pow, map_mul, hT_inv, mul_comm x (conjT x)]
          have hxm : xm ∈ Vm := by
            show conjT xm = xm⁻¹
            simp only [xm, map_pow, map_mul, map_inv, hT_inv, ← inv_pow]
            congr 1
            rw [mul_inv, inv_inv, mul_comm]
          refine ⟨(⟨xp, hxp⟩, ⟨xm, hxm⟩), ?_⟩
          change xp * xm = x
          dsimp only [xp, xm]
          rw [← mul_pow, show (x * conjT x) * (x * (conjT x)⁻¹) = x ^ 2 by
            rw [sq]; rw [mul_mul_mul_comm, mul_inv_cancel, mul_one], hpow2h]
      have hcard_mul : Nat.card Vp * Nat.card Vm = p ^ 2 := by
        rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective splitMap hsplit_bij), hcardP]
      have hvp_dvd : Nat.card Vp ∣ p ^ 2 := ⟨Nat.card Vm, hcard_mul.symm⟩
      rw [Nat.dvd_prime_pow hp.out] at hvp_dvd
      obtain ⟨i, hi, hvp_card⟩ := hvp_dvd
      interval_cases i
      · -- |Vp| = 1, |Vm| = p^2 => conjT = inv on all of P.1 => M4
        refine ⟨4, ?_⟩
        have hvm_card : Nat.card Vm = p ^ 2 := by
          rw [hvp_card, pow_zero, one_mul] at hcard_mul; exact hcard_mul
        have hvm_top : Vm = ⊤ := Subgroup.eq_top_of_card_eq _ (hvm_card.trans hcardP.symm)
        obtain ⟨eP⟩ := elem_abelian_sq hcardP hexp
        let ρ : ZMod p × ZMod p → G := fun v => (eP (Multiplicative.ofAdd v) : G)
        have hρ_conj (v : ZMod p × ZMod p) : t * ρ v * t⁻¹ = ρ (-v) := by
          have hm : eP (Multiplicative.ofAdd v) ∈ Vm := hvm_top ▸ Subgroup.mem_top _
          have hc : conjT (eP (Multiplicative.ofAdd v)) = (eP (Multiplicative.ofAdd v))⁻¹ := hm
          have hval := congrArg Subtype.val hc
          change t * ρ v * t⁻¹ = ((eP (Multiplicative.ofAdd v))⁻¹ : P.1).1 at hval
          rw [hval, ← map_inv]; rfl
        let f : M4 →* G :=
          { toFun := fun x => ρ (Multiplicative.toAdd x.left) * t ^ (Multiplicative.toAdd x.right).val
            map_one' := by simp [ρ]
            map_mul' := fun x y => by
              rcases x with ⟨xl, xr⟩
              rcases y with ⟨yl, yr⟩
              change ρ (Multiplicative.toAdd (xl * negAut2 p xr yl)) *
                  t ^ (Multiplicative.toAdd (xr * yr)).val =
                (ρ (Multiplicative.toAdd xl) * t ^ (Multiplicative.toAdd xr).val) *
                (ρ (Multiplicative.toAdd yl) * t ^ (Multiplicative.toAdd yr).val)
              have htpow : ∀ a b : ZMod 2, t ^ (a + b).val = t ^ a.val * t ^ b.val := by
                intro a b; rcases zmod2_or a with rfl | rfl <;> rcases zmod2_or b with rfl | rfl <;> simp [ht2, zmod2_11, ZMod.val_zero, ZMod.val_one]
              have hρa : ∀ u v, ρ (u + v) = ρ u * ρ v := fun u v => by
                simp [ρ, ofAdd_add, map_mul]
              rw [toAdd_mul xr yr, htpow]
              have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := zmod2_or
              rcases hbit (Multiplicative.toAdd xr) with hr | hr
              · simp only [negAut2, MonoidHom.coe_mk, OneHom.coe_mk, hr, ↓reduceIte,
                  MulAut.one_apply, toAdd_mul, hρa, ZMod.val_zero, pow_zero, mul_one, one_mul]
                group
              · simp only [negAut2, MonoidHom.coe_mk, OneHom.coe_mk, hr,
                  zmod2_1_ne_0, ↓reduceIte, MulEquiv.coe_mk, Equiv.coe_fn_mk,
                  toAdd_mul, toAdd_ofAdd, hρa, ZMod.val_one, pow_one]
                have hc : ρ (-Multiplicative.toAdd yl) * t = t * ρ (Multiplicative.toAdd yl) := by
                  rw [← hρ_conj, htinv]
                  calc t * ρ (Multiplicative.toAdd yl) * t * t
                      = t * ρ (Multiplicative.toAdd yl) * (t * t) := by group
                    _ = t * ρ (Multiplicative.toAdd yl) := by rw [ht2, mul_one]
                calc ρ (Multiplicative.toAdd xl) * ρ (-Multiplicative.toAdd yl) *
                        (t * t ^ (Multiplicative.toAdd yr).val)
                    = ρ (Multiplicative.toAdd xl) * (ρ (-Multiplicative.toAdd yl) * t) *
                        t ^ (Multiplicative.toAdd yr).val := by group
                  _ = ρ (Multiplicative.toAdd xl) * (t * ρ (Multiplicative.toAdd yl)) *
                        t ^ (Multiplicative.toAdd yr).val := by rw [hc]
                  _ = (ρ (Multiplicative.toAdd xl) * t) *
                        (ρ (Multiplicative.toAdd yl) * t ^ (Multiplicative.toAdd yr).val) := by group }
        have hinj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro ⟨xl, xr⟩ hx
          rw [MonoidHom.mem_ker] at hx
          change ρ (Multiplicative.toAdd xl) * t ^ (Multiplicative.toAdd xr).val = 1 at hx
          have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := zmod2_or
          rcases hbit (Multiplicative.toAdd xr) with hr | hr
          · simp only [hr, ZMod.val_zero, pow_zero, mul_one] at hx
            have hxl : xl = 1 := eP.injective (Subtype.ext (by simpa [ρ] using hx))
            have hxr : xr = 1 := Multiplicative.toAdd.injective hr
            apply SemidirectProduct.ext <;> simp [hxl, hxr]
          · simp only [hr, ZMod.val_one, pow_one] at hx
            have : t = (ρ (Multiplicative.toAdd xl))⁻¹ := eq_inv_of_mul_eq_one_right hx
            exact absurd (this ▸ P.1.inv_mem (eP _).2) htnotP
        let : Fintype M4 := Fintype.ofFinite M4
        have hbij : Function.Bijective f := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨hinj, ?_⟩
          rw [← Nat.card_eq_fintype_card, hGf, Nat.card_congr semiEquivProd,
              Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod,
              Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← sq, mul_comm]
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      · -- |Vp| = p, |Vm| = p => M3 = C_p × D_p
        refine ⟨3, ?_⟩
        rw [pow_one] at hvp_card
        have hvm_card : Nat.card Vm = p := by
          rw [hvp_card, sq] at hcard_mul
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos hcard_mul
        have ep : Multiplicative (ZMod p) ≃* Vp :=
          (show Multiplicative (ZMod p) ≃* Multiplicative (ZMod (Nat.card Vp)) by
            rw [hvp_card]).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hvp_card))
        have em : Multiplicative (ZMod p) ≃* Vm :=
          (show Multiplicative (ZMod p) ≃* Multiplicative (ZMod (Nat.card Vm)) by
            rw [hvm_card]).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hvm_card))
        let α : ZMod p → G := fun i => ((ep (Multiplicative.ofAdd i)).1 : G)
        let β : ZMod p → G := fun j => ((em (Multiplicative.ofAdd j)).1 : G)
        have hα_add (i j : ZMod p) : α (i + j) = α i * α j := by simp [α, ofAdd_add, map_mul]
        have hβ_add (i j : ZMod p) : β (i + j) = β i * β j := by simp [β, ofAdd_add, map_mul]
        have hαβ (i j : ZMod p) : α i * β j = β j * α i :=
          congrArg Subtype.val (hPcomm (ep (Multiplicative.ofAdd i)).1 (em (Multiplicative.ofAdd j)).1)
        have hαt (i : ZMod p) : α i * t = t * α i := by
          have hc : conjT (ep (Multiplicative.ofAdd i)).1 = (ep (Multiplicative.ofAdd i)).1 :=
            (ep (Multiplicative.ofAdd i)).2
          have hv : t * α i * t⁻¹ = α i := congrArg Subtype.val hc
          rw [htinv] at hv
          calc α i * t = (t * α i * t) * t := by rw [hv]
            _ = t * α i * (t * t) := by group
            _ = t * α i := by rw [ht2, mul_one]
        have hβt (j : ZMod p) : β j * t = t * β (-j) := by
          have hc : conjT (em (Multiplicative.ofAdd j)).1 = ((em (Multiplicative.ofAdd j)).1)⁻¹ :=
            (em (Multiplicative.ofAdd j)).2
          have hv : t * β j * t⁻¹ = β (-j) := by
            have := congrArg Subtype.val hc
            change t * β j * t⁻¹ = (((em (Multiplicative.ofAdd j)).1)⁻¹ : P.1).1 at this
            rw [this, show ((em (Multiplicative.ofAdd j)).1)⁻¹ = (em (Multiplicative.ofAdd (-j))).1 by
              rw [show Multiplicative.ofAdd (-j) = (Multiplicative.ofAdd j)⁻¹ from rfl, map_inv]; rfl]
          rw [htinv] at hv
          calc β j * t = (t * t) * (β j * t) := by rw [ht2, one_mul]
            _ = t * (t * β j * t) := by group
            _ = t * β (-j) := by rw [hv]
        let fD : DihedralGroup p →* G :=
          { toFun := fun d => match d with
              | DihedralGroup.r j => β j
              | DihedralGroup.sr j => t * β j
            map_one' := by change β 0 = 1; simp [β]
            map_mul' := fun x y => by
              rcases x with i | i <;> rcases y with j | j
              · change β (i + j) = β i * β j; exact hβ_add i j
              · change t * β (j - i) = β i * (t * β j)
                rw [← mul_assoc, hβt i, mul_assoc, ← hβ_add (-i) j, neg_add_eq_sub]
              · change t * β (i + j) = (t * β i) * β j
                rw [mul_assoc, ← hβ_add i j]
              · change β (j - i) = (t * β i) * (t * β j)
                calc β (j - i) = β (-i) * β j := by rw [← hβ_add, neg_add_eq_sub]
                  _ = (t * t) * (β (-i) * β j) := by rw [ht2, one_mul]
                  _ = t * (t * β (-i)) * β j := by group
                  _ = t * (β i * t) * β j := by rw [← hβt i]
                  _ = (t * β i) * (t * β j) := by group }
        let f : M3 →* G :=
          { toFun := fun x => α (Multiplicative.toAdd x.1) * fD x.2
            map_one' := by simp [α]
            map_mul' := fun x y => by
              change α (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1) * fD (x.2 * y.2) =
                (α (Multiplicative.toAdd x.1) * fD x.2) * (α (Multiplicative.toAdd y.1) * fD y.2)
              rw [hα_add, map_mul]
              have hcomm : fD x.2 * α (Multiplicative.toAdd y.1) =
                  α (Multiplicative.toAdd y.1) * fD x.2 := by
                rcases x.2 with j | j <;> dsimp [fD]
                · exact (hαβ _ _).symm
                · calc t * β j * α (Multiplicative.toAdd y.1)
                      = t * (β j * α (Multiplicative.toAdd y.1)) := by group
                    _ = t * (α (Multiplicative.toAdd y.1) * β j) := by rw [← hαβ]
                    _ = (t * α (Multiplicative.toAdd y.1)) * β j := by group
                    _ = (α (Multiplicative.toAdd y.1) * t) * β j := by rw [← hαt]
                    _ = α (Multiplicative.toAdd y.1) * (t * β j) := by group
              calc α (Multiplicative.toAdd x.1) * α (Multiplicative.toAdd y.1) * (fD x.2 * fD y.2)
                  = α (Multiplicative.toAdd x.1) * (α (Multiplicative.toAdd y.1) * fD x.2) * fD y.2 := by group
                _ = α (Multiplicative.toAdd x.1) * (fD x.2 * α (Multiplicative.toAdd y.1)) * fD y.2 := by rw [← hcomm]
                _ = (α (Multiplicative.toAdd x.1) * fD x.2) * (α (Multiplicative.toAdd y.1) * fD y.2) := by group }
        have hinj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro ⟨i, d⟩ hx
          rw [MonoidHom.mem_ker] at hx
          rcases d with j | j
          · change α (Multiplicative.toAdd i) * β j = 1 at hx
            have hP1 : splitMap (ep i, em (Multiplicative.ofAdd j)) = 1 := Subtype.ext hx
            have heq := hsplit_bij.1 (hP1.trans (map_one splitMap).symm)
            have hi1 : i = 1 := ep.injective ((congrArg Prod.fst heq).trans (map_one ep).symm)
            have hj1 : j = 0 := Multiplicative.ofAdd.injective
              (em.injective ((congrArg Prod.snd heq).trans (map_one em).symm))
            subst hj1; exact Prod.ext hi1 rfl
          · change α (Multiplicative.toAdd i) * (t * β j) = 1 at hx
            have htmem : t ∈ P.1 := by
              have : t = (α (Multiplicative.toAdd i))⁻¹ * (β j)⁻¹ := by
                calc t = (α (Multiplicative.toAdd i))⁻¹ * (α (Multiplicative.toAdd i) * (t * β j)) * (β j)⁻¹ := by group
                  _ = (α (Multiplicative.toAdd i))⁻¹ * 1 * (β j)⁻¹ := by rw [hx]
                  _ = (α (Multiplicative.toAdd i))⁻¹ * (β j)⁻¹ := by simp
              rw [this]
              exact P.1.mul_mem (P.1.inv_mem (ep _).1.2) (P.1.inv_mem (em _).1.2)
            exact absurd htmem htnotP
        have hbij : Function.Bijective f := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨hinj, ?_⟩
          simp only [M3, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
            DihedralGroup.card, hGf]
          ring
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      · -- |Vp| = p^2 => conjT = id on all of P.1 => M2 = C_p^2 × C_2
        refine ⟨2, ?_⟩
        have hvp_top : Vp = ⊤ := Subgroup.eq_top_of_card_eq _ (hvp_card.trans hcardP.symm)
        obtain ⟨eP⟩ := elem_abelian_sq hcardP hexp
        let ρ : ZMod p × ZMod p → G := fun v => (eP (Multiplicative.ofAdd v) : G)
        have hcomm (v : ZMod p × ZMod p) : ρ v * t = t * ρ v := by
          have hm : eP (Multiplicative.ofAdd v) ∈ Vp := hvp_top ▸ Subgroup.mem_top _
          have hc : conjT (eP (Multiplicative.ofAdd v)) = eP (Multiplicative.ofAdd v) := hm
          have hv : t * ρ v * t⁻¹ = ρ v := congrArg Subtype.val hc
          rw [htinv] at hv
          calc ρ v * t = (t * ρ v * t) * t := by rw [hv]
            _ = t * ρ v * (t * t) := by group
            _ = t * ρ v := by rw [ht2, mul_one]
        let f : M2 →* G :=
          { toFun := fun x => ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val
            map_one' := by simp [ρ]
            map_mul' := fun x y => by
              have hρa : ∀ u v, ρ (u + v) = ρ u * ρ v := fun u v => by
                simp [ρ, ofAdd_add, map_mul]
              have htpow : ∀ a b : ZMod 2, t ^ (a + b).val = t ^ a.val * t ^ b.val := by
                intro a b; rcases zmod2_or a with rfl | rfl <;> rcases zmod2_or b with rfl | rfl <;> simp [ht2, zmod2_11, ZMod.val_zero, ZMod.val_one]
              change ρ (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1) *
                  t ^ (Multiplicative.toAdd x.2 + Multiplicative.toAdd y.2).val =
                (ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val) *
                (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd y.2).val)
              rw [hρa, htpow]
              have hc : t ^ (Multiplicative.toAdd x.2).val * ρ (Multiplicative.toAdd y.1) =
                  ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd x.2).val := by
                have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := zmod2_or
                rcases hbit (Multiplicative.toAdd x.2) with h | h <;>
                  simp [h, ZMod.val_zero, ZMod.val_one, (hcomm _).symm]
              calc ρ (Multiplicative.toAdd x.1) * ρ (Multiplicative.toAdd y.1) *
                      (t ^ (Multiplicative.toAdd x.2).val * t ^ (Multiplicative.toAdd y.2).val)
                  = ρ (Multiplicative.toAdd x.1) *
                      (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd x.2).val) *
                      t ^ (Multiplicative.toAdd y.2).val := by group
                _ = ρ (Multiplicative.toAdd x.1) *
                      (t ^ (Multiplicative.toAdd x.2).val * ρ (Multiplicative.toAdd y.1)) *
                      t ^ (Multiplicative.toAdd y.2).val := by rw [← hc]
                _ = (ρ (Multiplicative.toAdd x.1) * t ^ (Multiplicative.toAdd x.2).val) *
                      (ρ (Multiplicative.toAdd y.1) * t ^ (Multiplicative.toAdd y.2).val) := by group }
        have hinj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          rintro ⟨x1, x2⟩ hx
          rw [MonoidHom.mem_ker] at hx
          change ρ (Multiplicative.toAdd x1) * t ^ (Multiplicative.toAdd x2).val = 1 at hx
          have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := zmod2_or
          rcases hbit (Multiplicative.toAdd x2) with h2 | h2
          · simp only [h2, ZMod.val_zero, pow_zero, mul_one] at hx
            have h1 : x1 = 1 := eP.injective (Subtype.ext (by simpa [ρ] using hx))
            exact Prod.ext h1 (Multiplicative.toAdd.injective h2)
          · simp only [h2, ZMod.val_one, pow_one] at hx
            have : t = (ρ (Multiplicative.toAdd x1))⁻¹ := eq_inv_of_mul_eq_one_right hx
            exact absurd (this ▸ P.1.inv_mem (eP _).2) htnotP
        have hbij : Function.Bijective f := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨hinj, ?_⟩
          simp only [M2, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, hGf]
          ring
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  simpa using hle

end Erdos1160TwoPrimeSq

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p m hm hp hpo _ _
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ g (2 ^ (m - 1)) :=
    (show 5 ≤ g (2 ^ 4) from Erdos1160TwoPrimeSq.five_le_g_16).trans
      (Erdos1160TwoPrimeSq.g_two_pow_mono (by omega))
  exact (Erdos1160TwoPrimeSq.g_two_mul_prime_sq_le_five hpo).trans h5
