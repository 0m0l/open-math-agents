import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
Proves `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H3`:
for all odd primes `p < r` and `m ≥ 5` with `2^(m-1) < 2 * (p * r) < 2^m`,
`g (2 * (p * r)) ≤ g (2^(m-1))`.

Proof:
1. Lower bound `6 ≤ g 16 ≤ g (2^(m-1))`: six explicit groups of order 16
   (`C_16`, `C_8 × C_2`, `C_4 × C_4`, `C_4 × C_2^2`, `C_2^4`, `D_8`) separated by
   `(isAbelian, #{x | x^2 = 1}, #{x | x^4 = 1})`, lifted by Lovász monotonicity.
2. Upper bound `g (2 * (p * r)) ≤ 6` for odd primes `p < r`:
   - Left multiplication composed with `Equiv.Perm.sign` sends any involution `t`
     (a product of `p * r` odd disjoint 2-cycles) to `-1`, giving a normal subgroup
     `H ◁ G` of order `p * r` (`t ∉ H`).
   - Inside `H`, since `p < r`, the Sylow `r`-subgroup `R` is unique (`R ◁ G`).
     Let `x` generate `R` and `y` generate a Sylow `p`-subgroup `P ≤ H`, with
     `y * x * y⁻¹ = x ^ k` (`k ^ p = 1` in `(ZMod r)ˣ`).
   - If `k = 1`, `H` is abelian, `P ◁ G` too, and `t`-conjugation acts by
     `(a, b) ∈ {±1} × {±1}` (`4` isomorphism classes).
   - If `k ≠ 1`, fixing one primitive `p`-th root `k₀` in `(ZMod r)ˣ`, `t * x * t⁻¹ = x ^ a`
     (`a ∈ {±1}`), `t * y * t⁻¹ = x ^ b * y ^ c` forces `c = 1` (`k^c = k`). Conjugating `y`
     by a suitable `x ^ u` eliminates `b` (`b = 0` when `a = 1`, `u = (b/2)/(1-k)` when
     `a = -1`), and raising `y'` to `d⁻¹ mod p` aligns `k` with `k₀` while preserving
     `t * y'' * t⁻¹ = y''` (`2` isomorphism classes).
   Total: `4 + 2 = 6 ≤ g 16 ≤ g (2^(m-1))`.
-/

open CategoryTheory Erdos1160

namespace Erdos1160TwoPrimeProd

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

private def inv6 (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Bool × ℕ × ℕ :=
  (decide (∀ x y : G, x * y = y * x),
   (Finset.univ.filter (fun x : G => x * x = 1)).card,
   (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card)

private lemma inv6_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃* H) :
    inv6 G = inv6 H := by
  have hab : (∀ x y : G, x * y = y * x) ↔ (∀ x y : H, x * y = y * x) :=
    ⟨fun h x y => by simpa [map_mul] using congrArg e (h (e.symm x) (e.symm y)),
     fun h x y => e.injective (by simpa [map_mul] using h (e x) (e y))⟩
  have h2 : (Finset.univ.filter (fun x : G => x * x = 1)).card =
      (Finset.univ.filter (fun x : H => x * x = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_mul, hx, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_mul, hy], e.apply_symm_apply y⟩
  have h4 : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card =
      (Finset.univ.filter (fun x : H => x ^ 4 = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_pow, hy], e.apply_symm_apply y⟩
  simp only [inv6, h2, h4, Prod.mk.injEq, and_true]
  exact decide_eq_decide.mpr hab

private lemma six_le_g_16 : 6 ≤ g 16 := by
  let G0 := Multiplicative (ZMod 16)
  let G1 := Multiplicative (ZMod 8 × ZMod 2)
  let G2 := Multiplicative (ZMod 4 × ZMod 4)
  let G3 := Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)
  let G4 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  let G5 := DihedralGroup 8
  let fam : Fin 6 → FiniteGrp.{0}
    | 0 => FiniteGrp.of G0
    | 1 => FiniteGrp.of G1
    | 2 => FiniteGrp.of G2
    | 3 => FiniteGrp.of G3
    | 4 => FiniteGrp.of G4
    | 5 => FiniteGrp.of G5
  let iv : Fin 6 → Bool × ℕ × ℕ
    | 0 => inv6 G0
    | 1 => inv6 G1
    | 2 => inv6 G2
    | 3 => inv6 G3
    | 4 => inv6 G4
    | 5 => inv6 G5
  have hord : ∀ i : Fin 6, Nat.card (fam i) = 16 := by
    intro i; fin_cases i
    · change Nat.card G0 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G1 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G2 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G3 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G4 = 16; rw [Nat.card_eq_fintype_card]; decide
    · change Nat.card G5 = 16; rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hvals : ∀ i j : Fin 6, iv i = iv j → i = j := by decide
  have hinj : Function.Injective (fun i : Fin 6 =>
      (⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (fam i), fam i, hord i, rfl⟩ : Classes 16)) := by
    intro i j hij
    obtain ⟨iso⟩ := Quotient.exact (congrArg Subtype.val hij)
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    apply hvals; fin_cases i <;> fin_cases j <;> exact inv6_eq_of_mulEquiv e
  let : Finite (Classes 16) := (classes_finite 16).to_subtype
  calc (6 : ℕ) = Nat.card (Fin 6) := by simp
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

/-- Any fixed-point-free involution on a finite type of size `2 * m` (`m` odd) has sign `-1`. -/
private lemma sign_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : σ * σ = 1) (hfpf : ∀ x, σ x ≠ x)
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hodd : Odd m) :
    Equiv.Perm.sign σ = -1 := by
  have hcyc : ∀ c ∈ σ.cycleType, c = 2 := by
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hdvd : c ∣ orderOf σ := Equiv.Perm.dvd_of_mem_cycleType hc
    have ho : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hinv)
    have : c ≤ 2 := Nat.le_of_dvd (by decide) (hdvd.trans ho)
    omega
  have hsupp : σ.support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, hfpf x]
  have hsum : σ.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Multiset.eq_replicate_card.mpr hcyc
  have hcnt : σ.cycleType.card = m := by
    have h := hsum; rw [hrep, Multiset.sum_replicate, smul_eq_mul] at h; omega
  rw [Equiv.Perm.sign_of_cycleType, hsum, hcnt]
  have hodd_exp : Odd (2 * m + m) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨3 * k + 1, by ring⟩
  exact hodd_exp.neg_one_pow

/-- Every finite group of order `2 * m` (`m` odd) has a normal subgroup of order `m`
and an involution outside it. -/
private lemma exists_index_two_subgroup {G : Type*} [Group G] [Finite G]
    {m : ℕ} (hG : Nat.card G = 2 * m) (hodd : Odd m) :
    ∃ (H : Subgroup G) (t : G), H.Normal ∧ Nat.card H = m ∧ t * t = 1 ∧ t ∉ H := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hGf : Fintype.card G = 2 * m := by rw [← Nat.card_eq_fintype_card, hG]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 m)
  have ht2 : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
  have htne : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
  let sgnHom : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hst : sgnHom t = -1 := by
    change Equiv.Perm.sign (MulAction.toPerm t) = -1
    apply sign_fpf_involution _ _ _ hGf hodd
    · ext x; change t * (t * x) = x; rw [← mul_assoc, ht2, one_mul]
    · intro x h; change t * x = x at h; exact htne (mul_right_cancel (h.trans (one_mul x).symm))
  have hsurj : Function.Surjective sgnHom := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one sgnHom⟩
    · exact ⟨t, hst⟩
  let H := sgnHom.ker
  have hidx : H.index = 2 := by
    rw [Subgroup.index_eq_card]
    have e := QuotientGroup.quotientKerEquivOfSurjective sgnHom hsurj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  have hHcard : Nat.card H = m := by
    have hm := Subgroup.index_mul_card H
    rw [hidx, hG] at hm; omega
  refine ⟨H, t, sgnHom.normal_ker, hHcard, ht2, ?_⟩
  intro hmem; rw [MonoidHom.mem_ker, hst] at hmem; revert hmem; decide

/-- Unified model group `M(r, p, k, a, b)` on `ZMod r × ZMod p × ZMod 2` with presentation:
`x^r = 1`, `y^p = 1`, `t^2 = 1`, `y x y⁻¹ = x^k`, `t x t⁻¹ = x^a`, `t y t⁻¹ = y^b`,
assuming `k^p = 1`, `a^2 = 1`, `b^2 = 1`, and `k^(b.val) = k` (which holds whenever
`k = 1` or `b = 1`). -/
private structure Model2PR (r p : ℕ) (k a : ZMod r) (b : ZMod p) where
  xr : ZMod r
  yp : ZMod p
  t2 : ZMod 2

private lemma Model2PR.ext {r p : ℕ} {k a : ZMod r} {b : ZMod p}
    {u v : Model2PR r p k a b} (h1 : u.xr = v.xr) (h2 : u.yp = v.yp) (h3 : u.t2 = v.t2) :
    u = v := by cases u; cases v; cases h1; cases h2; cases h3; rfl

private def zpowR {r p : ℕ} [NeZero p] (k : ZMod r) (y : ZMod p) : ZMod r := k ^ y.val
private def sgnR {r : ℕ} (a : ZMod r) (t : ZMod 2) : ZMod r := if t = 0 then 1 else a
private def sgnP {p : ℕ} (b : ZMod p) (t : ZMod 2) : ZMod p := if t = 0 then 1 else b

private lemma zpowR_add {r p : ℕ} [NeZero p] {k : ZMod r} (hkp : k ^ p = 1) (y1 y2 : ZMod p) :
    zpowR k (y1 + y2) = zpowR k y1 * zpowR k y2 := by
  simp only [zpowR, ← pow_add, ZMod.val_add]
  have h := (pow_mul k p ((y1.val + y2.val) / p)).symm
  calc k ^ ((y1.val + y2.val) % p)
      = k ^ ((y1.val + y2.val) % p) * (k ^ p) ^ ((y1.val + y2.val) / p) := by
          rw [hkp, one_pow, mul_one]
    _ = k ^ ((y1.val + y2.val) % p + p * ((y1.val + y2.val) / p)) := by
          rw [← pow_mul, ← pow_add]
    _ = k ^ (y1.val + y2.val) := by rw [Nat.mod_add_div]

private lemma zpowR_zero {r p : ℕ} [NeZero p] (k : ZMod r) : zpowR k (0 : ZMod p) = 1 := by
  simp [zpowR]

private lemma zmod2_or (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_11 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide

private lemma conj_pow_eq {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih]; group

private lemma sgnR_add {r : ℕ} {a : ZMod r} (ha : a * a = 1) (t1 t2 : ZMod 2) :
    sgnR a (t1 + t2) = sgnR a t1 * sgnR a t2 := by
  rcases zmod2_or t1 with rfl | rfl <;> rcases zmod2_or t2 with rfl | rfl <;>
    simp [sgnR, ha, zmod2_11, zmod2_1_ne_0]

private lemma sgnP_add {p : ℕ} {b : ZMod p} (hb : b * b = 1) (t1 t2 : ZMod 2) :
    sgnP b (t1 + t2) = sgnP b t1 * sgnP b t2 := by
  rcases zmod2_or t1 with rfl | rfl <;> rcases zmod2_or t2 with rfl | rfl <;>
    simp [sgnP, hb, zmod2_11, zmod2_1_ne_0]

private lemma zpowR_sgnP {r p : ℕ} [NeZero p] {k : ZMod r} {b : ZMod p}
    (hkp : k ^ p = 1) (hkb : k = 1 ∨ b = 1) (t : ZMod 2) (y : ZMod p) :
    zpowR k (sgnP b t * y) = zpowR k y := by
  rcases hkb with rfl | rfl
  · simp [zpowR]
  · rcases zmod2_or t with rfl | rfl <;> simp [sgnP]

private def mkModelGroup (r p : ℕ) [NeZero p] (k a : ZMod r) (b : ZMod p)
    (hkp : k ^ p = 1) (ha : a * a = 1) (hb : b * b = 1) (hkb : k = 1 ∨ b = 1) :
    Group (Model2PR r p k a b) where
  one := ⟨0, 0, 0⟩
  mul u v :=
    ⟨u.xr + zpowR k u.yp * (sgnR a u.t2 * v.xr),
     u.yp + sgnP b u.t2 * v.yp,
     u.t2 + v.t2⟩
  inv u :=
    ⟨-(sgnR a u.t2 * (zpowR k (-u.yp) * u.xr)),
     -(sgnP b u.t2 * u.yp),
     u.t2⟩
  mul_assoc u v w := by
    apply Model2PR.ext
    · change (u.xr + zpowR k u.yp * (sgnR a u.t2 * v.xr)) +
          zpowR k (u.yp + sgnP b u.t2 * v.yp) * (sgnR a (u.t2 + v.t2) * w.xr) =
        u.xr + zpowR k u.yp * (sgnR a u.t2 * (v.xr + zpowR k v.yp * (sgnR a v.t2 * w.xr)))
      rw [zpowR_add hkp, zpowR_sgnP hkp hkb, sgnR_add ha]; ring
    · change (u.yp + sgnP b u.t2 * v.yp) + sgnP b (u.t2 + v.t2) * w.yp =
        u.yp + sgnP b u.t2 * (v.yp + sgnP b v.t2 * w.yp)
      rw [sgnP_add hb]; ring
    · exact add_assoc u.t2 v.t2 w.t2
  one_mul u := by
    apply Model2PR.ext
    · change 0 + zpowR k (0 : ZMod p) * (sgnR a 0 * u.xr) = u.xr
      simp [zpowR_zero, sgnR]
    · change 0 + sgnP b 0 * u.yp = u.yp; simp [sgnP]
    · exact zero_add u.t2
  mul_one u := by
    apply Model2PR.ext
    · change u.xr + zpowR k u.yp * (sgnR a u.t2 * 0) = u.xr; simp
    · change u.yp + sgnP b u.t2 * 0 = u.yp; simp
    · exact add_zero u.t2
  inv_mul_cancel u := by
    apply Model2PR.ext
    · change -(sgnR a u.t2 * (zpowR k (-u.yp) * u.xr)) +
          zpowR k (-(sgnP b u.t2 * u.yp)) * (sgnR a u.t2 * u.xr) = 0
      rw [show -(sgnP b u.t2 * u.yp) = sgnP b u.t2 * (-u.yp) by ring,
          zpowR_sgnP hkp hkb]; ring
    · change -(sgnP b u.t2 * u.yp) + sgnP b u.t2 * u.yp = 0; ring
    · change u.t2 + u.t2 = 0
      rcases zmod2_or u.t2 with h | h <;> rw [h] <;> decide

private def modelEquiv {r p : ℕ} {k a : ZMod r} {b : ZMod p} :
    Model2PR r p k a b ≃ ZMod r × ZMod p × ZMod 2 where
  toFun u := (u.xr, u.yp, u.t2)
  invFun z := ⟨z.1, z.2.1, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma iso_model_of_gens {G : Type*} [Group G] [Finite G]
    {r p : ℕ} [NeZero r] [NeZero p]
    (hG : Nat.card G = 2 * (p * r))
    (x y t : G) (hxr : x ^ r = 1) (hyp : y ^ p = 1) (ht2 : t * t = 1)
    (k a : ZMod r) (b : ZMod p)
    (hkp : k ^ p = 1) (ha : a * a = 1) (hb : b * b = 1) (hkb : k = 1 ∨ b = 1)
    (hyx : ∀ i : ZMod r, y * x ^ i.val = x ^ (k * i).val * y)
    (htx : ∀ i : ZMod r, t * x ^ i.val = x ^ (a * i).val * t)
    (hty : ∀ j : ZMod p, t * y ^ j.val = y ^ (b * j).val * t)
    (huniq : ∀ (i : ZMod r) (j : ZMod p) (s : ZMod 2),
      x ^ i.val * y ^ j.val * t ^ s.val = 1 → i = 0 ∧ j = 0 ∧ s = 0) :
    letI := mkModelGroup r p k a b hkp ha hb hkb
    Nonempty (G ≃* Model2PR r p k a b) := by
  letI : Group (Model2PR r p k a b) := mkModelGroup r p k a b hkp ha hb hkb
  have hx_add (i1 i2 : ZMod r) : x ^ (i1 + i2).val = x ^ i1.val * x ^ i2.val := by
    rw [← pow_add, ZMod.val_add]
    calc x ^ ((i1.val + i2.val) % r)
        = x ^ ((i1.val + i2.val) % r) * (x ^ r) ^ ((i1.val + i2.val) / r) := by
            rw [hxr, one_pow, mul_one]
      _ = x ^ ((i1.val + i2.val) % r + r * ((i1.val + i2.val) / r)) := by
            rw [← pow_mul, ← pow_add]
      _ = x ^ (i1.val + i2.val) := by rw [Nat.mod_add_div]
  have hy_add (j1 j2 : ZMod p) : y ^ (j1 + j2).val = y ^ j1.val * y ^ j2.val := by
    rw [← pow_add, ZMod.val_add]
    calc y ^ ((j1.val + j2.val) % p)
        = y ^ ((j1.val + j2.val) % p) * (y ^ p) ^ ((j1.val + j2.val) / p) := by
            rw [hyp, one_pow, mul_one]
      _ = y ^ ((j1.val + j2.val) % p + p * ((j1.val + j2.val) / p)) := by
            rw [← pow_mul, ← pow_add]
      _ = y ^ (j1.val + j2.val) := by rw [Nat.mod_add_div]
  have ht_add (s1 s2 : ZMod 2) : t ^ (s1 + s2).val = t ^ s1.val * t ^ s2.val := by
    rcases zmod2_or s1 with rfl | rfl <;> rcases zmod2_or s2 with rfl | rfl <;>
      simp [ht2, zmod2_11, ZMod.val_zero, ZMod.val_one]
  have hy_pow_x (j : ZMod p) (i : ZMod r) :
      y ^ j.val * x ^ i.val = x ^ (zpowR k j * i).val * y ^ j.val := by
    dsimp only [zpowR]
    induction j.val generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hyx i, ← mul_assoc, ih (k * i), mul_assoc, ← pow_succ,
          show k ^ n * (k * i) = k ^ (n + 1) * i by ring]
  have ht_pow_x (s : ZMod 2) (i : ZMod r) :
      t ^ s.val * x ^ i.val = x ^ (sgnR a s * i).val * t ^ s.val := by
    rcases zmod2_or s with rfl | rfl
    · simp [sgnR, ZMod.val_zero]
    · simp [sgnR, zmod2_1_ne_0, ZMod.val_one, htx i]
  have ht_pow_y (s : ZMod 2) (j : ZMod p) :
      t ^ s.val * y ^ j.val = y ^ (sgnP b s * j).val * t ^ s.val := by
    rcases zmod2_or s with rfl | rfl
    · simp [sgnP, ZMod.val_zero]
    · simp [sgnP, zmod2_1_ne_0, ZMod.val_one, hty j]
  let f : Model2PR r p k a b →* G :=
    { toFun := fun u => x ^ u.xr.val * y ^ u.yp.val * t ^ u.t2.val
      map_one' := by change x ^ (0 : ZMod r).val * y ^ (0 : ZMod p).val * t ^ (0 : ZMod 2).val = 1; simp
      map_mul' := fun u v => by
        change x ^ (u.xr + zpowR k u.yp * (sgnR a u.t2 * v.xr)).val *
            y ^ (u.yp + sgnP b u.t2 * v.yp).val * t ^ (u.t2 + v.t2).val =
          (x ^ u.xr.val * y ^ u.yp.val * t ^ u.t2.val) *
          (x ^ v.xr.val * y ^ v.yp.val * t ^ v.t2.val)
        rw [hx_add, hy_add, ht_add]
        calc (x ^ u.xr.val * x ^ (zpowR k u.yp * (sgnR a u.t2 * v.xr)).val) *
              (y ^ u.yp.val * y ^ (sgnP b u.t2 * v.yp).val) * (t ^ u.t2.val * t ^ v.t2.val)
            = x ^ u.xr.val * (x ^ (zpowR k u.yp * (sgnR a u.t2 * v.xr)).val * y ^ u.yp.val) *
              (y ^ (sgnP b u.t2 * v.yp).val * t ^ u.t2.val) * t ^ v.t2.val := by group
          _ = x ^ u.xr.val * (y ^ u.yp.val * x ^ (sgnR a u.t2 * v.xr).val) *
              (t ^ u.t2.val * y ^ v.yp.val) * t ^ v.t2.val := by rw [← hy_pow_x, ← ht_pow_y]
          _ = x ^ u.xr.val * y ^ u.yp.val * (x ^ (sgnR a u.t2 * v.xr).val * t ^ u.t2.val) *
              y ^ v.yp.val * t ^ v.t2.val := by group
          _ = x ^ u.xr.val * y ^ u.yp.val * (t ^ u.t2.val * x ^ v.xr.val) *
              y ^ v.yp.val * t ^ v.t2.val := by rw [← ht_pow_x]
          _ = _ := by group }
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨i, j, s⟩ h
    rw [MonoidHom.mem_ker] at h
    obtain ⟨rfl, rfl, rfl⟩ := huniq i j s h
    rfl
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Model2PR r p k a b) := Fintype.ofEquiv _ modelEquiv.symm
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
        Nat.card_congr modelEquiv, Nat.card_prod, Nat.card_prod,
        Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
    ring
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma zmod_prime_pth_root_pow {r p : ℕ} [hr : Fact r.Prime] [hp : Fact p.Prime]
    {k0 k : (ZMod r)ˣ} (hk0p : k0 ^ p = 1) (hk0ne : k0 ≠ 1)
    (hkp : k ^ p = 1) (hkne : k ≠ 1) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧ k ^ d = k0 := by
  -- Both k0 and k lie in the subgroup S = {u : (ZMod r)ˣ | u^p = 1}, which has order ≤ p.
  let S : Subgroup (ZMod r)ˣ :=
    { carrier := {u | u ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {u v} hu hv => by simp only [Set.mem_setOf_eq] at *; rw [mul_pow, hu, hv, one_mul]
      inv_mem' := fun {u} hu => by simp only [Set.mem_setOf_eq] at *; rw [inv_pow, hu, inv_one] }
  have hScard_le : Nat.card S ≤ p := by
    have hinj : Function.Injective (fun u : S => (u.1 : ZMod r)) :=
      fun a b h => Subtype.ext (Units.ext h)
    let roots := (Polynomial.X ^ p - 1 : Polynomial (ZMod r)).roots
    have hpoly_ne : (Polynomial.X ^ p - 1 : Polynomial (ZMod r)) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [show (1 : Polynomial (ZMod r)) = Polynomial.C 1 from rfl,
          Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      exact hp.out.ne_zero hdeg
    let : Fintype S := Fintype.ofFinite S
    have hmem : ∀ u : S, (u.1 : ZMod r) ∈ roots.toFinset := by
      intro u
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      simp [← Units.val_pow_eq_pow_val, show u.1 ^ p = 1 from u.2]
    calc Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
      _ = (Finset.univ.image (fun u : S => (u.1 : ZMod r))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ roots.toFinset.card := Finset.card_le_card (fun z hz => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz; exact hmem u)
      _ ≤ roots.card := Multiset.toFinset_card_le roots
      _ ≤ (Polynomial.X ^ p - 1 : Polynomial (ZMod r)).natDegree := Polynomial.card_roots' _
      _ = p := by
        rw [show (1 : Polynomial (ZMod r)) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_pow_sub_C]
  have hk_ord : orderOf (⟨k, hkp⟩ : S) = p := by
    rw [← Subgroup.orderOf_coe (⟨k, hkp⟩ : S)]
    exact ((hp.out.dvd_iff_eq (fun h => hkne (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one hkp)).symm
  have htop : Subgroup.zpowers (⟨k, hkp⟩ : S) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hzp : Nat.card (Subgroup.zpowers (⟨k, hkp⟩ : S)) = p := by rw [Nat.card_zpowers, hk_ord]
    have hle : p ≤ Nat.card S := hzp ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
    omega
  have hk0_mem : (⟨k0, hk0p⟩ : S) ∈ Subgroup.zpowers (⟨k, hkp⟩ : S) := htop ▸ Subgroup.mem_top _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hk0_mem
  have hpow_z : k ^ z = k0 := congrArg Subtype.val hz
  let d : ℕ := (z % (p : ℤ)).toNat
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hd_lt : d < p := by
    have := Int.emod_lt_of_pos z hppos
    have h0 := Int.emod_nonneg z hppos.ne'
    omega
  have hkd : k ^ d = k0 := by
    rw [← hpow_z]
    have hdz : (d : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hppos.ne')
    rw [← zpow_natCast, hdz]
    have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + z % (p : ℤ) := (Int.mul_ediv_add_emod z p).symm
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hkp, one_zpow, one_mul]
  have hd_pos : 0 < d := by
    by_contra! h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hkd
    exact hk0ne hkd.symm
  exact ⟨d, hd_pos, hd_lt, hkd⟩

private lemma g_two_mul_prime_prod_le_six {p r : ℕ}
    [hp : Fact p.Prime] [hr : Fact r.Prime] (hpo : Odd p) (hro : Odd r) (hpr : p < r) :
    g (2 * (p * r)) ≤ 6 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero r := ⟨hr.out.ne_zero⟩
  let hasRoot := ∃ k0 : (ZMod r)ˣ, k0 ^ p = 1 ∧ k0 ≠ 1
  let k0 : (ZMod r)ˣ := if h : hasRoot then h.choose else 1
  have hk0p : (k0 : ZMod r) ^ p = 1 := by
    dsimp only [k0]; split_ifs with h
    · rw [← Units.val_pow_eq_pow_val, h.choose_spec.1, Units.val_one]
    · simp
  let mkFG (k a : ZMod r) (b : ZMod p)
      (hkp : k ^ p = 1) (ha : a * a = 1) (hb : b * b = 1) (hkb : k = 1 ∨ b = 1) : FiniteGrp.{0} :=
    @FiniteGrp.of (Model2PR r p k a b) (mkModelGroup r p k a b hkp ha hb hkb)
      (Finite.of_equiv _ modelEquiv.symm)
  have h1r : (1 : ZMod r) * 1 = 1 := mul_one 1
  have hm1r : (-1 : ZMod r) * (-1) = 1 := by ring
  have h1p : (1 : ZMod p) * 1 = 1 := mul_one 1
  have hm1p : (-1 : ZMod p) * (-1) = 1 := by ring
  let fam : Fin 6 → FiniteGrp.{0}
    | 0 => mkFG 1 1 1 (one_pow p) h1r h1p (Or.inl rfl)
    | 1 => mkFG 1 1 (-1) (one_pow p) h1r hm1p (Or.inl rfl)
    | 2 => mkFG 1 (-1) 1 (one_pow p) hm1r h1p (Or.inl rfl)
    | 3 => mkFG 1 (-1) (-1) (one_pow p) hm1r hm1p (Or.inl rfl)
    | 4 => mkFG (k0 : ZMod r) 1 1 hk0p h1r h1p (Or.inr rfl)
    | 5 => mkFG (k0 : ZMod r) (-1) 1 hk0p hm1r h1p (Or.inr rfl)
  have hle : g (2 * (p * r)) ≤ Nat.card (Fin 6) := by
    refine g_le_of_surj fam fun G hG => ?_
    obtain ⟨H, t, hHN, hHcard, ht2, htnotH⟩ := exists_index_two_subgroup hG (hpo.mul hro)
    have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
    -- Unique Sylow r-subgroup R of H (since p < r)
    let RH : Sylow r H := default
    have hfac_r : (Nat.card H).factorization r = 1 := by
      rw [hHcard, Nat.factorization_mul hp.out.ne_zero hr.out.ne_zero, Finsupp.add_apply,
          hr.out.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (fun hd => by
            have := Nat.le_of_dvd hp.out.pos hd; omega),
          zero_add]
    have hRcard : Nat.card RH = r := by rw [RH.card_eq_multiplicity, hfac_r, pow_one]
    have hRidx : RH.index = p := by
      have hm := Subgroup.index_mul_card (RH : Subgroup H)
      change RH.index * Nat.card RH = Nat.card H at hm
      rw [hRcard, hHcard] at hm
      exact Nat.eq_of_mul_eq_mul_right hr.out.pos hm
    have hnR : Nat.card (Sylow r H) = 1 := by
      have hdvd : Nat.card (Sylow r H) ∣ p := hRidx ▸ RH.card_dvd_index
      have hle_p : Nat.card (Sylow r H) ≤ p := Nat.le_of_dvd hp.out.pos hdvd
      have hmod := _root_.card_sylow_modEq_one r H
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt hle_p hpr),
          Nat.mod_eq_of_lt hr.out.one_lt] at hmod
      exact hmod
    let R : Subgroup G := (RH : Subgroup H).map H.subtype
    have hR_card_G : Nat.card R = r := by
      rw [← hRcard]; exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ H.subtype_injective).toEquiv.symm
    have hR_norm : R.Normal := by
      constructor
      intro g hg z
      obtain ⟨h, hh, rfl⟩ := hg
      have hzH : z * h.1 * z⁻¹ ∈ H := hHN.conj_mem h.1 h.2 z
      -- Conjugation by z induces a Sylow r-subgroup of H, equal to RH by uniqueness
      let conjH : MulAut H :=
        { toFun := fun u => ⟨z * u.1 * z⁻¹, hHN.conj_mem u.1 u.2 z⟩
          invFun := fun u => ⟨z⁻¹ * u.1 * z, by simpa using hHN.conj_mem u.1 u.2 z⁻¹⟩
          left_inv := fun u => Subtype.ext (by group)
          right_inv := fun u => Subtype.ext (by group)
          map_mul' := fun u v => Subtype.ext (by simp [mul_assoc]) }
      let R2 : Subgroup H := (RH : Subgroup H).map conjH.toMonoidHom
      have hR2card : Nat.card R2 = r ^ (Nat.card H).factorization r := by
        rw [hfac_r, pow_one, ← hRcard]
        exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ conjH.injective).toEquiv.symm
      have hsub : Subsingleton (Sylow r H) := (Nat.card_eq_one_iff_unique.mp hnR).1
      have heq : R2 = (RH : Subgroup H) := congrArg Sylow.toSubgroup (hsub.elim (Sylow.ofCard R2 hR2card) RH)
      refine ⟨⟨z * h.1 * z⁻¹, hzH⟩, ?_, rfl⟩
      rw [← heq]; exact ⟨h, hh, rfl⟩
    -- Pick generator x of R and generator y of a Sylow p-subgroup P of H
    let PH : Sylow p H := default
    have hfac_p : (Nat.card H).factorization p = 1 := by
      rw [hHcard, Nat.factorization_mul hp.out.ne_zero hr.out.ne_zero, Finsupp.add_apply,
          hp.out.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (fun hd => by
            rcases hr.out.eq_one_or_self_of_dvd p hd with h1 | h2
            · exact hp.out.ne_one h1
            · omega),
          add_zero]
    have hPcard : Nat.card PH = p := by rw [PH.card_eq_multiplicity, hfac_p, pow_one]
    let P : Subgroup G := (PH : Subgroup H).map H.subtype
    have hP_card_G : Nat.card P = p := by
      rw [← hPcard]; exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ H.subtype_injective).toEquiv.symm
    have hR_cyc : IsCyclic R := isCyclic_of_prime_card hR_card_G
    have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP_card_G
    have eR : Multiplicative (ZMod r) ≃* R :=
      (show Multiplicative (ZMod r) ≃* Multiplicative (ZMod (Nat.card R)) by
        rw [hR_card_G]).trans (zmodCyclicMulEquiv hR_cyc)
    have eP : Multiplicative (ZMod p) ≃* P :=
      (show Multiplicative (ZMod p) ≃* Multiplicative (ZMod (Nat.card P)) by
        rw [hP_card_G]).trans (zmodCyclicMulEquiv hP_cyc)
    let x : G := (eR (Multiplicative.ofAdd 1) : G)
    let y : G := (eP (Multiplicative.ofAdd 1) : G)
    have hxR : x ∈ R := (eR _).2
    have hyP : y ∈ P := (eP _).2
    have hxH : x ∈ H := by obtain ⟨u, _, hu⟩ := hxR; exact hu ▸ u.2
    have hyH : y ∈ H := by obtain ⟨u, _, hu⟩ := hyP; exact hu ▸ u.2
    have hxr_pow (i : ZMod r) : x ^ i.val = (eR (Multiplicative.ofAdd i) : G) := by
      change ((eR (Multiplicative.ofAdd 1) ^ i.val : R) : G) = _
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hyp_pow (j : ZMod p) : y ^ j.val = (eP (Multiplicative.ofAdd j) : G) := by
      change ((eP (Multiplicative.ofAdd 1) ^ j.val : P) : G) = _
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hxr : x ^ r = 1 := by
      change ((eR (Multiplicative.ofAdd 1) ^ r : R) : G) = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]; rfl
    have hyp : y ^ p = 1 := by
      change ((eP (Multiplicative.ofAdd 1) ^ p : P) : G) = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]; rfl
    have hx_inj : Function.Injective (fun i : ZMod r => x ^ i.val) := fun i j hij => by
      dsimp only at hij
      rw [hxr_pow, hxr_pow] at hij
      exact Multiplicative.ofAdd.injective (eR.injective (Subtype.ext hij))
    have hy_inj : Function.Injective (fun j : ZMod p => y ^ j.val) := fun i j hij => by
      dsimp only at hij
      rw [hyp_pow, hyp_pow] at hij
      exact Multiplicative.ofAdd.injective (eP.injective (Subtype.ext hij))
    have hR_pow_mem (g : G) (hg : g ∈ R) : ∃ i : ZMod r, g = x ^ i.val := by
      refine ⟨Multiplicative.toAdd (eR.symm ⟨g, hg⟩), ?_⟩
      rw [hxr_pow, ofAdd_toAdd]
      exact (congrArg Subtype.val (eR.apply_symm_apply ⟨g, hg⟩)).symm
    have hx_add (i1 i2 : ZMod r) : x ^ (i1 + i2).val = x ^ i1.val * x ^ i2.val := by
      rw [hxr_pow, hxr_pow, hxr_pow, ofAdd_add, map_mul]; rfl
    have hconj_R (g : G) : ∃ c : ZMod r, c ≠ 0 ∧ ∀ i : ZMod r, g * x ^ i.val * g⁻¹ = x ^ (c * i).val := by
      obtain ⟨c, hc⟩ := hR_pow_mem (g * x * g⁻¹) (hR_norm.conj_mem x hxR g)
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, ZMod.val_zero, pow_zero] at hc
        have hx1 : x = 1 := by
          calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
            _ = g⁻¹ * 1 * g := by rw [hc]
            _ = 1 := by group
        have : (1 : ZMod r) = 0 := hx_inj (by simpa [ZMod.val_one] using hx1)
        exact one_ne_zero this
      refine ⟨c, hc0, fun i => ?_⟩
      -- Direct power computation via (g * x * g⁻¹) ^ i.val
      have hpow : g * x ^ i.val * g⁻¹ = (g * x * g⁻¹) ^ i.val := by
        induction i.val with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
      rw [hpow, hc, ← pow_mul]
      have hmod : x ^ (c.val * i.val) = x ^ (c * i).val := by
        rw [ZMod.val_mul]
        calc x ^ (c.val * i.val)
            = x ^ ((c.val * i.val) % r + r * ((c.val * i.val) / r)) := by rw [Nat.mod_add_div]
          _ = x ^ ((c.val * i.val) % r) * (x ^ r) ^ ((c.val * i.val) / r) := by
                rw [pow_add, pow_mul]
          _ = x ^ ((c.val * i.val) % r) := by rw [hxr, one_pow, mul_one]
      exact hmod
    -- Uniqueness helper for ANY y' ∈ H with order p (since y' ∉ R)
    have hcop_pr : Nat.Coprime p r :=
      hp.out.coprime_iff_not_dvd.mpr (fun hd => by
        rcases hr.out.eq_one_or_self_of_dvd p hd with h1 | h2
        · exact hp.out.ne_one h1
        · omega)
    have huniq_gen (y' : G) (hy'H : y' ∈ H) (hy'p : y' ^ p = 1) (hy'ne : y' ≠ 1) :
        ∀ (i : ZMod r) (j : ZMod p) (s : ZMod 2),
          x ^ i.val * y' ^ j.val * t ^ s.val = 1 → i = 0 ∧ j = 0 ∧ s = 0 := by
      intro i j s heq
      have hs0 : s = 0 := by
        rcases zmod2_or s with rfl | rfl
        · rfl
        · exfalso; simp only [ZMod.val_one, pow_one] at heq
          have : t = (x ^ i.val * y' ^ j.val)⁻¹ := eq_inv_of_mul_eq_one_right heq
          exact htnotH (this ▸ H.inv_mem (H.mul_mem (H.pow_mem hxH _) (H.pow_mem hy'H _)))
      rw [hs0, ZMod.val_zero, pow_zero, mul_one] at heq
      have hy'j_R : y' ^ j.val ∈ R := by
        have : y' ^ j.val = (x ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right heq
        exact this ▸ R.inv_mem (R.pow_mem hxR _)
      have hy'j_1 : y' ^ j.val = 1 := by
        have hd_p : orderOf (y' ^ j.val) ∣ p :=
          orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hy'p, one_pow])
        have hd_r : orderOf (y' ^ j.val) ∣ r := by
          have := orderOf_dvd_natCard (⟨y' ^ j.val, hy'j_R⟩ : R)
          rw [← Subgroup.orderOf_coe ⟨y' ^ j.val, hy'j_R⟩] at this
          exact this.trans hR_card_G.dvd
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop_pr hd_p hd_r)
      have hj0 : j = 0 := by
        have ho : orderOf y' = p :=
          ((hp.out.dvd_iff_eq (fun h => hy'ne (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one hy'p)).symm
        have hdvd : p ∣ j.val := ho.symm.dvd.trans (orderOf_dvd_of_pow_eq_one hy'j_1)
        have hv0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt j)
        have := ZMod.natCast_zmod_val j; rw [hv0] at this; simpa using this.symm
      rw [hy'j_1, mul_one] at heq
      have hi0 : i = 0 := hx_inj (by simpa using heq)
      exact ⟨hi0, hj0, hs0⟩
    -- Obtain k (y on R) and a (t on R)
    obtain ⟨k, hk0, hky⟩ := hconj_R y
    obtain ⟨a, ha0, hat⟩ := hconj_R t
    have ha_sq : a * a = 1 := by
      apply hx_inj
      have h1 := hat (a * 1)
      rw [← hat 1, htinv] at h1
      have h2 : t * (t * x ^ (1 : ZMod r).val * t) * t = x ^ (1 : ZMod r).val := by
        calc _ = (t * t) * x ^ (1 : ZMod r).val * (t * t) := by group
          _ = _ := by rw [ht2, one_mul, mul_one]
      rw [h2, mul_one] at h1; exact h1.symm
    have ha_cases : a = 1 ∨ a = -1 := mul_self_eq_one_iff.mp ha_sq
    have hk_pow_p : k ^ p = 1 := by
      have hyn (n : ℕ) (i : ZMod r) : y ^ n * x ^ i.val * (y ^ n)⁻¹ = x ^ (k ^ n * i).val := by
        induction n generalizing i with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, mul_inv_rev,
              show y ^ n * y * x ^ i.val * (y⁻¹ * (y ^ n)⁻¹) =
                y ^ n * (y * x ^ i.val * y⁻¹) * (y ^ n)⁻¹ by group,
              hky i, ih (k * i), show k ^ n * (k * i) = k ^ (n + 1) * i by ring]
      apply hx_inj
      have h1 := hyn p 1
      rw [hyp, inv_one, one_mul, mul_one, mul_one] at h1
      exact h1.symm
    have htx_comm (i : ZMod r) : t * x ^ i.val = x ^ (a * i).val * t := by
      rw [← hat i]; group
    have hyx_comm (i : ZMod r) : y * x ^ i.val = x ^ (k * i).val * y := by
      rw [← hky i]; group
    -- Every element of H is x^i * y^j
    have hH_decomp : ∀ h ∈ H, ∃ (i : ZMod r) (j : ZMod p), h = x ^ i.val * y ^ j.val := by
      let φH : ZMod r × ZMod p → H := fun z =>
        ⟨x ^ z.1.val * y ^ z.2.val, H.mul_mem (H.pow_mem hxH _) (H.pow_mem hyH _)⟩
      have hφ_inj : Function.Injective φH := by
        rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
        have hGeq : x ^ i1.val * y ^ j1.val = x ^ i2.val * y ^ j2.val := congrArg Subtype.val h
        have hyne : y ≠ 1 := fun hy1 => by
          have : (1 : ZMod p) = 0 := hy_inj (by simpa [ZMod.val_one] using hy1)
          exact one_ne_zero this
        have hstep : x ^ (i1 - i2).val * y ^ (j1 - j2).val = 1 := by
          have hx_neg (u : ZMod r) : (x ^ u.val)⁻¹ = x ^ (-u).val := by
            apply inv_eq_of_mul_eq_one_right
            rw [← hx_add, add_neg_cancel, ZMod.val_zero, pow_zero]
          have hy_add (u v : ZMod p) : y ^ (u + v).val = y ^ u.val * y ^ v.val := by
            rw [hyp_pow, hyp_pow, hyp_pow, ofAdd_add, map_mul]; rfl
          have hy_neg (u : ZMod p) : (y ^ u.val)⁻¹ = y ^ (-u).val := by
            apply inv_eq_of_mul_eq_one_right
            rw [← hy_add, add_neg_cancel, ZMod.val_zero, pow_zero]
          have hx_eq : x ^ (i1 - i2).val = (x ^ i2.val)⁻¹ * x ^ i1.val := by
            rw [show i1 - i2 = -i2 + i1 by ring, hx_add, hx_neg]
          have hy_eq : y ^ (j1 - j2).val = y ^ j1.val * (y ^ j2.val)⁻¹ := by
            rw [sub_eq_add_neg, hy_add, hy_neg]
          rw [hx_eq, hy_eq]
          calc (x ^ i2.val)⁻¹ * x ^ i1.val * (y ^ j1.val * (y ^ j2.val)⁻¹)
              = (x ^ i2.val)⁻¹ * (x ^ i1.val * y ^ j1.val) * (y ^ j2.val)⁻¹ := by group
            _ = (x ^ i2.val)⁻¹ * (x ^ i2.val * y ^ j2.val) * (y ^ j2.val)⁻¹ := by rw [hGeq]
            _ = 1 := by group
        have ⟨hi, hj, _⟩ := huniq_gen y hyH hyp hyne (i1 - i2) (j1 - j2) 0 (by simpa using hstep)
        exact Prod.ext (sub_eq_zero.mp hi) (sub_eq_zero.mp hj)
      let : Fintype H := Fintype.ofFinite H
      have hφ_surj : Function.Surjective φH :=
        ((Fintype.bijective_iff_injective_and_card φH).mpr
          ⟨hφ_inj, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ← Nat.card_eq_fintype_card, hHcard, mul_comm]⟩).2
      intro h hh
      obtain ⟨⟨i, j⟩, hij⟩ := hφ_surj ⟨h, hh⟩
      exact ⟨i, j, (congrArg Subtype.val hij).symm⟩
    have hyne : y ≠ 1 := fun hy1 =>
      one_ne_zero (hy_inj (by simpa [ZMod.val_one] using hy1))
    -- Express t * y * t⁻¹ = x^b * y^c
    obtain ⟨b, c, hty_eq⟩ := hH_decomp (t * y * t⁻¹) (hHN.conj_mem y hyH t)
    by_cases hk1 : k = 1
    · -- Subcase A: H is abelian (k = 1), so b = 0 and c ∈ {±1}
      have hxy_comm : ∀ (i : ZMod r) (j : ZMod p), y ^ j.val * x ^ i.val = x ^ i.val * y ^ j.val := by
        intro i j
        have h1 : y * x ^ i.val = x ^ i.val * y := by simpa [hk1] using hyx_comm i
        exact (Commute.pow_left h1 j.val).eq
      have hb0 : b = 0 := by
        have hpowp : (x ^ b.val * y ^ c.val) ^ p = 1 := by
          rw [← hty_eq, conj_pow_eq, hyp]; group
        have hcm : Commute (x ^ b.val) (y ^ c.val) := (hxy_comm b c).symm
        have hyp_c : (y ^ c.val) ^ p = 1 := by
          rw [← pow_mul, mul_comm c.val p, pow_mul, hyp, one_pow]
        rw [hcm.mul_pow, hyp_c, mul_one, ← pow_mul] at hpowp
        have hbr : x ^ (p * b).val = 1 := by
          have : x ^ (b.val * p) = x ^ (p * b).val := by
            rw [mul_comm b.val p, ZMod.val_mul, ZMod.val_natCast_of_lt hpr]
            calc x ^ (p * b.val)
                = x ^ ((p * b.val) % r + r * ((p * b.val) / r)) := by rw [Nat.mod_add_div]
              _ = x ^ ((p * b.val) % r) * (x ^ r) ^ ((p * b.val) / r) := by rw [pow_add, pow_mul]
              _ = x ^ ((p * b.val) % r) := by rw [hxr, one_pow, mul_one]
          rwa [this] at hpowp
        have hpb : (p : ZMod r) * b = 0 := hx_inj (by simpa using hbr)
        have hpne : (p : ZMod r) ≠ 0 := by
          intro h0
          have hd : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp h0
          have := Nat.le_of_dvd hp.out.pos hd; omega
        exact (mul_eq_zero.mp hpb).resolve_left hpne
      rw [hb0, ZMod.val_zero, pow_zero, one_mul] at hty_eq
      have hty_pow (j : ZMod p) : t * y ^ j.val * t⁻¹ = y ^ (c * j).val := by
        rw [← conj_pow_eq, hty_eq, ← pow_mul, ZMod.val_mul]
        calc y ^ (c.val * j.val)
            = y ^ ((c.val * j.val) % p + p * ((c.val * j.val) / p)) := by rw [Nat.mod_add_div]
          _ = y ^ ((c.val * j.val) % p) * (y ^ p) ^ ((c.val * j.val) / p) := by rw [pow_add, pow_mul]
          _ = y ^ ((c.val * j.val) % p) := by rw [hyp, one_pow, mul_one]
      have hc_sq : c * c = 1 := by
        apply hy_inj
        have h1 := hty_pow (c * 1)
        rw [← hty_pow 1, htinv] at h1
        have h2 : t * (t * y ^ (1 : ZMod p).val * t) * t = y ^ (1 : ZMod p).val := by
          calc _ = (t * t) * y ^ (1 : ZMod p).val * (t * t) := by group
            _ = _ := by rw [ht2, one_mul, mul_one]
        rw [h2, mul_one] at h1; exact h1.symm
      have hty_c (j : ZMod p) : t * y ^ j.val = y ^ (c * j).val * t := by
        rw [← hty_pow j]; group
      rcases ha_cases with rfl | rfl <;> rcases mul_self_eq_one_iff.mp hc_sq with rfl | rfl
      · exact ⟨0, iso_model_of_gens hG x y t hxr hyp ht2 1 1 1 (one_pow p) h1r h1p (Or.inl rfl)
          (by simpa [hk1] using hyx_comm) htx_comm hty_c (huniq_gen y hyH hyp hyne)⟩
      · exact ⟨1, iso_model_of_gens hG x y t hxr hyp ht2 1 1 (-1) (one_pow p) h1r hm1p (Or.inl rfl)
          (by simpa [hk1] using hyx_comm) htx_comm hty_c (huniq_gen y hyH hyp hyne)⟩
      · exact ⟨2, iso_model_of_gens hG x y t hxr hyp ht2 1 (-1) 1 (one_pow p) hm1r h1p (Or.inl rfl)
          (by simpa [hk1] using hyx_comm) htx_comm hty_c (huniq_gen y hyH hyp hyne)⟩
      · exact ⟨3, iso_model_of_gens hG x y t hxr hyp ht2 1 (-1) (-1) (one_pow p) hm1r hm1p (Or.inl rfl)
          (by simpa [hk1] using hyx_comm) htx_comm hty_c (huniq_gen y hyH hyp hyne)⟩
    · -- Subcase B: H nonabelian (k ≠ 1), so c = 1, eliminate b, align k with k0
      have hyn_conj (n : ℕ) (i : ZMod r) : y ^ n * x ^ i.val * (y ^ n)⁻¹ = x ^ (k ^ n * i).val := by
        induction n generalizing i with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, mul_inv_rev,
              show y ^ n * y * x ^ i.val * (y⁻¹ * (y ^ n)⁻¹) =
                y ^ n * (y * x ^ i.val * y⁻¹) * (y ^ n)⁻¹ by group,
              hky i, ih (k * i), show k ^ n * (k * i) = k ^ (n + 1) * i by ring]
      have hc1 : c = 1 := by
        have hlhs : (t * y * t⁻¹) * (t * x ^ (1 : ZMod r).val * t⁻¹) * (t * y * t⁻¹)⁻¹ =
            x ^ (k ^ c.val * a).val := by
          rw [hty_eq, hat 1, mul_one, mul_inv_rev,
              show x ^ b.val * y ^ c.val * x ^ a.val * ((y ^ c.val)⁻¹ * (x ^ b.val)⁻¹) =
                x ^ b.val * (y ^ c.val * x ^ a.val * (y ^ c.val)⁻¹) * (x ^ b.val)⁻¹ by group,
              hyn_conj c.val a,
              show x ^ b.val * x ^ (k ^ c.val * a).val * (x ^ b.val)⁻¹ = x ^ (k ^ c.val * a).val by
                rw [← pow_add, add_comm b.val, pow_add]; group]
        have hrhs : (t * y * t⁻¹) * (t * x ^ (1 : ZMod r).val * t⁻¹) * (t * y * t⁻¹)⁻¹ =
            x ^ (a * k).val := by
          have heq : (t * y * t⁻¹) * (t * x ^ (1 : ZMod r).val * t⁻¹) * (t * y * t⁻¹)⁻¹ =
              t * (y * x ^ (1 : ZMod r).val * y⁻¹) * t⁻¹ := by group
          rw [heq, hky 1, mul_one, hat k]
        have hka : k ^ c.val * a = a * k := hx_inj (hlhs.symm.trans hrhs)
        have hkc : k ^ c.val = k := mul_right_cancel₀ ha0 (hka.trans (mul_comm a k))
        let ku : (ZMod r)ˣ := Units.mk0 k hk0
        have hkup : ku ^ p = 1 := Units.ext (by simpa [ku] using hk_pow_p)
        have hkune : ku ≠ 1 := fun h => hk1 (congrArg Units.val h)
        have hord : orderOf ku = p :=
          ((hp.out.dvd_iff_eq (fun h => hkune (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one hkup)).symm
        have hcpos : 0 < c.val := by
          by_contra! h0; have hc0 : c.val = 0 := by omega
          rw [hc0, pow_zero] at hkc; exact hk1 hkc.symm
        have hsub1 : ku ^ (c.val - 1) = 1 := by
          apply mul_right_cancel (b := ku)
          rw [← pow_succ, Nat.sub_add_cancel hcpos, one_mul]
          exact Units.ext (by simpa [ku] using hkc)
        have hdvd : p ∣ c.val - 1 := hord.symm.dvd.trans (orderOf_dvd_of_pow_eq_one hsub1)
        have hlt : c.val - 1 < p := by have := ZMod.val_lt c; omega
        have hcv : c.val = 1 := by have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega
        have := ZMod.natCast_zmod_val c; rw [hcv] at this; simpa using this.symm
      rw [hc1, ZMod.val_one, pow_one] at hty_eq
      -- Eliminate b via y' = x^u * y * x^(-u) = x^(u * (1 - k)) * y
      have h2ne : (2 : ZMod r) ≠ 0 := by
        intro h0
        have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
        have := Nat.le_of_dvd (by decide) hd
        obtain ⟨w, hw⟩ := hro; have := hr.out.two_le; omega
      have h1kne : (1 - k : ZMod r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hk1)
      let s : ZMod r := if a = 1 then 0 else b * (2 : ZMod r)⁻¹
      have hs_eq : a * s + b = s := by
        rcases ha_cases with ha1 | ham1
        · have hb0 : b = 0 := by
            have htt : t * (t * y * t⁻¹) * t⁻¹ = y := by
              rw [htinv]; calc _ = (t * t) * y * (t * t) := by group
                _ = y := by rw [ht2, one_mul, mul_one]
            rw [hty_eq,
                show t * (x ^ b.val * y) * t⁻¹ = (t * x ^ b.val * t⁻¹) * (t * y * t⁻¹) by group,
                hat b, ha1, one_mul, hty_eq, ← mul_assoc, ← hx_add] at htt
            have hx2b : x ^ (b + b).val = 1 := mul_right_cancel (b := y) (by simpa using htt)
            have h2b : (2 : ZMod r) * b = 0 := by
              rw [two_mul]; exact hx_inj (by simpa using hx2b)
            exact (mul_eq_zero.mp h2b).resolve_left h2ne
          simp [s, ha1, hb0]
        · have hne : a ≠ 1 := by
            intro h; rw [h] at ham1
            have : (2 : ZMod r) = 0 := by
              calc (2 : ZMod r) = 1 + 1 := one_add_one_eq_two.symm
                _ = 1 - (-1) := by ring
                _ = 1 - 1 := by rw [← ham1]
                _ = 0 := sub_self 1
            exact h2ne this
          dsimp only [s]
          rw [if_neg hne, ham1]
          apply mul_right_cancel₀ h2ne
          rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]; ring
      let u : ZMod r := s * (1 - k)⁻¹
      let y' : G := x ^ u.val * y * (x ^ u.val)⁻¹
      have hy'_eq : y' = x ^ s.val * y := by
        have hinv_x : (x ^ u.val)⁻¹ = x ^ (-u).val := by
          apply inv_eq_of_mul_eq_one_right
          rw [← hx_add, add_neg_cancel, ZMod.val_zero, pow_zero]
        have hstep : y * (x ^ u.val)⁻¹ = x ^ (k * (-u)).val * y := by
          rw [hinv_x, hyx_comm (-u)]
        change x ^ u.val * y * (x ^ u.val)⁻¹ = x ^ s.val * y
        rw [mul_assoc, hstep, ← mul_assoc, ← hx_add]
        have hu_id : u + k * (-u) = s := by
          rw [show u + k * (-u) = u * (1 - k) by ring]
          dsimp only [u]; rw [mul_assoc, inv_mul_cancel₀ h1kne, mul_one]
        rw [hu_id]
      have hy'H : y' ∈ H := by rw [hy'_eq]; exact H.mul_mem (H.pow_mem hxH _) hyH
      have hy'p : y' ^ p = 1 := by dsimp only [y']; rw [conj_pow_eq, hyp]; group
      have hy'ne : y' ≠ 1 := fun h => hyne (by
        dsimp only [y'] at h
        calc y = (x ^ u.val)⁻¹ * (x ^ u.val * y * (x ^ u.val)⁻¹) * x ^ u.val := by group
          _ = (x ^ u.val)⁻¹ * 1 * x ^ u.val := by rw [h]
          _ = 1 := by group)
      have hy'x (i : ZMod r) : y' * x ^ i.val = x ^ (k * i).val * y' := by
        rw [hy'_eq, mul_assoc, hyx_comm i, ← mul_assoc, ← hx_add, add_comm s, hx_add, mul_assoc]
      have hty' : t * y' * t⁻¹ = y' := by
        rw [hy'_eq,
            show t * (x ^ s.val * y) * t⁻¹ = (t * x ^ s.val * t⁻¹) * (t * y * t⁻¹) by group,
            hat s, hty_eq, ← mul_assoc, ← hx_add, hs_eq]
      -- Align k with fixed primitive p-th root k0
      let ku : (ZMod r)ˣ := Units.mk0 k hk0
      have hkup : ku ^ p = 1 := Units.ext (by simpa [ku] using hk_pow_p)
      have hkune : ku ≠ 1 := fun h => hk1 (congrArg Units.val h)
      have hhas : hasRoot := ⟨ku, hkup, hkune⟩
      have hk0_spec : k0 ^ p = 1 ∧ k0 ≠ 1 := by dsimp only [k0]; rw [dif_pos hhas]; exact hhas.choose_spec
      obtain ⟨d, hd_pos, hd_lt, hkd⟩ := zmod_prime_pth_root_pow hk0_spec.1 hk0_spec.2 hkup hkune
      let y'' : G := y' ^ d
      have hy''H : y'' ∈ H := H.pow_mem hy'H d
      have hy''p : y'' ^ p = 1 := by dsimp only [y'']; rw [← pow_mul, mul_comm d p, pow_mul, hy'p, one_pow]
      have hy''ne : y'' ≠ 1 := by
        intro h1
        have ho : orderOf y' = p :=
          ((hp.out.dvd_iff_eq (fun h => hy'ne (orderOf_eq_one_iff.mp h))).mp (orderOf_dvd_of_pow_eq_one hy'p)).symm
        have hdvd : p ∣ d := ho.symm.dvd.trans (orderOf_dvd_of_pow_eq_one h1)
        have := Nat.le_of_dvd hd_pos hdvd; omega
      have hy''x (i : ZMod r) : y'' * x ^ i.val = x ^ ((k0 : ZMod r) * i).val * y'' := by
        have hkval : k ^ d = (k0 : ZMod r) := by
          have := congrArg Units.val hkd; simpa [ku] using this
        rw [← hkval]
        have hyn : ∀ (n : ℕ) (j : ZMod r), y' ^ n * x ^ j.val = x ^ (k ^ n * j).val * y' ^ n := by
          intro n; induction n with
          | zero => intro j; simp
          | succ n ih =>
            intro j
            rw [pow_succ, mul_assoc, hy'x j, ← mul_assoc, ih (k * j), mul_assoc, ← pow_succ,
                show k ^ n * (k * j) = k ^ (n + 1) * j by ring]
        exact hyn d i
      have hty'' (j : ZMod p) : t * y'' ^ j.val = y'' ^ ((1 : ZMod p) * j).val * t := by
        rw [one_mul]
        have hc : t * y'' * t⁻¹ = y'' := by dsimp only [y'']; rw [← conj_pow_eq, hty']
        have hcp : t * y'' ^ j.val * t⁻¹ = y'' ^ j.val := by rw [← conj_pow_eq, hc]
        calc t * y'' ^ j.val = (t * y'' ^ j.val * t⁻¹) * t := by group
          _ = y'' ^ j.val * t := by rw [hcp]
      rcases ha_cases with rfl | rfl
      · exact ⟨4, iso_model_of_gens hG x y'' t hxr hy''p ht2 (k0 : ZMod r) 1 1 hk0p h1r h1p
          (Or.inr rfl) hy''x htx_comm hty'' (huniq_gen y'' hy''H hy''p hy''ne)⟩
      · exact ⟨5, iso_model_of_gens hG x y'' t hxr hy''p ht2 (k0 : ZMod r) (-1) 1 hk0p hm1r h1p
          (Or.inr rfl) hy''x htx_comm hty'' (huniq_gen y'' hy''H hy''p hy''ne)⟩
  simpa using hle

end Erdos1160TwoPrimeProd

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro p r m hm hp hr hpo hro hpr _ _
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have h6 : 6 ≤ g (2 ^ (m - 1)) :=
    (show 6 ≤ g (2 ^ 4) from Erdos1160TwoPrimeProd.six_le_g_16).trans
      (Erdos1160TwoPrimeProd.g_two_pow_mono (by omega))
  exact (Erdos1160TwoPrimeProd.g_two_mul_prime_prod_le_six hpo hro hpr).trans h6
