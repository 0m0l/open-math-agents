import OMAStatements.S_mo_375451
import Mathlib

namespace OMA.S_mo_375451_Proof

open OMA.S_mo_375451

noncomputable section

private def shiftV (k : ℤ) (v : ℤ →₀ ZMod 3) : ℤ →₀ ZMod 3 :=
  v.equivMapDomain (Equiv.addRight k)

private lemma shiftV_apply (k : ℤ) (v : ℤ →₀ ZMod 3) (i : ℤ) :
    shiftV k v i = v (i - k) := by
  simp [shiftV, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

private lemma shiftV_zero_shift (v : ℤ →₀ ZMod 3) : shiftV 0 v = v := by
  ext i; simp [shiftV_apply]

private lemma shiftV_zero (k : ℤ) : shiftV k 0 = 0 := by
  ext i; simp [shiftV_apply]

private lemma shiftV_add (k : ℤ) (v₁ v₂ : ℤ →₀ ZMod 3) :
    shiftV k (v₁ + v₂) = shiftV k v₁ + shiftV k v₂ := by
  ext i; simp [shiftV_apply]

private lemma shiftV_neg (k : ℤ) (v : ℤ →₀ ZMod 3) :
    shiftV k (-v) = -(shiftV k v) := by
  ext i; simp [shiftV_apply]

private lemma shiftV_shiftV (k₁ k₂ : ℤ) (v : ℤ →₀ ZMod 3) :
    shiftV k₁ (shiftV k₂ v) = shiftV (k₁ + k₂) v := by
  ext i; simp [shiftV_apply, sub_sub]

private lemma shiftV_single (k i : ℤ) (a : ZMod 3) :
    shiftV k (Finsupp.single i a) = Finsupp.single (i + k) a := by
  ext j
  have h : i = j - k ↔ i + k = j := by omega
  simp [shiftV_apply, Finsupp.single_apply, h]

private def cocycle (v₁ v₂ : ℤ →₀ ZMod 3) : ℕ →₀ ZMod 3 :=
  v₁.sum fun i a =>
    v₂.sum fun j b =>
      if i < j then Finsupp.single (Int.toNat (j - i - 1)) (a * b) else 0

private lemma cocycle_zero_left (v₂ : ℤ →₀ ZMod 3) : cocycle 0 v₂ = 0 := by
  simp [cocycle]

private lemma cocycle_zero_right (v₁ : ℤ →₀ ZMod 3) : cocycle v₁ 0 = 0 := by
  simp [cocycle]

private lemma cocycle_add_left (v₁ v₂ v₃ : ℤ →₀ ZMod 3) :
    cocycle (v₁ + v₂) v₃ = cocycle v₁ v₃ + cocycle v₂ v₃ := by
  unfold cocycle
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun j _ => ?_
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private lemma cocycle_add_right (v₁ v₂ v₃ : ℤ →₀ ZMod 3) :
    cocycle v₁ (v₂ + v₃) = cocycle v₁ v₂ + cocycle v₁ v₃ := by
  unfold cocycle
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_add_index']
  · intro j; simp
  · intro j b₁ b₂
    split_ifs <;> simp [mul_add, Finsupp.single_add]

private lemma cocycle_neg_left (v₁ v₂ : ℤ →₀ ZMod 3) :
    cocycle (-v₁) v₂ = -cocycle v₁ v₂ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cocycle_add_left, neg_add_cancel, cocycle_zero_left]

private lemma cocycle_single (i j : ℤ) (a b : ZMod 3) :
    cocycle (Finsupp.single i a) (Finsupp.single j b) =
      if i < j then Finsupp.single (Int.toNat (j - i - 1)) (a * b) else 0 := by
  unfold cocycle
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma cocycle_apply (v₁ v₂ : ℤ →₀ ZMod 3) (d : ℕ) :
    cocycle v₁ v₂ d = ∑ i ∈ v₁.support, v₁ i * v₂ (i + (d : ℤ) + 1) := by
  unfold cocycle
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : i + (d : ℤ) + 1 ∈ v₂.support
  · rw [Finset.sum_eq_single (i + (d : ℤ) + 1)]
    · have hlt : i < i + (d : ℤ) + 1 := by omega
      have hnat : Int.toNat (i + (d : ℤ) + 1 - i - 1) = d := by omega
      simp [hlt, hnat]
    · intro j _ hne
      split_ifs with hlt
      · rw [Finsupp.single_apply, if_neg]
        omega
      · simp
    · intro habs; exact (habs hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    split_ifs with hlt
    · rw [Finsupp.single_apply, if_neg]
      intro hEq
      have hjEq : j = i + (d : ℤ) + 1 := by omega
      exact hmem (hjEq ▸ hj)
    · simp

private lemma cocycle_shiftV (k : ℤ) (v₁ v₂ : ℤ →₀ ZMod 3) :
    cocycle (shiftV k v₁) (shiftV k v₂) = cocycle v₁ v₂ := by
  ext d
  rw [cocycle_apply, cocycle_apply]
  refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rwa [shiftV_apply] at hi
  · intro i₁ _ i₂ _ h; omega
  · intro i hi
    refine ⟨i + k, ?_, by omega⟩
    rw [Finsupp.mem_support_iff] at hi ⊢
    simpa [shiftV_apply] using hi
  · intro i _
    simp only [shiftV_apply]
    have h : i + (d : ℤ) + 1 - k = i - k + (d : ℤ) + 1 := by omega
    rw [h]

private lemma rat_ext {m n : ℤ} {hm : m ≠ 0} {hn : n ≠ 0}
    {x y : RatSemidirect m n hm hn} (hc : x.coeff = y.coeff) (he : x.exp = y.exp) : x = y := by
  cases x; cases y; cases hc; cases he; rfl

private lemma lamp_ext {p : ℕ} {x y : Lamplighter p}
    (hl : x.lamps = y.lamps) (hp : x.pos = y.pos) : x = y := by
  cases x; cases y; cases hl; cases hp; rfl

private structure CE where
  v : ℤ →₀ ZMod 3
  w : ℕ →₀ ZMod 3
  k : ℤ

private lemma ce_ext {x y : CE} (hv : x.v = y.v) (hw : x.w = y.w) (hk : x.k = y.k) : x = y := by
  cases x; cases y; cases hv; cases hw; cases hk; rfl

private instance : Group CE where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.v + shiftV x.k y.v, x.w + y.w + cocycle x.v (shiftV x.k y.v), x.k + y.k⟩
  inv x := ⟨-(shiftV (-x.k) x.v), -x.w + cocycle x.v x.v, -x.k⟩
  mul_assoc x y z := by
    apply ce_ext
    · ext i
      change (x.v + shiftV x.k y.v) i + shiftV (x.k + y.k) z.v i =
        x.v i + shiftV x.k (y.v + shiftV y.k z.v) i
      simp [shiftV_add, shiftV_shiftV, add_assoc]
    · ext i
      change (x.w + y.w + cocycle x.v (shiftV x.k y.v)) i + z.w i +
          cocycle (x.v + shiftV x.k y.v) (shiftV (x.k + y.k) z.v) i =
        x.w i + (y.w + z.w + cocycle y.v (shiftV y.k z.v)) i +
          cocycle x.v (shiftV x.k (y.v + shiftV y.k z.v)) i
      have h : cocycle (shiftV x.k y.v) (shiftV (x.k + y.k) z.v) =
          cocycle y.v (shiftV y.k z.v) := by
        rw [← shiftV_shiftV, cocycle_shiftV]
      simp only [shiftV_add, shiftV_shiftV, cocycle_add_left, cocycle_add_right, h,
        Finsupp.coe_add, Pi.add_apply]
      ring
    · exact add_assoc x.k y.k z.k
  one_mul x := by
    apply ce_ext
    · ext i
      change (0 : ℤ →₀ ZMod 3) i + shiftV 0 x.v i = x.v i
      simp [shiftV_zero_shift]
    · ext i
      change (0 : ℕ →₀ ZMod 3) i + x.w i + cocycle 0 (shiftV 0 x.v) i = x.w i
      simp [cocycle_zero_left]
    · exact zero_add x.k
  mul_one x := by
    apply ce_ext
    · ext i
      change x.v i + shiftV x.k 0 i = x.v i
      simp [shiftV_zero]
    · ext i
      change x.w i + (0 : ℕ →₀ ZMod 3) i + cocycle x.v (shiftV x.k 0) i = x.w i
      simp [shiftV_zero, cocycle_zero_right]
    · exact add_zero x.k
  inv_mul_cancel x := by
    apply ce_ext
    · ext i
      change (-(shiftV (-x.k) x.v)) i + shiftV (-x.k) x.v i = (0 : ℤ →₀ ZMod 3) i
      simp
    · ext i
      change (-x.w + cocycle x.v x.v) i + x.w i +
          cocycle (-(shiftV (-x.k) x.v)) (shiftV (-x.k) x.v) i = (0 : ℕ →₀ ZMod 3) i
      simp only [cocycle_neg_left, cocycle_shiftV, Finsupp.coe_add, Finsupp.coe_neg,
        Pi.add_apply, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
      ring
    · exact neg_add_cancel x.k

private lemma ce_one_v : (1 : CE).v = 0 := rfl
private lemma ce_one_w : (1 : CE).w = 0 := rfl
private lemma ce_one_k : (1 : CE).k = 0 := rfl
private lemma ce_mul_v (x y : CE) : (x * y).v = x.v + shiftV x.k y.v := rfl
private lemma ce_mul_w (x y : CE) : (x * y).w = x.w + y.w + cocycle x.v (shiftV x.k y.v) := rfl
private lemma ce_mul_k (x y : CE) : (x * y).k = x.k + y.k := rfl
private lemma ce_inv_k (x : CE) : x⁻¹.k = -x.k := rfl

private def projK : CE →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.k
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma ce_pow_k (x : CE) (n : ℕ) : (x ^ n).k = (n : ℤ) * x.k := by
  have h := congrArg Multiplicative.toAdd (map_pow projK x n)
  simpa [projK, toAdd_pow] using h

private lemma ce_zpow_k (x : CE) (n : ℤ) : (x ^ n).k = n * x.k := by
  have h := congrArg Multiplicative.toAdd (map_zpow projK x n)
  simpa [projK, toAdd_zpow] using h

private lemma ce_pow_three_of_k_zero {x : CE} (hx : x.k = 0) : x ^ 3 = 1 := by
  have h2 : x * x = ⟨x.v + x.v, x.w + x.w + cocycle x.v x.v, 0⟩ := by
    apply ce_ext <;> simp [ce_mul_v, ce_mul_w, ce_mul_k, hx, shiftV_zero_shift]
  have h3 : x ^ 3 = x * x * x := by rw [pow_succ, pow_succ, pow_one]
  rw [h3, h2]
  apply ce_ext
  · ext i
    simp only [ce_mul_v, ce_one_v, shiftV_zero_shift, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    have hchar : (3 : ZMod 3) = 0 := rfl
    calc x.v i + x.v i + x.v i = (3 : ZMod 3) * x.v i := by ring
      _ = 0 := by rw [hchar, zero_mul]
  · ext i
    simp only [ce_mul_w, ce_one_w, shiftV_zero_shift, cocycle_add_left,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hchar : (3 : ZMod 3) = 0 := rfl
    calc x.w i + x.w i + cocycle x.v x.v i + x.w i +
          (cocycle x.v x.v i + cocycle x.v x.v i)
        = (3 : ZMod 3) * (x.w i + cocycle x.v x.v i) := by ring
      _ = 0 := by rw [hchar, zero_mul]
  · simp [ce_mul_k, ce_one_k, hx]

private lemma ce_infinite : Infinite CE :=
  Infinite.of_injective (fun k : ℤ => (⟨0, 0, k⟩ : CE)) fun _ _ h => congrArg CE.k h

private lemma ce_isSolvable : Group.IsSolvable CE := by
  let N : Subgroup CE := projK.ker
  let projV : N →* Multiplicative (ℤ →₀ ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd x.1.v
      map_one' := rfl
      map_mul' := fun x y => by
        have hx : x.1.k = 0 := x.2
        change Multiplicative.ofAdd (x.1.v + shiftV x.1.k y.1.v) =
          Multiplicative.ofAdd (x.1.v + y.1.v)
        rw [hx, shiftV_zero_shift] }
  let Z : Subgroup N := projV.ker
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun x y => by
        apply Subtype.ext
        apply Subtype.ext
        have hxk : x.1.1.k = 0 := x.1.2
        have hyk : y.1.1.k = 0 := y.1.2
        have hxv : x.1.1.v = 0 := x.2
        have hyv : y.1.1.v = 0 := y.2
        apply ce_ext
        · simp [ce_mul_v, hxk, hyk, hxv, hyv, shiftV_zero_shift]
        · simp [ce_mul_w, hxk, hyk, hxv, hyv, shiftV_zero_shift, cocycle_zero_left, add_comm]
        · simp [ce_mul_k, hxk, hyk] }
  have hN : Group.IsSolvable N :=
    Group.isSolvable_of_ker_le_range Z.subtype projV (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)
  exact Group.isSolvable_of_ker_le_range N.subtype projK (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)

private lemma ce_fg : Group.FG CE := by
  classical
  let a : CE := ⟨Finsupp.single 0 1, 0, 0⟩
  let t : CE := ⟨0, 0, 1⟩
  refine ⟨⟨{a, t}, ?_⟩⟩
  rw [eq_top_iff]
  let S := Subgroup.closure (({a, t} : Finset CE) : Set CE)
  have ha : a ∈ S := Subgroup.subset_closure (by simp)
  have ht : t ∈ S := Subgroup.subset_closure (by simp)
  have ht_zpow : ∀ k : ℤ, (⟨0, 0, k⟩ : CE) ∈ S := by
    intro k
    have h : t ^ k = ⟨0, 0, k⟩ := by
      have hpos : ∀ n : ℕ, t ^ n = ⟨0, 0, n⟩ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, ih]
          apply ce_ext <;> simp [ce_mul_v, ce_mul_w, ce_mul_k, t, shiftV_zero, cocycle_zero_left]
      cases k with
      | ofNat n => simpa using hpos n
      | negSucc n =>
        rw [zpow_negSucc, hpos (n + 1)]
        apply ce_ext <;> simp [Inv.inv, shiftV_zero, cocycle_zero_left]
        omega
    rw [← h]
    exact S.zpow_mem ht k
  have hsingle_v : ∀ i : ℤ, (⟨Finsupp.single i 1, 0, 0⟩ : CE) ∈ S := by
    intro i
    have h : (⟨0, 0, i⟩ : CE) * a * (⟨0, 0, -i⟩ : CE) = ⟨Finsupp.single i 1, 0, 0⟩ := by
      apply ce_ext
      · simp [ce_mul_v, a, shiftV_single, shiftV_zero]
      · simp [ce_mul_w, a, shiftV_zero, cocycle_zero_left, cocycle_zero_right]
      · simp [ce_mul_k, a]
    rw [← h]
    exact S.mul_mem (S.mul_mem (ht_zpow i) ha) (ht_zpow (-i))
  have hsingle_w : ∀ d : ℕ, (⟨0, Finsupp.single d 1, 0⟩ : CE) ∈ S := by
    intro d
    let x : CE := ⟨Finsupp.single 0 1, 0, 0⟩
    let y : CE := ⟨Finsupp.single ((d : ℤ) + 1) 1, 0, 0⟩
    have hxy : (x * y) * (y * x)⁻¹ = ⟨0, Finsupp.single d 1, 0⟩ := by
      rw [mul_inv_eq_iff_eq_mul]
      apply ce_ext
      · simp [ce_mul_v, x, y, shiftV_zero_shift, add_comm]
      · simp only [ce_mul_w, x, y, shiftV_zero_shift, cocycle_single, cocycle_zero_left]
        have hlt : (0 : ℤ) < (d : ℤ) + 1 := by omega
        have hnlt : ¬ ((d : ℤ) + 1 < 0) := by omega
        simp [hlt, hnlt]
      · simp [ce_mul_k, x, y]
    rw [← hxy]
    exact S.mul_mem (S.mul_mem (hsingle_v 0) (hsingle_v ((d : ℤ) + 1)))
      (S.inv_mem (S.mul_mem (hsingle_v ((d : ℤ) + 1)) (hsingle_v 0)))
  have hw_all : ∀ w : ℕ →₀ ZMod 3, (⟨0, w, 0⟩ : CE) ∈ S := by
    intro w
    induction w using Finsupp.induction with
    | zero => exact S.one_mem
    | single_add d c w _ _ ih =>
      have hmul : (⟨0, Finsupp.single d c, 0⟩ : CE) * ⟨0, w, 0⟩ =
          ⟨0, Finsupp.single d c + w, 0⟩ := by
        apply ce_ext <;> simp [ce_mul_v, ce_mul_w, ce_mul_k, shiftV_zero_shift, cocycle_zero_left]
      rw [← hmul]
      refine S.mul_mem ?_ ih
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hc with rfl | rfl | rfl
      · rw [Finsupp.single_zero]; exact S.one_mem
      · exact hsingle_w d
      · have h2 : (⟨0, Finsupp.single d 1, 0⟩ : CE) * ⟨0, Finsupp.single d 1, 0⟩ =
            ⟨0, Finsupp.single d 2, 0⟩ := by
          apply ce_ext
          · simp [ce_mul_v, shiftV_zero_shift]
          · ext j
            simp only [ce_mul_w, shiftV_zero_shift, cocycle_zero_left, add_zero,
              ← Finsupp.single_add]
            rfl
          · simp [ce_mul_k]
        rw [← h2]
        exact S.mul_mem (hsingle_w d) (hsingle_w d)
  have hv_exists : ∀ v : ℤ →₀ ZMod 3, ∃ w : ℕ →₀ ZMod 3, (⟨v, w, 0⟩ : CE) ∈ S := by
    intro v
    induction v using Finsupp.induction with
    | zero => exact ⟨0, S.one_mem⟩
    | single_add i c v _ _ ih =>
      rcases ih with ⟨w, hw⟩
      have hsc : ∃ w₀ : ℕ →₀ ZMod 3, (⟨Finsupp.single i c, w₀, 0⟩ : CE) ∈ S := by
        have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hc with rfl | rfl | rfl
        · exact ⟨0, by rw [Finsupp.single_zero]; exact S.one_mem⟩
        · exact ⟨0, hsingle_v i⟩
        · refine ⟨cocycle (Finsupp.single i 1) (Finsupp.single i 1), ?_⟩
          have h2 : (⟨Finsupp.single i 1, 0, 0⟩ : CE) * ⟨Finsupp.single i 1, 0, 0⟩ =
              ⟨Finsupp.single i 2, cocycle (Finsupp.single i 1) (Finsupp.single i 1), 0⟩ := by
            apply ce_ext
            · ext j
              simp only [ce_mul_v, shiftV_zero_shift, ← Finsupp.single_add]
              rfl
            · simp [ce_mul_w, shiftV_zero_shift]
            · simp [ce_mul_k]
          rw [← h2]
          exact S.mul_mem (hsingle_v i) (hsingle_v i)
      rcases hsc with ⟨w₀, hw₀⟩
      refine ⟨w₀ + w + cocycle (Finsupp.single i c) v, ?_⟩
      have hmul : (⟨Finsupp.single i c, w₀, 0⟩ : CE) * ⟨v, w, 0⟩ =
          ⟨Finsupp.single i c + v, w₀ + w + cocycle (Finsupp.single i c) v, 0⟩ := by
        apply ce_ext <;> simp [ce_mul_v, ce_mul_w, ce_mul_k, shiftV_zero_shift]
      rw [← hmul]
      exact S.mul_mem hw₀ hw
  intro x _
  rcases hv_exists x.v with ⟨w₀, hw₀⟩
  have h1 : (⟨x.v, w₀, 0⟩ : CE) * ⟨0, x.w - w₀, 0⟩ * ⟨0, 0, x.k⟩ = x := by
    apply ce_ext
    · simp [ce_mul_v, shiftV_zero]
    · simp [ce_mul_w, shiftV_zero, cocycle_zero_right]
    · simp [ce_mul_k]
  rw [← h1]
  exact S.mul_mem (S.mul_mem hw₀ (hw_all (x.w - w₀))) (ht_zpow x.k)

private lemma ce_not_virtuallyCyclic : ¬ IsVirtuallyCyclic CE := by
  rintro ⟨H, hfin, hcyc⟩
  have : H.FiniteIndex := hfin
  have : Finite (CE ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨g, hg⟩ := hcyc
  by_cases hgk : g.1.k = 0
  · have hHfin : Finite H := by
      refine Finite.of_surjective (fun r : ZMod 3 => g ^ r.val) fun h => ?_
      obtain ⟨n, hn⟩ := hg h
      dsimp only at hn
      have h3 : g ^ (3 : ℤ) = 1 := by
        apply Subtype.ext
        simpa using ce_pow_three_of_k_zero hgk
      refine ⟨(n : ZMod 3), ?_⟩
      dsimp only
      rw [← hn]
      have hdiv : n = (n % 3) + 3 * (n / 3) := by omega
      have hmod : (n % 3).toNat = (n : ZMod 3).val := by
        have hlt : 0 ≤ n % 3 ∧ n % 3 < 3 :=
          ⟨Int.emod_nonneg n (by norm_num), Int.emod_lt_of_pos n (by norm_num)⟩
        have hval : ((n % 3).toNat : ZMod 3) = (n : ZMod 3) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hlt.1]
          exact ZMod.intCast_mod n 3
        rw [← hval, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      conv_rhs => rw [hdiv]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one, ← hmod,
        ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))]
    have hCEfin : Finite CE := by
      refine Finite.of_surjective (fun p : (CE ⧸ H) × H => Quotient.out p.1 * p.2.1) fun x => ?_
      have hmem : (Quotient.out (QuotientGroup.mk x : CE ⧸ H))⁻¹ * x ∈ H := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      exact ⟨(QuotientGroup.mk x, ⟨_, hmem⟩), mul_inv_cancel_left _ x⟩
    have : Infinite CE := ce_infinite
    exact not_finite CE
  · obtain ⟨i, j, hij, hEq⟩ :=
      Finite.exists_ne_map_eq_of_infinite
        (fun i : ℤ => (QuotientGroup.mk ⟨Finsupp.single i 1, 0, 0⟩ : CE ⧸ H))
    have hmem : (⟨Finsupp.single i 1, 0, 0⟩ : CE)⁻¹ * ⟨Finsupp.single j 1, 0, 0⟩ ∈ H := by
      rwa [QuotientGroup.eq] at hEq
    obtain ⟨n, hn⟩ := hg ⟨_, hmem⟩
    dsimp only at hn
    have hk : (g ^ n).1.k = 0 := by
      rw [hn]
      simp [ce_mul_k, ce_inv_k]
    have hgn : (g ^ n).1.k = n * g.1.k := by
      simpa using ce_zpow_k g.1 n
    have hn0 : n = 0 := by
      have : n * g.1.k = 0 := hgn.symm.trans hk
      exact (mul_eq_zero.mp this).resolve_right hgk
    rw [hn0, zpow_zero] at hn
    have hv : ((⟨Finsupp.single i 1, 0, 0⟩ : CE)⁻¹ * ⟨Finsupp.single j 1, 0, 0⟩).v = 0 := by
      have h1 : (⟨Finsupp.single i 1, 0, 0⟩ : CE)⁻¹ * ⟨Finsupp.single j 1, 0, 0⟩ = 1 :=
        congrArg Subtype.val hn.symm
      rw [h1]; rfl
    have hval := congrArg (fun f : ℤ →₀ ZMod 3 => f j) hv
    simp [ce_mul_v, Inv.inv, shiftV_zero_shift, hij.symm] at hval

private lemma no_ratSemidirect_embed (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (f : RatSemidirect m n hm hn →* CE) (hf : Function.Injective f) : False := by
  have hk_ne : ∀ y : RatSemidirect m n hm hn, y ≠ 1 → (f y).k ≠ 0 := by
    intro y hy hk0
    have h3 : f (y ^ 3) = 1 := by
      rw [map_pow]
      exact ce_pow_three_of_k_zero hk0
    have hy3 : y ^ 3 = 1 := hf (h3.trans (map_one f).symm)
    by_cases he : y.exp = 0
    · have hpow3 : (y ^ 3).coeff = 3 * y.coeff := by
        have h3' : y ^ 3 = y * y * y := by rw [pow_succ, pow_succ, pow_one]
        rw [h3']
        change (y.coeff + ((m : ℚ) / (n : ℚ)) ^ y.exp * y.coeff) +
          ((m : ℚ) / (n : ℚ)) ^ (y.exp + y.exp) * y.coeff = 3 * y.coeff
        simp [he]
        ring
      have hcoeff : y.coeff = 0 := by
        have h0 : (y ^ 3).coeff = 0 := congrArg RatSemidirect.coeff hy3
        linarith
      exact hy (rat_ext hcoeff he)
    · have hexp3 : (y ^ 3).exp = 3 * y.exp := by
        have h3' : y ^ 3 = y * y * y := by rw [pow_succ, pow_succ, pow_one]
        rw [h3']
        change y.exp + y.exp + y.exp = 3 * y.exp
        ring
      have h0 : (y ^ 3).exp = 0 := congrArg RatSemidirect.exp hy3
      omega
  let x₁ : RatSemidirect m n hm hn := ⟨1, ⟨1, 0, by simp⟩, 0⟩
  let x₂ : RatSemidirect m n hm hn := ⟨0, ⟨0, 0, by simp⟩, 1⟩
  have hx₁ : x₁ ≠ 1 := fun h => by
    have h' : (1 : ℚ) = 0 := congrArg RatSemidirect.coeff h
    norm_num at h'
  have hx₂ : x₂ ≠ 1 := fun h => by
    have h' : (1 : ℤ) = 0 := congrArg RatSemidirect.exp h
    omega
  let a := (f x₁).k
  let b := (f x₂).k
  have ha : a ≠ 0 := hk_ne x₁ hx₁
  let z := x₁ ^ b * x₂ ^ (-a)
  have hzk : (f z).k = 0 := by
    simp only [z, map_mul, map_zpow, ce_mul_k, ce_zpow_k]
    change b * a + -a * b = 0
    ring
  have hz1 : z = 1 := by
    by_contra hne
    exact hk_ne z hne hzk
  have hzexp : z.exp = -a := by
    let pExp : RatSemidirect m n hm hn →* Multiplicative ℤ :=
      { toFun := fun u => Multiplicative.ofAdd u.exp
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have h := congrArg Multiplicative.toAdd (map_mul pExp (x₁ ^ b) (x₂ ^ (-a)))
    rw [map_zpow, map_zpow] at h
    simpa [z, pExp, x₁, x₂, toAdd_zpow] using h
  have h0 : z.exp = 0 := congrArg RatSemidirect.exp hz1
  omega

private lemma no_lamplighter_embed (p : ℕ) (hp : Nat.Prime p)
    (f : Lamplighter p →* CE) (hf : Function.Injective f) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let b₀ : Lamplighter p := ⟨Finsupp.single 0 1, 0⟩
  let s : Lamplighter p := ⟨0, 1⟩
  have hb₀_pow : b₀ ^ p = 1 := by
    have hpow : ∀ n : ℕ, b₀ ^ n = ⟨Finsupp.single 0 (n : ZMod p), 0⟩ := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        apply lamp_ext
        · ext i
          change (0 : ℤ →₀ ZMod p) i = (Finsupp.single 0 ((0 : ℕ) : ZMod p)) i
          simp
        · rfl
      | succ n ih =>
        rw [pow_succ, ih]
        apply lamp_ext
        · ext i
          simp [HMul.hMul, Mul.mul, b₀, Finsupp.single_add]
        · simp [HMul.hMul, Mul.mul, b₀]
    rw [hpow p]
    apply lamp_ext
    · ext i
      change (Finsupp.single 0 (p : ZMod p)) i = (0 : ℤ →₀ ZMod p) i
      simp
    · rfl
  have hb₀_k : (f b₀).k = 0 := by
    have h := congrArg CE.k (by rw [← map_pow, hb₀_pow, map_one] : f b₀ ^ p = 1)
    rw [ce_pow_k, ce_one_k] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hs_k : (f s).k ≠ 0 := by
    intro hk0
    have h3 : f (s ^ 3) = 1 := by
      rw [map_pow]
      exact ce_pow_three_of_k_zero hk0
    have hs3 : s ^ 3 = 1 := hf (h3.trans (map_one f).symm)
    have hpos : (s ^ 3).pos = 3 := by
      rw [pow_succ, pow_succ, pow_one]
      rfl
    have h0 : (s ^ 3).pos = 0 := congrArg Lamplighter.pos hs3
    omega
  have hs_zpow : ∀ r : ℤ, s ^ r = ⟨0, r⟩ := by
    have hpos : ∀ n : ℕ, s ^ n = ⟨0, n⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ih]
        apply lamp_ext <;> simp [HMul.hMul, Mul.mul, s]
    intro r
    cases r with
    | ofNat n => simpa using hpos n
    | negSucc n =>
      rw [zpow_negSucc, hpos (n + 1)]
      apply lamp_ext
      · simp [Inv.inv]
      · simp [Inv.inv]; omega
  have hconj : ∀ r : ℤ, s ^ r * b₀ * (s ^ r)⁻¹ = ⟨Finsupp.single r 1, 0⟩ := by
    intro r
    rw [← zpow_neg, hs_zpow r, hs_zpow (-r)]
    apply lamp_ext
    · ext i
      simp only [HMul.hMul, Mul.mul, b₀, zero_add, add_zero, Finsupp.coe_add, Pi.add_apply,
        Finsupp.equivMapDomain_apply, Equiv.addRight_symm_apply, Finsupp.single_apply,
        Finsupp.coe_zero, Pi.zero_apply]
      have h : (0 : ℤ) = i + -r ↔ r = i := by omega
      simp [h]
    · simp [HMul.hMul, Mul.mul, b₀]
  have hv₀_ne : (f b₀).v ≠ 0 := by
    intro hv0
    have hcomm : f s * f b₀ = f b₀ * f s := by
      apply ce_ext
      · simp [ce_mul_v, hv0, hb₀_k, shiftV_zero, shiftV_zero_shift]
      · simp [ce_mul_w, hv0, hb₀_k, shiftV_zero, shiftV_zero_shift,
          cocycle_zero_left, cocycle_zero_right, add_comm]
      · simp [ce_mul_k, hb₀_k]
    have h1 : f (s ^ (1 : ℤ) * b₀ * (s ^ (1 : ℤ))⁻¹) = f b₀ := by
      simp [map_mul, map_inv, hcomm]
    have h2 : s ^ (1 : ℤ) * b₀ * (s ^ (1 : ℤ))⁻¹ = b₀ := hf h1
    rw [hconj 1] at h2
    have h3 := congrArg (fun u : Lamplighter p => u.lamps 1) h2
    simp [b₀] at h3
  have hsupp : (f b₀).v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv₀_ne
  let v₀ := (f b₀).v
  let a_min := v₀.support.min' hsupp
  let a_max := v₀.support.max' hsupp
  have hmin_le : ∀ i ∈ v₀.support, a_min ≤ i := fun i hi => Finset.min'_le _ i hi
  have hle_max : ∀ i ∈ v₀.support, i ≤ a_max := fun i hi => Finset.le_max' _ i hi
  have hmin_mem : a_min ∈ v₀.support := Finset.min'_mem _ hsupp
  have hmax_mem : a_max ∈ v₀.support := Finset.max'_mem _ hsupp
  have hmin_le_max : a_min ≤ a_max := hmin_le a_max hmax_mem
  let m := (f s).k
  let r : ℤ := if 0 < m then a_max - a_min + 1 else -(a_max - a_min + 1)
  have hrm : a_max - a_min < r * m := by
    by_cases hm : 0 < m
    · simp only [r, hm, ↓reduceIte]
      nlinarith
    · simp only [r, hm, ↓reduceIte]
      have hm' : m ≤ -1 := by omega
      nlinarith
  let b_r : Lamplighter p := s ^ r * b₀ * (s ^ r)⁻¹
  have hcomm_lamp : b₀ * b_r = b_r * b₀ := by
    dsimp only [b_r]
    rw [hconj r]
    apply lamp_ext
    · ext i
      simp [HMul.hMul, Mul.mul, b₀, add_comm]
    · simp [HMul.hMul, Mul.mul, b₀]
  have hfb_r_k : (f b_r).k = 0 := by
    simp [b_r, map_mul, map_inv, map_zpow, ce_mul_k, ce_inv_k, ce_zpow_k, hb₀_k]
  have hfb_r_v : (f b_r).v = shiftV (r * m) v₀ := by
    have h1 : f (s ^ r * b₀) = f b_r * f (s ^ r) := by
      rw [← map_mul]; simp [b_r]
    have hv1 := congrArg CE.v h1
    simp only [map_mul, map_zpow, ce_mul_v, ce_zpow_k, hfb_r_k, shiftV_zero_shift] at hv1
    have h2 : shiftV (r * m) v₀ + (f s ^ r).v = (f b_r).v + (f s ^ r).v := by
      rw [add_comm] at hv1; exact hv1
    exact (add_right_cancel h2).symm
  have hcomm_ce : f b₀ * f b_r = f b_r * f b₀ := by
    rw [← map_mul, ← map_mul, hcomm_lamp]
  have hw_eq := congrArg CE.w hcomm_ce
  simp only [ce_mul_w, hb₀_k, hfb_r_k, shiftV_zero_shift, hfb_r_v] at hw_eq
  have hcoc_eq : cocycle v₀ (shiftV (r * m) v₀) = cocycle (shiftV (r * m) v₀) v₀ := by
    have h1 : (f b₀).w + (f b_r).w + cocycle v₀ (shiftV (r * m) v₀) =
        (f b₀).w + (f b_r).w + cocycle (shiftV (r * m) v₀) v₀ := by
      rw [hw_eq]; abel
    exact add_left_cancel h1
  let d : ℕ := Int.toNat (a_max - a_min + r * m - 1)
  have hd : (d : ℤ) + 1 = a_max - a_min + r * m := by
    have : 0 ≤ a_max - a_min + r * m - 1 := by omega
    simp only [d, Int.toNat_of_nonneg this]
    omega
  have heval := congrArg (fun u : ℕ →₀ ZMod 3 => u d) hcoc_eq
  rw [cocycle_apply, cocycle_apply] at heval
  have hrhs : ∑ i ∈ (shiftV (r * m) v₀).support,
      shiftV (r * m) v₀ i * v₀ (i + (d : ℤ) + 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finsupp.mem_support_iff, shiftV_apply, ← Finsupp.mem_support_iff] at hi
    have h1 : a_min ≤ i - r * m := hmin_le (i - r * m) hi
    have h2 : a_max < i + (d : ℤ) + 1 := by omega
    have hnot : i + (d : ℤ) + 1 ∉ v₀.support := fun hmem =>
      not_le_of_gt h2 (hle_max _ hmem)
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  have hlhs : ∑ i ∈ v₀.support, v₀ i * shiftV (r * m) v₀ (i + (d : ℤ) + 1) =
      v₀ a_min * v₀ a_max := by
    rw [Finset.sum_eq_single a_min]
    · rw [shiftV_apply]
      have harg : a_min + (d : ℤ) + 1 - r * m = a_max := by omega
      rw [harg]
    · intro i hi hne
      rw [shiftV_apply]
      have h1 : a_min < i := lt_of_le_of_ne (hmin_le i hi) hne.symm
      have h2 : a_max < i + (d : ℤ) + 1 - r * m := by omega
      have hnot : i + (d : ℤ) + 1 - r * m ∉ v₀.support := fun hmem =>
        not_le_of_gt h2 (hle_max _ hmem)
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    · intro habs; exact (habs hmin_mem).elim
  rw [hlhs, hrhs] at heval
  have h1 : v₀ a_min ≠ 0 := Finsupp.mem_support_iff.mp hmin_mem
  have h2 : v₀ a_max ≠ 0 := Finsupp.mem_support_iff.mp hmax_mem
  exact mul_ne_zero h1 h2 heval

end

end OMA.S_mo_375451_Proof

open OMA.S_mo_375451 OMA.S_mo_375451_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_375451.main := by
  intro h
  rcases h CE ce_infinite ce_isSolvable ce_fg ce_not_virtuallyCyclic with
    ⟨m, n, hm, hn, f, hf⟩ | ⟨p, hp, f, hf⟩
  · exact no_ratSemidirect_embed m n hm hn f hf
  · exact no_lamplighter_embed p hp f hf
