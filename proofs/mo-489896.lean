import OMAStatements.S_mo_489896
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.Helper_mo_489896

private theorem base : type_of% (OMA.S_mo_489896.main.1) := by
  intro k C b
  have hoff (m : ℕ) : b (2 * m) = 0 := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x
    have h : ¬ Even (2 * m + 1) := (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)
    change Submodule.Quotient.mk ((if Even (2 * m + 1) then (1 : ℤ) else 0) * x) = 0
    simp [h]
  have hon (m : ℕ) (x : ℤ) :
      b (2 * m + 1) (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
    have h : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    change Submodule.Quotient.mk ((if Even (2 * m + 1 + 1) then (1 : ℤ) else 0) * x) = _
    simp [h]
  have heven (n : ℕ) (h : Even n) :
      LinearMap.range ((1 - (-1 : ℤ) ^ n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) = ⊥ := by
    simp [h.neg_one_pow]
  have hdiv (x : ℤ) :
      (Submodule.Quotient.mk x : C (2 * k + 1)) = 0 ↔ ∃ y : ℤ, 2 * y = x := by
    have h : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    change x ∈ LinearMap.range ((1 - (-1 : ℤ) ^ (2 * k + 1)) •
      (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ↔ _
    norm_num [h.neg_one_pow, LinearMap.mem_range]
  have hsurj : Function.Surjective (b (2 * k + 1)) := by
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    exact fun x => ⟨Submodule.Quotient.mk x, hon k x⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.range_eq_top.mpr hsurj, Submodule.comap_top]
    exact ⟨{ toFun := fun _ => PUnit.unit
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => rfl }⟩
  · let K := LinearMap.ker (b (2 * k + 1))
    have hbot : (LinearMap.range (b (2 * k + 2))).comap K.subtype = ⊥ := by
      have hh : b (2 * k + 2) = 0 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega]
        exact hoff (k + 1)
      simp [hh]
    have hE := heven (2 * k + 1 + 1) ⟨k + 1, by omega⟩
    let e : C (2 * k + 1 + 1) ≃ₗ[ℤ] ℤ := Submodule.quotEquivOfEqBot _ hE
    let f : ℤ →+ K :=
      { toFun := fun y => ⟨Submodule.Quotient.mk (2 * y),
          LinearMap.mem_ker.mpr ((hon k (2 * y)).trans ((hdiv _).2 ⟨y, rfl⟩))⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := by
          intro a b
          apply Subtype.ext
          change Submodule.Quotient.mk (2 * (a + b)) =
            Submodule.Quotient.mk (2 * a) + Submodule.Quotient.mk (2 * b)
          rw [mul_add, Submodule.Quotient.mk_add] }
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have hh := congrArg (fun z : K => e z.1) hab
        change 2 * a = 2 * b at hh
        omega
      · rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change b (2 * k + 1) (Submodule.Quotient.mk x) = 0 at hq
        rw [hon] at hq
        obtain ⟨y, hy⟩ := (hdiv x).1 hq
        exact ⟨y, Subtype.ext (congrArg Submodule.Quotient.mk hy)⟩
    exact ⟨(Submodule.quotEquivOfEqBot _ hbot).toAddEquiv.trans
      (AddEquiv.ofBijective f hf).symm⟩
  · have hb : b 0 = 0 := hoff 0
    have hr : LinearMap.range (b 0) = ⊥ := by simp [hb]
    exact ⟨(Submodule.quotEquivOfEqBot _ hr).toAddEquiv.trans
      (Submodule.quotEquivOfEqBot _ (heven 0 (by decide))).toAddEquiv⟩

private def sign (n : ℕ) : ℤ := (-1) ^ n

private lemma sign_sq (n : ℕ) : sign n * sign n = 1 := by
  rcases neg_one_pow_eq_or (R := ℤ) n with h | h <;> simp [sign, h]

private lemma sign_last (n : ℕ) : sign n ^ n = sign n := by
  by_cases hn : Even n
  · simp [sign, hn.neg_one_pow]
  · have h := Nat.not_even_iff_odd.mp hn
    simp [sign, h.neg_one_pow]

private def pred (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun j := ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun j := ⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv j := Fin.ext (by
    change ((j.1 + n) % (n + 1) + 1) % (n + 1) = j.1
    rw [Nat.mod_add_mod, show j.1 + n + 1 = j.1 + 1 * (n + 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2])
  right_inv j := Fin.ext (by
    change ((j.1 + 1) % (n + 1) + n) % (n + 1) = j.1
    rw [Nat.mod_add_mod, show j.1 + 1 + n = j.1 + 1 * (n + 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2])

private def rot (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun x j := sign n * x (pred n j)
  map_add' x y := by funext j; simp [mul_add]
  map_smul' r x := by funext j; simp [mul_left_comm]

private def coord (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ j : Fin (n + 1), sign n ^ j.1 * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma coord_single (n : ℕ) (j : Fin (n + 1)) (a : ℤ) :
    coord n (Pi.single j a) = sign n ^ j.1 * a := by
  classical
  unfold coord
  change (∑ i : Fin (n + 1), sign n ^ i.1 * (Pi.single j a : Fin (n + 1) → ℤ) i) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private lemma coord_rot (n : ℕ) (x : Fin (n + 1) → ℤ) : coord n (rot n x) = coord n x := by
  change (∑ j : Fin (n + 1), sign n ^ j.1 * (sign n * x (pred n j))) =
    ∑ j : Fin (n + 1), sign n ^ j.1 * x j
  apply Fintype.sum_equiv (pred n)
  intro j
  rw [← mul_assoc]
  congr 1
  change sign n ^ j.1 * sign n = sign n ^ ((j.1 + n) % (n + 1))
  by_cases hj : j.1 = 0
  · simp [hj, Nat.mod_eq_of_lt (Nat.lt_succ_self n), sign_last]
  · have hm : (j.1 + n) % (n + 1) = j.1 - 1 := by
      rw [show j.1 + n = (j.1 - 1) + 1 * (n + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show j.1 = (j.1 - 1) + 1 by omega, pow_succ, mul_assoc, sign_sq, mul_one]
    congr 1

private abbrev relations (n : ℕ) := LinearMap.range (LinearMap.id - rot n)

private abbrev coinv (n : ℕ) := (Fin (n + 1) → ℤ) ⧸ relations n

private lemma relations_eq_ker (n : ℕ) : relations n = LinearMap.ker (coord n) := by
  let q := (relations n).mkQ
  have hrel (x : Fin (n + 1) → ℤ) : q (rot n x) = q x := by
    have hz : q (x - rot n x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hz)).symm
  have hstep (i : ℕ) (hi : i + 1 < n + 1) (a : ℤ) :
      rot n (Pi.single (⟨i, by omega⟩ : Fin (n + 1)) a) =
        sign n • Pi.single (⟨i + 1, hi⟩ : Fin (n + 1)) a := by
    have he : (pred n).symm ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    funext j
    change sign n * (Pi.single ⟨i, by omega⟩ a : Fin (n + 1) → ℤ) (pred n j) =
      sign n * (Pi.single ⟨i + 1, hi⟩ a : Fin (n + 1) → ℤ) j
    have heq : pred n j = ⟨i, by omega⟩ ↔ j = ⟨i + 1, hi⟩ := by
      rw [← he, Equiv.eq_symm_apply]
    simp only [Pi.single_apply, heq]
  have hsingle (i : ℕ) (hi : i < n + 1) (a : ℤ) :
      q (Pi.single (⟨i, hi⟩ : Fin (n + 1)) a) =
        (sign n ^ i * a) • q (Pi.single (0 : Fin (n + 1)) 1) := by
    induction i with
    | zero =>
      have h : (Pi.single (⟨0, hi⟩ : Fin (n + 1)) a : Fin (n + 1) → ℤ) =
          a • Pi.single 0 1 := by
        rw [← Pi.single_smul]
        simp
      rw [h, map_smul, pow_zero, one_mul]
    | succ i ih =>
      have hh := hrel (Pi.single (⟨i, by omega⟩ : Fin (n + 1)) a)
      rw [hstep i hi, map_smul, ih (by omega)] at hh
      calc
        q (Pi.single (⟨i + 1, hi⟩ : Fin (n + 1)) a) =
            sign n • (sign n • q (Pi.single (⟨i + 1, hi⟩ : Fin (n + 1)) a)) := by
              rw [smul_smul, sign_sq, one_smul]
        _ = _ := by
          rw [hh, smul_smul, pow_succ]
          congr 1
          ring
  let f : ℤ →ₗ[ℤ] coinv n := LinearMap.toSpanSingleton ℤ _ (q (Pi.single 0 1))
  have hq : q = f.comp (coord n) := by
    apply LinearMap.pi_ext
    intro j a
    rw [LinearMap.comp_apply, coord_single]
    exact hsingle j.1 j.2 a
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    simp [coord_rot]
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero (p := relations n)).mp
    change q x = 0
    rw [hq, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

private def oddIndicator (n : ℕ) : ℤ := if Even n then 0 else 1

private lemma indicator_diff (n : ℕ) : oddIndicator (n + 1) - oddIndicator n = sign n := by
  by_cases hn : Even n
  · simp [oddIndicator, Nat.even_add_one, hn, sign, hn.neg_one_pow]
  · simp [oddIndicator, Nat.even_add_one, hn, sign,
      (Nat.not_even_iff_odd.mp hn).neg_one_pow]

private lemma sign_sum (m : ℕ) : (∑ i ∈ Finset.range m, sign i) = oddIndicator m := by
  induction m with
  | zero => simp [oddIndicator]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← indicator_diff]
    ring

private lemma prefix_sum (m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Finset.range n, if i < m then sign i else 0) = oddIndicator m := by
  rw [← Finset.sum_filter]
  have h : (Finset.range n).filter (· < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, sign_sum]

private def rawValue (n : ℕ) (x : Fin (n + 2) → ℤ) (j : Fin (n + 1)) : ℤ :=
  (∑ i : Fin (n + 2),
    ((-1 : ℤ) ^ i.1 *
      (if i.1 < j.1 + 1 then
        (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
       else 0) +
     (-1 : ℤ) ^ i.1 *
      (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
  (-1 : ℤ) ^ (n + 1) *
    (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + x ⟨n + 1, Nat.lt_succ_self _⟩
     else x ⟨j.1, by omega⟩)

private lemma rawValue_eq (n : ℕ) (x : Fin (n + 2) → ℤ) (j : Fin (n + 1)) :
    rawValue n x j = oddIndicator (j.1 + 1) * x ⟨j.1 + 1, by omega⟩ +
      (oddIndicator n - oddIndicator j.1) * x ⟨j.1, by omega⟩ +
      (if j = 0 then sign (n + 1) * x (Fin.last (n + 1)) else 0) := by
  let a := x ⟨j.1, by omega⟩
  let b := x ⟨j.1 + 1, by omega⟩
  let c := x (Fin.last (n + 1))
  have hs₁ :
      (∑ i ∈ Finset.range (n + 2), sign i * (if i < j.1 + 1 then b else 0)) =
        oddIndicator (j.1 + 1) * b := by
    rw [← prefix_sum (j.1 + 1) (n + 2) (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hs₂ :
      (∑ i ∈ Finset.range (n + 2), sign i * (if j.1 ≤ i ∧ i < n + 1 then a else 0)) =
        (oddIndicator (n + 1) - oddIndicator j.1) * a := by
    rw [← prefix_sum (n + 1) (n + 2) (by omega),
      ← prefix_sum j.1 (n + 2) (by omega), ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i < j.1
    · have h' : i < n + 1 := by omega
      simp [h, h', Nat.not_le.mpr h]
    · have h' : j.1 ≤ i := by omega
      by_cases h'' : i < n + 1 <;> simp [h, h', h'']
  unfold rawValue
  simp only [dif_pos (show j.1 + 1 < n + 2 by omega), Finset.sum_add_distrib]
  change ((∑ i : Fin (n + 2), sign i.1 * (if i.1 < j.1 + 1 then b else 0)) +
      (∑ i : Fin (n + 2), sign i.1 * (if j.1 ≤ i.1 ∧ i.1 < n + 1 then a else 0))) +
    sign (n + 1) * (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + c else a) =
      oddIndicator (j.1 + 1) * b + (oddIndicator n - oddIndicator j.1) * a +
        (if j = 0 then sign (n + 1) * c else 0)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => sign i * (if i < j.1 + 1 then b else 0)),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => sign i * (if j.1 ≤ i ∧ i < n + 1 then a else 0)),
    hs₁, hs₂]
  have hsign : sign (n + 1) = oddIndicator n - oddIndicator (n + 1) := by
    rw [show n + 1 = n.succ by rfl, sign, pow_succ]
    change sign n * (-1) = _
    rw [← indicator_diff n]
    ring
  by_cases hj : j = 0
  · subst j
    simp only [Fin.val_zero, if_true]
    change _ + sign (n + 1) * (a + c) = _
    rw [hsign]
    ring
  · have hj' : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    rw [if_neg hj, if_neg hj', hsign]
    ring

private lemma telescoping (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma coord_raw (n : ℕ) (x : Fin (n + 2) → ℤ) (v : Fin (n + 1) → ℤ)
    (hv : ∀ j, v j = rawValue n x j) :
    coord n v = oddIndicator n * coord (n + 1) x := by
  let y (i : ℕ) := if h : i < n + 2 then x ⟨i, h⟩ else 0
  let f (i : ℕ) := oddIndicator i * y i
  have hf : (∑ j : Fin (n + 1), (f (j.1 + 1) - f j.1)) = f (n + 1) - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + 1) - f j), telescoping]
  have hy (j : ℕ) (hj : j < n + 2) : y j = x ⟨j, hj⟩ := dif_pos hj
  have hyLast : y (n + 1) = x (Fin.last (n + 1)) := hy _ _
  have hzero : f 0 = 0 := by simp [f, oddIndicator]
  have hsplit : (∑ j : Fin (n + 1), y j.1) + y (n + 1) = ∑ j : Fin (n + 2), x j := by
    rw [Fin.sum_univ_castSucc x, hyLast]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hy _ _
  have hterm (j : Fin (n + 1)) :
      sign n ^ j.1 * v j = oddIndicator n * y j.1 + (f (j.1 + 1) - f j.1) +
        (if j = 0 then sign (n + 1) * y (n + 1) else 0) := by
    rw [hv, rawValue_eq, ← hyLast, ← hy (j.1 + 1) (by omega), ← hy j.1 (by omega)]
    by_cases hj : Even j.1
    · by_cases hn : Even n <;>
        simp [f, oddIndicator, sign, neg_one_pow_eq_ite, Nat.even_add_one, hn, hj]
      ring
    · have hj0 : j ≠ 0 := fun h => hj (by simp [h])
      by_cases hn : Even n <;>
        simp [f, oddIndicator, sign, neg_one_pow_eq_ite, Nat.even_add_one, hn, hj, hj0]
  change (∑ j : Fin (n + 1), sign n ^ j.1 * v j) =
    oddIndicator n * ∑ j : Fin (n + 2), sign (n + 1) ^ j.1 * x j
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hzero,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, sub_zero, f]
  by_cases hn : Even n
  · simp [oddIndicator, sign, neg_one_pow_eq_ite, Nat.even_add_one, hn]
  · have hs : sign (n + 1) = 1 := (Nat.even_add_one.mpr hn).neg_one_pow
    simpa [oddIndicator, Nat.even_add_one, hn, hs] using hsplit

private theorem weight : type_of% (OMA.S_mo_489896.main.2.1) := by
  intro t C raw
  have hraw (n : ℕ) (x : Fin (n + 2) → ℤ) :
      coord n (raw n x) = oddIndicator n * coord (n + 1) x :=
    coord_raw n x (raw n x) fun _ => rfl
  let d (n : ℕ) : C (n + 1) →ₗ[ℤ] C n :=
    (relations (n + 1)).liftQ ((relations n).mkQ.comp (raw n)) (by
      intro x hx
      change ((relations n).mkQ (raw n x)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, relations_eq_ker,
        LinearMap.mem_ker, hraw]
      rw [relations_eq_ker, LinearMap.mem_ker] at hx
      simp [hx])
  let e (n : ℕ) : C n ≃ₗ[ℤ] ℤ :=
    (Submodule.quotEquivOfEq _ _ (relations_eq_ker n)).trans
      ((coord n).quotKerEquivOfSurjective (by
        intro a
        exact ⟨Pi.single 0 a, by simp [coord_single]⟩))
  have hd (n : ℕ) (x : Fin (n + 2) → ℤ) :
      d n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (raw n x) := rfl
  have he (n : ℕ) (x : Fin (n + 1) → ℤ) :
      e n (Submodule.Quotient.mk x) = coord n x := rfl
  have hde (n : ℕ) (q : C (n + 1)) :
      e n (d n q) = oddIndicator n * e (n + 1) q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (relations (n + 1)) q
    change e n (d n (Submodule.Quotient.mk x)) =
      oddIndicator n * e (n + 1) (Submodule.Quotient.mk x)
    rw [hd, he, he, hraw]
  have hoff (n : ℕ) (hn : Even n) : d n = 0 := by
    apply LinearMap.ext
    intro q
    apply (e n).injective
    simp [hde, oddIndicator, hn]
  have hon (n : ℕ) (hn : ¬ Even n) (q : C (n + 1)) :
      e n (d n q) = e (n + 1) q := by simp [hde, oddIndicator, hn]
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · intro n q
    by_cases hn : Even n
    · simp [hoff n hn]
    · simp [hoff (n + 1) (Nat.even_add_one.mpr hn)]
  · have hr : LinearMap.range (d 0) = ⊥ := by simp [hoff 0 (by decide)]
    exact ⟨(Submodule.quotEquivOfEqBot _ hr).toAddEquiv.trans (e 0).toAddEquiv⟩
  · intro n
    by_cases hn : Even n
    · have hn' : ¬ Even (n + 1) := fun h => (Nat.even_add_one.mp h) hn
      have hs : Function.Surjective (d (n + 1)) := by
        intro q
        refine ⟨(e (n + 2)).symm (e (n + 1) q), (e (n + 1)).injective ?_⟩
        rw [hon (n + 1) hn', LinearEquiv.apply_symm_apply]
      rw [LinearMap.range_eq_top.mpr hs, Submodule.comap_top]
      infer_instance
    · have hi : Function.Injective (d n) := by
        intro q q' h
        apply (e (n + 1)).injective
        rw [← hon n hn q, ← hon n hn q', h]
      have : Subsingleton ↥(LinearMap.ker (d n)) := by
        rw [LinearMap.ker_eq_bot.mpr hi]
        infer_instance
      infer_instance

private theorem dual : type_of% (OMA.S_mo_489896.main.2.2) := by
  intro t C b d
  have hb (x : Fin 2 × Fin 2 → ℤ) : b x = 0 := by
    funext a
    change (if a = 0 then x (0, 0) - x (0, 0)
      else x (0, 1) + x (1, 0) - (x (1, 0) + x (0, 1))) = 0
    split_ifs <;> ring
  have hb' : b = 0 := LinearMap.ext hb
  refine ⟨hb, ⟨(Submodule.quotEquivOfEqBot _ (by simp [hb'])).toAddEquiv⟩, ?_⟩
  let f : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 :=
    { toFun := fun x => (x (1, 1) : ZMod 2)
      map_add' := by simp
      map_smul' := by simp }
  have even_cast (a : ℤ) : ((2 * a : ℤ) : ZMod 2) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [Int.cast_mul, Int.cast_ofNat, hz, zero_mul]
  let g : C →ₗ[ℤ] ZMod 2 := Submodule.liftQ _ f (by
    rintro _ ⟨x, rfl⟩
    change ((x (1, 1) - -x (1, 1) : ℤ) : ZMod 2) = 0
    rw [show x (1, 1) - -x (1, 1) = 2 * x (1, 1) by ring]
    exact even_cast _)
  let h : (C ⧸ LinearMap.range ((Submodule.mkQ _).comp d)) →ₗ[ℤ] ZMod 2 :=
    Submodule.liftQ _ g (by
      rintro _ ⟨x, rfl⟩
      change ((x (0, 1, 1) + x (1, 0, 1) - (x (1, 0, 1) + x (1, 1, 0)) +
        (x (0, 1, 1) + x (1, 1, 0)) : ℤ) : ZMod 2) = 0
      convert even_cast (x (0, 1, 1)) using 2
      ring)
  have hmk (x : Fin 2 × Fin 2 → ℤ) :
      h (Submodule.Quotient.mk (Submodule.Quotient.mk x)) = (x (1, 1) : ZMod 2) := rfl
  have hs : Function.Surjective h := by
    intro c
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk (fun _ => (c.val : ℤ))), ?_⟩
    rw [hmk, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hi : Function.Injective h := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ v
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mkQ_apply, hmk] at hu
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ x (1, 1) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x (1, 1)) 2).mp hu
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let z : Fin 2 × Fin 2 × Fin 2 → ℤ := fun p =>
      if p = (0, 0, 0) then x (0, 0)
      else if p = (0, 0, 1) then x (1, 0) - x (0, 1) else 0
    let y : Fin 2 × Fin 2 → ℤ := fun p =>
      if p = (0, 1) then x (0, 1) else if p = (1, 1) then a else 0
    refine ⟨z, ?_⟩
    change Submodule.Quotient.mk (d z) = Submodule.Quotient.mk x
    rw [eq_comm, Submodule.Quotient.eq]
    refine ⟨y, ?_⟩
    funext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [LinearMap.sub_apply, t, d, z, y, ha]
    all_goals ring
  exact ⟨AddEquiv.ofBijective h.toAddMonoidHom ⟨hi, hs⟩⟩

end OMA.Helper_mo_489896

theorem OMA.solution : type_of% @OMA.S_mo_489896.main :=
  ⟨OMA.Helper_mo_489896.base, OMA.Helper_mo_489896.weight, OMA.Helper_mo_489896.dual⟩
