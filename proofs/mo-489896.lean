import OMAStatements.S_mo_489896
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_489896
open scoped BigOperators

namespace OMA.P_mo_489896

abbrev sign (n : ℕ) : ℤ := (-1) ^ n

lemma sign_even {n : ℕ} (h : Even n) : sign n = 1 := by
  exact h.neg_one_pow

lemma sign_odd {n : ℕ} (h : ¬ Even n) : sign n = -1 := by
  exact (Nat.not_even_iff_odd.mp h).neg_one_pow

def par (n : ℕ) : ℤ := if Even n then 0 else 1

lemma par_succ (n : ℕ) : par (n + 1) = 1 - par n := by
  simp only [par, Nat.even_add_one]
  split_ifs <;> norm_num

lemma par_sign (n : ℕ) : par n + sign n = 1 - par n := by
  by_cases h : Even n
  · simp [par, h, sign_even h]
  · simp [par, h, sign_odd h]

lemma sum_prefix (m k : ℕ) (h : k ≤ m) :
    (∑ i : Fin m, if i.val < k then sign i.val else 0) = par k := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then sign i else 0) m]
  calc
    _ = ∑ i ∈ Finset.range k, sign i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    _ = _ := by rw [← Fin.sum_univ_eq_sum_range sign k]; exact Fin.sum_neg_one_pow ℤ k

lemma sum_segment (m j k : ℕ) (hjk : j ≤ k) (hk : k ≤ m) :
    (∑ i : Fin m, if j ≤ i.val ∧ i.val < k then sign i.val else 0) = par k - par j := by
  rw [← sum_prefix m k hk, ← sum_prefix m j (hjk.trans hk), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

abbrev R (n : ℕ) : Submodule ℤ ℤ :=
  LinearMap.range ((1 - sign n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

lemma R_even {n : ℕ} (h : Even n) : R n = ⊥ := by
  simp [R, sign_even h]

lemma R_odd {n : ℕ} (h : ¬ Even n) (x : ℤ) : x ∈ R n ↔ 2 ∣ x := by
  simp [R, sign_odd h, LinearMap.mem_range, dvd_def, eq_comm]

lemma homology_trivial {K A B D : Type*} [Ring K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : D →ₗ[K] A)
    (h : LinearMap.ker f ≤ LinearMap.range g) :
    Subsingleton (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype) :=
  Submodule.Quotient.subsingleton_iff.mpr (top_unique fun x _ => h x.property)

lemma wt_mul (n j : ℕ) : sign n ^ j * (1 - par j) = 1 - par j := by
  by_cases h : Even j
  · rcases neg_one_pow_eq_or ℤ n with hn | hn <;>
      simp [par, h, sign, hn, h.neg_one_pow]
  · simp [par, h]

def weight (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ j, sign n ^ j.val * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

lemma weight_single (n : ℕ) (j : Fin (n + 1)) (z : ℤ) :
    weight n (Pi.single j z) = sign n ^ j.val * z := by
  change (∑ i, sign n ^ i.val * (Pi.single j z : Fin (n+1) → ℤ) i) = _
  simp [Pi.single_apply, mul_ite]

lemma pow_cycle (n : ℕ) : sign n ^ (n + 1) = 1 := by
  by_cases h : Even n
  · simp [sign_even h]
  · rw [sign_odd h]
    exact (Nat.even_add_one.mpr h).neg_one_pow

lemma shift_single (n : ℕ) (t : (Fin (n+1) → ℤ) →ₗ[ℤ] (Fin (n+1) → ℤ))
    (ht : ∀ x j, t x j = sign n * x ⟨(j.val+n)%(n+1), Nat.mod_lt _ (by omega)⟩)
    (j : Fin (n+1)) (z : ℤ) :
    t (Pi.single j z) = Pi.single (j + 1) (sign n * z) := by
  funext i
  rw [ht]
  simp only [Pi.single_apply]
  have he : (⟨(i.val+n)%(n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) = j ↔ i = j + 1 := by
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod_mod]
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n < n+1)]
      by_cases h : j.val = n
      · rw [h, Nat.mod_self]
        simp
      · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n+1)]
        omega
    · have heq : i.val + n = i.val - 1 + (n+1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n+1)]
      by_cases h : j.val = n
      · rw [h, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n+1)]
        omega
  simp only [he, mul_ite, mul_zero]

lemma quotient_weight (n : ℕ) (t : (Fin (n+1) → ℤ) →ₗ[ℤ] (Fin (n+1) → ℤ))
    (ht : ∀ x j, t x j = sign n * x ⟨(j.val+n)%(n+1), Nat.mod_lt _ (by omega)⟩) :
    LinearMap.range (LinearMap.id - t) = LinearMap.ker (weight n) := by
  let p := LinearMap.range (LinearMap.id - t)
  have shift (x : Fin (n+1) → ℤ) : p.mkQ x = p.mkQ (t x) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  refine le_antisymm ?_ ?_
  · have hmap : (weight n).comp t = weight n := by
      apply LinearMap.pi_ext
      intro j z
      simp only [LinearMap.comp_apply, shift_single n t ht, weight_single]
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      by_cases h : j.val + 1 < n + 1
      · rw [Nat.mod_eq_of_lt h, pow_succ]
        have hs : sign n * sign n = 1 := by
          simp [sign, ← pow_add, ← two_mul, pow_mul]
        linear_combination (sign n ^ j.val * z) * hs
      · have hj : j.val + 1 = n + 1 := by omega
        rw [hj, Nat.mod_self, pow_zero, one_mul]
        have hs := pow_cycle n
        rw [← hj, pow_succ] at hs
        by_cases hn : Even n
        · simp [sign_even hn]
        · rw [sign_odd hn] at hs ⊢
          linear_combination z * hs
    rintro x ⟨y, rfl⟩
    change weight n (y - t y) = 0
    rw [map_sub, ← LinearMap.comp_apply, hmap, sub_self]
  · have hsingle (a : ℕ) (ha : a < n + 1) (z : ℤ) :
        p.mkQ (Pi.single ⟨a, ha⟩ z) =
          p.mkQ (Pi.single (0 : Fin (n+1)) (sign n ^ a * z)) := by
      induction a generalizing z with
      | zero => simp
      | succ a ih =>
        have ha' : a < n + 1 := by omega
        have hidx : (⟨a, ha'⟩ : Fin (n+1)) + 1 = ⟨a+1, ha⟩ := by
          simp [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt ha]
        have hs : sign n * sign n = 1 := by simp [sign, ← pow_add, ← two_mul, pow_mul]
        calc
          _ = p.mkQ (t (Pi.single ⟨a, ha'⟩ (sign n * z))) := by
            rw [shift_single n t ht, hidx, ← mul_assoc, hs, one_mul]
          _ = _ := by rw [← shift, ih ha' (sign n * z), pow_succ, mul_assoc]
    have hmap : p.mkQ = (p.mkQ.comp (LinearMap.single ℤ (fun _ : Fin (n+1) => ℤ) 0)).comp
        (weight n) := by
      apply LinearMap.pi_ext
      intro j z
      exact (hsingle j.val j.isLt z).trans (by simp [weight_single])
    intro x hx
    have hh := DFunLike.congr_fun hmap x
    simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero] at hh
    change (Submodule.Quotient.mk x : _ ⧸ p) = 0 at hh
    rwa [Submodule.Quotient.mk_eq_zero] at hh

end OMA.P_mo_489896

open OMA.P_mo_489896

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_489896.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k C b
    have zero_d (n : ℕ) (h : ¬ Even (n + 1)) : b n = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := (R (n+1)).mkQ_surjective x
      change (R n).mkQ ((if Even (n+1) then (1 : ℤ) else 0) * z) = 0
      simp [h]
    have even_d (n : ℕ) (h : Even (n + 1)) (z : ℤ) :
        b n ((R (n+1)).mkQ z) = (R n).mkQ z := by
      change (R n).mkQ ((if Even (n+1) then (1 : ℤ) else 0) * z) = _
      simp [h]
    have odd₁ : ¬ Even (2*k+1) := by rw [Nat.even_iff]; omega
    have even₂ : Even (2*k+1+1) := by rw [Nat.even_iff]; omega
    have odd₂ : ¬ Even (2*k+2+1) := by rw [Nat.even_iff]; omega
    have zb := zero_d (2*k) odd₁
    have zc := zero_d (2*k+2) odd₂
    have sur : Function.Surjective (b (2*k+1)) := by
      intro y
      obtain ⟨z, rfl⟩ := (R (2*k+1)).mkQ_surjective y
      exact ⟨_, even_d _ even₂ z⟩
    letI := homology_trivial (b (2*k)) (b (2*k+1))
      (by rw [LinearMap.range_eq_top.mpr sur]; exact le_top)
    refine ⟨⟨AddEquiv.ofBijective (0 : _ →+ PUnit) ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, rfl⟩⟩⟩, ?_, ?_⟩
    · let e : ℤ →ₗ[ℤ] LinearMap.ker (b (2*k+1)) :=
        (((R (2*k+1+1)).mkQ).comp ((2 : ℤ) • LinearMap.id)).codRestrict _ fun z => by
          change b (2*k+1) ((R (2*k+1+1)).mkQ (2*z)) = 0
          rw [even_d _ even₂, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            R_odd odd₁]
          exact dvd_mul_right _ _
      have he (z : ℤ) : (e z : C (2*k+1+1)) = (R (2*k+1+1)).mkQ (2*z) := rfl
      have bij : Function.Bijective e := by
        constructor
        · intro x y h
          have hh : (e x).val = (e y).val := congrArg Subtype.val h
          rw [he, he] at hh
          have hj := congrArg ((R (2*k+1+1)).quotEquivOfEqBot (R_even even₂)) hh
          simp [Submodule.mkQ_apply] at hj
          omega
        · intro y
          obtain ⟨z, hz⟩ := (R (2*k+1+1)).mkQ_surjective y.val
          have h := y.property
          change b (2*k+1) y.val = 0 at h
          rw [← hz, even_d _ even₂, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            R_odd odd₁] at h
          obtain ⟨u, rfl⟩ := h
          exact ⟨u, Subtype.ext ((he u).trans hz)⟩
      have hp : (LinearMap.range (b (2*k+2))).comap (LinearMap.ker (b (2*k+1))).subtype = ⊥ := by
        simp [zc]
      exact ⟨((Submodule.quotEquivOfEqBot _ hp).trans (LinearEquiv.ofBijective e bij).symm).toAddEquiv⟩
    · have hz : LinearMap.range (b 0) = ⊥ := by rw [zero_d 0 (by decide), LinearMap.range_zero]
      exact ⟨((Submodule.quotEquivOfEqBot _ hz).trans
        ((R 0).quotEquivOfEqBot (R_even (by decide)))).toAddEquiv⟩
  · intro t C B
    have ht n x j : t n x j = sign n * x ⟨(j.val+n)%(n+1), Nat.mod_lt _ (by omega)⟩ := rfl
    have hk n := quotient_weight n (t n) (ht n)
    have ws (n : ℕ) : Function.Surjective (weight n) := fun z =>
      ⟨Pi.single 0 z, by simp [weight_single]⟩
    let E (n : ℕ) : C n ≃ₗ[ℤ] ℤ :=
      (Submodule.quotEquivOfEq _ _ (hk n)).trans
        ((weight n).quotKerEquivOfSurjective (ws n))
    have hE (n : ℕ) (x : Fin (n+1) → ℤ) : E n (Submodule.Quotient.mk x) = weight n x := by
      change (weight n).quotKerEquivOfSurjective (ws n) (Submodule.Quotient.mk x) = _
      exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
    have calcB (n : ℕ) (x : Fin (n+2) → ℤ) (j : Fin (n+1)) :
        B n x j = (1 - par j.val) * x j.succ +
          (1 - par (n+1) - par j.val) * x j.castSucc +
          (if j.val = 0 then sign (n+1) * x (Fin.last (n+1)) else 0) := by
      change (∑ i : Fin (n+2),
        (sign i.val * (if i.val < j.val + 1 then
          (if h : j.val+1 < n+2 then x ⟨j.val+1,h⟩ else 0) else 0) +
        sign i.val * (if j.val ≤ i.val ∧ i.val < n+1 then x ⟨j.val, by omega⟩ else 0))) +
        sign (n+1) * (if j.val = 0 then x 0 + x (Fin.last (n+1)) else x j.castSucc) = _
      have hc : j.val+1 < n+2 := by omega
      simp only [dif_pos hc, show (⟨j.val+1,hc⟩ : Fin (n+2)) = j.succ by rfl,
        show (⟨j.val, (by omega : j.val < n+2)⟩ : Fin (n+2)) = j.castSucc by rfl,
        Finset.sum_add_distrib]
      have factor (P : Fin (n+2) → Prop) [DecidablePred P] (z : ℤ) :
          (∑ i, sign i.val * (if P i then z else 0)) =
            (∑ i, if P i then sign i.val else 0) * z := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      rw [factor, factor, sum_prefix _ _ (by omega), sum_segment _ _ _ (by omega) (by omega), par_succ]
      have hs := par_sign (n+1)
      split_ifs with h
      · have hj : j.castSucc = 0 := Fin.ext h
        rw [hj]
        linear_combination x 0 * hs
      · linear_combination x j.castSucc * hs
    have calcW (n : ℕ) (x : Fin (n+2) → ℤ) :
        weight n (B n x) = (1 - par (n+1)) * weight (n+1) x := by
      change (∑ j : Fin (n+1), sign n ^ j.val * B n x j) =
        (1 - par (n+1)) * ∑ j : Fin (n+2), sign (n+1) ^ j.val * x j
      simp_rw [calcB, mul_add, ← mul_assoc, wt_mul, Finset.sum_add_distrib]
      have hlast : (∑ j : Fin (n+1), sign n ^ j.val *
          (if j.val = 0 then sign (n+1) * x (Fin.last (n+1)) else 0)) =
          sign (n+1) * x (Fin.last (n+1)) := by
        have hv (j : Fin (n+1)) : j.val = 0 ↔ j = 0 :=
          ⟨fun h => Fin.ext h, fun h => by subst j; rfl⟩
        simp [mul_ite, hv]
      rw [hlast]
      rw [Fin.sum_univ_castSucc (fun j : Fin (n+1) => (1 - par j.val) * x j.succ),
        Fin.sum_univ_succ (fun j : Fin (n+1) =>
          sign n ^ j.val * (1 - par (n+1) - par j.val) * x j.castSucc)]
      have hs (j : Fin n) :
          (1 - par j.castSucc.val) * x j.castSucc.succ +
            sign n ^ j.succ.val * (1 - par (n+1) - par j.succ.val) * x j.succ.castSucc =
              (1 - par (n+1)) * x j.succ.castSucc := by
        have hj : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hj]
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [par_succ j.val]
        by_cases hn : Even n
        · have h1 : par (n+1) = 1 := if_neg fun h => (Nat.even_add_one.mp h) hn
          rw [h1, sign_even hn, one_pow]
          ring
        · have h0 : par (n+1) = 0 := if_pos (Nat.even_add_one.mpr hn)
          rw [h0]
          have hw := wt_mul n (j.val+1)
          rw [par_succ] at hw
          linear_combination x j.succ.castSucc * hw
      have hmid : (∑ j : Fin n, (1 - par j.castSucc.val) * x j.castSucc.succ) +
          (∑ j : Fin n, sign n ^ j.succ.val * (1 - par (n+1) - par j.succ.val) *
            x j.succ.castSucc) = ∑ j : Fin n, (1 - par (n+1)) * x j.succ.castSucc := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hs j
      rw [Fin.sum_univ_succ (fun j : Fin (n+2) => sign (n+1) ^ j.val * x j),
        Fin.sum_univ_castSucc (fun j : Fin (n+1) => sign (n+1) ^ j.succ.val * x j.succ)]
      have hl := par_sign (n+1)
      have hp := par_succ n
      have hsign (j : ℕ) : (1 - par (n+1)) * sign (n+1) ^ j = 1 - par (n+1) := by
        by_cases hn : Even (n+1)
        · rw [sign_even hn, one_pow, mul_one]
        · rw [show par (n+1) = 1 from if_neg hn]
          ring
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, hsign, Fin.val_zero, pow_zero,
        one_mul, show par 0 = 0 by decide, sub_zero, Fin.val_last]
      have hj : (Fin.last n).succ = Fin.last (n+1) := rfl
      have hzero : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      rw [hj, hzero]
      have hj' (j : Fin n) : j.castSucc.succ = j.succ.castSucc := rfl
      simp_rw [hj'] at *
      linear_combination hmid + x (Fin.last (n+1)) * (hl - hp)
    let d (n : ℕ) : C (n+1) →ₗ[ℤ] C n :=
      (E n).symm.toLinearMap.comp ((1-par (n+1)) • (E (n+1)).toLinearMap)
    have hd n x : E n (d n x) = (1 - par (n+1)) * E (n+1) x := by simp [d]
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro n x
      apply (E n).injective
      rw [hd, hE, hE, calcW]
    · intro n x
      apply (E n).injective
      rw [hd n, hd (n+1), par_succ (n+1), map_zero]
      by_cases h : Even (n+1)
      · rw [show par (n+1) = 0 from if_pos h]
        ring
      · rw [show par (n+1) = 1 from if_neg h]
        ring
    · have h : d 0 = 0 := by
        apply LinearMap.ext
        intro x
        apply (E 0).injective
        rw [hd]
        simp [par]
      exact ⟨((Submodule.quotEquivOfEqBot _ (by simp [h])).trans (E 0)).toAddEquiv⟩
    · intro n
      apply homology_trivial
      intro x hx
      by_cases h : Even (n+1)
      · have hz := LinearMap.mem_ker.mp hx
        have hx' := congrArg (E n) hz
        rw [hd] at hx'
        have : x = 0 := (E (n+1)).injective (by simpa only [par, if_pos h, sub_zero, one_mul, map_zero] using hx')
        simp [this]
      · refine ⟨(E (n+2)).symm (E (n+1) x), (E (n+1)).injective ?_⟩
        rw [hd, par_succ (n+1)]
        simp only [par, if_neg h, sub_self, sub_zero, one_mul, LinearEquiv.apply_symm_apply]
  · intro t C b B
    have hb : b = 0 := by
      apply LinearMap.ext
      intro x
      funext j
      change (if j = 0 then x (0,0) - x (0,0) else
        (x (0,1) + x (1,0)) - (x (1,0) + x (0,1))) = 0
      split_ifs <;> ring
    refine ⟨by simp [hb], ⟨(Submodule.quotEquivOfEqBot _ (by simp [hb])).toAddEquiv⟩, ?_⟩
    let p := LinearMap.range (LinearMap.id - t)
    let q := LinearMap.range (p.mkQ.comp B)
    let f : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 :=
      (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj (1,1))
    have hp : p ≤ LinearMap.ker f := by
      rintro _ ⟨x, rfl⟩
      change ((x (1,1) - -x (1,1) : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨x (1,1), by norm_num; ring⟩
    let F := p.liftQ f hp
    have hq : q ≤ LinearMap.ker F := by
      rintro _ ⟨x, rfl⟩
      change ((B x (1,1) : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨x (0,1,1), by change (x (0,1,1)+x (1,0,1))-(x (1,0,1)+x (1,1,0))+
        (x (0,1,1)+x (1,1,0)) = _; norm_num; ring⟩
    have hk : LinearMap.ker F = q := by
      refine le_antisymm ?_ hq
      intro y hy
      obtain ⟨x, rfl⟩ := p.mkQ_surjective y
      change (x (1,1) : ZMod 2) = 0 at hy
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
      let v : Fin 2 × Fin 2 × Fin 2 → ℤ := fun a =>
        if a = (0,0,0) then x (0,0) else if a = (1,0,0) then x (1,0) - x (0,1)
        else if a = (0,1,1) then z else 0
      refine ⟨v, ?_⟩
      change p.mkQ (B v) = p.mkQ x
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single (0,1) (-x (0,1)), ?_⟩
      funext ⟨a,b⟩
      fin_cases a <;> fin_cases b <;>
        simp [Pi.single_apply, t, B, v, hz, Fin.isValue] <;> ring
    have hs : Function.Surjective F := by
      intro y
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨p.mkQ (fun _ => z), rfl⟩
    exact ⟨((Submodule.quotEquivOfEq _ _ hk.symm).trans
      (F.quotKerEquivOfSurjective hs)).toAddEquiv⟩
