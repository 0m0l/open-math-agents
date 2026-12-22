import OMAReductions.R_mo_506044_R1
import Mathlib

open Finset
namespace Gnomon

theorem choose_window {v d k : ℕ} (hk : d ≤ k) (hkv : k ≤ v - d) (hd : d ≤ v) :
    v.choose d ≤ v.choose k := by
  have aux : ∀ r, d ≤ r → r ≤ v / 2 → v.choose d ≤ v.choose r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hr
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : k ≤ v / 2
  · exact aux k hk h
  · rw [← Nat.choose_symm (show k ≤ v by omega)]
    exact aux _ (by omega) (by omega)

theorem choose_bound {v k : ℕ} (hv : 7 ≤ v) (hk : 3 ≤ k) (hkv : k ≤ v - 3) :
    5 * v.choose 2 ≤ 3 * v.choose k := by
  have h := Nat.choose_mul (n := v) (s := 2) (k := 3) (by decide)
  rw [show (3 : ℕ).choose 2 = 3 by decide, show 3 - 2 = 1 by decide, Nat.choose_one_right] at h
  calc
    _ ≤ (v - 2) * v.choose 2 := Nat.mul_le_mul_right _ (by omega)
    _ = 3 * v.choose 3 := by rw [mul_comm, ← h, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (choose_window hk hkv (by omega))

/-- Sharp collision bound from a mass cap above the midpoint. -/
theorem capped_energy {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i) (a : ℝ) (ha : (∑ i, z i) ≤ 2 * a)
    (cap : ∀ i, z i ≤ a) :
    (∑ i, z i ^ 2) ≤ a^2 + ((∑ i, z i) - a)^2 := by
  classical
  let T := ∑ i, z i
  by_cases small : ∀ i, z i ≤ T / 2
  · calc
      _ ≤ ∑ i, z i * (T / 2) := by
        apply sum_le_sum
        intro i _
        rw [sq]
        exact mul_le_mul_of_nonneg_left (small i) (hz i)
      _ = T * (T / 2) := by rw [← sum_mul]
      _ ≤ a ^ 2 + (T - a) ^ 2 := by nlinarith [sq_nonneg (T - 2*a)]
  push Not at small
  obtain ⟨i, hi⟩ := small
  let S := (univ : Finset ι).erase i
  have part : (∑ j ∈ S, z j) = T - z i :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
  have tail : (∑ j ∈ S, z j ^ 2) ≤ (T - z i)^2 := by
    rw [← part, sq (∑ j ∈ S, z j), Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun t _ => hz t) hj) (hz j)
  rw [← sum_erase_add _ _ (mem_univ i)]
  change (∑ j ∈ S, z j ^ 2) + z i ^ 2 ≤ a ^ 2 + (T - a) ^ 2
  have hprod := mul_nonneg (sub_nonneg.mpr (cap i)) (show 0 ≤ a + z i - T by
    change T ≤ 2 * a at ha
    linarith)
  nlinarith

theorem fourth {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, 5 * (f i)^2 ≤ 3 * ∑ j, (f j)^2) :
    25 * (∑ i, (f i)^4) ≤ 13 * (∑ j, (f j)^2)^2 := by
  have hn : 0 ≤ ∑ i, (f i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have H := capped_energy (fun i => (f i)^2) (fun i => sq_nonneg _)
    (3 * (∑ i, (f i)^2) / 5) (by linarith) (fun i => by linarith [h i])
  simp only [← pow_mul, show 2 * 2 = 4 by rfl] at H
  linarith
end Gnomon

open Finset Module
noncomputable section
namespace Gnomon

theorem leverage {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    (L : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hcard : 5 * Fintype.card κ ≤ 3 * Fintype.card ι) :
    ∃ i : ι, ∀ x : κ → ℝ, 5 * (L x i)^2 ≤ 3 * ∑ j, (L x j)^2 := by
  classical
  let U := LinearMap.range L
  let b := stdOrthonormalBasis ℝ U
  let D : ι → ℝ := fun i => ∑ a, ((b a).val i)^2
  have hsum : ∑ i, D i = (finrank ℝ U : ℝ) := by
    unfold D
    rw [sum_comm]
    have hh (a : Fin (finrank ℝ U)) : ∑ i, ((b a).val i)^2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      change ‖b a‖^2 = (1 : ℝ)
      rw [b.norm_eq_one]; norm_num
    simp_rw [hh]
    simp
  have hr : 5 * finrank ℝ U ≤ 3 * Fintype.card ι := by
    have H : finrank ℝ U ≤ Fintype.card κ := by
      simpa [U] using LinearMap.finrank_range_le L
    exact (Nat.mul_le_mul_left 5 H).trans hcard
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset ι) D univ_nonempty
  have hmin : 5 * D i ≤ 3 := by
    have hle : (Fintype.card ι : ℝ) * D i ≤ finrank ℝ U := by
      rw [← hsum]
      simpa using (sum_le_sum (s := (univ : Finset ι)) (f := fun _ => D i) (g := D) hi)
    have hr' : 5 * (finrank ℝ U : ℝ) ≤ 3 * Fintype.card ι := by exact_mod_cast hr
    have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ hpos
    linarith
  refine ⟨i, fun x => ?_⟩
  let y : U := ⟨L x, x, rfl⟩
  have hrepr : ∑ a, b.repr y a * (b a).val i = L x i := by
    let ev : U →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp U.subtype
    have hh := congrArg ev (b.sum_repr y)
    rw [map_sum] at hh
    simp_rw [map_smul, smul_eq_mul] at hh
    exact hh
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun a => b.repr y a) (fun a => (b a).val i)
  rw [hrepr, ← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map] at hcs
  change (L x i)^2 ≤ ‖L x‖^2 * D i at hcs
  rw [← EuclideanSpace.real_norm_sq_eq]
  linarith [mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖L x‖)]

abbrev Kset (v r : ℕ) := ↥((univ : Finset (Fin v)).powersetCard r)

def extend {v : ℕ} (x : Kset v 2 → ℝ) (E : Finset (Fin v)) : ℝ :=
  if h : E ∈ (univ : Finset (Fin v)).powersetCard 2 then x ⟨E,h⟩ else 0

def obs (v k : ℕ) : (Kset v 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Kset v k) where
  toFun x := WithLp.toLp 2 fun W => ∑ e ∈ W.val.powersetCard 2, extend x e
  map_add' x y := by
    ext W
    change (∑ e ∈ W.val.powersetCard 2, extend (x+y) e) =
      (∑ e ∈ W.val.powersetCard 2, extend x e) + ∑ e ∈ W.val.powersetCard 2, extend y e
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun e he => by simp [extend, (mem_powersetCard.mp he).2])
  map_smul' c x := by
    ext W
    change (∑ e ∈ W.val.powersetCard 2, extend (c • x) e) =
      c * (∑ e ∈ W.val.powersetCard 2, extend x e)
    rw [mul_sum]
    exact sum_congr rfl (fun e he => by simp [extend, (mem_powersetCard.mp he).2])

lemma obs_apply {v k : ℕ} (weight : Finset (Fin v) → ℝ) (W : Kset v k) :
    obs v k (fun e => weight e.val) W = ∑ e ∈ W.val.powersetCard 2, weight e := by
  change (∑ e ∈ W.val.powersetCard 2, extend (fun e => weight e.val) e) = _
  exact sum_congr rfl (fun e he => by simp [extend, (mem_powersetCard.mp he).2])

lemma move {v k : ℕ} (A B : Kset v k) :
    ∃ σ : Equiv.Perm (Fin v), A.val.map σ.toEmbedding = B.val := by
  have hc : A.val.card = B.val.card :=
    (mem_powersetCard.mp A.property).2.trans (mem_powersetCard.mp B.property).2.symm
  let e : {i // i ∈ A.val} ≃ {i // i ∈ B.val} :=
    Fintype.equivOfCardEq (by simpa using hc)
  let f : {i // i ∉ A.val} ≃ {i // i ∉ B.val} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hc])
  let σ := Equiv.subtypeCongr e f
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by simpa using hc.ge)⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  have he : σ j = (e ⟨j,hj⟩).val := by
    simp [σ, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hj]
  change σ j ∈ B.val
  rw [he]
  exact (e ⟨j,hj⟩).property

lemma sumK {v k : ℕ} (g : Finset (Fin v) → ℝ) :
    ∑ W : Kset v k, g W.val = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k, g W := by
  exact sum_attach _ g

theorem cap_general {v k : ℕ} (hkv : k ≤ v - 3)
    (hcard : 5 * v.choose 2 ≤ 3 * v.choose k)
    (weight : Finset (Fin v) → ℝ) :
    ∀ W : Kset v k, 5 * (∑ e ∈ W.val.powersetCard 2, weight e)^2 ≤
      3 * ∑ T : Kset v k, (∑ e ∈ T.val.powersetCard 2, weight e)^2 := by
  classical
  haveI : Nonempty (Kset v k) := by
    apply Fintype.card_pos_iff.mp
    simpa [Kset, card_powersetCard] using Nat.choose_pos (show k ≤ v by omega)
  obtain ⟨A,ha⟩ := leverage (obs v k) (by simpa [Kset, card_powersetCard] using hcard)
  intro W
  obtain ⟨σ,hσ⟩ := move A W
  let f (T : Finset (Fin v)) := (∑ e ∈ T.powersetCard 2, weight e)^2
  let g (e : Finset (Fin v)) := weight (e.map σ.toEmbedding)
  have hh := ha (fun e => g e.val)
  have hmove (T : Kset v k) :
      (obs v k (fun e => g e.val) T)^2 = f (T.val.map σ.toEmbedding) := by
    rw [obs_apply]
    unfold f
    rw [powersetCard_map, sum_map]
    rfl
  simp_rw [hmove, hσ] at hh
  have hu : (univ : Finset (Fin v)).map σ.toEmbedding = univ := by
    exact eq_of_subset_of_card_le (subset_univ _) (by simp)
  have hs : ∑ T : Kset v k, f (T.val.map σ.toEmbedding) = ∑ T : Kset v k, f T.val := by
    rw [sumK (k:=k) (fun T => f (T.map σ.toEmbedding)), sumK (k:=k) f]
    conv_rhs => rw [← hu, powersetCard_map, sum_map]
    rfl
  rw [hs] at hh
  exact hh

end Gnomon
end

open OMA.S_mo_506044
namespace Gnomon

theorem general {v k : ℕ} (hv : 7 ≤ v) (hk : 3 ≤ k) (hkv : k ≤ v - 3)
    (weight : Finset (Fin v) → ℝ) :
    moment k 4 weight ≤ (13 / 25 : ℝ) * (moment k 2 weight)^2 := by
  let f (W : Kset v k) := ∑ e ∈ W.val.powersetCard 2, weight e
  have h := fourth f (cap_general hkv (choose_bound hv hk hkv) weight)
  have hM (p : ℕ) : (∑ W : Kset v k, f W ^ p) = moment k p weight :=
    sumK (k := k) (v := v) (fun W => (∑ e ∈ W.powersetCard 2, weight e)^p)
  rw [hM 4, hM 2] at h
  linarith

end Gnomon

open Finset
namespace GnomonSix

def Balanced (q : Fin 10 → ℝ) : Prop :=
  ∀ j, ∃ f : Fin 10 → ℝ, f j = 3 ∧ (∀ i, i ≠ j → f i ^ 2 = 1) ∧
     ∑ i, f i * q i = 6 * q j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pivot {q : Fin 10 → ℝ} (hq : Balanced q) (j : Fin 10) :
    ∃ w : Fin 10 → ℝ, w j = q j ∧ (∀ i, i ≠ j → w i ^ 2 = (q j)^2 / 9) ∧
    (∑ i, w i ^ 4) = 10/9 * ((q j)^2)^2 ∧
    (∑ i, w i ^ 3 * (q i - w i)) = 0 ∧
    (∑ i, (q i - w i)^2) = (∑ i, q i^2) - 2 * (q j)^2 := by
  obtain ⟨f,hj,hf,he⟩ := hq j
  let w : Fin 10 → ℝ := fun i => f i * (q j / 3)
  have wj : w j = q j := by dsimp [w]; rw [hj]; ring
  have wi : ∀ i, i ≠ j → (w i)^2 = (q j)^2/9 := by
    intro i hi
    dsimp [w]
    rw [mul_pow, hf i hi]
    ring
  have wq : ∑ i, w i * q i = 2 * (q j)^2 := by
    calc
      _ = (q j / 3) * ∑ i, f i * q i := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [w]; ring
      _ = _ := by rw [he]; ring
  have w2 : ∑ i, w i ^ 2 = 2 * (q j)^2 := by
    calc
      _ = ∑ i : Fin 10, ((q j)^2 / 9 + if i = j then 8 * (q j)^2 / 9 else 0) := by
        apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj, if_pos rfl]; ring
        · rw [wi i h, if_neg h, add_zero]
      _ = _ := by rw [sum_add_distrib]; simp; ring
  refine ⟨w,wj,wi,?_,?_,?_⟩
  · calc
      _ = ∑ i : Fin 10, (((q j)^2)^2 / 81 + if i = j then 80 * ((q j)^2)^2 / 81 else 0) := by
        apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj, if_pos rfl]; ring
        · rw [if_neg h, add_zero, show w i ^ 4 = (w i ^ 2)^2 by ring, wi i h]; ring
      _ = _ := by rw [sum_add_distrib]; simp; ring
  · calc
      _ = (q j ^ 2 / 9) * ∑ i, (w i * q i - w i ^ 2) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj]; ring
        · rw [← wi i h]; ring
      _ = _ := by rw [sum_sub_distrib,wq,w2,sub_self,mul_zero]
  · calc
      _ = ∑ i, (q i ^ 2 - 2 * (w i * q i) + w i ^ 2) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,wq,w2]; ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem small {q : Fin 10 → ℝ} (hq : Balanced q) (i : Fin 10) :
    2 * q i ^ 2 ≤ ∑ k, q k ^ 2 := by
  obtain ⟨w,_,_,_,_,h⟩ := pivot hq i
  apply sub_nonneg.mp
  rw [← h]
  exact sum_nonneg fun j _ => sq_nonneg (q j - w j)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem quartic (a b Q : ℝ) (ha : 2*a^2 ≤ Q) (hb : 2*b^2 ≤ Q) :
    a^4 ≤ b^4 + 4*(b^3*(a-b)) + 3*Q*(a-b)^2 := by
  have h : a^2+2*a*b+3*b^2 ≤ 3*Q := by nlinarith [sq_nonneg (a-b)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (a-b))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem fourth {q : Fin 10 → ℝ} (hq : Balanced q) (j : Fin 10) :
    ∑ i, (q i)^4 ≤ 5/18 * (∑ i, (q i)^2)^2 + 3*(∑ i, (q i)^2) *
         ((∑ i, (q i)^2) - 2 * (q j)^2) := by
  obtain ⟨w,hj,hi,h4,h3,h2⟩ := pivot hq j
  let Q := ∑ i, (q i)^2
  have x := small hq j
  have wle : ∀ i, 2 * (w i)^2 ≤ Q := by
    intro i
    by_cases h : i = j
    · rw [h,hj]; exact x
    · rw [hi i h]; dsimp [Q]; linarith [sq_nonneg (q j)]
  have h := sum_le_sum (s := (univ : Finset (Fin 10))) (fun i _ =>
    quartic (q i) (w i) Q (small hq i) (wle i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,h4,h3,h2] at h
  have hs : 0 ≤ Q + 2 * (q j)^2 := by
    dsimp [Q]; linarith [sq_nonneg (q j)]
  dsimp [Q] at hs h
  nlinarith only [h, mul_le_mul_of_nonneg_right x hs]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem peak4 (p : Fin 10 → ℝ) :
    ∑ i, p i ^ 4 ≤ (∑ i, p i ^ 2)^2 := by
  rw [sq (∑ i, p i ^ 2),sum_mul]
  apply sum_le_sum
  intro i hi
  have a := single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) hi
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (p i))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pairBound (p q : Fin 10 → ℝ) (hq : Balanced q) :
    ∑ i, ((p i + q i)^4 + (p i - q i)^4) ≤
      (71/124 : ℝ) * (∑ i, ((p i + q i)^2 + (p i - q i)^2))^2 := by
  let P := ∑ i, (p i)^2
  let Q := ∑ i, (q i)^2
  let C := ∑ i, (p i)^2*(q i)^2
  let R := ∑ i, (p i)^4
  let S := ∑ i, (q i)^4
  have h2 : (∑ i, ((p i + q i)^2 + (p i - q i)^2)) = 2*(P+Q) := by
    unfold P Q
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have h4 : (∑ i, ((p i + q i)^4 + (p i - q i)^4)) = 2*(R+6*C+S) := by
    unfold R C S
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h2,h4]
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 10)) (fun i => (q i)^2) univ_nonempty
  have x : 2*(q j)^2 ≤ Q := small hq j
  have hp : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg (p i)
  have hR : R ≤ P^2 := peak4 p
  have hC : C ≤ P*(q j)^2 := by
    unfold C P
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg (p i))
  rcases le_total Q P with h | h
  · have hS : S ≤ 5/18*Q^2 + 3*Q*(Q - 2*(q j)^2) := fourth hq j
    nlinarith only [hR,hC,hS,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr h),
      sq_nonneg (22*Q-9*P)]
  · have hS : 2*S ≤ Q^2 := by
      unfold S
      rw [mul_sum,sq Q]
      change _ ≤ (∑ i, (q i)^2) * Q
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      have xi : 2*(q i)^2 ≤ Q := small hq i
      nlinarith only [mul_le_mul_of_nonneg_left xi (sq_nonneg (q i))]
    have hlarge : 0 ≤ 5*Q-P := by linarith
    nlinarith only [hR,hC,hS,mul_le_mul_of_nonneg_left x hp,
      mul_nonneg (sub_nonneg.mpr h) hlarge,sq_nonneg (P+Q)]

end GnomonSix

namespace GnomonSix
abbrev V := Fin 6
abbrev Set6 := Finset V
def L : Fin 10 → Set6 := ![{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},
  {0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5}]
def R (i : Fin 10) : Set6 := univ \ L i
def both (a : Fin 10 × Bool) : Set6 := if a.2 then L a.1 else R a.1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem enumSix (g : Set6 → ℝ) : ∑ W ∈ (univ : Set6).powersetCard 3, g W =
    ∑ i, (g (L i) + g (R i)) := by
  have he : (univ : Set6).powersetCard 3 = univ.image both := by decide +kernel
  have hi : ∀ i j, both i = both j → i = j := by decide +kernel
  rw [he,sum_image (fun i _ j _ => hi i j), Fintype.sum_prod_type]
  simp [both]

def coeff (i : Fin 10) (e : Set6) : ℤ :=
  (if e ⊆ L i then 1 else 0) - (if e ⊆ R i then 1 else 0)
def frame (i j : Fin 10) : ℤ :=
  if i = j then 3 else if (L i ∩ L j).card = 2 then 1 else -1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem frameEq : ∀ j : Fin 10, ∀ e ∈ (univ : Set6).powersetCard 2,
    ∑ i, frame j i * coeff i e = 6 * coeff j e := by decide +kernel

noncomputable def val6 (θ : Set6 → ℝ) (A : Set6) : ℝ :=
  ∑ e ∈ A.powersetCard 2, θ e

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem val6Exp (θ : Set6 → ℝ) (A : Set6) :
    val6 θ A = ∑ e ∈ (univ : Set6).powersetCard 2, if e ⊆ A then θ e else 0 := by
  have h : A.powersetCard 2 = ((univ : Set6).powersetCard 2).filter (fun e => e ⊆ A) := by
    ext e
    simp [mem_powersetCard,and_comm]
  unfold val6
  rw [h,sum_filter]

noncomputable def q6 (θ : Set6 → ℝ) (i : Fin 10) : ℝ :=
  (val6 θ (L i) - val6 θ (R i)) / 2

noncomputable def p6 (θ : Set6 → ℝ) (i : Fin 10) : ℝ :=
  (val6 θ (L i) + val6 θ (R i)) / 2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem q6Exp (θ : Set6 → ℝ) (i : Fin 10) :
    q6 θ i = ∑ e ∈ (univ : Set6).powersetCard 2, (coeff i e : ℝ) * (θ e / 2) := by
  unfold q6
  rw [val6Exp,val6Exp,← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro e _
  by_cases hl : e ⊆ L i <;> by_cases hr : e ⊆ R i <;> simp [coeff,hl,hr] <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem q6Bal (θ : Set6 → ℝ) : Balanced (q6 θ) := by
  intro j
  refine ⟨fun i => (frame j i : ℝ),?_,?_,?_⟩
  · norm_num [frame]
  · intro i hi
    simp only [frame, if_neg (Ne.symm hi)]
    split <;> norm_num
  · simp only [q6Exp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    have h : (∑ i, (frame j i : ℝ) * (coeff i e : ℝ)) = 6 * (coeff j e : ℝ) := by
      exact_mod_cast (frameEq j e he)
    simp_rw [← mul_assoc]
    rw [← sum_mul,h]

end GnomonSix

namespace OMA.S_mo_506044
open GnomonSix
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem gnomon_six_bound (θ : Finset (Fin 6) → ℝ) :
    moment 3 4 θ ≤ (71/124 : ℝ) * (moment 3 2 θ)^2 := by
  have h (r : ℕ) : moment 3 r θ =
      ∑ i, ((p6 θ i + q6 θ i)^r + (p6 θ i - q6 θ i)^r) := by
    change (∑ W ∈ (univ : Set6).powersetCard 3, (val6 θ W)^r) = _
    rw [enumSix]
    apply sum_congr rfl
    intro i _
    have ha : p6 θ i + q6 θ i = val6 θ (L i) := by unfold p6 q6; ring
    have hb : p6 θ i - q6 θ i = val6 θ (R i) := by unfold p6 q6; ring
    rw [ha,hb]
  rw [h 4,h 2]
  exact pairBound _ _ (q6Bal θ)
end OMA.S_mo_506044

open OMA.S_mo_506044

open Finset

namespace Gnomon

private abbrev V6 := Fin 6
private abbrev S6 := Finset V6


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem allThreeSum (g : S6 → ℝ) :
    ∑ T ∈ powersetCard 3 (univ : S6), g T =
      g {0, 1, 2} +
      g {0, 1, 3} +
      g {0, 1, 4} +
      g {0, 1, 5} +
      g {0, 2, 3} +
      g {0, 2, 4} +
      g {0, 2, 5} +
      g {0, 3, 4} +
      g {0, 3, 5} +
      g {0, 4, 5} +
      g {1, 2, 3} +
      g {1, 2, 4} +
      g {1, 2, 5} +
      g {1, 3, 4} +
      g {1, 3, 5} +
      g {1, 4, 5} +
      g {2, 3, 4} +
      g {2, 3, 5} +
      g {2, 4, 5} +
      g {3, 4, 5} := by
  have e : powersetCard 3 (univ : S6) =
      {{0, 1, 2},
       {0, 1, 3},
       {0, 1, 4},
       {0, 1, 5},
       {0, 2, 3},
       {0, 2, 4},
       {0, 2, 5},
       {0, 3, 4},
       {0, 3, 5},
       {0, 4, 5},
       {1, 2, 3},
       {1, 2, 4},
       {1, 2, 5},
       {1, 3, 4},
       {1, 3, 5},
       {1, 4, 5},
       {2, 3, 4},
       {2, 3, 5},
       {2, 4, 5},
       {3, 4, 5}} := by decide +kernel
  rw [e]
  simp (disch := decide +kernel) only [sum_insert, sum_singleton, add_assoc]

/- All normalized weights on the line where the mixed outputs cancel in pairs. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem h2_line_moment (p : ℕ) (t : ℝ) :
    moment 3 p (twoClass ({0,1,2} : Finset (Fin 6)) ((t-1)/2) (1-2*t)) =
    3^p + (3 * (1 - 2*t))^p + 9*t^p + 9*(-t)^p := by
  let w := twoClass ({0,1,2} : S6) ((t-1)/2) (1-2*t)
  have h01 : w {0, 1} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h02 : w {0, 2} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h03 : w {0, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h04 : w {0, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h05 : w {0, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h12 : w {1, 2} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h13 : w {1, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h14 : w {1, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h15 : w {1, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h23 : w {2, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h24 : w {2, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h25 : w {2, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h34 : w {3, 4} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  have h35 : w {3, 5} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  have h45 : w {4, 5} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  change moment 3 p w = _
  unfold moment
  rw [allThreeSum]
  simp only [
    show ({0,1,2} : S6).powersetCard 2 = {{0,1}, {0,2}, {1,2}} by decide +kernel,
    show ({0,1,3} : S6).powersetCard 2 = {{0,1}, {0,3}, {1,3}} by decide +kernel,
    show ({0,1,4} : S6).powersetCard 2 = {{0,1}, {0,4}, {1,4}} by decide +kernel,
    show ({0,1,5} : S6).powersetCard 2 = {{0,1}, {0,5}, {1,5}} by decide +kernel,
    show ({0,2,3} : S6).powersetCard 2 = {{0,2}, {0,3}, {2,3}} by decide +kernel,
    show ({0,2,4} : S6).powersetCard 2 = {{0,2}, {0,4}, {2,4}} by decide +kernel,
    show ({0,2,5} : S6).powersetCard 2 = {{0,2}, {0,5}, {2,5}} by decide +kernel,
    show ({0,3,4} : S6).powersetCard 2 = {{0,3}, {0,4}, {3,4}} by decide +kernel,
    show ({0,3,5} : S6).powersetCard 2 = {{0,3}, {0,5}, {3,5}} by decide +kernel,
    show ({0,4,5} : S6).powersetCard 2 = {{0,4}, {0,5}, {4,5}} by decide +kernel,
    show ({1,2,3} : S6).powersetCard 2 = {{1,2}, {1,3}, {2,3}} by decide +kernel,
    show ({1,2,4} : S6).powersetCard 2 = {{1,2}, {1,4}, {2,4}} by decide +kernel,
    show ({1,2,5} : S6).powersetCard 2 = {{1,2}, {1,5}, {2,5}} by decide +kernel,
    show ({1,3,4} : S6).powersetCard 2 = {{1,3}, {1,4}, {3,4}} by decide +kernel,
    show ({1,3,5} : S6).powersetCard 2 = {{1,3}, {1,5}, {3,5}} by decide +kernel,
    show ({1,4,5} : S6).powersetCard 2 = {{1,4}, {1,5}, {4,5}} by decide +kernel,
    show ({2,3,4} : S6).powersetCard 2 = {{2,3}, {2,4}, {3,4}} by decide +kernel,
    show ({2,3,5} : S6).powersetCard 2 = {{2,3}, {2,5}, {3,5}} by decide +kernel,
    show ({2,4,5} : S6).powersetCard 2 = {{2,4}, {2,5}, {4,5}} by decide +kernel,
    show ({3,4,5} : S6).powersetCard 2 = {{3,4}, {3,5}, {4,5}} by decide +kernel]
  simp (disch := decide +kernel) only [sum_insert, sum_singleton, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem witnessGap (t : ℝ) :
    71 * (3^2 + (3 * (1 - 2*t))^2 + 9*t^2 + 9*(-t)^2)^2 =
    124 * (3^4 + (3 * (1 - 2*t))^4 + 9*t^4 + 9*(-t)^4) +
      36 * (35*t^2 + 18*t - 9)^2 := by ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem witnessRoot :
    let t : ℝ := (6 * Real.sqrt 11 - 9) / 35
    35*t^2 + 18*t - 9 = 0 := by
  dsimp
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
  nlinarith

/- Exact equality for six vertices, three per class. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem h2_witness : ∃ (A : Finset (Fin 6)) (α β : ℝ),
    0 < moment 3 2 (twoClass A α β) ∧
    moment 3 4 (twoClass A α β) = (71/124 : ℝ) * (moment 3 2 (twoClass A α β)) ^ 2 := by
  let t : ℝ := (6 * Real.sqrt 11 - 9) / 35
  have ht : 35*t^2 + 18*t - 9 = 0 := witnessRoot
  refine ⟨{0,1,2}, (t-1)/2, 1-2*t, ?_, ?_⟩
  · rw [h2_line_moment]
    nlinarith [sq_nonneg t, sq_nonneg (3 * (1 - 2*t))]
  · rw [h2_line_moment, h2_line_moment]
    have h := witnessGap t
    rw [ht] at h
    linarith

end Gnomon

open OMA.S_mo_506044

theorem OMA.solution : OMA.R_mo_506044_R1.H2 := by
  refine ⟨?_, Gnomon.h2_witness⟩
  intro v k hk hkv
  by_cases hv : v = 6
  · subst v
    have h : k = 3 := by omega
    subst k
    rw [if_pos rfl]
    exact gnomon_six_bound
  · rw [if_neg hv]
    exact Gnomon.general (by omega) hk (by omega)
