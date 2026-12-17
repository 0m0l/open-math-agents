import OMAReductions.R_erdos_585_R2
import Mathlib

open scoped BigOperators

namespace LTS585

open Classical in
lemma weighted_moment {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z^q * (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ Real.exp (z * ∑ i ∈ S, w i) := by
  have hS : S.powersetCard q ⊆ S.powerset := fun F hF =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hF).1
  calc
    _ = ∑ F ∈ S.powersetCard q, ∏ i ∈ F, z * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun F hF => by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hF).2]
    _ ≤ ∑ F ∈ S.powerset, ∏ i ∈ F, z * w i := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun F hF _ => Finset.prod_nonneg fun i hi => mul_nonneg hz (hw _ ((Finset.mem_powerset.mp hF) hi)))
    _ = ∏ i ∈ S, (1 + z*w i) := (Finset.prod_one_add S).symm
    _ ≤ ∏ i ∈ S, Real.exp (z*w i) := Finset.prod_le_prod
      (fun i hi => by have := mul_nonneg hz (hw i hi); linarith)
      (fun i hi => by simpa only [add_comm] using Real.add_one_le_exp (z*w i))
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

open Classical in
lemma weighted_sel {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (q : ℕ) (hq : 0 < q) :
    (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ (3 * (∑ i ∈ S, w i) / (q : ℝ))^q := by
  let W := ∑ i ∈ S, w i
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases eq_or_lt_of_le hW with hW | hW
  · have hz : ∀ i ∈ S, w i = 0 := by
      intro i hi
      have hi' : w i ≤ W := Finset.single_le_sum hw hi
      linarith [hw i hi]
    have hg : (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) = 0 := by
      apply Finset.sum_eq_zero
      intro F hF
      obtain ⟨hFS, hFq⟩ := Finset.mem_powersetCard.mp hF
      have hn : F.Nonempty := Finset.card_pos.mp (hFq.symm ▸ hq)
      obtain ⟨i,hi⟩ := hn
      exact Finset.prod_eq_zero hi (hz i (hFS hi))
    rw [hg]
    positivity
  · let z : ℝ := (q : ℝ) / W
    have hz : 0 < z := div_pos hq' hW
    have hc : z * W = (q : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW)
    have hh := weighted_moment S w hw q hz.le
    change z^q * _ ≤ Real.exp (z * W) at hh
    rw [hc] at hh
    have he1 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he : Real.exp (q : ℝ) ≤ 3^q := by
      calc
        _ = (Real.exp 1)^q := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le he1 _
    change _ ≤ (3*W/q)^q
    have hz' : (3*W/q) * z = 3 := by dsimp [z]; field_simp
    have hp : z^q * (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ z^q * (3*W/q)^q := by
      rw [mul_comm (z ^ q) ((3 * W / (q : ℝ)) ^ q), ← mul_pow, hz']
      exact hh.trans he
    exact (mul_le_mul_iff_of_pos_left (pow_pos hz _)).mp hp

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
lemma card_collapse {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (r : I → I) (hr : ∀ a, r (r a) = r a) :
    Fintype.card {f : I → B // ∀ a, f (r a) = f a} =
      (Fintype.card B) ^ Fintype.card {a : I // r a = a} := by
  let J := {a : I // r a = a}
  let m (a : I) : J := ⟨r a, hr a⟩
  let e : {f : I → B // ∀ a, f (r a) = f a} ≃ (J → B) :=
    { toFun := fun f a => f.1 a.1
      invFun := fun g => ⟨fun a => g (m a), fun a => by
        apply congrArg g
        exact Subtype.ext (hr a)⟩
      left_inv := fun f => Subtype.ext (funext f.2)
      right_inv := fun g => funext fun a => by
        apply congrArg g
        exact Subtype.ext a.2 }
  exact (Fintype.card_congr e).trans Fintype.card_fun

open Classical in
lemma card_assignments_by_layer {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (B : L → Type*) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (r : L → I → I)
    (hr : ∀ i a, r i (r i a) = r i a) :
    Fintype.card {f : (∀ i, I → B i) // ∀ i a, f i (r i a) = f i a} =
      ∏ i, (Fintype.card (B i)) ^ Fintype.card {a : I // r i a = a} := by
  let e : {f : (∀ i, I → B i) // ∀ i a, f i (r i a) = f i a} ≃
      (∀ i, {g : I → B i // ∀ a, g (r i a) = g a}) :=
    { toFun := fun f i => ⟨f.1 i, f.2 i⟩
      invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_collapse (r i) (hr i)

end LTS585

namespace LTS585

open Classical in
lemma retraction_of_quartets {I : Type*} [Fintype I] [DecidableEq I] (S : Finset (Finset I))
    (hdis : (↑S : Set (Finset I)).PairwiseDisjoint id)
    (hs : ∀ Q ∈ S, Q.card = 4) :
    ∃ r : I → I, (∀ a, r (r a) = r a) ∧
      Fintype.card {a : I // r a = a} + 3*S.card = Fintype.card I ∧
      ∀ {B : Type*} (f : I → B),
        (∀ a, f (r a) = f a) ↔ ∀ Q ∈ S, ∀ a ∈ Q, ∀ b ∈ Q, f a = f b := by
  let leader (Q : Finset I) (hQ : Q ∈ S) : I :=
    (Finset.card_pos.mp (show 0 < Q.card by rw [hs Q hQ]; decide)).choose
  have hl (Q : Finset I) (hQ : Q ∈ S) : leader Q hQ ∈ Q := Exists.choose_spec _
  have uniq (Q R : Finset I) (hQ : Q ∈ S) (hR : R ∈ S) (a : I)
      (ha : a ∈ Q) (hb : a ∈ R) : Q = R := by
    by_contra h
    exact Finset.disjoint_left.mp (hdis hQ hR h) ha hb
  let r (a : I) : I := if h : ∃ Q ∈ S, a ∈ Q then leader h.choose h.choose_spec.1 else a
  have hrep (Q : Finset I) (hQ : Q ∈ S) (a : I) (ha : a ∈ Q) : r a = leader Q hQ := by
    have hh : ∃ R ∈ S, a ∈ R := ⟨Q,hQ,ha⟩
    have h : hh.choose = Q := uniq _ _ hh.choose_spec.1 hQ a hh.choose_spec.2 ha
    unfold r
    rw [dif_pos hh]
    cases h
    rfl
  have hr (a : I) : r (r a) = r a := by
    by_cases hh : ∃ Q ∈ S, a ∈ Q
    · rw [hrep hh.choose hh.choose_spec.1 a hh.choose_spec.2]
      exact hrep hh.choose hh.choose_spec.1 _ (hl hh.choose hh.choose_spec.1)
    · have hra : r a = a := dif_neg hh
      exact congrArg r hra
  let D (Q : Finset I) : Finset I := if h : Q ∈ S then Q.erase (leader Q h) else ∅
  let U := S.biUnion D
  have hDQ (Q : Finset I) (hQ : Q ∈ S) : D Q = Q.erase (leader Q hQ) := dif_pos hQ
  have hUD : (↑S : Set (Finset I)).PairwiseDisjoint D := by
    intro Q hQ R hR hQR
    have hQ' : Q ∈ S := hQ
    have hR' : R ∈ S := hR
    change Disjoint (D Q) (D R)
    rw [hDQ Q hQ', hDQ R hR']
    exact (hdis hQ hR hQR).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hcard : U.card = 3*S.card := by
    rw [Finset.card_biUnion hUD]
    calc
      _ = ∑ _Q ∈ S, 3 := Finset.sum_congr rfl fun Q hQ => by
        rw [hDQ Q hQ, Finset.card_erase_of_mem (hl Q hQ), hs Q hQ]
      _ = _ := by simp [Nat.mul_comm]
  have hfix (a : I) : r a = a ↔ a ∉ U := by
    constructor
    · intro hh ha
      obtain ⟨Q,hQ,ha⟩ := Finset.mem_biUnion.mp ha
      rw [hDQ Q hQ] at ha
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp ha
      exact hn (hh.symm.trans (hrep Q hQ a hm))
    · intro hu
      by_cases hh : ∃ Q ∈ S, a ∈ Q
      · obtain ⟨Q,hQ,ha⟩ := hh
        rw [hrep Q hQ a ha]
        by_contra hn
        apply hu
        apply Finset.mem_biUnion.mpr
        exact ⟨Q,hQ,hDQ Q hQ ▸ Finset.mem_erase.mpr ⟨Ne.symm hn,ha⟩⟩
      · exact dif_neg hh
  refine ⟨r,hr,?_ ,?_⟩
  · let e : {a : I // r a = a} ≃ {a : I // a ∉ U} :=
      { toFun := fun a => ⟨a.1,(hfix a.1).mp a.2⟩
        invFun := fun a => ⟨a.1,(hfix a.1).mpr a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ← hcard]
    rw [Fintype.card_subtype_compl (p := fun a => a ∈ U)]
    simpa only [Fintype.card_coe] using Nat.sub_add_cancel
      (show U.card ≤ Fintype.card I from Finset.card_le_univ U)
  · intro B f
    constructor
    · intro hf Q hQ a ha b hb
      rw [← hf a, ← hf b, hrep Q hQ a ha, hrep Q hQ b hb]
    · intro hf a
      by_cases hh : ∃ Q ∈ S, a ∈ Q
      · rw [hrep hh.choose hh.choose_spec.1 a hh.choose_spec.2]
        exact hf hh.choose hh.choose_spec.1 _ (hl hh.choose hh.choose_spec.1) a hh.choose_spec.2
      · have hra : r a = a := dif_neg hh
        rw [hra]

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
noncomputable def weightOf {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

open Classical in
lemma weight_mono {Ω : Type*} [Fintype Ω] {p q : Ω → Prop}
    (h : ∀ u, p u → q u) : weightOf p ≤ weightOf q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (Finset.univ.filter p) ⊆ Finset.univ.filter q := by
    intro u hu
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hm,h u hp⟩
  exact_mod_cast Finset.card_le_card hh

open Classical in
lemma weight_union {Ω I : Type*} [Fintype Ω] (S : Finset I) (p : I → Ω → Prop) :
    weightOf (fun u => ∃ i ∈ S, p i u) ≤ ∑ i ∈ S, weightOf (p i) := by
  let T (i : I) := Finset.univ.filter (p i)
  have hu : (Finset.univ.filter fun u => ∃ i ∈ S, p i u) = S.biUnion T := by
    ext u
    simp [T, Finset.mem_biUnion]
  change ((@Finset.filter Ω (fun u => ∃ i ∈ S, p i u)
    (fun u => Classical.propDecidable _) Finset.univ).card : ℝ) / _ ≤
      ∑ i ∈ S, ((T i).card : ℝ) / _
  have hu' : (@Finset.filter Ω (fun u => ∃ i ∈ S, p i u)
      (fun u => Classical.propDecidable _) Finset.univ) = S.biUnion T := by
    ext u
    simp [T, Finset.mem_biUnion]
  rw [← Finset.sum_div, hu']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_biUnion_le

open Classical in
lemma exists_not_of_weight_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop)
    (h : weightOf p < 1) : ∃ u, ¬ p u := by
  by_contra! hs
  have hh : (Finset.univ.filter p) = Finset.univ := Finset.filter_true_of_mem fun x _ => hs x
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have heq : weightOf p = 1 := by simp [weightOf, hh, ne_of_gt hp]
  linarith

end LTS585

open scoped BigOperators

namespace LTS585

lemma dyadic_parameters (n : ℕ) (hn : 512 ≤ n) :
    ∃ N t L : ℕ, 0 < t ∧ N = 2^L ∧ N ≤ n/2 ∧ n < 4*N ∧
      (8 : ℕ)^t ≤ L ∧ L < 8^(t+1) ∧
      (1/28 : ℝ) * n * Real.log (Real.log n) ≤ (N : ℝ) * t := by
  let L := Nat.log 2 (n/2)
  let N := 2 ^ L
  let t := Nat.log 8 L
  have hd : n/2 ≠ 0 := by omega
  have hL8 : 8 ≤ L := Nat.le_log_of_pow_le (by decide) (show 2^8 ≤ n/2 by omega)
  have hN : N ≤ n/2 := Nat.pow_log_le_self _ hd
  have hN' : n/2 < 2 * N := by
    simpa only [L,N,Nat.pow_succ,Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) (n/2)
  have ht : 0 < t := Nat.log_pos (by decide) hL8
  have hL : 8^t ≤ L := Nat.pow_log_le_self _ (by omega)
  have hL' : L < 8^(t+1) := Nat.lt_pow_succ_log_self (by decide) L
  have hnN : n < 4 * N := by omega
  refine ⟨N,t,L,ht,rfl,hN,hnN,hL,hL',?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
    have hpow : (n : ℝ) ≤ 2^(L+2) := by
      have hn' : n ≤ 2^(L+2) := by
        rw [pow_add, show (2 : ℕ)^2 = 4 by decide, ← mul_comm]
        exact hnN.le
      exact_mod_cast hn'
    have hh := Real.log_le_log hnpos hpow
    rw [Real.log_pow] at hh
    have hl8 : (8 : ℝ) ≤ L := by exact_mod_cast hL8
    have h1 : (L+2 : ℝ) * Real.log 2 ≤ (L+2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    push_cast at hh
    linarith
  have hlognt : Real.log (Real.log (n : ℝ)) ≤ 7*t := by
    have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp' := Real.log_pos hp
    have hLr : (2 : ℝ)*L ≤ 2 * 8^(t+1) := by
      have hh : (L : ℝ) ≤ (8 : ℝ)^(t+1) := by exact_mod_cast hL'.le
      linarith
    have hh := Real.log_le_log hp' (hlogn.trans hLr)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith
    have h1 : ((t+1 : ℕ) : ℝ) * Real.log 8 ≤ ((t+1 : ℕ) : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left hlog8 (by positivity)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast at hh h1
    linarith
  have hnN' : (n : ℝ) ≤ 4 * N := by exact_mod_cast hnN.le
  calc
    _ ≤ (1/28 : ℝ) * n * (7*t) := mul_le_mul_of_nonneg_left hlognt (by positivity)
    _ ≤ (1/28 : ℝ) * (4*N) * (7*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnN' (by norm_num)) (by positivity)
    _ = _ := by ring

end LTS585

open scoped BigOperators

namespace LTS585

private lemma real_prod_ratio {L : Type*} [Fintype L] (a b : L → ℕ) :
    ((∏ i, a i : ℕ) : ℝ) / ((∏ i, b i : ℕ) : ℝ) = ∏ i, (a i : ℝ) / (b i : ℝ) := by
  simp only [Nat.cast_prod, Finset.prod_div_distrib]

set_option maxHeartbeats 1000000 in
open Classical in
lemma count_collisions {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (S : L → Finset (Finset I))
    (hd : ∀ i, (↑(S i) : Set (Finset I)).PairwiseDisjoint id)
    (hs : ∀ i Q, Q ∈ S i → Q.card = 4) :
    weightOf (fun f : (∀ i, I → Fin (b i)) =>
      ∀ i Q, Q ∈ S i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a') =
    ∏ i, ((b i : ℝ)^3)⁻¹ ^ (S i).card := by
  have hret (i : L) := retraction_of_quartets (S i) (hd i) (hs i)
  choose r hr hc hspec using hret
  let P (f : ∀ i, I → Fin (b i)) :=
    ∀ i Q, Q ∈ S i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a'
  let R (f : ∀ i, I → Fin (b i)) := ∀ i a, f i (r i a) = f i a
  have hPR : ∀ f, P f ↔ R f := by
    intro f
    exact ⟨fun h i => (hspec i (f i)).mpr (h i), fun h i => (hspec i (f i)).mp (h i)⟩
  let A := @Finset.filter _ P (fun x => Classical.propDecidable (P x)) Finset.univ
  have hFil : A.card = Fintype.card {f // R f} := by
    rw [Fintype.card_subtype R]
    congr 1
    ext f
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hPR]
  have hAll : Fintype.card (∀ i, I → Fin (b i)) = ∏ i, (b i) ^ Fintype.card I := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  change (A.card : ℝ) / _ = _
  rw [hFil, hAll]
  have hc' : Fintype.card {f // R f} = ∏ i, b i ^ Fintype.card {a // r i a = a} := by
    let e : {f // R f} ≃ {f : ∀ i, I → Fin (b i) // ∀ i a, f i (r i a) = f i a} :=
      Equiv.subtypeEquivRight (fun _ => Iff.rfl)
    calc
      _ = _ := Fintype.card_congr e
      _ = _ := card_assignments_by_layer (fun i => Fin (b i)) r hr
      _ = _ := Finset.prod_congr rfl fun i _ =>
        congrArg (fun z : ℕ => z ^ Fintype.card {a // r i a = a}) (Fintype.card_fin (b i))
  rw [hc']
  refine (real_prod_ratio (fun i => b i ^ Fintype.card {a // r i a = a})
    (fun i => b i ^ Fintype.card I)).trans ?_
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Nat.cast_pow]
  rw [← hc i, pow_add, pow_mul, inv_pow]
  have hpos : (0:ℝ) < b i := by exact_mod_cast hb i
  field_simp

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
noncomputable def quartets {L I : Type*} [Fintype L] (J : Finset L) (A : Finset I) :
    Finset (L × Finset I) := J ×ˢ A.powersetCard 4

open Classical in
noncomputable def groupAt {L I : Type*} (F : Finset (L × Finset I)) (i : L) : Finset (Finset I) :=
  (F.filter (fun p => p.1 = i)).image Prod.snd

open Classical in
lemma mem_groupAt {L I : Type*} (F : Finset (L × Finset I)) (i : L) (Q : Finset I) :
    Q ∈ groupAt F i ↔ (i,Q) ∈ F := by
  constructor
  · intro h
    obtain ⟨⟨j,R⟩, hp, e⟩ := Finset.mem_image.mp h
    obtain ⟨hF,hj⟩ := Finset.mem_filter.mp hp
    simp only at hj e
    exact hj ▸ e ▸ hF
  · intro h
    exact Finset.mem_image.mpr ⟨(i,Q),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

open Classical in
noncomputable def bucketsBad {L I : Type*} [Fintype L] (b : L → ℕ)
    (J : Finset L) (A : Finset I) (f : ∀ i, I → Fin (b i)) : Finset (Σ i, Fin (b i)) :=
  Finset.univ.filter fun r => r.1 ∈ J ∧ 4 ≤ (A.filter fun a => f r.1 a = r.2).card

open Classical in
lemma extract_bad {L I : Type*} [Fintype L] (b : L → ℕ) (J : Finset L) (A : Finset I) (q : ℕ)
    (f : ∀ i, I → Fin (b i)) (hb : q ≤ (bucketsBad b J A f).card) :
    ∃ F ∈ (quartets J A).powersetCard q,
      (∀ i, (↑(groupAt F i) : Set (Finset I)).PairwiseDisjoint id) ∧
      (∀ i Q, Q ∈ groupAt F i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a') := by
  obtain ⟨T,hT,hq⟩ := Finset.exists_subset_card_eq hb
  have hstage (r : T) : r.1.1 ∈ J ∧ 4 ≤ (A.filter fun a => f r.1.1 a = r.1.2).card :=
    (Finset.mem_filter.mp (hT r.2)).2
  have hex (r : T) := Finset.exists_subset_card_eq (hstage r).2
  choose Q hQ hQc using hex
  have hQA (r : T) : Q r ⊆ A := fun a ha => (Finset.mem_filter.mp (hQ r ha)).1
  have hEq (r : T) (a : I) (ha : a ∈ Q r) : f r.1.1 a = r.1.2 :=
    (Finset.mem_filter.mp (hQ r ha)).2
  have aux (i j : L) (a : I) (h : i = j) : HEq (f i a) (f j a) := by subst j; rfl
  have same (r s : T) (hi : r.1.1 = s.1.1) (a : I) (ha : a ∈ Q r) (hb : a ∈ Q s) : r = s := by
    apply Subtype.ext
    have hh : HEq (f r.1.1 a) (f s.1.1 a) := aux _ _ a hi
    rw [hEq r a ha, hEq s a hb] at hh
    exact Sigma.ext hi hh
  let e : T ↪ (L × Finset I) :=
    ⟨fun r => (r.1.1,Q r), fun r s he => by
      have hi : r.1.1 = s.1.1 := congrArg Prod.fst he
      have hQe : Q r = Q s := congrArg Prod.snd he
      have hn : (Q r).Nonempty := Finset.card_pos.mp (by rw [hQc r]; decide)
      obtain ⟨a,ha⟩ := hn
      exact same r s hi a ha (hQe ▸ ha)⟩
  let F := T.attach.map e
  refine ⟨F, Finset.mem_powersetCard.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp hp
    subst p
    exact Finset.mem_product.mpr ⟨(hstage r).1,Finset.mem_powersetCard.mpr ⟨hQA r,hQc r⟩⟩
  · simpa [F] using hq
  · intro i U hU V hV hne
    have hU' := (mem_groupAt F i U).mp (show U ∈ groupAt F i from hU)
    have hV' := (mem_groupAt F i V).mp (show V ∈ groupAt F i from hV)
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp hU'
    obtain ⟨s,_,hf⟩ := Finset.mem_map.mp hV'
    have hi : r.1.1 = s.1.1 := (congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm
    have hr : Q r = U := congrArg Prod.snd he
    have hs : Q s = V := congrArg Prod.snd hf
    refine Finset.disjoint_left.mpr fun a ha hb => hne ?_
    have h := same r s hi a (hr.symm ▸ ha) (hs.symm ▸ hb)
    exact hr.symm.trans ((congrArg Q h).trans hs)
  · intro i U hU a ha a' ha'
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp ((mem_groupAt F i U).mp hU)
    have hi : r.1.1 = i := congrArg Prod.fst he
    have hu : Q r = U := congrArg Prod.snd he
    exact hi ▸ (hEq r a (hu.symm ▸ ha)).trans (hEq r a' (hu.symm ▸ ha')).symm

end LTS585

open scoped BigOperators

namespace LTS585

noncomputable def momentMass {L : Type*} (b : L → ℕ) (J : Finset L) (k : ℕ) : ℝ :=
  (k.choose 4 : ℝ) * ∑ i ∈ J, ((b i : ℝ)^3)⁻¹

open Classical in
lemma bad_weight {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (J : Finset L) (A : Finset I) (q : ℕ) (hq : 0 < q) :
    weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤
      (3 * momentMass b J A.card / (q : ℝ))^q := by
  let Q := quartets J A
  let w (p : L × Finset I) : ℝ := ((b p.1 : ℝ)^3)⁻¹
  let viable (F : Finset (L × Finset I)) := ∀ i, (↑(groupAt F i) : Set (Finset I)).PairwiseDisjoint id
  let good (F : Finset (L × Finset I)) (f : ∀ i, I → Fin (b i)) :=
    ∀ i R, R ∈ groupAt F i → ∀ a ∈ R, ∀ a' ∈ R, f i a = f i a'
  let event (F : Finset (L × Finset I)) (f : ∀ i, I → Fin (b i)) := viable F ∧ good F f
  have hF (F : Finset (L × Finset I)) (hF : F ∈ Q.powersetCard q) :
      weightOf (event F) ≤ ∏ p ∈ F, w p := by
    by_cases hv : viable F
    · have hg : weightOf (event F) = weightOf (good F) := by
        apply le_antisymm (weight_mono (fun f hf => hf.2))
        exact weight_mono (fun f hf => ⟨hv,hf⟩)
      have h4 (i : L) (U : Finset I) (hU : U ∈ groupAt F i) : U.card = 4 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp
          ((Finset.mem_powersetCard.mp hF).1 ((mem_groupAt F i U).mp hU))).2).2
      rw [hg, count_collisions b hb (groupAt F) hv h4]
      rw [← Finset.prod_fiberwise' F Prod.fst (fun i => ((b i : ℝ)^3)⁻¹)]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.prod_const]
      congr 1
      let T := F.filter (fun p => p.1 = i)
      have hT : groupAt F i = T.image Prod.snd := by
        ext R
        rw [mem_groupAt, Finset.mem_image]
        constructor
        · intro h
          exact ⟨(i,R), Finset.mem_filter.mpr ⟨h,rfl⟩, rfl⟩
        · rintro ⟨⟨j,S⟩,hp,rfl⟩
          obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
          change j = i at he
          exact he ▸ hm
      change (groupAt F i).card = T.card
      rw [hT]
      apply Finset.card_image_of_injOn
      intro p hp p' hp' he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) he
    · have he : weightOf (event F) = 0 := by
        have hz : (Finset.univ.filter (event F)) = ∅ := by
          ext f
          simp [event, hv]
        simp [weightOf, event, hv]
      rw [he]
      exact Finset.prod_nonneg fun p _ => by dsimp [w]; positivity
  have hw (p : L × Finset I) (_ : p ∈ Q) : 0 ≤ w p := by dsimp [w]; positivity
  have hsum : ∑ p ∈ Q, w p = (A.card.choose 4 : ℝ) * ∑ i ∈ J, ((b i : ℝ)^3)⁻¹ := by
    simp only [Q,quartets,w,Finset.sum_product,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,
      ← Finset.mul_sum]
  calc
    _ ≤ weightOf (fun f => ∃ F ∈ Q.powersetCard q, event F f) :=
      weight_mono (fun f hf => extract_bad b J A q f hf)
    _ ≤ ∑ F ∈ Q.powersetCard q, weightOf (event F) := weight_union _ _
    _ ≤ ∑ F ∈ Q.powersetCard q, ∏ p ∈ F, w p := Finset.sum_le_sum hF
    _ ≤ _ := by rw [momentMass, ← hsum]; exact weighted_sel Q w hw q hq

open Classical in
lemma bad_weight_le {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (J : Finset L) (A : Finset I) (q : ℕ) (hq : 0 < q)
    {v : ℝ} (h : (3 * momentMass b J A.card / (q : ℝ))^q ≤ v) :
    weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤ v :=
  (bad_weight b hb J A q hq).trans h

end LTS585

open scoped BigOperators

namespace LTS585

lemma ratio_small (x N p c : ℝ) (hx : 0 < x) (hN : 0 < N) (hp : 0 < p)
    (hc : 0 < c) (hid : p^8 = N^7*c) (hxj : x ≤ 16*c) (hsmall : x/N ≤ 1/2^16) :
    (x/p)^3 / 2 ≤ (x/(12*N))^2 := by
  let d := x/N
  have hd : 0 < d := div_pos hx hN
  have h8 : (x/p)^8 ≤ 16*d^7 := by
    rw [div_pow, hid]
    have hh : x^8 ≤ 16 * x^7 * c := by
      calc
        _ = x^7 * x := by ring
        _ ≤ x^7 * (16*c) := mul_le_mul_of_nonneg_left hxj (by positivity)
        _ = _ := by ring
    apply (div_le_iff₀ (show 0 < N^7*c by positivity)).mpr
    calc
      x^8 ≤ 16*x^7*c := hh
      _ = 16*d^7*(N^7*c) := by dsimp [d]; field_simp <;> ring
  have h5 : 16*12^16 * d^5 ≤ (1 : ℝ) := by
    calc
      _ ≤ 16*12^16 * (1/(2:ℝ)^16)^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hsmall _) (by positivity)
      _ ≤ _ := by norm_num
  have hh : ((x/p)^3/2)^8 ≤ ((x/(12*N))^2)^8 := by
    calc
      _ = ((x/p)^8)^3 / 2^8 := by ring
      _ ≤ (16*d^7)^3 / 2^8 := by gcongr
      _ = (16*12^16 * d^5) * (d/12)^16 := by ring
      _ ≤ 1 * (d/12)^16 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by dsimp [d]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)).mp hh

lemma choose_estimate (N x : ℕ) (hx : 0 < x) :
    (N.choose x : ℝ) ≤ (3*(N : ℝ)/(x : ℝ))^x := by
  classical
  let S : Finset (Fin N) := Finset.univ
  have hs := weighted_sel S (fun _ => (1 : ℝ)) (by simp) x hx
  simpa [S, Finset.card_powersetCard] using hs

lemma moment_estimate (x N p c : ℝ) (hx : 0 < x) (hN : 0 < N) (hp : 0 < p)
    (hc : 0 < c) (hid : p^8 = N^7*c) (hxj : x ≤ 16*c) (hsmall : x/N ≤ 1/2^16)
    (k q : ℕ) (hk : (k:ℝ)=x) (hq : k ≤ 2*q) (hq' : 0<q)
    {W : ℝ} (hW : 0 ≤ W) (hbound : W ≤ x^4 / (12*p^3)) :
    (3*W/(q:ℝ))^q ≤ (x/(12*N))^k := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq'
  have hq2 : x ≤ 2*(q:ℝ) := by rw [← hk]; exact_mod_cast hq
  have hM : 3*W/(q:ℝ) ≤ (x/p)^3 / 2 := by
    apply (div_le_iff₀ hqr).mpr
    have ht : 0 ≤ x^3/(4*p^3) := by positivity
    calc
      _ ≤ 3*(x^4/(12*p^3)) := by gcongr
      _ = (x^3/(4*p^3))*x := by ring
      _ ≤ (x^3/(4*p^3))*(2*q) := mul_le_mul_of_nonneg_left hq2 ht
      _ = _ := by ring
  have hratio := ratio_small x N p c hx hN hp hc hid hxj hsmall
  have hxN : x/(12*N) ≤ 1 := by
    calc
      _ = (x/N)/12 := by ring
      _ ≤ (1/2^16)/12 := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ ≤ ((x/p)^3 / 2)^q := pow_le_pow_left₀ (by positivity) hM _
    _ ≤ ((x/(12*N))^2)^q := pow_le_pow_left₀ (by positivity) hratio _
    _ = (x/(12*N))^(2*q) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) hxN hq

end LTS585

open scoped BigOperators

namespace LTS585

private def buckets (L i : ℕ) : ℕ := 2^(L-8^(i+1))

private lemma layer_exp_le {L t : ℕ} (ht : 8^t ≤ L) {i : ℕ} (hi : i < t) : 8^(i+1) ≤ L :=
  (Nat.pow_le_pow_right (by decide) (show i+1 ≤ t by omega)).trans ht

private lemma layer_ratio {L t : ℕ} (ht : 8^t ≤ L) {i : ℕ} (hi : i+1 < t) :
    2*buckets L (i+1) ≤ buckets L i := by
  have h1 := layer_exp_le ht hi
  have h2 : (8 : ℕ)^(i+1) + 1 ≤ 8^(i+1+1) := by
    rw [pow_succ]
    have hpos : 0 < (8 : ℕ)^ (i+1) := by positivity
    omega
  change 2 * 2^(L-8^(i+1+1)) ≤ 2^(L-8^(i+1))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma layer_identity {L t : ℕ} (ht : 8^t ≤ L) {j : ℕ} (hj : j < t) (hp : 0 < j) :
    buckets L (j-1)^8 = (2^L)^7 * buckets L j := by
  have h1 := layer_exp_le ht hj
  have h2 : (8 : ℕ)^(j+1) = 8^j * 8 := pow_succ _ _
  unfold buckets
  rw [show j-1+1 = j by omega, ← pow_mul, ← pow_mul, ← pow_add, h2]
  congr 1
  omega

private lemma tail_capacity {L t j : ℕ} (ht : 8^t ≤ L) :
    ∑ i ∈ Finset.Ico j t, buckets L i ≤ 2*buckets L j := by
  obtain h | h := le_or_gt t j
  · rw [Finset.Ico_eq_empty_of_le h,Finset.sum_empty]; exact Nat.zero_le _
  · obtain ⟨m,hj⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    rw [hj] at ht ⊢
    clear hj h t
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico j (j+(m+1)) = insert j (Finset.Ico (j+1) (j+(m+1))) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      cases m with
      | zero => simp [Nat.mul_comm]; omega
      | succ m =>
        have hm : j+(m+1+1) = j+1+(m+1) := by omega
        rw [hm] at ht ⊢
        have htail := ih (j := j+1) ht
        have hrat := layer_ratio (L:=L) ht (i:=j) (by omega)
        omega

private lemma low_weight_sum {L t j : ℕ} (ht : 8^t ≤ L) (hj : j < t) :
    ∑ i ∈ Finset.range (j+1), (((buckets L i : ℝ)^3)⁻¹) ≤
      2*(((buckets L j : ℝ)^3)⁻¹) := by
  let w (i : ℕ) : ℝ := (((buckets L i : ℝ)^3)⁻¹)
  change ∑ i ∈ Finset.range (j+1), w i ≤ 2*w j
  induction j with
  | zero =>
    change (∑ i ∈ Finset.range 1, w i) ≤ 2*w 0
    rw [Finset.sum_range_one]
    have : 0 ≤ w 0 := by dsimp [w]; positivity
    linarith
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (show j < t by omega)
    have hr : 2*(buckets L (j+1) : ℝ) ≤ buckets L j := by exact_mod_cast layer_ratio ht hj
    have hb (i : ℕ) : (0:ℝ) < buckets L i := by unfold buckets; positivity
    have hr3 : 2 * (buckets L (j+1) : ℝ)^3 ≤ (buckets L j : ℝ)^3 := by
      calc
        _ ≤ (2*(buckets L (j+1) : ℝ))^3 := by nlinarith [pow_nonneg (hb (j+1)).le 3]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hr _
    have hww : 2*w j ≤ w (j+1) := by
      dsimp [w]
      rw [← div_eq_mul_inv, inv_eq_one_div]
      apply (div_le_div_iff₀ (pow_pos (hb j) 3) (pow_pos (hb (j+1)) 3)).mpr
      simpa using hr3
    linarith

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
lemma good_table {N t : ℕ} (hN : 0 < N) (b : Fin t → ℕ) (hb : ∀ i, 0 < b i)
    (j : ℕ → ℕ)
    (hbound : ∀ A : Finset (Fin N), A.Nonempty →
      weightOf (fun f => A.card/2+1 ≤ (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card) ≤
        ((A.card : ℝ)/(12*(N:ℝ)))^A.card) :
    ∃ f : (∀ i, Fin N → Fin (b i)), ∀ A : Finset (Fin N), A.Nonempty →
      2 * (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card ≤ A.card := by
  let Ω := ∀ i, Fin N → Fin (b i)
  letI : Nonempty Ω := ⟨fun i _ => ⟨0,hb i⟩⟩
  let U : Finset (Finset (Fin N)) := Finset.univ.filter Finset.Nonempty
  let C : Finset ℕ := Finset.Icc 1 N
  let p (A : Finset (Fin N)) (f : Ω) :=
    A.card/2+1 ≤ (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card
  let w (x : ℕ) := ((x : ℝ)/(12*(N:ℝ)))^x
  have hx0 (x : ℕ) (hx : x ∈ C) : 0 < x := by
    have := (Finset.mem_Icc.mp hx).1
    omega
  have hu (A : Finset (Fin N)) (hA : A ∈ U) : A.card ∈ C :=
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hA).2, by simpa using Finset.card_le_univ A⟩
  have hf (x : ℕ) (hx : x ∈ C) : (U.filter fun A => A.card = x).card = N.choose x := by
    have hs : (U.filter fun A => A.card = x) = (Finset.univ : Finset (Fin N)).powersetCard x := by
      ext A
      simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.mp (h.symm ▸ hx0 x hx),h⟩⟩
    rw [hs, Finset.card_powersetCard]
    simp
  have hC : ∑ x ∈ C, (N.choose x : ℝ)*w x ≤ (1:ℝ)/3 := by
    have h1 (x : ℕ) (hx : x ∈ C) : (N.choose x : ℝ)*w x ≤ ((1:ℝ)/4)^x := by
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx0 x hx
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      calc
        _ ≤ (3*(N:ℝ)/(x:ℝ))^x*w x := mul_le_mul_of_nonneg_right (choose_estimate N x (hx0 x hx)) (by dsimp [w]; positivity)
        _ = _ := by dsimp [w]; rw [← mul_pow]; congr 1; field_simp; ring
    calc
      _ ≤ ∑ x ∈ C, ((1:ℝ)/4)^x := Finset.sum_le_sum h1
      _ = ∑ k ∈ Finset.range N, ((1:ℝ)/4)^(k+1) := by
        change ∑ x ∈ Finset.Icc 1 N, _ = _
        have he : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by ext i; simp [Finset.mem_Ico,Finset.mem_Icc] <;> omega
        rw [he, Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      _ ≤ _ := by
        have hgeom (m : ℕ) : (∑ k ∈ Finset.range m, ((1:ℝ)/4)^(k+1)) =
            (1/3)*(1-((1:ℝ)/4)^m) := by
          induction m with
          | zero => norm_num
          | succ m ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
        rw [hgeom]
        have : 0 ≤ ((1:ℝ)/4)^N := by positivity
        linarith
  have hh : weightOf (fun f : Ω => ∃ A ∈ U, p A f) < 1 := by
    calc
      _ ≤ ∑ A ∈ U, weightOf (p A) := weight_union U p
      _ ≤ ∑ A ∈ U, w A.card := Finset.sum_le_sum fun A hA => hbound A (Finset.mem_filter.mp hA).2
      _ = ∑ x ∈ C, (N.choose x : ℝ)*w x := by
        rw [← Finset.sum_fiberwise_of_maps_to' hu w]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_const,nsmul_eq_mul,hf x hx]
      _ ≤ 1/3 := hC
      _ < 1 := by norm_num
  obtain ⟨f,hf⟩ := exists_not_of_weight_lt_one _ hh
  refine ⟨f,fun A hA => ?_⟩
  have ha : ¬ p A f := fun h => hf ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩, h⟩
  dsimp [p] at ha
  omega

end LTS585

open scoped BigOperators

namespace LTS585

private noncomputable def middle (L t x : ℕ) := Nat.findGreatest (fun i => x ≤ 16*buckets L i) (t-1)

private lemma middle_lt {L t x : ℕ} (ht : 0 < t) : middle L t x < t := by
  have h := Nat.findGreatest_le (P := fun i => x ≤ 16*buckets L i) (t-1)
  exact lt_of_le_of_lt h (by omega)

open Classical in
private lemma sum_fin_filter_range (t j : ℕ) (hj : j ≤ t) (w : ℕ → ℝ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin t => i.val < j), w i.val = ∑ i ∈ Finset.range j, w i := by
  have h : (Finset.univ.filter fun i : Fin t => i.val < j).map Fin.valEmbedding = Finset.range j := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,Fin.valEmbedding_apply]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi, fun ha => ⟨⟨a,ha.trans_le hj⟩,ha,rfl⟩⟩
  rw [← h,Finset.sum_map]
  rfl

open Classical in
private lemma sum_fin_filter_Ico (t j : ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin t => j < i.val), w i.val = ∑ i ∈ Finset.Ico (j+1) t, w i := by
  have h : (Finset.univ.filter fun i : Fin t => j < i.val).map Fin.valEmbedding = Finset.Ico (j+1) t := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico,Fin.valEmbedding_apply]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨e ▸ hi,e ▸ i.isLt⟩, fun ha => ⟨⟨a,ha.2⟩,ha.1,rfl⟩⟩
  rw [← h,Finset.sum_map]
  rfl

open Classical in
private lemma middle_tail {L t x : ℕ} (hL : 8^t ≤ L) (hx : 0 < x) :
    8 * (∑ i ∈ (Finset.univ.filter fun i : Fin t => middle L t x < i.val), buckets L i.val) ≤ x := by
  rw [sum_fin_filter_Ico]
  let j := middle L t x
  change 8 * (∑ i ∈ Finset.Ico (j+1) t, buckets L i) ≤ x
  by_cases hj : j+1 < t
  · have hj' : ¬ x ≤ 16*buckets L (j+1) := by
      exact Nat.findGreatest_is_greatest (P := fun i => x ≤ 16*buckets L i)
        (show j < j+1 by omega) (by omega)
    have h := tail_capacity (j := j+1) hL
    omega
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero]
    exact Nat.zero_le _

private lemma half_up (x : ℕ) : x ≤ 2*(x/2+1) := by omega

set_option maxHeartbeats 1600000 in
open Classical in
lemma dyadic_bad {L t : ℕ} (ht : 0 < t) (hL : 8^t ≤ L)
    (A : Finset (Fin (2^L))) (hA : A.Nonempty) :
    weightOf (fun f => A.card/2+1 ≤ (bucketsBad (fun i : Fin t => buckets L i.val)
      (Finset.univ.filter fun i => i.val < middle L t A.card) A f).card) ≤
      ((A.card : ℝ)/(12*((2^L : ℕ):ℝ)))^A.card := by
  let x := A.card
  let N : ℕ := 2^L
  let j := middle L t x
  let J := Finset.univ.filter fun i : Fin t => i.val < j
  let q := x/2+1
  have hx : 0 < x := Finset.card_pos.mpr hA
  have hN : 0 < N := by dsimp [N]; positivity
  have hb (i : ℕ) : 0 < buckets L i := by unfold buckets; positivity
  have hj : j < t := middle_lt ht
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < q := by dsimp [q]; omega
  let b (i : Fin t) := buckets L i.val
  change weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤ _
  obtain hj0 | hj0 := eq_or_ne j 0
  · have hJ : J = ∅ := by ext i; simp [J,hj0]
    have hz : ∀ f, bucketsBad b J A f = ∅ := by intro f; ext r; simp [bucketsBad,hJ]
    simp [weightOf,hz, show ¬ q ≤ 0 by omega]
    positivity
  · let p : ℝ := buckets L (j-1)
    let c : ℝ := buckets L j
    have hp : 0 < p := by dsimp [p]; exact_mod_cast hb (j-1)
    have hc : 0 < c := by dsimp [c]; exact_mod_cast hb j
    have hxj : x ≤ 16*buckets L j := Nat.findGreatest_of_ne_zero (P := fun i => x ≤ 16*buckets L i) rfl hj0
    have hid : p^8 = (N:ℝ)^7*c := by
      dsimp [p,N,c]
      exact_mod_cast layer_identity hL hj (by omega)
    have hexp : 64 ≤ (8:ℕ)^(j+1) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) (show 2 ≤ j+1 by omega)
      exact h
    have hbN : buckets L j * 2^64 ≤ N := by
      change (2:ℕ)^(L-8^(j+1)) * 2^64 ≤ 2^L
      rw [← pow_add]
      have he := layer_exp_le hL hj
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsmall : (x:ℝ)/N ≤ 1/2^16 := by
      have hh : x * 2^16 ≤ N := by
        calc
          _ ≤ (16*buckets L j)*2^16 := Nat.mul_le_mul_right _ hxj
          _ ≤ buckets L j * 2^64 := by
            calc
              _ = buckets L j * (16*2^16) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
          _ ≤ _ := hbN
      apply (div_le_div_iff₀ hN' (by positivity)).mpr
      simpa using (show (x:ℝ)*2^16 ≤ (N:ℝ) by exact_mod_cast hh)
    let W : ℝ := momentMass b J x
    have hW : 0 ≤ W := by
      unfold W momentMass
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hw : ∑ i ∈ J, ((b i:ℝ)^3)⁻¹ ≤ 2*(p^3)⁻¹ := by
      dsimp only [J,b,p]
      rw [sum_fin_filter_range t j (by omega) (fun i => ((buckets L i : ℝ)^3)⁻¹)]
      have h := low_weight_sum hL (j := j-1) (by omega)
      simpa only [show j-1+1 = j by omega] using h
    have hch : (x.choose 4 : ℝ) ≤ (x:ℝ)^4/24 := by
      simpa only [show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat] using (Nat.choose_le_pow_div (α := ℝ) 4 x)
    have hW' : W ≤ (x:ℝ)^4/(12*p^3) := by
      unfold W momentMass
      calc
        _ ≤ ((x:ℝ)^4/24)*(2*(p^3)⁻¹) :=
          mul_le_mul hch hw (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = _ := by field_simp; ring
    have hxjr : (x : ℝ) ≤ 16*c := by
      change (x : ℝ) ≤ 16 * (buckets L j : ℝ)
      exact_mod_cast hxj
    have hq2 : x ≤ 2*q := half_up x
    have h2 : (3*W/(q : ℝ))^q ≤ ((x : ℝ)/(12*(N : ℝ)))^x :=
      moment_estimate (x : ℝ) (N : ℝ) p c hx' hN' hp hc hid hxjr hsmall x q rfl hq2 hq hW hW'
    exact bad_weight_le b (fun i => hb i.val) J A q hq h2

end LTS585

open scoped BigOperators
open Filter

namespace LTS585

open Classical in
private lemma total_capacity {L t : ℕ} (ht : 0 < t) (hL : 8^t ≤ L) :
    (∑ i : Fin t, buckets L i.val) ≤ 2^L := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := tail_capacity (j := 0) hL
  rw [Finset.range_eq_Ico] 
  exact h.trans (by
    have h8 := layer_exp_le hL (i := 0) ht
    unfold buckets
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    norm_num at h8 ⊢
    omega)

end LTS585

open LTS585
open Classical in
theorem OMA.solution : OMA.R_erdos_585_R2.H2 := by
  refine ⟨1/28,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (512:ℕ)] with n hn
  obtain ⟨N,t,L,ht,rfl,hN,_,hL,_,hdepth⟩ := dyadic_parameters n hn
  let N : ℕ := 2^L
  let b (i : Fin t) := buckets L i.val
  let B := Σ i : Fin t, Fin (b i)
  let M := Fintype.card B
  let e : B ≃ Fin M := Fintype.equivFin B
  have hB : M = ∑ i : Fin t, b i := by simp [M,B,Fintype.card_sigma]
  have hM : M ≤ N := hB.le.trans (total_capacity ht hL)
  have hnm : N+M ≤ n := by dsimp [N] at *; omega
  let u : Fin N ↪ Fin n := Fin.castLEEmb (by omega)
  let v : Fin M ↪ Fin n := (Fin.natAddEmb N).trans (Fin.castLEEmb hnm)
  have huv : ∀ a z, u a ≠ v z := by
    intro a z h
    have hv := congrArg Fin.val h
    change a.val = N + z.val at hv
    exact (Nat.not_lt_of_ge (by omega)) a.isLt
  have hb (i : Fin t) : 0 < b i := by dsimp [b,buckets]; positivity
  obtain ⟨g,hg⟩ := good_table (by positivity) b hb (middle L t) (dyadic_bad ht hL)
  let f (a : Fin N) (i : Fin t) : Fin M := e ⟨i,g i a⟩
  let ell (z : Fin M) : Fin t := (e.symm z).1
  have hf (a : Fin N) (i : Fin t) : ell (f a i) = i := by simp [ell,f]
  refine ⟨N,M,t,u,v,huv,f,ell,hf,?_,hdepth⟩
  intro A hA
  let j := middle L t A.card
  let J := Finset.univ.filter fun i : Fin t => i.val < j
  refine ⟨j,?_,?_⟩
  · have he : (bucketsBad b J A g).map e.toEmbedding =
        Finset.univ.filter (fun z : Fin M => (ell z).val < j ∧
          4 ≤ (A.filter fun a => f a (ell z) = z).card) := by
      ext z
      obtain ⟨r,rfl⟩ := e.surjective z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
      have hfil : (A.filter fun a => g r.1 a = r.2) = (A.filter fun a => f a r.1 = e r) := by
        cases r with
        | mk i z =>
          ext a
          simp only [Finset.mem_filter, f, e.injective.eq_iff]
          exact and_congr_right fun _ => ⟨fun h => congrArg (Sigma.mk i) h, fun h => @sigma_mk_injective (Fin t) (fun i => Fin (b i)) i _ _ h⟩
      simp only [bucketsBad, Finset.mem_filter, Finset.mem_univ, true_and, J, ell, e.symm_apply_apply]
      rw [hfil]
    rw [← he,Finset.card_map]
    exact hg _ hA
  · let K := Finset.univ.filter fun i : Fin t => j < i.val
    have he : (K.sigma (fun i => (Finset.univ : Finset (Fin (b i))))).map e.toEmbedding =
        Finset.univ.filter (fun z : Fin M => j < (ell z).val) := by
      ext z
      obtain ⟨r,rfl⟩ := e.surjective z
      cases r with
      | mk i z =>
        rw [Finset.mem_map_equiv]
        simp only [Finset.mem_filter,Finset.mem_univ, true_and, ell, e.symm_apply_apply]
        change (Sigma.mk i z ∈ K.sigma (fun k => (Finset.univ : Finset (Fin (b k))))) ↔ j < i.val
        rw [Finset.mem_sigma]
        simp [K]
    rw [← he,Finset.card_map,Finset.card_sigma]
    simp only [Finset.card_univ,Fintype.card_fin]
    exact middle_tail hL (Finset.card_pos.mpr hA)


-- Credit: @dogaozden
