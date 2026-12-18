import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib


/- Order 12. Uses the R3 classification adapted from PR 101570 via the parent reduction. -/

open OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1

-- Seed135TwoPad

/- Imbalanced 20-axis support, sizes 11 and 9. A column has coordinates
   z+a*s on the support and two unused coordinates. Set k=d-Σz, b=s·z.
   The integral projection L=b+10k controls the last three profiles. -/
namespace Seed135TwoPad
open Finset

private def scan (test : ℤ → Bool) : ℕ → Bool
  | 0 => test 0
  | i+1 => test (i+1 : ℕ) && scan test i

private theorem scan_spec {test : ℤ → Bool} {m : ℕ} (h : scan test m = true)
    (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ m) : test j = true := by
  induction m with
  | zero => have : j = 0 := by omega
            subst j
            exact h
  | succ m ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : j = ((m+1 : ℕ) : ℤ)
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

/-- Necessary bounds. At deficit seven the relaxed list allows −16. -/
abbrev Allowed (d L : ℤ) : Prop :=
  (d = 3 → L ∈ ({-3,-1,1,3,8,10,12,19,21} : Finset ℤ)) ∧
  (d = 5 → -7 ≤ L) ∧ (d = 6 → -17 ≤ L) ∧
  (d = 7 → -14 ≤ L ∨ L = -16 ∨ L = -18 ∨ L = -20)

private def floorN (d k b : ℤ) := max (max b (-b)) (max (d-k) (d-k-2*b-18))

private def clip (t : ℤ) := max (-11) (min 11 t)

private def test (d k b : ℤ) : Bool :=
  let u := clip (k-b)
  if (d-k-b)%2 != 0 || 22*floorN d k b + 11*k^2 + 2*u*(b-k) + u^2 > 22*d
  then true else decide (Allowed d (b+10*k))

set_option maxHeartbeats 4000000 in
private theorem verified :
    (scan (fun i => scan (fun j =>
      test 3 (i-4) (j-22) && test 5 (i-4) (j-22) &&
      test 6 (i-4) (j-22) && test 7 (i-4) (j-22)) 44) 8) = true := by
  decide +kernel

private theorem clipped (t : ℤ) (x : ℝ) (lo : -11 ≤ x) (hi : x ≤ 11) :
    (clip t : ℝ)^2 - 2*(clip t : ℝ)*t ≤ x^2 - 2*x*t := by
  unfold clip
  rcases le_total t (-11) with ht|ht
  · rw [max_eq_left ((min_le_right _ _).trans ht)]
    have h : (t:ℝ) ≤ -11 := by exact_mod_cast ht
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)]
  rcases le_total 11 t with hu|hu
  · rw [min_eq_left hu,max_eq_right (by decide : (-11:ℤ) ≤ 11)]
    have h : (11:ℝ) ≤ t := by exact_mod_cast hu
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  rw [min_eq_right hu,max_eq_right ht]
  nlinarith [sq_nonneg (x-t)]

theorem proj_allowed (d n k b : ℤ) (a : ℝ)
    (hd : d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7)
    (hk : -4 ≤ k ∧ k ≤ 4) (hb : -22 ≤ b ∧ b ≤ 22)
    (par : (d-k-b)%2 = 0)
    (hn : b ≤ n ∧ -b ≤ n ∧ d-k ≤ n ∧ d-k-2*b-18 ≤ n)
    (ha : |a| ≤ 1/2)
    (hs : (n:ℝ)+2*a*b+20*a^2+((k:ℝ)-2*a)^2/2 ≤ d) : Allowed d (b+10*k) := by
  have x := scan_spec verified (k+4) (by omega) (by omega)
  have y := scan_spec x (b+22) (by omega) (by omega)
  simp only [Int.add_sub_cancel,Bool.and_eq_true] at y
  have t : test d k b = true := by
    rcases hd with rfl|rfl|rfl|rfl
    · exact y.1.1.1
    · exact y.1.1.2
    · exact y.1.2
    · exact y.2
  have hmin : floorN d k b ≤ n := by unfold floorN; omega
  obtain ⟨lo,hi⟩ := abs_le.mp ha
  have e := clipped (k-b) (22*a) (by linarith) (by linarith)
  rw [Int.cast_sub] at e
  have f : (floorN d k b : ℝ) ≤ n := by exact_mod_cast hmin
  have h : 22*floorN d k b + 11*k^2 + 2*clip (k-b)*(b-k) + clip (k-b)^2 ≤ 22*d := by
    have l : 22*(floorN d k b : ℝ) + 11*(k:ℝ)^2 + 2*(clip (k-b) : ℝ)*(b-k) +
        (clip (k-b):ℝ)^2 ≤ 22*d := by linarith only [f,hs,e]
    exact_mod_cast l
  unfold test at t
  dsimp only at t
  split at t
  · rename_i bad
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at bad
    omega
  exact of_decide_eq_true t

/-- An offset with odd square has cost at least 25. Modulo four the
    total cost forces no such offset, so each remaining square ≤4x. -/
theorem triple_offsets {α : Type*} (T : Finset α) (x : α → ℤ)
    (hx : ∀ i ∈ T, x i ∈ ({-11,-9,-7,-5,0,2,4,11,13} : Finset ℤ))
    (sx : ∑ i ∈ T, x i = 4) (sq : ∑ i ∈ T, x i ^ 2 = 64) : False := by
  have small (i) (hi : i ∈ T) : x i ^ 2 ≤ 64 := by
    rw [← sq]
    exact single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) hi
  let r (i) := x i ^ 2 % 4
  have nonneg (i) (_ : i ∈ T) : 0 ≤ r i := Int.emod_nonneg _ (by decide)
  have lower : 25 * ∑ i ∈ T, r i ≤ 64 := by
    rw [← sq, mul_sum]
    apply sum_le_sum
    intro i hi
    have vals := hx i hi
    simp only [mem_insert,mem_singleton] at vals
    unfold r
    rcases vals with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  have eq : (∑ i ∈ T, r i) + 4 * ∑ i ∈ T, x i ^ 2 / 4 = 64 := by
    rw [← sq,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => Int.emod_add_mul_ediv _ _)
  have h : (64:ℤ) ≤ 4 * 4 := by
    rw [← sq,show (4:ℤ)*4 = 4*(∑ i ∈ T, x i) by rw [sx],mul_sum]
    apply sum_le_sum
    intro i hi
    have rle : r i ≤ ∑ j ∈ T, r j := single_le_sum nonneg hi
    have zero : r i = 0 := by have := nonneg i hi; omega
    have val := hx i hi
    simp only [mem_insert,mem_singleton] at val
    have lim := small i hi
    unfold r at zero
    rcases val with h|h|h|h|h|h|h|h|h <;> rw [h] at zero lim ⊢ <;> norm_num at *
  omega

/-- Input is the partition into triples and the one or two higher points.
    u is the contribution of the deficit-5 or deficit-6 point (or zero).
    v is the projection of the unique deficit-7 point. -/
theorem no_profiles {α : Type*} (T : Finset α) (L : α → ℤ) (u v : ℤ)
    (triples : ∀ i ∈ T, Allowed 3 (L i))
    (seven : Allowed 7 v)
    (profiles :
       (T.card = 47 ∧ u = 0 ∧ 4*v = -110) ∨
       (T.card = 42 ∧ Allowed 5 u ∧ 2*u+4*v = -110) ∨
       (T.card = 39 ∧ Allowed 6 u ∧ 3*u+4*v = -110))
    (total : (∑ i ∈ T, L i)+u+v = 286)
    (squares : (∑ i ∈ T, L i ^ 2)+u^2+v^2 = 3124) : False := by
  have hv := seven.2.2.2 rfl
  obtain ⟨card,hu,hv⟩ : T.card = 39 ∧ u = -10 ∧ v = -20 := by
    rcases profiles with ⟨_,_,h⟩|⟨_,five,h⟩|⟨card,six,h⟩
    · omega
    · have := five.2.1 rfl; omega
    · have := six.2.2.1 rfl; omega
  subst u v
  apply triple_offsets T (fun i => L i - 8)
  · intro i hi
    have val := (triples i hi).1 rfl
    simp only [mem_insert,mem_singleton] at val ⊢
    omega
  · rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul]
    norm_num
    omega
  · have expand (i) : (L i-8)^2 = L i^2 - 16*L i + 64 := by ring
    simp_rw [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card,nsmul_eq_mul]
    norm_num at squares ⊢
    omega

set_option maxHeartbeats 1000000 in
/-- Recover the integer projection and its allowed values directly
    from the twenty signed coordinates and two arbitrary real pads. -/
theorem column {ι : Type*} [Fintype ι] (s z : ι → ℤ) (a p q : ℝ) (d : ℤ)
    (card : Fintype.card ι = 20) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (imb : ∑ i, s i = 2)
    (hd : d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7)
    (ha : |a| ≤ 1/2)
    (mass : (∑ i, ((z i:ℝ)+a*s i))+p+q = d)
    (norm : (∑ i, ((z i:ℝ)+a*s i)^2)+p^2+q^2 = d) :
    ∃ L : ℤ, Allowed d L ∧
      (∑ i, (s i:ℝ)*((z i:ℝ)+a*s i))+10*(p+q) = L := by
  let n := ∑ i, z i ^ 2
  let b := ∑ i, s i*z i
  let k := d - ∑ i, z i
  have term (i : ι) : ((z i:ℝ)+a*s i)^2 =
      ((z i^2:ℤ):ℝ)+2*a*((s i*z i:ℤ):ℝ)+a^2 := by
    rcases sign i with h|h <;> rw [h] <;> push_cast <;> ring
  simp_rw [term,sum_add_distrib,← mul_sum,← Int.cast_sum,sum_const,card_univ,card,nsmul_eq_mul] at norm
  norm_num only [Nat.cast_ofNat] at norm
  change (n:ℝ)+2*a*b+20*a^2+p^2+q^2 = d at norm
  rw [sum_add_distrib,← mul_sum,← Int.cast_sum,← Int.cast_sum,imb] at mass
  have pads : (k:ℝ)-2*a = p+q := by
    unfold k
    push_cast at mass ⊢
    linarith
  refine ⟨b+10*k,?_,?_⟩
  · have lim : (n:ℝ)+2*a*b+20*a^2+((k:ℝ)-2*a)^2/2 ≤ d := by
      rw [pads]
      nlinarith only [norm,sq_nonneg (p-q)]
    have sq : (b:ℝ)^2 ≤ 20*n := by
      have h := sum_mul_sq_le_sq_mul_sq univ s z
      have one (i : ι) : s i ^ 2 = 1 := by rcases sign i with e|e <;> rw [e] <;> norm_num
      simp_rw [one,sum_const,card_univ,card,nsmul_eq_mul] at h
      norm_num at h
      exact_mod_cast h
    have dd : (d:ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
    have lim' : ((k:ℝ)-2*a)^2 ≤ 14 := by
      nlinarith only [dd,lim,sq,sq_nonneg ((b:ℝ)+20*a)]
    have bound : ((b:ℝ)+20*a)^2 ≤ 140 := by
      nlinarith only [dd,lim,sq,sq_nonneg ((k:ℝ)-2*a)]
    obtain ⟨lo,hi⟩ := abs_le.mp ha
    have hk : (-4:ℤ) ≤ k ∧ k ≤ 4 := by
      have aux : (-5:ℝ) < k ∧ (k:ℝ) < 5 := by constructor <;> nlinarith
      have : (-5:ℤ) < k ∧ k < 5 := by exact_mod_cast aux
      omega
    have hb : (-22:ℤ) ≤ b ∧ b ≤ 22 := by
      have aux : (-22:ℝ) ≤ b ∧ (b:ℝ) ≤ 22 := by constructor <;> nlinarith
      exact_mod_cast aux
    apply proj_allowed d n k b a hd hk hb _ _ ha lim
    · have eq : d-k-b = 2*∑ i, if s i = 1 then 0 else z i := by
        unfold k b
        rw [sub_sub_cancel,← sum_sub_distrib,mul_sum]
        apply sum_congr rfl
        intro i _
        rcases sign i with e|e <;> simp [e]; ring
      rw [eq]
      omega
    · unfold n k b
      rw [sub_sub_cancel]
      have count : ∑ _i : ι, (1:ℤ) = 20 := by simp [card]
      rw [show (∑ i, z i) - 2*(∑ i, s i*z i) - 18 =
          ∑ i, (z i - 2*(s i*z i) + s i - 1) by
            rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,imb,count]; ring,
          ← sum_neg_distrib]
      refine ⟨sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_⟩ <;>
        intro i _ <;> rcases sign i with e|e <;> try rw [e]
      all_goals
        rcases le_or_gt (z i) 0 with h|h
        · nlinarith
        · rcases le_or_gt (z i) 1 with h'|h' <;> nlinarith
  · have e (i : ι) : (s i:ℝ)*((z i:ℝ)+a*s i) = ((s i*z i:ℤ):ℝ)+a := by
      rcases sign i with h|h <;> rw [h] <;> push_cast <;> ring
    simp_rw [e,sum_add_distrib,← Int.cast_sum,sum_const,card_univ,card,nsmul_eq_mul]
    change (b : ℝ) + (20:ℕ)*a + 10*(p+q) = _
    rw [Int.cast_add,Int.cast_mul]
    norm_num
    linarith

end Seed135TwoPad

-- Seed135Frame
/- Adapted from the Left to Solve R3 reduction (PR 101570).
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Standalone check with the original H2 definition and dimension-independent
   helpers. The new seed has deficiency 22 and the frame uses 147 = 135+12. -/
namespace Seed135Frame
open Finset
open scoped BigOperators
/-- Extend every 135-block seed avoiding degree twelve to 136 blocks while retaining every old block. -/
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

section Incidence

lemma card_inter_one_of_existsUnique {S : Finset (Finset (Fin 157))}
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) :
    (b ∩ c).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa using hmeet b hb c hc hbc

lemma joined_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ((S.filter (x ∈ ·)).biUnion fun L => L.erase x).card = 12 * (S.filter (x ∈ ·)).card := by
  classical
  have hdisj : ((S.filter (x ∈ ·)) : Set (Finset (Fin 157))).PairwiseDisjoint
      fun L => L.erase x := by
    intro L hL M hM hne
    have hL' := mem_filter.mp hL
    have hM' := mem_filter.mp hM
    apply disjoint_left.mpr
    intro z hzL hzM
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hL'.1 M hM'.1 hne)
    exact (mem_erase.mp hzL).1 (h1.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzL).2, (mem_erase.mp hzM).2⟩)
      (mem_inter.mpr ⟨hL'.2, hM'.2⟩))
  rw [card_biUnion hdisj]
  have h12 : ∀ L ∈ S.filter (x ∈ ·), (L.erase x).card = 12 := fun L hL => by
    have hL' := mem_filter.mp hL
    rw [card_erase_of_mem hL'.2, hsize L hL'.1]
  rw [sum_congr rfl h12, sum_const, smul_eq_mul, mul_comm]

lemma deg_le_13 (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (S.filter (x ∈ ·)).card ≤ 13 := by
  have hsub : ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) ⊆ univ.erase x := by
    intro y hy
    rcases mem_biUnion.mp hy with ⟨L, _, hyL⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hyL).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [joined_card S hsize hmeet x, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hle
  omega

lemma holes_eq_sdiff (S : Finset (Finset (Fin 157))) (x : Fin 157) :
    univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) =
      univ \ insert x ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_biUnion, mem_erase,
    not_or, not_exists, not_and]
  constructor
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL _ hyL => hno L hL.1 hL.2 hyL⟩
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL hxL hyL => hno L ⟨hL, hxL⟩ hyx hyL⟩

lemma holes_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card =
      12 * (13 - (S.filter (x ∈ ·)).card) := by
  rw [holes_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hnot : x ∉ (S.filter (x ∈ ·)).biUnion fun L => L.erase x := by simp
  rw [card_insert_of_notMem hnot, joined_card S hsize hmeet x]
  have hle := deg_le_13 S hsize hmeet x
  omega

lemma sum_deg_eq (S : Finset (Finset (Fin 157))) (hsize : ∀ b ∈ S, b.card = 13) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card = 13 * S.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have hL : ∀ L ∈ S, (∑ x : Fin 157, if x ∈ L then 1 else 0) = 13 := fun L hL => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hsize L hL]
  rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_mul_pred_eq (S : Finset (Finset (Fin 157)))
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
      S.card * (S.card - 1) := by
  classical
  have hmul_sub : ∀ n : ℕ, n * (n - 1) = n * n - n := fun n => by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have h1 : ∀ x : Fin 157,
      (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
        ∑ p ∈ S.offDiag, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0 := by
    intro x
    rw [hmul_sub, ← offDiag_card, ← card_filter]
    congr 1
    ext ⟨L, M⟩
    simp only [mem_offDiag, mem_filter]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ p ∈ S.offDiag, (∑ x : Fin 157, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0) = 1 := by
    rintro ⟨L, M⟩ hp
    obtain ⟨hL, hM, hne⟩ := mem_offDiag.mp hp
    have hcard : (∑ x : Fin 157, if x ∈ L ∧ x ∈ M then 1 else 0) = (L ∩ M).card := by
      rw [← card_filter]
      congr 1; ext x; simp
    rw [hcard, hmeet L hL M hM hne]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one, offDiag_card, hmul_sub]

lemma sum_delta_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) = 286 := by
  have hsum := sum_deg_eq S hsize
  rw [hcard] at hsum
  have hle : ∀ x : Fin 157, (S.filter (x ∈ ·)).card ≤ 13 := deg_le_13 S hsize hmeet
  have hadd : (∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card)) +
      ∑ x : Fin 157, (S.filter (x ∈ ·)).card = ∑ _x : Fin 157, 13 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  omega

lemma sum_delta_sq_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 = 748 := by
  have h1 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ)) = 13 * 135 := by
    exact_mod_cast (hcard ▸ sum_deg_eq S hsize)
  have h2 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ) *
      (((S.filter (x ∈ ·)).card : ℤ) - 1)) = 135 * 134 := by
    have hn := sum_deg_mul_pred_eq S hmeet
    rw [hcard] at hn
    have hcast : ∀ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ) =
        ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      cases h : (S.filter (x ∈ ·)).card with
      | zero => simp
      | succ k => push_cast; ring
    have hz : (∑ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ)) =
        ((135 * 134 : ℕ) : ℤ) := by exact_mod_cast hn
    simp_rw [hcast] at hz
    simpa using hz
  have hsq : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 748 := by
    have hterm : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 =
        169 - 25 * ((S.filter (x ∈ ·)).card : ℤ) +
          ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      rw [Nat.cast_sub hle]
      push_cast
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  exact_mod_cast hsq

lemma sum_delta_excess_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 176 := by
  have h1 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 286 := by
    exact_mod_cast sum_delta_eq S hcard hsize hmeet
  have h2 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 748 := by
    exact_mod_cast sum_delta_sq_eq S hcard hsize hmeet
  have hterm : ∀ x : Fin 157,
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) =
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 -
        2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := fun _ => by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  linarith

lemma hole_delta_sum (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ∑ y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card) =
      (13 - (S.filter (x ∈ ·)).card) * (34 - (13 - (S.filter (x ∈ ·)).card)) := by
  classical
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  let D := S.filter (x ∈ ·)
  let Bbar := S.filter (x ∉ ·)
  have hBbar : Bbar.card = 135 - D.card := by
    have hdisj : Disjoint D Bbar := disjoint_left.mpr fun L h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : D ∪ Bbar = S := by ext L; simp only [D, Bbar, mem_union, mem_filter]; tauto
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcard] at h
    omega
  have hsum_deg : ∑ y ∈ H, (S.filter (y ∈ ·)).card =
      (13 - D.card) * Bbar.card := by
    have h1 : ∀ y ∈ H, (S.filter (y ∈ ·)).card = ∑ L ∈ Bbar, if y ∈ L then 1 else 0 := by
      intro y hy
      rw [← card_filter]
      congr 1
      ext L
      simp only [mem_filter, Bbar]
      have hy' := (mem_filter.mp hy).2
      constructor
      · rintro ⟨hLS, hyL⟩
        exact ⟨⟨hLS, fun hxL => hy'.2 L hLS hxL hyL⟩, hyL⟩
      · rintro ⟨⟨hLS, _⟩, hyL⟩
        exact ⟨hLS, hyL⟩
    rw [sum_congr rfl h1, sum_comm]
    have hL : ∀ L ∈ Bbar, (∑ y ∈ H, if y ∈ L then 1 else 0) = 13 - D.card := by
      intro L hL
      obtain ⟨hLS, hxL⟩ := mem_filter.mp hL
      have hcard_eq : (∑ y ∈ H, if y ∈ L then 1 else 0) = (L ∩ H).card := by
        rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hcard_eq]
      let J := D.biUnion fun M => M.erase x
      have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase x := by
        intro M hM K hK hne
        have hM' := mem_filter.mp hM
        have hK' := mem_filter.mp hK
        apply disjoint_left.mpr
        intro z hzM hzK
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet M hM'.1 K hK'.1 hne)
        exact (mem_erase.mp (mem_inter.mp hzM).2).1 (h1.unique
          (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hzM).2).2,
            (mem_erase.mp (mem_inter.mp hzK).2).2⟩)
          (mem_inter.mpr ⟨hM'.2, hK'.2⟩))
      have hLJ : (L ∩ J).card = D.card := by
        rw [inter_biUnion, card_biUnion hdisj]
        have heach : ∀ M ∈ D, (L ∩ M.erase x).card = 1 := fun M hM => by
          have hM' := mem_filter.mp hM
          have e : L ∩ M.erase x = L ∩ M := by
            ext z; by_cases hz : z = x
            · subst hz; simp [hxL]
            · simp [hz]
          rw [e]
          exact hmeet L hLS M hM'.1 (fun h => hxL (h ▸ hM'.2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_one]
      have hLH : L ∩ H = L \ J := by
        ext z
        simp only [mem_inter, mem_sdiff, H, J, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_erase, not_exists, not_and]
        constructor
        · rintro ⟨hzL, hzx, hno⟩
          exact ⟨hzL, fun M hM _ hzM => hno M (mem_filter.mp hM).1 (mem_filter.mp hM).2 hzM⟩
        · rintro ⟨hzL, hno⟩
          have hzx : z ≠ x := fun h => hxL (h ▸ hzL)
          exact ⟨hzL, hzx, fun M hMS hxM hzM => hno M (mem_filter.mpr ⟨hMS, hxM⟩) hzx hzM⟩
      rw [hLH]
      have hsplit := card_sdiff_add_card_inter L J
      rw [hLJ, hsize L hLS] at hsplit
      omega
    rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ y ∈ H, (S.filter (y ∈ ·)).card ≤ 13 := fun y _ => deg_le_13 S hsize hmeet y
  have hadd : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) +
      ∑ y ∈ H, (S.filter (y ∈ ·)).card = 13 * H.card := by
    rw [← sum_add_distrib, show (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card + (S.filter (y ∈ ·)).card)) =
      ∑ _y ∈ H, 13 from sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy),
      sum_const, smul_eq_mul, mul_comm]
  have hHcard : H.card = 12 * (13 - D.card) := holes_card S hsize hmeet x
  have hDle : D.card ≤ 13 := deg_le_13 S hsize hmeet x
  rw [hsum_deg, hBbar, hHcard] at hadd
  -- Arithmetic: sum + (13 - D) * (135 - D) = 156 * (13 - D)
  have hgoal : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) + (13 - D.card) * (135 - D.card) =
      (13 - D.card) * (34 - (13 - D.card)) + (13 - D.card) * (135 - D.card) := by
    rw [hadd]
    zify [hDle, show D.card ≤ 135 by omega, show 13 - D.card ≤ 34 by omega]
    ring
  exact Nat.add_right_cancel hgoal

lemma hole_delta_ge_two (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {x y : Fin 157} (hy : y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)) :
    2 ≤ 13 - (S.filter (y ∈ ·)).card := by
  have hle := deg_le_13 S hsize hmeet y
  have hne12 := hno12 y
  have hne13 : (S.filter (y ∈ ·)).card ≠ 13 := by
    intro h13
    have h0 := holes_card S hsize hmeet y
    rw [h13] at h0
    simp only [Nat.sub_self, mul_zero, card_eq_zero] at h0
    have hx_in : x ∈ univ.filter (fun z : Fin 157 => z ≠ y ∧ ∀ L ∈ S, y ∈ L → z ∉ L) := by
      have hy' := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, hy'.1.symm, fun L hLS hyL hxL => hy'.2 L hLS hxL hyL⟩
    rw [h0] at hx_in
    exact notMem_empty x hx_in
  omega

lemma delta_le_10 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    13 - (S.filter (x ∈ ·)).card ≤ 10 := by
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hsum := hole_delta_sum S hcard hsize hmeet x
  have hlb : 2 * H.card ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) := by
    calc 2 * H.card = ∑ _y ∈ H, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) :=
        sum_le_sum fun y hy => hole_delta_ge_two S hsize hmeet hno12 hy
  rw [hsum, holes_card S hsize hmeet x] at hlb
  by_contra hgt
  push Not at hgt
  have h1 : 13 - (S.filter (x ∈ ·)).card ≤ 13 := Nat.sub_le _ _
  have h2 : 13 - (S.filter (x ∈ ·)).card ≤ 34 := by omega
  zify [h2] at hlb
  nlinarith

lemma card_roots_ge_57 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    57 ≤ (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 286 := by
    have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 286 := by
      exact_mod_cast sum_delta_eq S hcard hsize hmeet
    rw [← htot]
    have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      by_cases h11 : (S.filter (x ∈ ·)).card = 11
      · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
        have hxX : x ∉ X := by simp [X, h11]
        simp [hxR, hxX, h11]
      · have hxR : x ∉ R := by simp [R, h11]
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · have hxX : x ∉ X := by simp [X, h13]
          simp [hxR, hxX, h13]
        · have hxX : x ∈ X := by simp [X]; omega
          simp [hxR, hxX]
    have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
      have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
        rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
          sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
      have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
          ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
        exact sum_congr rfl fun x hx => if_pos hx
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
    linarith
  have hsumW : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 176 := by
    have htot := sum_delta_excess_eq S hcard hsize hmeet
    rw [← htot, ← sum_subset (subset_univ X)]
    intro x _ hxX
    have hle := deg_le_13 S hsize hmeet x
    have hne12 := hno12 x
    simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
    have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
    rcases h02 with h | h <;> simp [h]
  have hdiff : 0 ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
    apply sum_nonneg
    intro x hx
    have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
    apply mul_nonneg <;> omega
  have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
      176 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hsumW, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have big : ∃ x ∈ X, 4 ≤ 13 - (S.filter (x ∈ ·)).card := by
    by_contra! h
    have hall : ∀ x ∈ X, 13 - (S.filter (x ∈ ·)).card = 3 := by
      intro x hx
      have hl : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      have := h x hx
      omega
    have he : (∑ _x ∈ X, (3 : ℤ)) = 176 := by
      rw [← hsumW]
      apply sum_congr rfl
      intro x hx
      rw [hall x hx]
      norm_num
    rw [sum_const, nsmul_eq_mul] at he
    omega
  obtain ⟨p,hp,hfour⟩ := big
  have gap : (4 : ℤ) ≤ 176 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hrel]
    refine le_trans ?_ (single_le_sum ?_ hp)
    · have ha : (4 : ℤ) ≤ ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℤ) := by exact_mod_cast hfour
      nlinarith
    · intro x hx
      have hl : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      apply mul_nonneg <;> omega
  change 57 ≤ R.card
  omega

lemma root_deg_ge_8 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    8 ≤ (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
  let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
  have hsum := hole_delta_sum S hcard hsize hmeet r
  have hHcard := holes_card S hsize hmeet r
  rw [hr] at hsum hHcard
  change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (34 - (13 - 11)) at hsum
  change H.card = 12 * (13 - 11) at hHcard
  have hXge : ∀ y ∈ HX, 3 ≤ 13 - (S.filter (y ∈ ·)).card := by
    intro y hy
    have h1 := hole_delta_ge_two S hsize hmeet hno12 (mem_filter.mp hy).1
    have h2 : (S.filter (y ∈ ·)).card ≠ 11 := (mem_filter.mp hy).2
    have h3 := deg_le_13 S hsize hmeet y
    omega
  have hsplit : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) =
      (∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card)) + ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) :=
    (sum_filter_add_sum_filter_not H (fun y => (S.filter (y ∈ ·)).card = 11) _).symm
  have hHRsum : ∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card) = 2 * HR.card := by
    have h2 : ∀ y ∈ HR, 13 - (S.filter (y ∈ ·)).card = 2 := fun y hy => by
      have := (mem_filter.mp hy).2; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hHXsum : 3 * HX.card ≤ ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) := by
    calc 3 * HX.card = ∑ _y ∈ HX, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hXge
  have hcards : HR.card + HX.card = H.card := by
    have hdisj : Disjoint HR HX := disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : HR ∪ HX = H := by ext y; simp only [HR, HX, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have heqHR : HR = univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s; simp only [HR, H, mem_filter, mem_univ, true_and]; tauto
  rw [← heqHR]
  omega

end Incidence

section EuclideanFrame

lemma exists_frame_135 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      Module.finrank ℝ V = 22 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 22 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0) := by
  classical
  -- Linear map A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L // L ∈ S} → ℝ)
  let A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L : Finset (Fin 157) // L ∈ S} → ℝ) :=
    { toFun := fun w L => ∑ p ∈ L.1, w.ofLp p
      map_add' := fun x y => by ext L; simp [sum_add_distrib]
      map_smul' := fun c x => by ext L; simp [mul_sum] }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := LinearMap.ker A
  -- Point degree vector r and deficiency vector delta in ℝ
  let r : Fin 157 → ℝ := fun p => ((S.filter (p ∈ ·)).card : ℝ)
  let delta : Fin 157 → ℝ := fun p => ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℝ)
  have hdelta_eq : ∀ p, delta p = 13 - r p := fun p => by
    simp only [delta, r]
    rw [Nat.cast_sub (deg_le_13 S hsize hmeet p)]
    norm_num
  have hsum_r_block : ∀ L ∈ S, ∑ p ∈ L, r p = 147 := by
    intro L hL
    have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 147 := by
      have h1 : ∀ p ∈ L, (S.filter (p ∈ ·)).card = ∑ M ∈ S, if p ∈ M then 1 else 0 := fun p _ => by
        rw [card_filter]
      rw [sum_congr rfl h1, sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then 1 else 0) = if M = L then 13 else 1 := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then 1 else 0) = (L ∩ M).card := by
          rw [← card_filter]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; simp [hsize M hM]
        · simp [hML, hmeet L hL M hM (Ne.symm hML)]
      rw [sum_congr rfl hM]
      have hsplit : ∑ M ∈ S, (if M = L then (13 : ℕ) else 1) = 12 + S.card := by
        have h1 : ∀ M ∈ S, (if M = L then (13 : ℕ) else 1) = (if M = L then 12 else 0) + 1 :=
          fun M _ => by split_ifs <;> rfl
        rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', if_pos hL, sum_const, smul_eq_mul, mul_one]
      rw [hsplit, hcard]
    have hcast : ((∑ p ∈ L, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = 147 := by exact_mod_cast hr_sum
    simpa [r] using hcast
  have hsum_r_L : ∀ L ∈ S, ∑ p ∈ L, r p = 147 := hsum_r_block
  -- Surjectivity of A gives finrank ℝ V = 22
  have hA_surj : Function.Surjective A := by
    intro b
    let sB : ℝ := ∑ L : {L // L ∈ S}, b L
    let w : EuclideanSpace ℝ (Fin 157) :=
      WithLp.toLp 2 (fun p : Fin 157 =>
        (1 / 12 : ℝ) * (∑ L : {L // L ∈ S}, if p ∈ L.1 then b L else 0) -
          (1 / 1764 : ℝ) * sB * r p)
    refine ⟨w, ?_⟩
    ext ⟨L, hL⟩
    change ∑ p ∈ L, ((1 / 12 : ℝ) * (∑ M : {M // M ∈ S}, if p ∈ M.1 then b M else 0) -
      (1 / 1764 : ℝ) * sB * r p) = b ⟨L, hL⟩
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hswap : ∑ p ∈ L, ∑ M : {M // M ∈ S}, (if p ∈ M.1 then b M else 0) =
        ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      have hcard' : (∑ p ∈ L, if p ∈ M.1 then b M else 0) = ((L ∩ M.1).card : ℝ) * b M := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
      rw [hcard']
      by_cases hML : M.1 = L
      · simp [hML, hsize L hL]
      · simp [hML, hmeet L hL M.1 M.2 (Ne.symm hML)]
    rw [hswap]
    have hsplit : ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
        12 * b ⟨L, hL⟩ + sB := by
      have h1 : ∀ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
          (if M = ⟨L, hL⟩ then 12 * b M else 0) + b M := by
        intro M
        by_cases h : M = ⟨L, hL⟩
        · subst h; simp; ring
        · have hne : M.1 ≠ L := fun h1 => h (Subtype.ext h1)
          simp [h, hne]
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rfl
    rw [hsplit]
    ring
  have hfinrank_V : Module.finrank ℝ V = 22 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hA_surj
    have htop : Module.finrank ℝ (LinearMap.range A) = 135 := by
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe, hcard]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 157)) = 157 := by
      rw [finrank_euclideanSpace_fin]
    have hker : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ V := rfl
    omega
  -- Construct y0 = 1 - (13/147) r in V
  let y0 : EuclideanSpace ℝ (Fin 157) := WithLp.toLp 2 (fun p => 1 - (13 / 147 : ℝ) * r p)
  have hy0_V : y0 ∈ V := by
    change A y0 = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (1 - (13 / 147 : ℝ) * r p) = 0
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL, ← mul_sum, hsum_r_L L hL]
    norm_num
  have hsum_r : ∑ p : Fin 157, r p = 13 * 135 := by
    have h := sum_deg_eq S hsize; rw [hcard] at h
    have hcast : ((∑ p : Fin 157, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = ((13 * 135 : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hsum_r_sq : ∑ p : Fin 157, r p ^ 2 = 135 * 147 := by
    have h2 := sum_deg_mul_pred_eq S hmeet; rw [hcard] at h2
    have hz1 : (∑ p : Fin 157, r p) = 13 * 135 := hsum_r
    have hz2 : ∑ p : Fin 157, r p * (r p - 1) = 135 * 134 := by
      have hcast : ∀ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ) =
          r p * (r p - 1) := by
        intro p; simp only [r]
        cases h : (S.filter (p ∈ ·)).card with
        | zero => simp
        | succ k => push_cast; ring
      have hr2 : (∑ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ)) =
          ((135 * 134 : ℕ) : ℝ) := by exact_mod_cast h2
      simp_rw [hcast] at hr2
      push_cast at hr2
      linarith [hr2]
    have hsq : ∑ p : Fin 157, r p ^ 2 = ∑ p : Fin 157, (r p * (r p - 1) + r p) :=
      sum_congr rfl fun _ _ => by ring
    rw [hsq, sum_add_distrib, hz2, hz1]; norm_num
  have hinner_eq : ∀ v w : EuclideanSpace ℝ (Fin 157),
      inner ℝ v w = ∑ p : Fin 157, v.ofLp p * w.ofLp p := fun v w => by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun p _ => by simp [mul_comm]
  have hy0_sq : inner ℝ y0 y0 = 38808 / 21609 := by
    rw [hinner_eq]
    have hexp : ∀ p : Fin 157, y0.ofLp p * y0.ofLp p =
        1 - (26 / 147 : ℝ) * r p + (169 / 21609 : ℝ) * r p ^ 2 := fun p => by
      simp only [y0]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_r, hsum_r_sq]
    norm_num
  -- Explicit orthogonal projection Pi onto V = ker A
  let Pi : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) := fun w =>
    WithLp.toLp 2 (fun p : Fin 157 =>
      w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p)
  have hPi_V : ∀ w, Pi w ∈ V := by
    intro w
    change A (Pi w) = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (w.ofLp p - (1 / 12 : ℝ) * (∑ M ∈ S, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) +
      (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p) = 0
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hsum_rw : ∑ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hswap : ∑ p ∈ L, ∑ M ∈ S, (if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
        12 * (∑ q ∈ L, w.ofLp q) + ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      rw [sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
          (if M = L then 12 * (∑ q ∈ M, w.ofLp q) else 0) + ∑ q ∈ M, w.ofLp q := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
            ((L ∩ M).card : ℝ) * (∑ q ∈ M, w.ofLp q) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; rw [inter_self, hsize M hM]; simp; ring
        · rw [hmeet L hL M hM (Ne.symm hML)]; simp [hML]
      rw [sum_congr rfl hM, sum_add_distrib, sum_ite_eq', if_pos hL]
    rw [hswap, hsum_rw]
    ring
  have hPi_fix : ∀ w ∈ V, Pi w = w := by
    intro w hw
    have hAw : ∀ L ∈ S, ∑ q ∈ L, w.ofLp q = 0 := fun L hL => by
      have h0 := congrFun hw ⟨L, hL⟩
      simpa [A] using h0
    have hrw : ∑ q : Fin 157, r q * w.ofLp q = 0 := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_eq_zero fun M hM => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw M hM
    ext p
    change w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
      (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p = w.ofLp p
    have h0 : ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) = 0 :=
      sum_eq_zero fun L hL => by rw [hAw L hL]; simp
    rw [h0, hrw]; ring
  have hPi_symm : ∀ v w, inner ℝ (Pi v) w = inner ℝ v (Pi w) := by
    intro v w
    rw [hinner_eq, hinner_eq]
    have hblock : ∀ a b : EuclideanSpace ℝ (Fin 157),
        ∑ p : Fin 157, (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
        ∑ L ∈ S, (∑ q ∈ L, a.ofLp q) * (∑ p ∈ L, b.ofLp p) := by
      intro a b
      have h0 : ∀ p : Fin 157,
          (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p := fun p => sum_mul _ _ _
      simp_rw [h0]
      rw [sum_comm]
      apply sum_congr rfl
      intro L _
      have h1 : ∀ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          if p ∈ L then (∑ q ∈ L, a.ofLp q) * b.ofLp p else 0 := fun p => by split_ifs <;> ring
      calc ∑ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p
          = ∑ p ∈ L, (∑ q ∈ L, a.ofLp q) * b.ofLp p := by
            simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = (∑ q ∈ L, a.ofLp q) * ∑ p ∈ L, b.ofLp p := (mul_sum _ _ _).symm
    have hlhs : ∑ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p)) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (∑ p : Fin 157, r p * w.ofLp p) := by
      have hexp : ∀ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, v.ofLp q) else 0) * w.ofLp p) +
          (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (r p * w.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    have hrhs : ∑ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p)) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (∑ p : Fin 157, r p * v.ofLp p) := by
      have hexp : ∀ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) * v.ofLp p) +
          (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (r p * v.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    rw [hlhs, hrhs]
    have hcomm : ∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p) =
        ∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  -- Define yhat = (147 / sqrt 38808) • y0, v0 = sqrt 22 • yhat, Pi_perp, u x
  let c_y : ℝ := 147 / Real.sqrt 38808
  let yhat : EuclideanSpace ℝ (Fin 157) := c_y • y0
  have hyhat_V : yhat ∈ V := V.smul_mem c_y hy0_V
  have hyhat_sq : inner ℝ yhat yhat = 1 := by
    rw [inner_smul_left, inner_smul_right, hy0_sq]
    simp only [c_y, conj_trivial]
    have h38 : Real.sqrt 38808 ^ 2 = 38808 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 38808 ≠ 0 := by positivity
    field_simp
    nlinarith [h38]
  let v0 : EuclideanSpace ℝ (Fin 157) := Real.sqrt 22 • yhat
  have hv0_V : v0 ∈ V := V.smul_mem _ hyhat_V
  have hv0_sq : inner ℝ v0 v0 = 22 := by
    rw [inner_smul_left, inner_smul_right, hyhat_sq]
    simp only [conj_trivial, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  let Pi_perp : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) :=
    fun w => Pi w - inner ℝ yhat w • yhat
  have hPip_V : ∀ w, Pi_perp w ∈ V := fun w => V.sub_mem (hPi_V w) (V.smul_mem _ hyhat_V)
  have hPip_orth : ∀ w, inner ℝ (Pi_perp w) yhat = 0 := fun w => by
    simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hyhat_sq, mul_one]
    rw [hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
    ring
  let eb : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    WithLp.toLp 2 (fun p => if p = x then (1 : ℝ) else 0)
  have hinner_eb : ∀ w x, inner ℝ w (eb x) = w.ofLp x := fun w x => by
    rw [hinner_eq]
    simp [eb]
  let u : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    Real.sqrt 12 • Pi_perp (eb x) + (delta x / Real.sqrt 22) • yhat
  have hu_V : ∀ x, u x ∈ V := fun x =>
    V.add_mem (V.smul_mem _ (hPip_V _)) (V.smul_mem _ hyhat_V)
  -- Gram matrix of u
  have hGram : ∀ x y : Fin 157,
      inner ℝ (u x) (u y) = (if x = y then (12 : ℝ) else 0) + 1 -
        ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
    intro x y
    have ho1 : inner ℝ (Pi_perp (eb x)) yhat = 0 := hPip_orth (eb x)
    have ho2 : inner ℝ yhat (Pi_perp (eb y)) = 0 := by
      rw [real_inner_comm]; exact hPip_orth (eb y)
    have hsplit : inner ℝ (u x) (u y) =
        12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 22 := by
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ho1, ho2, hyhat_sq, mul_zero, add_zero, zero_add, mul_one]
      have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      have h19 : Real.sqrt 22 * Real.sqrt 22 = 22 := Real.mul_self_sqrt (by norm_num)
      have hne19 : Real.sqrt 22 ≠ 0 := by positivity
      calc Real.sqrt 12 * (Real.sqrt 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y))) +
            delta y / Real.sqrt 22 * (delta x / Real.sqrt 22)
          = (Real.sqrt 12 * Real.sqrt 12) * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) +
            (delta x * delta y) / (Real.sqrt 22 * Real.sqrt 22) := by ring
        _ = 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 22 := by
            rw [h12, h19]
    have hPip_dot : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
        inner ℝ (Pi (eb x)) (eb y) - inner ℝ yhat (eb x) * inner ℝ yhat (eb y) := by
      have h1 : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
          inner ℝ (Pi_perp (eb x)) (Pi (eb y)) := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, ho1, mul_zero, sub_zero]
      rw [h1]
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial]
      have ha : inner ℝ (Pi (eb x)) (Pi (eb y)) = inner ℝ (Pi (eb x)) (eb y) := by
        rw [hPi_symm (eb x) (Pi (eb y)), hPi_fix (Pi (eb y)) (hPi_V _), ← hPi_symm]
      have hb : inner ℝ yhat (Pi (eb y)) = inner ℝ yhat (eb y) := by
        rw [real_inner_comm, hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
      rw [ha, hb]
    have hPi_eb : inner ℝ (Pi (eb x)) (eb y) =
        (if x = y then (1 : ℝ) else 0) -
        (1 / 12 : ℝ) * ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) +
        (1 / 1764 : ℝ) * r x * r y := by
      rw [hinner_eb]
      change (eb x).ofLp y - (1 / 12 : ℝ) * (∑ L ∈ S, if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * (eb x).ofLp q) * r y = _
      have heb_y : (eb x).ofLp y = if x = y then 1 else 0 := by simp [eb, eq_comm]
      have hsum_rx : ∑ q : Fin 157, r q * (eb x).ofLp q = r x := by simp [eb]
      have hsum_L : ∑ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
          ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
        have hterm : ∀ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
            if x ∈ L ∧ y ∈ L then (1 : ℝ) else 0 := by
          intro L _
          by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L <;> simp [eb, hxL, hyL]
        rw [sum_congr rfl hterm, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [heb_y, hsum_rx, hsum_L]
    have hyhat_eb : ∀ z, inner ℝ yhat (eb z) = c_y * (1 - (13 / 147 : ℝ) * r z) := fun z => by
      rw [hinner_eb]; rfl
    have hcy_sq : c_y * c_y = 21609 / 38808 := by
      simp only [c_y]
      have h38 : Real.sqrt 38808 * Real.sqrt 38808 = 38808 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 38808 ≠ 0 := by positivity
      field_simp
      nlinarith [h38]
    rw [hsplit, hPip_dot, hPi_eb, hyhat_eb x, hyhat_eb y, hdelta_eq x, hdelta_eq y]
    have hprod : c_y * (1 - 13 / 147 * r x) * (c_y * (1 - 13 / 147 * r y)) =
        (c_y * c_y) * ((1 - 13 / 147 * r x) * (1 - 13 / 147 * r y)) := by ring
    rw [hprod, hcy_sq]
    split_ifs <;> ring
  have hGram_diag : ∀ x, inner ℝ (u x) (u x) = delta x := fun x => by
    rw [hGram x x, if_pos rfl, hdelta_eq x]
    have hfilt : S.filter (fun L => x ∈ L ∧ x ∈ L) = S.filter (x ∈ ·) := by
      ext L; simp
    rw [hfilt]; simp only [r]; ring
  have hGram_off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := by
    intro x y hxy
    rw [hGram x y, if_neg hxy]
    by_cases hno : ∀ L ∈ S, x ∈ L → y ∉ L
    · have hemp : S.filter (fun L => x ∈ L ∧ y ∈ L) = ∅ := by
        ext L; simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hLS hxL hyL => hno L hLS hxL hyL
      rw [hemp, if_pos hno]; norm_num
    · push Not at hno
      obtain ⟨L0, hL0S, hxL0, hyL0⟩ := hno
      have hsing : S.filter (fun L => x ∈ L ∧ y ∈ L) = {L0} := by
        ext L
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hLS, hxL, hyL⟩
          by_contra hne
          have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hLS L0 hL0S hne)
          exact hxy (h1.unique (mem_inter.mpr ⟨hxL, hxL0⟩) (mem_inter.mpr ⟨hyL, hyL0⟩))
        · rintro rfl; exact ⟨hL0S, hxL0, hyL0⟩
      rw [hsing, card_singleton, if_neg (by push Not; exact ⟨L0, hL0S, hxL0, hyL0⟩)]
      norm_num
  have hv0_u : ∀ x, inner ℝ v0 (u x) = delta x := fun x => by
    simp only [v0, u, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (Pi_perp (eb x)) yhat, hPip_orth, hyhat_sq]
    have hne : Real.sqrt 22 ≠ 0 := by positivity
    field_simp
    ring
  have hsum_L_u : ∀ L ∈ S, ∑ x ∈ L, u x = v0 := by
    intro L hL
    have hsub_zero : inner ℝ ((∑ x ∈ L, u x) - v0) ((∑ x ∈ L, u x) - v0) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq]
      have h1 : inner ℝ (∑ x ∈ L, u x) v0 = 22 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) v0 = 13 - r x := fun x _ => by
          rw [real_inner_comm, hv0_u, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      have h2 : inner ℝ v0 (∑ x ∈ L, u x) = 22 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x ∈ L, u x) (∑ x ∈ L, u x) = 22 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) (∑ y ∈ L, u y) = 13 - r x := by
          intro x hx
          rw [inner_sum]
          have hxy : ∀ y ∈ L, inner ℝ (u x) (u y) = if y = x then delta x else 0 := by
            intro y hy
            by_cases h : y = x
            · subst h; rw [if_pos rfl, hGram_diag]
            · rw [if_neg h, hGram_off x y (Ne.symm h), if_neg]
              push Not; exact ⟨L, hL, hx, hy⟩
          rw [sum_congr rfl hxy, sum_ite_eq' L x, if_pos hx, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  have hsum_all_u : ∑ x : Fin 157, u x = (13 : ℝ) • v0 := by
    have hsub_zero : inner ℝ ((∑ x : Fin 157, u x) - (13 : ℝ) • v0)
        ((∑ x : Fin 157, u x) - (13 : ℝ) • v0) = 0 := by
      have hsum_delta : ∑ x : Fin 157, delta x = 286 := by
        have h := sum_delta_eq S hcard hsize hmeet
        have hc : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) : ℕ) : ℝ) = ((286 : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_sum, Nat.cast_ofNat] at hc
        exact hc
      have h1 : inner ℝ (∑ x : Fin 157, u x) v0 = 286 := by
        rw [sum_inner]
        have ht : ∀ x : Fin 157, inner ℝ (u x) v0 = delta x := fun x => by
          rw [real_inner_comm]; exact hv0_u x
        rw [sum_congr rfl fun x _ => ht x, hsum_delta]
      have h2 : inner ℝ v0 (∑ x : Fin 157, u x) = 286 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x : Fin 157, u x) (∑ y : Fin 157, u y) = 3718 := by
        rw [sum_inner]
        have hx : ∀ x : Fin 157, inner ℝ (u x) (∑ y : Fin 157, u y) = 13 * delta x := by
          intro x
          rw [inner_sum]
          have hsplit : ∑ y : Fin 157, inner ℝ (u x) (u y) =
              inner ℝ (u x) (u x) + ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) :=
            (add_sum_erase univ (fun y => inner ℝ (u x) (u y)) (mem_univ x)).symm
          rw [hsplit, hGram_diag]
          have hoff : ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) =
              ((univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card : ℝ) := by
            have h1' : ∀ y ∈ univ.erase x, inner ℝ (u x) (u y) =
                if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := fun y hy =>
              hGram_off x y (Ne.symm (mem_erase.mp hy).1)
            have hfeq : (univ.erase x).filter (fun y => ∀ L ∈ S, x ∈ L → y ∉ L) =
                univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) := by
              ext y; simp [mem_erase]
            rw [sum_congr rfl h1', sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
              mul_one, hfeq]
          rw [hoff, holes_card S hsize hmeet x]
          simp only [delta, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [sum_congr rfl fun x _ => hx x, ← mul_sum, hsum_delta]
        norm_num
      have h13_1 : inner ℝ (∑ x : Fin 157, u x) ((13 : ℝ) • v0) = 13 * 286 := by
        rw [inner_smul_right, h1]
      have h13_2 : inner ℝ ((13 : ℝ) • v0) (∑ x : Fin 157, u x) = 13 * 286 := by
        rw [inner_smul_left, conj_trivial, h2]
      have h13_v : inner ℝ ((13 : ℝ) • v0) ((13 : ℝ) • v0) = 169 * 22 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hv0_sq]; norm_num
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h13_1, h13_2, h13_v]
      norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  -- Tight Frame Identity on V
  have htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0 := by
    intro w hw w' hw'
    have hwu : ∀ z ∈ V, ∀ x : Fin 157,
        inner ℝ z (u x) = Real.sqrt 12 * (Pi_perp z).ofLp x +
          (inner ℝ z v0 / 22) * delta x := by
      intro z hz x
      have h1 : inner ℝ z (Pi_perp (eb x)) = (Pi_perp z).ofLp x := by
        rw [← hinner_eb (Pi_perp z) x]
        simp only [Pi_perp, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial]
        rw [hPi_symm z (eb x), real_inner_comm yhat z]
        ring
      have h2 : inner ℝ z yhat = inner ℝ z v0 / Real.sqrt 22 := by
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 22 ≠ 0 := by positivity
        field_simp
      simp only [u, inner_add_right, inner_smul_right, h1, h2]
      have h19 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 22 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hPip_delta : ∀ z ∈ V, ∑ x : Fin 157, (Pi_perp z).ofLp x * delta x = 0 := by
      intro z hz
      have hzp : Pi_perp z ∈ V := hPip_V z
      have hAw : ∀ L ∈ S, ∑ q ∈ L, (Pi_perp z).ofLp q = 0 := fun L hL => by
        have h0 := congrFun hzp ⟨L, hL⟩; simpa [A] using h0
      have hr0 : ∑ x : Fin 157, (Pi_perp z).ofLp x * r x = 0 := by
        have h1 : ∀ x : Fin 157, (Pi_perp z).ofLp x * r x =
            ∑ L ∈ S, if x ∈ L then (Pi_perp z).ofLp x else 0 := by
          intro x
          simp only [r, card_filter, Nat.cast_sum, mul_sum]
          exact sum_congr rfl fun L _ => by split_ifs <;> simp
        simp_rw [h1]; rw [sum_comm]
        exact sum_eq_zero fun L hL => by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw L hL
      have hy0_0 : inner ℝ (Pi_perp z) y0 = 0 := by
        have h := hPip_orth z
        simp only [yhat, inner_smul_right] at h
        have hne : c_y ≠ 0 := by simp only [c_y]; positivity
        exact (mul_eq_zero.mp h).resolve_left hne
      have h1_0 : ∑ x : Fin 157, (Pi_perp z).ofLp x = 0 := by
        rw [hinner_eq] at hy0_0
        have hexp : ∀ x : Fin 157, (Pi_perp z).ofLp x * y0.ofLp x =
            (Pi_perp z).ofLp x - (13 / 147 : ℝ) * ((Pi_perp z).ofLp x * r x) := fun x => by
          simp only [y0]; ring
        simp_rw [hexp, sum_sub_distrib, ← mul_sum, hr0] at hy0_0
        linarith
      have hterm : ∀ x : Fin 157, (Pi_perp z).ofLp x * delta x =
          13 * (Pi_perp z).ofLp x - (Pi_perp z).ofLp x * r x := fun x => by
        rw [hdelta_eq x]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, h1_0, hr0]
      norm_num
    have hdelta_sq : ∑ x : Fin 157, delta x * delta x = 748 := by
      have h := sum_delta_sq_eq S hcard hsize hmeet
      have hz : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 : ℕ) : ℝ) = ((748 : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hz
      have hsq : ∀ x : Fin 157, delta x * delta x = delta x ^ 2 := fun x => (sq (delta x)).symm
      simp_rw [hsq]
      exact hz
    have hPip_inner : inner ℝ (Pi_perp w) (Pi_perp w') =
        inner ℝ w w' - inner ℝ w v0 * inner ℝ w' v0 / 22 := by
      have h1 : inner ℝ (Pi_perp w) (Pi_perp w') = inner ℝ (Pi_perp w) (Pi w') := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, hPip_orth w, mul_zero, sub_zero]
      rw [h1, hPi_fix w' hw']
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hPi_fix w hw]
      have h2 : ∀ z, inner ℝ yhat z = inner ℝ z v0 / Real.sqrt 22 := fun z => by
        rw [real_inner_comm]
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 22 ≠ 0 := by positivity
        field_simp
      rw [h2 w, h2 w']
      have h19 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 22 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hterm : ∀ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
        (Real.sqrt 12 * (inner ℝ w' v0 / 22)) * ((Pi_perp w).ofLp x * delta x) +
        (Real.sqrt 12 * (inner ℝ w v0 / 22)) * ((Pi_perp w').ofLp x * delta x) +
        ((inner ℝ w v0 * inner ℝ w' v0) / 484) * (delta x * delta x) := by
      intro x
      rw [hwu w hw x, hwu w' hw' x]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 12 * (Pi_perp w).ofLp x + inner ℝ w v0 / 22 * delta x) *
            (Real.sqrt 12 * (Pi_perp w').ofLp x + inner ℝ w' v0 / 22 * delta x)
          = Real.sqrt 12 ^ 2 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
            (Real.sqrt 12 * (inner ℝ w' v0 / 22)) * ((Pi_perp w).ofLp x * delta x) +
            (Real.sqrt 12 * (inner ℝ w v0 / 22)) * ((Pi_perp w').ofLp x * delta x) +
            ((inner ℝ w v0 * inner ℝ w' v0) / 484) * (delta x * delta x) := by ring
        _ = _ := by rw [h12]
    simp_rw [hterm, sum_add_distrib, ← mul_sum, hPip_delta w hw, hPip_delta w' hw', hdelta_sq]
    rw [← hinner_eq (Pi_perp w) (Pi_perp w'), hPip_inner]
    ring
  exact ⟨V, u, v0, hfinrank_V, hu_V, hv0_V, hGram_diag, hGram_off, hsum_L_u, hsum_all_u,
    hv0_u, hv0_sq, htight⟩

lemma new_block_of_unit_int (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hwV : w ∈ V)
    (hw_norm : inner ℝ w w = 1) (hw_v0 : inner ℝ w v0 = 1)
    (hw_int : ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  have hsum1 : ∑ x : Fin 157, inner ℝ w (u x) = 13 := by
    rw [← inner_sum, hsum_all, inner_smul_right, hw_v0]; norm_num
  have hsum2 : ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w (u x) = 13 := by
    rw [htight w hwV w hwV, hw_norm, hw_v0]; norm_num
  have hzero : ∑ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) = 0 := by
    have h : ∀ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) =
        inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x) := fun _ => by ring
    simp_rw [h, sum_sub_distrib, hsum2, hsum1]; norm_num
  have hnn : ∀ x ∈ (univ : Finset (Fin 157)), 0 ≤ inner ℝ w (u x) * (inner ℝ w (u x) - 1) := by
    intro x _
    obtain ⟨k, hk⟩ := hw_int x
    rw [hk]
    have hkz : (0 : ℤ) ≤ k * (k - 1) := by
      rcases le_or_gt k 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast hkz
  have h01 : ∀ x : Fin 157, inner ℝ w (u x) = 0 ∨ inner ℝ w (u x) = 1 := by
    intro x
    have hx := (sum_eq_zero_iff_of_nonneg hnn).mp hzero x (mem_univ x)
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let N : Finset (Fin 157) := univ.filter (fun x => inner ℝ w (u x) = 1)
  have hind : ∀ x : Fin 157, inner ℝ w (u x) = if x ∈ N then 1 else 0 := by
    intro x
    rcases h01 x with h | h
    · have : x ∉ N := by simp [N, h]
      simp [this, h]
    · have : x ∈ N := by simp [N, h]
      simp [this, h]
  refine ⟨N, ?_, ?_⟩
  · have hN : (N.card : ℝ) = 13 := by
      rw [← hsum1]
      simp_rw [hind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hN
  · intro L hL
    have hNL : ((N ∩ L).card : ℝ) = 1 := by
      have h1 : ∑ x ∈ L, inner ℝ w (u x) = 1 := by
        rw [← inner_sum, hsum_L L hL, hw_v0]
      rw [← h1]
      simp_rw [hind, ← sum_filter]
      have heq : L.filter (· ∈ N) = N ∩ L := by ext x; simp [and_comm]
      rw [heq, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hNL


end EuclideanFrame

/-- Remaining geometric obligation. A single direction works for every point. -/
def IntegralDirection : Prop :=
  ∀ (S : Finset (Finset (Fin 157))), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 22 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 22 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)

theorem extend_of_direction (direction : IntegralDirection) : H2 := by
  classical
  intro S hc hs hm hn
  have meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => card_inter_one_of_existsUnique hm hb hd h
  obtain ⟨V,u,v,F⟩ := exists_frame_135 S hc hs meet
  obtain ⟨w,hw,h1,h2,hi⟩ := direction S hc hs meet hn V u v F
  obtain ⟨_,_,_,_,_,lines,total,_,_,tight⟩ := F
  obtain ⟨N,size,cross⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 hi
  have fresh : N ∉ S := by
    intro mem
    have bad := cross N mem
    rw [inter_self, size] at bad
    omega
  refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, hc]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact size
    · exact hs b hb
  · intro b hb c hd h
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
    · exact absurd rfl h
    · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
    · have eq := cross b hbS
      rw [inter_comm] at eq
      simpa using card_eq_one_iff_existsUnique.mp eq
    · exact hm b hbS c hdS h

end Seed135Frame

-- Seed135Profiles

/- Deficits 3 through 10 occur a through i times (skipping h for the
   perpendicular squared length). The total excess budget is 176.
   Enumerate the counts by decreasing cost and solve for the last count.
   All checks reduce in the kernel, without native compilation. -/
namespace Seed135Profiles

def mass (a b c d e f g i : ℕ) := 3*a + 4*b + 5*c + 6*d + 7*e + 8*f + 9*g + 10*i
def count (a b c d e f g i : ℕ) := a + b + c + d + e + f + g + i
def det (n q : ℕ) := n*(176+2*q)-q*q
def den (n q : ℕ) := 169*(176+2*q)+1156*n-(884*q+det n q)

private def scan (test : ℕ → Bool) : ℕ → Bool
  | 0 => test 0
  | k+1 => test (k+1) && scan test k

private theorem scan_spec {test : ℕ → Bool} {k : ℕ} (h : scan test k = true)
    (j : ℕ) (hj : j ≤ k) : test j = true := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j
            exact h
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : j = k+1
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

private def test (a b c d e f g i : ℕ) : Bool :=
  let q := mass a b c d e f g i
  let n := count a b c d e f g i
  let R := (286-q)/2
  let D := det n q
  let T := den n q
  if 2*R+q != 286 || (i != 0 && R < 120) || (g != 0 && R < 99) ||
      (f != 0 && R < 80) || (e != 0 && R < 63) then true
  else decide (
    q*q ≤ n*(176+2*q) ∧ 0 < T ∧ 57 ≤ R ∧ 153*(12*D) ≤ 376*T ∧
    (R < 62 → R = 57 ∧ a = 56 ∧ b = 1 ∧ c+d+e+f+g+i = 0) ∧
    (22*T ≤ 21*(12*D) → 14 ≤ a) ∧
    (30*T ≤ 21*(12*D) → 23 ≤ a) ∧
    (46*T ≤ 21*(12*D) → 39 ≤ a) ∧
    (2*T ≤ 12*D → 32 ≤ a ∧ c+d+e+f+g+i ≤ 3) ∧
    (11*T ≤ 5*(12*D) → b+f+g+i = 0 ∧ e = 1 ∧
      ((a = 47 ∧ c = 0 ∧ d = 0) ∨ (a = 42 ∧ c = 1 ∧ d = 0) ∨
       (a = 39 ∧ c = 0 ∧ d = 1))))

private def check : Bool :=
  scan (fun i => let u := 176-80*i
    scan (fun g => let v := u-63*g
      scan (fun f => let w := v-48*f
        scan (fun e => let x := w-35*e
          scan (fun d => let y := x-24*d
            scan (fun c => let z := y-15*c
              scan (fun b => let t := z-8*b
                t % 3 != 0 || test (t/3) b c d e f g i) (z/8))
            (y/15))
          (x/24))
        (w/35))
      (v/48))
    (u/63))
  (176/80)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem verified : check = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem bounds {a b c d e f g i R : ℕ}
    (cost : 3*a + 8*b + 15*c + 24*d + 35*e + 48*f + 63*g + 80*i = 176)
    (total : 2*R + mass a b c d e f g i = 286)
    (ge7 : e ≠ 0 → 63 ≤ R) (ge8 : f ≠ 0 → 80 ≤ R)
    (ge9 : g ≠ 0 → 99 ≤ R) (ge10 : i ≠ 0 → 120 ≤ R) :
    let q := mass a b c d e f g i
    let n := count a b c d e f g i
    let D := det n q
    let T := den n q
    q*q ≤ n*(176+2*q) ∧ 0 < T ∧ 57 ≤ R ∧ 153*(12*D) ≤ 376*T ∧
    (R < 62 → R = 57 ∧ a = 56 ∧ b = 1 ∧ c+d+e+f+g+i = 0) ∧
    (22*T ≤ 21*(12*D) → 14 ≤ a) ∧
    (30*T ≤ 21*(12*D) → 23 ≤ a) ∧
    (46*T ≤ 21*(12*D) → 39 ≤ a) ∧
    (2*T ≤ 12*D → 32 ≤ a ∧ c+d+e+f+g+i ≤ 3) ∧
    (11*T ≤ 5*(12*D) → b+f+g+i = 0 ∧ e = 1 ∧
      ((a = 47 ∧ c = 0 ∧ d = 0) ∨ (a = 42 ∧ c = 1 ∧ d = 0) ∨
       (a = 39 ∧ c = 0 ∧ d = 1))) := by
  have hi := scan_spec verified i (by omega)
  have hg := scan_spec hi g (by omega)
  have hf := scan_spec hg f (by omega)
  have he := scan_spec hf e (by omega)
  have hd := scan_spec he d (by omega)
  have hc := scan_spec hd c (by omega)
  have hb := scan_spec hc b (by omega)
  have last : 176-80*i-63*g-48*f-35*e-24*d-15*c-8*b = 3*a := by omega
  dsimp only at hb
  rw [last] at hb
  have h3 : 3*a%3 = 0 := by omega
  have ha : 3*a/3 = a := by omega
  rw [h3, ha] at hb
  have ht : test a b c d e f g i = true := hb
  unfold test at ht
  dsimp only at ht
  have hr : (286-mass a b c d e f g i)/2 = R := by omega
  rw [hr] at ht
  split at ht
  · rename_i bad
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at bad
    omega
  exact of_decide_eq_true ht


end Seed135Profiles

-- Seed135Counts
namespace Seed135Frame
open Finset

lemma high_mass (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) := by
  intro d
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have he : ∀ y : Fin 157, (if d y ≤ 2 then 0 else d y) + (if y ∈ H then 6 else 0)
      ≤ d y + (if y ∈ H then 2*d y else 0) := by
    intro y
    by_cases hy : y ∈ H
    · have h : 2 ≤ d y := hole_delta_ge_two S hs hm hn hy
      rw [if_pos hy, if_pos hy]
      split <;> omega
    · rw [if_neg hy, if_neg hy]
      split <;> omega
  have h := sum_le_sum (s := univ) fun y _ => he y
  have hu : univ.filter (fun y => y ∈ H) = H := by ext; simp
  have size : H.card = 12*d x := holes_card S hs hm x
  have mass : ∑ y ∈ H, d y = d x*(34-d x) := hole_delta_sum S hc hs hm x
  have total : ∑ y, d y = 286 := sum_delta_eq S hc hs hm
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hu, sum_const,
      smul_eq_mul, size, total, ← mul_sum, mass] at h
  omega

open Seed135Profiles

def freq (d : Fin 157 → ℕ) (j : ℕ) := (univ.filter (fun x => d x = j)).card

set_option maxHeartbeats 1000000 in
lemma by_value (d : Fin 157 → ℕ) (rangeD : ∀ x, d x ≤ 10 ∧ d x ≠ 1)
    (f : ℕ → ℕ) (hz : f 0 = 0) :
    ∑ x, f (d x) = f 2*freq d 2 + f 3*freq d 3 + f 4*freq d 4 +
      f 5*freq d 5 + f 6*freq d 6 + f 7*freq d 7 + f 8*freq d 8 +
      f 9*freq d 9 + f 10*freq d 10 := by
  have e (j : ℕ) : f j * freq d j = ∑ x, if d x = j then f j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rfl
  simp_rw [e, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  obtain ⟨le,ne⟩ := rangeD x
  interval_cases d x <;> (first | contradiction | norm_num [hz])

set_option maxHeartbeats 2000000 in
theorem profile_of_incidence
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    let X := univ.filter (fun x => 3 ≤ d x)
    let q := ∑ x ∈ X, d x
    let n := X.card
    let D := det n q
    let T := den n q
    (∑ x ∈ X, d x ^ 2) = 176 + 2*q ∧ q*q ≤ n*(176+2*q) ∧
      0 < T ∧ 153*(12*D) ≤ 376*T ∧
      (2*T ≤ 12*D → 32 ≤ freq d 3 ∧
        freq d 5+freq d 6+freq d 7+freq d 8+freq d 9+freq d 10 ≤ 3) := by
  intro d X q n D T
  have rangeD (x) : d x ≤ 10 ∧ d x ≠ 1 := by
    refine ⟨delta_le_10 S hc hs hm hn x, ?_⟩
    have := hn x
    unfold d
    omega
  let a := freq d
  have total : 2*a 2 + mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) = 286 := by
    have h : ∑ x, d x = 286 := sum_delta_eq S hc hs hm
    have t := by_value d rangeD (fun i => i) rfl
    unfold mass a
    omega
  have eqn : n = count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then 1 else 0) rfl
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at t
    norm_num [count,n,X,a] at t ⊢
    exact t
  have eqq : q = mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i else 0) rfl
    rw [← sum_filter] at t
    norm_num [mass,q,X,a] at t ⊢
    exact t
  have cost : 3*a 3 + 8*a 4 + 15*a 5 + 24*a 6 + 35*a 7 + 48*a 8 + 63*a 9 + 80*a 10 = 176 := by
    have h : ∑ x, d x ^ 2 = 748 := sum_delta_sq_eq S hc hs hm
    have t := by_value d rangeD (fun i => i^2) rfl
    change ∑ x, d x ^ 2 = _ at t
    norm_num at t
    unfold mass at total
    unfold a at total ⊢
    omega
  have ss : (∑ x ∈ X, d x ^ 2) = 176 + 2*q := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i^2 else 0) rfl
    rw [← sum_filter] at t
    rw [eqq]
    norm_num [X,mass,a] at cost t ⊢
    omega
  have ge (k : ℕ) (hk : a k ≠ 0) : q + 6*(12*k) ≤ 286+2*(k*(34-k)) := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hk : 0 < (univ.filter (fun x => d x = k)).card)
    have h := high_mass S hc hs hm hn x
    change (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) at h
    have he (y) : (if d y ≤ 2 then 0 else d y) = if 3 ≤ d y then d y else 0 := by split <;> split <;> omega
    simp_rw [he] at h
    rw [← sum_filter, (mem_filter.mp hx).2] at h
    exact h
  have h := bounds cost total
  rw [← eqq] at total
  have r := h (fun p => by have := ge 7 p; norm_num at this; omega)
    (fun p => by have := ge 8 p; norm_num at this; omega)
    (fun p => by have := ge 9 p; norm_num at this; omega)
    (fun p => by have := ge 10 p; norm_num at this; omega)
  unfold T D
  rw [eqn,eqq]
  exact ⟨by rw [← eqq]; exact ss, r.1,r.2.1,r.2.2.2.1,r.2.2.2.2.2.2.2.2.1⟩

end Seed135Frame

-- Seed135Projection

namespace Seed135Profiles
open Finset

/- Cauchy with the adjugate of the two-column Gram matrix.
   No division by its determinant is needed, so this covers singular
   profiles too. The combined vector is orthogonal to 34−13d. -/
theorem projection (X : Finset (Fin 157)) (d : Fin 157 → ℕ) (z : Fin 157 → ℝ)
    (h : ℝ) (hh : 0 ≤ h)
    (ss : ∑ x ∈ X, (d x)^2 = 176 + 2*(∑ x ∈ X, d x))
    (sz : ∑ x ∈ X, z x = 13*h)
    (sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h)
    (szz : ∑ x ∈ X, (z x)^2 = 12*h + h^2)
    (hp : 0 < den X.card (∑ x ∈ X, d x))
    (hd : (∑ x ∈ X, d x)*(∑ x ∈ X, d x) ≤ X.card*(176+2*(∑ x ∈ X, d x))) :
    h*(den X.card (∑ x ∈ X, d x) : ℝ) ≤ 12*(det X.card (∑ x ∈ X, d x) : ℝ) := by
  let q := ∑ x ∈ X, d x
  let n := X.card
  let D := (det n q : ℝ)
  let T := (den n q : ℝ)
  let t : ℝ := 176+2*q
  have ts : ∑ x ∈ X, (d x : ℝ)^2 = t := by
    unfold t q
    exact_mod_cast ss
  have qs : ∑ x ∈ X, (d x : ℝ) = (q : ℝ) := by simp [q]
  have dform : D = (n : ℝ)*t-q*q := by
    unfold D det t
    rw [Nat.cast_sub (show q*q ≤ n*(176+2*q) from hd)]
    push_cast
    ring
  have tform : T = 169*t+1156*n-(884*q+D) := by
    have pos : 0 < 169*(176+2*q)+1156*n-(884*q+det n q) := hp
    have le : 884*q+det n q ≤ 169*(176+2*q)+1156*n := by omega
    unfold T den t D
    rw [Nat.cast_sub le]
    push_cast
    ring
  let a : ℝ := 13*t-34*q
  let b : ℝ := 34*n-13*q
  let w (x : Fin 157) := a+b*d x
  have dot : ∑ x ∈ X, w x*z x = (T+D)*h := by
    have expand (x : Fin 157) : w x*z x = a*z x + b*((d x : ℝ)*z x) := by unfold w; ring
    simp_rw [expand]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sz, sdz, tform]
    unfold a b
    ring
  have norm : ∑ x ∈ X, w x^2 = (T+D)*D := by
    have expand (x : Fin 157) : w x^2 =
        a^2+(2*a*b)*d x+b^2*(d x : ℝ)^2 := by unfold w; ring
    simp_rw [expand]
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, qs, ts, tform, dform]
    unfold a b n
    ring
  have cs := sum_mul_sq_le_sq_mul_sq X w z
  rw [dot, norm, szz] at cs
  change h*T ≤ 12*D
  have pd : 0 ≤ D := Nat.cast_nonneg _
  rcases hh.eq_or_lt with eq|pos
  · rw [← eq, zero_mul]
    positivity
  have pt : 0 < T := Nat.cast_pos.mpr hp
  apply le_of_mul_le_mul_left _ (show 0 < (T+D)*h by positivity)
  nlinarith only [cs]

end Seed135Profiles

-- Seed135High20
namespace Seed135Frame
open Finset Seed135Profiles Seed135TwoPad

/- Specialized incidence profile and residual estimates for two pads.
   The two thresholds use the same kernel certificate as Seed135Counts. -/
set_option maxHeartbeats 2000000 in
private theorem profile20
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    let X := univ.filter (fun x => 3 ≤ d x)
    let q := ∑ x ∈ X, d x
    let n := X.card
    let D := det n q
    let T := den n q
    (∑ x ∈ X, d x ^ 2) = 176 + 2*q ∧ q*q ≤ n*(176+2*q) ∧
      0 < T ∧ (11*T ≤ 5*(12*D) → freq d 4+freq d 8+freq d 9+freq d 10 = 0 ∧ freq d 7 = 1 ∧
      ((freq d 3 = 47 ∧ freq d 5 = 0 ∧ freq d 6 = 0) ∨
       (freq d 3 = 42 ∧ freq d 5 = 1 ∧ freq d 6 = 0) ∨
       (freq d 3 = 39 ∧ freq d 5 = 0 ∧ freq d 6 = 1))) := by
  intro d X q n D T
  have rangeD (x) : d x ≤ 10 ∧ d x ≠ 1 := by
    refine ⟨delta_le_10 S hc hs hm hn x, ?_⟩
    have := hn x
    unfold d
    omega
  let a := freq d
  have total : 2*a 2 + mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) = 286 := by
    have h : ∑ x, d x = 286 := sum_delta_eq S hc hs hm
    have t := by_value d rangeD (fun i => i) rfl
    unfold mass a
    omega
  have eqn : n = count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then 1 else 0) rfl
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at t
    norm_num [count,n,X,a] at t ⊢
    exact t
  have eqq : q = mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i else 0) rfl
    rw [← sum_filter] at t
    norm_num [mass,q,X,a] at t ⊢
    exact t
  have cost : 3*a 3 + 8*a 4 + 15*a 5 + 24*a 6 + 35*a 7 + 48*a 8 + 63*a 9 + 80*a 10 = 176 := by
    have h : ∑ x, d x ^ 2 = 748 := sum_delta_sq_eq S hc hs hm
    have t := by_value d rangeD (fun i => i^2) rfl
    change ∑ x, d x ^ 2 = _ at t
    norm_num at t
    unfold mass at total
    unfold a at total ⊢
    omega
  have ss : (∑ x ∈ X, d x ^ 2) = 176 + 2*q := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i^2 else 0) rfl
    rw [← sum_filter] at t
    rw [eqq]
    norm_num [X,mass,a] at cost t ⊢
    omega
  have ge (k : ℕ) (hk : a k ≠ 0) : q + 6*(12*k) ≤ 286+2*(k*(34-k)) := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hk : 0 < (univ.filter (fun x => d x = k)).card)
    have h := high_mass S hc hs hm hn x
    change (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) at h
    have he (y) : (if d y ≤ 2 then 0 else d y) = if 3 ≤ d y then d y else 0 := by split <;> split <;> omega
    simp_rw [he] at h
    rw [← sum_filter, (mem_filter.mp hx).2] at h
    exact h
  have h := bounds cost total
  rw [← eqq] at total
  have r := h (fun p => by have := ge 7 p; norm_num at this; omega)
    (fun p => by have := ge 8 p; norm_num at this; omega)
    (fun p => by have := ge 9 p; norm_num at this; omega)
    (fun p => by have := ge 10 p; norm_num at this; omega)
  unfold T D
  rw [eqn,eqq]
  exact ⟨by rw [← eqq]; exact ss, r.1,r.2.1,r.2.2.2.2.2.2.2.2.2⟩

private theorem singleton_projection (I : Finset (Fin 157)) (L : Fin 157 → ℤ)
    (d : ℤ) (hc : I.card ≤ 1) (h : ∀ x ∈ I, Allowed d (L x)) :
    let t := ∑ x ∈ I, L x
    (∑ x ∈ I, L x ^ 2) = t^2 ∧ (I.card = 0 → t = 0) ∧
      (I.card = 1 → Allowed d t) := by
  rcases Nat.eq_zero_or_pos I.card with he|he
  · rw [card_eq_zero.mp he]
    simp
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show I.card = 1 by omega)
  simp
  exact h x (by simp)

set_option maxHeartbeats 2000000 in
private theorem sum_profiles (d : Fin 157 → ℕ) (L : Fin 157 → ℤ)
    (possible : ∀ x, 3 ≤ d x → d x = 3 ∨ d x = 5 ∨ d x = 6 ∨ d x = 7)
    (seven : freq d 7 = 1)
    (cases : (freq d 3 = 47 ∧ freq d 5 = 0 ∧ freq d 6 = 0) ∨
             (freq d 3 = 42 ∧ freq d 5 = 1 ∧ freq d 6 = 0) ∨
             (freq d 3 = 39 ∧ freq d 5 = 0 ∧ freq d 6 = 1))
    (valid : ∀ x, 3 ≤ d x → Allowed (d x) (L x))
    (total : ∑ x ∈ univ.filter (fun x => 3 ≤ d x), L x = 286)
    (square : ∑ x ∈ univ.filter (fun x => 3 ≤ d x), L x^2 = 3124)
    (weight : ∑ x ∈ univ.filter (fun x => 3 ≤ d x), ((d x:ℤ)-3)*L x = -110) :
    False := by
  let F (k : ℕ) := univ.filter (fun x => d x = k)
  have he (x) (j : ℕ) (h : x ∈ F j) : d x = j := (mem_filter.mp h).2
  have allowed (j : ℕ) (hj : 3 ≤ j) (x) (hx : x ∈ F j) : Allowed j (L x) := by
    have ha := he x j hx
    rw [← ha]
    exact valid x (by omega)
  have split (f : Fin 157 → ℤ) :
      ∑ x ∈ univ.filter (fun x => 3 ≤ d x), f x =
        (∑ x ∈ F 3, f x)+(∑ x ∈ F 5, f x)+(∑ x ∈ F 6, f x)+(∑ x ∈ F 7, f x) := by
    unfold F
    simp_rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : 3 ≤ d x
    · rcases possible x h with e|e|e|e <;> simp [e]
    · split_ifs <;> omega
  rw [split] at total square weight
  have wt (k : ℕ) : ∑ x ∈ F k, ((d x:ℤ)-3)*L x = ((k:ℤ)-3) * ∑ x ∈ F k, L x := by
    rw [mul_sum]
    exact sum_congr rfl (fun x hx => by rw [he x k hx])
  simp_rw [wt] at weight
  norm_num at weight
  change (F 7).card = 1 at seven
  have c5 : (F 5).card ≤ 1 := by change freq d 5 ≤ 1; omega
  have c6 : (F 6).card ≤ 1 := by change freq d 6 ≤ 1; omega
  obtain ⟨s5,z5,v5⟩ := singleton_projection (F 5) L 5 c5 (allowed 5 (by decide))
  obtain ⟨s6,z6,v6⟩ := singleton_projection (F 6) L 6 c6 (allowed 6 (by decide))
  obtain ⟨s7,_,v7⟩ := singleton_projection (F 7) L 7 seven.le (allowed 7 (by decide))
  rw [s5,s6,s7] at square
  have finish := fun u => no_profiles (F 3) L u _ (allowed 3 (by decide)) (v7 seven)
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [z5 b,z6 c] at total weight square
    exact finish 0 (Or.inl ⟨a,rfl,by linarith⟩) (by linarith) (by linarith)
  · rw [z6 c] at total weight square
    exact finish _ (Or.inr (Or.inl ⟨a,v5 b,by linarith⟩)) (by linarith) (by linarith)
  · rw [z5 b] at total weight square
    exact finish _ (Or.inr (Or.inr ⟨a,v6 c,by linarith⟩)) (by linarith) (by linarith)

set_option maxHeartbeats 2000000 in
theorem high20
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0)
    (hh : inner ℝ w w = 11/5)
    (allowed : ∀ x, let d := 13 - (S.filter (x ∈ ·)).card
                    d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 →
                      ∃ L : ℤ, Allowed d L ∧ 10*inner ℝ w (u x) = (L:ℝ)) : False := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let X := univ.filter (fun x => 3 ≤ d x)
  let z := fun x => inner ℝ w (u x)
  let h := inner ℝ w w
  have zero (x) (hx : x ∉ X) : z x = 0 := by
    have low : d x < 3 := by simpa [X] using hx
    by_cases he : d x = 0
    · have hu : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from he]
        norm_num
      unfold z
      rw [inner_self_eq_zero.mp hu, inner_zero_right]
    · apply orth
      have := hno12 x
      unfold d at *
      omega
  have sz : ∑ x ∈ X, z x = 13*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => zero x hx)]
    unfold z h
    rw [← inner_sum,total,inner_smul_right,proj]
  have sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by rw [zero x hx,mul_zero])]
    have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d z h
    linarith
  have szz : ∑ x ∈ X, z x ^ 2 = 12*h+h^2 := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by simp [zero x hx])]
    unfold z h
    simp_rw [sq]
    rw [htight w hw w hw, proj]
  obtain ⟨ss,hd,hp,high⟩ := profile20 S hcard hsize hmeet hno12
  let T := den X.card (∑ x ∈ X, d x)
  let D := det X.card (∑ x ∈ X, d x)
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from hp)
  have bound : h*(T : ℝ) ≤ 12*(D : ℝ) :=
    projection X d z h (real_inner_self_nonneg) ss sz sdz szz hp hd
  change h = 11/5 at hh
  have he : 11*T ≤ 5*(12*D) := by
    have step : (11:ℝ)*T ≤ 5*(12*(D:ℝ)) := by rw [hh] at bound; linarith
    exact_mod_cast step
  obtain ⟨none,seven,profiles⟩ := high he
  change freq d 4 + freq d 8 + freq d 9 + freq d 10 = 0 at none
  have possible (x) (hx : 3 ≤ d x) : d x = 3 ∨ d x = 5 ∨ d x = 6 ∨ d x = 7 := by
    have hu : d x ≤ 10 := delta_le_10 S hcard hsize hmeet hno12 x
    have pos : 0 < freq d (d x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    by_contra bad
    have alt : d x = 4 ∨ d x = 8 ∨ d x = 9 ∨ d x = 10 := by omega
    rcases alt with e|e|e|e <;> rw [e] at pos <;> omega
  have existsL (x) : ∃ L : ℤ, 3 ≤ d x → Allowed (d x) L ∧ 10*z x = (L:ℝ) := by
    by_cases hx : 3 ≤ d x
    · obtain ⟨L,hL⟩ := allowed x (possible x hx)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose L data using existsL
  apply sum_profiles d L possible seven profiles (fun x hx => (data x hx).1)
  · have e : ∑ x ∈ X, (L x:ℝ) = 286 := by
      rw [sum_congr rfl (fun x hx => (data x (mem_filter.mp hx).2).2.symm), ← mul_sum,sz,hh]
      norm_num
    exact_mod_cast e
  · have e : ∑ x ∈ X, (L x:ℝ)^2 = 3124 := by
      have eq (x) (hx : x ∈ X) : (L x:ℝ)^2 = 100*(z x)^2 := by
        rw [← (data x (mem_filter.mp hx).2).2]
        ring
      rw [sum_congr rfl eq, ← mul_sum,szz,hh]
      norm_num
    exact_mod_cast e
  · have e : ∑ x ∈ X, ((d x:ℝ)-3)*(L x:ℝ) = -110 := by
      have eq (x) (hx : x ∈ X) : ((d x:ℝ)-3)*(L x:ℝ) = 10*((d x:ℝ)*z x)-30*z x := by
        rw [← (data x (mem_filter.mp hx).2).2]
        ring
      rw [sum_congr rfl eq,sum_sub_distrib,← mul_sum, ← mul_sum,sdz,sz,hh]
      norm_num
    exact_mod_cast e

end Seed135Frame

-- Seed135Graph

/- Adapted from the root graph, unsigned edge model and assembly in
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Seed136Tree is the rank-11 variant of the simple basis and tree classification section. -/
namespace Seed135Frame
open Seed136Frame
open Finset
open scoped BigOperators

section RootGraphAndRank

lemma card_common_holes_roots
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (r s : Fin 157)
    (hr : (S.filter (r ∈ ·)).card = 11) (hs : (S.filter (s ∈ ·)).card = 11)
    (hrs_orth : inner ℝ (u r) (u s) = 0) :
    ((univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
      (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 := by
  classical
  let T := (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
    (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)
  have htot := htight (u r) (huV r) (u s) (huV s)
  have hrv0 : inner ℝ (u r) v0 = 2 := by rw [real_inner_comm, hv0_u, hr]; norm_num
  have hsv0 : inner ℝ (u s) v0 = 2 := by rw [real_inner_comm, hv0_u, hs]; norm_num
  rw [hrs_orth, hrv0, hsv0] at htot
  have hnn : ∀ x : Fin 157, 0 ≤ inner ℝ (u r) (u x) * inner ℝ (u s) (u x) := by
    intro x
    have h1 : 0 ≤ inner ℝ (u r) (u x) := by
      by_cases h : r = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff r x h]; split_ifs <;> norm_num
    have h2 : 0 ≤ inner ℝ (u s) (u x) := by
      by_cases h : s = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff s x h]; split_ifs <;> norm_num
    exact mul_nonneg h1 h2
  have hle : (T.card : ℝ) ≤ 4 := by
    calc (T.card : ℝ)
        = ∑ _t ∈ T, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ t ∈ T, inner ℝ (u r) (u t) * inner ℝ (u s) (u t) :=
          sum_congr rfl fun t ht => by
            obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
            rw [h1, h2, mul_one]
      _ ≤ ∑ x : Fin 157, inner ℝ (u r) (u x) * inner ℝ (u s) (u x) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _ => hnn x
      _ = 4 := by linarith
  exact_mod_cast hle

end RootGraphAndRank
section UnsignedEdgeModel

lemma root_system_unsigned_edge_model
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))
    (hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 22)
    (hdeg12 : ∀ r ∈ R, 8 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m0 : ℕ) (_ : m0 ≤ 23) (a b : {r // r ∈ R} → Fin m0),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s}) ∧
      (∀ i : Fin m0, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨α, _, hα_diag, hα_off, hα_ind, hα_Z, hα_conn⟩ :=
    exists_simple_root_basis R u hdiag hoff hconn
  obtain ⟨m, hm_le, β, hβ_gram⟩ :=
    tree_classification_AD hrank_lo α hα_diag hα_off hα_ind hα_conn
  have hm21 : m ≤ 23 := by omega
  -- Transfer Gram matrix to z : {r // r ∈ R} → Fin m → ℤ
  choose c hc using fun r : {r // r ∈ R} => hα_Z r.1 r.2
  let z : {r // r ∈ R} → Fin m → ℤ := fun r t => ∑ i, c r i * β i t
  have hz_gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) := by
    intro r s
    rw [hc r, hc s, sum_inner]
    have h1 : ∀ i, inner ℝ ((c r i : ℝ) • α i) (∑ j, (c s j : ℝ) • α j) =
        ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
      intro i
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hβ_gram i j]; ring
    simp_rw [h1]
    have h2 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
      apply sum_congr rfl; intro t _
      simp only [z, Int.cast_sum, Int.cast_mul]
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring
    rw [h2]
    calc ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)
        = ∑ i, ∑ j, ∑ t : Fin m, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ = ∑ i, ∑ t : Fin m, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          rw [sum_comm]
  -- Each z r has squared norm 2, so exact support size 2 with entries ±1!
  have hz_sq2 : ∀ r : {r // r ∈ R}, ∑ t : Fin m, z r t ^ 2 = 2 := by
    intro r
    have h := hz_gram r r
    rw [hdiag r.1 r.2] at h
    have hcast : ((∑ t : Fin m, z r t ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [sq] using h.symm
    exact_mod_cast hcast
  have hz_pm1 : ∀ r : {r // r ∈ R}, ∀ t : Fin m, z r t = 0 ∨ z r t = 1 ∨ z r t = -1 := by
    intro r t
    have hle : z r t ^ 2 ≤ 2 := by
      rw [← hz_sq2 r]
      exact single_le_sum (fun x _ => sq_nonneg (z r x)) (mem_univ t)
    have hlt2 : z r t < 2 := by nlinarith
    have hgt2 : -2 < z r t := by nlinarith
    omega
  have hz_supp2 : ∀ r : {r // r ∈ R}, (univ.filter (fun t : Fin m => z r t ≠ 0)).card = 2 := by
    intro r
    have hsum : ∑ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 2 := by
      rw [← hz_sq2 r]
      exact sum_subset (subset_univ _) fun t _ ht => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht; simp [ht]
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 1 := by
      intro t ht
      have hne : z r t ≠ 0 := (mem_filter.mp ht).2
      rcases hz_pm1 r t with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  -- No two distinct roots share the same 2-element support!
  have hsupp_inj : ∀ r1 r2 : {r // r ∈ R}, r1 ≠ r2 →
      univ.filter (fun t : Fin m => z r1 t ≠ 0) ≠ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by
    intro r1 r2 hr12 heq
    obtain ⟨i, j, hij, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
    have hsupp2 : univ.filter (fun t : Fin m => z r2 t ≠ 0) = {i, j} := heq.symm.trans hsupp1
    have hzero1 : ∀ t : Fin m, t ≠ i → t ≠ j → z r1 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hzero2 : ∀ t : Fin m, t ≠ i → t ≠ j → z r2 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hne1i : z r1 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne1j : z r1 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne2i : z r2 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hne2j : z r2 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hdot12 : ∑ t : Fin m, z r1 t * z r2 t = z r1 i * z r2 i + z r1 j * z r2 j := by
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht; rw [hzero1 t ht.1 ht.2, zero_mul]),
        sum_insert (by simp [hij]), sum_singleton]
    have hdot12_real : inner ℝ (u r1.1) (u r2.1) = ((z r1 i * z r2 i + z r1 j * z r2 j : ℤ) : ℝ) := by
      rw [hz_gram r1 r2, ← hdot12]; push_cast; rfl
    have hdot12_0 : inner ℝ (u r1.1) (u r2.1) = 0 ∧ z r1 i * z r2 i + z r1 j * z r2 j = 0 := by
      rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h0 | h1
      · refine ⟨h0, ?_⟩
        rw [h0] at hdot12_real; exact_mod_cast hdot12_real.symm
      · exfalso
        rw [h1] at hdot12_real
        have hz1 : z r1 i * z r2 i + z r1 j * z r2 j = 1 := by exact_mod_cast hdot12_real.symm
        have hp1 : z r1 i * z r2 i = 1 ∨ z r1 i * z r2 i = -1 := by
          rcases hz_pm1 r1 i with h|h|h <;> rcases hz_pm1 r2 i with h'|h'|h'
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h' hne2i
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2i
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        have hp2 : z r1 j * z r2 j = 1 ∨ z r1 j * z r2 j = -1 := by
          rcases hz_pm1 r1 j with h|h|h <;> rcases hz_pm1 r2 j with h'|h'|h'
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h' hne2j
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2j
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        omega
    -- Every neighbor s of r1 in R has inner (u r2) (u s) = 1!
    have hsub_nb : R.filter (fun s => inner ℝ (u r1.1) (u s) = 1) ⊆
        R.filter (fun s => inner ℝ (u r1.1) (u s) = 1 ∧ inner ℝ (u r2.1) (u s) = 1) := by
      intro s hs
      obtain ⟨hsR, hs1⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hsR, hs1, ?_⟩
      let sr : {r // r ∈ R} := ⟨s, hsR⟩
      have hds1 : z r1 i * z sr i + z r1 j * z sr j = 1 := by
        have h := hz_gram r1 sr
        rw [hs1] at h
        have hsum : ∑ t : Fin m, (z r1 t : ℝ) * (z sr t : ℝ) =
            ((z r1 i * z sr i + z r1 j * z sr j : ℤ) : ℝ) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
            simp only [mem_insert, mem_singleton, not_or] at ht
            rw [hzero1 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton]
          push_cast; ring
        rw [hsum] at h
        exact_mod_cast h.symm
      have hds2_eq : inner ℝ (u r2.1) (u s) = ((z r2 i * z sr i + z r2 j * z sr j : ℤ) : ℝ) := by
        have h := hz_gram r2 sr
        rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
          simp only [mem_insert, mem_singleton, not_or] at ht
          rw [hzero2 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton] at h
        push_cast; exact h
      have hs_ne2 : s ≠ r2.1 := by
        intro h; subst h; rw [hdot12_0.1] at hs1; norm_num at hs1
      have hds2_ge0 : (0 : ℝ) ≤ inner ℝ (u r2.1) (u s) := by
        rcases hoff r2.1 r2.2 s hsR hs_ne2.symm with h | h <;> linarith
      rw [hds2_eq] at hds2_ge0 ⊢
      have hz_ge0 : 0 ≤ z r2 i * z sr i + z r2 j * z sr j := by exact_mod_cast hds2_ge0
      have hz_eq1 : z r2 i * z sr i + z r2 j * z sr j = 1 := by
        have h1_pm : z r1 i = 1 ∨ z r1 i = -1 := (hz_pm1 r1 i).resolve_left hne1i
        have h1j_pm : z r1 j = 1 ∨ z r1 j = -1 := (hz_pm1 r1 j).resolve_left hne1j
        have h2_pm : z r2 i = 1 ∨ z r2 i = -1 := (hz_pm1 r2 i).resolve_left hne2i
        have h2j_pm : z r2 j = 1 ∨ z r2 j = -1 := (hz_pm1 r2 j).resolve_left hne2j
        have hxor : (z sr i = 0 ∧ (z sr j = 1 ∨ z sr j = -1)) ∨
            ((z sr i = 1 ∨ z sr i = -1) ∧ z sr j = 0) := by
          rcases hz_pm1 sr i with si|si|si <;> rcases hz_pm1 sr j with sj|sj|sj
          · rw [si, sj] at hds1; norm_num at hds1
          · left; exact ⟨si, Or.inl sj⟩
          · left; exact ⟨si, Or.inr sj⟩
          · right; exact ⟨Or.inl si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · right; exact ⟨Or.inr si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
        rcases hxor with ⟨si0, sj_pm⟩ | ⟨si_pm, sj0⟩
        · rw [si0, mul_zero, zero_add] at hz_ge0 ⊢
          rcases h2j_pm with a|a <;> rcases sj_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
        · rw [sj0, mul_zero, add_zero] at hz_ge0 ⊢
          rcases h2_pm with a|a <;> rcases si_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
      rw [hz_eq1]; norm_num
    have h12 := hdeg12 r1.1 r1.2
    have h4 := hcommon4 r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) hdot12_0.1
    have hle := card_le_card hsub_nb
    omega
  -- Consistent sign at every active coordinate!
  have hsign_eq : ∀ t : Fin m, ∀ r1 r2 : {r // r ∈ R},
      z r1 t ≠ 0 → z r2 t ≠ 0 → z r1 t = z r2 t := by
    intro t r1 r2 h1 h2
    by_cases hr12 : r1 = r2
    · rw [hr12]
    · obtain ⟨i1, j1, hij1, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
      obtain ⟨i2, j2, hij2, hsupp2⟩ := Finset.card_eq_two.mp (hz_supp2 r2)
      -- Intersection of the two supports is strictly {t}
      have ht1 : t ∈ ({i1, j1} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
      have ht2 : t ∈ ({i2, j2} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, h2⟩
      have hinter_eq : (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
          (univ.filter (fun x : Fin m => z r2 x ≠ 0)) = {t} := by
        apply eq_of_subset_of_card_le
        · have hne_supp := hsupp_inj r1 r2 hr12
          have hcard_lt : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card < 2 := by
            have hle := card_le_card (inter_subset_left (s₁ := univ.filter (fun x => z r1 x ≠ 0))
              (s₂ := univ.filter (fun x => z r2 x ≠ 0)))
            rw [hz_supp2 r1] at hle
            by_contra hge
            have heq2 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
                (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 2 := by omega
            have hsub1 := eq_of_subset_of_card_le inter_subset_left (by rw [hz_supp2 r1, heq2])
            have hsub2 := eq_of_subset_of_card_le inter_subset_right (by rw [hz_supp2 r2, heq2])
            exact hne_supp (hsub1.symm.trans hsub2)
          have ht_in : t ∈ (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0)) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          have hcard1 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 1 := by
            have := card_pos.mpr ⟨t, ht_in⟩; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          rw [hw] at ht_in ⊢
          have htw : t = w := mem_singleton.mp ht_in
          rw [htw]
        · rw [card_singleton]
          exact card_pos.mpr ⟨t, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩
      have hdot : inner ℝ (u r1.1) (u r2.1) = ((z r1 t * z r2 t : ℤ) : ℝ) := by
        rw [hz_gram r1 r2]
        rw [← sum_subset (subset_univ ({t} : Finset (Fin m))) (fun x _ hx => by
          have hxt : x ≠ t := by simpa using hx
          by_contra hne
          have h1' : z r1 x ≠ 0 := fun h => hne (by simp [h])
          have h2' : z r2 x ≠ 0 := fun h => hne (by simp [h])
          have hm : x ∈ ({t} : Finset (Fin m)) := hinter_eq ▸
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'⟩, mem_filter.mpr ⟨mem_univ _, h2'⟩⟩
          exact hxt (mem_singleton.mp hm)), sum_singleton]
        push_cast; rfl
      have hge0 : (0 : ℝ) ≤ inner ℝ (u r1.1) (u r2.1) := by
        rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h | h <;> linarith
      rw [hdot] at hge0
      have hz_ge0 : 0 ≤ z r1 t * z r2 t := by exact_mod_cast hge0
      rcases (hz_pm1 r1 t).resolve_left h1 with ha|ha <;>
        rcases (hz_pm1 r2 t).resolve_left h2 with hb|hb
      · rw [ha, hb]
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb]
  -- Trim to active vertices V0 and flip signs!
  let V0 : Finset (Fin m) := univ.filter (fun t : Fin m => ∃ r : {r // r ∈ R}, z r t ≠ 0)
  let m0 : ℕ := V0.card
  have hm0_le : m0 ≤ 23 := by
    have : V0.card ≤ m := (card_le_card (subset_univ V0)).trans (by simp)
    omega
  let eV : Fin m0 ≃ {t : Fin m // t ∈ V0} := (Fintype.equivFinOfCardEq (by simp [m0])).symm
  let σ : Fin m → ℤ := fun t =>
    if h : ∃ r : {r // r ∈ R}, z r t ≠ 0 then z h.choose t else 1
  have hσ_sq : ∀ t : Fin m, σ t * σ t = 1 := by
    intro t
    by_cases h : ∃ r : {r // r ∈ R}, z r t ≠ 0
    · simp only [σ, dif_pos h]
      rcases hz_pm1 h.choose t with h0 | h1 | h1
      · exact absurd h0 h.choose_spec
      · simp [h1]
      · simp [h1]
    · simp only [σ, dif_neg h, mul_one]
  have hflip : ∀ (r : {r // r ∈ R}) (t : Fin m),
      σ t * z r t = if z r t ≠ 0 then 1 else 0 := by
    intro r t
    by_cases hne : z r t ≠ 0
    · have hex : ∃ s : {s // s ∈ R}, z s t ≠ 0 := ⟨r, hne⟩
      simp only [σ, dif_pos hex, if_pos hne]
      rw [hsign_eq t hex.choose r hex.choose_spec hne]
      rcases hz_pm1 r t with h0 | h1 | h1
      · exact absurd h0 hne
      · simp [h1]
      · simp [h1]
    · push Not at hne; simp [hne]
  -- Extract the 2 active endpoints (a r, b r) in Fin m0 for each root r
  have hsupp_V0 : ∀ r : {r // r ∈ R},
      (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card = 2 := by
    intro r
    have hcard_eq : (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card =
        (univ.filter (fun t : Fin m => z r t ≠ 0)).card := by
      apply Finset.card_bij (fun i _ => (eV i).1)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eV.injective (Subtype.ext h)
      · intro t ht
        have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp ht).2⟩
        refine ⟨eV.symm ⟨t, htV⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
        · simp [Equiv.apply_symm_apply]
    rw [hcard_eq, hz_supp2 r]
  choose a b hab hsupp_ab using fun r : {r // r ∈ R} => Finset.card_eq_two.mp (hsupp_V0 r)
  refine ⟨m0, hm0_le, a, b, hab, ?_, ?_, ?_⟩
  · -- Distinct edges
    intro r1 r2 hr12 heq
    apply hsupp_inj r1 r2 hr12
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h1
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r1, h1⟩
      let i := eV.symm ⟨t, htV⟩
      have hi1 : i ∈ ({a r1, b r1} : Finset (Fin m0)) := by
        rw [← hsupp_ab r1]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h1⟩
      rw [heq, ← hsupp_ab r2] at hi1
      simpa [i] using (mem_filter.mp hi1).2
    · intro h2
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r2, h2⟩
      let i := eV.symm ⟨t, htV⟩
      have hi2 : i ∈ ({a r2, b r2} : Finset (Fin m0)) := by
        rw [← hsupp_ab r2]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h2⟩
      rw [← heq, ← hsupp_ab r1] at hi2
      simpa [i] using (mem_filter.mp hi2).2
  · -- Every vertex in Fin m0 is active
    intro i
    obtain ⟨r, hr⟩ := (mem_filter.mp (eV i).2).2
    have hi : i ∈ ({a r, b r} : Finset (Fin m0)) := by
      rw [← hsupp_ab r]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
    exact ⟨r, by simpa using hi⟩
  · -- Exact Gram match
    intro r s
    rw [hz_gram r s]
    have hstep1 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t ∈ V0, ((σ t * z r t : ℤ) : ℝ) * ((σ t * z s t : ℤ) : ℝ) := by
      rw [← sum_subset (subset_univ V0) (fun t _ ht => by
        simp only [V0, mem_filter, mem_univ, true_and, not_exists, not_not] at ht
        rw [ht r]; simp)]
      apply sum_congr rfl; intro t _
      have hsq : ((σ t * σ t : ℤ) : ℝ) = 1 := by rw [hσ_sq t]; norm_num
      push_cast at hsq ⊢
      calc (z r t : ℝ) * (z s t : ℝ)
          = ((σ t : ℝ) * (σ t : ℝ)) * ((z r t : ℝ) * (z s t : ℝ)) := by rw [hsq, one_mul]
        _ = (σ t : ℝ) * (z r t : ℝ) * ((σ t : ℝ) * (z s t : ℝ)) := by ring
    rw [hstep1]
    apply Finset.sum_bij (fun t ht => eV.symm ⟨t, ht⟩)
    · intro _ _; exact mem_univ _
    · intro t1 h1 t2 h2 heq
      exact congrArg Subtype.val (eV.symm.injective heq)
    · intro i _; exact ⟨(eV i).1, (eV i).2, by simp⟩
    · intro t ht
      rw [hflip r t, hflip s t]
      have hm : ∀ (w : {r // r ∈ R}),
          (z w t ≠ 0) ↔ (eV.symm ⟨t, ht⟩ = a w ∨ eV.symm ⟨t, ht⟩ = b w) := by
        intro w
        have h1 : eV.symm ⟨t, ht⟩ ∈ ({a w, b w} : Finset (Fin m0)) ↔
            eV.symm ⟨t, ht⟩ ∈ univ.filter (fun i : Fin m0 => z w (eV i).1 ≠ 0) := by
          rw [hsupp_ab w]
        simpa [Equiv.apply_symm_apply] using h1.symm
      by_cases hr : z r t ≠ 0 <;> by_cases hs : z s t ≠ 0 <;>
        simp [hr, hs, (hm r).mp, (hm s).mp, mt (hm r).mpr, mt (hm s).mpr]

end UnsignedEdgeModel

section EdgeModelWalks

lemma edge_model_gram_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ) :
    inner ℝ (∑ r : {r // r ∈ R}, c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
      ∑ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) := by
  rw [sum_inner]
  have h1 : ∀ r : {r // r ∈ R},
      inner ℝ (c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
        ∑ s : {r // r ∈ R}, c1 r * c2 s *
          ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0) := by
    intro r
    rw [inner_sum]
    apply sum_congr rfl; intro s _
    rw [inner_smul_left, inner_smul_right, conj_trivial, hgram r s]; ring
  simp_rw [h1]
  have h2 : ∑ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
      (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) =
      ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
        c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
    apply sum_congr rfl; intro i _
    rw [sum_mul]
    apply sum_congr rfl; intro r _
    rw [mul_sum]
    apply sum_congr rfl; intro s _
    by_cases hr : i = a r ∨ i = b r <;> by_cases hs : i = a s ∨ i = b s <;>
      simp [hr, hs]
  rw [h2]
  calc ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, c1 r * c2 s *
        ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)
      = ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, ∑ i : Fin m0,
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _; rw [mul_sum]
    _ = ∑ r : {r // r ∈ R}, ∑ i : Fin m0, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; rw [sum_comm]
    _ = ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        rw [sum_comm]

lemma edge_model_T_eq_of_S_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ)
    (hS : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) =
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c2 r else 0)) :
    (∑ r : {r // r ∈ R}, c1 r • u r.1) = ∑ r : {r // r ∈ R}, c2 r • u r.1 := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hsub : (∑ r : {r // r ∈ R}, c1 r • u r.1) - (∑ r : {r // r ∈ R}, c2 r • u r.1) =
      ∑ r : {r // r ∈ R}, (c1 r - c2 r) • u r.1 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => (sub_smul _ _ _).symm
  rw [hsub, edge_model_gram_eq R u a b hgram]
  apply sum_eq_zero; intro i _
  have h0 : (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r - c2 r else 0) = 0 := by
    have hsp : ∀ r : {r // r ∈ R},
        (if i = a r ∨ i = b r then c1 r - c2 r else 0) =
        (if i = a r ∨ i = b r then c1 r else 0) - (if i = a r ∨ i = b r then c2 r else 0) :=
      fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_sub_distrib, hS i, sub_self]
  rw [h0, mul_zero]

lemma walk_alt_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (_hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = x then (1 : ℝ) else 0) - ((-1 : ℝ) ^ w.length) * (if t = y then (1 : ℝ) else 0) := by
  classical
  induction w with
  | nil =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨c', hc'⟩ := ih
    let c : {r // r ∈ R} → ℝ := fun r => (if r = r0 then 1 else 0) - c' r
    refine ⟨c, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then c r else 0) =
        (if r = r0 then (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) else 0) -
        (if t = a r ∨ t = b r then c' r else 0) := fun r => by
      simp only [c]
      by_cases hrr : r = r0
      · subst hrr; split_ifs <;> ring
      · split_ifs <;> simp
    simp_rw [hsp, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hc' t]
    have huv : u ≠ v := hadj.ne
    have hedge : (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) =
        (if t = u then (1 : ℝ) else 0) + (if t = v then (1 : ℝ) else 0) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
    rw [hedge, SimpleGraph.Walk.length_cons, pow_succ]
    ring

lemma walk_alt_int {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ k : ℤ, g x - ((-1 : ℝ) ^ w.length) * g y = (k : ℝ) := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨k1, hk1⟩ := hg r0
    obtain ⟨k2, hk2⟩ := ih
    have huv : g u + g v = (k1 : ℝ) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [add_comm, ← h1, ← h2]; exact hk1
    refine ⟨k1 - k2, ?_⟩
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    push_cast
    linarith

lemma walk_alt_zero {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0)
    {x y : Fin m0} (w : G.Walk x y) :
    g x = ((-1 : ℝ) ^ w.length) * g y := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    have huv : g u + g v = 0 := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hg r0
      · rw [add_comm, ← h1, ← h2]; exact hg r0
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    linarith

lemma edge_model_connected {m0 : ℕ}
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    (a b : {r // r ∈ R} → Fin m0)
    (hactive : ∀ i : Fin m0, ∃ r, i = a r ∨ i = b r)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) :
    G.Connected := by
  classical
  obtain ⟨r0, hr0⟩ := hRne
  let i0 : Fin m0 := a ⟨r0, hr0⟩
  have : Nonempty (Fin m0) := ⟨i0⟩
  have hreach : ∀ v : Fin m0, G.Reachable i0 v := by
    intro v
    by_contra hnr
    let U1 := univ.filter (fun x : Fin m0 => G.Reachable i0 x)
    let U2 := univ.filter (fun x : Fin m0 => ¬ G.Reachable i0 x)
    let A := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U1)
    let B := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U2)
    have hab_same : ∀ r : {r // r ∈ R}, a r ∈ U1 ↔ b r ∈ U1 := by
      intro r
      have hadj : G.Adj (a r) (b r) := (hG _ _).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩
      simp only [U1, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hAB : A ∪ B = R := by
      ext r
      simp only [A, B, U1, U2, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      · intro hr
        by_cases h : G.Reachable i0 (a ⟨r, hr⟩)
        · exact Or.inl ⟨hr, hr, h⟩
        · exact Or.inr ⟨hr, hr, h⟩
    have hABd : Disjoint A B := disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨hr, _, ha1⟩ := mem_filter.mp h1
      obtain ⟨_, _, ha2⟩ := mem_filter.mp h2
      exact (mem_filter.mp ha2).2 (mem_filter.mp ha1).2
    have hABo : ∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0 := by
      intro x hx y hy
      obtain ⟨hxR, _, hax1⟩ := mem_filter.mp hx
      obtain ⟨hyR, _, hay2⟩ := mem_filter.mp hy
      have hbx1 : b ⟨x, hxR⟩ ∈ U1 := (hab_same ⟨x, hxR⟩).mp hax1
      have hby2 : b ⟨y, hyR⟩ ∈ U2 := by
        simp only [U2, mem_filter, mem_univ, true_and]
        intro hby1
        exact (mem_filter.mp hay2).2 (mem_filter.mp ((hab_same ⟨y, hyR⟩).mpr
          (mem_filter.mpr ⟨mem_univ _, hby1⟩))).2
      rw [hgram ⟨x, hxR⟩ ⟨y, hyR⟩]
      apply sum_eq_zero; intro i _
      by_cases hx' : i = a ⟨x, hxR⟩ ∨ i = b ⟨x, hxR⟩
      · have hi1 : i ∈ U1 := by rcases hx' with rfl | rfl <;> assumption
        have hy' : ¬ (i = a ⟨y, hyR⟩ ∨ i = b ⟨y, hyR⟩) := by
          rintro (rfl | rfl)
          · exact (mem_filter.mp hay2).2 (mem_filter.mp hi1).2
          · exact (mem_filter.mp hby2).2 (mem_filter.mp hi1).2
        simp [hx', hy']
      · simp [hx']
    have hAne : A.Nonempty := ⟨r0, mem_filter.mpr ⟨hr0, hr0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i0⟩⟩⟩
    have hBne : B.Nonempty := by
      obtain ⟨rv, hrv⟩ := hactive v
      refine ⟨rv.1, mem_filter.mpr ⟨rv.2, rv.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      intro ha1
      rcases hrv with rfl | rfl
      · exact hnr ha1
      · exact hnr (mem_filter.mp ((hab_same rv).mp (mem_filter.mpr ⟨mem_univ _, ha1⟩))).2
    exact hconn A B hAB hABd hABo hAne hBne
  exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)

end EdgeModelWalks
theorem connected_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hR_conn : ∀ A B : Finset (Fin 157),
       A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m ≤ 23) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
    classical
    let R : Finset (Fin 157) := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    have hR63 : 57 ≤ R.card := card_roots_ge_57 S hcard hsize hmeet hdeg12
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, (mem_filter.mp hr).2]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) :=
      two_distance_rank_ge_11 R (by omega) u hR_diag hR_off
    have hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 22 := by
      have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
        Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
      have := Submodule.finrank_mono hle; omega
    have hdeg12 : ∀ r ∈ R, 8 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card := by
      intro r hr
      have h12 := root_deg_ge_8 S hcard hsize hmeet hdeg12 (mem_filter.mp hr).2
      have heq : R.filter (fun s => inner ℝ (u r) (u s) = 1) =
          univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
            ∀ L ∈ S, r ∈ L → s ∉ L) := by
        ext s
        simp only [R, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hs11, h1⟩
          have hsr : s ≠ r := by
            intro h; subst h; rw [hdiag s, hs11] at h1; norm_num at h1
          rw [hoff r s hsr.symm] at h1
          have hno : ∀ L ∈ S, r ∈ L → s ∉ L := by
            by_contra h; rw [if_neg h] at h1; norm_num at h1
          exact ⟨hs11, hsr, hno⟩
        · rintro ⟨hs11, hsr, hno⟩
          exact ⟨hs11, by rw [hoff r s hsr.symm, if_pos hno]⟩
      rw [heq]; exact h12
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 :=
      fun r hr s hs _ h0 =>
        card_common_holes_roots S V u v0 huV hdiag hoff hv0_u htight r s
          (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      root_system_unsigned_edge_model R u hR_diag hR_off hR_conn hrank_lo hrank_hi hdeg12 hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    exact ⟨m0, hm0_le, a, b, G, hab, hdist, hactive, hgram, hG, hG_conn⟩

end Seed135Frame

-- Seed135Coords

namespace Seed135Frame
open Finset

/-- Match the roots and the distinguished vector simultaneously. Coordinates
in the second summand are zero on the roots and one on the distinguished vector. -/
theorem coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ι : Type} [Fintype ι]
    (dim : Module.finrank ℝ E = 22) (hm : m ≤ 22)
    (v : E) (u : ι → E) (a b : ι → Fin m) (ab : ∀ r, a r ≠ b r)
    (vv : inner ℝ v v = 22) (vu : ∀ r, inner ℝ v (u r) = 2)
    (gram : ∀ r s, inner ℝ (u r) (u s) = ∑ i : Fin m,
      (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
      (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    ∃ e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin (22-m)),
      (∀ i, e v i = 1) ∧ ∀ r x, inner ℝ (u r) x = e x (.inl (a r)) + e x (.inl (b r)) := by
  classical
  let I := Fin m ⊕ Fin (22-m)
  let one : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let root : ι → EuclideanSpace ℝ I := fun r => WithLp.toLp 2
    (Sum.elim (fun i => if i = a r ∨ i = b r then (1 : ℝ) else 0) (fun _ => 0))
  have count : Fintype.card I = 22 := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  have evaluate (r : ι) (x : EuclideanSpace ℝ I) :
      inner ℝ (root r) x = x (.inl (a r)) + x (.inl (b r)) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [root, Sum.elim_inl, Sum.elim_inr,
      sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero]
    have he : (univ.filter (fun i => i = a r ∨ i = b r)) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (ab r)]
  let src : Option ι → E := fun i => Option.elim i v u
  let dst : Option ι → EuclideanSpace ℝ I := fun i => Option.elim i one root
  have dims : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ I) := by
    rw [dim, finrank_euclideanSpace, count]
  have equal (i j : Option ι) : inner ℝ (src i) (src j) = inner ℝ (dst i) (dst j) := by
    cases i <;> cases j
    · change inner ℝ v v = inner ℝ one one
      rw [vv, PiLp.inner_apply]
      simp [one, count]
    · rename_i r
      change inner ℝ v (u r) = inner ℝ one (root r)
      rw [vu, real_inner_comm (root r) one, evaluate]
      norm_num [one]
    · rename_i r
      change inner ℝ (u r) v = inner ℝ (root r) one
      rw [real_inner_comm v (u r), vu, evaluate]
      norm_num [one]
    · rename_i r s
      change inner ℝ (u r) (u s) = inner ℝ (root r) (root s)
      rw [gram, PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [root, Sum.elim_inl, Sum.elim_inr,
        sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_zero]
      apply sum_congr rfl
      intro i _
      rw [mul_comm]
  obtain ⟨e, he⟩ := Seed136Frame.match_gram src dst dims equal
  refine ⟨e, ?_, ?_⟩
  · intro i
    rw [show e v = one from he none]
  · intro r x
    rw [← e.inner_map_map, show e (u r) = root r from he (some r), evaluate]

abbrev Pad (m : ℕ) := Fin m ⊕ Fin (22-m)

def signs {m : ℕ} (A B : Finset (Fin m)) : Pad m → ℤ :=
  Sum.elim (fun i => if i ∈ A then 1 else -1) (fun _ => (B.card:ℤ)-A.card)

theorem residues {m : ℕ} (hm : m = 21 ∨ m = 22)
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (G : SimpleGraph (Fin m))
    (adj : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected) (A B : Finset (Fin m)) (i : Fin m)
    (walk : ∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)
    (bal21 : m = 21 → (∑ j, signs A B j) = 0)
    (y : Pad m → ℝ) (d : ℕ) (mass : ∑ j, y j = d)
    (edge : ∀ r, ∃ k : ℤ, y (.inl (a r)) + y (.inl (b r)) = k) :
    ∃ (t : ℝ) (z : Pad m → ℤ), |t| ≤ 1/2 ∧ ∀ j, y j = (z j : ℝ) + t * signs A B j := by
  let t := y (.inl i) - (round (y (.inl i)) : ℝ)
  have left (j : Fin m) : ∃ k : ℤ, y (.inl j) - t * signs A B (.inl j) = k := by
    obtain ⟨w⟩ := conn j i
    obtain ⟨k,h⟩ := walk_alt_int R a b G adj (fun l => y (.inl l)) edge w
    refine ⟨k + round (y (.inl i)) * signs A B (.inl j), ?_⟩
    rw [walk j w] at h
    simp only [signs, Sum.elim_inl,t]
    split_ifs at h ⊢ <;> push_cast <;> linarith
  choose k hk using left
  have all (j : Pad m) : ∃ n : ℤ, y j - t * signs A B j = n := by
    cases j with
    | inl l => exact ⟨_,hk l⟩
    | inr l =>
      have h21 : m = 21 := by have := l.isLt; omega
      have total : ∑ j, (y j - t * signs A B j) = (d : ℝ) := by
        rw [sum_sub_distrib, mass, ← mul_sum, ← Int.cast_sum, bal21 h21]
        simp
      rw [Fintype.sum_sum_type, sum_congr rfl (fun j _ => hk j)] at total
      have single : (univ : Finset (Fin (22-m))) = {l} := by
        ext x
        simp only [mem_univ, mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [single, sum_singleton] at total
      refine ⟨(d : ℤ) - ∑ j, k j, ?_⟩
      push_cast
      linarith
  choose z hz using all
  exact ⟨t,z,abs_sub_round _,fun j => by linarith [hz j]⟩
end Seed135Frame

-- Seed135Imbalance

namespace Seed135Frame
open Finset
private theorem dot20 {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

set_option maxHeartbeats 2800000 in
theorem imbalance20
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (_hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (tight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (size : m0 = 20) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (dim : Module.finrank ℝ V = 22)
    (A B : Finset (Fin m0)) (i : Fin m0)
    (cover : A ∪ B = univ) (disj : Disjoint A B)
    (walk : ∀ (x : Fin m0) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)
    (cross : ∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A))
    (imb : |(A.card:ℤ)-B.card| = 2) : False := by
  classical
  subst m0
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let m := 20
  let v := v0
  have hu := huV
  have vu := hv0_u
  have diag := hdiag
  have off := hoff
  let U : Fin 157 → V := fun x => ⟨u x, hu x⟩
  let v' : V := ⟨v,hv⟩
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v (u r.val) = 2
    rw [vu, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim (show m ≤ 22 by decide) v' (fun r : {r // r ∈ R} => U r.val) a b hab vv root hgram
  let Y : Fin 157 → Pad m → ℝ := fun x j => e (U x) j
  have pair (x y : Fin 157) : (∑ j, Y x j * Y y j) = inner ℝ (u x) (u y) := by
    exact (dot20 (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
  have intG (x y : Fin 157) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x = y
    · subst y
      exact ⟨(d x : ℤ),by rw [diag]; simp [d]⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have mass (x : Fin 157) : ∑ j, Y x j = (d x : ℝ) := by
    have h := e.inner_map_map v' (U x)
    rw [dot20] at h
    simp_rw [ev, one_mul] at h
    exact h.trans (vu x)
  have norm (x : Fin 157) : ∑ j, (Y x j)^2 = (d x : ℝ) := by
    simp_rw [sq]
    exact (pair x x).trans (diag x)
  have edges (x : Fin 157) (r : {r // r ∈ R}) :
      ∃ k : ℤ, Y x (.inl (a r)) + Y x (.inl (b r)) = k := by
    obtain ⟨k,hk⟩ := intG r.val x
    exact ⟨k,(edge r (U x)).symm.trans hk⟩
  have left : ∑ j : Fin m, signs A B (.inl j) = (A.card : ℤ) - B.card := by
    rw [← cover, sum_union disj]
    have ha : ∀ j ∈ A, signs A B (.inl j) = 1 := fun j hj => by simp [signs,hj]
    have hb : ∀ j ∈ B, signs A B (.inl j) = -1 := fun j hj => by
      have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
      simp [signs,no]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨σ,pm,sig⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ*((A.card:ℤ)-B.card) = 2 := by
    by_cases h : (A.card:ℤ) - B.card < 0
    · rw [abs_of_neg h] at imb
      exact ⟨-1,Or.inr rfl,by linarith⟩
    rw [abs_of_nonneg (not_lt.mp h)] at imb
    exact ⟨1,Or.inl rfl,by linarith⟩
  let s : Fin m → ℤ := fun j => σ*signs A B (.inl j)
  have ssum : ∑ j, s j = 2 := by unfold s; rw [← mul_sum,left,sig]
  have sign (j) : s j = 1 ∨ s j = -1 := by
    simp only [s,signs,Sum.elim_inl]
    rcases pm with h|h <;> rw [h] <;> split <;> norm_num
  let g : EuclideanSpace ℝ (Pad m) :=
    WithLp.toLp 2 (Sum.elim (fun j : Fin m => (s j:ℝ)/10) (fun _ => (1:ℝ)))
  let W : V := e.symm g
  have fromW (x : V) : inner ℝ W x = ∑ j, g j * e x j := by
    rw [← e.inner_map_map W x, dot20]
    simp [W]
  have wv : inner ℝ W v' = 11/5 := by
    rw [fromW,Fintype.sum_sum_type]
    simp only [ev,mul_one,g,Sum.elim_inl,Sum.elim_inr]
    rw [← sum_div,← Int.cast_sum,ssum]
    norm_num [m]
  have ww : inner ℝ W W = 11/5 := by
    have term (j) : (s j:ℝ)/10*((s j:ℝ)/10) = 1/100 := by
      rcases sign j with h|h <;> rw [h] <;> norm_num
    rw [fromW,Fintype.sum_sum_type]
    simp only [W,LinearIsometryEquiv.apply_symm_apply,g,WithLp.ofLp_toLp,
      Sum.elim_inl,Sum.elim_inr,term]
    norm_num [m]
  have orth (x) (hx : (S.filter (x ∈ ·)).card = 11) : inner ℝ W.val (u x) = 0 := by
    let t : {r // r ∈ R} := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have opposite : s (a t)+s (b t) = 0 := by
      rcases cross t with ⟨h1,h2⟩|⟨h1,h2⟩
      · have out : b t ∉ A := fun h => disjoint_left.mp disj h h2
        simp [s,signs,h1,out]
      · have out : a t ∉ A := fun h => disjoint_left.mp disj h h1
        simp [s,signs,h2,out]
    change inner ℝ W (U t.val) = 0
    rw [real_inner_comm,edge]
    simp only [W,LinearIsometryEquiv.apply_symm_apply,g,WithLp.ofLp_toLp,Sum.elim_inl]
    rw [← add_div,← Int.cast_add,opposite]
    norm_num
  apply high20 S hcard hsize hmeet hno12 V u v hdiag hv0_u tight hv vv total
    W.val W.property (wv.trans ww.symm) orth ww
  intro x dx hdx
  let t := Y x (.inl i) - (round (Y x (.inl i)):ℝ)
  have leftInt (j : Fin m) : ∃ k : ℤ, Y x (.inl j) - t * signs A B (.inl j) = k := by
    obtain ⟨p⟩ := hG_conn j i
    obtain ⟨k,h⟩ := walk_alt_int R a b G hG (fun l => Y x (.inl l)) (edges x) p
    refine ⟨k + round (Y x (.inl i)) * signs A B (.inl j), ?_⟩
    rw [walk j p] at h
    simp only [signs, Sum.elim_inl,t]
    split_ifs at h ⊢ <;> push_cast <;> linarith
  choose z hz using leftInt
  let L := fun j => Y x (.inl j)
  let P := fun j : Fin 2 => Y x (.inr j)
  have hg : ∀ j, L j = (z j:ℝ)+((σ:ℝ)*t)*s j := by
    intro j
    unfold L s
    rw [Int.cast_mul]
    rcases pm with h|h <;> rw [h] <;> push_cast <;> linarith [hz j]
  have half : |(σ:ℝ)*t| ≤ 1/2 := by
    have ht : |t| ≤ 1/2 := abs_sub_round _
    rcases pm with h|h <;> simpa [h] using ht
  have ms : (∑ j, L j)+P 0+P 1 = ((dx:ℤ):ℝ) := by
    have h := mass x
    rw [Fintype.sum_sum_type] at h
    change (∑ j, L j)+(∑ j, P j) = (dx:ℝ) at h
    rw [Fin.sum_univ_two] at h
    rw [add_assoc,Int.cast_natCast]
    exact h
  have ns : (∑ j, (L j)^2)+(P 0)^2+(P 1)^2 = ((dx:ℤ):ℝ) := by
    have h := norm x
    rw [Fintype.sum_sum_type] at h
    change (∑ j, (L j)^2)+(∑ j, (P j)^2) = (dx:ℝ) at h
    rw [Fin.sum_univ_two] at h
    rw [add_assoc,Int.cast_natCast]
    exact h
  simp_rw [hg] at ms ns
  obtain ⟨n,hn,hn'⟩ := Seed135TwoPad.column s z ((σ:ℝ)*t) (P 0) (P 1) dx
    (by simp [m]) sign ssum (by omega) half ms ns
  simp_rw [← hg] at hn'
  refine ⟨n,hn,?_⟩
  change 10*inner ℝ W (U x) = (n:ℝ)
  rw [fromW,Fintype.sum_sum_type,← hn']
  simp only [g,Sum.elim_inl,Sum.elim_inr,one_mul]
  change 10*((∑ j, (s j:ℝ)/10*L j) + ∑ j, P j) = _
  rw [Fin.sum_univ_two,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Seed135Frame

-- Seed135Axes
/- Order 12 at deficiency 22. Adapted from Seed136Axes. The residual
   inequality is an explicit premise, to be discharged from the profile
   bounds. The remaining assumptions agree with the frame interface. -/
namespace Seed135Frame
open Finset

theorem axis_error
    (S : Finset (Finset (Fin 157))) (_hcard : S.card = 135)
    (_hsize : ∀ b ∈ S, b.card = 13)
    (_hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (_hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (_hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376) :
    ∃ y : Fin m0 → ℝ, 153 * (∑ i, (y i*y i - 2*y i + 1)) ≤ 153*(m0:ℝ)-2990 ∧
      ∀ s : Fin m0 → ℝ, (∀ r, s (a r) + s (b r) = 0) → ∑ i, s i * y i = 0 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  let W := LinearMap.range T
  let p := W.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  obtain ⟨c,hc⟩ := (show ∃ c, T c = p from hp)
  change ∑ r, c r • u r.val = p at hc
  have hpV : p ∈ V := by
    rw [← hc]
    exact V.sum_mem fun r _ => V.smul_mem _ (huV _)
  have perp := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
  have po : inner ℝ (v0-p) p = 0 := perp p hp
  have proj : inner ℝ (v0-p) v0 = inner ℝ (v0-p) (v0-p) := by
    rw [inner_sub_right, po, sub_zero]
  have ort (x : Fin 157) (hx : (S.filter (x ∈ ·)).card = 11) :
      inner ℝ (v0-p) (u x) = 0 := by
    apply perp
    let r : {r // r ∈ R} := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    simp [T, ite_smul, r]
  have bound := res _ (V.sub_mem hv hpV) proj ort
  let y : Fin m0 → ℝ := fun i => ∑ r, if i = a r ∨ i = b r then c r else 0
  have norm : inner ℝ p p = ∑ i, y i * y i := by
    rw [← hc]
    exact edge_model_gram_eq R u a b hgram c c
  have mass : ∑ i, y i = inner ℝ v0 p := by
    unfold y
    rw [sum_comm, ← hc, inner_sum]
    apply sum_congr rfl
    intro r _
    have hr := (mem_filter.mp r.property).2
    rw [inner_smul_right, hv0_u, hr]
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (hab r)]
    norm_num
    ring
  refine ⟨y, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← norm, mass, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inner_sub_left] at po
    rw [← proj, inner_sub_left, hv2, real_inner_comm v0 p] at bound
    linarith
  · intro s hs
    unfold y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, sum_pair (hab r), ← add_mul, hs, zero_mul]

theorem axes_lower
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376) : 20 ≤ m0 := by
  obtain ⟨y,h,_⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2 res
  have err : 0 ≤ ∑ i, (y i*y i - 2*y i + 1) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (y i - 1)]
  by_contra! small
  have : (m0 : ℝ) ≤ 19 := by exact_mod_cast (show m0 ≤ 19 by omega)
  linarith

theorem split_sizes
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376)
    (hm : m0 = 20 ∨ m0 = 21 ∨ m0 = 22)
    (A0 B0 : Finset (Fin m0))
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) :
    (A0.card + B0.card = 20 ∧ 9 ≤ A0.card ∧ A0.card ≤ 11) ∨
    (A0.card + B0.card = 21 ∧ 8 ≤ A0.card ∧ A0.card ≤ 13) ∨
    (A0.card + B0.card = 22 ∧ 8 ≤ A0.card ∧ A0.card ≤ 14) := by
  classical
  obtain ⟨y,h,orth⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2 res
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi; simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  have hz := orth sgn hsgn_edge
  have test (t : ℝ) : 0 ≤ (∑ i, (y i*y i - 2*y i + 1)) -
      2*t*((p-q : ℤ):ℝ) + (m0:ℝ)*t^2 := by
    have nn : 0 ≤ ∑ i, ((y i*y i - 2*y i + 1) + 2*t*(sgn i*y i) -
        2*t*sgn i + t^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg (y i - 1 + t*sgn i),
        congrArg (fun x : ℝ => t^2*x) (hsgn_sq i)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz,
        ← mul_sum, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
    linarith
  rcases hm with hm|hm|hm
  · have both : (-4:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 4 := by
      have hmR : (m0:ℝ) = 20 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/5)
      have r := test (1/5)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -4 < p-q ∧ p-q < 4 := by exact_mod_cast both
    unfold p q at this
    omega
  · have both : (-7:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 7 := by
      have hmR : (m0:ℝ) = 21 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/3)
      have r := test (1/3)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -7 < p-q ∧ p-q < 7 := by exact_mod_cast both
    unfold p q at this
    omega

  · have both : (-8:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 8 := by
      have hmR : (m0:ℝ) = 22 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-4/11)
      have r := test (4/11)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -8 < p-q ∧ p-q < 8 := by exact_mod_cast both
    unfold p q at this
    omega

end Seed135Frame

-- Seed135Upper
/- Upper bound adapted from R3 PR 101570, using dimension 22. -/
namespace Seed135Frame
open Finset
open scoped BigOperators
lemma bipartite_partition_of_no_odd_walk {m0 : ℕ}
    (G : SimpleGraph (Fin m0)) (hG_conn : G.Connected) (i0 : Fin m0)
    (hno_odd : ∀ (v : Fin m0) (w : G.Walk v v), ¬ Odd w.length) :
    ∃ A0 B0 : Finset (Fin m0),
      i0 ∈ A0 ∧ A0 ∪ B0 = univ ∧ Disjoint A0 B0 ∧
      (∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0)) ∧
      (∀ (x : Fin m0) (w : G.Walk x i0),
        (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) := by
  classical
  let A0 : Finset (Fin m0) := univ.filter (fun v => ∃ w : G.Walk i0 v, Even w.length)
  let B0 : Finset (Fin m0) := univ.filter (fun v => ¬ ∃ w : G.Walk i0 v, Even w.length)
  have hi0 : i0 ∈ A0 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Walk.nil, by simp⟩
  have hunion : A0 ∪ B0 = univ := by
    ext v; simp only [A0, B0, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint A0 B0 :=
    disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hadj_bip : ∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0) := by
    intro x y hxy
    by_cases hx : x ∈ A0
    · left
      refine ⟨hx, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rintro ⟨wy, hwy⟩
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      let wloop : G.Walk i0 i0 := (wx.concat hxy).append wy.reverse
      have hlen : wloop.length = wx.length + 1 + wy.length := by
        simp [wloop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
          SimpleGraph.Walk.length_reverse]
      have hodd : Odd wloop.length := by
        rcases hwx with ⟨a, ha⟩; rcases hwy with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
      exact hno_odd i0 wloop hodd
    · right
      have hxB : x ∈ B0 := mem_filter.mpr ⟨mem_univ _, fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
      refine ⟨hxB, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      obtain ⟨wx⟩ := hG_conn i0 x
      have hwx_odd : Odd wx.length := by
        rcases Nat.even_or_odd wx.length with hev | hod
        · exact absurd ⟨wx, hev⟩ (mem_filter.mp hxB).2
        · exact hod
      refine ⟨wx.concat hxy, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      rcases hwx_odd with ⟨a, ha⟩
      exact ⟨a + 1, by omega⟩
  have hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1 := by
    intro x w
    by_cases hx : x ∈ A0
    · rw [if_pos hx]
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      have hloop := hno_odd i0 (wx.append w)
      rw [SimpleGraph.Walk.length_append] at hloop
      have hev : Even w.length := by
        rcases Nat.even_or_odd w.length with h | h
        · exact h
        · exfalso
          rcases hwx with ⟨a, ha⟩; rcases h with ⟨b, hb⟩
          exact hloop ⟨a + b, by omega⟩
      exact hev.neg_one_pow
    · rw [if_neg hx]
      have hnot : ¬ Even w.length := fun hev =>
        hx (mem_filter.mpr ⟨mem_univ _, w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hev⟩)
      have hod : Odd w.length := (Nat.even_or_odd w.length).resolve_left hnot
      exact hod.neg_one_pow
  exact ⟨A0, B0, hi0, hunion, hdisj, hadj_bip, hwalk_sgn⟩

lemma bipartite_hyperplane_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 : Finset (Fin m0)) (i0 : Fin m0) (_hi0 : i0 ∈ A0)
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1)
    (z : Fin m0 → ℝ)
    (hz : ∑ i : Fin m0, z i * (if i ∈ A0 then (1 : ℝ) else -1) = 0) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) = z t := by
  classical
  have hex : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = i then (1 : ℝ) else 0) -
          (if i ∈ A0 then (1 : ℝ) else -1) * (if t = i0 then (1 : ℝ) else 0) := by
    intro i
    obtain ⟨w⟩ := hG_conn i i0
    obtain ⟨c, hc⟩ := walk_alt_in_range_S R a b hab G hG w
    refine ⟨c, fun t => ?_⟩
    rw [hc t, hwalk_sgn i w]
  choose c_i hc_i using hex
  refine ⟨fun r => ∑ i : Fin m0, z i * c_i i r, fun t => ?_⟩
  have h1 : ∀ r : {r // r ∈ R},
      (if t = a r ∨ t = b r then ∑ i : Fin m0, z i * c_i i r else 0) =
      ∑ i : Fin m0, z i * (if t = a r ∨ t = b r then c_i i r else 0) := fun r => by
    split_ifs
    · rfl
    · simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, z i * (if t = a r ∨ t = b r then c_i i r else 0)) =
      (if i = t then z t else 0) -
        (z i * (if i ∈ A0 then (1 : ℝ) else -1)) * (if t = i0 then (1 : ℝ) else 0) := fun i => by
    rw [← mul_sum, hc_i i t]
    by_cases hit : i = t
    · subst hit; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hit, if_neg (Ne.symm hit)]; ring
  simp_rw [h2, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← sum_mul, hz, zero_mul, sub_zero]

lemma bipartite_contradiction_23
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 22)
    {m0 : ℕ} (hm0 : m0 = 23)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 B0 : Finset (Fin m0)) (i0 : Fin m0) (hi0 : i0 ∈ A0)
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  have hW_le_V : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  -- Build 22 linearly independent vectors in W corresponding to e_j - sgn j • e_i0 (j ≠ i0)!
  have hex_j : ∀ j : {j : Fin m0 // j ≠ i0}, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0) := by
    intro j
    apply bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
    change ∑ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t = 0
    have h1 : ∀ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t =
        (if t = j.1 then sgn j.1 else 0) - (if t = i0 then sgn j.1 * sgn i0 else 0) := fun t => by
      by_cases h1 : t = j.1 <;> by_cases h2 : t = i0
      · exact absurd (h1.symm.trans h2) j.2
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp [sgn, hi0]
  choose cj hcj using hex_j
  let wj : {j : Fin m0 // j ≠ i0} → EuclideanSpace ℝ (Fin 157) := fun j =>
    ∑ r : {r // r ∈ R}, cj j r • u r.1
  have hwj_W : ∀ j, wj j ∈ W := fun j =>
    W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hwj_ind : LinearIndependent ℝ (fun j : {j : Fin m0 // j ≠ i0} => (⟨wj j, hwj_W j⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    have hval : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) = 0 := by
      have := congrArg Subtype.val hg; simpa using this
    have hcomb : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) =
        ∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1 := by
      simp only [wj, smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by rw [Finset.sum_smul]
    have h0 : inner ℝ (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1)
        (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1) = 0 := by
      rw [← hcomb, hval, inner_zero_left]
    rw [edge_model_gram_eq R u a b hgram] at h0
    have hsq_nn : ∀ t ∈ (univ : Finset (Fin m0)), (0 : ℝ) ≤
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then ∑ j, g j * cj j r else 0) *
        (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ∑ j, g j * cj j s else 0) :=
      fun _ _ => mul_self_nonneg _
    have ht0 := (sum_eq_zero_iff_of_nonneg hsq_nn).mp h0 j0.1 (mem_univ _)
    have hzero : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) = 0 :=
      mul_self_eq_zero.mp ht0
    have heval : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
        g j0 := by
      have h1 : ∀ r : {r // r ∈ R},
          (if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
          ∑ j : {j : Fin m0 // j ≠ i0}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0) :=
        fun r => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ j : {j : Fin m0 // j ≠ i0},
          (∑ r : {r // r ∈ R}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0)) =
          if j = j0 then g j0 else 0 := fun j => by
        rw [← mul_sum, hcj j j0.1, if_neg j0.2, mul_zero, sub_zero]
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hne : j0.1 ≠ j.1 := fun h => hjj (Subtype.ext h.symm)
          simp [hjj, hne]
      simp_rw [h2, sum_ite_eq', mem_univ, if_true]
    linarith
  have hW_eq_V : W = V := by
    have hcard_j : Fintype.card {j : Fin m0 // j ≠ i0} = 22 := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
        ext j; simp [mem_erase]
      rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
    have h22 : 22 ≤ Module.finrank ℝ W := by
      have := hwj_ind.fintype_card_le_finrank; omega
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW_le_V
    exact Submodule.eq_of_le_of_finrank_eq hW_le_V (by omega)
  -- Project 1_23 onto H: z1 t = 1 - ((p - q) / 23) * sgn t
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi
        simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  let z1 : Fin m0 → ℝ := fun i => 1 - (((p - q : ℤ) : ℝ) / 23) * sgn i
  have hz1_orth : ∑ i : Fin m0, z1 i * sgn i = 0 := by
    have h1 : ∀ i : Fin m0, z1 i * sgn i = sgn i - ((p - q : ℤ) : ℝ) / 23 := fun i => by
      simp only [z1]
      calc (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i) * sgn i
          = sgn i - ((p - q : ℤ) : ℝ) / 23 * (sgn i * sgn i) := by ring
        _ = sgn i - ((p - q : ℤ) : ℝ) / 23 := by rw [hsgn_sq i, mul_one]
    simp_rw [h1, sum_sub_distrib, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  obtain ⟨c1, hc1⟩ := bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn z1 hz1_orth
  let w1 : EuclideanSpace ℝ (Fin 157) := ∑ r : {r // r ∈ R}, c1 r • u r.1
  have hw1_W : w1 ∈ W := W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hw1_eq_v0 : w1 = v0 := by
    have hdiff_W : w1 - v0 ∈ W := W.sub_mem hw1_W (hW_eq_V.symm ▸ hv0V)
    have horth_r : ∀ r : {r // r ∈ R}, inner ℝ (w1 - v0) (u r.1) = 0 := by
      intro r
      rw [inner_sub_left]
      have hw1_r : inner ℝ w1 (u r.1) = 2 := by
        have hur : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by simp
        rw [hur]
        simp only [w1]
        rw [edge_model_gram_eq R u a b hgram]
        have hterm : ∀ i : Fin m0,
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) *
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if i = a r ∨ i = b r then z1 i else 0 := fun i => by
          rw [hc1 i]
          have h2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
              if i = a r ∨ i = b r then 1 else 0 := by
            have h3 : ∀ s : {s // s ∈ R},
                (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
                if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
              by_cases hsr : s = r
              · subst hsr; simp
              · simp [hsr]
            simp_rw [h3, sum_ite_eq', mem_univ, if_true]
          rw [h2]; split_ifs <;> ring
        simp_rw [hterm]
        rw [← sum_subset (subset_univ ({a r, b r} : Finset (Fin m0))) (fun i _ hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
          sum_insert (by simp [hab r]), sum_singleton]
        simp only [or_true, true_or, ↓reduceIte, z1]
        have h0 := hsgn_edge r
        linear_combination -(((p - q : ℤ) : ℝ) / 23) * h0
      have hv0_r : inner ℝ v0 (u r.1) = 2 := by rw [hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have horth_W : ∀ z ∈ W, inner ℝ (w1 - v0) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, hr, rfl⟩; exact horth_r ⟨r, hr⟩
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth_W (w1 - v0) hdiff_W))
  -- Squared norms give 22 = 23 - (p - q)^2 / 23 => (p - q)^2 = 23, impossible in ℤ!
  have hnorm_w1 : inner ℝ w1 w1 = 23 - ((p - q : ℤ) : ℝ) ^ 2 / 23 := by
    simp only [w1]
    rw [edge_model_gram_eq R u a b hgram]
    have h1 : ∀ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) =
        1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 529 := fun i => by
      rw [hc1 i]
      simp only [z1]
      have hsq := hsgn_sq i
      calc (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i) * (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i)
          = 1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i +
              ((p - q : ℤ) : ℝ) ^ 2 / 529 * (sgn i * sgn i) := by ring
        _ = 1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 529 := by
            rw [hsq, mul_one]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_sgn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  rw [hw1_eq_v0, hv0_sq] at hnorm_w1
  have h23r : (((p - q) ^ 2 : ℤ) : ℝ) = ((23 : ℤ) : ℝ) := by
    push_cast at hnorm_w1 ⊢; linarith
  have h23z : (p - q) ^ 2 = 23 := by exact_mod_cast h23r
  rcases le_or_gt (p - q) 4 with hle4 | hgt4
  · rcases le_or_gt (p - q) (-5) with hle5 | hgt5
    · nlinarith
    · nlinarith
  · nlinarith

theorem axes_upper
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 22)
    {m0 : ℕ} (hm0 : m0 = 23)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  by_cases odd : ∃ (i : Fin m0) (w : G.Walk i i), Odd w.length
  · obtain ⟨w0, w_odd, hodd⟩ := odd
    -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
    have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
        ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
          if t = i then (1 : ℝ) else 0 := by
      obtain ⟨c0, hc0⟩ := walk_alt_in_range_S R a b hab G hG w_odd
      have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ci, hci⟩ := walk_alt_in_range_S R a b hab G hG wi
      let s : ℝ := (-1 : ℝ) ^ wi.length
      refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
      have hsp : ∀ r : {r // r ∈ R},
          (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
          (if t = a r ∨ t = b r then ci r else 0) +
            (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
      simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
      simp only [s]
      ring
    choose c_e hc_e using hS_basis
    let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
      ∑ r : {r // r ∈ R}, c_e i r • u r.1
    have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
      V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
    have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      simp only [f]
      rw [edge_model_gram_eq R u a b hgram]
      have hterm : ∀ t : Fin m0,
          (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
          (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
          if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
        rw [hc_e i t, hc_e j t]
        by_cases hti : t = i
        · subst hti; split_ifs <;> norm_num
        · simp [hti]
      simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
    have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
      intro r
      have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
        simp
      have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
        simp only [f, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
      rw [hL, hR]
      apply edge_model_T_eq_of_S_eq R u a b hgram
      intro i
      have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if i = a r ∨ i = b r then 1 else 0 := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
          by_cases hsr : s = r
          · subst hsr; simp
          · simp [hsr]
        simp_rw [h1, sum_ite_eq', mem_univ, if_true]
      have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
            (if i = a s ∨ i = b s then c_e (a r) s else 0) +
            (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
        simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
      rw [hsp1, hsp2]
      by_cases ha' : i = a r <;> by_cases hb' : i = b r
      · exact absurd (ha'.symm.trans hb') (hab r)
      · simp [ha', hab r]
      · simp [hb', (hab r).symm]
      · simp [ha', hb']
    -- Step 2: 13 ≤ m0 ≤ 22
    have hm0_le_22 : m0 ≤ 22 := by
      have hlin : LinearIndependent ℝ (fun i : Fin m0 => (⟨f i, hfV i⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : inner ℝ (∑ i : Fin m0, g i • f i) (f j) = 0 := by
          have hval : (∑ i : Fin m0, g i • f i) = 0 := by
            have := congrArg Subtype.val hg
            simpa using this
          rw [hval, inner_zero_left]
        rw [sum_inner] at h0
        have hterm : ∀ i : Fin m0, inner ℝ (g i • f i) (f j) = if i = j then g j else 0 := fun i => by
          rw [inner_smul_left, conj_trivial, hf_orth i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp_rw [hterm, sum_ite_eq', mem_univ, if_true] at h0
        exact h0
      have hle := hlin.fintype_card_le_finrank
      rw [Fintype.card_fin, hdimV] at hle
      exact hle
    omega
  · push Not at odd
    let i0 : Fin m0 := ⟨0, by omega⟩
    obtain ⟨A,B,hi,hu,hd,hcross,hs⟩ := bipartite_partition_of_no_odd_walk G hG_conn i0 odd
    apply bipartite_contradiction_23 S V u v0 hdimV huV hv0V hv0_u hv0_sq hm0 a b hab hgram
      G hG hG_conn A B i0 hi hu hd _ hs
    intro r
    exact hcross _ _ ((hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)

end Seed135Frame

-- Seed135Residual
namespace Seed135Frame
open Finset Seed135Profiles

theorem frame_residual
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) :
    153 * inner ℝ w w ≤ 376 ∧ (2 ≤ inner ℝ w w →
      32 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3) := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let X := univ.filter (fun x => 3 ≤ d x)
  let z := fun x => inner ℝ w (u x)
  let h := inner ℝ w w
  have zero (x) (hx : x ∉ X) : z x = 0 := by
    have low : d x < 3 := by simpa [X] using hx
    by_cases he : d x = 0
    · have hu : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from he]
        norm_num
      unfold z
      rw [inner_self_eq_zero.mp hu, inner_zero_right]
    · apply orth
      have := hno12 x
      unfold d at *
      omega
  have sz : ∑ x ∈ X, z x = 13*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => zero x hx)]
    unfold z h
    rw [← inner_sum,total,inner_smul_right,proj]
  have sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by rw [zero x hx,mul_zero])]
    have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d z h
    linarith
  have szz : ∑ x ∈ X, z x ^ 2 = 12*h+h^2 := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by simp [zero x hx])]
    unfold z h
    simp_rw [sq]
    rw [htight w hw w hw, proj]
  obtain ⟨ss,hd,hp,ratio,high⟩ := profile_of_incidence S hcard hsize hmeet hno12
  let T := den X.card (∑ x ∈ X, d x)
  let D := det X.card (∑ x ∈ X, d x)
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from hp)
  have hr : (153 : ℝ)*(12*(D : ℝ)) ≤ 376*(T : ℝ) := by
    exact_mod_cast (show 153*(12*D) ≤ 376*T from ratio)
  have bound : h*(T : ℝ) ≤ 12*(D : ℝ) :=
    projection X d z h (real_inner_self_nonneg) ss sz sdz szz hp hd
  constructor
  · apply (mul_le_mul_iff_left₀ hT).mp
    change (153*h) * (T : ℝ) ≤ _
    nlinarith only [hr,bound]
  · intro large
    have he : 2*T ≤ 12*D := by
      have q := (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ h from large) hT.le).trans bound
      exact_mod_cast q
    exact (high he).1

end Seed135Frame

-- Seed136Companions

/- The order-12 incidence argument for third-integral shifts in EXTEND136.md.
   P and M are the two shift classes. K consists of the positive shifts of
   deficit three. No geometry beyond the explicit hypotheses is used. -/
namespace Seed136Companions
open Finset

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {P M K : Finset α}

def degree (S : Finset (Finset α)) (x : α) : ℕ := (S.filter (x ∈ ·)).card

/-- The blocks through x cannot reuse any companion outside x. -/
lemma incidence_le
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    {x : α} {A : Finset α} (hx : x ∉ A) :
    ∑ b ∈ S.filter (x ∈ ·), (b ∩ A).card ≤ A.card := by
  classical
  have hd : ((S.filter (x ∈ ·)) : Set (Finset α)).PairwiseDisjoint
      fun b => b ∩ A := by
    intro b hb c hc hbc
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    obtain ⟨hc', xc⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro y hy hy'
    have h := card_eq_one_iff_existsUnique.mp (meet b hb' c hc' hbc)
    have eq : y = x := h.unique
      (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp hy').1⟩)
      (mem_inter.mpr ⟨xb, xc⟩)
    exact hx (eq ▸ (mem_inter.mp hy).2)
  rw [← card_biUnion hd]
  exact card_le_card (by
    intro y hy
    obtain ⟨b, _, h⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp h).2)

/-- A block through x either meets M or contains two other positive
    companions. The special set K can also be chosen to be just {x}. -/
lemma companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    {x : α} (hx : x ∈ K) :
    2 * degree S x + K.card ≤ 2 * M.card + P.card := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have hp := incidence_le (x := x) (A := P \ K) meet
    (fun h => (mem_sdiff.mp h).2 hx)
  have h : ∑ _b ∈ S.filter (x ∈ ·), 2 ≤
      ∑ b ∈ S.filter (x ∈ ·), (2 * (b ∩ M).card + (b ∩ (P \ K)).card) := by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    have hs := shift b hb'
    have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
    have ha := apart b hb'
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
  rw [card_sdiff_of_subset sub] at hp
  have hsub := card_le_card sub
  unfold degree
  omega

/-- Ten old blocks through a special point and nine negatives give a
    block avoiding M. Both remaining positives must be on that block. -/
lemma pair_block
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (kp : (P \ K).card = 2) (mc : M.card = 9)
    {x : α} (hx : x ∈ K) (deg : degree S x = 10) :
    ∃ b ∈ S, x ∈ b ∧ P \ K ⊆ b := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have he : ∃ b ∈ S.filter (x ∈ ·), (b ∩ M).card = 0 := by
    by_contra! h
    have hle : ∑ _b ∈ S.filter (x ∈ ·), 1 ≤ ∑ b ∈ S.filter (x ∈ ·), (b ∩ M).card :=
      sum_le_sum fun b hb => Nat.one_le_iff_ne_zero.mpr (h b hb)
    rw [sum_const, smul_eq_mul, mul_one] at hle
    unfold degree at deg
    omega
  obtain ⟨b, hb, he⟩ := he
  obtain ⟨hb', xb⟩ := mem_filter.mp hb
  refine ⟨b,hb',xb,?_⟩
  have hs := shift b hb'
  have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
  have ha := apart b hb'
  have heq : b ∩ (P \ K) = P \ K := by
    apply eq_of_subset_of_card_le inter_subset_right
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  exact fun y hy => (mem_inter.mp (heq.symm ▸ hy : y ∈ b ∩ (P \ K))).1

theorem no_four_special
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, degree S x = 10)
    (kc : K.card = 4) (pc : P.card = 6) (mc : M.card = 9) : False := by
  have kp : (P \ K).card = 2 := by rw [card_sdiff_of_subset sub, kc, pc]
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨b,hb,xb,hbp⟩ := pair_block meet shift dis sub apart kp mc hx (special x hx)
  obtain ⟨c,hc,yc,hcp⟩ := pair_block meet shift dis sub apart kp mc hy (special y hy)
  have eq : b = c := by
    by_contra hne
    have hle := card_le_card (subset_inter hbp hcp)
    rw [meet b hb c hc hne, kp] at hle
    omega
  subst c
  have hgt : 1 < (b ∩ K).card :=
    one_lt_card.mpr ⟨x, mem_inter.mpr ⟨xb,hx⟩, y, mem_inter.mpr ⟨yc,hy⟩, hxy⟩
  exact (not_lt.mpr (apart b hb)) hgt

/-- Each point needs distinct companions, including those of larger
    deficit. Every block contains at most one copy of the point. -/
lemma point_companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) {x : α} (hx : x ∈ P) :
    2 * degree S x + 1 ≤ 2 * M.card + P.card := by
  have hsub : ({x} : Finset α) ⊆ P := singleton_subset_iff.mpr hx
  have ha : ∀ b ∈ S, (b ∩ ({x} : Finset α)).card ≤ 1 := fun b _ => by
    simpa using card_le_card (inter_subset_right (s₁ := b) (s₂ := ({x} : Finset α)))
  simpa using companions meet shift dis hsub ha (mem_singleton_self x)

def cost (S : Finset (Finset α)) (x : α) : ℕ :=
  (13 - degree S x) * (11 - degree S x)

/-- Six points on at most five blocks each would exceed the entire
    deficit budget for 136 blocks. -/
lemma few_low_degree {A U : Finset α}
    (budget : ∑ x ∈ U, cost S x ≤ 147)
    (sub : A ⊆ U) (low : ∀ x ∈ A, degree S x ≤ 5) : A.card ≤ 3 := by
  have h : ∑ _x ∈ A, 48 ≤ ∑ x ∈ A, cost S x := by
    apply sum_le_sum
    intro x hx
    have hx' := low x hx
    exact Nat.mul_le_mul (show 8 ≤ 13 - degree S x by omega)
      (show 6 ≤ 11 - degree S x by omega)
  have hu := sum_le_sum_of_subset (f := cost S) sub
  rw [sum_const, smul_eq_mul] at h
  omega

/-- Under the two budget bounds, separation of deficit-three
    positives rules out every nonempty pair of fractional classes. -/
theorem no_shifts
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, degree S x = 10)
    (bound : K.card ≤ 4) (pc : P.card % 3 = 0) (mc : M.card % 3 = 0)
    (weight : 20 * (P.card + M.card) ≤ 180 + 36 * K.card)
    (lower : ∀ x ∈ P ∪ M, 4 ≤ degree S x)
    (budget : ∑ x ∈ P ∪ M, cost S x ≤ 147) : P.card + M.card = 0 := by
  by_cases hk : 0 < K.card
  · obtain ⟨x,hx⟩ := card_pos.mp hk
    have h := companions meet shift dis sub apart hx
    rw [special x hx] at h
    have hsub := card_le_card sub
    exact (no_four_special meet shift dis sub apart special (by omega) (by omega)
      (by omega)).elim
  have hp := fun x hx => point_companions meet shift dis (x := x) hx
  have hm := fun x hx =>
    point_companions meet (fun b hb => (shift b hb).symm) dis.symm (x := x) hx
  have ps : P.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_left
    intro x hx
    have h' := hp x hx
    omega
  have ms : M.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_right
    intro x hx
    have h' := hm x hx
    omega
  have total : (P ∪ M).card ≤ 3 := by
    apply few_low_degree budget (Subset.refl _)
    intro x hx
    rcases mem_union.mp hx with h|h
    · have h' := hp x h
      omega
    · have h' := hm x h
      omega
  rw [card_union_of_disjoint dis] at total
  by_contra hne
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < (P ∪ M).card by rw [card_union_of_disjoint dis]; omega)
  have hmin := lower x hx
  rcases mem_union.mp hx with h|h
  · have h' := hp x h
    omega
  · have h' := hm x h
    omega

end Seed136Companions

-- Seed135Support

/- At deficiency 22 any nonempty support meeting no old block once
   has a point of deficit at most five. -/
namespace Seed135
open Finset

theorem small_deficit {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (F : Finset α) (d : α → ℕ)
    (hne : F.Nonempty)
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (deg : ∀ x ∈ F, d x + (S.filter (x ∈ ·)).card = 13)
    (upper : ∀ x ∈ F, d x ≤ 10)
    (budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176)
    (support : ∀ b ∈ S, (b ∩ F).card ≠ 1) :
    ∃ x ∈ F, d x ≤ 5 := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image F d hne
  refine ⟨x,hx,?_⟩
  by_contra! h
  have needed : (S.filter (x ∈ ·)).card ≤ (F.erase x).card := by
    apply le_trans _ (Seed136Companions.incidence_le meet (notMem_erase x F))
    calc
      _ = ∑ _b ∈ S.filter (x ∈ ·), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb,hxb⟩ := mem_filter.mp hb
        have pos := card_pos.mpr (show (b ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨hxb,hx⟩⟩)
        have diff : b ∩ F.erase x = (b ∩ F).erase x := by ext; simp; tauto
        rw [diff,card_erase_of_mem (mem_inter.mpr ⟨hxb,hx⟩)]
        have := support b hb
        omega
  rw [card_erase_of_mem hx] at needed
  have hpos := card_pos.mpr hne
  have hd := deg x hx
  have hu := upper x hx
  have cost : (14 - d x) * (d x * (d x - 2)) ≤ 176 := by
    calc
      _ ≤ F.card * (d x * (d x - 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _y ∈ F, d x * (d x - 2) := by simp
      _ ≤ _ := le_trans (sum_le_sum (fun y hy =>
        Nat.mul_le_mul (hmin y hy) (Nat.sub_le_sub_right (hmin y hy) 2))) budget
  interval_cases d x <;> norm_num at cost

end Seed135

-- Seed135Fraction

/- Exclude a nonintegral coordinate when every fractional column costs at
   least a quarter of the number of used axes in squared norm. -/
namespace Seed135Frame
open Finset

lemma fraction_support (z : Fin 157 → ℝ) (b : Finset (Fin 157))
    (line : ∑ x ∈ b, z x = 1) (F : Finset (Fin 157))
    (hf : ∀ x, x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ)) :
    (b ∩ F).card ≠ 1 := by
  classical
  intro h
  obtain ⟨x,hx,uniq⟩ := card_eq_one_iff_existsUnique.mp h
  obtain ⟨hb,hFx⟩ := mem_inter.mp hx
  have others : ∀ y ∈ b.erase x, ∃ k : ℤ, z y = (k : ℝ) := by
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    by_contra bad
    exact ne (uniq y (mem_inter.mpr ⟨mem,(hf y).mpr bad⟩))
  choose! k hk using others
  apply (hf x).mp hFx
  refine ⟨1 - ∑ y ∈ b.erase x, k y, ?_⟩
  rw [← add_sum_erase _ _ hb, sum_congr rfl hk] at line
  push_cast
  linarith

theorem fraction_small
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (z : Fin 157 → ℝ) (lines : ∀ b ∈ S, ∑ x ∈ b, z x = 1)
    (m : ℕ) (lo : 20 ≤ m)
    (half : ∀ x, (¬ ∃ k : ℤ, z x = (k:ℝ)) → m ≤ 4*(13 - (S.filter (x ∈ ·)).card))
    (few : m = 20 → 32 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3) :
    ∀ x, ∃ k : ℤ, z x = (k:ℝ) := by
  classical
  intro w
  by_contra hw
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let F := univ.filter (fun x => ¬ ∃ k : ℤ, z x = (k : ℝ))
  have hf (x) : x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ) := by simp only [F, mem_filter, mem_univ, true_and]
  have nonempty : F.Nonempty := ⟨w,(hf w).mpr hw⟩
  have support (b) (hb : b ∈ S) := fraction_support z b (lines b hb) F hf
  have deg (x) (_ : x ∈ F) : d x + (S.filter (x ∈ ·)).card = 13 :=
    Nat.sub_add_cancel (deg_le_13 S hs hm x)
  have high (x) (hx : x ∈ F) : m ≤ 4 * d x := half x ((hf x).mp hx)
  have total : ∑ x, d x * (d x - 2) = 176 := by
    have h : (∑ x, ((d x * (d x - 2) : ℕ) : ℤ)) = 176 := by
      rw [← sum_delta_excess_eq S hc hs hm]
      apply sum_congr rfl
      intro x _
      change ((d x * (d x - 2) : ℕ) : ℤ) = (d x : ℤ) * ((d x : ℤ)-2)
      by_cases h0 : d x = 0
      · simp [h0]
      have hx := hn x
      have h2 : 2 ≤ d x := by unfold d at *; omega
      rw [Nat.cast_mul,Nat.cast_sub h2]
      norm_num
    exact_mod_cast h
  have budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176 :=
    le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
  obtain ⟨x,hx,small⟩ := Seed135.small_deficit S F d nonempty hm deg
    (fun y _ => delta_le_10 S hc hs hm hn y) budget support
  have hmx := high x hx
  have triples : 32 ≤ freq d 3 := few (by omega)
  have needed : (S.filter (x ∈ ·)).card ≤ (F.erase x).card := by
    apply le_trans _ (Seed136Companions.incidence_le hm (notMem_erase x F))
    calc
      _ = ∑ _b ∈ S.filter (x ∈ ·), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb,hxb⟩ := mem_filter.mp hb
        have pos := card_pos.mpr (show (b ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨hxb,hx⟩⟩)
        have diff : b ∩ F.erase x = (b ∩ F).erase x := by ext; simp only [mem_inter, mem_erase, and_left_comm]
        rw [diff,card_erase_of_mem (mem_inter.mpr ⟨hxb,hx⟩)]
        have := support b hb
        omega
  rw [card_erase_of_mem hx] at needed
  have hxdeg := deg x hx
  have both : 15 * F.card + 3 * freq d 3 ≤ 176 := by
    calc
      _ = ∑ y, ((if y ∈ F then 15 else 0) + (if d y = 3 then 3 else 0)) := by
        have hu : univ.filter (fun y => y ∈ F) = F := by ext; simp
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, hu, sum_const, sum_const,
          smul_eq_mul, smul_eq_mul]
        unfold freq
        ring
      _ ≤ _ := by
        rw [← total]
        apply sum_le_sum
        intro y _
        by_cases hy : y ∈ F
        · have hv := high y hy
          have h5 : 5 ≤ d y := by omega
          rw [if_pos hy, if_neg (show d y ≠ 3 by omega)]
          exact Nat.mul_le_mul h5 (show 3 ≤ d y - 2 by omega)
        · rw [if_neg hy]
          split
          · rename_i h3
            norm_num [h3]
          · simp
  omega

end Seed135Frame

-- Seed135Odd
/- Axis construction adapted from Seed136Odd and PR 101570.
   Exclude half-integral columns using incidence and projection. -/
namespace Seed135Frame
open Finset

set_option maxHeartbeats 1500000 in
theorem odd_direction
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (tight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (size : 20 ≤ m0) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
  have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
      ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        if t = i then (1 : ℝ) else 0 := by
    obtain ⟨c0, hc0⟩ := walk_alt_in_range_S R a b hab G hG w_odd
    have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    obtain ⟨ci, hci⟩ := walk_alt_in_range_S R a b hab G hG wi
    let s : ℝ := (-1 : ℝ) ^ wi.length
    refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
        (if t = a r ∨ t = b r then ci r else 0) +
          (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
    simp only [s]
    ring
  choose c_e hc_e using hS_basis
  let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
    ∑ r : {r // r ∈ R}, c_e i r • u r.1
  have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
    V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
  have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    simp only [f]
    rw [edge_model_gram_eq R u a b hgram]
    have hterm : ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
        (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
        if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
      rw [hc_e i t, hc_e j t]
      by_cases hti : t = i
      · subst hti; split_ifs <;> norm_num
      · simp [hti]
    simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
  have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
    intro r
    have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
      simp
    have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
      simp only [f, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
    rw [hL, hR]
    apply edge_model_T_eq_of_S_eq R u a b hgram
    intro i
    have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
        if i = a r ∨ i = b r then 1 else 0 := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr]
      simp_rw [h1, sum_ite_eq', mem_univ, if_true]
    have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
        (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a s ∨ i = b s then c_e (a r) s else 0) +
          (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
      simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
    rw [hsp1, hsp2]
    by_cases ha' : i = a r <;> by_cases hb' : i = b r
    · exact absurd (ha'.symm.trans hb') (hab r)
    · simp [ha', hab r]
    · simp [hb', (hab r).symm]
    · simp [ha', hb']
  -- Step 3: ⟪f i, v0⟫ = 1 for all i : Fin m0
  have hf_v0 : ∀ i : Fin m0, inner ℝ (f i) v0 = 1 := by
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) v0 - 1
    have hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0 := fun r => by
      simp only [g]
      have hsum : inner ℝ (f (a r)) v0 + inner ℝ (f (b r)) v0 = inner ℝ (u r.1) v0 := by
        rw [hu_eq r, inner_add_left]
      have hv2 : inner ℝ (u r.1) v0 = 2 := by
        rw [real_inner_comm, hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have hw0_eq := walk_alt_zero R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hw0_eq
    have hg0 : g w0 = 0 := by linarith
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    have hi_eq := walk_alt_zero R a b G hG g hg wi
    rw [hg0, mul_zero] at hi_eq
    linarith
  -- Step 5: All-integral vs all-half-integral dichotomy for every point x : Fin 157
  have hdich : ∀ x : Fin 157,
      (∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
      (∀ i : Fin m0, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
    intro x
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) (u x)
    have hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ) := fun r => by
      have hsum : g (a r) + g (b r) = inner ℝ (u r.1) (u x) := by
        simp only [g]; rw [← inner_add_left, ← hu_eq r]
      rw [hsum]
      by_cases hrx : r.1 = x
      · subst hrx; exact ⟨2, by rw [hdiag, (mem_filter.mp r.2).2]; norm_num⟩
      · rw [hoff r.1 x hrx]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨k0, hk0⟩ := walk_alt_int R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hk0
    have h2g0 : 2 * g w0 = (k0 : ℝ) := by linarith
    rcases Int.even_or_odd k0 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      have hg0_int : g w0 = (m : ℝ) := by
        rw [hm] at h2g0; push_cast at h2g0; linarith
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul, hg0_int] at hki
        exact ⟨ki + m, by push_cast; linarith⟩
      · rw [hod.neg_one_pow, hg0_int] at hki
        exact ⟨ki - m, by push_cast; linarith⟩
    · right
      have hg0_half : 2 * g w0 = ((2 * m + 1 : ℤ) : ℝ) := by
        rw [hm] at h2g0; exact h2g0
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul] at hki
        refine ⟨m + ki, ?_⟩
        push_cast at hg0_half ⊢
        linarith
      · rw [hod.neg_one_pow] at hki
        refine ⟨ki - m - 1, ?_⟩
        push_cast at hg0_half ⊢
        linarith
  let w := v0 - ∑ i, f i
  have wv : inner ℝ w v0 = 22 - (m0:ℝ) := by
    simp only [w,inner_sub_left,vv,sum_inner,hf_v0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ww : inner ℝ w w = 22 - (m0:ℝ) := by
    have wf (i : Fin m0) : inner ℝ w (f i) = 0 := by
      rw [real_inner_comm]
      simp [w,inner_sub_right,hf_v0,inner_sum,hf_orth]
    conv => lhs; rhs; unfold w
    rw [inner_sub_right,wv,inner_sum]
    simp [wf]
  refine ⟨f w0, hfV w0, by rw [hf_orth, if_pos rfl], hf_v0 w0, ?_⟩
  apply fraction_small S hcard hsize hmeet hno12 (fun x => inner ℝ (f w0) (u x)) _ m0 size
  · intro x bad
    rcases hdich x with whole|half
    · exact (bad (whole w0)).elim
    let c := fun i => inner ℝ (f i) (u x)
    let p := ∑ i, c i • f i
    have hfp (i) : inner ℝ (f i) p = c i := by
      simp [p,inner_sum,inner_smul_right,hf_orth]
    have pp : inner ℝ p p = ∑ i, (c i)^2 := by
      conv => lhs; lhs; unfold p
      rw [sum_inner]
      simp_rw [real_inner_smul_left,hfp,sq]
    have px : inner ℝ p (u x) = ∑ i, (c i)^2 := by
      rw [show p = ∑ i, c i • f i from rfl,sum_inner]
      simp [real_inner_smul_left,c,sq]
    have pos := real_inner_self_nonneg (x := u x - p)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm p (u x),
      pp,px,hdiag] at pos
    have lower : (m0:ℝ) ≤ 4 * ∑ i, (c i)^2 := by
      rw [mul_sum]
      calc
        _ = ∑ _i : Fin m0, (1:ℝ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          obtain ⟨k,hk⟩ := half i
          push_cast at hk
          unfold c
          rcases le_or_gt 0 k with h|h
          · have hh : 0 ≤ (k:ℝ) := by exact_mod_cast h
            nlinarith
          · have hh : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith
    have h : (m0:ℝ) ≤ 4 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ) := by linarith
    exact_mod_cast h
  · intro h
    have orth (x) (hx : (S.filter (x ∈ ·)).card = 11) : inner ℝ w (u x) = 0 := by
      have hwf (i) : inner ℝ w (f i) = 0 := by
        rw [real_inner_comm]
        simp [w,inner_sub_right,hf_v0,inner_sum,hf_orth]
      let r : {r // r ∈ R} := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      change inner ℝ w (u r.val) = 0
      rw [hu_eq,inner_add_right,hwf,hwf,add_zero]
    have hw : w ∈ V := V.sub_mem hv (V.sum_mem fun i _ => hfV i)
    exact (frame_residual S hcard hsize hmeet hno12 V u v0 hdiag hv0_u tight hv vv total
      w hw (wv.trans ww.symm) orth).2 (by rw [ww,h]; norm_num)
  · intro b hb
    rw [← inner_sum,hsum_L b hb,hf_v0]

end Seed135Frame

-- Seed135Rotate

namespace Seed135Frame
open Finset Submodule

/- A column of squared length and mass three, with pad sum zero,
   has binary integer part on the twenty used axes. -/
private theorem rotate20_binary {m : ℕ} (size : m=20)
    (s z : Fin m → ℤ) (a : ℝ)
    (sign : ∀ i, s i=1 ∨ s i= -1) (half : |a|≤1/2)
    (mass : ∑ i, z i = 3)
    (norm : ∑ i, ((z i:ℝ) + a*s i)^2 ≤ 3) :
    (∀ i, z i=0 ∨ z i=1) ∧ (|∑ i,s i*z i|=1 ∨ |∑ i,s i*z i|=3) := by
  let q := ∑ i,z i^2
  let b := ∑ i,s i*z i
  have gap (i) : z i = 0 ∨ z i = 1 ∨ 2 ≤ z i ^ 2 - z i := by
    rcases show z i ≤ -1 ∨ z i = 0 ∨ z i = 1 ∨ 2 ≤ z i by omega with h|h|h|h
    · right; right; nlinarith
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right; nlinarith
  have each (i) : |s i*z i| ≤ z i^2 := by
    rw [abs_mul, show |s i|=1 by rcases sign i with h|h <;> norm_num [h], one_mul,abs_le]
    rcases show z i ≤ -1 ∨ z i = 0 ∨ 1 ≤ z i by omega with h|h|h <;> constructor <;> nlinarith
  have bound : |b| ≤ q := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => each i))
  have expand (i) : ((z i:ℝ) + a*s i)^2 =
      ((z i ^ 2:ℤ):ℝ) + 2*a*((s i*z i:ℤ):ℝ) + a^2 := by
    rcases sign i with h|h <;> rw [h] <;> push_cast <;> ring
  simp_rw [expand] at norm
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Int.cast_sum,← Int.cast_sum,
      sum_const,card_univ,show Fintype.card (Fin m) = 20 by rw [Fintype.card_fin,size],nsmul_eq_mul] at norm
  have norm' : (q:ℝ)+2*a*(b:ℝ)+20*a^2 ≤ 3 := by
    simpa only [Nat.cast_ofNat] using norm
  have bin (i) : z i=0 ∨ z i=1 := by
    by_contra! bad
    have low : 2 ≤ q-3 := by
      rw [← mass]
      unfold q
      rw [← sum_sub_distrib]
      refine (((gap i).resolve_left bad.1).resolve_left bad.2).trans
        (single_le_sum (f := fun j => z j^2-z j) ?_ (mem_univ i))
      intro j _
      rcases gap j with h|h|h
      · simp [h]
      · simp [h]
      · omega
    have hq : 5 ≤ (q:ℝ) := by exact_mod_cast (show 5 ≤ q by omega)
    have hb : -(a * (b : ℝ)) ≤ |a| * (q : ℝ) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (abs_nonneg _)
    have cost := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr half)
    nlinarith only [norm',hb,cost,sq_nonneg (4*|a| - 1),sq_abs a]
  have eq : q = 3 := by
    apply Eq.trans _ mass
    exact sum_congr rfl fun i _ => by rcases bin i with h|h <;> simp [h]
  have odd : 2 ∣ b-3 := by
    rw [← mass]
    unfold b
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rcases sign i with h|h <;> rw [h] <;> ring_nf <;> omega
  refine ⟨bin,?_⟩
  change |b| = 1 ∨ |b| = 3
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h] at bound ⊢; omega
  · rw [abs_of_nonpos h] at bound ⊢; omega

private lemma rotate20_norm {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    ‖y‖^2 = ∑ i, (y i)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [sq]

set_option maxHeartbeats 900000 in
theorem rotate20 {m : ℕ} (size : m=20) (s z : Fin m → ℤ) (a : ℝ)
    (y : EuclideanSpace ℝ (Pad m)) (sign : ∀ i, s i=1 ∨ s i= -1)
    (bal : ∑ i,s i=0) (half : |a|≤1/2)
    (shift : ∀ i, y (.inl i) = (z i:ℝ) + a*s i)
    (mass : ∑ i,y i=3) (norm : ∑ i,(y i)^2=3)
    (pad : ∑ j : Fin (22-m), y (.inr j)=0) :
    (∀ i, z i=0 ∨ z i=1) ∧ (∑ i,z i)=3 ∧ (|∑ i,s i*z i|=1 ∨ |∑ i,s i*z i|=3) ∧
    ∃ e : EuclideanSpace ℝ (Pad m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Pad m),
      (∀ i,e y (.inl i)=z i) ∧ (∀ j, e y (.inr j)=0) ∧
      (∀ x,∑ i,e x i = ∑ i,x i) ∧
      (∀ x,∑ j : Fin (22-m),e x (.inr j)= ∑ j : Fin (22-m),x (.inr j)) ∧
      (∀ x,∃ b : ℝ, ∀ i : Fin m,e x (.inl i)=x (.inl i)+b*s i) := by
  classical
  have sz : ∑ i,z i=3 := by
    have h := mass
    rw [Fintype.sum_sum_type, pad,add_zero] at h
    simp_rw [shift] at h
    rw [sum_add_distrib,← mul_sum,← Int.cast_sum,← Int.cast_sum,bal,
      Int.cast_zero,mul_zero,add_zero] at h
    exact_mod_cast h
  have nn : ∑ i, ((z i:ℝ) + a*s i)^2 ≤ 3 := by
    have h := norm
    rw [Fintype.sum_sum_type] at h
    simp_rw [shift] at h
    have tail : 0 ≤ ∑ j : Fin (22-m), y (.inr j)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  obtain ⟨bin,small⟩ := rotate20_binary size s z a sign half sz nn
  let Z : EuclideanSpace ℝ (Pad m) := WithLp.toLp 2
    (Sum.elim (fun i => (z i:ℝ)) (fun _ => (0:ℝ)))
  have left (i) : Z (.inl i) = z i := rfl
  have right (i) : Z (.inr i) = 0 := rfl
  have zsum : ∑ i,Z i = 3 := by
    rw [Fintype.sum_sum_type]
    simp_rw [left,right,sum_const_zero,add_zero,← Int.cast_sum,sz]
    norm_num
  have same : ‖y‖=‖Z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),rotate20_norm,rotate20_norm,norm,← zsum]
    refine sum_congr rfl fun i _ => ?_
    cases i with
    | inl j => rcases bin j with h|h <;> norm_num [left,h]
    | inr j => norm_num [right]
  let e := reflection (ℝ ∙ (y - Z))ᗮ
  have mapped : e y = Z := reflection_sub same
  have coeff (x) : ∃ c : ℝ, e x = x + c • (y-Z) := by
    unfold e
    rw [reflection_orthogonal_apply,reflection_singleton_apply]
    refine ⟨-2 * (inner ℝ (y-Z) x / (RCLike.ofReal ‖y-Z‖ : ℝ)^2), ?_⟩
    rw [two_smul, neg_mul, neg_smul, mul_smul, two_smul]
    abel
  refine ⟨bin,sz,small,e,fun i => by rw [mapped,left],fun j => by rw [mapped,right],?_,?_,?_⟩
  · intro x
    obtain ⟨c,h⟩ := coeff x
    rw [h]
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,mass,zsum]
    ring
  · intro x
    obtain ⟨c,h⟩ := coeff x
    rw [h]
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,right]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,pad,sum_const_zero]
    ring
  · intro x
    obtain ⟨c,h⟩ := coeff x
    refine ⟨c*a,fun i => ?_⟩
    rw [h]
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,left,shift]
    ring

/-- The signed change leaves every cross-edge evaluation invariant. -/
theorem rotate20_edge {m : ℕ} (s : Fin m → ℤ)
    (e : EuclideanSpace ℝ (Pad m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Pad m))
    (delta : ∀ x,∃ b : ℝ, ∀ i : Fin m,e x (.inl i)=x (.inl i)+b*s i)
    (i j : Fin m) (cross : s i + s j = 0) (x : EuclideanSpace ℝ (Pad m)) :
    e x (.inl i) + e x (.inl j) = x (.inl i) + x (.inl j) := by
  obtain ⟨c,h⟩ := delta x
  rw [h,h]
  have z : (s i : ℝ) + s j = 0 := by exact_mod_cast cross
  linear_combination c*z

/-- Preservation of total mass means that the isometry fixes the ones vector. -/
theorem rotate20_ones {m : ℕ} (e : EuclideanSpace ℝ (Pad m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Pad m))
    (preserve : ∀ x,∑ i,e x i = ∑ i,x i)
    (v : EuclideanSpace ℝ (Pad m)) (one : ∀ i,v i=1) : e v = v := by
  have dot (x) : inner ℝ x v = ∑ i,x i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [one]
  have h (x) : inner ℝ x (e v - v) = 0 := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [inner_sub_right,e.inner_map_map,dot,dot,preserve,sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (h _))

end Seed135Frame

-- Seed135ParityData

namespace Seed135Frame
open Finset

/- Scale the two unused coordinates by three before subtracting.
   The Gram identity gives an integral product even though the
   individual pad entries need not yet be integral. -/
theorem parity_data {ι : Type} [Fintype ι] (s : ι → ℤ)
    (Y : Fin 157 → ι → ℝ) (z : Fin 157 → ι → ℤ)
    (j q : Fin 157 → ℤ) (l r : Fin 157 → ℝ)
    (ss : ∑ i, (s i)^2 = 20)
    (shift : ∀ x i, Y x i = (z x i:ℝ)+(j x:ℝ)/3*s i)
    (pads : ∀ x, l x+r x=(q x:ℝ))
    (pair : ∀ x y, ∃ k : ℤ, (∑ i, Y x i*Y y i)+l x*l y+r x*r y=(k:ℝ)) :
    let y := fun x => 3*(l x-r x)
    (∀ x z, ∃ k : ℤ, y x*y z = (k:ℝ)) ∧
    (∀ x, ∃ n : ℤ, (y x)^2 = (n:ℝ) ∧ 2 ∣ n - q x ∧ 3 ∣ n + (j x)^2) := by
  intro y
  choose K hK using pair
  let Z := fun x i => 3*z x i + j x*s i
  let D := fun x w => 18*K x w - 2*(∑ i, Z x i*Z w i) - 9*q x*q w
  have identity (x w) : y x*y w = (D x w:ℝ) := by
    have scaled : ((∑ i, Z x i*Z w i : ℤ):ℝ) = 9*(∑ i, Y x i*Y w i) := by
      rw [Int.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [shift,shift]
      unfold Z
      push_cast
      ring
    unfold D y
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      scaled,← hK,← pads,← pads]
    norm_num
    ring
  refine ⟨fun x w => ⟨D x w,identity x w⟩,?_⟩
  intro x
  refine ⟨D x x,by rw [sq,identity],?_,?_⟩
  · have even : 2 ∣ q x*q x - q x := by
      rcases Int.even_or_odd (q x) with ⟨m,hm⟩|⟨m,hm⟩
      · refine ⟨2*m^2 - m,?_⟩
        rw [hm]
        ring
      · refine ⟨2*m^2 + m,?_⟩
        rw [hm]
        ring
    unfold D
    rw [mul_assoc 9]
    omega
  · let C := ∑ i, (3*z x i^2 + 2*z x i*j x*s i)
    have e : (∑ i, Z x i*Z x i) = 3*C + j x^2*20 := by
      unfold C
      rw [← ss, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold Z
      ring
    refine ⟨6*K x x - 2*C - 13*j x^2 - 3*q x^2,?_⟩
    unfold D
    rw [e]
    ring

end Seed135Frame

-- Seed135Parity

namespace Seed135Frame
open Finset

/- Pairwise integral products force a common squarefree part of every
   nonzero squared projection. -/
private theorem kernel_dvd20 (s u m k : ℕ) (hs : Squarefree s) (hu : u ≠ 0)
    (pair : u^2*s*m = k^2) : s ∣ m := by
  have ud : u ∣ k := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    (show u^2 ∣ k^2 from ⟨s*m, by rw [← pair,mul_assoc]⟩)
  obtain ⟨l,rfl⟩ := ud
  rw [mul_pow,mul_assoc] at pair
  have eq := mul_left_cancel₀ (pow_ne_zero 2 hu) pair
  have sd : s ∣ l := (hs.dvd_pow_iff_dvd two_ne_zero).mp ⟨m,eq.symm⟩
  obtain ⟨v,rfl⟩ := sd
  refine ⟨v^2,mul_left_cancel₀ hs.ne_zero ?_⟩
  rw [eq]
  ring

private theorem sq_mod3_20 (x : ℤ) : x^2%3 = 0 ∨ x^2%3 = 1 := by
  rw [sq,Int.mul_emod]
  have : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> norm_num

theorem parity20 (y : Fin 157 → ℝ) (j q : Fin 157 → ℤ)
    (pair : ∀ x z, ∃ k : ℤ, y x*y z = (k:ℝ))
    (total : ∑ x,(y x)^2 = 216)
    (squares : ∀ x, ∃ n : ℤ, (y x)^2 = (n:ℝ) ∧ 2 ∣ n - q x ∧ 3 ∣ n + (j x)^2)
    (someOdd : ∃ x, Odd (q x)) : ∀ x, 3 ∣ j x := by
  choose n hn hp hm using squares
  have pos (x) : 0 ≤ n x := by
    have h : (0:ℝ) ≤ n x := by rw [← hn]; exact sq_nonneg _
    exact_mod_cast h
  simp_rw [hn] at total
  have nt : ∑ x, n x = 216 := by exact_mod_cast total
  intro x
  by_contra bad
  have nonzero : ¬ (3:ℤ) ∣ (j x)^2 := fun hd =>
    bad ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hd)
  have hmod := hm x
  have two : n x % 3 = 2 := by
    have := sq_mod3_20 (j x)
    omega
  obtain ⟨s,u,he,hs⟩ := Nat.sq_mul_squarefree (n x).natAbs
  have hu : u ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
    omega
  have sd (i) : (s:ℤ) ∣ n i := by
    obtain ⟨k,hk⟩ := pair x i
    have eq : n x * n i = k^2 := by
      have e : (n x:ℝ) * (n i:ℝ) = (k:ℝ)^2 := by
        rw [← hk,mul_pow,hn,hn]
      exact_mod_cast e
    have e := congrArg Int.natAbs eq
    rw [Int.natAbs_mul,Int.natAbs_pow,← he] at e
    have d := kernel_dvd20 _ _ _ _ hs hu e
    exact Int.natAbs_dvd_natAbs.mp (by simpa using d)
  have st : (s:ℤ) ∣ 216 := nt ▸ dvd_sum (fun i _ => sd i)
  have s6 : s ∣ 6 := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (show s ∣ 6^3 by norm_num; exact_mod_cast st)
  have upper := Nat.le_of_dvd (by norm_num : 0 < 6) s6
  obtain ⟨i,w,hw⟩ := someOdd
  have odd : ¬ (2:ℤ) ∣ s := by
    intro h
    have := dvd_trans h (sd i)
    have := hp i
    omega
  have nd : ¬ (3:ℤ) ∣ s := by
    intro h
    have := dvd_trans h (sd x)
    omega
  have one : s = 1 := by
    have five : s ≠ 5 := by intro h; rw [h] at s6; norm_num at s6
    omega
  have e : (u:ℤ)^2 = n x := by
    rw [one,mul_one] at he
    have hu' : (u:ℤ)^2 = ((n x).natAbs:ℤ) := by exact_mod_cast he
    simpa [Int.natCast_natAbs,abs_of_nonneg (pos x)] using hu'
  rw [← e] at two
  have := sq_mod3_20 u
  omega

end Seed135Frame

-- Seed135PadZero

namespace Seed135Frame
open Finset

/- With 28 units of squared mass there are at most 28 nonzero pad
   sums. Even pad sums alone would cost at least 2·26. -/
theorem pad_zero20 (q : Fin 157 → ℤ) (total : ∑ x, q x = 26)
    (square : ∑ x, (q x)^2 = 28) (D : Finset (Fin 157)) (many : 32 ≤ D.card) :
    (∃ x ∈ D, q x = 0) ∧ ∃ x, Odd (q x) := by
  constructor
  · by_contra! h
    have lower : (D.card:ℤ) ≤ ∑ x, (q x)^2 := by
      calc
        _ = ∑ _x ∈ D, (1:ℤ) := by simp
        _ ≤ ∑ x ∈ D, (q x)^2 := by
          apply sum_le_sum
          intro x hx
          have := sq_pos_of_ne_zero (h x hx)
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _ => sq_nonneg _)
    omega
  · by_contra! h
    have lower : ∑ x, 2*q x ≤ ∑ x, (q x)^2 := by
      apply sum_le_sum
      intro x _
      rcases Int.even_or_odd (q x) with ⟨k,hk⟩|odd
      · rcases le_or_gt k 0 with l|l
        · nlinarith
        · have h1 : 1 ≤ k := by omega
          nlinarith
      · exact (h x odd).elim
    rw [← mul_sum,total,square] at lower
    norm_num at lower

end Seed135Frame

-- Seed135Binary20

namespace Seed135Frame
open Finset

private theorem dot_binary20 {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i*y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

private theorem moment_binary20 {m : ℕ} (L R : Fin (22-m)) (ne : L ≠ R)
    (all : (univ : Finset (Fin (22-m))) = {L,R})
    (Y : Fin 157 → EuclideanSpace ℝ (Pad m))
    (tight : ∀ w : EuclideanSpace ℝ (Pad m), ∑ x, (inner ℝ w (Y x))^2=12*inner ℝ w w+(∑ i,w i)^2)
    (c d : ℝ) :
    ∑ x, (c*Y x (.inr L)+d*Y x (.inr R))^2 = 12*(c*c+d*d)+(c+d)^2 := by
  let w : EuclideanSpace ℝ (Pad m) := WithLp.toLp 2
    (Sum.elim (fun _ => (0:ℝ)) (fun i => if i=L then c else d))
  have wl : w (.inr L) = c := by simp [w]
  have wr : w (.inr R) = d := by simp [w,ne.symm]
  have wu (i) : w (.inl i) = 0 := rfl
  have eval (x) : inner ℝ w x = c*x (.inr L)+d*x (.inr R) := by
    rw [dot_binary20,Fintype.sum_sum_type,all,sum_pair ne,wl,wr]
    simp [wu]
  have h := tight w
  simp_rw [eval] at h
  rw [wl,wr,Fintype.sum_sum_type,all,sum_pair ne,wl,wr] at h
  simpa only [wu,sum_const_zero,zero_add] using h

private theorem clear_binary20 {m : ℕ} (s : Fin m → ℤ)
    (z : Fin 157 → Fin m → ℤ) (b : Fin 157 → ℝ)
    (T : Fin 157 → EuclideanSpace ℝ (Pad m))
    (shift : ∀ x i, T x (.inl i) = (z x i:ℝ)+b x*s i)
    (pair : ∀ x y, ∃ k : ℤ, inner ℝ (T x) (T y)=(k:ℝ))
    (p : Fin 157)
    (small : |∑ i,s i*z p i|=1 ∨ |∑ i,s i*z p i|=3)
    (used : ∀ i, T p (.inl i) = z p i) (pads : ∀ j, T p (.inr j)=0) :
    ∀ x, ∃ j : ℤ, b x = (j:ℝ)/3 := by
  intro x
  obtain ⟨k,hk⟩ := pair x p
  rw [dot_binary20,Fintype.sum_sum_type] at hk
  simp_rw [used,pads,mul_zero,sum_const_zero,add_zero,shift x,add_mul,
    mul_assoc,sum_add_distrib,← mul_sum] at hk
  let n := k - ∑ i, z x i*z p i
  let B := ∑ i,s i*z p i
  have eq : b x * (B:ℝ) = (n:ℝ) := by
    unfold B n
    push_cast
    linarith
  have div : B ∣ 3 := by
    rw [← abs_dvd]
    unfold B; rcases small with h|h <;> norm_num [h]
  obtain ⟨q,hq⟩ := div
  have hq' : (3:ℝ) = (B:ℝ)*q := by exact_mod_cast hq
  refine ⟨n*q,?_⟩
  rw [Int.cast_mul,← eq]
  nlinarith [congrArg (fun t => b x*t) hq']

set_option maxHeartbeats 1600000 in
theorem binary20 {m : ℕ} (size : m=20) (s : Fin m → ℤ)
    (z : Fin 157 → Fin m → ℤ) (a : Fin 157 → ℝ)
    (Y : Fin 157 → EuclideanSpace ℝ (Pad m)) (d : Fin 157 → ℕ)
    (sign : ∀ i, s i=1 ∨ s i= -1) (bal : ∑ i,s i=0) (half : ∀ x, |a x|≤1/2)
    (shift : ∀ x i, Y x (.inl i) = (z x i:ℝ)+a x*s i)
    (mass : ∀ x, ∑ i,Y x i=(d x:ℝ)) (norm : ∀ x, ∑ i,(Y x i)^2=(d x:ℝ))
    (pair : ∀ x y, ∃ k : ℤ, inner ℝ (Y x) (Y y)=(k:ℝ))
    (many : 32 ≤ (univ.filter (fun x => d x = 3)).card)
    (sum : ∀ i, ∑ x,Y x i=13)
    (tight : ∀ w : EuclideanSpace ℝ (Pad m), ∑ x, (inner ℝ w (Y x))^2=12*inner ℝ w w+(∑ i,w i)^2) :
    ∃ w : EuclideanSpace ℝ (Pad m), inner ℝ w w=1 ∧ (∑ i,w i)=1 ∧
      ∀ x,∃ k:ℤ, inner ℝ w (Y x)=(k:ℝ) := by
  classical
  let L : Fin (22-m) := ⟨0,by omega⟩
  let R : Fin (22-m) := ⟨1,by omega⟩
  have ne : L ≠ R := by intro e; have := congrArg Fin.val e; simp [L,R] at this
  have all : (univ : Finset (Fin (22-m))) = {L,R} := by
    ext i
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    change i = ⟨0,_⟩ ∨ i = ⟨1,_⟩
    rcases show i.val = 0 ∨ i.val = 1 by omega with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let q := fun x => (d x:ℤ) - ∑ i, z x i
  have pad (x) : ∑ j : Fin (22-m), Y x (.inr j) = (q x:ℝ) := by
    have h := mass x
    rw [Fintype.sum_sum_type] at h
    simp_rw [shift x] at h
    rw [sum_add_distrib,← mul_sum,← Int.cast_sum,← Int.cast_sum,bal,
      Int.cast_zero,mul_zero,add_zero] at h
    unfold q
    rw [Int.cast_sub,Int.cast_natCast]
    linarith
  have row (x) : Y x (.inr L) + Y x (.inr R) = (q x:ℝ) := by
    rw [← pad,all,sum_pair ne]
  have qs : ∑ x, q x = 26 := by
    have t : ∑ x, (q x:ℝ) = 26 := by
      simp_rw [← row]
      rw [sum_add_distrib,sum,sum]
      norm_num
    exact_mod_cast t
  have qq : ∑ x, (q x)^2 = 28 := by
    have t := moment_binary20 L R ne all Y tight 1 1
    simp_rw [one_mul,row] at t
    norm_num at t
    exact_mod_cast t
  obtain ⟨⟨p,hp,zero⟩,odd⟩ := pad_zero20 q qs qq _ many
  have dp := (mem_filter.mp hp).2
  obtain ⟨_,_,small,e,used,pads,preserve,psum,change_used⟩ :=
    rotate20 size s (z p) (a p) (Y p) sign bal (half p) (shift p)
      (by rw [mass,dp]; norm_num) (by rw [norm,dp]; norm_num) (by rw [pad,zero,Int.cast_zero])
  let T := fun x => e (Y x)
  have gram (x y) : ∃ k : ℤ, inner ℝ (T x) (T y)=(k:ℝ) := by
    unfold T
    rw [e.inner_map_map]
    exact pair x y
  have tT (w : EuclideanSpace ℝ (Pad m)) :
      ∑ x, (inner ℝ w (T x))^2=12*inner ℝ w w+(∑ i,w i)^2 := by
    obtain ⟨v,rfl⟩ := e.surjective w
    unfold T
    simp_rw [e.inner_map_map,preserve]
    exact tight v
  choose b hb using fun x => change_used (Y x)
  let c := fun x => a x + b x
  have trans (x i) : T x (.inl i) = (z x i:ℝ)+c x*s i := by
    unfold T c
    rw [hb,shift]
    ring
  choose j hj using clear_binary20 s z c T trans gram p small used pads
  let l := fun x => T x (.inr L)
  let r := fun x => T x (.inr R)
  have lr (x) : l x + r x = (q x:ℝ) := by
    rw [← pad,← psum (Y x),all,sum_pair ne]
  have ss : ∑ i,(s i)^2=20 := by
    have h (i) : (s i)^2=1 := by rcases sign i with h|h <;> norm_num [h]
    simp [h,size]
  have pairT (x y) : ∃ k : ℤ, (∑ i,T x (.inl i)*T y (.inl i))+l x*l y+r x*r y=(k:ℝ) := by
    obtain ⟨k,hk⟩ := gram x y
    rw [dot_binary20,Fintype.sum_sum_type,all,sum_pair ne,← add_assoc] at hk
    exact ⟨k,hk⟩
  obtain ⟨py,sy⟩ := parity_data s (fun x i => T x (.inl i)) z j q l r ss
    (fun x i => by rw [trans,hj]) lr pairT
  have total : ∑ x, (3*(l x-r x))^2 = 216 := by
    have h := moment_binary20 L R ne all T tT 3 (-3)
    norm_num at h
    unfold l r
    simp_rw [mul_sub,sub_eq_add_neg]
    exact h
  have div := parity20 (fun x => 3*(l x-r x)) j q py total sy odd
  let i : Fin m := ⟨0,by omega⟩
  let v : EuclideanSpace ℝ (Pad m) := WithLp.toLp 2 (fun u => if u = Sum.inl i then (1:ℝ) else 0)
  have eval (x : EuclideanSpace ℝ (Pad m)) : inner ℝ v x = x (.inl i) := by
    rw [dot_binary20]
    simp [v,ite_mul]
  refine ⟨e.symm v,?_,?_,?_⟩
  · rw [e.symm.inner_map_map,eval]
    simp [v]
  · rw [← preserve (e.symm v),e.apply_symm_apply]
    simp [v]
  · intro x
    obtain ⟨k,hk⟩ := div x
    refine ⟨z x i+k*s i,?_⟩
    rw [← e.inner_map_map,e.apply_symm_apply,eval]
    change T x (.inl i) = _
    rw [trans,hj,hk]
    push_cast
    ring

end Seed135Frame

-- Seed135Many20

namespace Seed135Frame
open Finset
private theorem many20_dot_real {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

set_option maxHeartbeats 1200000 in
theorem many20
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (_hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (tight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (size : m0 = 20) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (dim : Module.finrank ℝ V = 22)
    (A B : Finset (Fin m0)) (_cover : A ∪ B = univ) (_disj : Disjoint A B)
    (_cross : ∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A))
    (_bal : A.card = B.card) :
    32 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let U : Fin 157 → V := fun x => ⟨u x,huV x⟩
  let v' : V := ⟨v0,hv⟩
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v0 (u r.val) = 2
    rw [hv0_u, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim (show m0 ≤ 22 by omega) v'
    (fun r : {r // r ∈ R} => U r.val) a b hab vv root hgram
  -- This estimate needs only two unused axes, irrespective of the signs.
  let W : EuclideanSpace ℝ (Pad m0) := WithLp.toLp 2
    (Sum.elim (fun _ => (0:ℝ)) (fun _ => (1:ℝ)))
  let w := e.symm W
  have ew : e w = W := e.apply_symm_apply W
  have tail : 22-m0=2 := by omega
  have ww : inner ℝ w w = 2 := by
    rw [← e.inner_map_map,ew,many20_dot_real,Fintype.sum_sum_type]
    change (∑ _ : Fin m0, (0:ℝ)*0) + ∑ _ : Fin (22-m0), (1:ℝ)*1 = _
    simp [tail]
  have wv : inner ℝ w v' = inner ℝ w w := by
    rw [ww, ← e.inner_map_map,ew,many20_dot_real]
    simp_rw [ev,mul_one]
    rw [Fintype.sum_sum_type]
    change (∑ _ : Fin m0, (0:ℝ)) + ∑ _ : Fin (22-m0), (1:ℝ) = _
    simp [tail]
  have orth (x) (hx : (S.filter (x ∈ ·)).card = 11) : inner ℝ w (U x) = 0 := by
    let r : {r // r ∈ R} := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    change inner ℝ w (U r.val) = 0
    rw [real_inner_comm,edge r w,ew]
    exact add_zero _
  exact (frame_residual S hcard hsize hmeet hno12 V u v0 hdiag hv0_u tight hv vv total
    w.val w.property wv orth).2 ww.ge

end Seed135Frame

-- Seed135Balanced

/- Order twelve, balanced 11+11. The signed projections y transform by
   one common sign under reflection perpendicular to the sign vector. -/
namespace Seed135Frame
open Finset

private lemma small_shift22 (m k B E : ℤ) (t : ℝ)
    (lo : 1 ≤ m) (hi : m ≤ 5)
    (frac : (m : ℝ)*t = k)
    (norm : (E : ℝ) + 2*t*B + 22*t^2 = 0) :
    ∃ q : ℤ, t = q := by
  let q := k / m
  let r := k % m
  have h := Int.emod_add_mul_ediv k m
  have split : (m : ℝ)*(t-q) = r := by
    have hk : (r:ℝ) + m*(q:ℝ) = k := by exact_mod_cast h
    linarith
  have eq : m^2*(E + 2*q*B + 22*q^2) + 2*r*m*(B + 22*q) + 22*r^2 = 0 := by
    have e : (m:ℝ)^2*((E:ℝ) + 2*q*(B:ℝ) + 22*(q:ℝ)^2) +
        2*r*(m:ℝ)*((B:ℝ) + 22*q) + 22*(r:ℝ)^2 = 0 := by
      rw [← split]
      linear_combination (m:ℝ)^2 * norm
    exact_mod_cast e
  have arith (n j C D : ℤ) (l : 1 ≤ n) (u : n ≤ 5) (p : 0 ≤ j) (s : j < n)
      (e : n^2*C + 2*j*n*D + 22*j^2 = 0) : j = 0 := by
    interval_cases n <;> interval_cases j <;> norm_num at e ⊢ <;> omega
  have hz := arith m r _ _ lo hi (Int.emod_nonneg k (by omega : m ≠ 0))
    (Int.emod_lt_of_pos k (by omega : 0 < m)) eq
  rw [hz,Int.cast_zero] at split
  have pos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact ⟨q,sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_left pos.ne')⟩

private lemma balanced22_low (E B : ℤ) (a : ℝ) (bound : |B| ≤ 5+E)
    (pos : 0 ≤ E) (even : Even E) (half : |a| ≤ 1/2)
    (norm : (E:ℝ) + 2*a*B + 22*a^2 = 0) :
    E = 0 ∨ (E = 2 ∧ B^2 = 49) := by
  have b : |(B:ℝ)| ≤ 5+E := by exact_mod_cast bound
  have low : ¬ 4 ≤ E := by
    intro large
    have he : (4:ℝ) ≤ E := by exact_mod_cast large
    have h1 := mul_le_mul_of_nonneg_left b (abs_nonneg a)
    have h2 : 0 ≤ (1-2*|a|)*((E:ℝ)-4) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 := neg_abs_le (a*(B:ℝ))
    rw [abs_mul] at h3
    nlinarith only [h1,h2,h3,norm,sq_abs a,sq_nonneg (22*|a|-9)]
  obtain ⟨n,hn⟩ := even
  by_cases z : E = 0
  · exact Or.inl z
  have he : E = 2 := by omega
  refine Or.inr ⟨he,?_⟩
  rw [he] at norm bound
  norm_num at norm
  have minB : (44:ℝ) ≤ (B:ℝ)^2 := by
    nlinarith only [norm,sq_nonneg ((B:ℝ)+22*a)]
  have h : (44:ℤ) ≤ B^2 := by exact_mod_cast minB
  obtain ⟨l,u⟩ := abs_le.mp bound
  have ends : B = -7 ∨ B = 7 := by
    by_contra! bad
    have bs : -6 ≤ B ∧ B ≤ 6 := by omega
    nlinarith
  rcases ends with rfl|rfl <;> norm_num

private lemma no_five22 {ι : Type} [Fintype ι] (y : ι → ℝ) (x : ι)
    (products : ∀ i, ∃ k : ℤ, y x * y i = k)
    (squares : ∀ i, ∃ k : ℤ, (y i)^2 = k)
    (total : ∑ i, (y i)^2 = 264) : (y x)^2 ≠ 5 := by
  intro five
  choose z hz using squares
  have div : 5 ∣ ∑ i, z i := by
    apply dvd_sum
    intro i _
    obtain ⟨k,hk⟩ := products i
    have e : (5:ℤ)*z i = k^2 := by
      have h : (5:ℝ)*z i = (k:ℝ)^2 := by
        rw [← hk,mul_pow,five,hz]
      exact_mod_cast h
    have hd : (5:ℤ) ∣ k := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
      (show (5:ℤ) ∣ k^2 from ⟨z i,e.symm⟩)
    obtain ⟨a,rfl⟩ := hd
    exact ⟨a^2, by nlinarith⟩
  simp_rw [hz] at total
  have t : ∑ i, z i = 264 := by exact_mod_cast total
  rw [t] at div
  norm_num at div

theorem balanced22_bounds {ι : Type} [Fintype ι] (s z : ι → ℤ) (d : ℕ)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (mass : ∑ i, z i = (d : ℤ)) (low : d ≤ 5) :
    let E := (∑ i, (z i)^2) - (d : ℤ)
    let B := ∑ i, s i * z i
    |B| ≤ 5+E ∧ 0 ≤ E ∧ Even E := by
  intro E B
  have h (x : ℤ) : |x| ≤ x^2 := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
      rcases h.eq_or_lt with rfl|l
      · norm_num
      · have h1 : 1 ≤ x := by omega
        nlinarith
    · rw [abs_of_neg (lt_of_not_ge h)]
      have h1 : x ≤ -1 := by omega
      nlinarith
  refine ⟨?_,?_,?_⟩
  · have he : |B| ≤ ∑ i, z i ^ 2 := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i _
      rcases sign i with hi|hi <;> simpa [hi] using h (z i)
    unfold E
    omega
  · unfold E
    rw [← mass]
    exact sub_nonneg.mpr (sum_le_sum (fun i _ => (le_abs_self _).trans (h (z i))))
  · unfold E
    rw [← mass, ← sum_sub_distrib, even_iff_two_dvd]
    apply dvd_sum
    intro i _
    rcases Int.even_or_odd (z i) with ⟨k,hk⟩|⟨k,hk⟩
    · exact ⟨2*k^2-k,by rw [hk]; ring⟩
    · exact ⟨2*k^2+k,by rw [hk]; ring⟩

theorem balanced22 {ι : Type} [Fintype ι] (B E : ι → ℤ) (a y : ι → ℝ) (x : ι)
    (nonzero : y x ≠ 0) (bound : |B x| ≤ 5 + E x) (pos : 0 ≤ E x)
    (even : Even (E x)) (half : |a x| ≤ 1/2)
    (defy : ∀ i, y i = B i + 22*a i)
    (norm : ∀ i, (E i : ℝ) + 2*a i*B i + 22*(a i)^2 = 0)
    (pair : ∀ i, ∃ k : ℤ, y x*y i - (B x:ℝ)*B i = 22*k)
    (total : ∑ i, (y i)^2 = 264) :
    E x = 0 ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ i, ∃ n : ℤ,
      (σ:ℝ)*y i - B i = 22*n := by
  have sqs (i) : (y i)^2 = (B i:ℝ)^2 - 22*E i := by
    rw [defy]
    linear_combination 22 * norm i
  have ex : E x = 0 := by
    rcases balanced22_low (E x) (B x) (a x) bound pos even half (norm x) with h|⟨h,hb⟩
    · exact h
    exfalso
    apply no_five22 y x _ _ total
    · have b : (B x:ℝ)^2 = 49 := by exact_mod_cast hb
      rw [sqs,b,h]
      norm_num
    · intro i
      obtain ⟨k,hk⟩ := pair i
      exact ⟨B x*B i+22*k,by push_cast; linarith⟩
    · intro i
      exact ⟨B i^2-22*E i,by push_cast; exact sqs i⟩
  have e : (y x)^2 = (B x:ℝ)^2 := by rw [sqs,ex]; norm_num
  have bn : B x ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at e
    exact nonzero (by nlinarith)
  obtain ⟨σ,hs,hy⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ y x = B x * (σ:ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
    · exact ⟨1,Or.inl rfl, by simpa using he⟩
    · exact ⟨-1,Or.inr rfl,by simpa using he⟩
  refine ⟨ex,σ,hs,?_⟩
  intro i
  let t := ((σ:ℝ)*y i - B i)/22
  have eqt : (σ:ℝ)*y i = (B i:ℝ)+22*t := by unfold t; ring
  have invariant : ((σ:ℝ)*y i)^2 = (B i:ℝ)^2 - 22*E i := by
    rcases hs with h|h <;> rw [h] <;> simpa using sqs i
  rw [eqt] at invariant
  have eq : (E i:ℝ) + 2*t*B i + 22*t^2 = 0 := by nlinarith
  obtain ⟨k,hk⟩ := pair i
  rw [hy,mul_assoc,eqt] at hk
  have htk : (B x:ℝ)*t = k := by linarith
  obtain ⟨r,hr⟩ : ∃ r : ℤ, (|B x|:ℤ) * t = (r:ℝ) := by
    rcases le_total 0 (B x) with h|h
    · exact ⟨k,by rw [abs_of_nonneg h]; exact htk⟩
    · exact ⟨-k,by rw [abs_of_nonpos h]; push_cast; linarith⟩
  have lo : 1 ≤ |B x| := by have := abs_pos.mpr bn; omega
  obtain ⟨q,hq⟩ := small_shift22 _ r _ _ t lo (by omega) hr eq
  exact ⟨q,by rw [eqt,hq]; ring⟩

end Seed135Frame

-- Seed135Reflect21

/- The sign of the first triple determines a common orientation.
   Its inner products constrain every column's pad residue. -/
namespace Seed135Frame

private lemma pad_arith (δ N m k B E : ℤ) (t : ℝ)
    (casesδ : |δ| = 1 ∨ |δ| = 3 ∨ |δ| = 5)
    (hN : N = 21 + δ^2)
    (odd : Odd m) (bound : |m| ≤ |δ| + 2) (good : |δ| = 3 → |m| ≠ 5)
    (frac : (m:ℝ)*t = k) (norm : (E:ℝ)+2*t*B + N*t^2 = 0) :
    ∃ n : ℤ, (δ:ℝ)*t = n := by
  have hd : m ∣ N*k^2 := by
    refine ⟨-(m*E + 2*k*B),?_⟩
    have he : (N:ℝ)*(k:ℝ)^2 = m*(-((m:ℝ)*E + 2*k*B)) := by
      rw [← frac]
      linear_combination (m:ℝ)^2 * norm
    exact_mod_cast he
  obtain ⟨z,hz⟩ := odd
  have mn : m ≠ 0 := by omega
  have dm : |m| ∣ δ*k := by
    have arith (d n b j C : ℤ)
        (casesd : d = 1 ∨ d = 3 ∨ d = 5)
        (hn : n = 21 + d^2)
        (sizes : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7)
        (hb : b ≤ d+2) (hg : d = 3 → b ≠ 5)
        (lo : 0 ≤ j) (hi : j < b)
        (eq : n*j^2 = b*C) : b ∣ d*j := by
      subst n
      rcases casesd with rfl|rfl|rfl <;> rcases sizes with rfl|rfl|rfl|rfl <;>
        interval_cases j <;> norm_num at * <;> omega
    have sizes : |m| = 1 ∨ |m| = 3 ∨ |m| = 5 ∨ |m| = 7 := by
      rcases le_total 0 m with h|h
      · rw [abs_of_nonneg h] at bound good ⊢
        omega
      · rw [abs_of_nonpos h] at bound good ⊢
        omega
    have pos := abs_pos.mpr mn
    have dv : |m| ∣ N*(k%|m|)^2 := by
      obtain ⟨a,ha⟩ := (show |m| ∣ N*k^2 by simpa only [abs_dvd] using hd)
      refine ⟨a-N*(k/|m|)*(k+k%|m|),?_⟩
      have decomp := Int.emod_add_mul_ediv k |m|
      linear_combination ha + N*(k+k%|m|)*decomp
    obtain ⟨a,ha⟩ := dv
    have h := arith |δ| N |m| (k%|m|) a casesδ (by rw [sq_abs]; exact hN)
      sizes bound good (Int.emod_nonneg k pos.ne') (Int.emod_lt_of_pos k pos) ha
    obtain ⟨u,hu⟩ := h
    have du : |m| ∣ |δ| *k := by
      refine ⟨u + |δ| *(k/|m|),?_⟩
      have decomp := Int.emod_add_mul_ediv k |m|
      linear_combination hu - |δ| *decomp
    rcases le_total 0 δ with h|h
    · rwa [abs_of_nonneg h] at du
    · rw [abs_of_nonpos h,neg_mul] at du; simpa using du
  obtain ⟨n,hn⟩ := (show m ∣ δ*k by simpa only [abs_dvd] using dm)
  refine ⟨n, mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast mn) ?_⟩
  have he : (δ:ℝ)*k = (m:ℝ)*n := by exact_mod_cast hn
  rw [← frac] at he
  linarith

theorem reflect21 {ι : Type} (δ N : ℤ) (B E : ι → ℤ) (a y : ι → ℝ) (x : ι)
    (casesδ : |δ| = 1 ∨ |δ| = 3 ∨ |δ| = 5)
    (hN : N = 21 + δ^2)
    (zero : E x = 0) (odd : Odd (B x)) (bound : |B x| ≤ |δ| + 2)
    (good : |δ| = 3 → |B x| ≠ 5)
    (defy : ∀ i, y i = (B i:ℝ) + N*a i)
    (norm : ∀ i, (E i : ℝ)+2*a i*B i + N*(a i)^2 = 0)
    (pair : ∀ i, ∃ k : ℤ, y x*y i - (B x:ℝ)*B i = (N:ℝ)*k) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ i, ∃ n : ℤ,
      (δ:ℝ)*((σ:ℝ)*y i - B i) = (N:ℝ)*n := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by nlinarith)
  have sqs (i) : (y i)^2 = (B i:ℝ)^2 - N*(E i:ℝ) := by
    rw [defy]
    linear_combination (N:ℝ) * norm i
  have e : (y x)^2 = (B x:ℝ)^2 := by rw [sqs,zero]; norm_num
  obtain ⟨σ,hs,hy⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ y x = B x * (σ:ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
    · exact ⟨1,Or.inl rfl, by simpa using he⟩
    · exact ⟨-1,Or.inr rfl,by simpa using he⟩
  refine ⟨σ,hs,?_⟩
  intro i
  let t := ((σ:ℝ)*y i - B i)/N
  have eqt : (σ:ℝ)*y i = (B i:ℝ)+N*t := by
    unfold t
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  have invariant : ((σ:ℝ)*y i)^2 = (B i:ℝ)^2 - N*(E i:ℝ) := by
    rcases hs with h|h <;> rw [h] <;> simpa using sqs i
  rw [eqt] at invariant
  have eq : (E i:ℝ) + 2*t*B i + N*t^2 = 0 := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination invariant
  obtain ⟨k,hk⟩ := pair i
  rw [hy,mul_assoc,eqt] at hk
  have htk : (B x:ℝ)*t = k := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination hk
  obtain ⟨q,hq⟩ := pad_arith δ N _ k _ _ t casesδ hN odd bound good htk eq
  exact ⟨q,by rw [eqt,← hq]; ring⟩

end Seed135Frame

-- Seed135OnePad

namespace Seed135Frame
open Finset

/- Arithmetic for three-point columns at imbalance 1, 3 or 5. The
   quadratic identity alone leaves one irrational case at imbalance 5. -/
private theorem pad_quadratic (δ E B k : ℤ) (a : ℝ)
    (side : δ = 1 ∨ δ = 3 ∨ δ = 5)
    (nonneg : 0 ≤ E) (par : Even E) (odd : Odd B)
    (cost : |B + δ*k| ≤ E + 3 - k^2)
    (aff : k^2-k ≤ E)
    (half : |a| ≤ 1/2)
    (norm : (E:ℝ) + 2*a*B + a^2*(21+(δ:ℝ)^2) = 0) :
    E = 0 ∨ (δ=5 ∧ k=2 ∧ B= -11 ∧ E=2 ∧
       ((B:ℝ)+(21+(δ:ℝ)^2)*a)^2=29) := by
  by_cases zero : E = 0
  · exact Or.inl zero
  obtain ⟨l,hl⟩ := par
  have low : 2 ≤ E := by omega
  have bound : |B| ≤ E + 3 + δ^2/4 := by
    have a₁ := sq_nonneg (2*k-δ)
    have a₂ := sq_nonneg (2*k+δ)
    rw [abs_le] at cost ⊢
    have : -(4*(E+3)+δ^2) ≤ 4*B ∧ 4*B ≤ 4*(E+3)+δ^2 := by
      constructor <;> nlinarith [cost.1,cost.2]
    omega
  have br : |(B:ℝ)| ≤ (E:ℝ)+3+((δ^2/4 : ℤ):ℝ) := by exact_mod_cast bound
  have loss : -(a*(B:ℝ)) ≤ |a| *((E:ℝ)+3+((δ^2/4 : ℤ):ℝ)) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left br (abs_nonneg _)
  have aux := mul_nonneg (show 0 ≤ (E:ℝ)-2 by exact_mod_cast (by omega : 0 ≤ E-2))
    (sub_nonneg.mpr half)
  rcases side with h|h|h
  · subst δ
    norm_num at norm loss
    nlinarith only [aux, norm, loss, sq_nonneg (22*|a| -5), sq_abs a]
  · subst δ
    norm_num at norm loss
    nlinarith only [aux, norm, loss, sq_nonneg (30*|a| -7), sq_abs a]
  subst δ
  norm_num at norm loss
  have val : E = 2 := by
    by_contra bad
    have aux4 := mul_nonneg (show 0 ≤ (E:ℝ)-4 by exact_mod_cast (by omega : 0 ≤ E-4))
      (sub_nonneg.mpr half)
    nlinarith only [aux4, norm, loss, sq_nonneg (46*|a| -13), sq_abs a]
  clear hl
  subst E
  norm_num at norm
  have eq : ((B:ℝ)+46*a)^2 = (B:ℝ)^2 - 92 := by nlinarith
  have large : 92 ≤ B^2 := by
    exact_mod_cast (show (92:ℝ) ≤ (B:ℝ)^2 by nlinarith [sq_nonneg ((B:ℝ)+46*a)])
  have kb : -1 ≤ k ∧ k ≤ 2 := by constructor <;> nlinarith
  have far : B ≤ -10 ∨ 10 ≤ B := by
    by_contra! hh
    have l : -9 ≤ B := by omega
    have r : B ≤ 9 := by omega
    nlinarith
  have kb' : k=2 ∧ B= -11 := by
    obtain ⟨m,hm⟩ := odd
    rw [abs_le] at cost
    obtain ⟨kl,ku⟩ := kb
    interval_cases k <;> norm_num at cost <;> omega
  right
  refine ⟨rfl,kb'.1,kb'.2,rfl,?_⟩
  rw [kb'.2] at eq ⊢
  norm_num at eq ⊢
  exact eq

set_option maxHeartbeats 900000 in
theorem one_pad_triple {ι : Type} [Fintype ι] (p : ι) (t z : ι → ℤ) (δ : ℤ) (a : ℝ)
    (card : Fintype.card ι = 22) (pad : t p = -δ)
    (side : δ = 1 ∨ δ = 3 ∨ δ = 5)
    (sign : ∀ j, j ≠ p → t j = 1 ∨ t j = -1)
    (bal : ∑ j, t j = 0) (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * t i) = 3)
    (norm : ∑ i, ((z i : ℝ) + a * t i)^2 = 3) :
    let B := ∑ i, t i*z i
    let y := ∑ i, (t i : ℝ)*((z i : ℝ) + a * t i)
    ((∀ i, z i = 0 ∨ z i = 1) ∧ Odd B ∧ |B| ≤ δ+2 ∧
      (a = 0 ∨ (21+(δ:ℝ)^2)*a = -2*(B:ℝ))) ∨
      (δ = 5 ∧ z p = 2 ∧ B = -11 ∧ ∑ i, z i^2 = 5 ∧ y^2 = 29) := by
  classical
  intro B y
  let E := (∑ i, z i^2) - 3
  have sz : ∑ i, z i = 3 := by
    rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum, bal] at mass
    simp only [Int.cast_zero, mul_zero, add_zero] at mass
    exact_mod_cast mass
  have st : ∑ i, (t i : ℝ)^2 = 21+(δ:ℝ)^2 := by
    have sq (i : ι) : (t i : ℝ)^2 = 1 + (if i = p then (δ:ℝ)^2-1 else 0) := by
      by_cases h : i = p
      · subst i; norm_num [pad]
      · rcases sign i h with he|he <;> norm_num [he,h]
    simp_rw [sq, sum_add_distrib]
    simp [card]
    ring
  have expand (i : ι) :
      ((z i : ℝ) + a * t i)^2 = ((z i ^ 2 : ℤ) : ℝ) +
        2*a*((t i * z i : ℤ) : ℝ) + a^2 * (t i : ℝ)^2 := by
    push_cast
    ring
  simp_rw [expand] at norm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, st,
      ← Int.cast_sum, ← Int.cast_sum] at norm
  have eq : (E:ℝ)+2*a*B+a^2*(21+(δ:ℝ)^2)=0 := by
    unfold E B
    rw [Int.cast_sub]
    norm_num
    push_cast at norm
    linarith
  have each (i : ι) : 0 ≤ z i^2-z i := by
    rcases le_or_gt (z i) 0 with h|h
    · nlinarith
    · have : 1 ≤ z i := by omega
      nlinarith
  have es : E = ∑ i, (z i^2-z i) := by rw [sum_sub_distrib,sz]
  have aff (i : ι) : z i^2-z i ≤ E := by
    rw [es]
    exact single_le_sum (f := fun j => z j^2-z j) (fun j _ => each j) (mem_univ i)
  have par : Even E := by
    rw [even_iff_two_dvd, es]
    apply dvd_sum
    intro i _
    rw [sq, ← mul_sub_one]
    rcases Int.even_or_odd (z i) with ⟨k,h⟩|⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  have odd : Odd B := by
    have hd : 2 ∣ B - ∑ i, z i := by
      unfold B
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro i _
      rw [← sub_one_mul]
      apply dvd_mul_of_dvd_left
      by_cases h : i = p
      · rw [h,pad]; omega
      · rcases sign i h with e|e <;> rw [e] <;> norm_num
    rw [sz] at hd
    obtain ⟨k,hk⟩ := hd
    exact ⟨k+1,by omega⟩
  have cost : |B + δ*z p| ≤ E + 3 - z p^2 := by
    let U := univ.erase p
    have hb : (∑ i ∈ U, t i*z i) = B + δ*z p := by
      have h := sum_erase_add (s:=univ) (fun i => t i*z i) (mem_univ p)
      rw [pad] at h
      unfold U B
      linarith
    have hq : (∑ i ∈ U, z i^2) = E + 3 - z p^2 := by
      unfold U E
      linarith [sum_erase_add (s:=univ) (fun i => z i^2) (mem_univ p)]
    rw [← hb, ← hq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    have ne := (mem_erase.mp hj).1
    have c : 0 ≤ z j^2 + z j := by
      by_cases h : z j ≥ 0
      · nlinarith
      · have : z j ≤ -1 := by omega
        nlinarith
    rw [abs_le]
    rcases sign j ne with s|s <;> rw [s] <;> constructor <;> linarith [each j]
  rcases pad_quadratic δ E B (z p) a side ((each p).trans (aff p)) par odd cost (aff p) half eq with h|h
  · have bin (i) : z i = 0 ∨ z i = 1 := by
      have zero : z i*(z i-1) = 0 := by nlinarith [aff i, each i]
      rcases mul_eq_zero.mp zero with h|h <;> omega
    have small : |B| ≤ δ+2 := by
      rw [h,abs_le] at cost
      rw [abs_le]
      rcases bin p with hp|hp <;> rw [hp] at cost <;> norm_num at cost <;> omega
    have hz : a*(2*(B:ℝ)+(21+(δ:ℝ)^2)*a) = 0 := by
      rw [h, Int.cast_zero] at eq
      linarith
    left
    refine ⟨bin,odd,small,?_⟩
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · obtain ⟨hδ,hp,hb,he,hy⟩ := h
    right
    refine ⟨hδ,hp,hb,by unfold E at he; omega,?_⟩
    have hy' : y = (B:ℝ)+(21+(δ:ℝ)^2)*a := by
      have texp (j : ι) : (t j : ℝ)*((z j : ℝ) + a * t j) =
          ((t j*z j : ℤ):ℝ)+(t j : ℝ)^2*a := by push_cast; ring
      unfold y B
      simp_rw [texp]
      rw [sum_add_distrib,← sum_mul, st, ← Int.cast_sum]
    rw [hy']
    exact hy


/- If all pair products are integers, y_i²=29 would force every
   squared entry, hence also the total, to be divisible by 29. -/
theorem one_pad_no29 {α : Type} [Fintype α] (y : α → ℝ)
    (pair : ∀ i j, ∃ n : ℤ, y i * y j = n)
    (total : ∑ i, (y i)^2 = 552) (i : α) : (y i)^2 ≠ 29 := by
  intro hi
  choose n hn using pair
  have div (j : α) : 29 ∣ n j j := by
    have e : (n i j)^2 = 29 * n j j := by
      have t : ((n i j : ℤ):ℝ)^2 = 29 * ((n j j : ℤ):ℝ) := by
        rw [← hn, ← hn, mul_pow, hi, sq]
      exact_mod_cast t
    have prime : Prime (29:ℤ) := by norm_num
    have h : 29 ∣ n i j := prime.dvd_of_dvd_pow (show 29 ∣ (n i j)^2 from ⟨_,e⟩)
    obtain ⟨m,hm⟩ := h
    refine ⟨m^2, ?_⟩
    rw [hm] at e
    linarith
  have e : ∑ j, n j j = 552 := by
    simp_rw [sq, hn] at total
    exact_mod_cast total
  have h : 29 ∣ ∑ j, n j j := dvd_sum (fun j _ => div j)
  rw [e] at h
  norm_num at h

end Seed135Frame

-- Seed135Good

namespace Seed135Frame
open Finset

/- For imbalance three each bad triple spends exactly 25 of the
   available 360 squared projection. Fifteen triples suffice, without
   any overlap or common orientation assumption. -/
theorem good_three {α : Type} [Fintype α] (D : Finset α) (y : α → ℝ)
    (many : 15 ≤ D.card) (total : ∑ i, (y i)^2 = 360) :
    ∃ x ∈ D, (y x)^2 < 25 := by
  by_contra! bad
  have h : (D.card : ℝ)*25 ≤ ∑ i, (y i)^2 := by
    calc
      _ = ∑ _i ∈ D, (25 : ℝ) := by simp
      _ ≤ ∑ i ∈ D, (y i)^2 := sum_le_sum (fun i hi => bad i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _ => sq_nonneg _)
  have : (15:ℝ) ≤ D.card := by exact_mod_cast many
  linarith

theorem one_pad_good {α : Type} [Fintype α]
    (δ : ℤ) (D : Finset α) (y : α → ℝ) (B E : α → ℤ)
    (side : δ = 1 ∨ δ = 3 ∨ δ = 5)
    (someD : D.Nonempty) (many : δ = 3 → 15 ≤ D.card)
    (total : ∑ x, (y x)^2 = 12*(21+(δ:ℝ)^2))
    (pair : ∀ i j, ∃ n : ℤ, y i * y j = n)
    (disc : ∀ x ∈ D, (y x)^2 = (B x : ℝ)^2 - (21+(δ:ℝ)^2)*(E x : ℝ))
    (cases : ∀ x ∈ D, ((Odd (B x) ∧ |B x| ≤ δ+2 ∧ E x = 0) ∨ (δ = 5 ∧ y x ^ 2 = 29))) :
    ∃ x ∈ D, Odd (B x) ∧ |B x| ≤ δ+2 ∧ E x = 0 ∧ (δ = 3 → |B x| ≤ 3) := by
  obtain ⟨x,hx,small⟩ : ∃ x ∈ D, (δ = 3 → (y x)^2 < 25) := by
    rcases side with h|h|h
    · obtain ⟨x,hx⟩ := someD
      exact ⟨x,hx,fun h' => by omega⟩
    · obtain ⟨x,hx,low⟩ := good_three D y (many h) (by rw [h] at total; norm_num at total; exact total)
      exact ⟨x,hx,fun _ => low⟩
    · obtain ⟨x,hx⟩ := someD
      exact ⟨x,hx,fun h' => by omega⟩
  rcases cases x hx with ⟨odd,upper,zero⟩|⟨five,bad⟩
  · refine ⟨x,hx,odd,upper,zero,?_⟩
    intro h
    have e := disc x hx
    rw [zero,Int.cast_zero,mul_zero,sub_zero] at e
    have low : (B x)^2 < 25 := by
      exact_mod_cast (show (B x : ℝ)^2 < 25 by rw [← e]; exact small h)
    obtain ⟨k,hk⟩ := odd
    have l : -5 < B x := by nlinarith
    have r : B x < 5 := by nlinarith
    rw [abs_le]
    omega
  · rw [five] at total
    norm_num at total
    exact (one_pad_no29 y pair total x bad).elim

end Seed135Frame

-- Seed135Select

namespace Seed135Frame
open Finset

/-- Transfer the one-pad triple classification to the observed moments. -/
private theorem select21_pos {ι : Type} [Fintype ι]
    (p : ι) (t z : ι → ℤ) (δ : ℤ) (a : ℝ) (B E : ℤ)
    (card : Fintype.card ι = 22) (pad : t p = -δ)
    (side : δ = 1 ∨ δ = 3 ∨ δ = 5)
    (sign : ∀ j, j ≠ p → t j = 1 ∨ t j = -1)
    (bal : ∑ j,t j = 0) (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * t i) = 3)
    (norm : ∑ i, ((z i : ℝ) + a * t i)^2 = 3)
    (defB : B = ∑ i, t i*z i) (defE : E = (∑ i,z i ^2)-3) :
    (Odd B ∧ |B| ≤ δ+2 ∧ E = 0) ∨ (δ = 5 ∧ B^2 = 121 ∧ E = 2) := by
  rcases one_pad_triple p t z δ a card pad side sign bal half mass norm with
    ⟨bin,odd,small,_⟩|⟨five,_,neg,eq,_⟩
  · have sz : ∑ i, z i = 3 := by
      rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum, bal] at mass
      simp only [Int.cast_zero,mul_zero,add_zero] at mass
      exact_mod_cast mass
    have sq : ∑ i, (z i)^2 = ∑ i, z i := by
      apply sum_congr rfl
      intro i _
      rcases bin i with h|h <;> simp [h]
    rw [defB,defE,sq,sz,sub_self]
    exact Or.inl ⟨odd,small,rfl⟩
  · right
    rw [defB,defE,neg,eq]
    exact ⟨five,by norm_num,by norm_num⟩

/- Select a triple independently of the orientation of the bipartition.
    A simultaneous sign change of t and a preserves the actual column,
    and the exceptional case needs only the square of the signed pairing. -/
set_option maxHeartbeats 800000 in
theorem select21 {ι : Type} [Fintype ι]
    (p : ι) (t : ι → ℤ) (δ : ℤ) (D : Finset (Fin 157))
    (z : Fin 157 → ι → ℤ) (a y : Fin 157 → ℝ) (B E : Fin 157 → ℤ)
    (card : Fintype.card ι = 22) (pad : t p = -δ)
    (side : |δ| = 1 ∨ |δ| = 3 ∨ |δ| = 5)
    (sign : ∀ j, j ≠ p → t j = 1 ∨ t j = -1)
    (bal : ∑ j,t j=0) (someD : D.Nonempty) (many : |δ|=3 → 15 ≤ D.card)
    (total : ∑ x, (y x)^2 = 12*(21+(δ:ℝ)^2))
    (pair : ∀ i j, ∃ n : ℤ, y i * y j = n)
    (half : ∀ x, |a x| ≤ 1/2)
    (mass : ∀ x ∈ D, ∑ i, ((z x i : ℝ) + a x * t i) = 3)
    (norm : ∀ x ∈ D, ∑ i, ((z x i : ℝ) + a x * t i)^2 = 3)
    (defB : ∀ x, B x = ∑ i,t i*z x i)
    (defE : ∀ x ∈ D, E x = (∑ i,z x i ^2)-3)
    (_defy : ∀ x,y x = (B x:ℝ)+(21+(δ:ℝ)^2)*a x)
    (disc : ∀ x ∈ D, (y x)^2 = (B x : ℝ)^2 - (21+(δ:ℝ)^2)*(E x : ℝ)) :
    ∃ x ∈ D, Odd (B x) ∧ |B x| ≤ |δ|+2 ∧ E x = 0 ∧ (|δ| = 3 → |B x| ≠ 5) := by
  have cases (x) (hx : x ∈ D) :
      (Odd (B x) ∧ |B x| ≤ |δ|+2 ∧ E x = 0) ∨ (|δ| = 5 ∧ (B x)^2 = 121 ∧ E x = 2) := by
    by_cases nonneg : 0 ≤ δ
    · rw [abs_of_nonneg nonneg] at side ⊢
      exact select21_pos p t (z x) δ (a x) (B x) (E x) card pad side sign bal (half x)
        (mass x hx) (norm x hx) (defB x) (defE x hx)
    rw [abs_of_neg (lt_of_not_ge nonneg)] at side ⊢
    have signs (j) (hj : j ≠ p) : -t j = 1 ∨ -t j = -1 := by
      rcases sign j hj with h|h <;> norm_num [h]
    have flipped := select21_pos p (fun j => -t j) (z x) (-δ) (-a x) (-(B x)) (E x)
      card (by simp [pad]) side signs (by rw [sum_neg_distrib,bal,neg_zero])
      (by rw [abs_neg]; exact half x) (by simpa using mass x hx)
      (by simpa using norm x hx) (by simp [defB,sum_neg_distrib]) (defE x hx)
    simpa only [neg_sq,abs_neg,odd_neg] using flipped
  have sq : ((|δ|:ℤ):ℝ)^2 = (δ:ℝ)^2 := by rw [Int.cast_abs,sq_abs]
  have observed (x) (hx : x ∈ D) :
      (Odd (B x) ∧ |B x| ≤ |δ|+2 ∧ E x = 0) ∨ (|δ| = 5 ∧ (y x)^2 = 29) := by
    rcases cases x hx with h|⟨five,b,e⟩
    · exact Or.inl h
    have t : (δ:ℝ)^2 = 25 := by rw [← sq,five]; norm_num
    have u : (B x:ℝ)^2 = 121 := by exact_mod_cast b
    right
    refine ⟨five, ?_⟩
    rw [disc x hx, u, e, t]
    norm_num
  obtain ⟨x,hx,odd,b,e,small⟩ := one_pad_good |δ| D y B E side someD many
    (by rw [sq]; exact total) pair (by rw [sq]; exact disc) observed
  exact ⟨x,hx,odd,b,e,fun h => ne_of_lt ((small h).trans_lt (by norm_num))⟩

end Seed135Frame

-- Seed135Signed

namespace Seed135Frame
open Finset

/- A common integral shift direction with zero sum gives the same
   projection identities in the balanced 22-axis and one-pad cases. -/
theorem signed_data {ι : Type} [Fintype ι] (s : ι → ℤ) (N : ℤ)
    (d : Fin 157 → ℕ) (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ)
    (Y : Fin 157 → ι → ℝ) (sz : ∑ j, s j = 0) (ss : ∑ j, (s j)^2 = N)
    (shift : ∀ x j, Y x j = (z x j:ℝ)+a x*s j)
    (mass : ∀ x, ∑ j, Y x j = (d x:ℝ))
    (norm : ∀ x, ∑ j, (Y x j)^2 = (d x:ℝ))
    (pair : ∀ x y, ∃ k : ℤ, ∑ j, Y x j*Y y j = (k:ℝ)) :
    let B := fun x => ∑ j, s j*z x j
    let E := fun x => (∑ j, (z x j)^2)-(d x:ℤ)
    let y := fun x => ∑ j, (s j:ℝ)*Y x j
    (∀ x, ∑ j, z x j = (d x:ℤ)) ∧
    (∀ x, y x = (B x:ℝ)+N*a x) ∧
    (∀ x, (E x:ℝ)+2*a x*B x+N*(a x)^2=0) ∧
    (∀ x i, ∃ k:ℤ, y x*y i-(B x:ℝ)*B i=(N:ℝ)*k) := by
  intro B E y
  have expansion (x i : Fin 157) :
      ∑ j, Y x j*Y i j =
        ((∑ j, z x j*z i j : ℤ):ℝ) +
        a x*B i + a i*B x + (a x*a i)*N := by
    have term (j : ι) : Y x j*Y i j =
        ((z x j*z i j:ℤ):ℝ) + a x*((s j*z i j:ℤ):ℝ) +
        a i*((s j*z x j:ℤ):ℝ) + (a x*a i)*(((s j)^2:ℤ):ℝ) := by
      rw [shift,shift]
      push_cast
      ring
    simp_rw [term,sum_add_distrib,← mul_sum,← Int.cast_sum,ss]
    rfl
  have proj (x : Fin 157) : y x = (B x:ℝ)+N*a x := by
    have term (j : ι) : (s j:ℝ)*Y x j =
        ((s j*z x j:ℤ):ℝ) + a x*(((s j)^2:ℤ):ℝ) := by
      rw [shift]
      push_cast
      ring
    unfold y B
    simp_rw [term,sum_add_distrib,← mul_sum,← Int.cast_sum,ss,mul_comm (a x)]
  refine ⟨?_,proj,?_,?_⟩
  · intro x
    have h := mass x
    simp_rw [shift,sum_add_distrib,← mul_sum,← Int.cast_sum,sz] at h
    rw [Int.cast_zero,mul_zero,add_zero] at h
    exact_mod_cast h
  · intro x
    have hx := expansion x x
    simp_rw [← sq] at hx
    rw [norm] at hx
    unfold E
    rw [Int.cast_sub, Int.cast_natCast]
    linarith
  · intro x i
    obtain ⟨k,hk⟩ := pair x i
    refine ⟨k - ∑ j, z x j*z i j,?_⟩
    rw [proj,proj,Int.cast_sub,← hk,expansion]
    ring

end Seed135Frame

-- Seed135AxisCert

namespace Seed135Frame
open Finset

/- The identity or the reflection normal to s carries the selected axis
   to a direction with the required integer products. -/
theorem reflect_axis {ι : Type} [Fintype ι] (p : ι) (s : ι → ℤ) (N : ℤ)
    (Y : Fin 157 → ι → ℝ) (z : Fin 157 → ι → ℤ) (a y : Fin 157 → ℝ)
    (B : Fin 157 → ℤ) (sz : ∑ j, s j = 0) (ss : ∑ j, (s j)^2 = N)
    (pos : 0 < N) (shift : ∀ x j, Y x j = (z x j:ℝ)+a x*s j)
    (defy : ∀ x, y x = (B x:ℝ)+N*a x)
    (dot : ∀ x, y x = ∑ j, (s j:ℝ)*Y x j)
    (σ : ℤ) (pm : σ=1 ∨ σ= -1)
    (ints : ∀ x, ∃ k:ℤ, (s p:ℝ)*((σ:ℝ)*y x - B x) = (N:ℝ)*k) :
    ∃ g : ι → ℝ, (∑ j, (g j)^2)=1 ∧ (∑ j, g j)=1 ∧
      ∀ x, ∃ k:ℤ, ∑ j, g j*Y x j = (k:ℝ) := by
  classical
  let c := ((σ:ℝ)-1)*s p/N
  let e := fun j : ι => if j=p then (1:ℝ) else 0
  have ne : (N:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have h1 : ∑ j, e j = 1 := by simp [e]
  have h2 : ∑ j, (e j)^2 = 1 := by simp [e,ite_pow]
  have he (w : ι → ℝ) : ∑ j, e j*w j = w p := by simp [e,ite_mul]
  have hs : ∑ j, (s j:ℝ)^2 = (N:ℝ) := by exact_mod_cast ss
  have hz : ∑ j, (s j:ℝ) = 0 := by exact_mod_cast sz
  refine ⟨fun j => e j + c*s j, ?_, ?_, ?_⟩
  · have term (j) : (e j + c*s j)^2 =
        (e j)^2 + 2*c*(e j*s j) + c^2*(s j:ℝ)^2 := by ring
    simp_rw [term,sum_add_distrib,← mul_sum,h2,he (fun j => (s j:ℝ)),hs]
    unfold c
    rcases pm with h|h <;> rw [h] <;> push_cast <;> field_simp <;> ring
  · rw [sum_add_distrib,← mul_sum,h1,hz,mul_zero,add_zero]
  · intro x
    obtain ⟨k,hk⟩ := ints x
    refine ⟨z x p+k,?_⟩
    simp_rw [add_mul, mul_assoc c, sum_add_distrib, he (Y x), ← mul_sum, ← dot x]
    rw [shift,Int.cast_add]
    unfold c
    field_simp
    linear_combination hk - (s p:ℝ)*(defy x)

end Seed135Frame

-- Seed135Orient

namespace Seed135Frame
open Finset

/- A single orientation is required for the whole configuration. The
   coefficient multiplying the distinguished coordinate is s p, so the
   same reflection works with or without a padded axis. -/
set_option maxHeartbeats 1500000 in
theorem orient_axis {ι : Type} [Fintype ι] (p : ι) (s : ι → ℤ) (N : ℤ)
    (d : Fin 157 → ℕ) (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ)
    (Y : Fin 157 → ι → ℝ) (sz : ∑ j, s j = 0) (ss : ∑ j, (s j)^2 = N)
    (shift : ∀ x j, Y x j = (z x j:ℝ)+a x*s j)
    (mass : ∀ x, ∑ j, Y x j = (d x:ℝ))
    (norm : ∀ x, ∑ j, (Y x j)^2 = (d x:ℝ))
    (pair : ∀ x y, ∃ k : ℤ, ∑ j, Y x j*Y y j = (k:ℝ))
    (half : ∀ x, |a x| ≤ 1/2) (card : Fintype.card ι = 22)
    (side : ∀ j, j ≠ p → s j = 1 ∨ s j = -1)
    (total : ∑ x,(∑ j,(s j:ℝ)*Y x j)^2 = 12*(N:ℝ))
    (cases :
      (N = 22 ∧ (s p = 1 ∨ s p = -1) ∧
        ∃ x, (∑ j,(s j:ℝ)*Y x j) ≠ 0 ∧ d x ≤ 5) ∨
      (∃ δ : ℤ, s p = -δ ∧ (|δ|=1 ∨ |δ|=3 ∨ |δ|=5) ∧ N=21+δ^2 ∧
        14 ≤ (univ.filter (fun x => d x = 3)).card ∧
        (|δ|=3 → 23 ≤ (univ.filter (fun x => d x = 3)).card))) :
    ∃ g : ι → ℝ, (∑ j,(g j)^2)=1 ∧ (∑ j,g j)=1 ∧
      ∀ x, ∃ k:ℤ, ∑ j,g j*Y x j = (k:ℝ) := by
  classical
  let B := fun x => ∑ j, s j*z x j
  let E := fun x => (∑ j, (z x j)^2)-(d x:ℤ)
  let y := fun x => ∑ j, (s j:ℝ)*Y x j
  obtain ⟨mz,dy,eq,prod⟩ := signed_data s N d z a Y sz ss shift mass norm pair
  change ∀ x, y x = (B x:ℝ)+N*a x at dy
  change ∀ x, (E x:ℝ)+2*a x*B x+N*(a x)^2=0 at eq
  change ∀ x i, ∃ k:ℤ,y x*y i-(B x:ℝ)*B i=(N:ℝ)*k at prod
  change ∑ x,(y x)^2 = 12*(N:ℝ) at total
  rcases cases with ⟨rfl,hp,x,hx,low⟩|⟨δ,pad,opts,rfl,num,many⟩
  · have sign (j) : s j = 1 ∨ s j = -1 := by
      by_cases h : j = p
      · exact h.symm ▸ hp
      exact side j h
    obtain ⟨bnd,pos,even⟩ := balanced22_bounds s (z x) (d x) sign (mz x) low
    norm_num at dy eq prod total
    obtain ⟨_,σ,pm,ints⟩ := balanced22 B E a y x hx bnd pos even (half x) dy eq (prod x) total
    apply reflect_axis p s 22 Y z a y B sz ss (by norm_num) shift (by simpa using dy) (fun _ => rfl) σ pm
    intro i
    obtain ⟨k,hk⟩ := ints i
    exact ⟨s p*k,by rw [hk]; push_cast; ring⟩
  · let D := univ.filter (fun x => d x = 3)
    have inside (x) (hx : x ∈ D) : d x = 3 := (mem_filter.mp hx).2
    have yi (i j) : ∃ n : ℤ, y i*y j=n := by
      obtain ⟨k,hk⟩ := prod i j
      exact ⟨(21+δ^2)*k+B i*B j,by push_cast at hk ⊢; linarith⟩
    have disc (x) (_ : x ∈ D) :
        (y x)^2=(B x:ℝ)^2-(21+(δ:ℝ)^2)*(E x:ℝ) := by
      rw [dy]
      push_cast at eq ⊢
      linear_combination (21+(δ:ℝ)^2)*eq x
    have cardD : D.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) num)
    obtain ⟨x,_,odd,bound,zero,good⟩ := select21 p s δ D z a y B E card pad opts side sz cardD
      (fun h => le_trans (by decide) (many h)) (by push_cast at total; exact total) yi half
      (fun i hi => by simpa only [shift,inside i hi,Nat.cast_ofNat] using mass i)
      (fun i hi => by simpa only [shift,inside i hi,Nat.cast_ofNat] using norm i)
      (fun _ => rfl) (fun i hi => by simp [E,inside i hi]) (by push_cast at dy; exact dy) disc
    obtain ⟨σ,pm,ints⟩ := reflect21 δ (21+δ^2) B E a y x opts rfl zero odd bound good dy eq (prod x)
    apply reflect_axis p s (21+δ^2) Y z a y B sz ss (by positivity) shift dy (fun _ => rfl) σ pm
    intro i
    obtain ⟨k,hk⟩ := ints i
    exact ⟨-k,by rw [pad,Int.cast_neg,neg_mul,hk,Int.cast_neg,mul_neg]⟩

end Seed135Frame

-- Seed135Low

namespace Seed135Frame
open Finset

/- A nonzero signed projection has nonempty support and no old block
   meets this support once. Apply the incidence support bound. -/
theorem low22
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (y : Fin 157 → ℝ) (lines : ∀ b ∈ S, ∑ x ∈ b, y x = 0)
    (total : ∑ x, (y x)^2 = 264) :
    ∃ x, y x ≠ 0 ∧ 13 - (S.filter (x ∈ ·)).card ≤ 5 := by
  classical
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let F := univ.filter (fun x => y x ≠ 0)
  have hf (x) : x ∈ F ↔ y x ≠ 0 := by simp [F]
  have nonempty : F.Nonempty := by
    by_contra empty
    have zero (x) : y x = 0 := by
      by_contra ne
      exact empty ⟨x,(hf x).mpr ne⟩
    simp [zero] at total
  have support (b) (hb : b ∈ S) : (b ∩ F).card ≠ 1 := by
    intro single
    obtain ⟨x,hx,uniq⟩ := card_eq_one_iff_existsUnique.mp single
    obtain ⟨hxb,hxF⟩ := mem_inter.mp hx
    have others : ∀ z ∈ b.erase x, y z = 0 := by
      intro z hz
      obtain ⟨ne,hzb⟩ := mem_erase.mp hz
      by_contra nonzero
      exact ne (uniq z (mem_inter.mpr ⟨hzb,(hf z).mpr nonzero⟩))
    have eq := lines b hb
    rw [← add_sum_erase _ _ hxb, sum_eq_zero others, add_zero] at eq
    exact (hf x).mp hxF eq
  have deg (x) (_ : x ∈ F) : d x + (S.filter (x ∈ ·)).card = 13 :=
    Nat.sub_add_cancel (deg_le_13 S hs hm x)
  have total : ∑ x, d x * (d x - 2) = 176 := by
    have h : (∑ x, ((d x * (d x - 2) : ℕ) : ℤ)) = 176 := by
      rw [← sum_delta_excess_eq S hc hs hm]
      apply sum_congr rfl
      intro x _
      change ((d x * (d x - 2) : ℕ) : ℤ) = (d x : ℤ) * ((d x : ℤ)-2)
      by_cases h0 : d x = 0
      · simp [h0]
      have hx := hn x
      have h2 : 2 ≤ d x := by unfold d at *; omega
      rw [Nat.cast_mul,Nat.cast_sub h2]
      norm_num
    exact_mod_cast h
  have budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176 :=
    le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
  obtain ⟨x,hx,small⟩ := Seed135.small_deficit S F d nonempty hm deg
    (fun y _ => delta_le_10 S hc hs hm hn y) budget support
  exact ⟨x,(hf x).mp hx,small⟩

end Seed135Frame

-- Seed135Many
namespace Seed135Frame
open Finset Seed135Profiles

/- Specialized incidence profile and residual estimates for one pad.
   The two thresholds use the same kernel certificate as Seed135Counts. -/
set_option maxHeartbeats 2000000 in
private theorem profile21
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    let X := univ.filter (fun x => 3 ≤ d x)
    let q := ∑ x ∈ X, d x
    let n := X.card
    let D := det n q
    let T := den n q
    (∑ x ∈ X, d x ^ 2) = 176 + 2*q ∧ q*q ≤ n*(176+2*q) ∧
      0 < T ∧ (22*T ≤ 21*(12*D) → 14 ≤ freq d 3) ∧
      (30*T ≤ 21*(12*D) → 23 ≤ freq d 3) := by
  intro d X q n D T
  have rangeD (x) : d x ≤ 10 ∧ d x ≠ 1 := by
    refine ⟨delta_le_10 S hc hs hm hn x, ?_⟩
    have := hn x
    unfold d
    omega
  let a := freq d
  have total : 2*a 2 + mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) = 286 := by
    have h : ∑ x, d x = 286 := sum_delta_eq S hc hs hm
    have t := by_value d rangeD (fun i => i) rfl
    unfold mass a
    omega
  have eqn : n = count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then 1 else 0) rfl
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at t
    norm_num [count,n,X,a] at t ⊢
    exact t
  have eqq : q = mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i else 0) rfl
    rw [← sum_filter] at t
    norm_num [mass,q,X,a] at t ⊢
    exact t
  have cost : 3*a 3 + 8*a 4 + 15*a 5 + 24*a 6 + 35*a 7 + 48*a 8 + 63*a 9 + 80*a 10 = 176 := by
    have h : ∑ x, d x ^ 2 = 748 := sum_delta_sq_eq S hc hs hm
    have t := by_value d rangeD (fun i => i^2) rfl
    change ∑ x, d x ^ 2 = _ at t
    norm_num at t
    unfold mass at total
    unfold a at total ⊢
    omega
  have ss : (∑ x ∈ X, d x ^ 2) = 176 + 2*q := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i^2 else 0) rfl
    rw [← sum_filter] at t
    rw [eqq]
    norm_num [X,mass,a] at cost t ⊢
    omega
  have ge (k : ℕ) (hk : a k ≠ 0) : q + 6*(12*k) ≤ 286+2*(k*(34-k)) := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hk : 0 < (univ.filter (fun x => d x = k)).card)
    have h := high_mass S hc hs hm hn x
    change (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) at h
    have he (y) : (if d y ≤ 2 then 0 else d y) = if 3 ≤ d y then d y else 0 := by split <;> split <;> omega
    simp_rw [he] at h
    rw [← sum_filter, (mem_filter.mp hx).2] at h
    exact h
  have h := bounds cost total
  rw [← eqq] at total
  have r := h (fun p => by have := ge 7 p; norm_num at this; omega)
    (fun p => by have := ge 8 p; norm_num at this; omega)
    (fun p => by have := ge 9 p; norm_num at this; omega)
    (fun p => by have := ge 10 p; norm_num at this; omega)
  unfold T D
  rw [eqn,eqq]
  exact ⟨by rw [← eqq]; exact ss, r.1,r.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1⟩

theorem many21
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0)
    (δ : ℤ) (casesδ : |δ| = 1 ∨ |δ| = 3 ∨ |δ| = 5)
    (hh : inner ℝ w w = 1 + (δ:ℝ)^2/21) :
    14 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3 ∧
    (|δ| = 3 → 23 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3) := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let X := univ.filter (fun x => 3 ≤ d x)
  let z := fun x => inner ℝ w (u x)
  let h := inner ℝ w w
  have zero (x) (hx : x ∉ X) : z x = 0 := by
    have low : d x < 3 := by simpa [X] using hx
    by_cases he : d x = 0
    · have hu : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from he]
        norm_num
      unfold z
      rw [inner_self_eq_zero.mp hu, inner_zero_right]
    · apply orth
      have := hno12 x
      unfold d at *
      omega
  have sz : ∑ x ∈ X, z x = 13*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => zero x hx)]
    unfold z h
    rw [← inner_sum,total,inner_smul_right,proj]
  have sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by rw [zero x hx,mul_zero])]
    have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d z h
    linarith
  have szz : ∑ x ∈ X, z x ^ 2 = 12*h+h^2 := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by simp [zero x hx])]
    unfold z h
    simp_rw [sq]
    rw [htight w hw w hw, proj]
  obtain ⟨ss,hd,hp,ratio,high⟩ := profile21 S hcard hsize hmeet hno12
  let T := den X.card (∑ x ∈ X, d x)
  let D := det X.card (∑ x ∈ X, d x)
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from hp)
  have bound : h*(T : ℝ) ≤ 12*(D : ℝ) :=
    projection X d z h (real_inner_self_nonneg) ss sz sdz szz hp hd
  have hd2 : 1 ≤ (δ:ℝ)^2 := by
    rw [← sq_abs, ← Int.cast_abs]
    rcases casesδ with e|e|e <;> rw [e] <;> norm_num
  have step (k : ℕ) (l : (k:ℝ) ≤ 21*h) : k*T ≤ 21*(12*D) := by
    have e : (k:ℝ)*T ≤ 21*(12*(D:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right l hT.le,bound]
    exact_mod_cast e
  change h = _ at hh
  constructor
  · apply ratio
    apply step
    push_cast
    linarith
  · intro three
    apply high
    apply step
    have h9 : (δ:ℝ)^2 = 9 := by
      rw [← sq_abs, ← Int.cast_abs, three]
      norm_num
    push_cast
    linarith

end Seed135Frame

-- Seed135PadCount

namespace Seed135Frame
open Finset
private theorem pad_count_dot_real {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

set_option maxHeartbeats 1200000 in
theorem pad_count
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (_hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (tight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (size : m0 = 21) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (dim : Module.finrank ℝ V = 22)
    (A B : Finset (Fin m0)) (cover : A ∪ B = univ) (disj : Disjoint A B)
    (cross : ∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A))
    (δ : ℤ) (delta : δ = (A.card:ℤ)-B.card)
    (casesδ : |δ| = 1 ∨ |δ| = 3 ∨ |δ| = 5) :
    14 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3 ∧
    (|δ| = 3 → 23 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3) := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let U : Fin 157 → V := fun x => ⟨u x,huV x⟩
  let v' : V := ⟨v0,hv⟩
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v0 (u r.val) = 2
    rw [hv0_u, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim (show m0 ≤ 22 by omega) v'
    (fun r : {r // r ∈ R} => U r.val) a b hab vv root hgram
  let s : Fin m0 → ℝ := fun i => if i ∈ A then 1 else -1
  have signed : ∑ i, s i = (δ:ℝ) := by
    rw [← cover, sum_union disj]
    have ha : ∀ j ∈ A, s j = 1 := fun j hj => by simp [s,hj]
    have hb : ∀ j ∈ B, s j = -1 := fun j hj => by
      have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
      simp [s,no]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,delta]
    push_cast
    ring
  let W : EuclideanSpace ℝ (Pad m0) := WithLp.toLp 2
    (Sum.elim (fun i => (δ:ℝ)/21 * s i) (fun _ => (1:ℝ)))
  let w := e.symm W
  have ew : e w = W := e.apply_symm_apply W
  have tail : 22-m0=1 := by omega
  have ww : inner ℝ w w = 1 + (δ:ℝ)^2/21 := by
    rw [← e.inner_map_map,ew,pad_count_dot_real,Fintype.sum_sum_type]
    have sq (i : Fin m0) : W (.inl i) * W (.inl i) = (δ:ℝ)^2/441 := by
      change ((δ:ℝ)/21*s i)*((δ:ℝ)/21*s i) = _
      unfold s
      split <;> ring
    have one (i : Fin (22-m0)) : W (.inr i) * W (.inr i) = 1 := one_mul _
    simp_rw [sq,one,sum_const,card_univ,Fintype.card_fin,tail,size,nsmul_eq_mul]
    norm_num
    ring
  have wv : inner ℝ w v' = inner ℝ w w := by
    rw [ww, ← e.inner_map_map,ew,pad_count_dot_real]
    simp_rw [ev,mul_one]
    rw [Fintype.sum_sum_type]
    change (∑ i, (δ:ℝ)/21*s i) + ∑ _ : Fin (22-m0), (1:ℝ) = _
    rw [← mul_sum,signed,sum_const,card_univ,Fintype.card_fin,tail]
    norm_num
    ring
  have orth (x) (hx : (S.filter (x ∈ ·)).card = 11) : inner ℝ w (U x) = 0 := by
    let r : {r // r ∈ R} := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    change inner ℝ w (U r.val) = 0
    rw [real_inner_comm,edge r w,ew]
    change (δ:ℝ)/21*s (a r) + (δ:ℝ)/21*s (b r) = 0
    rcases cross r with ⟨ha,hb⟩|⟨ha,hb⟩
    · have no : b r ∉ A := fun h => disjoint_left.mp disj h hb
      simp [s,ha,no]
    · have no : a r ∉ A := fun h => disjoint_left.mp disj h ha
      simp [s,no,hb]
  exact many21 S hcard hsize hmeet hno12 V u v0 hdiag hv0_u tight hv vv total
    w.val w.property wv orth δ casesδ ww

end Seed135Frame

-- Seed135Unbalanced

/- Signed-axis coordinates for the three unequal 22-axis partitions.
   The common denominator 12 covers each possible imbalance. -/
namespace Seed135Frame
open Finset

theorem unbalanced22 {ι : Type} [Fintype ι] (s z : ι → ℤ) (a : ℝ) (d : ℕ)
    (card : Fintype.card ι = 22)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (imb : |∑ i, s i| = 2 ∨ |∑ i, s i| = 4 ∨ |∑ i, s i| = 6)
    (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * s i) = d)
    (norm : ∑ i, ((z i : ℝ) + a * s i)^2 = d) : a = 0 := by
  rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum] at mass
  have div : (∑ i, s i) ∣ (12 : ℤ) := by
    rw [← abs_dvd]
    rcases imb with h|h|h <;> rw [h] <;> norm_num
  obtain ⟨t,ht⟩ := div
  let k : ℤ := t*((d:ℤ)-∑ i, z i)
  have hk : 12*a = (k:ℝ) := by
    have ht' : (12:ℝ) = (∑ i, s i : ℤ) * (t:ℝ) := by exact_mod_cast ht
    unfold k
    rw [ht']
    push_cast at mass ⊢
    linear_combination (t:ℝ)*mass
  have bds : -6 ≤ k ∧ k ≤ 6 := by
    obtain ⟨l,r⟩ := abs_le.mp half
    have e : (-6:ℝ) ≤ k ∧ (k:ℝ) ≤ 6 := by constructor <;> linarith
    exact_mod_cast e
  have scaled : ∑ i, (12*z i + k*s i)^2 = 144*(d:ℤ) := by
    have eq : ∑ i, (12*(z i:ℝ) + (k:ℝ)*s i)^2 = 144*(d:ℝ) := by
      rw [← hk, ← norm, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    exact_mod_cast eq
  have term (i : ι) : (12*z i + k*s i)^2 =
      144*(z i)^2 + 24*k*(s i*z i) + k^2 := by
    rcases sign i with e|e <;> rw [e] <;> ring
  simp_rw [term,sum_add_distrib,← mul_sum,sum_const,card_univ,card,nsmul_eq_mul] at scaled
  have arithmetic (j B C : ℤ) (lo : -6 ≤ j) (hi : j ≤ 6)
      (eq : 144*C + 24*j*B + 22*j^2 = 144*(d:ℤ)) : j = 0 := by
    interval_cases j <;> norm_num at eq ⊢ <;> omega
  have zero := arithmetic k _ _ bds.1 bds.2 (by simpa only [Nat.cast_ofNat] using scaled)
  rw [zero,Int.cast_zero] at hk
  linarith

end Seed135Frame

-- Seed135Full

namespace Seed135Frame
open Finset
private theorem dot_real {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

set_option maxHeartbeats 2800000 in
theorem full_direction
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (tight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (size : m0 = 20 ∨ m0 = 21 ∨ m0 = 22) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (dim : Module.finrank ℝ V = 22)
    (A B : Finset (Fin m0)) (i : Fin m0)
    (cover : A ∪ B = univ) (disj : Disjoint A B)
    (walk : ∀ (x : Fin m0) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)
    (cross : ∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A))
    (sizes : 8 ≤ A.card ∧ A.card ≤ 13 + (m0-21))
    (even20 : m0 = 20 → A.card = B.card) :
    ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let m := m0
  have sz0 : m = 20 ∨ m = 21 ∨ m = 22 := size
  have countAB := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin] at countAB
  let v := v0
  have hu := huV
  have vu := hv0_u
  have diag := hdiag
  have off := hoff
  let U : Fin 157 → V := fun x => ⟨u x, hu x⟩
  let v' : V := ⟨v,hv⟩
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v (u r.val) = 2
    rw [vu, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim (show m ≤ 22 by omega) v' (fun r : {r // r ∈ R} => U r.val) a b hab vv root hgram
  let Y : Fin 157 → Pad m → ℝ := fun x j => e (U x) j
  have pair (x y : Fin 157) : (∑ j, Y x j * Y y j) = inner ℝ (u x) (u y) := by
    exact (dot_real (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
  have intG (x y : Fin 157) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x = y
    · subst y
      exact ⟨(d x : ℤ),by rw [diag]; simp [d]⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have mass (x : Fin 157) : ∑ j, Y x j = (d x : ℝ) := by
    have h := e.inner_map_map v' (U x)
    rw [dot_real] at h
    simp_rw [ev, one_mul] at h
    exact h.trans (vu x)
  have norm (x : Fin 157) : ∑ j, (Y x j)^2 = (d x : ℝ) := by
    simp_rw [sq]
    exact (pair x x).trans (diag x)
  have edges (x : Fin 157) (r : {r // r ∈ R}) :
      ∃ k : ℤ, Y x (.inl (a r)) + Y x (.inl (b r)) = k := by
    obtain ⟨k,hk⟩ := intG r.val x
    exact ⟨k,(edge r (U x)).symm.trans hk⟩
  have left : ∑ j : Fin m, signs A B (.inl j) = (A.card : ℤ) - B.card := by
    rw [← cover, sum_union disj]
    have ha : ∀ j ∈ A, signs A B (.inl j) = 1 := fun j hj => by simp [signs,hj]
    have hb : ∀ j ∈ B, signs A B (.inl j) = -1 := fun j hj => by
      have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
      simp [signs,no]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  by_cases is20 : m = 20
  · have eqAB := even20 is20
    let s : Fin m → ℤ := fun j => signs A B (.inl j)
    have sign (j : Fin m) : s j = 1 ∨ s j = -1 := by
      simp [s,signs];exact Classical.em _
    have zero : ∑ j,s j = 0 := left.trans (by rw [eqAB,sub_self])
    let t (x : Fin 157) := Y x (.inl i) - (round (Y x (.inl i)) : ℝ)
    have used (x : Fin 157) (j : Fin m) : ∃ k : ℤ, Y x (.inl j) = k + t x * s j := by
      obtain ⟨p⟩ := hG_conn j i
      obtain ⟨k,hk⟩ := walk_alt_int R a b G hG (fun l => Y x (.inl l)) (edges x) p
      refine ⟨k + round (Y x (.inl i)) * s j, ?_⟩
      rw [walk j p] at hk
      simp only [s, signs, Sum.elim_inl, t]
      split_ifs at hk ⊢ <;> push_cast <;> linarith
    choose z hz using used
    have many := many20 S hcard hsize hmeet hno12 V u v0 huV hdiag hoff hsum_L hv0_u
        total tight is20 hv vv a b hab hgram dim A B cover disj cross eqAB
    have sums (j : Pad m) : ∑ x, e (U x) j = 13 := by
      have h : ∑ x,U x = (13:ℝ) • v' := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,U,v'] using total
      have he := congrArg (fun l => l j) (show ∑ x,e (U x) = (13:ℝ) • e v' by rw [← map_sum,h,map_smul])
      simpa [ev] using he
    have frame (W : EuclideanSpace ℝ (Pad m)) :
        ∑ x, (inner ℝ W (e (U x)))^2=12*inner ℝ W W+(∑ j,W j)^2 := by
      let q := e.symm W
      have eq : e q = W := e.apply_symm_apply W
      have he (x) : inner ℝ W (e (U x)) = inner ℝ q.val (u x) := by
        rw [← eq, e.inner_map_map];rfl
      have hv' : ∑ j,W j = inner ℝ q.val v0 := by
        change _ = inner ℝ q v'
        rw [← e.inner_map_map,eq,dot_real]
        simp_rw [ev,mul_one]
      have hw : inner ℝ W W = inner ℝ q.val q.val := by rw [← eq,e.inner_map_map];rfl
      simp_rw [he,hv',hw,sq]
      exact tight q.val q.property q.val q.property
    obtain ⟨W,ww,wv,wi⟩ := binary20 is20 s z t (fun x => e (U x)) d sign zero
      (fun _ => abs_sub_round _) hz mass norm
      (fun x y => by rw [e.inner_map_map];exact intG x y) many sums frame
    let q := e.symm W
    have eq : e q = W := e.apply_symm_apply W
    refine ⟨q.val,q.property,?_,?_,?_⟩
    · change inner ℝ q q = 1
      rw [← e.inner_map_map,eq,ww]
    · change inner ℝ q v' = 1
      rw [← e.inner_map_map,eq,dot_real]
      simp_rw [ev,mul_one];exact wv
    · intro x
      change ∃ k : ℤ, inner ℝ q (U x) = (k:ℝ)
      rw [← e.inner_map_map,eq]
      exact wi x
  have sz : m = 21 ∨ m = 22 := by omega
  have count : ∑ j, signs A B j =
      (A.card : ℤ) - B.card + ((22-m:ℕ):ℤ)*((B.card:ℤ)-A.card) := by
    rw [Fintype.sum_sum_type, left]
    simp [signs]; ring
  have bal (h : m = 21) : ∑ j, signs A B j = 0 := by rw [count,show 22-m=1 by omega]; norm_num
  choose t z half shift using fun x => residues sz R a b G hG hG_conn A B i walk bal
    (Y x) (d x) (mass x) (edges x)
  have card : Fintype.card (Pad m) = 22 := by
    simp only [Pad,Fintype.card_sum,Fintype.card_fin]
    omega
  let s := signs A B
  have lift (g : Pad m → ℝ) : ∃ w ∈ V, inner ℝ w w = ∑ j,(g j)^2 ∧
      inner ℝ w v = ∑ j,g j ∧ ∀ x, inner ℝ w (u x) = ∑ j,g j * Y x j := by
    let W : EuclideanSpace ℝ (Pad m) := WithLp.toLp 2 g
    let q := e.symm W
    have eq : e q = W := e.apply_symm_apply W
    refine ⟨q.val,q.property,?_,?_,?_⟩
    · change inner ℝ q q = _
      rw [← e.inner_map_map,eq,dot_real]
      simp [W,sq]
    · change inner ℝ q v' = _
      rw [← e.inner_map_map,eq,dot_real]
      simp [W,ev]
    · intro x
      change inner ℝ q (U x) = _
      rw [← e.inner_map_map,eq,dot_real]
  have finish (g : Pad m → ℝ) (ww : ∑ j,(g j)^2 = 1) (wv : ∑ j,g j = 1)
      (wi : ∀ x, ∃ k : ℤ, ∑ j,g j*Y x j = (k:ℝ)) :
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧ ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
    obtain ⟨w,hw,h1,h2,h3⟩ := lift g
    exact ⟨w,hw,h1.trans ww,h2.trans wv,fun x => by rw [h3];exact wi x⟩
  by_cases simple : m = 22 ∧ A.card ≠ B.card
  · obtain ⟨h,unequal⟩ := simple
    have sign (j : Pad m) : signs A B j = 1 ∨ signs A B j = -1 := by
      cases j with
      | inl j => simp [signs]; exact Classical.em _
      | inr j => have := j.isLt; omega
    have imb : |∑ j, signs A B j| = 2 ∨ |∑ j, signs A B j| = 4 ∨ |∑ j, signs A B j| = 6 := by
      rw [count,show 22-m=0 by omega]
      norm_num
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 2), abs_eq (by norm_num : (0:ℤ) ≤ 4), abs_eq (by norm_num : (0:ℤ) ≤ 6)]
      omega
    let g : Pad m → ℝ := fun l => if l=.inl i then 1 else 0
    apply finish g (by simp [g,ite_pow]) (by simp [g])
    intro x
    have ht := unbalanced22 (signs A B) (z x) (t x) (d x) card sign imb (half x)
      (by simpa only [shift] using mass x) (by simpa only [shift] using norm x)
    exact ⟨z x (.inl i),by simp [g,ite_mul,shift,ht]⟩
  have zero : ∑ j,s j = 0 := by
    rcases sz with h|h
    · exact bal h
    have eq : A.card = B.card := by omega
    unfold s
    rw [count,eq]
    ring
  let N := ∑ j,(s j)^2
  let y := fun x => ∑ j,(s j:ℝ)*Y x j
  obtain ⟨w,hw,ww,wv,wy⟩ := lift (fun j => (s j:ℝ))
  have zeroV : inner ℝ w v0 = 0 := by rw [wv]; exact_mod_cast zero
  have totalY : ∑ x,(y x)^2 = 12*(N:ℝ) := by
    have tmp := tight w hw w hw
    rw [zeroV,ww,mul_zero,add_zero] at tmp
    simp_rw [wy] at tmp
    unfold N y
    push_cast
    simpa only [sq] using tmp
  have pairI (x y : Fin 157) : ∃ k : ℤ, ∑ j,Y x j * Y y j = (k:ℝ) := by
    rw [pair]
    exact intG x y
  have sl (j : Fin m) : s (.inl j) = 1 ∨ s (.inl j) = -1 := by
    simp [s,signs];exact Classical.em _
  have ss : N = (m:ℤ)+((22-m:ℕ):ℤ)*((A.card:ℤ)-B.card)^2 := by
    have h (j : Fin m) : (s (.inl j))^2 = 1 := by rcases sl j with h|h <;> rw [h] <;> norm_num
    unfold N
    rw [Fintype.sum_sum_type,sum_congr rfl (fun j _ => h j)]
    simp [s,signs];ring
  have cert : ∃ g : Pad m → ℝ, (∑ j,(g j)^2)=1 ∧ (∑ j,g j)=1 ∧
      ∀ x, ∃ k:ℤ, ∑ j,g j*Y x j = (k:ℝ) := by
    rcases sz with h|h
    · let l : Fin (22-m) := ⟨0,by omega⟩
      let δ := (A.card:ℤ)-B.card
      have opts : |δ|=1 ∨ |δ|=3 ∨ |δ|=5 := by
        unfold δ
        rw [abs_eq (by norm_num : (0:ℤ) ≤ 1), abs_eq (by norm_num : (0:ℤ) ≤ 3), abs_eq (by norm_num : (0:ℤ) ≤ 5)]
        omega
      have many := pad_count S hcard hsize hmeet hno12 V u v0 huV hdiag hoff hsum_L hv0_u
        total tight h hv vv a b hab hgram dim A B cover disj cross δ rfl opts
      apply orient_axis (.inr l) s N d z t Y zero rfl shift mass norm pairI half card _ totalY
      · right
        refine ⟨δ,?_,opts,?_,many⟩
        · simp [s,signs,δ]
        · rw [ss,h];norm_num [δ]
      · intro j hj
        cases j with
        | inl j => exact sl j
        | inr j => exact (hj (congrArg Sum.inr (Fin.ext (by omega)))).elim
    · have eqN : N=22 := by rw [ss,h];norm_num
      have line (b) (hb : b ∈ S) : ∑ x ∈ b, y x = 0 := by
        rw [sum_congr rfl (fun x _ => show y x = inner ℝ w (u x) from (wy x).symm)]
        rw [← inner_sum,hsum_L b hb,zeroV]
      have small := low22 S hcard hsize hmeet hno12 y line (by rw [totalY,eqN];norm_num)
      apply orient_axis (.inl i) s N d z t Y zero rfl shift mass norm pairI half card _ totalY
      · exact Or.inl ⟨eqN,sl i,small⟩
      · intro j _
        cases j with
        | inl j => exact sl j
        | inr j => have := j.isLt; omega
  obtain ⟨g,g1,g2,g3⟩ := cert
  exact finish g g1 g2 g3

end Seed135Frame

-- Seed135Connected

namespace Seed135Frame
open Finset

/- The graph on degree-eleven points joins distinct points that lie
   on no common block. A bipartition is tested on the support axes,
   not on that graph itself. -/
/- Degree-twelve case from the upstream R3 reduction, PR 101570.
   https://github.com/lefttosolve2/open-math-agents/pull/101570 -/
lemma extend_at_deg_12 (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (p : Fin 157) (hdeg : (S.filter (p ∈ ·)).card = 12) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  let D := S.filter (p ∈ ·)
  let U := D.biUnion fun L => L.erase p
  have hpencil : ∀ L ∈ D, L ∈ S ∧ p ∈ L := fun L hL => mem_filter.mp hL
  have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun L => L.erase p := by
    intro L hL M hM hne
    apply disjoint_left.mpr
    intro z hzL hzM
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L (hpencil L hL).1 M (hpencil M hM).1 hne)
    exact (mem_erase.mp hzL).1 (h1.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzL).2, (mem_erase.mp hzM).2⟩)
      (mem_inter.mpr ⟨(hpencil L hL).2, (hpencil M hM).2⟩))
  have hpU : p ∉ U := by simp [U]
  refine ⟨univ \ U, ?_, ?_⟩
  · have hu : U.card = 144 := by
      rw [card_biUnion hdisj]
      have h12 : ∀ L ∈ D, (L.erase p).card = 12 := fun L hL => by
        rw [card_erase_of_mem (hpencil L hL).2, hsize L (hpencil L hL).1]
      rw [sum_congr rfl h12, sum_const, smul_eq_mul, hdeg]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hu]
  · intro L hL
    have heq : (univ \ U) ∩ L = L \ U := by ext z; simp [and_comm]
    rw [heq]
    by_cases hpL : p ∈ L
    · suffices h : L \ U = {p} by rw [h, card_singleton]
      ext z
      by_cases hz : z = p
      · subst hz; simp [hpL, hpU]
      · have hmem : z ∈ L → z ∈ U := fun hzL =>
          mem_biUnion.mpr ⟨L, mem_filter.mpr ⟨hL, hpL⟩, mem_erase.mpr ⟨hz, hzL⟩⟩
        simpa [hz, mem_sdiff] using hmem
    · have hrestrict : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase p :=
        fun x hx y hy hxy => (hdisj hx hy hxy).mono inter_subset_right inter_subset_right
      have hsum : (L ∩ U).card = 12 := by
        rw [inter_biUnion, card_biUnion hrestrict]
        have heach : ∀ M ∈ D, (L ∩ M.erase p).card = 1 := fun M hM => by
          have e : L ∩ M.erase p = L ∩ M := by
            ext z; by_cases hz : z = p
            · subst hz; simp [hpL]
            · simp [hz]
          rw [e]
          exact hmeet L hL M (hpencil M hM).1 (fun h => hpL (h ▸ (hpencil M hM).2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, hdeg]
      have h := card_sdiff_add_card_inter L U
      rw [hsum, hsize L hL] at h
      omega

set_option maxHeartbeats 2600000 in
theorem extend_connected_135
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    (conn : ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ∃ L ∈ S, x ∈ L ∧ y ∈ L) →
      A.Nonempty → B.Nonempty → False) :
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  have hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => card_inter_one_of_existsUnique meet hb hd h
  have extend (N : Finset (Fin 157)) (size : N.card = 13) (cross : ∀ L ∈ S, (N ∩ L).card = 1) :
      ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
        (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
    have fresh : N ∉ S := by
      intro mem
      have bad := cross N mem
      rw [inter_self, size] at bad
      omega
    refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, hc]
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact size
      · exact hs b hb
    · intro b hb c hd h
      rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
      · exact absurd rfl h
      · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
      · have eq := cross b hbS
        rw [inter_comm] at eq
        simpa using card_eq_one_iff_existsUnique.mp eq
      · exact meet b hbS c hdS h
  by_cases hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12
  swap
  · push Not at hn
    obtain ⟨p,hp⟩ := hn
    obtain ⟨N,size,cross⟩ := extend_at_deg_12 S hs hm p hp
    exact extend N size cross
  obtain ⟨V,u,v,dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := exists_frame_135 S hc hs hm
  have connected : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False := by
    intro A B he hd zero
    apply conn A B he hd
    intro x hx y hy
    have ne : x ≠ y := fun e => disjoint_left.mp hd hx (e.symm ▸ hy)
    have h := zero x hx y hy
    rw [off x y ne] at h
    by_contra! bad
    rw [if_pos bad] at h
    norm_num at h
  obtain ⟨m,hi,a,b,G,hab,_,_,gram,adj,gc⟩ :=
    connected_model S hc hs hm hn V u v dim hu diag off vu tight connected
  have res := fun w hw hp ho => (frame_residual S hc hs hm hn V u v diag vu tight hv vv total w hw hp ho).1
  have lo := axes_lower S hc hs hm hn V u v hu diag total vu tight a b hab gram hv vv res
  have ne : m ≠ 23 := fun h => axes_upper S V u v dim hu hv vu vv h a b hab gram G adj gc
  have size : m = 20 ∨ m = 21 ∨ m = 22 := by omega
  by_cases odd : ∃ (i : Fin m) (p : G.Walk i i), Odd p.length
  · obtain ⟨i,p,hp⟩ := odd
    obtain ⟨w,hw,h1,h2,h3⟩ := odd_direction S hc hs hm hn V u v hu diag off lines vu
      total tight lo hv vv a b hab gram G adj gc i p hp
    obtain ⟨N,sz,cross⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 h3
    exact extend N sz cross
  push Not at odd
  obtain ⟨A,B,_,un,dis,bip,walk⟩ := bipartite_partition_of_no_odd_walk G gc ⟨0, by omega⟩ odd
  have cross := fun r => bip (a r) (b r) ((adj _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)
  have classes := split_sizes S hc hs hm hn V u v hu diag total vu tight a b hab gram hv vv res size A B un dis cross
  have sumAB := congrArg Finset.card un
  rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin] at sumAB
  have even20 (h : m = 20) : A.card = B.card := by
    by_contra unequal
    have imb : |(A.card:ℤ)-B.card| = 2 := by
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 2)]
      omega
    exact imbalance20 S hc hs hm hn V u v hu diag off lines vu total tight h hv vv
      a b hab gram G adj gc dim A B ⟨0, by omega⟩ un dis walk cross imb
  obtain ⟨w,hw,h1,h2,h3⟩ := full_direction S hc hs hm hn V u v hu diag off lines vu
    total tight size hv vv a b hab gram G adj gc dim A B ⟨0, by omega⟩ un dis walk cross (by omega) even20
  obtain ⟨N,sz,cr⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 h3
  exact extend N sz cr

end Seed135Frame

open Finset Seed135Frame
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro S hc hs meet hn conn
  exact Seed135Frame.extend_connected_135 S hc hs meet conn
