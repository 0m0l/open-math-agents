import OMAReductions.R_Erdos153_erdos_153_R1
import Mathlib

-- Reduction Erdos153.erdos_153.R1.H2.R2 of step Erdos153.erdos_153.R1.H2
-- Credit: @Falcury

/-! # Sidon sumset gaps via saturated sets and empty intervals

For near-extremal diameter the quantitative theorem tight below recovers the
divergence mechanism of Liu and Kapoor (Erdős 153 forum and references).
A local variant covered_edge allows outliers and several covering sets,
with only an aggregate short-difference condition on each one.

For the remaining case it suffices to find disjoint open intervals in the
doubled span with no pair sums, with large sum of squared lengths. We can
impose maximality under inclusion, a strict diameter range, and left-end
crowding on every long enough run of dyadic scales. Conversely, the target
implies this packing assertion. H1 is proved by packing_bound. H2 is open.

The localization argument uses desk notes #1228935 and #1228939 by @para1lel.
-/

namespace OMA.R_Erdos153_erdos_153_R1_H2_R2

open Finset
open scoped Pointwise


/-- A Sidon set and any distinct translate meet at most once. -/
theorem translates {B : Finset ℕ} (sid : IsSidon (B : Set ℕ)) (i j : ℕ) (ne : i ≠ j) :
    ((B.image (· + i)) ∩ (B.image (· + j))).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  obtain ⟨ki,kj⟩ := mem_inter.mp hy
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hi
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hj
  obtain ⟨c,hc,hc'⟩ := mem_image.mp ki
  obtain ⟨d,hd,hd'⟩ := mem_image.mp kj
  rcases sid a ha b hb d hd c hc (by omega) with h|h <;> omega

/-- A weighted second-moment test. R i are sets of m points in U.
An excess X in their total intersection count is allowed. -/
theorem moment (R : ℕ → Finset ℕ) (U V : Finset ℕ) (h m q X : ℕ)
    (sub : ∀ i ∈ range h, R i ⊆ U) (size : ∀ i ∈ range h, (R i).card = m)
    (localCount : ∀ i ∈ range h, q ≤ (R i ∩ V).card)
    (hov : ∑ i ∈ range h, ∑ j ∈ range h, (R i ∩ R j).card ≤ X) :
    2*m*h^2*(m+q) ≤ m^2*X + h^2*(U.card+3*V.card) := by
  let f := fun i x => if x ∈ R i then (1:ℕ) else 0
  let c := fun x => ∑ i ∈ range h, f i x
  let g := fun x => 1 + if x ∈ V then (1:ℕ) else 0
  have sq : (∑ x ∈ U, c x ^ 2) ≤ X := by
    refine le_trans (le_of_eq ?_) hov
    simp only [c,pow_two,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have eq (x) : f i x * f j x = if x ∈ R i ∩ R j then 1 else 0 := by
      unfold f
      simp only [mem_inter]
      by_cases hi' : x ∈ R i <;> by_cases hj' : x ∈ R j <;> simp [hi',hj']
    simp_rw [eq]
    rw [sum_boole]
    have eq' : U.filter (· ∈ R i ∩ R j) = R i ∩ R j := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun he => sub i hi (mem_inter.mp he).1
    rw [eq']
    simp
  have gs : (∑ x ∈ U, g x ^ 2) ≤ U.card + 3*V.card := by
    have eq (x) : g x ^ 2 = 1 + 3 * (if x ∈ V then 1 else 0) := by
      unfold g
      split <;> decide
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card fun _ h => (mem_filter.mp h).2)) _
  have cs : h*(m+q) ≤ ∑ x ∈ U, c x * g x := by
    simp only [c,sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ range h, (m+q) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have eq (x) : f i x * g x = if x ∈ R i then g x else 0 := by simp [f]
        simp_rw [eq]
        rw [← sum_filter,show U.filter (· ∈ R i) = R i by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun hx => sub i hi hx)]
        unfold g
        rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,size i hi,sum_boole]
        simpa [filter_mem_eq_inter] using Nat.add_le_add_left (localCount i hi) m
  have point (x) : 2*m*h*(c x*g x) ≤ m^2*c x^2 + h^2*g x^2 := by
    have key (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
      rcases le_total a b with h|h
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith
    nlinarith only [key (m*c x) (h*g x)]
  have hs := sum_le_sum (s:=U) fun x _ => point x
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hs
  calc
    _ = 2*m*h*(h*(m+q)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ cs).trans
      (hs.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sq) (Nat.mul_le_mul_left _ gs)))

/-- A sharp leading term for the number of short coincidences. -/
theorem short_pairs {B : Finset ℕ} (sid : IsSidon (B : Set ℕ)) (h : ℕ) :
    (∑ i ∈ range h, ∑ j ∈ range h, ((B.image (· + i)) ∩ (B.image (· + j))).card)
      ≤ h * (B.card+h) := by
  calc
    _ ≤ ∑ i ∈ range h, ∑ j ∈ range h, ((if i=j then B.card else 0)+1) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases he : i = j
      · subst j
        rw [if_pos rfl,inter_self,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
        omega
      · rw [if_neg he,zero_add]
        exact translates sid i j he
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,sum_const,card_range,smul_eq_mul,mul_one]
      rw [sum_ite_mem,inter_self,sum_const,card_range,smul_eq_mul,mul_add]

/-- A local count theorem valid even with extra short coincidences.
The free width h can be chosen independently of the test position x. -/
theorem window {B : Finset ℕ} {a D m h e : ℕ} (sz : B.card = m) (hh : 0 < h)
    (dom : B ⊆ Icc a (a+D))
    (hov : (∑ i ∈ range h, ∑ j ∈ range h, ((B.image (· + i)) ∩ (B.image (· + j))).card)
      ≤ h * (m+h+e)) (x w : ℕ) :
    h * (m^2 + 2*m*(B ∩ Ico x (x+w)).card) ≤
      m^2*(m+e) + h*(D+3*w+4*h) := by
  let R := fun i : ℕ => B.image (· + i)
  let U := Ico a (a+D+h)
  let V := Ico x (x+w+h)
  have size (i) (_ : i ∈ range h) : (R i).card = m := by
    exact (card_image_of_injective B (fun _ _ h => Nat.add_right_cancel h)).trans sz
  have sub (i) (hi : i ∈ range h) : R i ⊆ U := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (dom hb)
    have := mem_range.mp hi
    exact mem_Ico.mpr (by omega)
  have hit (i) (hi : i ∈ range h) : (B ∩ Ico x (x+w)).card ≤ (R i ∩ V).card := by
    apply card_le_card_of_injOn (fun b => b+i)
    · intro b hb
      obtain ⟨hb,hx⟩ := mem_inter.mp hb
      have := mem_Ico.mp hx
      have := mem_range.mp hi
      exact mem_inter.mpr ⟨mem_image.mpr ⟨b,hb,rfl⟩,mem_Ico.mpr (by dsimp; omega)⟩
    · exact fun _ _ _ _ eq => Nat.add_right_cancel eq
  have k := moment R U V h _ _ _ sub size hit hov
  rw [show U.card = D+h by unfold U; rw [Nat.card_Ico]; omega,
      show V.card = w+h by unfold V; rw [Nat.card_Ico]; omega] at k
  apply Nat.le_of_mul_le_mul_left _ hh
  nlinarith only [k]


-- uses note #1228935 · @para1lel, localization part 1
-- uses note #1228939 · @para1lel, localization part 2
-- The missing segment of the telescoping argument is reconstructed below.
namespace GapShells

open MeasureTheory

private theorem clip_eq_left {l r x : ℝ} (h : l ≤ r) (hx : x ≤ l) : min r (max l x) = l := by
  simp only [max_eq_left hx, min_eq_right h]

private theorem clip_eq_right {l r x : ℝ} (hx : r ≤ x) : min r (max l x) = r :=
  min_eq_left (hx.trans (le_max_right _ _))

private theorem piece_nonneg (l r a b : ℝ) : 0 ≤ max 0 (min r b - max l a) := le_max_left _ _

private theorem piece_eq_clip_sub {l r a b : ℝ} (hlr : l ≤ r) (hab : a ≤ b) :
    max 0 (min r b - max l a) = min r (max l b) - min r (max l a) := by
  by_cases hb : b ≤ l
  · rw [clip_eq_left hlr hb, clip_eq_left hlr (hab.trans hb), sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right r b).trans (hb.trans (le_max_left l a))))
  by_cases ha : r ≤ a
  · rw [clip_eq_right (ha.trans hab), clip_eq_right ha, sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_left r b).trans (ha.trans (le_max_right l a))))
  have h₁ : max l a ≤ r := max_le hlr (le_of_not_ge ha)
  have h₂ : max l a ≤ b := max_le (le_of_not_ge hb) hab
  rw [max_eq_right (sub_nonneg.mpr (le_min h₁ h₂)),
    max_eq_right (le_of_not_ge hb), min_eq_right h₁]

private theorem piece_bounds {l r a b : ℝ} (h : max 0 (min r b - max l a) ≠ 0) : a < r ∧ l < b := by
  have hpos : 0 < min r b - max l a := by
    by_contra! hn
    exact h (max_eq_left hn)
  have hm := sub_pos.mp hpos
  exact ⟨(le_max_right l a).trans_lt (hm.trans_le (min_le_left r b)),
    (le_max_left l a).trans_lt (hm.trans_le (min_le_right r b))⟩

private theorem sum_pieces_le {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    (l r : ι → ℝ) (hdisj : Pairwise fun j k => Disjoint (Set.Ioo (l j) (r j))
      (Set.Ioo (l k) (r k))) :
    ∑ j, max 0 (min (r j) b - max (l j) a) ≤ b - a := by
  let I (j : ι) := Set.Ioo (l j) (r j) ∩ Set.Ioo a b
  have hvol (j : ι) : volume.real (I j) = max 0 (min (r j) b - max (l j) a) := by
    simp only [I, Set.Ioo_inter_Ioo, Real.volume_real_Ioo, max_comm]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) I := by
    intro j _ k _ hjk
    exact (hdisj hjk).mono Set.inter_subset_left Set.inter_subset_left
  have hm (j : ι) : volume (I j) ≠ ⊤ := by
    simp only [I, Set.Ioo_inter_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  rw [← Real.volume_real_Ioo_of_le hab]
  simp only [← hvol]
  rw [← measureReal_biUnion_finset hd (fun j _ => measurableSet_Ioo.inter measurableSet_Ioo)
    (fun j _ => hm j)]
  exact measureReal_mono (Set.iUnion_subset fun j => Set.iUnion_subset fun _ => Set.inter_subset_right)
    (by simp [Real.volume_Ioo])

/-- For shells with pairwise disjoint interiors inside the span of `S`, the sum of squared shell
lengths divided by one plus the interior point count is bounded by the sum of squared gaps. -/
theorem sum_disjoint_shells_le (S : Finset ℕ) (hS : S.Nonempty) {ι : Type*} [Fintype ι]
    (l r : ι → ℝ) (hl : ∀ j, (S.min' hS : ℝ) ≤ l j) (hr : ∀ j, r j ≤ (S.max' hS : ℝ))
    (hlr : ∀ j, l j ≤ r j)
    (hdisj : Pairwise fun j k => Disjoint (Set.Ioo (l j) (r j)) (Set.Ioo (l k) (r k))) :
    (∑ j : ι, (r j - l j) ^ 2 /
      (1 + ((S.filter (fun n : ℕ => l j < (n : ℝ) ∧ (n : ℝ) < r j)).card : ℝ))) ≤
    ∑ i : Fin (S.card - 1),
      (((S.orderIsoOfFin rfl ⟨i.val + 1, by omega⟩ : ℕ) -
        (S.orderIsoOfFin rfl ⟨i.val, by omega⟩ : ℕ) : ℕ) : ℝ) ^ 2 := by
  classical
  have hcard := Finset.card_pos.mpr hS
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let aIdx := fun i : Fin (S.card-1) => (⟨i.val,by omega⟩ : Fin S.card)
  let bIdx := fun i : Fin (S.card-1) => (⟨i.val+1,by omega⟩ : Fin S.card)
  let a := fun i => (e (aIdx i) : ℝ)
  let b := fun i => (e (bIdx i) : ℝ)
  have habNat (i) : e (aIdx i) ≤ e (bIdx i) := e.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ _))
  have hab (i) : a i ≤ b i := Nat.cast_le.mpr (habNat i)
  have hgapOrder {i k} (h : i < k) : b i ≤ a k :=
    Nat.cast_le.mpr (e.monotone (Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp h)))
  let inside := fun j => S.filter fun n : ℕ => l j < (n : ℝ) ∧ (n : ℝ) < r j
  let p := fun j i => max 0 (min (r j) (b i) - max (l j) (a i))
  have hnonneg (j i) : 0 ≤ p j i := le_max_left _ _
  have hrow (j) : ∑ i, p j i = r j - l j := by
    let x := fun i : ℕ => if hi : i < S.card then (e ⟨i,hi⟩ : ℝ) else 0
    let f := fun i => min (r j) (max (l j) (x i))
    have hstep (i : Fin (S.card-1)) : p j i = f (i.val+1) - f i.val := by
      simp only [f,x,dif_pos (show i.val+1 < S.card by omega),dif_pos (show i.val < S.card by omega)]
      exact piece_eq_clip_sub (hlr j) (hab i)
    have hzero : x 0 = (S.min' hS : ℝ) := by
      simp only [x, dif_pos hcard, e, Finset.orderEmbOfFin_zero rfl hcard]
    have hlast : x (S.card - 1) = (S.max' hS : ℝ) := by
      have hlastIdx : S.card - 1 < S.card := by omega
      simp only [x, dif_pos hlastIdx, e, Finset.orderEmbOfFin_last rfl hcard]
    calc
      ∑ i, p j i = ∑ i : Fin (S.card - 1), (f (i.val + 1) - f i.val) :=
        Finset.sum_congr rfl (fun i _ => hstep i)
      _ = f (S.card - 1) - f 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
      _ = r j - l j := by
        dsimp only [f]
        rw [hlast, hzero, clip_eq_right (hr j), clip_eq_left (hlr j) (hl j)]
  have hrowSq (j : ι) :
      (r j - l j) ^ 2 / (1 + ((inside j).card : ℝ)) ≤ ∑ i, (p j i) ^ 2 := by
    let t := Finset.univ.filter (fun i => p j i ≠ 0)
    have ht {i : Fin (S.card - 1)} (hi : i ∈ t) : a i < r j ∧ l j < b i :=
      piece_bounds (Finset.mem_filter.mp hi).2
    have hfirst : (t.filter (fun i => a i ≤ l j)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi k hk
      obtain ⟨hi, hil⟩ := Finset.mem_filter.mp hi
      obtain ⟨hk, hkl⟩ := Finset.mem_filter.mp hk
      rcases lt_trichotomy i k with hik | hik | hki
      · exact False.elim ((not_lt_of_ge ((hgapOrder hik).trans hkl)) (ht hi).2)
      · exact hik
      · exact False.elim ((not_lt_of_ge ((hgapOrder hki).trans hil)) (ht hk).2)
    have hrest : (t.filter (fun i => ¬ a i ≤ l j)).card ≤ (inside j).card := by
      refine Finset.card_le_card_of_injOn (fun i => e (aIdx i)) ?_ ?_
      · intro i hi
        obtain ⟨hi, hil⟩ := Finset.mem_filter.mp (show i ∈ t.filter _ from hi)
        exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl (aIdx i), lt_of_not_ge hil, (ht hi).1⟩
      · intro i _ k _ hik
        exact Fin.ext (congrArg (fun x : Fin S.card => x.val) (e.injective hik))
    have hcount : (t.card : ℝ) ≤ 1 + ((inside j).card : ℝ) := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun i => a i ≤ l j)
      exact_mod_cast (show t.card ≤ 1 + (inside j).card by omega)
    have hsum : ∑ i ∈ t, p j i = r j - l j :=
      (Finset.sum_filter_ne_zero Finset.univ).trans (hrow j)
    have hcs : (∑ i ∈ t, p j i) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, (p j i) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsquares : (∑ i ∈ t, (p j i) ^ 2) ≤ ∑ i, (p j i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (p j i))
    rw [hsum] at hcs
    apply (div_le_iff₀ (by positivity : 0 < 1 + ((inside j).card : ℝ))).mpr
    rw [mul_comm]
    exact hcs.trans (mul_le_mul hcount hsquares (Finset.sum_nonneg (fun i _ => sq_nonneg (p j i)))
      (by positivity))
  have hcolSq (i : Fin (S.card - 1)) : ∑ j, (p j i) ^ 2 ≤ (b i - a i) ^ 2 := by
    have hcol : ∑ j, p j i ≤ b i - a i := sum_pieces_le (hab i) l r hdisj
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hnonneg j i)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => hnonneg j i)) hcol 2)
  calc
    (∑ j : ι, (r j - l j) ^ 2 / (1 + ((inside j).card : ℝ))) ≤
        ∑ j : ι, ∑ i, (p j i) ^ 2 := Finset.sum_le_sum (fun j _ => hrowSq j)
    _ = ∑ i, ∑ j : ι, (p j i) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, (b i - a i) ^ 2 := Finset.sum_le_sum (fun i _ => hcolSq i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun x : ℝ => x ^ 2) (Nat.cast_sub (habNat i)).symm

end GapShells

/-- Each controlled dyadic interval pays a fixed amount of gap energy.
No Sidon condition is needed for this part. -/
theorem edge {A : Finset ℕ} {n p J W K : ℕ} (size : A.card = n)
    (hp : p ∈ A) (least : ∀ a ∈ A, p ≤ a) (base : n ≤ W)
    (room : K*(W*2^J) < n^2)
    (thin : ∀ j < J, n * (A ∩ Ico p (p+2*(W*2^j))).card ≤ K*(W*2^j)) :
    J*n^2 ≤ (1+K^2) *
      ∑ i : Fin ((A+A).card-1),
        (((A+A).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((A+A).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2 := by
  let S := A + A
  have two : p+p ∈ S := mem_add.mpr ⟨p,hp,p,hp,rfl⟩
  have ne : S.Nonempty := ⟨_,two⟩
  let w := fun j : Fin J => W*2^j.val
  let l := fun j => ((p+p+w j : ℕ) : ℝ)
  let r := fun j => ((p+p+2*w j : ℕ) : ℝ)
  have hl (j) : (S.min' ne : ℝ) ≤ l j :=
    Nat.cast_le.mpr ((min'_le _ _ two).trans (Nat.le_add_right _ _))
  have hr (j) : r j ≤ (S.max' ne : ℝ) := by
    apply Nat.cast_le.mpr
    by_contra! h
    have sub : A ⊆ Ico p (p+2*w j) := by
      intro a ha
      have := le_max' S (a+p) (mem_add.mpr ⟨a,ha,p,hp,rfl⟩)
      exact mem_Ico.mpr ⟨least a ha,by omega⟩
    have small := thin j j.isLt
    rw [inter_eq_left.mpr sub,size,← sq] at small
    exact (not_lt_of_ge (small.trans (Nat.mul_le_mul_left K
      (Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide) j.isLt.le))))) room
  have hlr (j) : l j ≤ r j := Nat.cast_le.mpr (by omega)
  have ord {i j : Fin J} (h : i < j) : r i ≤ l j := by
    apply Nat.cast_le.mpr
    have key := Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i.val+1 ≤ j.val from h))
    rw [pow_succ,← mul_assoc] at key
    unfold w
    omega
  have sep : Pairwise fun i j => Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with g|g
    · exact Set.disjoint_left.mpr fun _ a b => (a.2.trans_le (ord g)).not_ge b.1.le
    · exact Set.disjoint_left.mpr fun _ a b => (b.2.trans_le (ord g)).not_ge a.1.le
  let T := fun j => S.filter fun x : ℕ => l j < (x : ℝ) ∧ (x : ℝ) < r j
  have part (j : Fin J) : (n : ℝ)^2 ≤ (1+(K:ℝ)^2) *
      ((r j-l j)^2 / (1 + ((T j).card : ℝ))) := by
    let B := A ∩ Ico p (p+2*w j)
    have sub : T j ⊆ (B ×ˢ B).image (fun t => t.1+t.2) := by
      intro x hx
      obtain ⟨hs,_,h⟩ := mem_filter.mp hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
      have h : a+b < p+p+2*w j := Nat.cast_lt.mp h
      have la := least _ ha
      have lb := least _ hb
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_inter.mpr ⟨ha,mem_Ico.mpr (by dsimp; omega)⟩,
        mem_inter.mpr ⟨hb,mem_Ico.mpr (by dsimp; omega)⟩⟩,rfl⟩
    have tc : (T j).card ≤ B.card^2 := by
      have k := (card_le_card sub).trans card_image_le
      rwa [card_product,← sq] at k
    have bound : n * B.card ≤ K*w j := thin j j.isLt
    have nw : n ≤ w j := base.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have v : n^2*(1+(T j).card) ≤ (1+K^2)*(w j)^2 := by
      nlinarith only [Nat.pow_le_pow_left nw 2,Nat.mul_le_mul_left (n^2) tc,
        Nat.pow_le_pow_left bound 2]
    have diff : r j - l j = (w j:ℝ) := by unfold r l; push_cast; ring
    rw [diff,← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast v)
  have agg := sum_le_sum (s:=univ) (fun j _ => part j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at agg
  have goal := agg.trans (mul_le_mul_of_nonneg_left
    (GapShells.sum_disjoint_shells_le S ne l r hl hr hlr sep) (by positivity))
  exact_mod_cast goal

/-- The left edge alone suffices. It may have outliers and the covering
sets may overlap. Each cover member is tested only at its own width h. -/
theorem covered_edge {A T : Finset ℕ} {n p J W C : ℕ} (size : A.card = n)
    (hp : p ∈ A) (least : ∀ a ∈ A, p ≤ a) (base : n ≤ W)
    (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (room : (1+I.card*(4*C))*(W*2^J) < n^2)
    (spill : n*T.card ≤ W)
    (cover : A ∩ Ico p (p+W*2^J) ⊆ T ∪ I.biUnion B)
    (test : ∀ i ∈ I, let m := (B i).card
      n ≤ C*m ∧ ∃ a D h e : ℕ, 0 < h ∧ B i ⊆ Icc a (a+D) ∧
        (∑ j ∈ range h, ∑ k ∈ range h,
          (((B i).image (· + j)) ∩ ((B i).image (· + k))).card) ≤ h*(m+h+e) ∧
        m^2*(m+e) + h*(D+4*h) ≤ h*(m^2+2*W)) :
    J*n^2 ≤ (1+(1+I.card*(4*C))^2) *
      ∑ i : Fin ((A+A).card-1),
        (((A+A).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((A+A).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2 := by
  apply edge size hp least base room
  intro j hj
  let w := W*2^j
  let V := Ico p (p+2*w)
  have low : W ≤ w := Nat.le_mul_of_pos_right _ (by positivity)
  have high : 2*w ≤ W*2^J := by
    have := Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide : 0<2) hj)
    rw [pow_succ,← mul_assoc] at this
    unfold w
    omega
  have one (i) (hi : i ∈ I) : n*(B i ∩ V).card ≤ 4*C*w := by
    obtain ⟨hc,a,D,h,e,hh,dom,hov,slack⟩ := test i hi
    have hit := window rfl hh dom hov p (2*w)
    have bound : (B i).card*(B i ∩ V).card ≤ 4*w := by
      apply Nat.le_of_mul_le_mul_left _ hh
      unfold V
      nlinarith only [hit,slack,Nat.mul_le_mul_left h low]
    exact (Nat.mul_le_mul_right _ hc).trans (by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left C bound).trans (le_of_eq (by ring)))
  have sub : A ∩ V ⊆ T ∪ I.biUnion (fun i => B i ∩ V) := by
    intro x hx
    obtain ⟨ha,hv⟩ := mem_inter.mp hx
    have hv' := mem_Ico.mp hv
    rcases mem_union.mp (cover (mem_inter.mpr ⟨ha,mem_Ico.mpr (by omega)⟩)) with ht|hb
    · exact mem_union_left _ ht
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hb,hv⟩⟩)
  have card := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  apply (Nat.mul_le_mul_left n card).trans
  rw [mul_add,mul_sum]
  have sum := sum_le_sum one
  rw [sum_const,smul_eq_mul] at sum
  exact (Nat.add_le_add (spill.trans low) sum).trans (le_of_eq (by unfold w; ring))

/-- A finite form of the extremal regime of Liu and Kapoor.
Choose any J satisfying the displayed strict inequality. -/
theorem tight {A : Finset ℕ} {p q n J : ℕ} (size : A.card = n) (pos : 0 < n)
    (sid : IsSidon (A : Set ℕ)) (hp : p ∈ A) (span : A ⊆ Icc p q)
    (room : 4*((q-p-n^2 + 3*(n*(n.sqrt+1)))*2^J) < n^2) :
    J*n^2 ≤ 17 *
      ∑ i : Fin ((A+A).card-1),
        (((A+A).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((A+A).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2 := by
  let h := n*(n.sqrt+1)
  let W := q-p-n^2 + 3*h
  have hn : n ≤ h := Nat.le_mul_of_pos_right _ (by omega)
  have hh : 0 < h := lt_of_lt_of_le pos hn
  have base : n ≤ W := by unfold W; omega
  apply edge size hp (fun _ ha => (mem_Icc.mp (span ha)).1) base room
  intro j hj
  have pq := (mem_Icc.mp (span hp)).2
  have dom : A ⊆ Icc p (p+(q-p)) := by rwa [Nat.add_sub_of_le pq]
  have hov := short_pairs sid h
  rw [size] at hov
  have hit := window (e:=0) size hh dom hov p (2*(W*2^j))
  have root : n ≤ (n.sqrt+1)^2 := (Nat.lt_succ_sqrt' n).le
  have cubic : n^2*n ≤ h^2 := by unfold h; rw [mul_pow]; exact Nat.mul_le_mul_left _ root
  have hw : q-p + 5*h ≤ n^2 + 2*(W*2^j) := by
    have := Nat.le_mul_of_pos_right W (by positivity : 0 < 2^j)
    unfold W at *
    omega
  apply Nat.le_of_mul_le_mul_left _ hh
  nlinarith only [cubic,hit,Nat.mul_le_mul_left h hw]

theorem wide {A : Finset ℕ} {p q n M : ℕ} (size : A.card = n) (pos : 0 < n)
    (hp : p ∈ A) (hq : q ∈ A) (big : (M.sqrt+1)*n^2 ≤ q-p) :
    M*n^2 ≤ ∑ i : Fin ((A+A).card-1),
        (((A+A).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((A+A).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2 := by
  let S := A + A
  have low : p+p ∈ S := mem_add.mpr ⟨p,hp,p,hp,rfl⟩
  have high : q+q ∈ S := mem_add.mpr ⟨q,hq,q,hq,rfl⟩
  have ne : S.Nonempty := ⟨_,low⟩
  have pq : p ≤ q := by
    have : 0 < (M.sqrt+1)*n^2 := by positivity
    omega
  let L := fun _ : Fin 1 => ((p+p:ℕ) : ℝ)
  let R := fun _ : Fin 1 => ((q+q:ℕ) : ℝ)
  have hs := GapShells.sum_disjoint_shells_le S ne L R
    (fun _ => Nat.cast_le.mpr (min'_le _ _ low)) (fun _ => Nat.cast_le.mpr (le_max' _ _ high))
    (fun _ => Nat.cast_le.mpr (by omega)) (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
  rw [Fin.sum_univ_one] at hs
  let T := S.filter fun x : ℕ => L 0 < (x : ℝ) ∧ (x : ℝ) < R 0
  have card : T.card ≤ n^2 := by
    have sub : T ⊆ (A ×ˢ A).image (fun t => t.1+t.2) := by
      intro x hx
      obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (mem_filter.mp hx).1
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩
    have := (card_le_card sub).trans card_image_le
    rwa [card_product,size,← sq] at this
  have bound : M*n^2*(1+T.card) ≤ (2*(q-p))^2 := by
    have cc : 1+T.card ≤ 4*n^2 := by nlinarith
    have rt : M ≤ (M.sqrt+1)^2 := (Nat.lt_succ_sqrt' M).le
    nlinarith only [Nat.mul_le_mul_left (M*n^2) cc,Nat.pow_le_pow_left big 2,
      Nat.mul_le_mul_right (n^4) rt]
  have d : R 0 - L 0 = ((2*(q-p):ℕ):ℝ) := by
    unfold R L
    rw [Nat.cast_mul,Nat.cast_sub pq]
    push_cast
    ring
  rw [d] at hs
  have lb : (M:ℝ)*n^2 ≤ ((2*(q-p):ℕ):ℝ)^2 / (1 + (T.card : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast bound)
  exact_mod_cast lb.trans hs

theorem saturate {A : Finset ℕ} {p q : ℕ} (sid : IsSidon (A : Set ℕ))
    (span : A ⊆ Icc p q) :
    ∃ B : Finset ℕ, A ⊆ B ∧ B ⊆ Icc p q ∧ IsSidon (B : Set ℕ) ∧
      ∀ C : Finset ℕ, B ⊆ C → C ⊆ Icc p q → IsSidon (C : Set ℕ) → C = B := by
  classical
  let F := (Icc p q).powerset.filter fun B => A ⊆ B ∧ IsSidon (B : Set ℕ)
  have mem : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr span,Subset.rfl,sid⟩
  obtain ⟨B,hB,best⟩ := exists_max_image F card ⟨_,mem⟩
  obtain ⟨dom,sub,good⟩ := mem_filter.mp hB
  refine ⟨B,sub,mem_powerset.mp dom,good,?_⟩
  intro C hBC hc hs
  exact (eq_of_subset_of_card_le hBC
    (best C (mem_filter.mpr ⟨mem_powerset.mpr hc,sub.trans hBC,hs⟩))).symm

/-- Consecutive pairs give a disjoint packing with no interior points. -/
theorem pack (S : Finset ℕ) {p q : ℕ} (span : S ⊆ Icc p q) :
    ∃ (k : ℕ) (l r : Fin k → ℕ),
      (∀ j, p ≤ l j ∧ l j ≤ r j ∧ r j ≤ q) ∧
      (∀ i j, i < j → r i ≤ l j) ∧
      (∀ i, ∀ x ∈ S, ¬ (l i < x ∧ x < r i)) ∧
      (∑ i : Fin (S.card-1),
        (((S.orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         (S.orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2)) = ∑ i, (r i-l i)^2 := by
  let e := S.orderIsoOfFin rfl
  let a := fun i : Fin (S.card-1) => (⟨i.val,by omega⟩ : Fin S.card)
  let b := fun i : Fin (S.card-1) => (⟨i.val+1,by omega⟩ : Fin S.card)
  refine ⟨S.card-1,fun i => (e (a i)).val,fun i => (e (b i)).val,?_,?_,?_,rfl⟩
  · intro j
    exact ⟨(mem_Icc.mp (span (e (a j)).property)).1,
      e.monotone (show a j ≤ b j from Fin.le_iff_val_le_val.mpr (Nat.le_succ _)),
      (mem_Icc.mp (span (e (b j)).property)).2⟩
  · intro i j h
    exact e.monotone (show b i ≤ a j from Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp h))
  · intro i x hx h
    let y : S := ⟨x,hx⟩
    have left := e.symm.strictMono (show e (a i) < y from h.1)
    have right := e.symm.strictMono (show y < e (b i) from h.2)
    rw [e.symm_apply_apply] at left right
    have hl := Fin.lt_def.mp left
    have hr := Fin.lt_def.mp right
    dsimp [a,b] at hl hr
    omega

/-- A packing principle for integer intervals. Established below from the
stronger real localization inequality. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (p q : ℕ), p ∈ S → q ∈ S →
    ∀ (k : ℕ) (l r : Fin k → ℕ),
      (∀ j, p ≤ l j ∧ l j ≤ r j ∧ r j ≤ q) →
      (∀ i j, i < j → r i ≤ l j) →
      (∀ i, ∀ x ∈ S, ¬ (l i < x ∧ x < r i)) →
      (∑ i, (r i-l i)^2) ≤ ∑ i : Fin (S.card-1),
        (((S.orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         (S.orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2)

/-- Remaining question without sorting or successive gaps. Only saturated sets
strictly outside the near-extremal range, with a crowded left endpoint. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ (B : Finset ℕ) (p q : ℕ),
    let n := B.card
    N ≤ n → p ∈ B → q ∈ B → B ⊆ Icc p q → IsSidon (B : Set ℕ) →
    (∀ C : Finset ℕ, B ⊆ C → C ⊆ Icc p q → IsSidon (C : Set ℕ) → C = B) →
    q-p < (M.sqrt+1)*n^2 →
    n^2 ≤ 4*((q-p-n^2 + 3*(n*(n.sqrt+1)))*2^(17*M)) →
    (∀ W : ℕ, n ≤ W → 4*(W*2^(17*M)) < n^2 →
      ∃ j < 17*M, 4*(W*2^j) < n * (B ∩ Ico p (p+2*(W*2^j))).card) →
    ∃ (k : ℕ) (l r : Fin k → ℕ),
      (∀ j, p+p ≤ l j ∧ l j ≤ r j ∧ r j ≤ q+q) ∧
      (∀ i j, i < j → r i ≤ l j) ∧
      (∀ i, ∀ a ∈ B, ∀ b ∈ B, ¬ (l i < a+b ∧ a+b < r i)) ∧
      M * (n*(n+1)/2) ≤ ∑ i, (r i-l i)^2

theorem packing_bound : H1 := by
  intro S p q hp hq k l r span ord empty
  let ne : S.Nonempty := ⟨_,hp⟩
  let L := fun i => (l i : ℝ)
  let R := fun i => (r i : ℝ)
  have hl (j) : (S.min' ne : ℝ) ≤ L j :=
    Nat.cast_le.mpr ((min'_le _ _ hp).trans (span j).1)
  have hr (j) : R j ≤ (S.max' ne : ℝ) :=
    Nat.cast_le.mpr ((span j).2.2.trans (le_max' _ _ hq))
  have hlr (j) : L j ≤ R j := Nat.cast_le.mpr (span j).2.1
  have sep : Pairwise fun i j => Disjoint (Set.Ioo (L i) (R i)) (Set.Ioo (L j) (R j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with g|g
    · have h' : R i ≤ L j := Nat.cast_le.mpr (ord i j g)
      exact Set.disjoint_left.mpr fun _ a b => (a.2.trans_le h').not_ge b.1.le
    · have h' : R j ≤ L i := Nat.cast_le.mpr (ord j i g)
      exact Set.disjoint_left.mpr fun _ a b => (b.2.trans_le h').not_ge a.1.le
  have eq (j) : (S.filter fun n : ℕ => L j < (n : ℝ) ∧ (n : ℝ) < R j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hn,h₁,h₂⟩ := mem_filter.mp hn
    exact empty j n hn ⟨Nat.cast_lt.mp h₁,Nat.cast_lt.mp h₂⟩
  have diff (j) : R j - L j = ((r j-l j : ℕ):ℝ) := (Nat.cast_sub (span j).2.1).symm
  have bound := GapShells.sum_disjoint_shells_le S ne L R hl hr hlr sep
  simp only [eq,diff,card_empty,Nat.cast_zero,add_zero,div_one] at bound
  exact_mod_cast bound

/-- Conversely, the empty-interval assertion follows from the original target
by taking the actual consecutive pairs. -/
theorem converse (h : OMA.R_Erdos153_erdos_153_R1.H2) : H2 := by
  intro M _
  obtain ⟨N,hn⟩ := h M
  refine ⟨N,?_⟩
  intro B p q n large _ _ span sid _ _ _ _
  have sub : B+B ⊆ Icc (p+p) (q+q) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    have := mem_Icc.mp (span ha)
    have := mem_Icc.mp (span hb)
    exact mem_Icc.mpr (by omega)
  obtain ⟨k,l,r,dom,ord,empty,eq⟩ := pack _ sub
  refine ⟨k,l,r,dom,ord,fun i a ha b hb =>
    empty i (a+b) (mem_add.mpr ⟨a,ha,b,hb,rfl⟩),?_⟩
  rw [← eq]
  exact hn n large B rfl sid

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R1.H2 := by
  intro transfer residual M
  by_cases zero : M = 0
  · subst M
    exact ⟨0,fun _ _ _ _ _ => by simp⟩
  obtain ⟨N,hN⟩ := residual M (Nat.pos_of_ne_zero zero)
  refine ⟨max N 1,?_⟩
  intro n hn A size sid
  have large := (le_max_left N 1).trans hn
  have pos := (le_max_right N 1).trans hn
  have ne : A.Nonempty := card_pos.mp (by omega)
  let p := A.min' ne
  let q := A.max' ne
  have hp : p ∈ A := A.min'_mem ne
  have hq : q ∈ A := A.max'_mem ne
  have span : A ⊆ Icc p q :=
    fun a ha => mem_Icc.mpr ⟨min'_le _ _ ha,le_max' _ _ ha⟩
  obtain ⟨B,sub,dom,good,sat⟩ := saturate sid span
  let m := B.card
  have nm : n ≤ m := size ▸ card_le_card sub
  have pm : 0 < m := by omega
  have convertEnergy (cost : ℕ) (h : 17*M*m^2 ≤ 17*cost) :
      M*(m*(m+1)/2) ≤ cost := by
    have bound : m*(m+1)/2 ≤ m^2 := Nat.div_le_of_le_mul (by nlinarith)
    apply (Nat.mul_le_mul_left M bound).trans
    rw [mul_assoc 17 M] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have low : p+p ∈ A+A := mem_add.mpr ⟨p,hp,p,hp,rfl⟩
  have high : q+q ∈ A+A := mem_add.mpr ⟨q,hq,q,hq,rfl⟩
  have monotone : M*(n*(n+1)/2) ≤ M*(m*(m+1)/2) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.mul_le_mul nm (by omega)))
  apply monotone.trans
  have all : A+A ⊆ B+B := add_subset_add sub sub
  have lift (h : M*(m*(m+1)/2) ≤ ∑ i : Fin ((B+B).card-1),
        (((B+B).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((B+B).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2) :
      M*(m*(m+1)/2) ≤ ∑ i : Fin ((A+A).card-1),
        (((A+A).orderIsoOfFin rfl ⟨i.val+1,by omega⟩ : ℕ) -
         ((A+A).orderIsoOfFin rfl ⟨i.val,by omega⟩ : ℕ))^2 := by
    have span' : B+B ⊆ Icc (p+p) (q+q) := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      have := mem_Icc.mp (dom ha)
      have := mem_Icc.mp (dom hb)
      exact mem_Icc.mpr (by omega)
    obtain ⟨k,l,r,d,o,e,eq⟩ := pack _ span'
    rw [eq] at h
    exact h.trans (transfer _ _ _ low high k l r d o (fun i x hx => e i x (all hx)))
  by_cases big : (M.sqrt+1)*m^2 ≤ q-p
  · apply lift
    apply convertEnergy
    have wideBound := wide (n:=m) rfl pm (sub hp) (sub hq) big
    rw [mul_assoc 17 M]
    exact Nat.mul_le_mul_left _ wideBound
  by_cases small : 4*((q-p-m^2+3*(m*(m.sqrt+1)))*2^(17*M)) < m^2
  · exact lift (convertEnergy _ (tight rfl pm good (sub hp) dom small))
  by_cases trouble : ∀ W : ℕ, m ≤ W → 4*(W*2^(17*M)) < m^2 →
      ∃ j < 17*M, 4*(W*2^j) < m * (B ∩ Ico p (p+2*(W*2^j))).card
  · obtain ⟨k,l,r,d,o,e,h⟩ := hN B p q (large.trans nm) (sub hp) (sub hq) dom good sat
      (lt_of_not_ge big) (le_of_not_gt small) trouble
    apply h.trans
    apply transfer _ _ _ low high k l r d o
    intro i x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (all hx)
    exact e i a ha b hb
  push Not at trouble
  obtain ⟨W,base,room,thin⟩ := trouble
  exact lift (convertEnergy _ (edge rfl (sub hp) (fun _ ha => (mem_Icc.mp (dom ha)).1)
    base room thin))

end OMA.R_Erdos153_erdos_153_R1_H2_R2
