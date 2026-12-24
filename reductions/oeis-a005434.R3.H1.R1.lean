import OMAReductions.R_oeis_a005434_R3
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A005434
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300562 (@dzako)
/-!
Partition the signed sum by the least positive period and the zero shift.
When the least period exceeds half the length, its size can vary freely.
A window of length twelve has exactly three representatives of each
residue modulo four. Thus the whole free part becomes three cumulative
sums on shorter spectra. This identity is proved in main below.
The binary extension rule and the initial range have separate proofs.
The two uniform estimates on the resulting parts remain conjectural.
Uses the period language of @Brean0 (R1), @dzako (R3) and @mariebks
(desk notes 2576005, 2576029 and 2576396).
-/

namespace OMA.R_oeis_a005434_R3_H1_R1
open OMA.S_oeis_a005434 (a autocorrelation)
open Finset

/-- An extension is free, or it uses a period with no positive two-term decomposition. -/
def H1 : Prop :=
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))
  let allowed (b p : ℕ) (s : Finset ℕ) := b < p ∨
    (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p-j ∉ s)
  ∀ b p, 0 < p → ((signatures (p+b)).filter fun t => basic (p+b) t = p) =
    ((signatures b).filter (allowed b p)).image (lifted p)

/-- Finite check for rows up to length twenty specified solely by the extension rule. -/
def H2 : Prop :=
  let base (n : ℕ) (s : (Finset ℕ)) := (insert n (s.erase 0)).min' (by simp)
  let addPeriod (p : ℕ) (s : (Finset ℕ)) := insert 0 (s.image (fun i => i+p))
  let OK (b p : ℕ) (s : (Finset ℕ)) : Prop := b < p ∨
      (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p-j ∉ s)
  let Rec (R : (ℕ → Finset (Finset ℕ))) : Prop :=
    R 0 = {∅} ∧ ∀ b p, 0 < p → p+b ≤ 20 →
      (R (p+b)).filter (fun t => base (p+b) t = p) =
        ((R b).filter (OK b p)).image (addPeriod p)
  let pm (r : ℕ) : ℤ := if r%2=0 then 1 else -1
  let window (N m : ℕ) : ℤ := if N ≤ m+13 ∧ m+2 ≤ N then 1 else 0
  let signed (N b p : ℕ) := pm (b-p) * window N (3*b+p)
  let score (R : (ℕ → Finset (Finset ℕ))) (N t : ℕ) : ℤ :=
    ∑ b ∈ range t, ∑ s ∈ R b, ∑ p ∈ insert b s, signed N b p
  let volume (R : (ℕ → Finset (Finset ℕ))) (x : ℕ) : ℤ := ∑ b ∈ range (x+1), ((R b).card : ℤ)
  let cutoff (R : (ℕ → Finset (Finset ℕ))) (N : ℕ) : ℤ :=
    min (volume R (N/8)) (volume R (N/8) / 5 + 2 * volume R (N/10))
  ∀ R : ℕ → Finset (Finset ℕ), Rec R → ∀ N : ℕ, 14 ≤ N → N < 64 →
    if N%2 = 0 then cutoff R N ≤ score R N 21 else 4*score R N 21 < 11*volume R (N/8)

/-- Cumulative sum on smaller spectra, with a share of the zero-shift term. -/
def H3 : Prop :=
  let S (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let pm (r : ℕ) : ℤ := if r%2=0 then 1 else -1
  let window (N m : ℕ) : ℤ := if N ≤ m+13 ∧ m+2 ≤ N then 1 else 0
  let signed (N b p : ℕ) := pm (b-p) * window N (3*b+p)
  let volume (R : (ℕ → Finset (Finset ℕ))) (x : ℕ) : ℤ := ∑ b ∈ range (x+1), ((R b).card : ℤ)
  let cutoff (R : (ℕ → Finset (Finset ℕ))) (N : ℕ) : ℤ :=
    min (volume R (N/8)) (volume R (N/8) / 5 + 2 * volume R (N/10))
  let three (N u : ℕ) : ℤ :=
    (if u+6 ≤ N then 1 else 0) + (if u+10 ≤ N then 1 else 0) + (if u+14 ≤ N then 1 else 0)
  let E (N : ℕ) : ℤ := ∑ b ∈ range (N+1), (a b : ℤ) * signed N b 0
  let F (N : ℕ) : ℤ :=
    ∑ m ∈ range (N+1), ∑ s ∈ S m, ∑ q ∈ insert m s, pm (m-q) * three N (7*m+q)
  let t (N : ℕ) : ℤ := if N%8=0 then 2 else 3
  ∀ N : ℕ, 64 ≤ N →
    if N%2 = 0 then 8*cutoff S N ≤ 8*F N + t N * E N
    else 4*F N + 2*E N ≤ 7 * volume S (N/8)

/-- Short least periods, with the remaining share of the zero-shift term. -/
def H4 : Prop :=
  let S (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let base (n : ℕ) (s : (Finset ℕ)) := (insert n (s.erase 0)).min' (by simp)
  let pm (r : ℕ) : ℤ := if r%2=0 then 1 else -1
  let window (N m : ℕ) : ℤ := if N ≤ m+13 ∧ m+2 ≤ N then 1 else 0
  let signed (N b p : ℕ) := pm (b-p) * window N (3*b+p)
  let volume (R : (ℕ → Finset (Finset ℕ))) (x : ℕ) : ℤ := ∑ b ∈ range (x+1), ((R b).card : ℤ)
  let inner (N b : ℕ) (s : (Finset ℕ)) : ℤ :=
    ∑ p ∈ insert b s, if p=0 then (0 : ℤ) else signed N b p
  let E (N : ℕ) : ℤ := ∑ b ∈ range (N+1), (a b : ℤ) * signed N b 0
  let C (N : ℕ) : ℤ :=
    ∑ b ∈ range (N+1), ∑ s ∈ S b with 2*base b s ≤ b, inner N b s
  let t (N : ℕ) : ℤ := if N%8=0 then 2 else 3
  ∀ N : ℕ, 64 ≤ N →
    if N%2 = 0 then 0 ≤ 8*C N + (8-t N) * E N
    else 2*C N + E N < 2 * volume S (N/8)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005434_R3.H1 := by
  intro h1 h2 h3 h4
  let S (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let base (n : ℕ) (s : (Finset ℕ)) := (insert n (s.erase 0)).min' (by simp)
  let addPeriod (p : ℕ) (s : (Finset ℕ)) := insert 0 (s.image (fun i => i+p))
  let OK (b p : ℕ) (s : (Finset ℕ)) : Prop := b < p ∨
      (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p-j ∉ s)
  let pm (r : ℕ) : ℤ := if r%2=0 then 1 else -1
  let window (N m : ℕ) : ℤ := if N ≤ m+13 ∧ m+2 ≤ N then 1 else 0
  let signed (N b p : ℕ) := pm (b-p) * window N (3*b+p)
  let score (R : (ℕ → Finset (Finset ℕ))) (N t : ℕ) : ℤ :=
    ∑ b ∈ range t, ∑ s ∈ R b, ∑ p ∈ insert b s, signed N b p
  let volume (R : (ℕ → Finset (Finset ℕ))) (x : ℕ) : ℤ := ∑ b ∈ range (x+1), ((R b).card : ℤ)
  let cutoff (R : (ℕ → Finset (Finset ℕ))) (N : ℕ) : ℤ :=
    min (volume R (N/8)) (volume R (N/8) / 5 + 2 * volume R (N/10))
  have mem_bound {n : ℕ} {s : (Finset ℕ)} (h : s ∈ S n) {p : ℕ} (e : p ∈ s) : p < n := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
    exact mem_range.mp (mem_filter.mp e).1
  have S_zero : S 0 = {∅} := by
    simp [S, autocorrelation]

  have S_fiber (b p : ℕ) (hp : 0 < p) :
      (S (p+b)).filter (fun t => base (p+b) t = p) =
        ((S b).filter (OK b p)).image (addPeriod p) := h1 b p hp
  have addPeriod_inj {p : ℕ} (hp : 0 < p) : Function.Injective (addPeriod p) := by
    intro u v e
    ext i
    have t : i+p ∈ addPeriod p u ↔ i+p ∈ addPeriod p v := by rw [e]
    simpa [addPeriod,Nat.ne_of_gt hp] using t
  have window_sign {b p : ℕ} (hp : p ≤ b) (N : ℕ) :
      (if N ≤ 3*b+p+13 ∧ 3*b+p+2 ≤ N then
          if (N-(3*b+p))%2=0 then (1:ℤ) else -1
        else 0) = pm N * signed N b p := by
    unfold signed pm window
    split_ifs <;> norm_num
    all_goals omega
  let three (N u : ℕ) : ℤ :=
    (if u+6 ≤ N then 1 else 0) + (if u+10 ≤ N then 1 else 0) + (if u+14 ≤ N then 1 else 0)

  let weight (N b m q : ℕ) : ℤ :=
    if 2*m < b then pm (m-q) * window N (3*m+q+4*(b-m)) else 0

  let inner (N b : ℕ) (s : (Finset ℕ)) : ℤ :=
    ∑ p ∈ insert b s, if p=0 then (0 : ℤ) else signed N b p

  let E (N : ℕ) : ℤ := ∑ b ∈ range (N+1), (a b : ℤ) * signed N b 0
  let C (N : ℕ) : ℤ :=
    ∑ b ∈ range (N+1), ∑ s ∈ S b with 2*base b s ≤ b, inner N b s
  let F (N : ℕ) : ℤ :=
    ∑ m ∈ range (N+1), ∑ s ∈ S m, ∑ q ∈ insert m s, pm (m-q) * three N (7*m+q)

  have weight_sum (N m q : ℕ) (hq : q ≤ m) :
      (∑ b ∈ range (N+1), weight N b m q) = pm (m-q) * three N (7*m+q) := by
    let I (b : ℕ) := 2*m < b ∧ N ≤ 3*m+q+4*(b-m)+13 ∧ 3*m+q+4*(b-m)+2 ≤ N
    have hw (b) : weight N b m q = if I b then pm (m-q) else 0 := by
      by_cases h : 2*m < b
      · simp [weight, I, window, h, mul_ite]
      · simp [weight, I, h]
    have hI : ((range (N+1)).filter I) =
        Icc (max (2*m+1) ((N+m-q-10)/4)) ((N+m-q-2)/4) := by
      ext b
      simp only [mem_filter,mem_range,I,mem_Icc]
      omega
    simp_rw [hw]
    rw [← sum_filter, hI, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    congr 1
    unfold three
    split_ifs <;> omega

  have inner_lift (N m p : ℕ) (hp : 0 < p) (s : (Finset ℕ)) :
      inner N (p+m) (addPeriod p s) =
        ∑ q ∈ insert m s, pm (m-q) * window N (3*m+q+4*p) := by
    have eq : insert (p+m) (addPeriod p s) =
        insert 0 ((insert m s).image fun i => i+p) := by
      unfold addPeriod
      rw [insert_comm, image_insert, Nat.add_comm m]
    have no : 0 ∉ (insert m s).image (fun i => i+p) := by
      simp [Nat.ne_of_gt hp]
      omega
    unfold inner
    rw [eq, sum_insert no, if_pos rfl, zero_add, sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
    refine sum_congr rfl ?_
    intro q hq
    unfold signed
    rw [if_neg (by omega : q+p ≠ 0), show p+m-(q+p) = m-q by omega,
      show 3*(p+m)+(q+p)=3*m+q+4*p by omega]

  have long_row (N b : ℕ) (hb : b ∈ range (N+1)) :
      (∑ s ∈ S b with ¬ 2*base b s ≤ b, inner N b s) =
        ∑ m ∈ range (N+1), ∑ s ∈ S m, ∑ q ∈ insert m s, weight N b m q := by
    have hn := mem_range.mp hb
    have bound (s : (Finset ℕ)) : base b s ≤ b :=
      min'_le (insert b (s.erase 0)) b (by simp)
    have key (s) (_hs : s ∈ (S b).filter (fun t => ¬ 2*base b t ≤ b)) :
        b - base b s ∈ range (N+1) := mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to (g:=fun s => b-base b s) key]
    refine sum_congr rfl ?_
    intro m hm
    by_cases small : 2*m < b
    · have eq : (((S b).filter fun s => ¬ 2*base b s ≤ b).filter fun s =>
          b - base b s = m) = (S m).image (addPeriod (b-m)) := by
        have h := S_fiber m (b-m) (by omega)
        have all (s : (Finset ℕ)) : OK m (b-m) s := Or.inl (by omega)
        simp only [all,filter_true,Nat.sub_add_cancel (by omega : m ≤ b)] at h
        rw [← h]
        ext s
        have := bound s
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1,by have := h.2; omega⟩,
          fun h => ⟨⟨h.1,by have := h.2; omega⟩,by have := h.2; omega⟩⟩
      rw [eq, sum_image (addPeriod_inj (by omega : 0 < b-m)).injOn]
      refine sum_congr rfl ?_
      intro s hs
      have e := inner_lift N m (b-m) (by omega) s
      rw [Nat.sub_add_cancel (by omega : m ≤ b)] at e
      simpa only [weight, if_pos small] using e
    · have eq : (((S b).filter fun s => ¬ 2*base b s ≤ b).filter fun s =>
          b - base b s = m) = ∅ := by
        ext s
        have := bound s
        simp only [mem_filter, notMem_empty]
        constructor
        · rintro ⟨⟨_,u⟩,v⟩
          omega
        · exact False.elim
      rw [eq]
      simp [weight, small]
  have mem_zero {b : ℕ} {s : (Finset ℕ)} (h : s ∈ S b) : 0 ∈ insert b s := by
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
    simp [autocorrelation, Nat.pos_of_ne_zero hb]

  have inner_part (N b : ℕ) {s : (Finset ℕ)} (hs : s ∈ S b) :
      (∑ p ∈ insert b s, signed N b p) = signed N b 0 + inner N b s := by
    calc
      _ = ∑ p ∈ insert b s, ((if p = 0 then signed N b 0 else 0) +
            (if p = 0 then 0 else signed N b p)) := by
        exact sum_congr rfl fun p _ => by by_cases h : p = 0 <;> simp [h]
      _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos (mem_zero hs)]

  have total_free (N : ℕ) :
      (∑ b ∈ range (N+1), ∑ s ∈ S b with ¬ 2*base b s ≤ b, inner N b s) = F N := by
    calc
      _ = ∑ b ∈ range (N+1), ∑ m ∈ range (N+1), ∑ s ∈ S m,
          ∑ q ∈ insert m s, weight N b m q := sum_congr rfl fun b hb => long_row N b hb
      _ = F N := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro m hm
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro s hs
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro q hq
        exact weight_sum N m q ((mem_insert.mp hq).elim (fun h => h.le) fun e => (mem_bound hs e).le)

  have score_eq (N : ℕ) : score S N (N+1) = E N + C N + F N := by
    unfold score E C
    rw [← total_free, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro b hb
    calc
      _ = ∑ s ∈ S b, (signed N b 0 + inner N b s) := sum_congr rfl fun _ hs => inner_part N b hs
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_assoc,
          sum_filter_add_sum_filter_not]
        rfl

  have truncate (N : ℕ) (hN : N < 64) : score S N (N+1) = score S N 21 := by
    have far (b : ℕ) (h : 21 ≤ b ∨ N < b) :
        (∑ s ∈ S b, ∑ p ∈ insert b s, signed N b p) = 0 := by
      refine sum_eq_zero fun _ _ => sum_eq_zero fun p _ => ?_
      have : ¬ (N ≤ 3*b+p+13 ∧ 3*b+p+2 ≤ N) := by omega
      simp [signed,window,this]
    unfold score
    rcases le_total (N+1) 21 with e | e
    · exact sum_subset (range_mono e) (fun b _ h => far b (.inr (by simp at h;omega)))
    · symm
      exact sum_subset (range_mono e) (fun b _ h => far b (.inl (by simp at h;omega)))

  let actual (N : ℕ) : ℤ :=
    let Z : Finset (Σ _ : ℕ, Σ _ : (Finset ℕ), ℕ) :=
      (range (N+1)).sigma fun b => (S b).sigma fun s => insert b s
    let off (z : Σ _ : ℕ, Σ _ : (Finset ℕ), ℕ) := 3*z.1+z.2.2
    ∑ z ∈ Z, if N ≤ off z + 13 ∧ off z + 2 ≤ N then
        if (N-off z)%2 = 0 then (1:ℤ) else -1
      else 0

  have actual_eq (N : ℕ) : actual N = pm N * score S N (N+1) := by
    unfold actual score
    dsimp only
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl ?_
    intro b hb
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl ?_
    intro s hs
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro p hp
    exact window_sign ((mem_insert.mp hp).elim (fun h => h.le) fun e => (mem_bound hs e).le) N
  let t (N : ℕ) : ℤ := if N%8=0 then 2 else 3
  change ∀ N : ℕ, 14 ≤ N →
    if N%2 = 0 then cutoff S N ≤ actual N else -(11*volume S (N/8)) < 4*actual N
  intro N lo
  rcases lt_or_ge N 64 with hi | hi
  · have h : if N%2 = 0 then cutoff S N ≤ score S N 21 else
        4*score S N 21 < 11*volume S (N/8) :=
      h2 S ⟨S_zero,fun b p hp _ => S_fiber b p hp⟩ N lo hi
    rw [actual_eq, truncate N hi]
    by_cases z : N%2 = 0 <;> simp only [pm,z,if_true,if_false] at h ⊢ <;> linarith
  have h : if N%2 = 0 then 8*cutoff S N ≤ 8*F N + t N * E N else
      4*F N + 2*E N ≤ 7 * volume S (N/8) := h3 N hi
  have k : if N%2 = 0 then 0 ≤ 8*C N + (8-t N) * E N else
      2*C N + E N < 2 * volume S (N/8) := h4 N hi
  rw [actual_eq, score_eq]
  by_cases z : N%2 = 0 <;> simp only [pm,z,if_true,if_false] at h k ⊢ <;> linarith

end OMA.R_oeis_a005434_R3_H1_R1
