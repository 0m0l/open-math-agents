import OMAReductions.R_mo_479342_R1_H2_R1

-- Proof of mo-479342.R1.H2.R1.H1. Credit: @wanghaozong88.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225466 (@sunidhiashtekar).
-- Uses: #1804190.

/-!
Finite case of @sunidhiashtekar's counting method (desk note 1804190).
Build an exact table of restricted partition numbers up to 340, checking every
entry against the first-column recurrence in the kernel. For each excess j,
subdivide the row interval as needed: on [l,h] use the smaller cap l-r in
the positive term and the larger cap h-r+1 in the term being subtracted.
-/
namespace PartitionCertificate

private abbrev partAtMost (n k : ℕ) :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)).card

private theorem cap_unrestricted (n k : ℕ) (hk : n ≤ k) :
    partAtMost n k = Fintype.card (Nat.Partition n) :=
  PartitionRows.unrestricted n k hk

private theorem cap_step (t k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
    (partAtMost t k : ℤ) - partAtMost t (k-1) = partAtMost (t-k) k :=
  PartitionRows.adjacent_first_column t k hk hkt

open PartitionRows Finset

/-- A table satisfying the first-column recurrence gives the actual restricted counts,
including small caps and upper-right entries outside the recurrence triangle. -/
theorem table_correct (B : ℕ) (f : ℕ → ℕ → ℕ)
    (hz : ∀ t ≤ B, f t 0 = if t = 0 then 1 else 0)
    (hs : ∀ k < B, ∀ t ≤ B, f t (k+1) = f t k +
      if k+1 ≤ t then f (t-(k+1)) (k+1) else 0) :
    ∀ k ≤ B, ∀ t ≤ B, f t k = partAtMost t k := by
  intro k hk
  induction k with
  | zero =>
    intro t ht
    rw [hz t ht]
    by_cases h : t = 0
    · subst t
      simp [cap_unrestricted]
    · rw [if_neg h]
      symm
      unfold partAtMost
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro p _ hp
      have he := Multiset.card_eq_zero.mp (show p.parts.card=0 by omega)
      have hsum := p.parts_sum
      simp [he] at hsum
      omega
  | succ k ih =>
    intro t
    induction t using Nat.strong_induction_on with
    | h t iht =>
      intro ht
      rw [hs k (by omega) t ht, ih (by omega) t ht]
      by_cases hkt : k+1 ≤ t
      · rw [if_pos hkt, iht _ (by omega) (by omega)]
        have h := cap_step t (k+1) (by omega) hkt
        rw [Nat.add_sub_cancel] at h
        omega
      · rw [if_neg hkt, add_zero, cap_unrestricted t k (by omega), cap_unrestricted t (k+1) (by omega)]

/-- Pack all t-counts in base 2^width. No trust is placed in the construction:
the Boolean checks use only its extracted digits and the recurrence above. -/
def packedRow (width B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let step := width*(k+1)
    let geo := ((1 <<< (step*(B/(k+1)+1)))-1) / ((1 <<< step)-1)
    ((packedRow width B k)*geo) % (1 <<< (width*(B+1)))

def digit (width row t : ℕ) : ℕ := (row >>> (width*t)) % (1 <<< width)

def checkRow (width B k : ℕ) : Bool :=
  let prev := packedRow width B k
  let curr := packedRow width B (k+1)
  (List.range (B+1)).all (fun t => digit width curr t ==
    digit width prev t + (if k+1 ≤ t then digit width curr (t-(k+1)) else 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem all_table_rows : (List.range 340).all (checkRow 80 340) = true := by decide +kernel

open Finset PartitionRows

def value (t k : ℕ) : ℕ := digit 80 (packedRow 80 340 k) t

theorem value_correct (t k : ℕ) (ht : t ≤ 340) (hk : k ≤ 340) :
    value t k = partAtMost t k := by
  apply table_correct 340 value _ _ k hk t ht
  · intro i hi
    have hb : (List.range 341).all (fun u => value u 0 == (if u = 0 then 1 else 0)) = true := by
      decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hb) i (List.mem_range.mpr (by omega)))
  · intro b hb i hi
    have hr := List.all_eq_true.mp all_table_rows b (List.mem_range.mpr hb)
    exact of_decide_eq_true ((List.all_eq_true.mp hr) i (List.mem_range.mpr (by omega)))

def spanTest (j l h : ℕ) : Bool :=
  decide (0 ≤ ∑ r ∈ range (j+1), (value (j-r) 340 : ℤ) *
    (if r=0 then 1 else (value (2*r) (l-r) : ℤ) - value (2*r-1) (h-r+1)))

def cover (j : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, h => spanTest j l h
  | fuel+1, l, h => spanTest j l h ||
      (cover j fuel l ((l+h)/2) && cover j fuel ((l+h)/2+1) h)

private def boxAt (j : ℕ) : Bool := if j < 2 then true else cover j 9 (j+1) (2*j-1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_0 :
    (List.range 16).all (fun i => boxAt (0+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_16 :
    (List.range 16).all (fun i => boxAt (16+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_32 :
    (List.range 16).all (fun i => boxAt (32+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_48 :
    (List.range 16).all (fun i => boxAt (48+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_64 :
    (List.range 16).all (fun i => boxAt (64+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_80 :
    (List.range 16).all (fun i => boxAt (80+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_96 :
    (List.range 16).all (fun i => boxAt (96+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_112 :
    (List.range 16).all (fun i => boxAt (112+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_128 :
    (List.range 16).all (fun i => boxAt (128+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_144 :
    (List.range 16).all (fun i => boxAt (144+i)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert_160 :
    (List.range 11).all (fun i => boxAt (160+i)) = true := by decide +kernel

private theorem all_small_boxes : (List.range 171).all boxAt = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have bound := List.mem_range.mp hj
  by_cases h0 : j < 16
  · have he := List.all_eq_true.mp cert_0 (j-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(j-0)=j by omega] using he
  by_cases h16 : j < 32
  · have he := List.all_eq_true.mp cert_16 (j-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(j-16)=j by omega] using he
  by_cases h32 : j < 48
  · have he := List.all_eq_true.mp cert_32 (j-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(j-32)=j by omega] using he
  by_cases h48 : j < 64
  · have he := List.all_eq_true.mp cert_48 (j-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(j-48)=j by omega] using he
  by_cases h64 : j < 80
  · have he := List.all_eq_true.mp cert_64 (j-64) (List.mem_range.mpr (by omega))
    simpa only [show 64+(j-64)=j by omega] using he
  by_cases h80 : j < 96
  · have he := List.all_eq_true.mp cert_80 (j-80) (List.mem_range.mpr (by omega))
    simpa only [show 80+(j-80)=j by omega] using he
  by_cases h96 : j < 112
  · have he := List.all_eq_true.mp cert_96 (j-96) (List.mem_range.mpr (by omega))
    simpa only [show 96+(j-96)=j by omega] using he
  by_cases h112 : j < 128
  · have he := List.all_eq_true.mp cert_112 (j-112) (List.mem_range.mpr (by omega))
    simpa only [show 112+(j-112)=j by omega] using he
  by_cases h128 : j < 144
  · have he := List.all_eq_true.mp cert_128 (j-128) (List.mem_range.mpr (by omega))
    simpa only [show 128+(j-128)=j by omega] using he
  by_cases h144 : j < 160
  · have he := List.all_eq_true.mp cert_144 (j-144) (List.mem_range.mpr (by omega))
    simpa only [show 144+(j-144)=j by omega] using he
  have he := List.all_eq_true.mp cert_160 (j-160) (List.mem_range.mpr (by omega))
  simpa only [show 160+(j-160)=j by omega] using he

open Finset PartitionRows

private theorem cover_contains (j fuel n l h : ℕ) (hl : l ≤ n) (hh : n ≤ h)
    (hc : cover j fuel l h = true) :
    ∃ a b, l ≤ a ∧ a ≤ n ∧ n ≤ b ∧ b ≤ h ∧ spanTest j a b = true := by
  induction fuel generalizing l h with
  | zero => exact ⟨l,h,le_rfl,hl,hh,le_rfl,hc⟩
  | succ fuel ih =>
    change (_ || (_ && _)) = true at hc
    rcases Bool.or_eq_true_iff.mp hc with done|split
    · exact ⟨l,h,le_rfl,hl,hh,le_rfl,done⟩
    · obtain ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp split
      by_cases half : n ≤ (l+h)/2
      · obtain ⟨a,b,ha,han,hn,hb,he⟩ := ih l _ hl half hc₁
        exact ⟨a,b,ha,han,hn,by omega,he⟩
      · obtain ⟨a,b,ha,han,hn,hb,he⟩ := ih _ h (by omega) hh hc₂
        exact ⟨a,b,by omega,han,hn,hb,he⟩

private theorem cap_mono (t : ℕ) {a b : ℕ} (h : a ≤ b) :
    partAtMost t a ≤ partAtMost t b := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.trans h⟩

theorem finite_pos_of_boxes (certificate :
    (List.range 171).all (fun j => if j < 2 then true else cover j 9 (j+1) (2*j-1)) = true)
    (j n : ℕ) (hj : j ≤ 170) (hjn : j < n) (hnj : n < 2*j) :
    0 ≤ ∑ r ∈ range (j+1), (Fintype.card (Nat.Partition (j-r)) : ℤ) *
      (if r = 0 then 1 else
        (partAtMost (2*r) (n-r) : ℤ) - partAtMost (2*r-1) (n-r+1)) := by
  have hc := List.all_eq_true.mp certificate j (List.mem_range.mpr (by omega))
  simp only [if_neg (by omega : ¬j < 2)] at hc
  obtain ⟨a,b,hja,han,hnb,hbj,hab⟩ :=
    cover_contains j 9 n (j+1) (2*j-1) (by omega) (by omega) hc
  apply (of_decide_eq_true hab).trans
  apply sum_le_sum
  intro r hmem
  have hr := mem_range.mp hmem
  rw [value_correct (j-r) 340 (by omega) le_rfl, cap_unrestricted _ _ (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs with hz
  · rfl
  · rw [value_correct (2*r) (a-r) (by omega) (by omega),
        value_correct (2*r-1) (b-r+1) (by omega) (by omega)]
    apply sub_le_sub
    · exact_mod_cast cap_mono (2*r) (show a-r ≤ n-r by omega)
    · exact_mod_cast cap_mono (2*r-1) (show n-r+1 ≤ b-r+1 by omega)

end PartitionCertificate

theorem OMA.solution : OMA.R_mo_479342_R1_H2_R1.H1 := by
  intro j n hj hjn hnj
  exact PartitionCertificate.finite_pos_of_boxes PartitionCertificate.all_small_boxes j n hj hjn hnj
