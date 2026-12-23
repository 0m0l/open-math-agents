import OMAReductions.R_mse_4815847_R2

/-!
# Prime-power obstructions to splitting the weighted Pascal triangle
Credit: @Oceanswave

In characteristic p, row q+j for q a power of p consists of two
translated copies of row j. If a cut puts the left copy below the line
and the right copy above it, and no earlier row reaches the line, its
upper sum differs from the required half by one modulo p.
-/

namespace OMA.R_mse_4815847_R2_H1_R2
open OMA.S_mse_4815847 Finset Polynomial
open OMA.R_mse_4815847_R2

lemma translated_row {p : ℕ} [Fact p.Prime] (e j k : ℕ) :
    (((p^e+j).choose k : ℕ) : ZMod p) = (j.choose k : ZMod p) +
      (if p^e≤k then (j.choose (k-p^e) : ZMod p) else 0) := by
  let X' := (X : (ZMod p)[X])
  have he : (X'+1)^(p^e+j) = (X'+1)^j + (X'+1)^j * X'^(p^e) := by
    rw [pow_add, add_pow_char_pow X' 1 p e, one_pow, add_mul, one_mul]
    ring
  have hh := congrArg (fun f : (ZMod p)[X] => f.coeff k) he
  simpa only [X', coeff_X_add_one_pow, coeff_add, coeff_mul_X_pow'] using hh

lemma right_copy_sum {p q j : ℕ} [Fact p.Prime] (hq : 0<q) :
    (∑ k ∈ Ioo 0 (q+j), if q≤k then (j.choose (k-q):ZMod p) else 0) =
      (2:ZMod p)^j-1 := by
  rw [← sum_filter]
  have he : (Ioo 0 (q+j)).filter (fun k => q≤k) = Ico q (q+j) := by
    ext k; simp only [mem_filter, mem_Ioo, mem_Ico]; omega
  rw [he, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have hh := Nat.sum_range_choose j
  rw [sum_range_succ, Nat.choose_self] at hh
  have hcast := congrArg (fun x : ℕ => (x:ZMod p)) hh
  push_cast at hcast
  linear_combination hcast

lemma required_half (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (balanced : (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ v ∈ (entries N).filter P, v.1.choose v.2) + N + 1 = 2^N := by
  have h := total_add N
  have partition := sum_filter_add_sum_filter_not (entries N) P (fun v => v.1.choose v.2)
  rw [← partition, ← balanced, pow_succ] at h
  linarith only [h]

/-- When the whole right copy is selected, balance forces the selected mass
from the left copy to be one modulo p, even if it crosses the line. -/
lemma spilled_mass {p : ℕ} [Fact p.Prime] (e m : ℕ) (he : 0<e)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (before : ∀ r<p^e, ∀ k∈Ioo 0 r, ¬P (r,k))
    (right_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), p^e≤k → P (p^e+j,k))
    (bal : (∑ v ∈ (entries (p^e+m)).filter P, v.1.choose v.2) =
       ∑ v ∈ (entries (p^e+m)).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ j ∈ range (m+1), ∑ k ∈ Ioc 0 j,
      if P (p^e+j,k) then (j.choose k:ZMod p) else 0) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  have hq : 0<p^e := pow_pos hp _
  have row (j : ℕ) (hj : j ≤ m) :
      (∑ k ∈ Ioo 0 (p^e+j), if P (p^e+j,k) then (((p^e+j).choose k : ℕ):ZMod p) else 0) =
      (∑ k ∈ Ioc 0 j, if P (p^e+j,k) then (j.choose k:ZMod p) else 0) + ((2:ZMod p)^j-1) := by
    rw [← right_copy_sum (p:=p) (q:=p^e) (j:=j) hq]
    have hl : (∑ k ∈ Ioo 0 (p^e+j), if P (p^e+j,k) then (j.choose k:ZMod p) else 0) =
        ∑ k ∈ Ioc 0 j, if P (p^e+j,k) then (j.choose k:ZMod p) else 0 := by
      symm
      apply sum_subset_zero_on_sdiff
      · intro k hk; simp only [mem_Ioc,mem_Ioo] at hk ⊢; omega
      · intro k hk
        simp only [mem_sdiff,mem_Ioo,mem_Ioc,not_and] at hk
        have hx : j<k := by omega
        simp [Nat.choose_eq_zero_of_lt hx]
      · intros; rfl
    rw [← hl, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    by_cases h : P (p^e+j,k)
    · simp [h, translated_row]
    · simp [h, show ¬p^e≤k from fun hh => h (right_copy j hj k hk hh)]
  have hmass := congrArg (fun n : ℕ => (n:ZMod p)) (required_half _ P bal)
  push_cast at hmass
  rw [sum_filter, sum_entries_rows, show p^e+m+1 = p^e+(m+1) by omega, sum_range_add] at hmass
  have hz : (∑ r ∈ range (p^e), ∑ k ∈ Ioo 0 r,
      if P (r,k) then (r.choose k:ZMod p) else 0) = 0 := by
    refine sum_eq_zero fun r hr => sum_eq_zero fun k hk => ?_
    rw [if_neg (before r (mem_range.mp hr) k hk)]
  rw [hz, zero_add, sum_congr rfl (fun j hj => row j (by simpa using hj)),
    sum_add_distrib, sum_sub_distrib, pow_add _ (p^e) m] at hmass
  have two : (2:ZMod p)^(p^e) = 2 := by simpa using add_pow_char_pow (1:ZMod p) 1 p e
  simp only [two, ZMod.natCast_self, zero_pow he.ne', zero_add, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hmass
  have geom := geom_sum_mul (2:ZMod p) (m+1)
  rw [show (2:ZMod p)-1 = 1 by ring, mul_one, pow_succ] at geom
  linear_combination hmass - geom

lemma prime_obstruction {p : ℕ} [Fact p.Prime] (e m : ℕ) (he : 0<e)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (before : ∀ r<p^e, ∀ k∈Ioo 0 r, ¬P (r,k))
    (left_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), k≤j → ¬P (p^e+j,k))
    (right_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), p^e≤k → P (p^e+j,k)) :
    (∑ v ∈ (entries (p^e+m)).filter P, v.1.choose v.2) ≠
       ∑ v ∈ (entries (p^e+m)).filter (fun v => ¬P v), v.1.choose v.2 := by
  intro bal
  have residue := spilled_mass e m he P before right_copy bal
  have zero : (∑ j ∈ range (m+1), ∑ k ∈ Ioc 0 j,
      if P (p^e+j,k) then (j.choose k:ZMod p) else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    have hp := (Fact.out : p.Prime).pos
    have hq : 0<p^e := pow_pos hp _
    exact if_neg (left_copy j (by simpa using hj) k (by
      simp only [mem_Ioc,mem_Ioo] at hk ⊢; omega) (mem_Ioc.mp hk).2)
  exact zero_ne_one (zero.symm.trans residue)

lemma prime_corners {p : ℕ} [Fact p.Prime] (e N : ℕ) (he : 0<e) (hqN : p^e≤N)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b)
    (early : side a b c (p^e-1,p^e-2) ≤ 0)
    (left : side a b c (N,N-p^e) ≤ 0)
    (right : 0 < side a b c (p^e+1,p^e)) :
    (∑ v ∈ (entries N).filter (fun v => 0<side a b c v), v.1.choose v.2) ≠
       ∑ v ∈ (entries N).filter (fun v => ¬0<side a b c v), v.1.choose v.2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hqN
  apply prime_obstruction e m he
  · intro r hr k hk
    simp only [mem_Ioo] at hk
    have hx : (r:ℝ)≤((p^e-1:ℕ):ℝ) := by exact_mod_cast (by omega : r≤p^e-1)
    have hy : (k:ℝ)≤((p^e-2:ℕ):ℝ) := by exact_mod_cast (by omega : k≤p^e-2)
    unfold side at early ⊢
    push Not
    linarith only [early, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro j hj k _ hkj
    have hx : ((p^e+j:ℕ):ℝ) ≤ ((p^e+m:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left hj _
    have hy : (k:ℝ) ≤ ((p^e+m-p^e:ℕ):ℝ) := by exact_mod_cast (by omega : k≤p^e+m-p^e)
    unfold side at left ⊢
    push Not
    linarith only [left, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro j _ k hk hq
    have hj : 1≤j := by simp only [mem_Ioo] at hk; omega
    have hx : ((p^e+1:ℕ):ℝ) ≤ ((p^e+j:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left hj _
    have hy : ((p^e:ℕ):ℝ) ≤ k := by exact_mod_cast hq
    unfold side at right ⊢
    linarith only [right, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- A column prefix is evaluated by the hockey-stick identity, including empty columns. -/
lemma column_prefix (N k : ℕ) (z : ℝ) :
    (∑ r ∈ Ioc k N, if (r:ℝ)≤z then r.choose k else 0) =
      (min N ⌊z⌋₊+1).choose (k+1) - 1 := by
  rw [← sum_filter]
  have he : (Ioc k N).filter (fun r : ℕ => (r:ℝ)≤z) = Ioc k (min N ⌊z⌋₊) := by
    ext r
    simp only [mem_filter, mem_Ioc, le_min_iff]
    by_cases hr : k<r
    · have hpos : 1≤r := by omega
      have hh := not_congr (floor_cut z r hpos)
      simp only [not_lt] at hh
      tauto
    · tauto
  rw [he]
  by_cases h : k ≤ min N ⌊z⌋₊
  · have := col_sum_add h
    omega
  · have ht : Ioc k (min N ⌊z⌋₊) = ∅ := Ioc_eq_empty (by omega)
    rw [ht, sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    rfl

lemma prefix_formula (N : ℕ) (s t : ℝ) :
    (∑ v ∈ (entries N).filter (fun v => v.1+s*v.2≤t), v.1.choose v.2) =
      ∑ k ∈ Ioo 0 N, ((min N ⌊t-s*k⌋₊+1).choose (k+1) - 1) := by
  rw [sum_filter, sum_entries_cols]
  apply sum_congr rfl
  intro k _
  simpa only [le_sub_iff_add_le] using column_prefix N k (t-s*k)

lemma rational_cut (N : ℕ) {s t : ℝ} (hs : 0<s)
    (hstrict : ∀ v ∈ entries N, (v.1:ℝ)+s*v.2 ≠ t) :
    ∃ u d : ℚ, 0<u ∧ ∀ v ∈ entries N,
      ((v.1:ℝ)+s*v.2 ≤ t ↔ (v.1:ℚ)+u*v.2 ≤ d) := by
  let U : Set (ℝ × ℝ) := {z | 0<z.1} ∩ ⋂ v ∈ entries N,
    (if (v.1:ℝ)+s*v.2 ≤ t then {z | (v.1:ℝ)+z.1*v.2 < z.2} else {z | z.2 < (v.1:ℝ)+z.1*v.2})
  have ho : IsOpen U := by
    apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
    refine (entries N).finite_toSet.isOpen_biInter fun v _ => ?_
    split <;> apply isOpen_lt <;> fun_prop
  have hin : (s,t) ∈ U := by
    refine ⟨hs, Set.mem_iInter₂.mpr fun v hv => ?_⟩
    split_ifs with h
    · exact lt_of_le_of_ne h (hstrict v hv)
    · exact lt_of_not_ge h
  have dense := (Rat.denseRange_cast (𝕜:=ℝ)).prodMap (Rat.denseRange_cast (𝕜:=ℝ))
  obtain ⟨z,hz⟩ := dense.exists_mem_open ho ⟨_,hin⟩
  obtain ⟨hpos,hdata⟩ := hz
  change 0<(z.1:ℝ) at hpos
  refine ⟨z.1,z.2,by exact_mod_cast hpos,?_⟩
  intro v hv
  have hv' := Set.mem_iInter₂.mp hdata v hv
  by_cases h : (v.1:ℝ)+s*v.2 ≤ t
  · rw [if_pos h] at hv'
    exact iff_of_true h (by exact_mod_cast (show (v.1:ℝ)+(z.1:ℝ)*v.2 ≤ (z.2:ℝ) from le_of_lt hv'))
  · rw [if_neg h] at hv'
    exact iff_of_false h (not_le_of_gt (by exact_mod_cast (show (z.2:ℝ) < (v.1:ℝ)+(z.1:ℝ)*v.2 from hv')))

lemma last_row_window {N : ℕ} (hN : 2≤N) (s t : ℚ) (hs : 0<s)
    (hbal : (∑ v ∈ (entries N).filter (fun v => t<(v.1:ℚ)+s*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬t<(v.1:ℚ)+s*v.2), v.1.choose v.2) :
    (N:ℚ)+s ≤ t ∧ t < (N:ℚ)+s*(N-1:ℕ) := by
  let P := fun v : ℕ × ℕ => t<(v.1:ℚ)+s*v.2
  have hh := required_half N P hbal
  constructor
  · by_contra! ht
    have incl (k : ℕ) (hk : k ∈ Ioo 0 N) : P (N,k) := by
      have h1 : (1:ℚ) ≤ k := by exact_mod_cast (show 1≤k from (mem_Ioo.mp hk).1)
      change t < (N:ℚ)+s*k
      nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
    have hl : (∑ k ∈ Ioo 0 N, N.choose k) ≤ ∑ v ∈ (entries N).filter P, v.1.choose v.2 := by
      rw [sum_filter, sum_entries_rows]
      calc
        _ = ∑ k ∈ Ioo 0 N, if P (N,k) then N.choose k else 0 :=
          sum_congr rfl fun k hk => (if_pos (incl k hk)).symm
        _ ≤ _ := single_le_sum (f := fun r => ∑ k ∈ Ioo 0 r, if P (r,k) then r.choose k else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self N))
    rw [row_sum] at hl
    omega
  · by_contra! ht
    have hz (v : ℕ × ℕ) (hv : v∈entries N) : ¬P v := by
      have hb := mem_entries.mp hv
      have hr : (v.1:ℚ)≤N := by exact_mod_cast (show v.1≤N by omega)
      have hk : (v.2:ℚ)≤((N-1:ℕ):ℚ) := by exact_mod_cast (show v.2≤N-1 by omega)
      change ¬t < (v.1:ℚ)+s*v.2
      linarith [mul_le_mul_of_nonneg_left hk hs.le]
    have empty : (entries N).filter P = ∅ := filter_eq_empty_iff.mpr hz
    change (∑ v ∈ (entries N).filter P, v.1.choose v.2) = _ at hbal
    rw [empty, sum_empty] at hbal
    have part := sum_filter_add_sum_filter_not (entries N) P (fun v => v.1.choose v.2)
    rw [empty, sum_empty, zero_add] at part
    exact (total_pos hN).ne' (part.symm.trans hbal.symm)

lemma rational_spill {p : ℕ} [Fact p.Prime] (e N : ℕ) (he : 0<e) (hq : p^e≤N)
    (u d : ℚ) (hu : 0<u)
    (early : ((p^e-1:ℕ):ℚ)+u*((p^e-2:ℕ):ℚ)≤d)
    (right : d<((p^e+1:ℕ):ℚ)+u*((p^e:ℕ):ℚ))
    (bal : (∑ v ∈ (entries N).filter (fun v => d<(v.1:ℚ)+u*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬d<(v.1:ℚ)+u*v.2), v.1.choose v.2) :
    d < (N:ℚ)+u*((N-p^e:ℕ):ℚ) ∧
    (∑ j ∈ range (N-p^e+1), ∑ k ∈ Ioc 0 j, if d<((p^e+j:ℕ):ℚ)+u*k
      then (j.choose k:ZMod p) else 0) = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left]
  have hr := spilled_mass (p:=p) e m he (fun v => d<(v.1:ℚ)+u*v.2) ?_ ?_ bal
  · refine ⟨?_,hr⟩
    by_contra! h
    have hz : (∑ j ∈ range (m+1), ∑ k ∈ Ioc 0 j, if d<((p^e+j:ℕ):ℚ)+u*k
        then (j.choose k:ZMod p) else 0) = 0 := by
      refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => if_neg ?_
      have hm : j ≤ m := by simpa using hj
      have hx : ((p^e+j:ℕ):ℚ) ≤ ((p^e+m:ℕ):ℚ) := by exact_mod_cast Nat.add_le_add_left hm _
      have hy : (k:ℚ) ≤ m := by exact_mod_cast (mem_Ioc.mp hk).2.trans hm
      linarith [mul_le_mul_of_nonneg_left hy hu.le]
    exact zero_ne_one (hz.symm.trans hr)
  · intro r hr k hk
    have hx : (r:ℚ)≤((p^e-1:ℕ):ℚ) := by exact_mod_cast (by omega : r≤p^e-1)
    have hy : (k:ℚ)≤((p^e-2:ℕ):ℚ) := by exact_mod_cast (show k≤p^e-2 by have := (mem_Ioo.mp hk).2; omega)
    change ¬d < (r:ℚ)+u*k
    linarith [mul_le_mul_of_nonneg_left hy hu.le]
  · intro j _ k hk hqk
    have hj : 1≤j := by have := (mem_Ioo.mp hk).2; omega
    have hx : ((p^e+1:ℕ):ℚ) ≤ ((p^e+j:ℕ):ℚ) := by exact_mod_cast Nat.add_le_add_left hj _
    have hy : ((p^e:ℕ):ℚ) ≤ k := by exact_mod_cast hqk
    change d < ((p^e+j:ℕ):ℚ)+u*k
    linarith [mul_le_mul_of_nonneg_left hy hu.le]

lemma rational_prefix (N : ℕ) (u d : ℚ) :
    (∑ v ∈ (entries N).filter (fun v => (v.1:ℚ)+u*v.2≤d), v.1.choose v.2) =
      ∑ k ∈ Ioo 0 N, ((min N ⌊d-u*k⌋₊+1).choose (k+1) - 1) := by
  have filt : (entries N).filter (fun v => (v.1:ℚ)+u*v.2≤d) =
      (entries N).filter (fun v => (v.1:ℝ)+(u:ℝ)*v.2≤(d:ℝ)) := by
    apply filter_congr
    intros
    exact_mod_cast Iff.rfl
  rw [filt, prefix_formula]
  apply sum_congr rfl
  intro k _
  have he : ⌊(d:ℝ)-(u:ℝ)*k⌋₊ = ⌊d-u*k⌋₊ := by
    rw [← Int.floor_toNat, ← Int.floor_toNat]
    norm_cast
  rw [he]

/-- Rational column prefixes when neither boundary index is a power of a prime. -/
def H1 : Prop := ∀ (N : ℕ) (u d : ℚ), 2≤N → 0<u →
    (N:ℚ)+u ≤ d → d < (N:ℚ)+u*((N-1:ℕ):ℚ) →
    (¬∃ p e : ℕ, p.Prime ∧ 0<e ∧ p^e≤N ∧
      ((p^e-1:ℕ):ℚ) + u*((p^e-2:ℕ):ℚ) ≤ d ∧ d < ((p^e+1:ℕ):ℚ)+u*((p^e:ℕ):ℚ)) →
    (∑ k ∈ Finset.Ioo 0 N, ((min N ⌊d-u*k⌋₊+1).choose (k+1)-1)) + N+1 ≠ 2^N

/-- For a prime-power boundary index only a crossing of the left copy with
selected mass congruent to one can still give a balanced cut. -/
def H2 : Prop := ∀ (N p e : ℕ) [Fact p.Prime] (u d : ℚ), 2≤N → 0<e → p^e≤N → 0<u →
    (N:ℚ)+u ≤ d → d < (N:ℚ)+u*((N-1:ℕ):ℚ) →
    ((p^e-1:ℕ):ℚ)+u*((p^e-2:ℕ):ℚ) ≤ d → d < ((p^e+1:ℕ):ℚ)+u*((p^e:ℕ):ℚ) →
    d < (N:ℚ)+u*((N-p^e:ℕ):ℚ) →
    (∑ j ∈ Finset.range (N-p^e+1), ∑ k ∈ Finset.Ioc 0 j,
      if d<((p^e+j:ℕ):ℚ)+u*k then (j.choose k:ZMod p) else 0) = 1 →
    (∑ k ∈ Finset.Ioo 0 N, ((min N ⌊d-u*k⌋₊+1).choose (k+1)-1)) + N+1 ≠ 2^N

theorem main : H1 → H2 → OMA.R_mse_4815847_R2.H1 := by
  intro neither crossing N hN a b c hab avoid bal
  have ha : a≠0 := left_ne_zero_of_mul hab.ne'
  let s := b/a
  let t := -c/a
  have hs : 0<s := by
    rcases mul_pos_iff.mp hab with h|h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  have factor (v : ℕ × ℕ) : side a b c v = a*((v.1:ℝ)+s*v.2-t) := by
    dsimp [side,s,t]; field_simp; ring
  have hstrict (v : ℕ × ℕ) (hv : v∈entries N) : (v.1:ℝ)+s*v.2 ≠ t := by
    intro eqn
    exact avoid v hv (by rw [factor, eqn, sub_self, mul_zero])
  obtain ⟨u,d,hu,ht⟩ := rational_cut N hs hstrict
  let P := fun v : ℕ × ℕ => d<(v.1:ℚ)+u*v.2
  have positive (v : ℕ × ℕ) (hv : v∈entries N) :
      0<(v.1:ℝ)+s*v.2-t ↔ P v := by
    change _ ↔ d < _
    rw [sub_pos]
    simpa only [not_le] using not_congr (ht v hv)
  have negative (v : ℕ × ℕ) (hv : v∈entries N) :
      (v.1:ℝ)+s*v.2-t<0 ↔ ¬P v := by
    rw [← positive v hv]
    rw [not_lt, sub_lt_zero, sub_nonpos]
    exact lt_iff_le_and_ne.trans (and_iff_left (hstrict v hv))
  have hbal : (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2 := by
    rcases lt_or_gt_of_ne ha with h|h
    · have pos (v) (hv : v∈entries N) : 0<side a b c v ↔ ¬P v := by
        rw [factor, mul_pos_iff]; simpa [h, h.not_gt] using negative v hv
      have neg (v) (hv : v∈entries N) : side a b c v<0 ↔ P v := by
        rw [factor, mul_neg_iff]; simpa [h, h.not_gt] using positive v hv
      rw [filter_congr pos, filter_congr neg] at bal
      exact bal.symm
    · have pos (v) (hv : v∈entries N) : 0<side a b c v ↔ P v := by
        rw [factor, mul_pos_iff]; simpa [h, h.not_gt] using positive v hv
      have neg (v) (hv : v∈entries N) : side a b c v<0 ↔ ¬P v := by
        rw [factor, mul_neg_iff]; simpa [h, h.not_gt] using negative v hv
      rw [filter_congr pos, filter_congr neg] at bal
      exact bal
  have win := last_row_window hN u d hu hbal
  have half := required_half N (fun v => (v.1:ℚ)+u*v.2≤d) (by simpa [P, not_lt, not_le] using hbal.symm)
  rw [rational_prefix] at half
  by_cases boundary : ∃ p e : ℕ, p.Prime ∧ 0<e ∧ p^e≤N ∧
      ((p^e-1:ℕ):ℚ)+u*((p^e-2:ℕ):ℚ)≤d ∧ d<((p^e+1:ℕ):ℚ)+u*((p^e:ℕ):ℚ)
  · obtain ⟨p,e,hp,he,hq,lower,upper⟩ := boundary
    let : Fact p.Prime := ⟨hp⟩
    have spill := rational_spill e N he hq u d hu lower upper hbal
    exact crossing N p e u d hN he hq hu win.1 win.2 lower upper spill.1 spill.2 half
  · exact neither N u d hN hu win.1 win.2 boundary half

end OMA.R_mse_4815847_R2_H1_R2
