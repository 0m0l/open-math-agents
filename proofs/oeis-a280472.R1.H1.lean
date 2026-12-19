import OMAReductions.R_oeis_a280472_R1

/-! Verification of Zhi-Wei Sun’s octagonal and strict-partition representations through 10000. Qing-Hu Hou previously checked positivity numerically through one billion (OEIS A280472). -/
namespace PartitionCheck
open Nat.Partition

def bounded (allow : ℕ → Bool) (n k : ℕ) : Finset n.Partition :=
  restricted n (fun i => i ≤ k ∧ allow i = true)

private theorem mem_bounded {allow n k} {p : n.Partition} :
    p ∈ bounded allow n k ↔ ∀ i ∈ p.parts, i ≤ k ∧ allow i = true := by
  simp [bounded, restricted]

private theorem skip (allow : ℕ → Bool) (n k : ℕ) :
    (bounded allow n (k+1)).filter (fun p => k+1 ∉ p.parts) = bounded allow n k := by
  ext p
  simp only [Finset.mem_filter, mem_bounded]
  constructor
  · rintro ⟨h,e⟩ i hi
    obtain ⟨hle,hallow⟩ := h i hi
    refine ⟨?_,hallow⟩
    by_contra! hlt
    have heq : i = k+1 := by omega
    exact e (heq ▸ hi)
  · intro h
    exact ⟨fun i hi => ⟨(h i hi).1.trans (by omega),(h i hi).2⟩,
      fun hi => (Nat.not_succ_le_self k) (h _ hi).1⟩

private theorem uses (allow : ℕ → Bool) (n k : ℕ) (hkn : k+1 ≤ n)
    (ha : allow (k+1) = true) :
    ((bounded allow n (k+1)).filter (fun p => k+1 ∈ p.parts)).card =
      (bounded allow (n-(k+1)) (k+1)).card := by
  let e := partitionWithPartEquiv (by omega : 1 ≤ k+1) hkn
  apply Finset.card_bij (fun p hp => e ⟨p,(Finset.mem_filter.mp hp).2⟩)
  · intro p hp
    apply mem_bounded.mpr
    intro i hi
    change i ∈ (partitionWithPartEquiv _ _ _).parts at hi
    rw [partitionWithPartEquiv_apply_parts] at hi
    exact (mem_bounded.mp (Finset.mem_filter.mp hp).1) i ((p.parts.erase_subset _) hi)
  · intro p hp q hq heq
    exact congrArg Subtype.val (e.injective heq)
  · intro q hq
    let p := e.symm q
    have hparts : p.val.parts = (k+1) ::ₘ q.parts := partitionWithPartEquiv_symm_apply_parts _ _ _
    have hp : p.val ∈ bounded allow n (k+1) := by
      apply mem_bounded.mpr
      intro i hi
      rw [hparts, Multiset.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨le_rfl,ha⟩
      · exact mem_bounded.mp hq i hi
    exact ⟨p.val,Finset.mem_filter.mpr ⟨hp,p.property⟩,e.apply_symm_apply _⟩

private theorem step (allow : ℕ → Bool) (n k : ℕ) :
    (bounded allow n (k+1)).card = (bounded allow n k).card +
      if k+1 ≤ n ∧ allow (k+1) = true then (bounded allow (n-(k+1)) (k+1)).card else 0 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := bounded allow n (k+1))
    (fun p => k+1 ∈ p.parts)
  rw [skip] at h
  split_ifs with yes
  · rw [uses allow n k yes.1 yes.2] at h
    omega
  · have empty : (bounded allow n (k+1)).filter (fun p => k+1 ∈ p.parts) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact yes ⟨le_of_mem_parts h₂,(mem_bounded.mp h₁ _ h₂).2⟩
    simpa [empty] using h.symm

private theorem base (allow : ℕ → Bool) (n : ℕ) :
    (bounded allow n 0).card = if n=0 then 1 else 0 := by
  cases n with
  | zero =>
    have h : bounded allow 0 0 = Finset.univ := by
      ext p
      simp [mem_bounded]
      exact Subsingleton.elim _ _
    simp [h]
  | succ n =>
    have h : bounded allow (n+1) 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he : p.parts=0 := Multiset.eq_zero_of_forall_notMem fun i hi =>
        Nat.not_lt_of_ge (mem_bounded.mp hp i hi).1 (p.parts_pos hi)
      have hs := p.parts_sum
      simp [he] at hs
    simp [h]

def count (allow : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => if n = 0 then 1 else 0
  | _+1, n, 0 => if n = 0 then 1 else 0
  | b+1, n, k+1 => count allow b n k +
      if k+1 ≤ n ∧ allow (k+1) = true then count allow b (n-(k+1)) (k+1) else 0

theorem correct (allow : ℕ → Bool) (b n k : ℕ) (h : n+k ≤ b) :
    (bounded allow n k).card = count allow b n k := by
  induction b generalizing n k with
  | zero =>
    obtain rfl : k=0 := by omega
    exact base allow n
  | succ b ih =>
    cases k with
    | zero => exact base allow n
    | succ k =>
      rw [count, step, ih n k (by omega)]
      split_ifs with yes
      · rw [ih _ _ (by omega)]
      · rfl


open Nat.Partition
theorem strict (n : ℕ) :
    (distincts n).card = count (fun i => decide (¬ Even i)) (n+n) n n := by
  have h : bounded (fun i => decide (¬ Even i)) n n = odds n := by
    ext p
    simp only [mem_bounded, odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    exact ⟨fun h i hi => (h i hi).2, fun h i hi => ⟨le_of_mem_parts hi,h i hi⟩⟩
  rw [← card_odds_eq_card_distincts, ← h]
  exact correct (fun i => decide (¬ Even i)) (n+n) n n le_rfl

end PartitionCheck

namespace OctagonalCoverage
open Finset Nat.Partition PartitionCheck
private def shifts (value : α → ℕ) (mask : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (mask <<< value x) ||| shifts value mask xs

private theorem shifts_sound {value : α → ℕ} {mask : ℕ} {n : ℕ} {xs : List α}
    (h : (shifts value mask xs).testBit n = true) :
    ∃ x ∈ xs, ∃ j, mask.testBit j = true ∧ n = value x+j := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx, hbit⟩ | h
    · exact ⟨x, List.mem_cons_self, n-value x, hbit, by omega⟩
    · obtain ⟨y, hy, j, hj, eq⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem x hy, j, hj, eq⟩

private def qValue (m : ℕ) := count (fun i => decide (¬ Even i)) (m+m) m m

private def oct₁ (x : ℕ) := x*(3*x-2)
private def oct₂ (y : ℕ) := y*(3*y+2)

private def mask₁ := shifts qValue 1 (List.range 44)
private def mask₂ := shifts oct₂ mask₁ (List.range 60)
private def total := shifts oct₁ mask₂ (List.range 60)
private theorem all_bits : ((total >>> 1) &&& (2^10000-1)) = 2^10000-1 := by
  decide +kernel

theorem witness (n : ℕ) (hn : 0 < n) (hn' : n ≤ 10000) :
    ∃ x y m : ℕ, x*(3*x-2)+y*(3*y+2)+(distincts m).card = n := by
  have h := congrArg (fun v : ℕ => v.testBit (n-1)) all_bits
  have hi : n-1 < 10000 := by omega
  have e : 1+(n-1)=n := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.and_true,Nat.testBit_shiftRight,e] at h
  obtain ⟨x,_,i,hi,hx⟩ := shifts_sound (xs:=List.range 60) h
  obtain ⟨y,_,j,hj,hy⟩ := shifts_sound (xs:=List.range 60) hi
  obtain ⟨m,_,k,hk,hm⟩ := shifts_sound (xs:=List.range 44) hj
  have hk' := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
  refine ⟨x,y,m,?_⟩
  rw [hx,hy,hm,hk',Nat.add_zero,strict]
  simp [oct₁,oct₂,qValue,Nat.add_assoc]

end OctagonalCoverage

namespace OctagonalCoverage
open OMA.S_oeis_a280472

/-- For fixed n, all three entries of a representation are at most n. -/
private theorem finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Icc 0 n).prod ((Set.finite_Icc 0 n).prod (Set.finite_Icc 0 n))).subset ?_
  rintro ⟨x,y,v⟩ ⟨_,e⟩
  have hx : x ≤ x*(3*x-2) := by
    cases x with
    | zero => simp
    | succ x => apply Nat.le_mul_of_pos_right; omega
  have hy : y ≤ y*(3*y+2) := Nat.le_mul_of_pos_right _ (by omega)
  change (0 ≤ x ∧ x ≤ n) ∧ (0 ≤ y ∧ y ≤ n) ∧ (0 ≤ v ∧ v ≤ n)
  change x*(3*x-2)+y*(3*y+2)+v=n at e
  omega

end OctagonalCoverage

theorem OMA.solution : OMA.R_oeis_a280472_R1.H1 := by
  intro n hn hN
  obtain ⟨x,y,m,h⟩ := OctagonalCoverage.witness n hn hN
  apply (Set.ncard_pos (OctagonalCoverage.finite_reps n)).mpr
  exact ⟨⟨x,y,OMA.S_oeis_a280472.q m⟩,⟨m,rfl⟩,h⟩
