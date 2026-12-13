import OMAStatements.S_oeis_a237685
import Mathlib.Tactic

/- Clark Kimberling, OEIS A237685. First proof #31891 and desk note #147088
   give the repeated-part argument and the extremal partition. -/
namespace OMA.S_oeis_a237685

open Multiset

private lemma mass (p : Multiset ℕ) : (mergeParts p).sum = p.sum := by
  change (∑ x ∈ p.toFinset, p.count x * x) = p.sum
  simp [Finset.sum_multiset_count]

/-- After i merges, every repeated part weighs at least 2^i times the initial minimum.
    In a collision, at most one contributing part could have been a singleton. -/
private lemma heavy {p : Multiset ℕ} {s : ℕ} (h : ∀ x ∈ p, s ≤ x) (i : ℕ) :
    ∀ y, 1 < (mergeParts^[i] p).count y → 2^i*s ≤ y := by
  induction i with
  | zero =>
    intro y hy
    simpa using h y (count_pos.mp (by simpa using (lt_trans Nat.zero_lt_one hy)))
  | succ i ih =>
    let q := mergeParts^[i] p
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    have hc : 1 < (q.toFinset.filter fun x => y = q.count x * x).card := by
      simpa only [mergeParts, count_map, q, Finset.card_def, Finset.filter_val, Multiset.toFinset_val] using hy
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    simp only [Finset.mem_filter, mem_toFinset] at ha hb
    have step (x : ℕ) (hm : x ∈ q) (he : y = q.count x * x) (hne : x ≠ y) :
        2^(i+1)*s ≤ y := by
      have hp := count_pos.mpr hm
      have hm2 : 1 < q.count x := by
        by_contra! hn
        have : q.count x = 1 := by omega
        simp_all
      rw [he, pow_succ, mul_right_comm]
      simpa only [Nat.mul_comm 2] using Nat.mul_le_mul hm2 (ih x hm2)
    by_cases e : a = y
    · exact step b hb.1 hb.2 (by omega)
    · exact step a ha.1 ha.2 e

private lemma lower {p : Multiset ℕ} {s d : ℕ} (h : ∀ x ∈ p, s ≤ x)
    (hne : p ≠ 0) (hd : hasDepth p d) : 2^d*s ≤ p.sum := by
  cases d with
  | zero =>
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hne
    simpa using (h x hx).trans (Multiset.le_sum_of_mem hx)
  | succ i =>
    have hd' := hd.2 i (by omega)
    simp only [nodup_iff_count_le_one, not_forall, not_le] at hd'
    obtain ⟨y, hy⟩ := hd'
    let q := mergeParts^[i] p
    obtain ⟨r,hr⟩ := exists_add_of_le (le_count_iff_replicate_le.mp hy)
    have hsum (j : ℕ) : (mergeParts^[j] p).sum = p.sum := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', mass, ih]
    have hs := heavy h i y hy
    change q = replicate 2 y + r at hr
    rw [← hsum i]
    change 2^(i+1)*s ≤ q.sum
    rw [hr, sum_add, sum_replicate, pow_succ]
    simp only [nsmul_eq_mul, Nat.cast_id]
    rw [mul_right_comm (2^i) 2 s]
    omega

/-- Reverse the first merge: replace a distinguished part 2x by x,x.
    The remaining parts are distinct and at least 2x. -/
private lemma witness (d : ℕ) (x : ℕ) (hx : 0 < x) :
    ∃ t : Finset ℕ, (∀ z ∈ t, x ≤ z) ∧
      (x ::ₘ t.val).sum = 2^d*x ∧ hasDepth (x ::ₘ t.val) d := by
  induction d generalizing x with
  | zero => exact ⟨∅, by simp, by simp, by simp [hasDepth]⟩
  | succ d ih =>
    obtain ⟨t,ht,hs,hd⟩ := ih (2*x) (by omega)
    have hn : x ∉ t := fun h => by have := ht x h; omega
    refine ⟨insert x t, ?_, ?_, ?_⟩
    · simpa [Finset.forall_mem_insert] using fun z hz => (show x ≤ 2*x by omega).trans (ht z hz)
    · simp only [Finset.insert_val_of_notMem hn, sum_cons, pow_succ] at hs ⊢
      nlinarith
    · rw [Finset.insert_val_of_notMem hn]
      have hm : mergeParts (x ::ₘ x ::ₘ t.val) = (2*x) ::ₘ t.val := by
        simp only [mergeParts, dedup_cons_of_mem (mem_cons_self x _),
          dedup_cons_of_notMem hn, dedup_eq_self.mpr t.nodup, map_cons]
        have hz : t.val.count x = 0 := count_eq_zero_of_notMem hn
        simp only [count_cons_self, hz, Nat.reduceAdd]
        congr 1
        conv_rhs => rw [← Multiset.map_id t.val]
        apply Multiset.map_congr rfl
        intro y hy
        have hxy : y ≠ x := fun e => hn (e ▸ hy)
        simp [hxy, nodup_iff_count_eq_one.mp t.nodup y hy]
      refine ⟨by simpa only [Function.iterate_succ_apply, hm] using hd.1, ?_⟩
      intro i hi
      cases i with
      | zero => simp
      | succ i => simpa only [Function.iterate_succ_apply, hm] using hd.2 i (by omega)

/-- With parts restricted to be at least s, the least possible mass at depth d is s·2^d. -/
theorem leastMass (d s : ℕ) (hs : 0 < s) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ p : Nat.Partition n,
      (∀ x ∈ p.parts, s ≤ x) ∧ hasDepth p.parts d} (2^d*s) := by
  obtain ⟨t,ht,hm,hd⟩ := witness d s hs
  have hmin : ∀ x ∈ s ::ₘ t.val, s ≤ x := by simpa [Multiset.mem_cons] using ht
  refine ⟨⟨by positivity, ⟨⟨s ::ₘ t.val, fun h => hs.trans_le (hmin _ h), hm⟩,
    hmin, hd⟩⟩, ?_⟩
  rintro n ⟨hn,p,hp,hd⟩
  have hne : p.parts ≠ 0 := fun e => by simp [← p.parts_sum, e] at hn
  simpa [p.parts_sum] using lower hp hne hd

end OMA.S_oeis_a237685

open OMA.S_oeis_a237685 in
theorem OMA.solution : type_of% @OMA.S_oeis_a237685.main := by
  intro d
  have h (n : ℕ) (p : Nat.Partition n) : (∀ x ∈ p.parts, 1 ≤ x) ↔ True :=
    iff_true_intro fun _ hx => p.parts_pos hx
  simpa only [h, true_and, mul_one] using leastMass d 1 (by decide)
