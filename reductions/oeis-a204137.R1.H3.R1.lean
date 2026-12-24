import OMAReductions.R_oeis_a204137_R1

/-!
# Absolute-difference triangles: interval certificates and alternative prime choices

Changing the last input changes any entry on its antidiagonal by
at most the same amount. Hence a repeat at BOTH ends of an interval
can certify every intermediate candidate at once. We also check the
first occurrence of 4 and reduce the general problem to two finite estimates
on admissible extensions, without requiring that a particular
prime is the least one. The argument bounds the number of gaps
at a fixed horizon, not just the set of permanent omissions.
-/

-- Credit: @Falcury
namespace OMA.R_oeis_a204137_R1_H3_R1

open OMA.S_oeis_a204137
open OMA.R_oeis_a204137_R1
open Finset

/-- Along the new antidiagonal, each operation folds the current
value about a fixed entry of the preceding antidiagonal. -/
lemma fold_step (L : List ℕ) (u r c : ℕ) (h : r+c = L.length) :
    tab (fun i => (L++[u]).getD i 0) r c =
      Nat.rec (motive := fun _ => ℕ) u
        (fun j x => Int.natAbs ((tab (fun i => L.getD i 0) j (L.length-1-j) : ℤ) - x)) r := by
  have old (a b : ℕ) (lt : a+b < L.length) :
      tab (fun i => (L++[u]).getD i 0) a b = tab (fun i => L.getD i 0) a b := by
    induction a generalizing b with
    | zero => exact List.getD_append L [u] 0 b (by omega)
    | succ a ih =>
      simp only [tab]
      rw [ih b (by omega),ih (b+1) (by omega)]
  induction r generalizing c with
  | zero =>
    rw [show c = L.length by omega]
    simp [tab,List.getD_eq_getElem?_getD]
  | succ r ih =>
    rw [tab,old r c (by omega),ih (c+1) (by omega)]
    rw [show c = L.length-1-r by omega]

/-- Endpoints suffice for a repeated value at two levels of a fold:
a nonexpanding map of the line fixing both endpoints fixes the interval. -/
lemma reject_band (L : List ℕ) (a b r c : ℕ) (ht : r+c = L.length)
    (hr : 0 < r)
    (ha : tab (fun i => (L++[a]).getD i 0) r c = a)
    (hb : tab (fun i => (L++[b]).getD i 0) r c = b)
    (p : ℕ) (lo : a ≤ p) (hi : p ≤ b) : ¬ Valid (L++[p]) := by
  let f (u j : ℕ) := Nat.rec (motive := fun _ => ℕ) u
    (fun k x => Int.natAbs ((tab (fun i => L.getD i 0) k (L.length-1-k) : ℤ) - x)) j
  have lip (u v j : ℕ) (uv : u ≤ v) :
      f u j + u ≤ f v j + v ∧ f v j + u ≤ f u j + v := by
    induction j with
    | zero => change u+u ≤ v+v ∧ v+u ≤ u+v; omega
    | succ j ih =>
      let y : ℤ := tab (fun i => L.getD i 0) j (L.length-1-j)
      change (y - (f u j : ℤ)).natAbs + u ≤ (y - (f v j : ℤ)).natAbs + v ∧
        (y - (f v j : ℤ)).natAbs + u ≤ (y - (f u j : ℤ)).natAbs + v
      omega
  have fa : f a r = a := (fold_step L a r c ht).symm.trans ha
  have fb : f b r = b := (fold_step L b r c ht).symm.trans hb
  have e : f p r = p := by
    have := lip a p r lo
    have := lip p b r hi
    omega
  intro valid
  have eq : tab (fun i => (L++[p]).getD i 0) r c =
      tab (fun i => (L++[p]).getD i 0) 0 L.length := by
    rw [fold_step L p r c ht,fold_step L p 0 L.length (by omega)]
    exact e
  have := (valid.2 r c 0 L.length (by simp [ht]) (by simp) eq).1
  omega

/-- A finite certificate. Separate the last antidiagonal test so a
rejected candidate can be discarded without checking old pairs again. -/
lemma checked (L : List ℕ) (n p : ℕ) (hp : p.Prime)
    (len : L.length = n) (prior : rowList n = L)
    (ok :
      let t := tab (fun i => (L++[p]).getD i 0)
      ∀ a b : Fin (n+1), a.val + b.val ≤ n →
        0 < t a b ∧ ((t a b).Prime ↔ a.val = 0) ∧
        ∀ x y : Fin (n+1), x.val + y.val ≤ n →
          t a b = t x y → a.val = x.val ∧ b.val = y.val)
    (reject : ∀ q : Fin p, q.val.Prime →
      let t := tab (fun i => (L++[q.val]).getD i 0)
      ¬ (∀ a : Fin (n+1), let z := t a (n-a.val)
          0 < z ∧ (z.Prime ↔ a.val = 0) ∧
          ∀ x y : Fin (n+1), x.val + y.val ≤ n →
            z = t x y → a.val = x.val ∧ n-a.val = y.val)) :
    rowList (n+1) = L++[p] := by
  have v : Valid (L++[p]) := by
    constructor
    · intro a b h
      simp only [List.length_append,List.length_cons,List.length_nil,len] at h
      have hh := ok ⟨a,by omega⟩ ⟨b,by omega⟩ (by dsimp; omega)
      exact ⟨hh.1,hh.2.1⟩
    · intro a b x y h k
      simp only [List.length_append,List.length_cons,List.length_nil,len] at h k
      exact (ok ⟨a,by omega⟩ ⟨b,by omega⟩ (by dsimp; omega)).2.2
        ⟨x,by omega⟩ ⟨y,by omega⟩ (by dsimp; omega)
  let A := {q : ℕ | q.Prime ∧ Valid (L++[q])}
  have pm : p ∈ A := ⟨hp,v⟩
  have e : sInf A = p := by
    refine le_antisymm (Nat.sInf_le pm) (le_of_not_gt fun h => ?_)
    have ht : (sInf A).Prime ∧ Valid (L++[sInf A]) := Nat.sInf_mem ⟨p,pm⟩
    apply reject ⟨sInf A,h⟩ ht.1
    intro a
    have le : a.val + (n-a.val) < (L++[sInf A]).length := by simp [len]; omega
    have hh := ht.2.1 _ _ le
    refine ⟨hh.1,hh.2,?_⟩
    intro x y he
    exact ht.2.2 _ _ _ _ le (by simp [len]; omega)
  rw [rowList, prior]
  exact congrArg (fun q => L++[q]) e

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix1 : rowList 1 = [2] := by
  exact checked [] 0 2 (by decide) rfl rfl (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix2 : rowList 2 = [2,3] := by
  exact checked [2] 1 3 (by decide) rfl prefix1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix3 : rowList 3 = [2,3,13] := by
  exact checked [2,3] 2 13 (by decide) rfl prefix2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix4 : rowList 4 = [2,3,13,47] := by
  exact checked [2,3,13] 3 47 (by decide) rfl prefix3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix5 : rowList 5 = [2,3,13,47,197] := by
  exact checked [2,3,13,47] 4 197 (by decide) rfl prefix4 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix6 : rowList 6 = [2,3,13,47,197,11] := by
  exact checked [2,3,13,47,197] 5 11 (by decide) rfl prefix5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix7 : rowList 7 = [2,3,13,47,197,11,29] := by
  exact checked [2,3,13,47,197,11] 6 29 (by decide) rfl prefix6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prefix8 : rowList 8 = [2,3,13,47,197,11,29,443] := by
  exact checked [2,3,13,47,197,11,29] 7 443 (by decide) rfl prefix7 (by decide +kernel) (by decide +kernel)

lemma hit4 : T 6 1 = 4 := by
  have pre (r c : ℕ) (h : r+c < 8) :
      tab row r c = tab (fun i => (rowList 8).getD i 0) r c := by
    induction r generalizing c with
    | zero => exact (rowList_getD (show c < 8 by omega)).symm
    | succ r ih =>
      simp only [tab]
      rw [ih c (by omega), ih (c+1) (by omega)]
  unfold T
  rw [pre 6 1 (by decide),prefix8]
  decide +kernel

open scoped Classical

/-- If a label stays missing it earns one opportunity in each of
the disjoint intervals [B·4^i, B·4^(i+1)). -/
lemma opportunities (E : ℕ → ℕ → Prop)
    (supply : ∀ n k : ℕ, 3 ≤ n → 3 ≤ k → k ≤ 2*n →
      (∀ r c, 0 < r → 0 < c → r+c < n → T r c ≠ 2*k) →
      ∃ i ∈ Ico n (4*n), E k i)
    (B k : ℕ) (large : 3 ≤ B) (lo : 3 ≤ k) (hi : k ≤ B)
    (j : ℕ) (miss : ∀ r c, 0 < r → 0 < c → r+c < B*4^j → T r c ≠ 2*k) :
    j ≤ ((range (B*4^j)).filter (E k)).card := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [pow_succ,← mul_assoc] at miss ⊢
    let n := B*4^j
    have big : B ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
    have old : ∀ r c, 0 < r → 0 < c → r+c < n → T r c ≠ 2*k :=
      fun r c hr hc h => miss r c hr hc (by change r+c < n*4; omega)
    obtain ⟨i,ii,ee⟩ := supply n k (by omega) lo (by omega) old
    obtain ⟨left,right⟩ := mem_Ico.mp ii
    let S := (range n).filter (E k)
    have fresh : i ∉ S := fun h => (Nat.not_lt.mpr left) (mem_range.mp (mem_filter.mp h).1)
    have sub : insert i S ⊆ (range (n*4)).filter (E k) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),ee⟩
      obtain ⟨h,e⟩ := mem_filter.mp ha
      have := mem_range.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩
    have := card_le_card sub
    rw [card_insert_of_notMem fresh] at this
    exact (Nat.succ_le_succ (ih old)).trans this

/-- A second moment bound controls all finite delays simultaneously. -/
lemma delay_bound (E : ℕ → ℕ → Prop)
    (supply : ∀ n k : ℕ, 3 ≤ n → 3 ≤ k → k ≤ 2*n →
      (∀ r c, 0 < r → 0 < c → r+c < n → T r c ≠ 2*k) →
      ∃ i ∈ Ico n (4*n), E k i)
    (C : ℕ) (energy : ∀ B N : ℕ,
      ∑ k ∈ Icc 3 B, ((range N).filter (E k)).card ^ 2 ≤ C*B)
    (B j : ℕ) (large : 3 ≤ B) :
    ((Icc 3 B).filter fun k =>
      ∀ r c, 0 < r → 0 < c → r+c < B*4^j → T r c ≠ 2*k).card * j^2 ≤ C*B := by
  let S := (Icc 3 B).filter fun k =>
    ∀ r c, 0 < r → 0 < c → r+c < B*4^j → T r c ≠ 2*k
  let f := fun k => ((range (B*4^j)).filter (E k)).card ^ 2
  calc
    _ = ∑ _k ∈ S, j^2 := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ k ∈ S, f k := by
      apply sum_le_sum
      intro k hk
      obtain ⟨mem,miss⟩ := mem_filter.mp hk
      obtain ⟨lo,hi⟩ := mem_Icc.mp mem
      exact Nat.pow_le_pow_left (opportunities E supply B k large lo hi j miss) 2
    _ ≤ ∑ k ∈ Icc 3 B, f k := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := energy B _

/-- An opportunity for k is a length i at which one of the first
twelve admissible primes would produce 2k on the new antidiagonal.
Find one in the next factor-of-four window for each unused label. -/
def H1 : Prop :=
  let E := fun k i : ℕ => ∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p]) ∧
    ((range p).filter fun q => q.Prime ∧ Valid (rowList i ++ [q])).card < 12 ∧
    ∃ r ∈ Ico 1 i, tab (fun c => (rowList i ++ [p]).getD c 0) r (i-r) = 2*k
  ∀ n k : ℕ, 3 ≤ n → 3 ≤ k → k ≤ 2*n →
    (∀ r c, 0 < r → 0 < c → r+c < n → T r c ≠ 2*k) →
    ∃ i ∈ Ico n (4*n), E k i

/-- Bounded average square of the number of opportunities per label,
uniformly in the horizon. Count a length only once, even if several
admissible primes at that length would produce the same label. -/
def H2 : Prop :=
  let E := fun k i : ℕ => ∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p]) ∧
    ((range p).filter fun q => q.Prime ∧ Valid (rowList i ++ [q])).card < 12 ∧
    ∃ r ∈ Ico 1 i, tab (fun c => (rowList i ++ [p]).getD c 0) r (i-r) = 2*k
  ∃ C : ℕ, ∀ B N : ℕ,
    ∑ k ∈ Icc 3 B, ((range N).filter (E k)).card ^ 2 ≤ C*B

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1.H3 := by
  intro supply energy m pos np even
  obtain ⟨k,hk⟩ := even
  have eq : m = 2*k := by omega
  by_cases small : k < 3
  · have ne : m ≠ 2 := fun e => np (e.symm ▸ Nat.prime_two)
    exact ⟨6,1,by decide,by decide,hit4.trans (by omega)⟩
  let E := fun k i : ℕ => ∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p]) ∧
    ((range p).filter fun q => q.Prime ∧ Valid (rowList i ++ [q])).card < 12 ∧
    ∃ r ∈ Ico 1 i, tab (fun c => (rowList i ++ [p]).getD c 0) r (i-r) = 2*k
  obtain ⟨C,bound⟩ := energy
  let j := C*k+1
  have delay := delay_bound E supply C bound k j (by omega)
  rw [eq]
  by_contra miss
  let S := (Icc 3 k).filter fun u =>
    ∀ r c, 0 < r → 0 < c → r+c < k*4^j → T r c ≠ 2*u
  have mem : k ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,
    fun r c hr hc _ h => miss ⟨r,c,hr,hc,h⟩⟩
  have le : j^2 ≤ C*k :=
    (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨k,mem⟩)).trans delay
  have : C*k < j^2 := by unfold j; nlinarith
  exact (not_lt.mpr le) this

end OMA.R_oeis_a204137_R1_H3_R1
