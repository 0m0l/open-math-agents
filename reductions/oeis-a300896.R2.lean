import OMAStatements.S_oeis_a300896
import Mathlib

/-!
# A300896. Two local estimates for the permutation conjecture

Credit: @NIGHTPURI

H1 controls gaps in sums of nearly equal consecutive terms after a dyadic
cutoff. H2 concerns single values before that cutoff. Neither estimate asks
for a translate to be fibbinary. Both estimates are open.

For an omitted m, a sufficiently late adjacent pair cannot give a fibbinary
sum after adding m. In ten specific windows of length five, the remaining
offsets are disjoint. The ten resulting pairs are disjoint too, since three
terms close to the cutoff would have a forbidden sum. The first two pairs
exclude odd m. For even m the twenty terms fill a whole interval that H2
says had at least one member already present in the early prefix.

The basic facts on greedy extensions and injectivity are included here for
self-containment. See also @pat198707's R1 for the split by the binary
digits of m.
-/
namespace OMA.R_oeis_a300896_R2
open OMA.S_oeis_a300896 Finset Function

theorem topWord (k r : ℕ) (hr : r < 2^k) (hf : IsFibbinary r) :
    IsFibbinary (2^(k+1) + r) := by
  unfold IsFibbinary at *
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : 1 + i < k+1
  · rw [Nat.testBit_two_pow_add_gt (show i < k+1 by omega), Nat.testBit_two_pow_add_gt h]
    rw [← Nat.testBit_shiftRight, ← Nat.testBit_and, hf]
  by_cases h' : k+1 ≤ i
  · have hl : 2^(k+1) + r < 2^(1+i) := by
      rw [Nat.add_comm 1 i, Nat.pow_succ]
      have ha : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2^(k+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) h'
      omega
    rw [Nat.testBit_eq_false_of_lt hl]
    simp
  have hl : r < 2^i := by rwa [show i=k by omega]
  rw [Nat.testBit_two_pow_add_gt (show i < k+1 by omega), Nat.testBit_eq_false_of_lt hl]
  simp

theorem bound {l : List ℕ} {v : ℕ} (h : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with ha | hl
    · omega
    · have := ih hl
      omega

theorem legal (l : List ℕ) :
    0 < «next» l ∧ «next» l ∉ l ∧
    IsFibbinary (l.getD (l.length-2) 0 + l.getLastD 0 + «next» l) := by
  let s := l.getD (l.length-2) 0 + l.getLastD 0
  have h : s+l.sum+5 < 2^(s+l.sum+5) := Nat.lt_two_pow_self
  let z := 2^(s+l.sum+5)-s
  have hz : l.sum < z := by dsimp [z]; omega
  apply Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ l ∧ IsFibbinary (s+m)})
  refine ⟨z,by omega,fun he => (not_le_of_gt hz) (bound he),?_⟩
  rw [show s+z = 2^(s+l.sum+5)+0 by dsimp [z]; omega]
  exact topWord (s+l.sum+4) 0 (Nat.two_pow_pos _) rfl

theorem already (l : List ℕ) (m : ℕ) (hm : 0 < m)
    (hit : IsFibbinary (l.getD (l.length-2) 0 + l.getLastD 0 + m)) (lt : m < «next» l) :
    m ∈ l := by
  by_contra hn
  exact (not_le_of_gt lt) (Nat.sInf_le
    (s := {v | 0 < v ∧ v ∉ l ∧ IsFibbinary (l.getD (l.length-2) 0 + l.getLastD 0 + v)})
    ⟨hm,hn,hit⟩)

theorem properties (n : ℕ) :
    (terms n).length = n+2 ∧ (terms n).Nodup ∧ ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨hp,hn,_⟩ := legal (terms n)
    rw [terms]
    refine ⟨by simp [h1], h2.append (by simp) ?_, ?_⟩
    · intro x hx hx'
      exact hn ((List.mem_singleton.mp hx') ▸ hx)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact h3 x h
      · rwa [List.mem_singleton.mp h]

theorem stable (k n i : ℕ) (hn : k ≤ n) (hi : i < k+2) :
    (terms n).getD i 0 = (terms k).getD i 0 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.getD_append _ _ _ _ (by rw [(properties n).1]; omega), ih]

theorem entry (n k : ℕ) (hn : 1 ≤ n) (hk : n-1 < k+2) :
    a n = (terms k)[n-1]'(by rw [(properties k).1]; omega) := by
  unfold a
  rw [← List.getD_eq_getElem _ 0]
  rcases le_total n k with hl | hl
  · exact (stable n k (n-1) hl (by omega)).symm
  · exact stable k n (n-1) hl hk

theorem occurs {m n : ℕ} (hm : m ∈ terms n) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hl := (properties n).1
  refine ⟨i+1,by omega,?_⟩
  rw [entry (i+1) n (by omega) (by omega)]
  exact he

theorem injective : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj h
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [entry i (i+j) hi (by omega), entry j (i+j) hj (by omega)] at h
  have := (properties (i+j)).2.1.getElem_inj_iff.mp h
  omega

theorem gap (k n : ℕ) (hl : 11*2^k ≤ n) (hu : n < 16*2^k) : ¬ IsFibbinary n := by
  intro hf
  have h : IsFibbinary (n / 2^k) := by
    unfold IsFibbinary at *
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, Nat.add_comm k 1,
        Nat.shiftRight_add, ← Nat.shiftRight_and_distrib, hf]
    simp
  have hm : 11 ≤ n / 2^k := (Nat.le_div_iff_mul_le (by exact Nat.two_pow_pos k)).mpr hl
  have hM : n / 2^k < 16 := (Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos k)).mpr hu
  have small : ∀ i : Fin 16, 11 ≤ i.val → i.val &&& (i.val >>> 1) ≠ 0 := by decide
  exact small ⟨_,hM⟩ hm h

theorem pair_list (n : ℕ) :
    (terms n).getD ((terms n).length-2) 0 + (terms n).getLastD 0 = a (n+1) + a (n+2) := by
  have h := (properties n).1
  rw [entry (n+1) n (by omega) (by omega),entry (n+2) n (by omega) (by omega)]
  rw [List.getD_eq_getElem _ _ (by omega),List.getLastD_eq_getLast?,List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [h]

theorem next_list (n : ℕ) : a (n+3) = «next» (terms n) := by
  have h := (properties n).1
  unfold a
  rw [stable (n+1) (n+3) (n+3-1) (by omega) (by omega), terms]
  rw [List.getD_eq_getElem _ _ (by simp [h])]
  rw [List.getElem_append_right (by omega)]
  simp [h]

/-- Arbitrarily wide neighborhoods of dyadic sums have no five consecutive
    integers missed by the sums of late pairs at distance at most two. -/
def H1 : Prop := ∀ r K : ℕ, ∃ k ≥ K, ∀ s : ℕ,
  2^(k+1) ≤ s+r → s ≤ 2^(k+1)+r →
  ∃ n ≥ 2^k, a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
    s ≤ a (n+1) + a (n+2) ∧ a (n+1) + a (n+2) ≤ s+4

/-- In a fixed neighborhood just below a sufficiently large power of two,
    the prefix up to that power has no vacancy of length twenty. -/
def H2 : Prop := ∀ r : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ s : ℕ,
  s ≤ 2^k → 2^k ≤ s+r → ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2^k ∧ s < a i ∧ a i ≤ s+20

theorem escape (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N, m < a (n+3) := by
  induction m with
  | zero =>
    refine ⟨0,fun n _ => ?_⟩
    rw [next_list]
    exact (legal _).1
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ n ≥ N, a (n+3) = m+1
    · obtain ⟨i,hi,he⟩ := h
      refine ⟨i+1,fun n hn => ?_⟩
      have hne : a (n+3) ≠ a (i+3) := by
        intro hq
        have := injective (x₁:=n+3) (x₂:=i+3)
          (show 1 ≤ n+3 by omega) (show 1 ≤ i+3 by omega) hq
        omega
      have := hN n (by omega)
      omega
    refine ⟨N,fun n hn => ?_⟩
    have := hN n hn
    exact lt_of_le_of_ne this (fun he => h ⟨n,hn,he.symm⟩)

theorem unavailable (m n : ℕ) (hm : 1 ≤ m) (miss : ¬ ∃ j, 1 ≤ j ∧ a j = m)
    (late : m < a (n+3)) : ¬ IsFibbinary (a (n+1)+a (n+2)+m) := by
  intro hf
  apply miss
  apply occurs (n:=n)
  refine already _ _ hm ?_ ?_
  · rw [pair_list]
    exact hf
  · rwa [← next_list]

theorem no_shared (k i j r : ℕ) (hk : 12*r+4 ≤ 2^k)
    (hi : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 2^k ≤ a (i+t)+r ∧ a (i+t) ≤ 2^k+r)
    (hj : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 2^k ≤ a (j+t)+r ∧ a (j+t) ≤ 2^k+r)
    (he : i+1=j) : False := by
  subst j
  have h1 := hi 1 (by decide) (by decide)
  have h2 := hi 2 (by decide) (by decide)
  have h3 : 2^k ≤ a (i+3)+r ∧ a (i+3) ≤ 2^k+r := hj 2 (by decide) (by decide)
  obtain _|_|k := k
  · simp at hk
  · simp at hk
  have hf := (legal (terms i)).2.2
  rw [pair_list,← next_list] at hf
  change IsFibbinary (a (i+1)+a (i+2)+a (i+3)) at hf
  rw [pow_succ,pow_succ] at h1 h2 h3 hk
  exact gap k _ (by omega) (by omega) hf

/-- The windows beginning at 0,4,8,13,16,20,25,30,32,36 have disjoint
    non-fibbinary parts. The ten witnesses fit in a common interval. -/
theorem ten_slots (k m : ℕ) (hk : 12*(m+40)+4 ≤ 2^k)
    (find : ∀ v : ℕ, v ≤ 36 → ∃ n ≥ 2^k,
      a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+v ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m ≤ 2*2^k+v+4 ∧
      ¬ IsFibbinary (a (n+1)+a (n+2)+m)) :
    ∃ I : Finset ℕ, I.card = 10 ∧ ∀ n ∈ I, 2^k ≤ n ∧
      a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+3 ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m < 2*2^k+40 := by
  let P (c b : ℕ) : Prop := ∃ I : Finset ℕ, I.card = c ∧ ∀ n ∈ I, 2^k ≤ n ∧
      a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+3 ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m < 2*2^k+b
  have step (c v b : ℕ) (prev : P c v) (hv : v ≤ 36)
      (check : ∀ u : Fin 5, (v+u.val) &&& ((v+u.val) >>> 1) ≠ 0 →
        3 ≤ v+u.val ∧ v+u.val < b) : P (c+1) b := by
    obtain ⟨I,hI,hvI⟩ := prev
    obtain ⟨n,hn,hp,hq,hl,hu,hf⟩ := find v hv
    have hnot : n ∉ I := fun h => not_lt_of_ge hl (hvI n h).2.2.2.2
    let u : Fin 5 := ⟨a (n+1)+a (n+2)+m-(2*2^k+v),by omega⟩
    have e : a (n+1)+a (n+2)+m = 2*2^k+(v+u.val) := by dsimp [u]; omega
    have he : ¬ IsFibbinary (v+u.val) := by
      intro h
      apply hf
      rw [e,mul_comm 2 (2^k),← pow_succ]
      exact topWord k _ (by have := u.isLt; omega) h
    obtain ⟨h₁,h₂⟩ := check u he
    refine ⟨insert n I,by rw [card_insert_of_notMem hnot,hI],?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨hn,hp,hq,by omega,by omega⟩
    obtain ⟨hi,hp',hq',hl',hu'⟩ := hvI j hj
    exact ⟨hi,hp',hq',hl',by omega⟩
  have h0 : P 0 0 := ⟨∅,rfl,by simp⟩
  have h1 := step 0 0 4 h0 (by decide) (by decide)
  have h2 := step 1 4 8 h1 (by decide) (by decide)
  have h3 := step 2 8 13 h2 (by decide) (by decide)
  have h4 := step 3 13 16 h3 (by decide) (by decide)
  have h5 := step 4 16 20 h4 (by decide) (by decide)
  have h6 := step 5 20 25 h5 (by decide) (by decide)
  have h7 := step 6 25 30 h6 (by decide) (by decide)
  have h8 := step 7 30 32 h7 (by decide) (by decide)
  have h9 := step 8 32 36 h8 (by decide) (by decide)
  exact step 9 36 40 h9 (by decide) (by decide)

theorem apart (k m i j : ℕ)
    (hk : 12*(m+40)+4 ≤ 2^k) (hne : i ≠ j)
    (hi : a (i+1) ≤ a (i+2)+2 ∧ a (i+2) ≤ a (i+1)+2 ∧
      2*2^k+3 ≤ a (i+1)+a (i+2)+m ∧ a (i+1)+a (i+2)+m < 2*2^k+40)
    (hj : a (j+1) ≤ a (j+2)+2 ∧ a (j+2) ≤ a (j+1)+2 ∧
      2*2^k+3 ≤ a (j+1)+a (j+2)+m ∧ a (j+1)+a (j+2)+m < 2*2^k+40)
    (s t : ℕ) (hs : 1 ≤ s ∧ s ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) :
    a (i+s) ≠ a (j+t) := by
  intro he
  have e := injective (x₁:=i+s) (x₂:=j+t)
    (show 1 ≤ i+s by omega) (show 1 ≤ j+t by omega) he
  have near (n : ℕ) (h : a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+3 ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m < 2*2^k+40) :
      ∀ u : ℕ, 1 ≤ u → u ≤ 2 → 2^k ≤ a (n+u)+(m+40) ∧ a (n+u) ≤ 2^k+(m+40) := by
    intro u hu hu'
    interval_cases u <;> omega
  rcases show i+1 = j ∨ j+1 = i by omega with h | h
  · exact no_shared k i j (m+40) hk (near i hi) (near j hj) h
  · exact no_shared k j i (m+40) hk (near j hj) (near i hi) h

theorem pair_ne (i : ℕ) : a (i+1) ≠ a (i+2) := by
  intro h
  have := injective (x₁:=i+1) (x₂:=i+2)
    (show 1 ≤ i+1 by omega) (show 1 ≤ i+2 by omega) h
  omega

theorem even_miss (k m : ℕ) (hk : 12*(m+40)+4 ≤ 2^k)
    (find : ∀ v : ℕ, v ≤ 36 → ∃ n ≥ 2^k,
      a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+v ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m ≤ 2*2^k+v+4 ∧
      ¬ IsFibbinary (a (n+1)+a (n+2)+m)) : m % 2 = 0 := by
  have offset8 (n : ℕ) (hl : 2*2^k ≤ n) (hu : n ≤ 2*2^k+8)
      (hf : ¬ IsFibbinary n) : n = 2*2^k+3 ∨ n = 2*2^k+6 ∨ n = 2*2^k+7 := by
    let d : Fin 9 := ⟨n-2*2^k,by omega⟩
    have e : n = 2*2^k+d.val := by dsimp [d]; omega
    have h : ¬ IsFibbinary d.val := by
      intro hc
      apply hf
      rw [e,mul_comm 2 (2^k),← pow_succ]
      exact topWord k _ (by omega) hc
    have small : ∀ v : Fin 9, v.val &&& (v.val >>> 1) ≠ 0 →
        v.val = 3 ∨ v.val = 6 ∨ v.val = 7 := by decide
    have := small d h
    omega
  obtain ⟨i,_,hi,hi',hl,hu,hf⟩ := find 0 (by decide)
  obtain ⟨j,_,hj,hj',hl',hu',hf'⟩ := find 4 (by decide)
  have si : a (i+1)+a (i+2)+m = 2*2^k+3 := by
    have := offset8 _ (by omega) (by omega) hf
    omega
  have sj := offset8 _ (by omega) (by omega) hf'
  have hne : i ≠ j := by intro e; subst j; omega
  have hd := apart k m i j hk hne ⟨hi,hi',by omega,by omega⟩
    ⟨hj,hj',by omega,by omega⟩
  have e₁ := hd 1 1 (by decide) (by decide)
  have e₂ := hd 1 2 (by decide) (by decide)
  have e₃ := hd 2 1 (by decide) (by decide)
  have e₄ := hd 2 2 (by decide) (by decide)
  have pi := pair_ne i
  have pj := pair_ne j
  omega

theorem packed (k m : ℕ) (hk : 12*(m+40)+4 ≤ 2^k) (he : m%2 = 0)
    (I : Finset ℕ) (hc : I.card = 10)
    (hI : ∀ n ∈ I, 2^k ≤ n ∧ a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+3 ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m < 2*2^k+40)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2^k) :
    ¬ (2^k-m/2 < a i ∧ a i ≤ 2^k-m/2+20) := by
  let L := 2^k-m/2
  let D := I ×ˢ Icc (1 : ℕ) 2
  let f : ℕ × ℕ → ℕ := fun p => a (p.1+p.2)
  have hin : Set.InjOn f D := by
    rintro ⟨n,s⟩ hp ⟨r,t⟩ hq eq
    obtain ⟨hn,hs⟩ := mem_product.mp hp
    obtain ⟨hr,ht⟩ := mem_product.mp hq
    have hs' := mem_Icc.mp hs
    have ht' := mem_Icc.mp ht
    change 1 ≤ s ∧ s ≤ 2 at hs'
    change 1 ≤ t ∧ t ≤ 2 at ht'
    change a (n+s) = a (r+t) at eq
    by_cases h : n = r
    · subst r
      have := injective (x₁:=n+s) (x₂:=n+t)
        (show 1 ≤ n+s by omega) (show 1 ≤ n+t by omega) eq
      rw [show s=t by omega]
    exact False.elim (apart k m n r hk h (hI n hn).2 (hI r hr).2 s t hs' ht' eq)
  have H : (D.image f).card = 20 := by
    rw [card_image_of_injOn hin]
    dsimp [D]
    rw [card_product,hc,Nat.card_Icc]
  have out : a i ∉ D.image f := by
    intro h
    obtain ⟨⟨n,t⟩,hw,hw'⟩ := mem_image.mp h
    obtain ⟨hn,ht⟩ := mem_product.mp hw
    have ht' : 1 ≤ t ∧ t ≤ 2 := mem_Icc.mp ht
    have := (hI n hn).1
    have h' := injective (x₁:=n+t) (x₂:=i)
      (show 1 ≤ n+t by omega) hi hw'
    omega
  intro bad
  have sub : insert (a i) (D.image f) ⊆ Ioc L (L+20) := by
    intro x hx
    rw [mem_Ioc]
    rcases mem_insert.mp hx with rfl | h
    · exact bad
    obtain ⟨⟨n,t⟩,hw,rfl⟩ := mem_image.mp h
    obtain ⟨hn,ht⟩ := mem_product.mp hw
    obtain ⟨ht₁,ht₂⟩ : 1 ≤ t ∧ t ≤ 2 := mem_Icc.mp ht
    obtain ⟨_,hp,hq,hl,hu⟩ := hI n hn
    dsimp [f,L]
    interval_cases t <;> omega
  have hc' := card_le_card sub
  rw [card_insert_of_notMem out,H,Nat.card_Ioc] at hc'
  omega

/-- Under the pair-gap estimate, an omitted positive value must be even.
    It also forces arbitrarily late dyadic prefixes with a twenty-site hole. -/
theorem missing_shape (h₁ : H1) (m : ℕ) (hm : 1 ≤ m)
    (miss : ¬ ∃ j, 1 ≤ j ∧ a j = m) (K : ℕ) :
    m % 2 = 0 ∧ ∃ k ≥ K, m ≤ 2^k ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 2^k →
      ¬ (2^k-m/2 < a i ∧ a i ≤ 2^k-m/2+20) := by
  obtain ⟨N,hN⟩ := escape m
  obtain ⟨k,hk₀,h⟩ := h₁ (m+40) (max K (max N (12*(m+40)+4)))
  have hlt : k < 2^k := Nat.lt_two_pow_self
  have hk : 12*(m+40)+4 ≤ 2^k := (le_max_right _ _).trans ((le_max_right _ _).trans (hk₀.trans hlt.le))
  have hK : K ≤ k := (le_max_left _ _).trans hk₀
  have hNb : N ≤ 2^k := (le_max_left _ _).trans ((le_max_right _ _).trans (hk₀.trans hlt.le))
  clear hk₀
  have find : ∀ v : ℕ, v ≤ 36 → ∃ n ≥ 2^k,
      a (n+1) ≤ a (n+2)+2 ∧ a (n+2) ≤ a (n+1)+2 ∧
      2*2^k+v ≤ a (n+1)+a (n+2)+m ∧ a (n+1)+a (n+2)+m ≤ 2*2^k+v+4 ∧
      ¬ IsFibbinary (a (n+1)+a (n+2)+m) := by
    intro v hv
    obtain ⟨n,hn,hp,hq,hl,hu⟩ := h (2*2^k+v-m)
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    exact ⟨n,hn,hp,hq,by omega,by omega,unavailable m n hm miss (hN n (by omega))⟩
  have he := even_miss k m hk find
  obtain ⟨I,hc,hI⟩ := ten_slots k m hk find
  exact ⟨he,k,by omega,by omega,packed k m hk he I hc hI⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300896.main := by
  intro h₁ h₂
  refine ⟨?_,injective,?_⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ a i
    rw [entry i i hi (by omega)]
    exact (properties i).2.2 _ (List.getElem_mem _)
  · intro m hm
    change 1 ≤ m at hm
    change ∃ j, 1 ≤ j ∧ a j = m
    by_contra miss
    obtain ⟨K,hK⟩ := h₂ (m/2)
    obtain ⟨_,k,hk,hmk,hole⟩ := missing_shape h₁ m hm miss K
    obtain ⟨i,hi,hi',hl,hu⟩ := hK k hk (2^k-m/2) (by omega) (by omega)
    exact hole i hi hi' ⟨hl,hu⟩

end OMA.R_oeis_a300896_R2
