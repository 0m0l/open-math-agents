import OMAReductions.R_oeis_a357377_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Decimal truncations suffice for the permutation conjecture

The greedy minimum exists and the terms are distinct. At most one word of
a fixed length starts at each position in the digit history. Counting those
positions gives a(n) < 1000 n (1 + log₁₀ n). Thus every positive integer
occurs as an aligned block in some term: outright avoidance in radix B gives
only (B-1)^t possible values below B^t, fewer than the number of distinct
terms we can confine there. The two conjectures ask whether the attained
set is closed under deleting, respectively, its last and its first digit.

Source: Scott R. Shannon, https://oeis.org/A357377
Parent reduction: @elavif, https://github.com/lefttosolve2/open-math-agents/pull/124911
-/

namespace OMA.R_oeis_a357377_R2_H1_R1

open OMA.S_oeis_a357377

private theorem infix_value {g k : ℕ} {s : List ℕ} (hg : 0 < g)
    (len : (dstr g).length = k) (h : (dstr g).IsInfix s) :
    g ∈ (Finset.range s.length).image
      (fun i => Nat.ofDigits 10 (((s.drop i).take k).reverse)) := by
  obtain ⟨l, r, eq⟩ := h
  have lenpos : 0 < k := by
    rw [← len, dstr, if_neg (by omega), List.length_reverse]
    have low := Nat.lt_base_pow_length_digits (b := 10) (m := g) (by decide)
    by_contra! zero
    have zz : (Nat.digits 10 g).length = 0 := by omega
    simp [zz] at low
    omega
  apply Finset.mem_image.mpr
  refine ⟨l.length, Finset.mem_range.mpr ?_, ?_⟩
  · rw [← eq]
    simp only [List.length_append]
    omega
  · rw [← eq,List.append_assoc,List.drop_left, ← len, List.take_left]
    simp [dstr, hg.ne', Nat.ofDigits_digits]

private theorem flat_length (l : List ℕ) (k : ℕ)
    (h : ∀ u ∈ l, (dstr u).length ≤ k) :
    (l.flatMap dstr).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have tail := ih (fun u hu => h u (by simp [hu]))
    have head := h a (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

/-- A k+1 digit gap can block only one candidate per starting position in the history. -/
theorem next_bound (l : List ℕ) (k : ℕ)
    (bounded : ∀ v ∈ l, v < 10 ^ (k+1))
    (capacity : l.length * (k+2) < 4 * 10 ^ k) :
    next l < 10 ^ (k+1) ∧ 0 < next l ∧ next l ∉ l ∧
    ¬ (dstr (((next l : ℤ) - (l.headD 0 : ℤ)).natAbs)).IsInfix (l.reverse.flatMap dstr) := by
  classical
  let s := l.reverse.flatMap dstr
  let v := l.headD 0
  let T := 10 ^ k
  let subwords := (Finset.range s.length).image
    (fun i => Nat.ofDigits 10 (((s.drop i).take (k+1)).reverse))
  let used := l.toFinset.image (fun u : ℕ => ((u : ℤ) - (v : ℤ)).natAbs)
  have Tpos : 0 < T := pow_pos (by decide) _
  have vmax : v < 10*T := by
    cases l with
    | nil => dsimp [v]; omega
    | cons a as =>
      have h := bounded a (by simp)
      simpa [v,T,pow_succ,Nat.mul_comm] using h
  have textlen : s.length ≤ l.length * (k+1) := by
    have flat := flat_length l.reverse (k+1) (by
      intro u hu
      have ub := bounded u (List.mem_reverse.mp hu)
      by_cases uz : u=0
      · simp [dstr,uz]
      · simpa [dstr,uz] using (Nat.digits_length_le_iff (by decide : 1<10) u).mpr ub)
    simpa [s] using flat
  have usedcard : used.card ≤ l.length := Finset.card_image_le.trans l.toFinset_card_le
  have subcard : subwords.card ≤ s.length := Finset.card_image_le.trans (by simp)
  have card : (used ∪ subwords).card < (Finset.Ico T (5*T)).card := by
    have union := Finset.card_union_le used subwords
    rw [Nat.card_Ico]
    change l.length * (k+2) < 4*T at capacity
    rw [show k+2=(k+1)+1 by omega,Nat.mul_add,Nat.mul_one] at capacity
    omega
  obtain ⟨g,hg,free⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hg
  have gp : 0 < g := by omega
  have len : (dstr g).length = k+1 := by
    rw [dstr, if_neg gp.ne', List.length_reverse]
    have lower := (Nat.lt_digits_length_iff (by decide : 1<10) g).mpr lo
    have upper := (Nat.digits_length_le_iff (k:=k+1) (by decide : 1<10) g).mpr
      (by rw [pow_succ]; change g < T * 10; omega)
    omega
  let x := if v < 5*T then v+g else v-g
  have hx : 0<x ∧ x<10*T ∧ ((x:ℤ)-(v:ℤ)).natAbs=g := by
    dsimp [x]
    split <;> omega
  let C : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ¬ (dstr (((m : ℤ)-(v : ℤ)).natAbs)).IsInfix s}
  have entry : x ∈ C := by
    refine ⟨hx.1, ?_, ?_⟩
    · intro hxmem
      exact free (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x,List.mem_toFinset.mpr hxmem,hx.2.2⟩))
    · rw [hx.2.2]
      intro appears
      exact free (Finset.mem_union_right _ (infix_value gp len appears))
  have smallest := Nat.sInf_le entry
  have legal := Nat.sInf_mem (Set.nonempty_of_mem entry)
  change sInf C < 10^(k+1) ∧ sInf C ∈ C
  refine ⟨smallest.trans_lt ?_, legal⟩
  simpa [T,pow_succ,Nat.mul_comm] using hx.2.1

private theorem terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

/-- Every term up to index n lies below 10^(k+1) whenever the displayed
capacity is available. Taking k minimal gives a uniform O(n log n) bound. -/
theorem prefix_bound (k n : ℕ) (cap : n * (k+2) < 4*10^k) :
    ∀ v ∈ terms n, v < 10^(k+1) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have capn : n*(k+2) < 4*10^k := by
      rw [Nat.succ_mul] at cap
      omega
    have prev := ih capn
    have step := next_bound (terms n) k prev (by simpa [terms_length] using cap)
    simpa [terms] using And.intro step.1 prev

private theorem capacity_at (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n*(k+2) < 4*10^k ∧ 10^(k+1) ≤ 1000*n*(Nat.log 10 n+1) := by
  let D := Nat.log 10 n+1
  let E := Nat.log 10 D
  have dpos : 0 < D := Nat.succ_pos _
  have elog : E < D := Nat.log_lt_self 10 dpos.ne'
  have first := Nat.lt_pow_succ_log_self (by decide : 1<10) n
  have second := Nat.lt_pow_succ_log_self (by decide : 1<10) D
  have pfirst := Nat.pow_log_le_self 10 hn.ne'
  have psecond := Nat.pow_log_le_self 10 dpos.ne'
  refine ⟨D+(E+1), ?_, ?_⟩
  · have total : n*D < 10^D * 10^(E+1) :=
      (Nat.mul_lt_mul_of_pos_right first dpos).trans_le (Nat.mul_le_mul_left _ second.le)
    rw [pow_add]
    have scale : D+(E+1)+2 ≤ 4*D := by omega
    calc
      n*(D+(E+1)+2) ≤ n*(4*D) := Nat.mul_le_mul_left n scale
      _ = 4*(n*D) := by ring
      _ < 4*(10^D * 10^(E+1)) := by omega
  · have mul := Nat.mul_le_mul pfirst psecond
    change 10^((Nat.log 10 n+1)+(Nat.log 10 D+1)+1) ≤ 1000*n*D
    rw [pow_add,pow_add,pow_succ,pow_succ]
    nlinarith only [mul]

/-- Explicit growth bound for each term of Shannon's sequence. -/
theorem a_log_bound (n : ℕ) (hn : 0<n) : a n < 1000*n*(Nat.log 10 n+1) := by
  obtain ⟨k, cap, upper⟩ := capacity_at n hn
  cases n with
  | zero => omega
  | succ n =>
    apply lt_of_lt_of_le _ upper
    exact prefix_bound k (n+1) cap _ (by simp [terms,a])

/-- The minimum in the official definition is always attained. -/
theorem actual_step (n : ℕ) :
    0 < a (n+1) ∧ a (n+1) ∉ terms n ∧
    ¬ (dstr (((a (n+1) : ℤ) - (a n : ℤ)).natAbs)).IsInfix ((terms n).reverse.flatMap dstr) := by
  obtain ⟨k,cap,_⟩ := capacity_at (n+1) (Nat.succ_pos _)
  have capn : n*(k+2) < 4*10^k := by rw [Nat.succ_mul] at cap; omega
  exact (next_bound (terms n) k (prefix_bound k n capn) (by simpa [terms_length] using cap)).2

/-- The prefix contains n+1 distinct natural numbers. -/
theorem prefix_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.nodup_cons.mpr ⟨(actual_step n).2.1,ih⟩

private theorem avoidance {B m : ℕ} (hm : m < B) (t : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (B-1)^t ∧ ∀ x < B^t,
      (∀ j < t, x / B^j % B ≠ m) → x ∈ S := by
  induction t with
  | zero =>
    exact ⟨{0}, by simp, fun x hx _ => by simpa using (by simpa using hx : x=0)⟩
  | succ t ih =>
    obtain ⟨S,card,contains⟩ := ih
    let digits := (Finset.range B).erase m
    let next := (S ×ˢ digits).image (fun uv : ℕ×ℕ => uv.2 + B*uv.1)
    refine ⟨next, ?_, ?_⟩
    · have cd : digits.card = B-1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
      exact Finset.card_image_le.trans (by rw [Finset.card_product, cd, pow_succ]; gcongr)
    · intro x hx avoid
      have tail : x / B ∈ S := contains _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by simpa [pow_succ] using hx)) (fun j hj => by
          rw [Nat.div_div_eq_div_mul]
          simpa [pow_succ'] using avoid (j+1) (by omega))
      have digit : x%B ∈ digits := Finset.mem_erase.mpr
        ⟨by simpa using avoid 0 (by omega), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      exact Finset.mem_image.mpr ⟨(x/B,x%B), Finset.mem_product.mpr ⟨tail,digit⟩,
        Nat.mod_add_div _ _⟩

/-- Exponential growth beats the linear cost of the digit history. -/
private theorem room {B : ℕ} (hB : 1 < B) (h : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 10*(B-1)^t*(h*t+2) < B^t := by
  let c := B-1
  let s := 20*(h+2)*c^2
  have cp : 0<c := by dsimp [c];omega
  have base : c+1=B := by dsimp [c];omega
  have mid : h*(s+2)+2 ≤ (h+2)*(s+2) := by nlinarith
  have twice : 2*(10*(h*(s+2)+2)*c^2) < (s+2)*(s+1) := calc
    _ ≤ 20*((h+2)*(s+2))*c^2 := by nlinarith [Nat.mul_le_mul_right (20*c^2) mid]
    _ = (s+2)*s := by dsimp [s];ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have small : 10*(h*(s+2)+2)*c^2 < (s+2).choose 2 := by
    rw [Nat.choose_two_right,show s+2-1=s+1 by omega]
    have even := (Nat.even_mul_succ_self (s+1)).two_dvd
    rw [Nat.mul_comm] at even
    have even' : 2 ∣ (s+2)*(s+1) := even
    have exactDiv := Nat.mul_div_cancel' even'
    omega
  have bin : (s+2).choose 2 * c^s ≤ B^(s+2) := by
    rw [←base,add_comm c 1,add_pow]
    have one := Finset.single_le_sum (f:=fun i : ℕ => 1^i*c^(s+2-i)*((s+2).choose i))
      (fun _ _ => Nat.zero_le _) (show 2 ∈ Finset.range (s+2+1) from Finset.mem_range.mpr (by omega))
    simpa [Nat.mul_comm] using one
  refine ⟨s+2, by omega, lt_of_lt_of_le ?_ bin⟩
  calc
    10*(B-1)^(s+2)*(h*(s+2)+2) = (10*(h*(s+2)+2)*c^2)*c^s := by
      change 10*c^(s+2)*(h*(s+2)+2)=_
      rw [pow_add];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right small (pow_pos cp _)

theorem terms_iff (v n : ℕ) : v ∈ terms n ↔ ∃ i ≤ n, a i=v := by
  induction n with
  | zero => simp [terms,a,eq_comm]
  | succ n ih =>
    change v ∈ next (terms n) :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,hi,e⟩)
      · exact ⟨n+1,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩

/-- Every prescribed positive word is an aligned base-10^h digit of an attained term. -/
theorem aligned_block {m h : ℕ} (hm : 0 < m) (hh : 0<h) (limit : m<10^h) :
    ∃ i j : ℕ, 0 < i ∧ (a i)/(10^h)^j % 10^h=m := by
  let B := 10^h
  have hB : 1<B := Nat.one_lt_pow hh.ne' (by decide)
  obtain ⟨t,tp,space⟩ := room hB h
  let N := (B-1)^t
  let k := h*t-1
  have ht : 0<h*t := Nat.mul_pos hh tp
  have one : k+1=h*t := by dsimp [k];omega
  have high : 10^(k+1)=B^t := by rw [one,pow_mul]
  have cap : N*(k+2) < 4*10^k := by
    change 10*N*(h*t+2) < B^t at space
    rw [←high,pow_succ] at space
    have hlin : N*(k+2) ≤ N*(h*t+2) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [space,hlin]
  obtain ⟨S,card,mem⟩ := avoidance (B:=B) limit t
  by_contra! no
  have sub : (terms N).toFinset ⊆ S := by
    intro v hv
    have vl := List.mem_toFinset.mp hv
    have ub := (prefix_bound k N cap v vl)
    rw [high] at ub
    obtain ⟨i,ile,iv⟩ := (terms_iff v N).mp vl
    apply mem v ub
    intro j _
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · have ve : v=0 := iv.symm
      simp [ve,hm.ne]
    · rw [←iv]
      exact no i j ip
  have imposs := Finset.card_le_card sub
  have dist := List.toFinset_card_of_nodup (prefix_nodup N)
  have len : ∀ n : ℕ, (terms n).length = n+1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [terms,ih]
  rw [dist,len] at imposs
  change S.card ≤ N at card
  omega

private theorem right_iter
    (close : ∀ i : ℕ, 0 < i → 0 < a i / 10 → ∃ j : ℕ, 0 < j ∧ a j = a i / 10)
    (k i : ℕ) (hi : 0 < i) (pos : 0 < a i / 10^k) :
    ∃ j : ℕ, 0 < j ∧ a j = a i / 10^k := by
  induction k generalizing i with
  | zero => exact ⟨i,hi,by simp⟩
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at pos ⊢
    have first : 0 < a i / 10 := by
      by_contra! bound
      have z : a i / 10=0 := by omega
      simp [z] at pos
    obtain ⟨j,jp,ej⟩ := close i hi first
    rw [←ej] at pos ⊢
    exact ih j jp pos

private theorem left_iter
    (close : ∀ i : ℕ, 0 < i → 0 < a i % 10^(Nat.log 10 (a i)) →
      ∃ j : ℕ, 0 < j ∧ a j = a i % 10^(Nat.log 10 (a i)))
    (v : ℕ) (occurs : ∃ i : ℕ, 0 < i ∧ a i=v) (k : ℕ) (pos : 0 < v%10^k) :
    ∃ i : ℕ, 0 < i ∧ a i=v%10^k := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases small : v < 10^k
    · simpa [Nat.mod_eq_of_lt small] using occurs
    have nz : v ≠ 0 := by rintro rfl; simp at pos
    let d := Nat.log 10 v
    have kd : k ≤ d := Nat.le_log_of_pow_le (by decide) (by omega)
    have bound : 10^d ≤ v := Nat.pow_log_le_self _ nz
    have shrink : v%10^d < v := (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le bound
    have same : (v%10^d)%10^k=v%10^k := Nat.mod_mod_of_dvd v (pow_dvd_pow _ kd)
    have vp : 0 < v % 10^d := by
      by_contra! h0
      have z : v%10^d=0 := by omega
      rw [z,Nat.zero_mod] at same
      omega
    obtain ⟨i,ip,rfl⟩ := occurs
    have occ := close i ip vp
    rw [←same]
    exact ih _ shrink occ (by simpa only [same] using pos)

private theorem distinct_values {i j : ℕ} (lt : i<j) : a i≠a j := by
  cases j with
  | zero => omega
  | succ j =>
    intro eq
    exact (actual_step j).2.1 ((terms_iff _ j).mpr ⟨i,by omega,eq⟩)

/-- The positive range is closed under deletion of the last decimal digit. -/
def H1 : Prop :=
  ∀ i : ℕ, 0 < i → 0 < a i / 10 → ∃ j : ℕ, 0 < j ∧ a j = a i / 10

/-- The positive range is closed under deletion of the first decimal digit,
with any resulting leading zeros suppressed. -/
def H2 : Prop :=
  ∀ i : ℕ, 0 < i → 0 < a i % 10^(Nat.log 10 (a i)) →
    ∃ j : ℕ, 0 < j ∧ a j = a i % 10^(Nat.log 10 (a i))

theorem main : H1 → H2 → OMA.R_oeis_a357377_R2.H1 := by
  intro right left
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => change 1 ≤ 0 at hi; omega
    | succ i => exact (actual_step i).1
  · intro i _ j _ eq
    rcases lt_trichotomy i j with lo|same|hi
    · exact False.elim (distinct_values lo eq)
    · exact same
    · exact False.elim (distinct_values hi eq.symm)
  · intro m hm
    change 0 < m at hm
    let h := Nat.log 10 m+1
    have hpos : 0<h := Nat.succ_pos _
    obtain ⟨i,j,ip,block⟩ := aligned_block hm hpos (Nat.lt_pow_succ_log_self (by decide) m)
    rw [←pow_mul] at block
    have pos : 0 < a i / 10^(h*j) := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z, Nat.zero_mod] at block
      exact hm.ne block
    have truncated := right_iter right (h*j) i ip pos
    have suffix := left_iter left _ truncated h (by simpa only [block] using hm)
    rw [block] at suffix
    exact suffix

end OMA.R_oeis_a357377_R2_H1_R1
