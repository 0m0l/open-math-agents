import OMAReductions.R_oeis_a113917_R1_H2_R1
import Mathlib

-- Reduction oeis-a113917.R1.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A113917
-- Source: https://oeis.org/A113918
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/proofs/oeis-a113917.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/reductions/oeis-a113917.R1.H2.R1.lean

namespace OMA.R_oeis_a113917_R1_H2_R1_H2_R1

open OMA.S_oeis_a113917 Relation Nat

/-!
# Seven-digit return sections for zero-split squaring in base seven

The maximum proposed by Hugo van der Sanden is attained. A shortest
path in an independent breadth-first search gave the explicit witness
below. For the upper bound we enlarge the section to ALL zero-free
positive integers of at most seven digits. There are 335922 such
seeds. Their squares end in 1, 4 or 2, respectively.

From a seed take one step, then continue only from numbers with
at least eight digits, stopping on return to the section. These
excursions are far smaller than the full orbit from each seed.
The three hypotheses are independent bounds on such excursions.
The squaring dynamics changes the last digit, so the section
argument is needed to concatenate them.

The path check is unconditional. Only the three uniform upper
bounds are needed to infer the exact maximum.
-/

/-- Excursions from seeds whose squares end in 1. -/
def H1 : Prop :=
  ∀ x : ℕ, x < 823543 → 0 ∉ digits 7 x → (x%7 = 1 ∨ x%7 = 6) →
  ∀ y z, ZeroSplit 7 x y →
    ReflTransGen (fun u v => 823543 ≤ u ∧ ZeroSplit 7 u v) y z →
    z ≤ 845486430620513036335402848567278325780455810752216401

/-- Excursions from seeds whose squares end in 4. -/
def H2 : Prop :=
  ∀ x : ℕ, x < 823543 → 0 ∉ digits 7 x → (x%7 = 2 ∨ x%7 = 5) →
  ∀ y z, ZeroSplit 7 x y →
    ReflTransGen (fun u v => 823543 ≤ u ∧ ZeroSplit 7 u v) y z →
    z ≤ 845486430620513036335402848567278325780455810752216401

/-- Excursions from seeds whose squares end in 2. -/
def H3 : Prop :=
  ∀ x : ℕ, x < 823543 → 0 ∉ digits 7 x → (x%7 = 3 ∨ x%7 = 4) →
  ∀ y z, ZeroSplit 7 x y →
    ReflTransGen (fun u v => 823543 ≤ u ∧ ZeroSplit 7 u v) y z →
    z ≤ 845486430620513036335402848567278325780455810752216401

theorem zero_free_target {x y : ℕ} (h : ZeroSplit 7 x y) :
    y%7 ≠ 0 ∧ 0 ∉ digits 7 y := by
  obtain ⟨l,b,r,hs,hb,hn,_,_,rfl⟩ := h
  have lt : ∀ t ∈ b, t < 7 := by
    intro t ht
    apply Nat.digits_lt_base (m:=x^2) (by decide)
    rw [hs]
    simp [ht]
  rw [Nat.digits_ofDigits _ (by decide) _ lt (fun h => hn _ (List.getLast_mem h))]
  refine ⟨?_,fun h => hn _ h rfl⟩
  obtain _|⟨d,ds⟩ := b
  · exact (hb rfl).elim
  rw [Nat.ofDigits_mod_eq_head!,List.head!_cons,Nat.mod_eq_of_lt (lt _ (by simp))]
  exact hn _ (by simp)

private theorem path_bound (h1 : H1) (h2 : H2) (h3 : H3)
    {t : ℕ} (ht : ReflTransGen (ZeroSplit 7) 2 t) :
    t%7 ≠ 0 ∧ 0 ∉ digits 7 t ∧
    ∀ z, ReflTransGen (fun u v => 823543 ≤ u ∧ ZeroSplit 7 u v) t z →
      z ≤ 845486430620513036335402848567278325780455810752216401 := by
  induction ht with
  | refl =>
    refine ⟨by decide, by decide +kernel, ?_⟩
    intro z h
    rcases h.cases_head with e | ⟨_,h,_⟩
    · omega
    · have := h.1; omega
  | @tail x y _ e ih =>
    obtain ⟨hu,hd⟩ := zero_free_target e
    refine ⟨hu,hd,?_⟩
    intro z h
    by_cases hx : 823543 ≤ x
    · exact ih.2.2 _ (.head ⟨hx,e⟩ h)
    have hn := ih.1
    have hf := Nat.mod_lt x (by decide : 0 < 7)
    rcases (show (x%7 = 1 ∨ x%7 = 6) ∨ (x%7 = 2 ∨ x%7 = 5) ∨ (x%7 = 3 ∨ x%7 = 4)
      from by omega) with r|r|r
    · exact h1 x (by omega) ih.2.1 r y z e h
    · exact h2 x (by omega) ih.2.1 r y z e h
    · exact h3 x (by omega) ih.2.1 r y z e h

private theorem certify_path (L : List (List ℕ × List ℕ × List ℕ)) (m : ℕ) :
    let next := fun (s : ℕ × Bool) (t : List ℕ × List ℕ × List ℕ) =>
      let l := t.1
      let b := t.2.1
      let r := t.2.2
      (ofDigits 7 b,s.2 && decide (digits 7 (s.1^2) = l ++ b ++ r) &&
        decide (b ≠ []) && decide (0 ∉ b) &&
        decide (l = [] ∨ l.getLast? = some 0) && decide (r = [] ∨ r.head? = some 0))
    L.foldl next (2,true) = (m,true) → ReflTransGen (ZeroSplit 7) 2 m := by
  intro next h
  suffices ∀ (a : List (List ℕ × List ℕ × List ℕ)) (s : ℕ × Bool),
      (s.2 = true → ReflTransGen (ZeroSplit 7) 2 s.1) →
      (a.foldl next s).2 = true → ReflTransGen (ZeroSplit 7) 2 (a.foldl next s).1 by
    have f := this L (2,true) (fun _ => .refl)
    rw [h] at f
    exact f rfl
  intro a
  induction a with
  | nil => exact fun _ g => g
  | cons w a ih =>
    intro s hs
    rw [List.foldl_cons]
    apply ih
    intro ok
    rcases w with ⟨l,b,r⟩
    simp only [next,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨ht,he⟩,hb⟩,hn⟩,hl⟩,hr⟩ := ok
    apply (hs ht).tail
    exact ⟨l,b,r,he,hb,fun d hd eq => hn (eq ▸ hd),hl,hr,rfl⟩

/-!
## A reusable certificate for the three excursion bounds

Read four digits at a time. The code of a chunk is zero if all
four digits are nonzero and is 7^k if its first zero occurs at
position k, counting from the units digit. Positions beyond the
most significant digit are treated as zero.
-/

private theorem tag_digits (k n : ℕ) :
    let code := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev v => if v%7 = 0 then 1 else 7 * prev (v/7))
    ∃ p : List ℕ, 0 ∉ p ∧
      ((code k n = 0 ∧ p.length = k ∧ digits 7 n = p ++ digits 7 (n/7^k)) ∨
       (code k n = 7^p.length ∧ (digits 7 n = p ∨
        digits 7 n = p ++ 0 :: digits 7 (n/(7*7^p.length))))) := by
  let code := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev v => if v%7 = 0 then 1 else 7 * prev (v/7))
  change ∃ p : List ℕ, 0 ∉ p ∧
      ((code k n = 0 ∧ p.length = k ∧ digits 7 n = p ++ digits 7 (n/7^k)) ∨
       (code k n = 7^p.length ∧ (digits 7 n = p ∨
        digits 7 n = p ++ 0 :: digits 7 (n/(7*7^p.length)))))
  induction k generalizing n with
  | zero => exact ⟨[],by simp,.inl ⟨rfl,rfl,by simp⟩⟩
  | succ k ih =>
    have eq : code (k+1) n = if n%7 = 0 then 1 else 7 * code k (n/7) := rfl
    rw [eq]
    by_cases e : n%7 = 0
    · refine ⟨[],by simp,.inr ⟨by simp [e],?_⟩⟩
      by_cases a : n = 0
      · exact .inl (by simp [a])
      · exact .inr (by simpa [e] using (Nat.digits_eq_cons_digits_div (by decide : 1 < 7) a))
    rw [if_neg e]
    have dn := Nat.digits_eq_cons_digits_div (by decide : 1 < 7) (show n ≠ 0 by omega)
    obtain ⟨p,hp,ha⟩ := ih (n/7)
    refine ⟨n%7::p,by simp [Ne.symm e,hp],?_⟩
    rcases ha with ⟨h,l,d⟩ | ⟨h,d⟩
    · left
      refine ⟨by simp [h],by simp [l],?_⟩
      rw [dn,d,Nat.div_div_eq_div_mul,pow_succ']
      rfl
    · right
      refine ⟨by simp [h,pow_succ'],?_⟩
      rw [dn]
      rcases d with d | d
      · left;rw [d]
      · right
        rw [d,Nat.div_div_eq_div_mul,List.length_cons,pow_succ']
        rfl

private theorem tag_remainder (n : ℕ) :
    let code := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev v => if v%7 = 0 then 1 else 7 * prev (v/7))
    code 4 (n%2401) = code 4 n := by
  intro code
  have e0 : (n%2401)%7 = n%7 := by omega
  have e1 : n%2401/7%7 = n/7%7 := by omega
  have e2 : n%2401/7/7%7 = n/7/7%7 := by omega
  have e3 : n%2401/7/7/7%7 = n/7/7/7%7 := by omega
  have go (u : ℕ) : code 4 u =
      if u%7 = 0 then 1 else 7 * (if u/7%7 = 0 then 1 else 7 *
        (if u/7/7%7 = 0 then 1 else 7 * (if u/7/7/7%7 = 0 then 1 else 7 * 0))) := rfl
  rw [go,go n,e0,e1,e2,e3]

private theorem part_le (b l : List ℕ) (hb : b ∈ l.splitOn 0) :
    ofDigits 7 b ≤ ofDigits 7 l := by
  suffices ∀ (s p : List ℕ), 0 ∉ p → b ∈ (p ++ s).splitOn 0 →
      ofDigits 7 b ≤ ofDigits 7 (p ++ s) from this l [] (by simp) hb
  intro s
  induction s with
  | nil =>
    intro p hp h
    simp only [List.append_nil,List.splitOn_eq_singleton hp,List.mem_singleton] at h
    simp [h]
  | cons x s ih =>
    intro p hp h
    by_cases ex : x = 0
    · subst x
      rw [List.splitOn_append_cons_self_of_not_mem hp,List.mem_cons] at h
      rcases h with e|h
      · rw [e,ofDigits_append]
        omega
      have small := ih [] (by simp) h
      rw [List.nil_append] at small
      rw [ofDigits_append,ofDigits_cons,zero_add]
      have le := Nat.le_mul_of_pos_left (7 * ofDigits 7 s) (by positivity : 0 < 7^p.length)
      omega
    · rw [show p ++ x::s = (p ++ [x]) ++ s by simp] at *
      exact ih _ (by simp [hp,Ne.symm ex]) h

private theorem prefix_value {m : ℕ} {p r : List ℕ}
    (lt : ∀ d ∈ p, d < 7) (he : m = ofDigits 7 (p ++ r)) :
    m % 7^p.length = ofDigits 7 p := by
  rw [he,ofDigits_append,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.ofDigits_lt_base_pow_length (by decide) lt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5500 in
private theorem scan_ok
    (lookup : ℕ → ℕ)
    (table_ok : (List.range 2401).all (fun v =>
      Nat.beq (lookup v) ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev v => if v%7 = 0 then 1 else 7 * prev (v/7))) 4 v)) = true)
    (scan : (ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → Bool)
    (empty : ∀ f n m w, scan f 0 n m w = false)
    (read : ∀ f l n m w, scan f (l+1) n m w =
      let h := lookup (n%2401)
      bif Nat.beq h 0 then scan f l (n/2401) m (w*2401)
      else
        let r := n/(7*h)
        ((bif Nat.ble 5764801 (w*h) then f (m%(w*h)) else true) &&
         (bif Nat.ble 823543 r then scan f l r r 1 else true)))
    (f : ℕ → Bool) (l n m : ℕ) (q : List ℕ)
    (hq : 0 ∉ q) (lt : ∀ d ∈ q, d < 7)
    (he : m = ofDigits 7 (q ++ digits 7 n))
    (hs : scan f l n m (7^q.length) = true)
    (b : List ℕ) (hb : b ∈ (q ++ digits 7 n).splitOn 0)
    (big : 823543 ≤ ofDigits 7 b) : f (ofDigits 7 b) = true := by
  induction l generalizing n m q with
  | zero => rw [empty] at hs; exact (Bool.false_ne_true hs).elim
  | succ l ih =>
    have tab := List.all_eq_true.mp table_ok (n%2401)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    replace tab := Nat.eq_of_beq_eq_true tab
    have t := tag_remainder n
    dsimp only at t
    rw [t] at tab
    obtain ⟨p,hp,split⟩ := tag_digits 4 n
    rw [read] at hs
    dsimp only at hs
    have bound (r : List ℕ) (e : digits 7 n = p ++ r) :
        ∀ d ∈ q ++ p, d < 7 := by
      intro d hd
      rcases List.mem_append.mp hd with x|x
      · exact lt _ x
      · apply digits_lt_base (m:=n) (by decide)
        rw [e]
        simp [x]
    have no : 0 ∉ q ++ p := by simp [hq,hp]
    rcases split with ⟨z,len,ds⟩|⟨z,ds⟩
    · rw [tab,z] at hs
      change scan f l (n/2401) m (7^q.length*2401) = true at hs
      rw [ds,← List.append_assoc] at hb he
      apply ih (n/2401) m (q++p) no (bound _ ds) he _ hb
      rw [List.length_append,len,pow_add]
      exact hs
    have ne : Nat.beq (lookup (n%2401)) 0 = false := by
      rw [tab,z]
      exact Bool.eq_false_iff.mpr fun k => (by positivity : (7:ℕ)^p.length ≠ 0) (Nat.eq_of_beq_eq_true k)
    rw [ne,cond_false,Bool.and_eq_true] at hs
    obtain ⟨first,tail⟩ := hs
    have initial (r : List ℕ) (e : digits 7 n = p ++ r) (eq : b = q ++ p) :
        f (ofDigits 7 b) = true := by
      rw [eq] at big ⊢
      have low := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 7) (bound _ e)
      have enough : 5764801 ≤ 7^(q ++ p).length := by
        have hlen : 8 ≤ (q ++ p).length := by
          by_contra! h
          have w := Nat.pow_le_pow_right (by decide : 0 < 7)
            (show (q ++ p).length ≤ 7 by omega)
          exact (Nat.not_lt_of_ge w) (lt_of_le_of_lt big low)
        exact Nat.pow_le_pow_right (by decide : 0 < 7) hlen
      rw [e,← List.append_assoc] at he
      rw [tab,z,← pow_add,← List.length_append] at first
      rw [show Nat.ble 5764801 (7^(q++p).length)=true by rwa [Nat.ble_eq],
          cond_true,prefix_value (bound _ e) he] at first
      exact first
    rcases ds with e|e
    · rw [e,List.splitOn_eq_singleton no,List.mem_singleton] at hb
      exact initial [] (by simpa using e) hb
    · rw [e,← List.append_assoc,List.splitOn_append_cons_self_of_not_mem no,List.mem_cons] at hb
      rcases hb with eq|hb
      · exact initial _ e eq
      let r := n / (7 * 7 ^ p.length)
      have le : 823543 ≤ r := by
        have w := part_le b _ hb
        rw [ofDigits_digits] at w
        exact big.trans w
      rw [tab,z,show Nat.ble 823543 r=true by rwa [Nat.ble_eq],cond_true] at tail
      exact ih r r [] (by simp) (by simp) (ofDigits_digits 7 r).symm tail hb

-- The splitOn characterization also used by the base-six proof.
private theorem block_of_step {x y : ℕ} (h : ZeroSplit 7 x y) :
    ∃ b ∈ (digits 7 (x*x)).splitOn 0, y = ofDigits 7 b := by
  obtain ⟨l,b,r,hd,_,hn,hl,hr,hy⟩ := h
  have nz : 0 ∉ b := fun h => hn _ h rfl
  have hmem : b ∈ (b ++ r).splitOn 0 := by
    rcases hr with rfl | hr
    · simp [List.splitOn_eq_singleton nz]
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hr
    simp [List.splitOn_append_cons_self_of_not_mem nz]
  refine ⟨b,?_,hy⟩
  rw [← pow_two,hd,List.append_assoc]
  rcases hl with rfl | hl
  · exact hmem
  obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  simp only [List.append_assoc,List.singleton_append,List.splitOn_append_cons_self]
  exact List.mem_append_right _ hmem

private theorem all_digits (g : ℕ → ℕ → Bool)
    (go : ∀ k x, g (k+1) x = true → ∀ i, 1 ≤ i → i ≤ 6 → g k (7*x+i) = true)
    (checked : ∀ k, k ≤ 6 → g k 0 = true)
    (p : List ℕ) (nz : 0 ∉ p) (lt : ∀ d ∈ p, d < 7)
    (j : ℕ) (len : j + p.length ≤ 6) : g j (ofDigits 7 p) = true := by
  induction p generalizing j with
  | nil => exact checked _ (by simpa using len)
  | cons d p ih =>
    have hn : d ≠ 0 := fun e => nz (by simp [e])
    have hi : d < 7 := lt d (by simp)
    rw [ofDigits_cons,Nat.add_comm]
    apply go _ _ _ _ (by omega) (by omega)
    apply ih (fun e => nz (List.mem_cons_of_mem _ e)) (fun i h => lt i (List.mem_cons_of_mem _ h))
    simpa [add_assoc,add_left_comm,add_comm] using len

/- Evaluate a single pair of terminal digits. All computations are
transparent. The two recursion parameters count chunks and steps.
Only returning true has mathematical significance. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem excursion (a b : ℕ)
    (lookup : ℕ → ℕ)
    (table_ok : (List.range 2401).all (fun v =>
      Nat.beq (lookup v) ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev v => if v%7 = 0 then 1 else 7 * prev (v/7))) 4 v)) = true)
    (scan : (ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → Bool)
    (empty : ∀ f n m w, scan f 0 n m w = false)
    (read : ∀ f l n m w, scan f (l+1) n m w =
      let h := lookup (n%2401)
      bif Nat.beq h 0 then scan f l (n/2401) m (w*2401)
      else
        let r := n/(7*h)
        ((bif Nat.ble 5764801 (w*h) then f (m%(w*h)) else true) &&
         (bif Nat.ble 823543 r then scan f l r r 1 else true)))
    (walk : ℕ → ℕ → Bool)
    (base : ∀ x, walk 0 x = false)
    (advance : ∀ l x, walk (l+1) x =
      (Nat.ble x 845486430620513036335402848567278325780455810752216401 &&
       scan (walk l) 132 (x*x) (x*x) 1))
    (g : ℕ → ℕ → Bool)
    (start : ∀ x, g 0 x = (walk 385 (7*x+a) && walk 385 (7*x+b)))
    (loop : ∀ k x, g (k+1) x =
      (g k (7*x+1) && g k (7*x+2) && g k (7*x+3) &&
       g k (7*x+4) && g k (7*x+5) && g k (7*x+6)))
    (checked : ∀ k, k ≤ 6 → g k 0 = true)
    (x : ℕ) (small : x < 823543) (clean : 0 ∉ digits 7 x)
    (last : x%7 = a ∨ x%7 = b)
    (y z : ℕ) (e : ZeroSplit 7 x y)
    (path : ReflTransGen (fun u v => 823543 ≤ u ∧ ZeroSplit 7 u v) y z) :
    z ≤ 845486430620513036335402848567278325780455810752216401 := by
  have go : ∀ k u, g (k+1) u = true → ∀ i, 1 ≤ i → i ≤ 6 → g k (7*u+i) = true := by
    intro k u h i li hi
    rw [loop] at h
    simp only [Bool.and_eq_true] at h
    interval_cases i <;> tauto
  have nz : 0 ∉ digits 7 (x/7) := by
    by_cases h : x = 0
    · simp [h]
    rw [digits_eq_cons_digits_div (by decide) h] at clean
    exact fun u => clean (List.mem_cons_of_mem _ u)
  have short : (digits 7 (x/7)).length ≤ 6 :=
    (digits_length_le_iff (by decide : 1 < 7) _).mpr (by norm_num;omega)
  have init := all_digits g go checked _ nz (fun _ h => digits_lt_base (by decide) h)
    0 (by simpa)
  rw [ofDigits_digits,start,Bool.and_eq_true] at init
  have hx : walk 385 x = true := by
    have w := Nat.div_add_mod x 7
    rcases last with eq|eq
    · exact (show 7*(x/7)+a=x by omega) ▸ init.1
    · exact (show 7*(x/7)+b=x by omega) ▸ init.2
  have step (d u v : ℕ) (w : walk d u = true) (e : ZeroSplit 7 u v) :
      v < 823543 ∨ ∃ j, walk j v = true := by
    by_cases smallv : v < 823543
    · exact .inl smallv
    cases d with
    | zero => rw [base] at w;exact (Bool.false_ne_true w).elim
    | succ d =>
      rw [advance,Bool.and_eq_true] at w
      obtain ⟨t,ht,rfl⟩ := block_of_step e
      exact .inr ⟨d,scan_ok lookup table_ok scan empty read (walk d)
        132 (u*u) (u*u) [] (by simp) (by simp) (ofDigits_digits 7 _).symm
        w.2 t ht (Nat.le_of_not_lt smallv)⟩
  have reach : z < 823543 ∨ ∃ j, walk j z = true := by
    induction path with
    | refl => exact step _ _ _ hx e
    | tail _ edge ih =>
      rcases ih with h|⟨d,hd⟩
      · exact (Nat.not_lt_of_ge edge.1 h).elim
      exact step _ _ _ hd edge.2
  rcases reach with h|⟨j,h⟩
  · omega
  cases j with
  | zero => rw [base] at h;exact (Bool.false_ne_true h).elim
  | succ j =>
    rw [advance,Bool.and_eq_true,Nat.ble_eq] at h
    exact h.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem attained :
    ReflTransGen (ZeroSplit 7) 2 845486430620513036335402848567278325780455810752216401 := by
  apply certify_path [
    ([],[4],[]),
    ([],[2,2],[]),
    ([],[4,1,5],[]),
    ([],[2,3],[0,2,6,3]),
    ([],[4,5,3,1],[]),
    ([2,0],[6,3,4,2,2],[]),
    ([],[1,6,6],[0,4,1,4,4,5]),
    ([],[1,5],[0,2,5,6]),
    ([],[1,3,5,3],[]),
    ([],[1,6,5,3,6,1],[0,2]),
    ([],[1,5,5,2,6,3,6,3,1,5,3],[]),
    ([1,3,1,3,2,4,0],[4,5,6,2,6,1,1,1,1,4,4,1],[0,0,2]),
    ([2,0],[2,3,4,3,4,6,2,4],[0,4,2,4,6,5,3,0,1,3,1,5,2]),
    ([],[4,5,5,4,6,2,5,1,3,2],[0,6,5,3,5,2]),
    ([2,0,1,1,0],[1,1,1,3,2,2,5,3,3,5,4,3],[0,6]),
    ([],[1,2,3,1,5,1,1,1,1,3,5],[0,0,2,3,6,1,1,4,6,6,3,6,1]),
    ([1,4,3,1,4,3,6,6,0],[6,3,2,1,3,3,6,6,4],[0,5,1,4]),
    ([],[1,6,3,1,1,2],[0,2,3,0,3,1,4,6,1,6,3,3]),
    ([],[1,5,1,2,1,5,6,4],[0,5,4]),
    ([1,3,0],[4,4,6,1,1,2,5,4,6,2,4,3,3],[]),
    ([],[2,6,5,2,5,2,5,3,6,1,2,3,5,6,2,6],[0,4,3,2,0,5,4,2,5,1]),
    ([4,3,3,6,2,1,0,2,0],[1,2,4,1,4,6,4,2,3,6,1],[0,3,2,1,4,5,2,1,6,1,6,5]),
    ([],[1,4,5,5,2,5],[0,2,2,3,4,1,6,4,5,5,4,5,6,4,3]),
    ([],[1,1,6,4,6,2,6,6,2,1,1,4],[]),
    ([1,2,6,0,3,2,2,0],[2,4,1,5,1,6,5,1,3,2],[0,6,5,2,3,2]),
    ([4,2,1,3,0,0],[4,3,4,5,2,4,1,5],[0,0,4,0,6]),
    ([2,5,2,0],[2,3,2,5,6,2,4,4,4,2,6,3],[]),
    ([4,5,4,6,6,2,3,1,3,4,1,1,0,0,0],[1,6,5,6,4],[0,2,1,2]),
    ([],[1,5,5,1,4,5,2,5,3,3],[]),
    ([],[1,3,1,1,2,4,6,4,4,6,5,2,2,4,2,4,4,3,5,1],[]),
    ([1,6,4,2,5,2,2,6,1,4,1,1,1,4,1,1,5,0,0],[6,2,4,1,6,2,6,6,5,3,6,4,3,5,2,5,5,2,1,3],[]),
    ([1,1,0,1,6,6,5,3,3,6,4,4,0],[1,2,2,1,1,3,1,6,1,6,3],[0,1,5,0,2,1,4,4,2,6,2,6,4,1,3,1]),
    ([1,4,1,4,4,1,0],[5,6,4,1,2,2,4,2,5,2,4,1,1,1,2],[]),
    ([4,0,1,0],[2,4,5,2,2,4,6,2,1,1,5,2,1,1,1,1,2,3,3,2,1,2,6,4,4],[]),
    ([4,2,3,4,0,4,4,4,4,4,0,6,1,4,5,4,3,6,0],[3,3,3,5,1,3,4,2,4,6,1,1,2,1,5,3],[0,6,0,1,2,6,5,5,1,5,3,4,0,1,3]),
    ([],[2,5,1,3,3,5,4,5,3,6,2],[0,6,0,0,6,6,0,0,0,6,1,5,3,3,1,3,5,6,6,6,1]),
    ([],[4,6,3,5,4,6,5,2,4,2,4,4,4,5],[0,6,3,0,2,4,1,1]),
    ([2,1,4,1,1,2,6,2,5,4,1,6,0],[4,3,6,1,3,4,6,5,4,5,6,4],[0,4,4]),
    ([2,5,4,3,3,2,0,0],[4,2,4,6,2,6,5,2,2,1,5,6],[0,5,3,3]),
    ([],[2,4,3,6,2,1,6],[0,4,5,5,1,6,3,6,4,0,0,4,0,1,3,3,6]),
    ([],[4,2,2,3,2,3,5,6,1,1,2,3,3,5],[]),
    ([2,4,1,0,2,0,6,4,4,6,3,5,4,3,0,5,2,4,4,0],[1,6,1,1,3,1,2,4],[]),
    ([1,5,4,5,0],[1,1,2,6,6,3,3,2,4,4,2],[]),
    ([1,2,5,2,2,4,1,0,6,6,0,0],[3,2,3,2,4,5,3],[0,0,1]),
    ([],[2,6,2,6,2,1,5,5],[0,5,1,3,0,2]),
    ([4,3,5,5,0],[2,1,1,1,2,4,1,6,6,4,4],[]),
    ([],[4,4,5,6,4,2,6,5,6,2],[0,1,1,0,5,1,5,6,2,1,1,3]),
    ([],[2,6,4,5,6,5,3,3,3,1,4,5],[0,3,3,3,0,6,1,1]),
    ([4,3,6,5,5,0,5,3,0,5,0,0],[2,1,5,6,4,5,2,5,4,2,3,4],[]),
    ([4,4,0],[2,2,5,2,4,1,3,3],[0,5,1,4,6,1,0,2,6,4,0,6,2]),
    ([],[4,1,4,3,4,5,3,3],[0,4,3,1,6,6,4,1]),
    ([2,3,6,1,3,3,2,1,0],[4,3,2,6,3,5,1],[]),
    ([2,5,0],[1,3,1,1,6,6,4,3,1,3],[]),
    ([],[1,6,4,2,6,3,1],[0,1,5,6,4,1,0,2,4,3,2,3,1]),
    ([],[1,5,3,2,4,4,6,4,3],[0,0,3,2]),
    ([1,3,4,3,0],[3,5,1,5,2,4,3,2,3,1,5,6,1],[]),
    ([2,3,0,3,6,0],[5,6,1,2,3,4,6,6,4,5,5,1,3,4,2,6,6,5,3],[]),
    ([4,0,6,4,4,4,4,2,5,0,3,1,0],[3,3,2,6,2,4,3,5,4,2,2,6,5,1,6,5,3,3,2,1,2],[0,6,0,2]),
    ([2,5,2,2,3,5,4,3,6,0,6,0],[5,5,1,3,5,4,3,6,2,4,5,5,3,5,2,1,4,1,3,3,4,5,1,5],[0,6,4,5,4]),
    ([4,4,0,4,3,3,6,2,1,5,1,1,0,6,4,3,3,2,2,3,3,3,1,3,6,0,2,2,6,3,1,4,4,4,4,4,2,1,6,1,0],[3,5,4,3,4,6,3],[]),
    ([],[2,3,4,2,2,6,1,2,2,2,1,4,1,2],[]),
    ([4,5,5,0],[6,1,5,2,4,3,6,1,4],[0,2,2,0,3,1,1,6,3,1,2,5,6,4]),
    ([1,3,0],[1,6,5,6,4,3,3,1,6],[0,6,6,1,4,2]),
    ([],[1,5,5,1,4,4,3,2,6,5,1,4,2,4,2,4,3,5],[]),
    ([],[1,3,1,1,2,2,5,4,1,2,1,5,3,3,5,3,1,5,5,3,2,3,4,6,4,5],[0,1,2,4,1,6,0,3,2,4]),
    ([],[1,6,4,2,5,5,1,1,2,1,5,2,5,3,5,1,6],[0,0,5,1,0,0,1,4,3,2,4,6,1,4,0,2,5,2,3,2,0,3,1,6,4,0,0,0,4,1,6,6,3,4,4]),
    ([1,5,3,2,2,3,0,0,5,1,0],[1,6,4,5,4,2,1,3,6,1,3,1,1],[0,6,2,6,4,4,6,0,4,5]),
    ([1,5,3,1,2,0,0],[4,6,5,1,5,4,1,5,2,1,4,2,3,6,4,1,3,1],[]),
    ([2,1,6,2,4,2,4,0],[3,3,1,6,4,4,1,6,6,3,3,5,6,4,2,6],[0,1,4,4,6,2,3,6,6,0,2]),
    ([],[2,5,3,2,4,6,6,4,6,5,1,2,3,6,4,2,3,2,5,1,3,3,4,1,5,6,5,6,3,5,5,5],[]),
    ([],[4,6,4,1,2,6,4,5,6,2,1,4,2,2,1,1,3,5,4,6,4,3,5,5,6,6,4,4,1,3,4,4,2,6,6,5,1,5,2,6,4,2,5,3,3,5,1,1,4,2,5,6,5,6,1,3,1,2,6,1,5,6,5,4],[])]
  decide +kernel

theorem exact_maximum (a : H1) (b : H2) (c : H3) :
    IsGreatest {z | ReflTransGen (ZeroSplit 7) 2 z}
      845486430620513036335402848567278325780455810752216401 :=
  ⟨attained,fun _ h => (path_bound a b c h).2.2 _ .refl⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113917_R1_H2_R1.H2 :=
  fun a b c => ⟨_,exact_maximum a b c⟩

end OMA.R_oeis_a113917_R1_H2_R1_H2_R1
