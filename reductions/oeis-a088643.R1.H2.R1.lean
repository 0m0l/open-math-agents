/-
The small-factor estimate in binomial_interval_bound adapts Mathlib.NumberTheory.Bertrand.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the original estimate: Patrick Stevens, Bolton Bailey.
-/
import OMAReductions.R_oeis_a088643_R1

/-!
# Marking one vertex in the A088643 prime-sum walk

Credit: @i-qedaudit. Sequence: https://oeis.org/A088643.

The ordinary row starts at N. To test one candidate m without choosing it,
start the same greedy build from the history [m,N]. Until the ordinary row
chooses m, both walks have identical moves. Consequently m occurs if and
only if the marked walk either finishes at a prime neighbor of m, or moves
from such a neighbor into a smaller vertex of the same parity as m. For
m equal to 1 or 2 this second possibility is impossible. The endpoint
alone tests those two values.

If the ordinary row misses m, each of its visited prime neighbors has a
distinct successor strictly between m and N. Those successors satisfy a
finite bipartite matching condition. For a least missing m, vertices
below m and all neighbors of the terminal vertex are known to be visited.
Every subset of these forced prime neighbors must have at least as many
possible successors. The examples at 11 and 39 rule out endpoint and hole
pairs for which merely counting all slots of the correct parity is inconclusive.

The gap_for_least inequality uses the prime-count observation in project
note 838571. It also follows here from the matching. An elementary
central-binomial estimate yields a uniform lower bound of order N/log N
for the length of every row, and of order m/log m for the distance from a
least omission to the top. These bounds do not assume the coverage conjecture.

The two residual questions only apply outside a finite endgame. Once the
upper interval is exhausted and the unused low vertices are exactly 1
through 25 except for the odd current vertex, rigorous finite evaluation
proves coverage. Earlier project notes on A088643 describe this type of
endgame. The equality of continuations and the finite computations are
proved below from the original row definition. Independent finite search
in note 1286895 found this endgame at every start from 501 through
10,000,000.
-/

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma next_some {n y : ℕ} {r : List ℕ} (h : next n r = some y) :
    1 ≤ y ∧ y < n ∧ y ∉ r ∧ (y + r.getLast!).Prime ∧
      ∀ z, 1 ≤ z → z < n → z ∉ r → (z + r.getLast!).Prime → z ≤ y := by
  unfold next at h
  rw [List.head?_filter] at h
  rcases List.find?_eq_some_iff_append.mp h with ⟨hy, as, bs, parts, before⟩
  have valid : 1 ≤ y ∧ y ∉ r ∧ (y+r.getLast!).Prime := by simpa using hy
  have ordered := List.pairwise_reverse.mpr (List.pairwise_lt_range (n:=n))
  rw [parts] at ordered
  have yn : y<n := by
    apply List.mem_range.mp
    apply List.mem_reverse.mp
    rw [parts]
    simp
  refine ⟨valid.1, yn, valid.2.1, valid.2.2, ?_⟩
  intro z hz hzn hzu hzp
  have mem : z∈(List.range n).reverse := by simpa using hzn
  rw [parts] at mem
  rcases List.mem_append.mp mem with front | back
  · have hf := before z front
    simp [hz,hzu,hzp,-List.getLast!_eq_getLast?_getD] at hf
  · rcases List.mem_cons.mp back with rfl | tail
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 _ tail |>.le

lemma next_none {n : ℕ} {r : List ℕ} (h : next n r = none) {z : ℕ}
    (hz : 1 ≤ z) (hzn : z < n) (hp : (z+r.getLast!).Prime) : z∈r := by
  by_contra absent
  unfold next at h
  rw [List.head?_filter, List.find?_eq_none] at h
  have no := h z (by simpa using hzn)
  simp [hz,absent,hp,-List.getLast!_eq_getLast?_getD] at no

lemma prefix_mem {n fuel : ℕ} {r : List ℕ} : ∀ x∈r, x∈build n fuel r := by
  induction fuel generalizing r with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro x hx
    simp only [build]
    cases h : next n r with
    | none => exact hx
    | some y => exact ih x (List.mem_append_left [y] hx)

lemma final_state (n fuel : ℕ) (r : List ℕ) (distinct : r.Nodup)
    (inside : ∀ x∈r, x∈Finset.Icc 1 n) (enough : n<r.length+fuel) :
    (build n fuel r).Nodup ∧ (∀ x∈build n fuel r, x∈Finset.Icc 1 n) ∧
      next n (build n fuel r)=none := by
  induction fuel generalizing r with
  | zero =>
    have bound := Finset.card_le_card (show r.toFinset⊆Finset.Icc 1 n by
      intro x hx
      exact inside x (by simpa using hx))
    rw [List.toFinset_card_of_nodup distinct] at bound
    simp at bound
    omega
  | succ k ih =>
    simp only [build]
    cases h : next n r with
    | none => exact ⟨distinct,inside,h⟩
    | some y =>
      obtain ⟨yp,yn,yu,_,_⟩ := next_some h
      apply ih
      · exact (List.nodup_append.mpr ⟨distinct,by simp,by simpa [List.disjoint_singleton] using (show ∀ a∈r, a≠y from fun a ha e => yu (e ▸ ha))⟩)
      · intro x hx
        rcases List.mem_append.mp hx with ha | hb
        · exact inside x ha
        · have e : x=y := by simpa using hb
          exact Finset.mem_Icc.mpr (e ▸ ⟨yp,yn.le⟩)
      · simp; omega

lemma row_facts (n : ℕ) (hn : 0<n) : (row n).Nodup ∧
    (∀ x∈row n, x∈Finset.Icc 1 n) ∧ next n (row n)=none ∧ n∈row n := by
  obtain ⟨hd,hi,hs⟩ := final_state n n [n] (by simp) (by simp; omega) (by simp)
  exact ⟨hd,hi,hs,prefix_mem n (by simp)⟩

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma extend_matching (n m fuel : ℕ) (r : List ℕ) (mp : 1 ≤ m) (mn : m < n)
    (missing : m ∉ build n fuel r) (f g : ℕ → ℕ)
    (past : ∀ v∈r, v≠r.getLast! → (m+v).Prime →
      m < f v ∧ f v < n ∧ (f v+v).Prime ∧ f v∈r ∧ g (f v)=v) :
    ∃ F G : ℕ → ℕ, ∀ v∈build n fuel r, v≠(build n fuel r).getLast! → (m+v).Prime →
      m < F v ∧ F v < n ∧ (F v+v).Prime ∧ F v∈build n fuel r ∧ G (F v)=v := by
  induction fuel generalizing r f g with
  | zero => exact ⟨f,g,past⟩
  | succ k ih =>
    simp only [build] at missing ⊢
    cases h : next n r with
    | none =>
      rw [h] at missing
      exact ⟨f,g,past⟩
    | some y =>
      rw [h] at missing
      change m ∉ build n k (r++[y]) at missing
      let F (v : ℕ) := if v=r.getLast! then y else f v
      let G (z : ℕ) := if z=y then r.getLast! else g z
      apply ih (r++[y]) missing F G
      intro v hv hne hp
      have e : (r++[y]).getLast! = y := by simp
      have vy : v≠y := e ▸ hne
      have vr : v∈r := by
        rcases List.mem_append.mp hv with hvr | hvr
        · exact hvr
        · exact False.elim (vy (by simpa using hvr))
      have ys := next_some h
      by_cases vl : v=r.getLast!
      · have my : m≠y := fun he => missing (prefix_mem m (by simp [he]))
        have mr : m∉r := fun hmr => missing (prefix_mem m (List.mem_append_left [y] hmr))
        have hm : m ≤ y := ys.2.2.2.2 m mp mn mr (vl ▸ hp)
        have yp : (y+v).Prime := vl ▸ ys.2.2.2.1
        exact ⟨by simpa [F,vl] using lt_of_le_of_ne hm my,
          by simpa [F,vl] using ys.2.1,by simpa [F,vl] using yp,
          by simp [F,vl],by simp [F,G,vl]⟩
      · obtain ⟨big,small,prime,seen,inv⟩ := past v vr vl hp
        have fy : f v ≠ y := fun e => ys.2.2.1 (e ▸ seen)
        simpa only [F,if_neg vl,G,if_neg fy] using
          (show m < f v ∧ f v < n ∧ (f v+v).Prime ∧ f v∈r++[y] ∧ g (f v)=v from
            ⟨big,small,prime,List.mem_append_left [y] seen,inv⟩)

theorem matching_for_missing {n m : ℕ} (mp : 1 ≤ m) (mn : m < n) (missing : m ∉ row n) :
    ∃ F G : ℕ → ℕ, ∀ v∈row n, (m+v).Prime →
      m < F v ∧ F v < n ∧ (F v+v).Prime ∧ F v∈row n ∧ G (F v)=v := by
  obtain ⟨F,G,h⟩ := extend_matching n m n [n] mp mn missing id id (by simp)
  have hs := (row_facts n (by omega)).2.2.1
  refine ⟨F,G,?_⟩
  intro v hv hp
  apply h v hv _ hp
  intro e
  exact missing (next_none hs mp mn (e ▸ hp))

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

theorem hall_for_set {n m : ℕ} (mp : 1 ≤ m) (mn : m < n) (missing : m ∉ row n)
    (S : Finset ℕ) (hS : ∀ v∈S, v∈row n ∧ (m+v).Prime) :
    S.card ≤ (S.biUnion fun v => (Finset.Ioo m n).filter fun z => (z+v).Prime).card := by
  obtain ⟨F,G,partner⟩ := matching_for_missing mp mn missing
  have witnesses (v : ℕ) (hv : v∈S) : _ := partner v (hS v hv).1 (hS v hv).2
  apply Finset.card_le_card_of_injOn F
  · intro v hv
    obtain ⟨lo,hi,prime,_,_⟩ := witnesses v hv
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lo,hi⟩,prime⟩⟩
  · intro a ha b hb eq
    have ua := (witnesses a ha).2.2.2.2
    have ub := (witnesses b hb).2.2.2.2
    exact ua.symm.trans ((congrArg G eq).trans ub)

theorem forced_arithmetic_hall {n m t : ℕ} (mp : 1 ≤ m) (mn : m < n)
    (missing : m ∉ row n) (lower : ∀ v, 1 ≤ v → v < m → v∈row n)
    (last : (row n).getLast! = t) (S : Finset ℕ)
    (hS : ∀ v∈S, 1 ≤ v ∧ v ≤ n ∧ (m+v).Prime ∧
      (v < m ∨ v=n ∨ (v+t).Prime)) :
    S.card ≤ (S.biUnion fun v => (Finset.Ioo m n).filter fun z => (z+v).Prime).card := by
  obtain ⟨_,_,terminal,root⟩ := row_facts n (by omega)
  apply hall_for_set mp mn missing
  intro v hv
  obtain ⟨vp,vn,prime,why⟩ := hS v hv
  refine ⟨?_,prime⟩
  rcases why with less | rfl | near
  · exact lower v vp less
  · exact root
  · by_cases e : v=n
    · exact e ▸ root
    · exact next_none terminal vp (by omega) (last ▸ near)

theorem least_hole {n : ℕ} (hn : 0 < n) (fail : (row n).toFinset ≠ Finset.Icc 1 n) :
    ∃ m t : ℕ, 1 ≤ m ∧ m < n ∧ 1 ≤ t ∧ t ≤ n ∧ m≠t ∧ ¬(m+t).Prime ∧
    m∉row n ∧ (∀ v, 1 ≤ v → v < m → v∈row n) ∧ (row n).getLast! = t ∧
    ∀ S : Finset ℕ, (∀ v∈S, 1 ≤ v ∧ v ≤ n ∧ (m+v).Prime ∧
      (v < m ∨ v=n ∨ (v+t).Prime)) →
      S.card ≤ (S.biUnion fun v => (Finset.Ioo m n).filter fun z => (z+v).Prime).card := by
  obtain ⟨_,inside,terminal,root⟩ := row_facts n hn
  let U := Finset.Icc 1 n \ (row n).toFinset
  have nonempty : U.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro sub
    exact fail (Finset.Subset.antisymm (fun x hx => inside x (by simpa using hx)) sub)
  let m := U.min' nonempty
  have hm := Finset.mem_sdiff.mp (Finset.min'_mem U nonempty)
  have mp : 1 ≤ m := (Finset.mem_Icc.mp hm.1).1
  have bound : m ≤ n := (Finset.mem_Icc.mp hm.1).2
  have missing : m∉row n := fun h => hm.2 (List.mem_toFinset.mpr h)
  have mn : m < n := lt_of_le_of_ne bound (fun e => missing (e ▸ root))
  have smaller (v : ℕ) (vp : 1 ≤ v) (vm : v < m) : v∈row n := by
    by_contra absent
    have mem : v∈U := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨vp,by omega⟩,
      fun h => absent (List.mem_toFinset.mp h)⟩
    exact (not_le_of_gt vm) (Finset.min'_le U v mem)
  let t := (row n).getLast!
  have nonnil := List.ne_nil_of_mem root
  have seen : t∈row n := by
    simpa only [t,List.getLast!_eq_getLast?_getD,List.getLast?_eq_some_getLast nonnil,Option.getD_some]
      using List.getLast_mem nonnil
  have ht := Finset.mem_Icc.mp (inside t seen)
  exact ⟨m,t,mp,mn,ht.1,ht.2,fun e => missing (e ▸ seen),
    fun hp => missing (next_none terminal mp mn hp),missing,smaller,rfl,
    forced_arithmetic_hall mp mn missing smaller rfl⟩

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (row)

theorem eleven (t : ℕ) (ht : t=3 ∨ t=9) (last : (row 11).getLast! = t)
    (low : ∀ v, 1 ≤ v → v < 5 → v∈row 11) : 5∈row 11 := by
  by_contra missing
  let S : Finset ℕ := {2,8}
  have dom : ∀ v∈S, 1 ≤ v ∧ v ≤ 11 ∧ (5+v).Prime ∧ (v < 5 ∨ v=11 ∨ (v+t).Prime) := by
    rcases ht with rfl | rfl <;> decide
  have bound := forced_arithmetic_hall (by decide : 1 ≤ 5) (by decide : 5 < 11) missing low last S dom
  exact (not_le_of_gt (by decide : (S.biUnion fun v => (Finset.Ioo 5 11).filter fun z =>
    (z+v).Prime).card < S.card)) bound

theorem thirty_nine (t : ℕ) (ht : t=5 ∨ t=35) (last : (row 39).getLast! = t)
    (low : ∀ v, 1 ≤ v → v < 21 → v∈row 39) : 21∈row 39 := by
  by_contra missing
  let S : Finset ℕ := {2,8,20,26,32,38}
  have dom : ∀ v∈S, 1 ≤ v ∧ v ≤ 39 ∧ (21+v).Prime ∧ (v < 21 ∨ v=39 ∨ (v+t).Prime) := by
    rcases ht with rfl | rfl <;> decide
  have bound := forced_arithmetic_hall (by decide : 1 ≤ 21) (by decide : 21 < 39) missing low last S dom
  exact (not_le_of_gt (by decide : (S.biUnion fun v => (Finset.Ioo 21 39).filter fun z =>
    (z+v).Prime).card < S.card)) bound

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma last_mem {r : List ℕ} (ne : r≠[]) : r.getLast!∈r := by
  simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_eq_some_getLast ne,Option.getD_some]
    using List.getLast_mem ne

lemma extend_balance (n s fuel : ℕ) (r : List ℕ) (ne : r≠[])
    (pos : ∀ v∈r,0 < v)
    (bal : 2*(r.filter fun v => (v+s)%2==0).length+(n+s)%2+(r.getLast!+s)%2 = r.length+1) :
    2*((build n fuel r).filter fun v => (v+s)%2==0).length+(n+s)%2+
      ((build n fuel r).getLast!+s)%2 = (build n fuel r).length+1 := by
  induction fuel generalizing r with
  | zero => exact bal
  | succ k ih =>
    simp only [build]
    cases h : next n r with
    | none => exact bal
    | some y =>
      obtain ⟨yp,_,yu,prime,_⟩ := next_some h
      have previous := last_mem ne
      have prevpos := pos r.getLast! previous
      have different : y≠r.getLast! := fun e => yu (e ▸ previous)
      obtain ⟨j,hj⟩ := prime.odd_of_ne_two (by omega)
      apply ih _ (by simp)
      · intro v hv
        rcases List.mem_append.mp hv with hr | hy
        · exact pos v hr
        · have e : v=y := by simpa using hy
          omega
      · have length : (r++[y]).length=r.length+1 := by simp
        have last : (r++[y]).getLast! = y := by simp
        rw [length,last]
        by_cases ev : (y+s)%2=0
        · have size : ((r++[y]).filter fun v => (v+s)%2==0).length =
              (r.filter fun v => (v+s)%2==0).length+1 := by simp [List.filter_append,ev]
          rw [size]
          omega
        · have size : ((r++[y]).filter fun v => (v+s)%2==0).length =
              (r.filter fun v => (v+s)%2==0).length := by simp [List.filter_append,ev]
          rw [size]
          omega

lemma row_parity_bound (n s : ℕ) (hn : 0<n) :
    2*((row n).filter fun v => (v+s)%2==0).length ≤ (row n).length+1 := by
  have base : 2*([n].filter fun v => (v+s)%2==0).length+(n+s)%2+([n].getLast!+s)%2 =
      [n].length+1 := by
    by_cases e : (n+s)%2=0
    · simp [e]
    · simp [e]; omega
  have h := extend_balance n s n [n] (by simp) (by simpa using hn) base
  change 2*((row n).filter fun v => (v+s)%2==0).length+(n+s)%2+((row n).getLast!+s)%2 =
      (row n).length+1 at h
  omega

theorem terminal_prime_count (n : ℕ) (hn : 0<n) (t : ℕ) (last : (row n).getLast! = t) :
    2*((Finset.Ioc t (t+n)).filter fun p => p.Prime ∧ 2<p).card ≤ (row n).length+1 := by
  obtain ⟨_,_,stop,root⟩ := row_facts n hn
  have size : ((Finset.Ioc t (t+n)).filter fun p => p.Prime ∧ 2<p).card ≤
      ((row n).filter fun v => (v+(t+1))%2==0).toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p => p-t)
    · intro p hp
      obtain ⟨interval,prime,hp2⟩ := Finset.mem_filter.mp hp
      have lo := (Finset.mem_Ioc.mp interval).1
      have hi := (Finset.mem_Ioc.mp interval).2
      have inrow : p-t∈row n := by
        by_cases eq : p-t=n
        · exact eq ▸ root
        · apply next_none stop (by omega) (by omega)
          rwa [last, Nat.sub_add_cancel lo.le]
      obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨inrow,by simp; omega⟩
    · intro p hp q hq eq
      have pLo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have qLo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      dsimp at eq
      omega
  have counted := size.trans (List.toFinset_card_le _)
  exact (Nat.mul_le_mul_left 2 counted).trans (row_parity_bound n (t+1) hn)

end PrimeRows

namespace PrimeRows

open Nat

theorem binomial_interval_bound (u : ℕ) (hu : 2 < u) :
    u.centralBinom ≤ (2*u)^(Nat.sqrt (2*u)) * 4^(2*u/3) *
      (2*u)^(((Finset.Ioc u (2*u)).filter Nat.Prime).card) := by
  let h := 2*u/3
  let P := (Finset.range (h+1)).filter Nat.Prime
  let Q := (Finset.Ioc u (2*u)).filter Nat.Prime
  let f := fun x : ℕ => x^(u.centralBinom.factorization x)
  have up : 0 < u := by omega
  have twoU : 1 ≤ 2*u := by omega
  have disj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro p hP hQ
    have left := Finset.mem_range.mp (Finset.mem_filter.mp hP).1
    have right := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).1
    dsimp [h] at left
    omega
  have split : u.centralBinom = (∏ p∈P, f p) * ∏ p∈Q, f p := by
    rw [←Finset.prod_union disj]
    calc
      u.centralBinom = ∏ p∈Finset.range (2*u+1), f p := u.prod_pow_factorization_centralBinom.symm
      _ = ∏ p∈P∪Q, f p := by
        symm
        apply Finset.prod_subset
        · intro p hp
          rcases Finset.mem_union.mp hp with hP | hQ
          · have psmall := Finset.mem_range.mp (Finset.mem_filter.mp hP).1
            apply Finset.mem_range.mpr; dsimp [h] at psmall; omega
          · have pbig := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).2
            exact Finset.mem_range.mpr (by omega)
        · intro p hr absent
          by_cases pp : p.Prime
          · have top := Finset.mem_range.mp hr
            have ps : h < p := by
              by_contra! small
              exact absent (Finset.mem_union_left Q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp⟩))
            have pu : p ≤ u := by
              by_contra! large
              exact absent (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨large,by omega⟩,pp⟩))
            dsimp [h] at ps
            simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hu pu (by omega), pow_zero]
          · simp only [f,Nat.factorization_eq_zero_of_not_prime u.centralBinom pp,pow_zero]
  have low : (∏ p∈P, f p) ≤ (2*u)^(Nat.sqrt (2*u)) * 4^h := by
    rw [←Finset.prod_filter_mul_prod_filter_not P (· ≤ Nat.sqrt (2*u))]
    apply mul_le_mul'
    · calc
        _ ≤ ∏ _p∈P.filter (· ≤ Nat.sqrt (2*u)), (2*u) := Finset.prod_le_prod' fun p _ =>
          (Nat.pow_factorization_choose_le (mul_pos two_pos up) : f p ≤ 2*u)
        _ ≤ _ := by
          rw [Finset.prod_const]
          apply pow_right_mono₀ twoU
          have sub : P.filter (· ≤ Nat.sqrt (2*u)) ⊆ Finset.Icc 1 (Nat.sqrt (2*u)) := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hP,bound⟩
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hP).2.one_lt.le,bound⟩
          simpa using Finset.card_le_card sub
    · refine le_trans ?_ (primorial_le_four_pow h)
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp hp).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
      · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
  have high : (∏ p∈Q, f p) ≤ (2*u)^Q.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' fun _p _ => Nat.pow_factorization_choose_le (mul_pos two_pos up)
  exact split.le.trans (Nat.mul_le_mul low high)

end PrimeRows

namespace PrimeRows

open Filter
open scoped Topology

theorem log_interval_bound (u : ℕ) (hu : 4 ≤ u) :
    (u:ℝ)*Real.log 4/3 ≤
      (((Finset.Ioc u (2*u)).filter Nat.Prime).card:ℝ)*Real.log (2*(u:ℝ))+
      (Real.sqrt (2*(u:ℝ))+1)*Real.log (2*(u:ℝ)) := by
  let k := ((Finset.Ioc u (2*u)).filter Nat.Prime).card
  have lower := Nat.four_pow_lt_mul_centralBinom u hu
  have upper := binomial_interval_bound u (by omega)
  have bound : 4^u < u*((2*u)^(Nat.sqrt (2*u))*4^(2*u/3)*(2*u)^k) :=
    lower.trans_le (Nat.mul_le_mul_left u upper)
  have cast : (4:ℝ)^u < (u:ℝ)*((2*(u:ℝ))^(Nat.sqrt (2*u))*4^(2*u/3)*(2*(u:ℝ))^k) := by
    exact_mod_cast bound
  have lu : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have npos : 0 < 2*(u:ℝ) := by positivity
  have nonneg : 0≤Real.log (2*(u:ℝ)) := Real.log_nonneg (by linarith [show (4:ℝ)≤u by exact_mod_cast hu])
  have logged := Real.log_lt_log (by positivity) cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at logged
  simp only [Real.log_pow] at logged
  have div_floor : (↑(2*u/3):ℝ)*3 ≤ 2*(u:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*u) 3
  have sq : (Nat.sqrt (2*u):ℝ) ≤ Real.sqrt (2*(u:ℝ)) := by exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have lau : Real.log (u:ℝ) ≤ Real.log (2*(u:ℝ)) := Real.log_le_log lu (by linarith)
  have a := mul_le_mul_of_nonneg_right div_floor (Real.log_nonneg (show (1:ℝ)≤4 by norm_num))
  have b := mul_le_mul_of_nonneg_right sq nonneg
  change (u:ℝ)*Real.log 4/3 ≤ (k:ℝ)*Real.log (2*(u:ℝ))+
      (Real.sqrt (2*(u:ℝ))+1)*Real.log (2*(u:ℝ))
  linarith

lemma sqrt_log_error : Tendsto (fun u : ℕ => (Real.sqrt (2*(u:ℝ))+1)*Real.log (2*(u:ℝ))/(u:ℝ))
    atTop (𝓝 0) := by
  have half := (isLittleO_log_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).tendsto_div_nhds_zero
  have whole := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  simp only [←Real.sqrt_eq_rpow] at half
  simp only [Real.rpow_one] at whole
  have dbl : Tendsto (fun u : ℕ => 2*(u:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h := ((half.add whole).const_mul 2).comp dbl
  simp only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with u hu
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have yp : 0 < 2*(u:ℝ) := by positivity
  have sp := Real.sqrt_pos.mpr yp
  change 2*(Real.log (2*(u:ℝ))/Real.sqrt (2*(u:ℝ)) + Real.log (2*(u:ℝ))/(2*(u:ℝ))) = _
  field_simp [sp.ne',up.ne']
  nlinarith only [congrArg (fun z : ℝ => Real.log (2*(u:ℝ))*z) (Real.sq_sqrt yp.le)]

theorem dyadic_count_asymptotic (c : ℝ) (hc : c < Real.log 4/3) :
    ∀ᶠ u : ℕ in atTop, c*(u:ℝ) ≤
      (((Finset.Ioc u (2*u)).filter Nat.Prime).card:ℝ)*Real.log (2*(u:ℝ)) := by
  have small := sqrt_log_error.eventually (gt_mem_nhds (show 0 < Real.log 4/3-c by linarith))
  filter_upwards [small,eventually_ge_atTop 4] with u he hu
  have pos : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have h := (div_lt_iff₀ pos).mp he
  linarith [log_interval_bound u hu]

end PrimeRows

namespace PrimeRows

open Filter
open OMA.S_oeis_a088643 (row)

theorem row_length_asymptotic (c : ℝ) (hc : c < Real.log 4/3) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ ((row n).length+1 : ℕ)*Real.log (2*(n:ℝ)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dyadic_count_asymptotic c hc)
  filter_upwards [eventually_ge_atTop (2*M+8)] with n hn
  let t := (row n).getLast!
  obtain ⟨_,inside,_,root⟩ := row_facts n (by omega)
  have tBounds := Finset.mem_Icc.mp (inside t (last_mem (List.ne_nil_of_mem root)))
  let u := (n+t)/2
  have uM : M ≤ u := by dsimp [u]; omega
  have ut : t ≤ u := by dsimp [u]; omega
  have un : u ≤ n := by dsimp [u]; omega
  have nu : n ≤ 2*u := by dsimp [u]; omega
  have nu' : 2*u ≤ t+n := by dsimp [u]; omega
  have u4 : 4 ≤ u := by dsimp [u]; omega
  let Q := (Finset.Ioc u (2*u)).filter Nat.Prime
  have sub : Q ⊆ (Finset.Ioc t (t+n)).filter fun p => p.Prime ∧ 2<p := by
    intro p hp
    obtain ⟨a,pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp a
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,pr,by omega⟩
  have count : 2*Q.card ≤ (row n).length+1 :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans (terminal_prime_count n (by omega) t rfl)
  have countR : 2*(Q.card:ℝ) ≤ (↑(row n).length:ℝ)+1 := by exact_mod_cast count
  have up : 0 < 2*(u:ℝ) := by
    have h : (4:ℝ)≤u := by exact_mod_cast u4
    linarith
  have lg : Real.log (2*(u:ℝ)) ≤ Real.log (2*(n:ℝ)) := Real.log_le_log up (by exact_mod_cast Nat.mul_le_mul_left 2 un)
  have nn : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*n by omega))
  have rhs := mul_le_mul_of_nonneg_right countR nn
  have step := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) Q.card)
  have localBound : c*(u:ℝ) ≤ (Q.card:ℝ)*Real.log (2*(u:ℝ)) := hM u uM
  push_cast
  by_cases nonneg : 0 ≤ c
  · have initial := mul_le_mul_of_nonneg_left (show (n:ℝ)≤2*(u:ℝ) by exact_mod_cast nu) nonneg
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge nonneg) (Nat.cast_nonneg n)).trans
      (mul_nonneg (by positivity) nn)

end PrimeRows

namespace PrimeRows

open Filter
open OMA.S_oeis_a088643 (row)

theorem gap_for_least {m n : ℕ} (mp : 2 ≤ m) (mn : m < n)
    (missing : m∉row n) (least : ∀ v, 1 ≤ v → v < m → v∈row n) :
    2*((Finset.Ioc m (2*m)).filter Nat.Prime).card ≤ n-1-m := by
  let P := (Finset.Ioc m (2*m)).filter Nat.Prime
  obtain ⟨F,G,hFG⟩ := matching_for_missing (by omega : 1 ≤ m) mn missing
  have info (p : ℕ) (hp : p∈P) :
      m < p ∧ m < F (p-m) ∧ F (p-m) < n ∧ F (p-m)%2=m%2 ∧ G (F (p-m))=p-m := by
    obtain ⟨a,pp⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp a
    have strict : p < 2*m := by
      apply lt_of_le_of_ne hi
      intro e
      have prime2 : (2*m).Prime := e ▸ pp
      rcases Nat.prime_mul_iff.mp prime2 with h | h <;> omega
    have pr : (m+(p-m)).Prime := by rwa [Nat.add_sub_of_le lo.le]
    obtain ⟨bound,top,edge,_,inv⟩ := hFG (p-m) (least _ (by omega) (by omega)) pr
    obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨l,hl⟩ := edge.odd_of_ne_two (by omega)
    exact ⟨lo,bound,top,by omega,inv⟩
  have count : P.card ≤ (Finset.Icc 1 ((n-1-m)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (F (p-m)-m)/2)
    · intro p hp
      change (F (p-m)-m)/2 ∈ Finset.Icc 1 ((n-1-m)/2)
      obtain ⟨_,lo,hi,parity,_⟩ := info p hp
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro p hp q hq eq
      obtain ⟨pm,a,_,b,inv⟩ := info p hp
      obtain ⟨qm,c,_,d,inv'⟩ := info q hq
      dsimp at eq
      have pair : F (p-m)=F (q-m) := by omega
      have same := inv.symm.trans ((congrArg G pair).trans inv')
      omega
  have h : P.card ≤ (n-1-m)/2 := by simpa using count
  change 2*P.card ≤ n-1-m
  omega

theorem gap_asymptotic (c : ℝ) (hc : c < Real.log 4/3) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m < n → m∉row n →
      (∀ v, 1 ≤ v → v < m → v∈row n) →
        2*c*(m:ℝ) ≤ ((n:ℝ)-(m:ℝ))*Real.log (2*(m:ℝ)) := by
  filter_upwards [dyadic_count_asymptotic c hc,eventually_ge_atTop 2] with m bound mp
  intro n mn missing least
  have g := gap_for_least mp mn missing least
  have g' : 2*((Finset.Ioc m (2*m)).filter Nat.Prime).card + m ≤ n := by omega
  have gR : 2*(((Finset.Ioc m (2*m)).filter Nat.Prime).card:ℝ)+(m:ℝ) ≤ (n:ℝ) := by exact_mod_cast g'
  have nn : 0 ≤ Real.log (2*(m:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*m by omega))
  have h := mul_le_mul_of_nonneg_right gR nn
  linarith

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma marked_last {r : List ℕ} (ne : r≠[]) (m : ℕ) : (m::r).getLast! = r.getLast! := by
  cases r with
  | nil => contradiction
  | cons _ _ => rfl

lemma choose_best {n y : ℕ} {r : List ℕ} (yp : 1≤y) (yn : y<n) (unused : y∉r)
    (prime : (y+r.getLast!).Prime) (maximal : ∀ z, 1≤z → z<n → z∉r → (z+r.getLast!).Prime → z≤y) :
    next n r=some y := by
  cases h : next n r with
  | none => exact False.elim (unused (next_none h yp yn prime))
  | some z =>
    obtain ⟨zp,zn,zu,zpr,largest⟩ := next_some h
    have yz := largest y yp yn unused prime
    have zy := maximal z zp zn zu zpr
    congr 1
    omega

lemma next_mark {n m : ℕ} {r : List ℕ} (ne : r≠[]) (avoid : next n r≠some m) :
    next n (m::r)=next n r := by
  have last := marked_last ne m
  cases h : next n r with
  | none =>
    cases marked : next n (m::r) with
    | none => rfl
    | some y =>
      obtain ⟨yp,yn,yu,prime,_⟩ := next_some marked
      rw [last] at prime
      exact False.elim (yu (List.mem_cons_of_mem _ (next_none h yp yn prime)))
  | some y =>
    have diff : y≠m := fun eq => avoid (eq ▸ h)
    obtain ⟨yp,yn,yu,prime,largest⟩ := next_some h
    apply choose_best yp yn (by simp [diff,yu]) (by rwa [last])
    intro z zp zn zu zpr
    apply largest z zp zn (fun hz => zu (List.mem_cons_of_mem _ hz))
    rwa [last] at zpr

lemma paired_build {n m : ℕ} (fuel : ℕ) (r : List ℕ) (ne : r≠[])
    (missing : m∉build n fuel r) : build n fuel (m::r) = m::build n fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ k ih =>
    cases h : next n r with
    | none =>
      have agree := next_mark (n:=n) (m:=m) ne (by simp [h])
      simp only [build,agree,h]
    | some y =>
      simp only [build,h] at missing
      have ym : y≠m := fun e => missing (prefix_mem m (by simp [e]))
      have agree := next_mark (n:=n) (m:=m) ne (by simp [h,ym])
      simp only [build,agree,h]
      exact ih (r++[y]) (by simp) missing

lemma build_stops {n : ℕ} {r : List ℕ} (stop : next n r=none) :
    ∀ j : ℕ, build n j r=r
  | 0 => rfl
  | _+1 => by simp [build,stop]

lemma build_add (n i j : ℕ) (r : List ℕ) : build n (i+j) r=build n j (build n i r) := by
  induction i generalizing r with
  | zero => simp [build]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [build]
    cases h : next n r with
    | none => exact (build_stops h j).symm
    | some y => exact ih _

lemma build_increasing {n i j : ℕ} (ij : i≤j) (r : List ℕ) {v : ℕ} (h : v∈build n i r) :
    v∈build n j r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [build_add]
  exact prefix_mem v h

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

theorem deleted_test {n m : ℕ} (mp : 1 ≤ m) (mn : m < n) :
    m∈row n ↔ ∃ i ≤ n, (m+(build n i [m,n]).getLast!).Prime ∧
      ∀ y, next n (build n i [m,n])=some y → y < m := by
  have hold (k : ℕ) : (build n k [n]) ≠ [] :=
    List.ne_nil_of_mem (prefix_mem (r:=[n]) (n:=n) (fuel:=k) n (by simp))
  constructor
  · intro seen
    let P (i : ℕ) := m∈build n i [n]
    have existsP : ∃ i, P i := ⟨n,seen⟩
    let s := Nat.find existsP
    have hs : P s := Nat.find_spec existsP
    have sn : s≤n := Nat.find_min' existsP seen
    have s0 : s≠0 := by
      intro e
      have mem : m∈[n] := by simpa [P,e,build] using hs
      have eq : m=n := by simpa using mem
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero s0
    have avoid : m∉build n k [n] := Nat.find_min existsP (show k < s by omega)
    let r := build n k [n]
    have marked : build n k [m,n]=m::r := paired_build k [n] (by simp) avoid
    have add : build n (k+1) [n]=build n 1 r := build_add n k 1 [n]
    have newMem : m ∈ build n 1 r := by
      rw [←add]
      change P (Nat.succ k)
      rwa [←hk]
    have first : next n r=some m := by
      cases h : next n r with
      | none => exact False.elim (avoid (by simpa [build,h] using newMem))
      | some z =>
        have seen' : m∈r++[z] := by simpa [build,h] using newMem
        obtain before | after := List.mem_append.mp seen'
        · exact False.elim (avoid before)
        · have eq : m=z := by simpa using after
          simp [eq]
    have chosen := next_some first
    have last := marked_last (hold k) m
    refine ⟨k,by omega,?_,?_⟩
    · rw [marked,last]
      exact chosen.2.2.2.1
    · intro y h
      rw [marked] at h
      obtain ⟨yp,yn,yu,prime,_⟩ := next_some h
      rw [last] at prime
      have small := chosen.2.2.2.2 y yp yn (fun hy => yu (List.mem_cons_of_mem _ hy)) prime
      exact lt_of_le_of_ne small (fun e => yu (by simp [e]))
  · rintro ⟨i,hin,openAt,pick⟩
    by_contra missing
    have terminal := (row_facts n (by omega)).2.2.1
    have stable : build n (n+1) [n]=row n := by
      rw [build_add]
      exact build_stops terminal 1
    have absent : m∉build n (i+1) [n] := fun h => missing (stable ▸ build_increasing (by omega) [n] h)
    have now : m∉build n i [n] := fun h => absent (build_increasing (by omega) [n] h)
    let r := build n i [n]
    have marked : build n i [m,n]=m::r := paired_build i [n] (by simp) now
    have last := marked_last (hold i) m
    rw [marked,last] at openAt
    cases h : next n r with
    | none => exact now (next_none h mp mn openAt)
    | some y =>
      have ym : y≠m := by
        intro e
        apply absent
        rw [build_add]
        change m∈build n 1 r
        simp [build,h,e]
      have agree := next_mark (n:=n) (m:=m) (hold i) (by simpa [r,h] using (show y≠m from ym))
      have hpick := pick y (by rw [marked,agree]; exact h)
      have high := (next_some h).2.2.2.2 m mp mn now openAt
      omega

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma marked_final {n m : ℕ} (mp : 1 ≤ m) (mn : m < n) :
    (∀ v∈build n n [m,n], 1 ≤ v ∧ v ≤ n) ∧ next n (build n n [m,n])=none := by
  obtain ⟨_,inside,terminal⟩ := final_state n n [m,n] (by simp; omega)
    (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> apply Finset.mem_Icc.mpr <;> omega)
    (by simp)
  exact ⟨fun v hv => Finset.mem_Icc.mp (inside v hv),terminal⟩

theorem endpoint_or_lower {n m : ℕ} (mp : 1 ≤ m) (mn : m < n) :
    m∈row n ↔ (m+(build n n [m,n]).getLast!).Prime ∨
    ∃ i < n, ∃ y, 1 ≤ y ∧ y < m ∧ y%2=m%2 ∧
      (m+(build n i [m,n]).getLast!).Prime ∧ next n (build n i [m,n])=some y := by
  obtain ⟨inside,stop⟩ := marked_final mp mn
  rw [deleted_test mp mn]
  constructor
  · rintro ⟨i,hin,prime,below⟩
    let r := build n i [m,n]
    cases h : next n r with
    | none =>
      left
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hin
      have eq : build n n [m,n]=r := by
        calc
          build n n [m,n] = build n (i+j) [m,n] := congrArg (fun k => build n k [m,n]) hj
          _ = build n j r := build_add n i j _
          _ = r := build_stops h j
      rw [eq]
      exact prime
    | some y =>
      right
      have il : i<n := lt_of_le_of_ne hin (fun eq => by subst i; rw [stop] at h; contradiction)
      have ys := next_some h
      have small := below y h
      have mr : m∈r := prefix_mem m (by simp)
      have lastIn := last_mem (List.ne_nil_of_mem mr)
      have lastP := (inside _ (build_increasing hin _ lastIn)).1
      have distinct : y≠r.getLast! := fun e => ys.2.2.1 (e ▸ lastIn)
      have yp := ys.1
      have yp' := ys.2.2.2.1
      change (m+r.getLast!).Prime at prime
      obtain ⟨a,ha⟩ := prime.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := yp'.odd_of_ne_two (by omega)
      exact ⟨i,il,y,yp,small,by omega,prime,h⟩
  · rintro (endPr | ⟨i,hin,y,_,small,_,prime,chosen⟩)
    · exact ⟨n,le_rfl,endPr,fun y yy => by rw [stop] at yy; contradiction⟩
    · refine ⟨i,hin.le,prime,?_⟩
      intro x hx
      rw [chosen] at hx
      exact (Option.some.inj hx) ▸ small

theorem parity_minimum {n m : ℕ} (mp : 1 ≤ m) (small : m ≤ 2) (mn : m < n) :
    m∈row n ↔ (m+(build n n [m,n]).getLast!).Prime := by
  rw [endpoint_or_lower mp mn]
  constructor
  · rintro (h | ⟨i,_,y,yp,ym,parity,_,_⟩)
    · exact h
    · omega
  · exact Or.inl

end PrimeRows

namespace PrimeRows

open OMA.S_oeis_a088643 (next build row)

lemma next_same {a b : ℕ} {r s : List ℕ} (last : r.getLast! = s.getLast!)
    (free : ∀ x, (1 ≤ x ∧ x < a ∧ x∉r) ↔ (1 ≤ x ∧ x < b ∧ x∉s)) :
    next a r=next b s := by
  cases original : next a r with
  | none =>
    cases alternate : next b s with
    | none => rfl
    | some y =>
      obtain ⟨yp,yn,yu,prime,_⟩ := next_some alternate
      obtain ⟨vp,vn,vu⟩ := (free y).mpr ⟨yp,yn,yu⟩
      exact False.elim (vu (next_none original vp vn (last ▸ prime)))
  | some y =>
    symm
    obtain ⟨yp,yn,yu,prime,best⟩ := next_some original
    obtain ⟨zp,zn,zu⟩ := (free y).mp ⟨yp,yn,yu⟩
    apply choose_best zp zn zu (last ▸ prime)
    intro v vp vn vu pr
    obtain ⟨ap,an,au⟩ := (free v).mpr ⟨vp,vn,vu⟩
    exact best v ap an au (last ▸ pr)

theorem same_tail {a b : ℕ} (fuel : ℕ) (r s : List ℕ) (last : r.getLast!=s.getLast!)
    (free : ∀ x, (1 ≤ x ∧ x < a ∧ x∉r) ↔ (1 ≤ x ∧ x < b ∧ x∉s)) :
    ∃ tail : List ℕ, build a fuel r=r++tail ∧ build b fuel s=s++tail := by
  induction fuel generalizing r s with
  | zero => exact ⟨[],by simp [build],by simp [build]⟩
  | succ k ih =>
    have agree := next_same last free
    cases h : next a r with
    | none =>
      have other := agree.symm.trans h
      exact ⟨[],by simp [build,h],by simp [build,other]⟩
    | some y =>
      have other := agree.symm.trans h
      have modified (v : ℕ) :
          (1 ≤ v ∧ v<a ∧ v∉r++[y]) ↔ (1 ≤ v ∧ v<b ∧ v∉s++[y]) := by
        by_cases eq : v=y
        · simp [eq]
        · simpa [eq] using free v
      obtain ⟨tail,ha,hb⟩ := ih (r++[y]) (s++[y]) (by simp) modified
      exact ⟨y::tail,by simpa [build,h] using ha,by simpa [build,other] using hb⟩

theorem restart {n k : ℕ} (kn : k ≤ n) (hk : 1 ≤ k)
    (last : (build n (n-k) [n]).getLast! = k)
    (band : ∀ x, x∈build n (n-k) [n] ↔ k ≤ x ∧ x ≤ n) :
    (row n).toFinset = (build n (n-k) [n]).toFinset ∪ (row k).toFinset := by
  let r := build n (n-k) [n]
  have avail (x : ℕ) : (1 ≤ x ∧ x<n ∧ x∉r) ↔ (1 ≤ x ∧ x<k ∧ x∉[k]) := by
    simp only [r,band,List.mem_singleton]
    omega
  obtain ⟨tail,new,old⟩ := same_tail k r [k] (by simpa using last) avail
  have split : row n = build n k r := by
    unfold row
    conv_lhs => enter [2]; rw [show n=n-k+k by omega]
    exact build_add n (n-k) k [n]
  change row k = [k]++tail at old
  rw [split,new,old]
  ext x
  simp only [List.mem_toFinset,List.mem_append,Finset.mem_union,List.mem_singleton]
  have kmem : k∈r := (band k).mpr ⟨le_rfl,kn⟩
  change (x∈r ∨ x∈tail) ↔ x∈r ∨ x=k ∨ x∈tail
  aesop

lemma endgame_rows : ∀ v ∈ Finset.Icc 1 25, Odd v →
    (build 26 25 [v]).toFinset = Finset.Icc 1 25 := by decide

lemma small_rows : ∀ n ∈ Finset.Icc 1 25, (row n).toFinset = Finset.Icc 1 n := by decide

theorem clean_endgame {n : ℕ} (hn : 26 ≤ n) :
    let r := build n (n-25) [n]
    let v := r.getLast!
    1 ≤ v → v ≤ 25 → Odd v →
    (∀ x, x∈r ↔ x=v ∨ (25 < x ∧ x ≤ n)) →
    (row n).toFinset = Finset.Icc 1 n := by
  dsimp only
  let r := build n (n-25) [n]
  let v := r.getLast!
  intro vlo vhi odd band
  change 1 ≤ v at vlo
  change v ≤ 25 at vhi
  change Odd v at odd
  have avail (x : ℕ) : (1 ≤ x ∧ x<n ∧ x∉r) ↔ (1 ≤ x ∧ x<26 ∧ x∉[v]) := by
    change (1 ≤ x ∧ x<n ∧ x∉build n (n-25) [n]) ↔ _
    simp only [band,List.mem_singleton]
    change (1 ≤ x ∧ x<n ∧ ¬(x=v ∨ (25<x ∧ x≤n))) ↔ (1 ≤ x ∧ x<26 ∧ x≠v)
    omega
  obtain ⟨tail,new,old⟩ := same_tail 25 r [v] (by simp [v]) avail
  have low := endgame_rows v (Finset.mem_Icc.mpr ⟨vlo,vhi⟩) odd
  rw [old] at low
  have all : row n=r++tail := by
    calc
      row n = build n ((n-25)+25) [n] := by rw [Nat.sub_add_cancel (by omega : 25≤n)]; rfl
      _ = build n 25 r := build_add n (n-25) 25 [n]
      _ = r++tail := new
  rw [all]
  ext x
  have member := Finset.ext_iff.mp low x
  simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_Icc] at member ⊢
  have mem : x∈r ↔ x=v ∨ (25<x ∧ x≤n) := band x
  rw [mem]
  constructor
  · rintro ((eq | high) | present)
    · exact ⟨eq ▸ vlo,eq ▸ vhi.trans (by omega)⟩
    · exact ⟨by omega,high.2⟩
    · obtain ⟨xp,xsmall⟩ := member.mp (Or.inr present)
      exact ⟨xp,by omega⟩
  · rintro ⟨xp,xn⟩
    by_cases small : x ≤ 25
    · rcases member.mpr ⟨xp,small⟩ with eq | present
      · exact Or.inl (Or.inl eq)
      · exact Or.inr present
    · exact Or.inl (Or.inr ⟨by omega,xn⟩)

end PrimeRows

namespace OMA.R_oeis_a088643_R1_H2_R1
open OMA.S_oeis_a088643 (next build row)
open PrimeRows

/-- For each of the two smallest vertices of its parity, only the final endpoint must be tested. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n+1 → ¬(2*n+1).Prime → Odd (n+1) →
  let r := build (n+1) (n+1-25) [n+1]
  ¬(1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
      ∀ x, x∈r ↔ x=r.getLast! ∨ (25 < x ∧ x ≤ n+1)) →
  ∀ m : ℕ, 1 ≤ m → m ≤ 2 → m < n+1 → (m+(build (n+1) (n+1) [m,n+1]).getLast!).Prime

/-- Once the final endpoint has failed the prime test, an internal move into a smaller
vertex of the same parity is necessary. The possible m pass the dyadic gap and all Hall tests. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n+1 → ¬(2*n+1).Prime → Odd (n+1) →
  let r := build (n+1) (n+1-25) [n+1]
  ¬(1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
      ∀ x, x∈r ↔ x=r.getLast! ∨ (25 < x ∧ x ≤ n+1)) →
  ∀ m : ℕ, 3 ≤ m → m < n+1 →
  let W := build (n+1) (n+1) [m,n+1]
  let t := W.getLast!
  ¬(m+t).Prime →
  (∀ v, 1 ≤ v → v < m → v∈W) →
  2*((Finset.Ioc m (2*m)).filter Nat.Prime).card ≤ n-m →
  (∀ S : Finset ℕ, (∀ v∈S, 1 ≤ v ∧ v ≤ n+1 ∧ (m+v).Prime ∧
      (v < m ∨ v=n+1 ∨ (v+t).Prime)) →
      S.card ≤ (S.biUnion fun v => (Finset.Ioo m (n+1)).filter fun z => (z+v).Prime).card) →
  ∃ i < n+1, ∃ y, 1 ≤ y ∧ y < m ∧ y%2=m%2 ∧
    (m+(build (n+1) i [m,n+1]).getLast!).Prime ∧ next (n+1) (build (n+1) i [m,n+1])=some y

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1.H2 := by
  intro h1 h2 n _hn hp ho
  by_contra fail
  have large : 26 ≤ n+1 := by
    by_contra! small
    exact fail (small_rows (n+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  let r := build (n+1) (n+1-25) [n+1]
  have mixed : ¬(1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
      ∀ x, x∈r ↔ x=r.getLast! ∨ (25 < x ∧ x ≤ n+1)) := by
    rintro ⟨lo,hi,odd,band⟩
    exact fail (clean_endgame large lo hi odd band)
  obtain ⟨m,t,mp,mn,_,_,_,notPrime,missing,least,last,hall⟩ :=
    least_hole (n:=n+1) (by omega) fail
  by_cases small : m≤2
  · exact missing ((parity_minimum mp small mn).mpr (h1 n large hp ho mixed m mp small mn))
  have pair : build (n+1) (n+1) [m,n+1] = m::row (n+1) :=
    paired_build (n+1) [n+1] (by simp) missing
  have root := (row_facts (n+1) (by omega)).2.2.2
  have markLast : (build (n+1) (n+1) [m,n+1]).getLast! = t := by
    rw [pair,marked_last (List.ne_nil_of_mem root),last]
  have low : ∀ v, 1 ≤ v → v < m → v∈build (n+1) (n+1) [m,n+1] := by
    rw [pair]
    exact fun v vp vm => List.mem_cons_of_mem m (least v vp vm)
  have gap := gap_for_least (by omega : 2 ≤ m) mn missing least
  have test := h2 n large hp ho mixed m (by omega) mn (by rwa [markLast]) low
    (by simpa using gap) (by rw [markLast]; exact hall)
  exact missing ((endpoint_or_lower mp mn).mpr (Or.inr test))

end OMA.R_oeis_a088643_R1_H2_R1
