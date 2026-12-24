import OMAReductions.R_oeis_a330288_R1

-- Step oeis-a330288.R1.H2: hypothesis H2 of reduction oeis-a330288.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a330288.lean of this repository (added by the merged PRs titled oeis-a330288: #59953 by @max-otc, #135378 by @vaedprasad),
-- reused below in shortened form (same argument), with its final theorem folded into OMA.solution:
-- for n >= 60 the suffix invariant keeps an odd entry and the length bound forces an all-odd final list; n < 60 is checked in the kernel.

/-!
# The parity conjecture for OEIS A330288

Ali Sada defined this sequence. Jon E. Schoenfield conjectured in December 2019
that its only even term is a(4). Source: https://oeis.org/A330288.

The proof counts odd entries and marks outputs of merges with more than
two copies of the least odd value or more than one copy of the least even
value. After the initial pairs have been processed, the number of odd
entries exceeds twice the number of marks. This inequality persists under
each subsequent merge. The cases below 60 are evaluated in the kernel.

Lean statement by @max-otc (#59953). The termination and maximum lemmas
below adapt @rkdownie12's reduction (#133347). The parity-of-total-sum
cases were previously handled by @Zejzz (#130421, #130427).
-/

namespace OMA.S_oeis_a330288

abbrev Token := ℕ × Bool
def vals (g : List Token) : List ℕ := g.map Prod.fst
def clean (g : List Token) : List ℕ := vals (g.filter (!·.2))
def odds (g : List Token) : ℕ := (g.filter (·.1 % 2 == 1)).length
def marks (g : List Token) : ℕ := (g.filter Prod.snd).length
def small (m : ℕ) (g : List Token) : ℕ := (g.filter (·.1 ≤ 2*m)).length
def keepT (o e : ℕ) (g : List Token) : List Token :=
  g.filter (fun t => t.1 ≠ o ∧ t.1 ≠ e)
def generated (o e co ce : ℕ) : Token := (o*co+e*ce, co>2 ∨ ce>1)
def pref : ℕ → List Token
  | 0 => []
  | k+1 =>
    let g := pref k
    let o := 2*k+1
    let e := 2*k+2
    keepT o e g ++ [generated o e (1+(vals g).count o) (1+(vals g).count e)]

theorem pref_large (k : ℕ) : ∀ t ∈ pref k, 2*k < t.1 := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    intro t ht
    rw [pref] at ht
    rcases List.mem_append.mp ht with ht | ht
    · simp [keepT] at ht
      have := ih _ ht.1
      omega
    · obtain rfl := List.mem_singleton.mp ht
      simp only [generated]
      nlinarith

theorem clean_keep_sub (o e : ℕ) (g : List Token) :
    (clean (keepT o e g)).Sublist (clean g) :=
  ((List.filter_sublist (l := g)).filter _).map _

theorem clean_append_token (g : List Token) (t : Token) :
    clean (g ++ [t]) = clean g ++ (if t.2 then [] else [t.1]) := by
  cases t with | mk v m => cases m <;> simp [clean, vals]

theorem pref_add_good (l : List ℕ) (k v : ℕ) (hdup : l.Nodup)
    (ho : ∀ x ∈ l, x%2=1 → x ≤ 4*k-1)
    (he : ∀ x ∈ l, x%2=0 → x ≤ 6*k-2)
    (hv : (v=4*k+3) ∨ (v=6*k+4)) :
    (l ++ [v]).Nodup ∧
    (∀ x ∈ (l ++ [v]), x%2=1 → x ≤ 4*(k+1)-1) ∧
    (∀ x ∈ (l ++ [v]), x%2=0 → x ≤ 6*(k+1)-2) := by
  have notin : v ∉ l := by
    intro hm
    rcases hv with hv | hv
    · have := ho v hm (by omega); omega
    · have := he v hm (by omega); omega
  constructor
  · exact hdup.append (List.nodup_singleton _) (List.disjoint_singleton.2 notin)
  constructor
  · intro x hx hp
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · specialize ho x hx hp; omega
    · omega
  · intro x hx hp
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · specialize he x hx hp; omega
    · omega

theorem pref_clean (k : ℕ) : (clean (pref k)).Nodup ∧
    (∀ x ∈ clean (pref k), x % 2 = 1 → x ≤ 4*k-1) ∧
    (∀ x ∈ clean (pref k), x % 2 = 0 → x ≤ 6*k-2) := by
  induction k with
  | zero => simp [pref, clean, vals]
  | succ k ih =>
    obtain ⟨hd, ho, he⟩ := ih
    have sub := clean_keep_sub (2*k+1) (2*k+2) (pref k)
    have hs := fun x hx => ho x (sub.subset hx)
    have ht := fun x hx => he x (sub.subset hx)
    simp only [pref, clean_append_token, generated]
    generalize (vals (pref k)).count (2*k+1) = r
    generalize (vals (pref k)).count (2*k+2) = s
    split_ifs with hb
    · rw [List.append_nil]
      exact ⟨hd.sublist sub, fun x hx h => by have := hs x hx h; omega,
        fun x hx h => by have := ht x hx h; omega⟩
    · simp at hb
      obtain rfl : s = 0 := by omega
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · exact pref_add_good _ k _ (hd.sublist sub) hs ht (.inl (by ring))
      · exact pref_add_good _ k _ (hd.sublist sub) hs ht (.inr (by ring))

theorem original_step (o e : ℕ) (tail : List ℕ) (g : List Token)
    (ho : o % 2 = 1) (he : e = o+1)
    (ht : ∀ x ∈ tail, e < x) (hg : ∀ x ∈ vals g, o ≤ x) :
    step (o :: e :: (tail ++ vals g)) =
      tail ++ vals (keepT o e g ++ [generated o e (1+(vals g).count o) (1+(vals g).count e)]) := by
  let L := o :: e :: (tail ++ vals g)
  have hne : o ≠ e := by omega
  have he0 : e % 2 = 0 := by omega
  have hlo : ∀ x ∈ L, o ≤ x := by
    intro x hx
    simp only [L, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | h | h
    · exact le_rfl
    · omega
    · exact Nat.le_of_lt ((by omega : o < e).trans (ht _ h))
    · exact hg _ h
  have hmo : (L.filter (fun x => x % 2 == 1)).min? = some o := by
    apply List.min?_eq_some_iff.mpr
    exact ⟨by simp [L,ho], fun b hb => hlo _ (List.mem_filter.mp hb).1⟩
  have hme : (L.filter (fun x => x % 2 == 0)).min? = some e := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨by simp [L,he0], ?_⟩
    intro b hb
    obtain ⟨hh, hh0⟩ := List.mem_filter.mp hb
    have hb0 : b % 2 = 0 := by simpa using hh0
    have := hlo _ hh
    omega
  have hto : o ∉ tail := fun h => by have := ht o h; omega
  have hte : e ∉ tail := fun h => by have := ht e h; omega
  have hco : L.count o = 1+(vals g).count o := by
    simp [L,List.count_append,Ne.symm hne,List.count_eq_zero_of_not_mem hto,Nat.add_comm]
  have hce : L.count e = 1+(vals g).count e := by
    simp [L,List.count_append,hne,List.count_eq_zero_of_not_mem hte,Nat.add_comm]
  change step L = _
  rw [step, hmo, hme]
  change L.filter _ ++ [o * L.count o + e * L.count e] = _
  rw [hco,hce]
  simp [L, List.filter_append, vals, keepT, generated, List.filter_map, Function.comp_def]
  intro x hx
  have := ht x hx
  omega

theorem pref_bridge (n k : ℕ) (hn : 2*k ≤ n) :
    step^[k] (List.range' 1 n) = List.range' (2*k+1) (n-2*k) ++ vals (pref k) := by
  induction k with
  | zero => simp [pref,vals]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), show n - 2*k = (n-2*(k+1))+1+1 by omega,
      List.range'_succ, List.range'_succ]
    have ht : ∀ x ∈ List.range' (2*k+1+1+1) (n-2*(k+1)), 2*k+1+1 < x := fun x hx => by
      simp at hx; omega
    simpa [pref, Nat.mul_succ, Nat.add_assoc] using
      original_step (2*k+1) (2*k+1+1) _ (pref k) (by omega) rfl ht (List.forall_mem_map.2 (pref_large k))

/-- After fifteen rounds the surviving generated tokens are completely explicit. -/
theorem prefix15_certificate :
    (pref 15).length = 9 ∧ odds (pref 15) = 5 ∧ marks (pref 15) = 0 := by
  decide +kernel

theorem prefix_keep_counts (m k : ℕ) (hk : k < m) (g : List Token) :
    odds (keepT (2*k+1) (2*k+2) g) + (vals g).count (2*k+1) = odds g ∧
    marks (keepT (2*k+1) (2*k+2) g) ≤ marks g ∧
    small m (keepT (2*k+1) (2*k+2) g) + (vals g).count (2*k+1) + (vals g).count (2*k+2) = small m g := by
  have hodd : (2*k+1)%2=1 := by omega
  have heven : (2*k+2)%2=0 := by omega
  have ho : 2*k+1 ≤ 2*m := by omega
  have he : 2*k+2 ≤ 2*m := by omega
  induction g with
  | nil => simp [odds, keepT, marks, small, vals]
  | cons t g ih =>
    obtain ⟨x,b⟩ := t
    by_cases hx : x = 2*k+1
    · subst x
      cases b <;> simp [vals, keepT, marks, odds, small, hodd, ho] at * <;> omega
    · by_cases hy : x = 2*k+2
      · subst x
        cases b <;> simp [vals, keepT, marks, odds, small, heven, he] at * <;> omega
      · by_cases h0 : x%2=1 <;> by_cases h1 : x ≤ 2*m <;> cases b <;>
          simp [vals, keepT, marks, odds, small, hx, hy, h0, h1] at * <;> omega

def gpot (m : ℕ) (g : List Token) : ℤ := (odds g : ℤ) - 2*(marks g : ℤ) - 2*(small m g : ℤ)

theorem prefix_append_counts (m : ℕ) (g : List Token) (v : ℕ) (p : Prop) [Decidable p] :
    odds (g ++ [(v,decide p)]) = odds g + v%2 ∧
    marks (g ++ [(v,decide p)]) = marks g + (if p then 1 else 0) ∧
    small m (g ++ [(v,decide p)]) = small m g + (if v ≤ 2*m then 1 else 0) := by
  by_cases hp : p <;> by_cases h : v%2=1 <;> by_cases hs : v ≤ 2*m <;>
    simp [odds, marks, small, List.filter_append, h, hs, hp] <;> omega

theorem prefix_generated_gain (m k : ℕ) (hk : k < m) :
    gpot m (pref k) + 1 - (if k < m/2 then 2 else 0) ≤ gpot m (pref (k+1)) := by
  let x := (vals (pref k)).count (2*k+1)
  let y := (vals (pref k)).count (2*k+2)
  let w := (2*k+1)*(1+x)+(2*k+2)*(1+y)
  let q := keepT (2*k+1) (2*k+2) (pref k)
  have cm : odds q + x = odds (pref k) ∧ marks q ≤ marks (pref k) ∧
    small m q + x+y = small m (pref k) := prefix_keep_counts m k hk _
  have ca := prefix_append_counts m q w (1+x>2 ∨ 1+y>1)
  have wp : w % 2 = (x+1)%2 := by simp [w, Nat.add_mod, Nat.mul_mod]; omega
  have wlo : 4*k+3 ≤ w := by dsimp [w]; nlinarith [Nat.zero_le ((2*k+1)*x), Nat.zero_le ((2*k+2)*y)]
  change gpot m (pref k) + 1 - _ ≤ gpot m (q ++ [(w, decide (1+x>2 ∨ 1+y>1))])
  unfold gpot
  rw [ca.1, ca.2.1, ca.2.2, wp]
  split_ifs <;> omega

theorem pref_energy (m : ℕ) (hm : 30 ≤ m) : 2 ≤ (odds (pref m):ℤ) - 2*(marks (pref m):ℤ) := by
  have (k : ℕ) (hk : 15 ≤ k) (hk' : k ≤ m) : 2 + (k:ℤ) - 2*(min k (m/2) : ℕ) ≤ gpot m (pref k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have := prefix15_certificate
      have : small m (pref 15) ≤ (pref 15).length := List.length_filter_le _ _
      unfold gpot
      omega
    | succ k hk ih =>
      have := prefix_generated_gain m k (by omega)
      have := ih (by omega)
      split_ifs at * <;> omega
  have := this m (by omega) le_rfl
  unfold gpot at this
  omega

/-- Any unmatched original odd number is marked before the suffix begins. -/
def cut (n : ℕ) : List Token :=
  if n%2=1 then (n,true) :: pref (n/2) else pref (n/2)

theorem cut_vals (n : ℕ) :
    vals (cut n) = List.range' (2*(n/2)+1) (n-2*(n/2)) ++ vals (pref (n/2)) := by
  by_cases h : n%2=1
  · rw [show n-2*(n/2) = 1 by omega, show 2*(n/2)+1 = n by omega]
    simp [cut,h,vals,List.range']
  · rw [show n-2*(n/2) = 0 by omega]
    simp [cut,h,List.range']

theorem cut_large (n : ℕ) : ∀ t ∈ cut n, 2*(n/2) < t.1 := by
  intro t ht
  by_cases h : n%2=1
  · simp [cut,h] at ht
    rcases ht with rfl | ht
    · dsimp; omega
    · exact pref_large _ t ht
  · exact pref_large _ t (by simpa [cut,h] using ht)

theorem cut_clean (n : ℕ) : clean (cut n) = clean (pref (n/2)) := by
  by_cases h : n%2=1 <;> simp [cut,h,clean,vals]

theorem cut_odds_of_energy (n : ℕ)
    (h : 2 ≤ (odds (pref (n/2)) : ℤ) - 2*(marks (pref (n/2)) : ℤ)) :
    2 * marks (cut n) < odds (cut n) := by
  by_cases hn' : n%2=1
  · simp only [cut, hn', ↓reduceIte]
    have hmark : marks ((n,true) :: pref (n/2)) = marks (pref (n/2))+1 := by simp [marks]
    have hodd : odds ((n,true) :: pref (n/2)) = odds (pref (n/2))+1 := by simp [odds,hn']
    rw [hmark,hodd]
    omega
  · simp [cut,hn']
    omega

abbrev retained (o e : ℕ) (t : ℕ × Bool) := decide (t.1 ≠ o ∧ t.1 ≠ e)
abbrev taggedOdd (t : ℕ × Bool) := t.1 % 2 == 1

theorem odd_count_split (g : List (ℕ × Bool)) (o e : ℕ)
    (ho : o % 2 = 1) (he : e % 2 = 0) :
    g.countP taggedOdd = (g.filter (retained o e)).countP taggedOdd + (g.map Prod.fst).count o := by
  have hne : o ≠ e := by omega
  induction g with
  | nil => simp
  | cons t g ih =>
    rcases t with ⟨v,b⟩
    by_cases hvo : v = o
    · subst v; simp [retained, taggedOdd, ho, ih] at *
      omega
    by_cases hve : v = e
    · subst v; simp [retained, taggedOdd, he, Ne.symm hne, ih] at *
    · by_cases hv : v % 2 = 1 <;>
        simp [retained, taggedOdd, hvo, hve, hv, ih] at * <;> omega

theorem mark_count_split (g : List (ℕ × Bool)) (o e : ℕ) (hne : o ≠ e) :
    g.countP Prod.snd + ((g.filter (fun t => !t.2)).map Prod.fst).count o +
      ((g.filter (fun t => !t.2)).map Prod.fst).count e =
      (g.filter (retained o e)).countP Prod.snd + (g.map Prod.fst).count o +
        (g.map Prod.fst).count e := by
  induction g with
  | nil => simp
  | cons t g ih =>
    rcases t with ⟨v,b⟩
    by_cases hvo : v = o
    · subst v; cases b <;> simp [retained, hne] at * <;> omega
    by_cases hve : v = e
    · subst v; cases b <;> simp [retained, Ne.symm hne] at * <;> omega
    · cases b <;> simp [retained, hvo, hve] at * <;> omega


theorem suffix_budget {g : List Token} (o e : ℕ)
    (ho : o % 2 = 1) (he : e % 2 = 0) (hd : (clean g).Nodup)
    (hpos : 2 * marks g < odds g)
    (hco : 0 < (vals g).count o) (hce : 0 < (vals g).count e) :
    let ng := keepT o e g ++ [generated o e ((vals g).count o) ((vals g).count e)]
    2 * marks ng < odds ng := by
  let co := (vals g).count o
  let ce := (vals g).count e
  let kg := keepT o e g
  let v := o*co+e*ce
  have hs : odds g = odds kg + co := by
    simpa [odds, kg, co, vals, keepT, retained, taggedOdd, List.countP_eq_length_filter] using
      odd_count_split g o e ho he
  have hm : marks g + (clean g).count o + (clean g).count e = marks kg + co + ce := by
    simpa [marks, kg, co, ce, vals, clean, keepT, retained, List.countP_eq_length_filter] using
      mark_count_split g o e (by omega)
  have hc (x : ℕ) : (clean g).count x ≤ 1 := by rw [hd.count]; split <;> omega
  have h1 := hc o
  have h2 := hc e
  have hv : v % 2 = co % 2 := by simp [v, Nat.add_mod, Nat.mul_mod, ho, he]
  have hb : marks (kg ++ [generated o e co ce]) =
      marks kg + (if 2 < co ∨ 1 < ce then 1 else 0) := by
    by_cases h1 : 2 < co <;> by_cases h2 : 1 < ce <;> simp [marks, generated, h1, h2]
  have hx : odds (kg ++ [generated o e co ce]) =
      odds kg + (if co % 2 = 1 then 1 else 0) := by
    by_cases h : co % 2 = 1 <;> simp [odds, generated, ← show v=o*co+e*ce from rfl, hv, h]
  change 2 * marks (kg ++ [generated o e co ce]) < odds (kg ++ [generated o e co ce])
  rw [hb, hx]
  change 0 < co at hco
  change 0 < ce at hce
  split_ifs <;> omega

def SuffixState (l : List ℕ) : Prop :=
  ∃ (g : List Token) (a b : ℕ), vals g = l ∧
    (∀ x ∈ vals g, x % 2 = 1 → a < x) ∧
    (∀ x ∈ vals g, x % 2 = 0 → b < x) ∧
    (clean g).Nodup ∧
    (∀ x ∈ clean g, x % 2 = 1 → x ≤ a+b) ∧
    (∀ x ∈ clean g, x % 2 = 0 → x ≤ 2*a+b) ∧
    2 * marks g < odds g

theorem suffix_step (l : List ℕ) (H : SuffixState l) : SuffixState (step l) := by
  unfold step
  split
  · rename_i o e hmo hme
    rcases H with ⟨g,a,b,rfl,hlO,hlE,hd,hO,hE,hpos⟩
    have hom := (List.min?_eq_some_iff.mp hmo)
    have hem := (List.min?_eq_some_iff.mp hme)
    have hob : o ∈ vals g ∧ o % 2 = 1 := by simpa using hom.1
    have heb : e ∈ vals g ∧ e % 2 = 0 := by simpa using hem.1
    have ha := hlO o hob.1 hob.2
    have hb := hlE e heb.1 heb.2
    let co := (vals g).count o
    let ce := (vals g).count e
    let kg := keepT o e g
    let t := generated o e co ce
    have hco : 0 < co := List.count_pos_iff.mpr hob.1
    have hce : 0 < ce := List.count_pos_iff.mpr heb.1
    have hval : vals kg = (vals g).filter (fun x => decide (x ≠ o ∧ x ≠ e)) := by
      simp [kg, vals, keepT, List.filter_map, Function.comp_def]
    have hsub : (clean kg).Sublist (clean g) := clean_keep_sub o e g
    have htv : t.1 % 2 = co % 2 := by
      simp [t, generated, Nat.add_mod, Nat.mul_mod, hob.2, heb.2]
    have hgt : o < t.1 ∧ e < t.1 := by
      change o < o * co + e * ce ∧ e < o * co + e * ce
      have := Nat.le_mul_of_pos_right o hco
      have := Nat.le_mul_of_pos_right e hce
      omega
    have hcleant (h : t.2 = false) :
        (t.1 % 2 = 1 → t.1 = o+e) ∧ (t.1 % 2 = 0 → t.1 = 2*o+e) := by
      have hh : ¬ (co > 2 ∨ ce > 1) := by simpa [t, generated] using h
      have hh1 : ce = 1 := by omega
      rcases (show co = 1 ∨ co = 2 by omega) with h1 | h1 <;>
        simp [t, generated, h1, hh1, Nat.add_mod, hob.2, heb.2] <;> omega
    have hclean : clean (kg ++ [t]) = if t.2 then clean kg else clean kg ++ [t.1] := by
      cases h : t.2 <;> simp [clean, vals, h]
    have hvals : vals (kg ++ [t]) = vals kg ++ [t.1] := by simp [vals]
    refine ⟨kg ++ [t],o,e,by rw [hvals, hval]; rfl,?_,?_,?_,?_,?_,suffix_budget o e hob.2 heb.2 hd hpos hco hce⟩
    · intro x hx hx1
      rw [hvals, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hval] at hx
        have h := List.mem_filter.mp hx
        have hn : x ≠ o ∧ x ≠ e := by simpa using h.2
        have hh := hom.2 x (List.mem_filter.mpr ⟨h.1, by simpa using hx1⟩)
        omega
      · simpa using ((List.mem_singleton.mp hx).symm ▸ hgt.1 : o < x)
    · intro x hx hx0
      rw [hvals, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hval] at hx
        have h := List.mem_filter.mp hx
        have hn : x ≠ o ∧ x ≠ e := by simpa using h.2
        have hh := hem.2 x (List.mem_filter.mpr ⟨h.1, by simpa using hx0⟩)
        omega
      · simpa using ((List.mem_singleton.mp hx).symm ▸ hgt.2 : e < x)
    · rw [hclean]
      cases h : t.2 with
      | true => simpa using hd.sublist hsub
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_append, List.nodup_singleton,
          List.mem_singleton, forall_eq, true_and]
        refine ⟨hd.sublist hsub, ?_⟩
        intro x hx heq
        subst x
        have hm := hsub.subset hx
        have hg := hcleant h
        by_cases hh : t.1 % 2 = 1
        · have := hO _ hm hh
          have := hg.1 hh
          omega
        · have hz : t.1 % 2 = 0 := by omega
          have := hE _ hm hz
          have := hg.2 hz
          omega
    · intro x hx hx1
      rw [hclean] at hx
      split at hx
      · have := hO _ (hsub.subset hx) hx1
        omega
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := hO _ (hsub.subset hx) hx1
          omega
        · have hf : t.2 = false := by simp_all
          exact (hcleant hf).1 hx1 |>.le
    · intro x hx hx0
      rw [hclean] at hx
      split at hx
      · have := hE _ (hsub.subset hx) hx0
        omega
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := hE _ (hsub.subset hx) hx0
          omega
        · have hf : t.2 = false := by simp_all
          exact (hcleant hf).2 hx0 |>.le
  · exact H

theorem suffix_iter (l : List ℕ) (g : List Token) (m k : ℕ) (hm : 1 ≤ m) (hp : vals g = l)
    (hl : ∀ x ∈ vals g, 2*m < x) (hd : (clean g).Nodup)
    (hO : ∀ x ∈ clean g, x % 2 = 1 → x ≤ 4*m-1)
    (hE : ∀ x ∈ clean g, x % 2 = 0 → x ≤ 6*m-2)
    (hpos : 2 * marks g < odds g) :
    ∃ x ∈ step^[k] l, x % 2 = 1 := by
  have H : SuffixState l := by
    refine ⟨g,2*m-1,2*m,hp,?_,?_,hd,?_,?_,hpos⟩
    · intro x hx _; have := hl x hx; omega
    · intro x hx _; exact hl x hx
    · intro x hx ho; have := hO x hx ho; omega
    · intro x hx he; have := hE x hx he; omega
  obtain ⟨g',a,b,hp',-,-,-,-,-,hp0⟩ := Function.Iterate.rec SuffixState H suffix_step k
  obtain ⟨t,ht,h1⟩ := List.length_filter_pos_iff.1 (show 0 < odds g' by omega)
  rw [← hp']
  exact ⟨t.1, List.mem_map_of_mem ht, by simpa using h1⟩

theorem step_fix (l : List ℕ) (h : ¬((∃ x ∈ l, x % 2 = 1) ∧ ∃ x ∈ l, x % 2 = 0)) : step l = l := by
  unfold step
  split
  · rename_i o e ho he
    exact (h ⟨⟨o, by simpa using List.min?_mem ho⟩, e, by simpa using List.min?_mem he⟩).elim
  · rfl

theorem step_shrinks (l : List ℕ) (h : (∃ x ∈ l, x % 2 = 1) ∧ ∃ x ∈ l, x % 2 = 0) :
    (step l).length < l.length := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h0⟩ := h
  cases ho : (l.filter (· % 2 == 1)).min? with
  | none => simp_all [List.filter_eq_nil_iff]
  | some o =>
  cases he : (l.filter (· % 2 == 0)).min? with
  | none => simp_all [List.filter_eq_nil_iff]
  | some e =>
  have hoM := List.min?_mem ho
  have heM := List.min?_mem he
  simp at hoM heM
  have hoe : o ≠ e := by omega
  have := (List.length_filter_lt_length_iff_exists (l := l.erase e)
    (p := fun x => decide (x ≠ o ∧ x ≠ e))).2 ⟨o, (List.mem_erase_of_ne hoe).2 hoM.1, by simp⟩
  rw [← List.erase_filter, List.erase_of_not_mem (by simp), List.length_erase_of_mem heM.1] at this
  simp only [step, ho, he, List.length_append, List.length_singleton]
  omega

theorem length_le_of_both (l : List ℕ) (k : ℕ) (ho : ∃ x ∈ step^[k] l, x % 2 = 1)
    (he : ∃ x ∈ step^[k] l, x % 2 = 0) : (step^[k] l).length + k ≤ l.length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ho he ⊢
    by_cases hb : (∃ x ∈ l, x % 2 = 1) ∧ ∃ x ∈ l, x % 2 = 0
    · have := step_shrinks l hb
      have := ih _ ho he
      omega
    · rw [step_fix l hb, Function.iterate_fixed (step_fix l hb)] at ho he
      exact absurd ⟨ho, he⟩ hb

theorem small_cert : ∀ n < 60, 0 < n → n ≠ 4 → a n % 2 = 1 := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

end OMA.S_oeis_a330288

open OMA.S_oeis_a330288 in
theorem OMA.solution : OMA.R_oeis_a330288_R1.H2 := by
  intro n hn h4 _
  by_cases hs : n < 60
  · exact small_cert n hs hn h4
  obtain ⟨hd,ho,he⟩ := pref_clean (n/2)
  rw [← cut_clean n] at hd ho he
  have hf := suffix_iter _ (cut n) (n/2) (n-n/2) (by omega)
    ((cut_vals n).trans (pref_bridge n (n/2) (by omega)).symm) (List.forall_mem_map.2 (cut_large n))
    hd ho he (cut_odds_of_energy n (pref_energy (n/2) (by omega)))
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : n/2 ≤ n)] at hf
  obtain ⟨w, hw, hwo⟩ := hf
  have hm : a n ∈ step^[n] (List.range' 1 n) :=
    List.maximum_mem (List.foldr_max_of_ne_nil (List.ne_nil_of_mem hw)).symm
  by_contra hc
  have := length_le_of_both _ n ⟨w, hw, hwo⟩ ⟨_, hm, by omega⟩
  have := List.length_pos_of_mem hw
  simp only [List.length_range'] at *
  omega
