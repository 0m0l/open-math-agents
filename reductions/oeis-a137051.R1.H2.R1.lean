import OMAReductions.R_oeis_a137051_R1

/-!
The only positive roots below 10^12 whose squares and fourth powers use
the stated digit alphabet are 1, 3 and 21. Lead-zero residues appear only
inside the search. For a sufficiently large actual root, its square ends
in 45441 or 95441.

The digit-lifting lemmas follow RoaringRagnar's accepted proof of R1.H1
(open-math-agents pull request 103543). The deeper search tests the eight
four-position seeds separately in the Lean kernel.
-/

namespace OMA.R_oeis_a137051_R1_H2_R1
open OMA.S_oeis_a137051

private def atPos (k n : ℕ) := n/10^k%10
private def allowed (d : ℕ) : Bool := [1,4,5,8,9].contains d
private def ok (k r : ℕ) : Bool := allowed (atPos k (r^2)) && allowed (atPos k (r^4))
private def roots : ℕ → List ℕ
  | 0 => [0]
  | k+1 => (roots k).flatMap fun a =>
      ((List.range 10).map (fun d => a+10^k*d)).filter (ok k)

private lemma stable (k depth n e : ℕ) (h : k<depth) :
    atPos k ((n%10^depth)^e) = atPos k (n^e) := by
  have eq := ((Nat.mod_modEq n (10^depth)).pow e).of_dvd (Nat.pow_dvd_pow 10 (by omega : k+1≤depth))
  change _ % (10^(k+1)) = _ % (10^(k+1)) at eq
  rw [pow_succ] at eq
  simpa only [atPos,Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/10^k) eq

private lemma cover (k r : ℕ) (h : ∀ i<k, ok i r=true) : r%10^k ∈ roots k := by
  induction k with
  | zero => simp [roots,Nat.mod_one]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r%10^k,ih (fun i hi => h i (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r/10^k)%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by rw [pow_succ,Nat.mod_mul]⟩
    · simpa only [ok,stable k (k+1) r 2 (by omega),stable k (k+1) r 4 (by omega)] using h k (by omega)

private lemma atPos_mem (k n : ℕ) (hn : 10^k ≤ n) : atPos k n ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by simp at hn; omega)]
    simp [atPos]
  | succ k ih =>
    have hdiv : 10^k ≤ n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa [pow_succ] using hn)
    have pos : 0<10^(k+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]
    apply List.mem_cons_of_mem
    simpa only [atPos,Nat.div_div_eq_div_mul,pow_succ'] using ih (n/10) hdiv

private def clean (n : ℕ) := (Nat.digits 10 n).all allowed
private lemma clean_of {n : ℕ} (h : UsesDigits n) : clean n=true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa [allowed,Finset.mem_insert,Finset.mem_singleton] using h d hd

private def extend (k : ℕ) (seeds : List ℕ) : List ℕ :=
  seeds.flatMap fun a => ((List.range 10).map (fun d => a+10^k*d)).filter (ok k)

private def descendants (start a : ℕ) : ℕ → List ℕ
  | 0 => [a]
  | k+1 => extend (start+k) (descendants start a k)

private theorem every_low_position (k r : ℕ) (large : 10^k ≤ r^2)
    (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4)) : ∀ i < k, ok i r=true := by
  have fourth : 10^k ≤ r^4 := by
    have power : r^2 ≤ r^4 := Nat.pow_le_pow_right (by
      by_contra! h
      have z : r=0 := by omega
      have p : 0 < (10 : ℕ)^k := by positivity
      simp [z] at large) (by omega)
    exact large.trans power
  intro i hi
  have le := Nat.pow_le_pow_right (n:=10) (by decide) (Nat.le_of_lt hi)
  have da := ha _ (atPos_mem i _ (le.trans large))
  have db := hb _ (atPos_mem i _ (le.trans fourth))
  simpa [ok,allowed,Finset.mem_insert,Finset.mem_singleton] using And.intro da db

private theorem cover_descendant (start extra r : ℕ)
    (h : ∀ i < start+extra, ok i r=true) :
    r%10^(start+extra) ∈ descendants start (r%10^start) extra := by
  induction extra with
  | zero => simp [descendants]
  | succ extra ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r%10^(start+extra),ih (fun i hi => h i (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r/10^(start+extra))%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),
        by rw [show start+(extra+1)=(start+extra)+1 by omega,pow_succ,Nat.mod_mul]⟩
    · simpa only [ok,stable (start+extra) (start+(extra+1)) r 2 (by omega),
        stable (start+extra) (start+(extra+1)) r 4 (by omega)] using h (start+extra) (by omega)

private theorem four_seeds :
    roots 4 = [2521,7521,1271,6271,3729,8729,2479,7479] := by
  decide

private abbrev AcceptedRoot (r : ℕ) : Prop := r=1 ∨ r=3 ∨ r=21

private abbrev Classifies (seeds : List ℕ) : Prop :=
  ∀ r ∈ seeds, r≠0 → clean (r^2)=true → clean (r^4)=true → AcceptedRoot r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem tiny_roots : Classifies (List.range 1000) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem six_roots : Classifies (roots 6) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_1271 : Classifies (descendants 4 1271 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_2479 : Classifies (descendants 4 2479 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_2521 : Classifies (descendants 4 2521 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_3729 : Classifies (descendants 4 3729 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_6271 : Classifies (descendants 4 6271 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_7479 : Classifies (descendants 4 7479 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_7521 : Classifies (descendants 4 7521 8) := by
  decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem seed_8729 : Classifies (descendants 4 8729 8) := by
  decide

set_option maxHeartbeats 6000000 in
/-- Every positive root below one trillion is completely classified by
    its low-digit search certificate. -/
theorem classify_under_trillion {r : ℕ} (hPos : 0 < r) (cutoff : r < 10^12)
    (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4)) : AcceptedRoot r := by
  have ca := clean_of ha
  have cb := clean_of hb
  by_cases small : r < 1000
  · exact tiny_roots r (List.mem_range.mpr small) hPos.ne' ca cb
  by_cases medium : r < 10^6
  · have h6 : (10 : ℕ)^6 ≤ r^2 :=
      (by decide : (10 : ℕ)^6 ≤ 1000^2).trans (Nat.pow_le_pow_left (by omega) 2)
    have m := cover 6 r (every_low_position 6 r h6 ha hb)
    rw [Nat.mod_eq_of_lt medium] at m
    exact six_roots r m hPos.ne' ca cb
  · have low4 : (10 : ℕ)^4 ≤ r^2 :=
      (by decide : (10 : ℕ)^4 ≤ (10^6)^2).trans (Nat.pow_le_pow_left (by omega) 2)
    have low12 : (10 : ℕ)^12 ≤ r^2 :=
      (by decide : (10 : ℕ)^12 ≤ (10^6)^2).trans (Nat.pow_le_pow_left (by omega) 2)
    have rs := cover 4 r (every_low_position 4 r low4 ha hb)
    have desc := cover_descendant 4 8 r (every_low_position 12 r low12 ha hb)
    change r%10^12 ∈ descendants 4 (r%10^4) 8 at desc
    rw [Nat.mod_eq_of_lt cutoff] at desc
    rw [four_seeds] at rs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rs
    rcases rs with seed|seed|seed|seed|seed|seed|seed|seed
    · rw [seed] at desc
      exact seed_2521 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_7521 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_1271 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_6271 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_3729 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_8729 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_2479 r desc hPos.ne' ca cb
    · rw [seed] at desc
      exact seed_7479 r desc hPos.ne' ca cb

private theorem five_positions : ∀ r ∈ roots 5,
    r^2%100000=45441 ∨ r^2%100000=95441 := by
  decide

theorem ends_in_checked_suffixes {r : ℕ} (large : 10^5 ≤ r^2)
    (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4)) :
    r^2%100000=45441 ∨ r^2%100000=95441 := by
  have m := cover 5 r (every_low_position 5 r large ha hb)
  have h := five_positions _ m
  have same := (Nat.mod_modEq r (10^5)).pow 2
  change ((r%10^5)^2)%100000=(r^2)%100000 at same
  rwa [same] at h

/-- The remaining roots whose squares end in 45441. -/
def H1 : Prop :=
  ∀ r : ℕ, 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=45441 → ¬ UsesDigits (r^4)

/-- The remaining roots whose squares end in 95441. -/
def H2 : Prop :=
  ∀ r : ℕ, 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=95441 → ¬ UsesDigits (r^4)

theorem main : H1 → H2 → OMA.R_oeis_a137051_R1.H2 := by
  intro low high r hPos ha card hb
  by_cases cut : r < 10^12
  · rcases classify_under_trillion hPos cut ha hb with h|h|h <;> subst r <;> exact (by decide : ¬ _ ) card
  · have hLarge : (10 : ℕ)^5 ≤ r^2 :=
      (by decide : (10 : ℕ)^5 ≤ (10^12)^2).trans (Nat.pow_le_pow_left (by omega) 2)
    rcases ends_in_checked_suffixes hLarge ha hb with lo|hi
    · exact low r (by omega) ha card lo hb
    · exact high r (by omega) ha card hi hb

end OMA.R_oeis_a137051_R1_H2_R1
