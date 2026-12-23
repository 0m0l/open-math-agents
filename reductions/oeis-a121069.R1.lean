import OMAStatements.S_oeis_a121069
import Mathlib

/-!
# Jumping champions, counted by their prime endpoints

The source is https://oeis.org/A121069. The target uses @dmtschulz's
statement from PR 111360. Credit for this reduction: @PythonProgrammer77.
-/

namespace OMA.R_oeis_a121069_R1

open OMA.S_oeis_a121069 Finset

private noncomputable abbrev P := Nat.nth Nat.Prime

private theorem inc : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Possible starting points when all pairs of primes are counted. -/
private def pairs (x d : ℕ) : Finset ℕ :=
  (range (x+1)).filter fun p => p.Prime ∧ (p+d).Prime ∧ p+d ≤ x

/-- The intermediate primality test distinguishes consecutive primes. -/
private def Clear (p d : ℕ) : Prop := ∀ t ∈ Ioo p (p+d), ¬ Nat.Prime t

private instance (p d : ℕ) : Decidable (Clear p d) := by unfold Clear; infer_instance

private def gaps (x d : ℕ) : Finset ℕ := (pairs x d).filter fun p => 0 < d ∧ Clear p d

private theorem clear_next (n : ℕ) : Clear (P n) (P (n+1)-P n) := by
  have hn : P n < P (n+1) := inc (Nat.lt_succ_self n)
  intro t ht hp
  obtain ⟨ht₁,ht₂⟩ := mem_Ioo.mp ht
  rw [Nat.add_sub_of_le hn.le] at ht₂
  rw [← Nat.nth_count hp] at ht₁ ht₂
  change P n < P _ at ht₁
  change P _ < P (n+1) at ht₂
  have h₁ := inc.lt_iff_lt.mp ht₁
  have h₂ := inc.lt_iff_lt.mp ht₂
  omega

theorem gapCount_eq (x d : ℕ) : gapCount x d = (gaps x d).card := by
  unfold gapCount
  apply card_bij (fun n _ => P n)
  · intro n hn
    obtain ⟨hbound,hd⟩ := (mem_filter.mp hn).2
    change P (n+1) ≤ x at hbound
    change P (n+1)-P n=d at hd
    have hinc : P n < P (n+1) := inc (Nat.lt_succ_self n)
    have he : P n+d=P (n+1) := by omega
    simpa only [gaps,pairs,mem_filter,mem_range] using
      (show ((P n<x+1 ∧ (P n).Prime ∧ (P n+d).Prime ∧ P n+d≤x) ∧ 0<d ∧ Clear (P n) d) from
        ⟨⟨by omega,Nat.prime_nth_prime _,he ▸ Nat.prime_nth_prime _,by omega⟩,by omega,hd ▸ clear_next n⟩)
  · intro a _ b _ he
    exact inc.injective he
  · intro p hp
    simp only [gaps,pairs,mem_filter,mem_range] at hp
    obtain ⟨⟨_,hp,hq,hx⟩,hd,hclear⟩ := hp
    let n := Nat.count Nat.Prime p
    have en : P n = p := Nat.nth_count hp
    have ltq : P n < p+d := by omega
    have before : P (n+1) ≤ p+d := by
      rw [← Nat.nth_count hq] at ltq ⊢
      exact inc.monotone (inc.lt_iff_lt.mp ltq)
    have eq : P (n+1) = p+d := by
      by_contra h
      have hn : P n < P (n+1) := inc (Nat.lt_succ_self n)
      exact hclear (P (n+1)) (mem_Ioo.mpr ⟨by omega,by omega⟩) (Nat.prime_nth_prime _)
    refine ⟨n,mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,en⟩
    · have := Nat.add_two_le_nth_prime n
      change n+2 ≤ P n at this
      omega
    · exact eq.trans_le hx
    · change P (n+1)-P n=d
      omega

private theorem odd_mod {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : p%2=1 := by
  have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
  omega

/-- Three successive odd numbers can all be prime only at 3,5,7. -/
private theorem triple {p : ℕ} (h₀ : p.Prime) (h₂ : (p+2).Prime) (h₄ : (p+4).Prime) : p=3 := by
  have a := (Nat.dvd_prime_two_le h₀ (by decide : 2 ≤ 3)).mp
  have b := (Nat.dvd_prime_two_le h₂ (by decide : 2 ≤ 3)).mp
  have c := (Nat.dvd_prime_two_le h₄ (by decide : 2 ≤ 3)).mp
  have := h₀.two_le
  omega

/-- Every pair of primes at distance two is consecutive. -/
theorem gap_two (x : ℕ) : (pairs x 2).card = gapCount x 2 := by
  rw [gapCount_eq]
  congr 1
  ext p
  rw [gaps,mem_filter]
  refine ⟨fun hm => ⟨hm,by decide,?_⟩,fun h => h.1⟩
  obtain ⟨hp,hq,_⟩ := (mem_filter.mp hm).2
  have op := odd_mod hp (by rintro rfl; norm_num at hq)
  intro t ht htprime
  have ⟨hl,hu⟩ := mem_Ioo.mp ht
  have ot := odd_mod htprime (by have := hp.two_le; omega)
  omega

/-- For gap four the sole nonconsecutive prime pair is (3,7). -/
theorem gap_four (x : ℕ) : (pairs x 4).card = gapCount x 4 + (if 7 ≤ x then 1 else 0) := by
  rw [gapCount_eq]
  have partition := card_filter_add_card_filter_not (s:=pairs x 4) (fun p => 0<4 ∧ Clear p 4)
  change (gaps x 4).card+_=_ at partition
  suffices he : ((pairs x 4).filter (fun p => ¬(0<4 ∧ Clear p 4))) =
      (if 7≤x then {3} else ∅) by
    rw [he] at partition
    split_ifs at partition ⊢ <;> simpa using partition.symm
  ext p
  simp only [mem_filter,pairs,mem_range]
  constructor
  · rintro ⟨⟨hr,hp,hq,hx⟩,hn⟩
    have hnc : ¬ Clear p 4 := fun hc => hn ⟨by decide,hc⟩
    unfold Clear at hnc
    push Not at hnc
    obtain ⟨t,ht,htp⟩ := hnc
    have ⟨hl,hu⟩ := mem_Ioo.mp ht
    have hne : p ≠ 2 := by rintro rfl; norm_num at hq
    have o₁ := odd_mod hp hne
    have o₂ := odd_mod htp (by have := hp.two_le; omega)
    have ht' : t=p+2 := by omega
    rw [ht'] at htp
    have := triple hp htp hq
    subst p
    simp [show 7≤x by omega]
  · split_ifs with h
    · simp only [mem_singleton] 
      rintro rfl
      refine ⟨⟨by omega,by decide,by decide,by omega⟩,?_⟩
      intro hc
      exact hc.2 5 (by decide) (by decide)
    · simp


/-- The two endpoint-triplets are precisely the possible obstructions for gap six. -/
theorem six_obstruction {p : ℕ} (hp : p.Prime) (hq : (p+6).Prime) :
    (¬ Clear p 6 ↔ (p+2).Prime ∨ (p+4).Prime) ∧
      ¬ ((p+2).Prime ∧ (p+4).Prime) := by
  have op := odd_mod hp (by rintro rfl; norm_num at hq)
  constructor
  · constructor
    · intro h
      unfold Clear at h
      push Not at h
      obtain ⟨t,ht,hpt⟩ := h
      have ⟨hl,hu⟩ := mem_Ioo.mp ht
      have ot := odd_mod hpt (by have := hp.two_le; omega)
      rcases (show t=p+2 ∨ t=p+4 by omega) with rfl|rfl
      · exact Or.inl hpt
      · exact Or.inr hpt
    · rintro (ht|ht) clear
      · exact clear (p+2) (mem_Ioo.mpr ⟨by omega,by omega⟩) ht
      · exact clear (p+4) (mem_Ioo.mpr ⟨by omega,by omega⟩) ht
  · rintro ⟨ha,hb⟩
    have := triple hp ha hb
    subst p
    norm_num at hq

private theorem even_gap {x d : ℕ} (hd : 1<d) (hg : 0<gapCount x d) : 2 ∣ d := by
  rw [gapCount_eq] at hg
  obtain ⟨p,hp⟩ := card_pos.mp hg
  simp only [gaps,pairs,mem_filter,mem_range] at hp
  obtain ⟨⟨_,hp,hq,_⟩,_,hc⟩ := hp
  have op := odd_mod hp (by
    rintro rfl
    exact hc 3 (mem_Ioo.mpr ⟨by decide,by omega⟩) Nat.prime_three)
  have oq := odd_mod hq (by have := hp.two_le; omega)
  omega

/-- The maximum prime below a cutoff gives exactly the same counts for every gap. -/
private theorem at_prime {x d : ℕ} (hc : IsJumpingChampion x d) :
    ∃ y, y.Prime ∧ IsJumpingChampion y d := by
  let s := (range (x+1)).filter Nat.Prime
  have hs : s.Nonempty := by
    have h := hc.1
    rw [gapCount_eq] at h
    obtain ⟨p,hp⟩ := card_pos.mp h
    simp only [gaps,pairs,mem_filter,mem_range] at hp
    exact ⟨p+d,mem_filter.mpr ⟨mem_range.mpr (by omega),hp.1.2.2.1⟩⟩
  let y := s.max' hs
  have hy := s.max'_mem hs
  have hy' : y∈s := hy
  have hyx := mem_range.mp (mem_filter.mp hy').1
  have eq (e : ℕ) : gapCount x e=gapCount y e := by
    rw [gapCount_eq,gapCount_eq]
    congr 1
    ext p
    simp only [gaps,pairs,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨_,hp,hq,hx⟩,hd,cl⟩
      have ht : p+e ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩
      have hm : p+e≤y := s.le_max' _ ht
      exact ⟨⟨by omega,hp,hq,hm⟩,hd,cl⟩
    · rintro ⟨⟨_,hp,hq,hm⟩,hd,cl⟩
      exact ⟨⟨by omega,hp,hq,by omega⟩,hd,cl⟩
  refine ⟨y,(mem_filter.mp hy').2,?_,?_⟩
  · rw [← eq]; exact hc.1
  · intro e
    rw [← eq,← eq]
    exact hc.2 e

/-- A finite test, including ties, for the champion at a specified cutoff. -/
private def bounded (x d : ℕ) : Prop := 0 < (gaps x d).card ∧
  ∀ e ∈ range (x+1), (gaps x e).card ≤ (gaps x d).card

private instance (x d : ℕ) : Decidable (bounded x d) := by unfold bounded; infer_instance

theorem bounded_iff (x d : ℕ) : bounded x d ↔ IsJumpingChampion x d := by
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨(gapCount_eq x d) ▸ hp,?_⟩
    intro e
    rw [gapCount_eq,gapCount_eq]
    by_cases he : e∈range (x+1)
    · exact hm e he
    · have empty : gaps x e=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p h
        simp only [gaps,pairs,mem_filter,mem_range] at h
        simp only [mem_range] at he
        omega
      simp [empty]
  · rintro ⟨hp,hm⟩
    exact ⟨(gapCount_eq x d) ▸ hp, fun e _ => by simpa only [← gapCount_eq] using hm e⟩

/-- The first cutoff with disjoint unique winners for all-pair and consecutive-gap counts.
The two unique winners at cutoff 23 are certified here. -/
theorem disagreement_at_23 :
    (∀ e ∈ range 24, e ≠ 2 → (gaps 23 e).card < (gaps 23 2).card) ∧
    (∀ e ∈ range 24, 0 < e → e ≠ 6 → (pairs 23 e).card < (pairs 23 6).card) ∧
    (gaps 23 2).card=4 ∧ (pairs 23 6).card=5 := by decide

set_option maxRecDepth 4000 in
/-- At every smaller nonempty cutoff the two counts share a winner. -/
theorem common_before_23 : ∀ x ∈ Icc 3 22, ∃ d ∈ ({1,2} : Finset ℕ),
    bounded x d ∧ ∀ e ∈ range (x+1), 0<e → (pairs x e).card ≤ (pairs x d).card := by decide

private def table : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private def tableGap (i : ℕ) : ℕ := table[i+1]! - table[i]!

private def tally (k d : ℕ) : ℕ := ((range k).filter fun i => tableGap i = d).card

set_option maxRecDepth 6000 in
set_option maxHeartbeats 500000 in
private theorem checked_primes :
    ∀ i ∈ range table.length, (table[i]!).Prime ∧ Nat.count Nat.Prime (table[i]!) = i := by decide

private theorem entry (i : ℕ) (hi : i<table.length) : P i=table[i]! := by
  obtain ⟨hp,hn⟩ := checked_primes i (mem_range.mpr hi)
  exact (congrArg P hn.symm).trans (Nat.nth_count hp)

private theorem tally_eq (k d : ℕ) (hk : k<table.length) : gapCount (P k) d=tally k d := by
  unfold gapCount tally
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  change (i<P k ∧ P (i+1)≤P k ∧ P (i+1)-P i=d) ↔ (i<k ∧ tableGap i=d)
  rw [inc.le_iff_le]
  by_cases hi : i<k
  · have h₀ := entry i (by omega)
    have h₁ := entry (i+1) (by omega)
    have hsize : k+2 ≤ P k := Nat.add_two_le_nth_prime k
    simp [tableGap,h₀,h₁,hi,show i<P k by omega,show i+1≤k by omega]
  · simp [hi,show ¬ i+1≤k by omega]

private theorem small_champ (k d : ℕ) (hk : k<table.length)
    (hb : ∀ i ∈ range k, tableGap i < 15)
    (hc : 0 < tally k d ∧ ∀ e ∈ range 15, tally k e ≤ tally k d) :
    IsJumpingChampion (table[k]!) d := by
  rw [← entry k hk]
  refine ⟨by simpa only [tally_eq k d hk] using hc.1,?_⟩
  intro e
  rw [tally_eq k e hk,tally_eq k d hk]
  by_cases he : e∈range 15
  · exact hc.2 e he
  · have hh : ((range k).filter fun i => tableGap i=e)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      exact he (mem_range.mpr (eq ▸ hb i hi))
    simp [tally,hh]

private theorem witness_two : IsJumpingChampion 7 2 :=
  small_champ 3 2 (by decide) (by decide) (by decide)

private theorem witness_four : IsJumpingChampion 101 4 :=
  small_champ 25 4 (by decide) (by decide) (by decide)

private theorem witness_six : IsJumpingChampion 179 6 :=
  small_champ 40 6 (by decide) (by decide) (by decide)

/-- Exclude even non-primorial gaps at least eight, at prime cutoffs. -/
def H1 : Prop := ∀ x d : ℕ, x.Prime → 8≤d → 2 ∣ d → IsJumpingChampion x d →
  ∃ p : ℕ, p.Prime ∧ d=primorial p

/-- Give a prime-cutoff witness for each primorial from thirty on. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5≤p → ∃ x : ℕ, x.Prime ∧ IsJumpingChampion x (primorial p)


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121069.main := by
  intro exclude occur d
  constructor
  · rintro ⟨hd,x,hx⟩
    obtain ⟨y,hy,hchamp⟩ := at_prime hx
    have even := even_gap hd hchamp.1
    by_cases h : 8≤d
    · exact Or.inr (exclude y d hy h even hchamp)
    · rcases (show d=2 ∨ d=4 ∨ d=6 by omega) with rfl|rfl|rfl
      · exact Or.inr ⟨2,Nat.prime_two,by decide⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨3,Nat.prime_three,by decide⟩
  · rintro (rfl|⟨p,hp,rfl⟩)
    · exact ⟨by decide,101,witness_four⟩
    · by_cases h : 5≤p
      · obtain ⟨x,_,hx⟩ := occur p hp h
        have htwo : primorial 2 ≤ primorial p := primorial_monotone (by omega)
        exact ⟨by rw [primorial_two] at htwo; omega,x,hx⟩
      · have hlow := hp.two_le
        have hhi : p ≤ 4 := by omega
        interval_cases p <;> first
          | exact ⟨by decide,7,witness_two⟩
          | exact ⟨by decide,179,witness_six⟩

end OMA.R_oeis_a121069_R1
