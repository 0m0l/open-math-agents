import OMAReductions.R_oeis_a377027_R1

/-!
# OEIS A377027. Repeated labels and the recurrence of one

Credit: @czm111111 with OpenAI Codex. The statement is by @mradon1337
and the parent reduction is by @vick33. I learned the counting approach,
including the argument for twos, from @istamenkovic's desk notes.

The key new ingredient is parity correlation. If labels repeat very
sparsely, the set S of seen labels nearly alternates. Count pairs
j,2j in S, using alternation for an upper bound and the even occurrence
ranks for a lower bound. This would leave too few missing even labels.

The theorem `prime_budget` is an unconditional finite inequality.
The argument improves the lower bound for the repeated-label count
from powers below one along a subsequence to N / (1 + log N)^3
at every sufficiently large scale, assuming boundedly many ones and H1.
This leaves the dynamical estimate H2 open.

Source: https://oeis.org/A377027
Related note: https://github.com/czm111111/open-math-agents/tree/2fce3b54b2293039eb4720fa26153d62543f924e/research/oeis-a377027
-/

namespace OMA.R_oeis_a377027_R1_H1_R1

open OMA.S_oeis_a377027 Finset
open OMA.R_oeis_a377027_R1 (count_le count_pos count_mono count_succ count_zero count_reaches
  term_bounds)

variable {a : ℕ → ℕ} {i j k v N M : ℕ}

/-- A weak prime count in a fixed ratio interval, accessible via Chebyshev bounds. -/
def H1 : Prop :=
  ∃ n₀ : ℕ, ∀ N ≥ n₀,
    N ≤ 16 * (Nat.log 2 N + 1) * #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}

/-- The remaining dynamical problem: assuming boundedly many ones, can the
number D of distinct repeated labels be small along a subsequence? Only
liminf (D+1) (1+log₂ N)³ / N = 0 is requested. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∃ M : ℕ, ∀ N : ℕ, count a N 1 ≤ M) →
    ∀ C n₀ : ℕ, ∃ N ≥ n₀, C * (Nat.log 2 N + 1)^3 *
      (#{v ∈ Icc 1 N | 2 ≤ count a N v} + 1) < N

/-! ## Occurrences, copies and products -/

theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

theorem first_distinct (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ri : count a i (a i) = 1) (rj : count a j (a j) = 1)
    (e : a i = a j) : i = j :=
  rk_unique hi hj e (ri.trans rj.symm)

theorem rk_bounded (hk : 1 ≤ k) (h : k ≤ count a N v) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = k := by
  obtain ⟨i, ⟨hi, hiv⟩, r⟩ := count_reaches hk ⟨N, h⟩
  have e : a i = v := hiv
  have hi' : 1 ≤ i := hi
  have lt : i ≤ N := by
    by_contra! hn
    have h' := count_mono (a := a) (v := v) (show N ≤ i-1 by omega)
    have q := rk_step a hi'
    rw [e] at q
    omega
  exact ⟨i, mem_Icc.mpr ⟨hi', lt⟩, e, by rw [e, r]⟩

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

theorem makes_repeat (ha : IsA377027 a) (hi : 1 ≤ i) (r : count a i (a i) = 1) :
    2 ≤ count a (i+1) (a (i+1)) := by
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have l := rk_lt (a := a) hp (show a i < i+1 by omega) ((rules ha hi).1 r).symm
  have h := count_pos (a := a) hp
  omega

theorem product_of_new (ha : IsA377027 a) (hi : 1 ≤ i)
    (r : count a (i+1) (a (i+1)) = 1) :
    2 ≤ count a i (a i) ∧ count a i (a i) * a i ≤ i ∧
      a (i+1) = count a i (a i) * a i := by
  have l : 2 ≤ count a i (a i) := by
    have h := count_pos (a := a) hi
    by_contra! hl
    have := makes_repeat ha hi (by omega)
    omega
  have b : count a i (a i) * a i ≤ i := by
    by_contra! hb
    have e := ha.1.trans ((rules ha hi).2.2 l hb).symm
    have s := rk_lt le_rfl (by omega : 1 < i+1) e
    have := count_pos (a := a) (by decide : 1 ≤ 1)
    omega
  exact ⟨l, b, (rules ha hi).2.1 l b⟩

theorem product_source (ha : IsA377027 a) (hv : 1 < v)
    (h : v ∈ (Icc 1 N).image a) :
    ∃ i ∈ Icc 1 N, 2 ≤ count a i (a i) ∧ count a i (a i) * a i = v := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have c : 1 ≤ count a N (a j) :=
    (count_pos (a := a) hj1).trans_le (count_mono hj2)
  obtain ⟨i, hi, hval, ri⟩ := rk_bounded (by decide : 1 ≤ 1) c
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  have h1 := ha.1
  cases i with
  | zero => omega
  | succ i =>
    have l : 1 ≤ i := by
      by_contra! ht
      have : i = 0 := by omega
      subst i
      exact hv.ne (h1.symm.trans hval)
    obtain ⟨r,_,e⟩ := product_of_new ha l ri
    exact ⟨i,mem_Icc.mpr ⟨l,by omega⟩, r, e.symm.trans hval⟩

theorem ncard_cover {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : ∀ i ∈ s, i ∈ t ∨ i ∈ u) : #s ≤ #t + #u :=
  (card_le_card (show s ⊆ t ∪ u from fun i hi => mem_union.mpr (h i hi))).trans
    (card_union_le _ _)

/-! ## Holes amongst the even labels -/

theorem second_one (ha : IsA377027 a) :
    a 2 = 1 ∧ count a 2 (a 2) = 2 := by
  have first : count a 1 (a 1) = 1 := by
    have := count_le a 1 (a 1)
    have := count_pos (a := a) (show 1 ≤ 1 by decide)
    omega
  have e : a 2 = 1 := by simpa [ha.1] using (rules ha le_rfl).1 first
  have h : count a 1 (a 2) = 1 := by rw [show a 2 = a 1 from e.trans ha.1.symm]; exact first
  exact ⟨e, (rk_step a (by decide : 1 ≤ 2)).trans (congrArg Nat.succ h)⟩

theorem copy_two (ha : IsA377027 a) (hi : 1 ≤ i) (e : a i = 2) (hne : i ≠ 3) :
    1 ≤ i-1 ∧ count a (i-1) (a (i-1)) = 1 ∧ a (a (i-1)) = 2 := by
  have h2 : 2 ≤ i := by have := (term_bounds ha i hi).2.1; omega
  have hi' : 1 ≤ i-1 := by omega
  have h := rules ha hi'
  rw [Nat.sub_add_cancel hi, e] at h
  by_cases hc : count a (i-1) (a (i-1)) = 1
  · exact ⟨hi',hc,(h.1 hc).symm⟩
  have r : 2 ≤ count a (i-1) (a (i-1)) := by
    have := count_pos (a := a) hi'
    omega
  have b : count a (i-1) (a (i-1)) * a (i-1) ≤ i-1 :=
    le_of_not_gt (fun hl => (by decide : (2:ℕ) ≠ 1) (h.2.2 r hl))
  have f := h.2.1 r b
  have v : a (i-1) = 1 := by
    have := (term_bounds ha (i-1) hi').1
    nlinarith
  rw [v, mul_one] at f
  obtain ⟨hval,hrank⟩ := second_one ha
  have t := rk_unique hi' (by decide : 1 ≤ 2) (v.trans hval.symm)
    (by rw [hrank,v,← f])
  omega

/-- Twos have gaps at least three in the aggregate. Apart from the initial
product, each two consumes a distinct earlier two-position. We rule out
consuming the position two time steps back by strong induction. -/
theorem twos_bound (ha : IsA377027 a) (N : ℕ) : 3 * count a N 2 ≤ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let T := {i ∈ Icc 1 N | a i = 2}
    change 3 * #T ≤ N
    by_cases hN : N < 3
    · have emp : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        obtain ⟨hl,hr⟩ := mem_Icc.mp hi
        have := (term_bounds ha i hl).2.2 (by have := (term_bounds ha i hl).2.1; omega)
        omega
      simp [emp]
    let U := {i ∈ T | i ≠ 3}
    have hb : #T ≤ 1 + #U := by
      calc
        #T ≤ #({3} : Finset ℕ) + #U := by
          apply ncard_cover
          intro i hi
          by_cases h3 : i = 3
          · exact .inl (mem_singleton.mpr h3)
          · exact .inr (mem_filter.mpr ⟨hi,h3⟩)
        _ = 1 + #U := by simp
    have props (i : ℕ) (hi : i ∈ U) :
        1 ≤ i-1 ∧ count a (i-1) (a (i-1)) = 1 ∧
        a (i-1) ∈ Icc 1 (N-3) ∧ a (a (i-1)) = 2 := by
      obtain ⟨hit,hne⟩ := mem_filter.mp hi
      obtain ⟨hil,he⟩ := mem_filter.mp hit
      obtain ⟨hl,hr⟩ := mem_Icc.mp hil
      obtain ⟨hj,r,ec⟩ := copy_two ha hl he hne
      obtain ⟨hpos,hle,hlt⟩ := term_bounds ha (i-1) hj
      let v := a (i-1)
      have hv : 2 ≤ v := by
        have := (term_bounds ha v hpos).2.1
        change a v = 2 at ec
        omega
      have hv' : v < i-1 := hlt (by omega)
      have hfar : v+1 < i-1 := by
        by_contra! hn
        have e : a (v+1) = v := congrArg a (show v+1 = i-1 by omega)
        have hv1 : a v = 2 := ec
        have z := rules ha (show 1 ≤ v by omega)
        rw [hv1, e] at z
        have hc := count_pos (a := a) (show 1 ≤ v by omega)
        rw [hv1] at hc
        have hq := ih v (by omega)
        by_cases hc1 : count a v 2 = 1
        · have := z.1 hc1
          have := (second_one ha).1
          omega
        · have := z.2.1 (by omega) (by omega)
          omega
      exact ⟨hj,r,mem_Icc.mpr ⟨hpos,show v ≤ N-3 by omega⟩,ec⟩
    have hu : #U ≤ count a (N-3) 2 := by
      apply card_le_card_of_injOn (fun i => a (i-1))
      · intro i hi
        exact mem_filter.mpr (props i hi).2.2
      · intro i hi j hj eq
        have := first_distinct (props i hi).1 (props j hj).1
          (props i hi).2.1 (props j hj).2.1 eq
        have := (props i hi).1
        have := (props j hj).1
        omega
    have := ih (N-3) (by omega)
    omega

theorem prime_hole (ha : IsA377027 a) (hc : count a N 1 ≤ M) {p : ℕ}
    (hp : Nat.Prime p) (hl : M < p) : p ∉ (Icc 1 N).image a := by
  intro hs
  obtain ⟨i,hi,hr,e⟩ := product_source ha hp.one_lt hs
  have eq := (hp.eq_one_or_self_of_dvd _ ⟨a i,e.symm⟩).resolve_left
    (by omega : count a i (a i) ≠ 1)
  rw [eq] at e
  have hv : a i = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (e.trans (mul_one p).symm)
  have h := count_mono (a := a) (v := 1) (mem_Icc.mp hi).2
  rw [hv] at eq
  omega

theorem twice_prime_hole (ha : IsA377027 a) (hc : count a N 1 ≤ M) {p : ℕ}
    (hp : Nat.Prime p) (hl : M < p) (hN : N < 3*p) :
    2*p ∉ (Icc 1 N).image a := by
  intro hs
  obtain ⟨i,hi,hr,e⟩ := product_source ha (by omega : 1 < 2*p) hs
  have f : p ∣ count a i (a i) * a i := by rw [e]; exact dvd_mul_left _ _
  have hpos := (term_bounds ha i (mem_Icc.mp hi).1).1
  rcases hp.dvd_mul.mp f with hd|hd
  · have h := Nat.le_of_dvd (by omega) hd
    have small : a i ≤ 2 := by nlinarith [hp.pos]
    have mono := count_mono (a := a) (v := a i) (mem_Icc.mp hi).2
    have := twos_bound ha N
    rcases (show a i = 1 ∨ a i = 2 by omega) with hv|hv <;> rw [hv] at mono h <;> omega
  · have h := Nat.le_of_dvd hpos hd
    have eq : a i = p := by nlinarith
    exact prime_hole ha hc hp hl (mem_image.mpr ⟨i,hi,eq⟩)

/-! ## Two sets that almost complement one another -/

/-- When each member of s can be related to an element of t and
one element of t cannot account for two different members, count them. -/
theorem charge {s t : Finset ℕ} (R : ℕ → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ j ∈ t, R i j)
    (uniq : ∀ i ∈ s, ∀ k ∈ s, ∀ j ∈ t, R i j → R k j → i = k) : #s ≤ #t := by
  classical
  choose! f hf hR using h
  exact card_le_card_of_injOn f (fun i hi => hf i hi)
    (fun i hi k hk e => uniq i hi k hk (f k) (hf k hk) (e ▸ hR i hi) (hR k hk))

theorem seen_rank_one (hv : v ∈ (Icc 1 N).image a) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  exact rk_bounded le_rfl ((count_pos (a := a) hl).trans_le (count_mono hr))

theorem seen_first_size (a : ℕ → ℕ) (N : ℕ) :
    #((Icc 1 N).image a) = #{i ∈ Icc 1 N | count a i (a i) = 1} := by
  apply le_antisymm
  · apply card_le_card_of_surjOn a
    intro v hv
    obtain ⟨i,hi,e,r⟩ := seen_rank_one hv
    exact ⟨i,mem_filter.mpr ⟨hi,r⟩,e⟩
  · apply card_le_card_of_injOn a
    · intro i hi
      exact mem_image_of_mem a (mem_filter.mp hi).1
    · intro i hi j hj e
      obtain ⟨hi,ri⟩ := mem_filter.mp hi
      obtain ⟨hj,rj⟩ := mem_filter.mp hj
      exact first_distinct (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 ri rj e

/-- Each seen label i which itself is a first-appearance time generates
a *distinct* repeated label a(i). The last output might fall outside the prefix. -/
theorem overlap_bound (ha : IsA377027 a) (N : ℕ) :
    #((Icc 1 N).image a ∩ {i ∈ Icc 1 N | count a i (a i) = 1}) ≤
      #{v ∈ Icc 1 N | 2 ≤ count a N v} + 1 := by
  let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
  let S := (Icc 1 N).image a
  let F := {i ∈ Icc 1 N | count a i (a i) = 1}
  have h : #(S ∩ F) ≤ #(D ∪ {a (a N)}) := by
    apply card_le_card_of_injOn a
    · intro i hi
      obtain ⟨hs,hf⟩ := mem_inter.mp hi
      obtain ⟨hi,ri⟩ := mem_filter.mp hf
      obtain ⟨li,ui⟩ := mem_Icc.mp hi
      obtain ⟨j,hj,hji,rj⟩ := seen_rank_one hs
      obtain ⟨lj,uj⟩ := mem_Icc.mp hj
      apply mem_union.mpr
      by_cases he : j = N
      · right
        rw [he] at hji
        exact mem_singleton.mpr (congrArg a hji.symm)
      left
      have eq := (rules ha lj).1 rj
      rw [hji] at eq
      have b := makes_repeat ha lj rj
      rw [eq] at b
      obtain ⟨l,u,_⟩ := term_bounds ha i li
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u.trans ui⟩, b.trans (count_mono (by omega))⟩
    · intro i hi j hj e
      obtain ⟨hi,ri⟩ := mem_filter.mp (mem_inter.mp hi).2
      obtain ⟨hj,rj⟩ := mem_filter.mp (mem_inter.mp hj).2
      exact first_distinct (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 ri rj e
  exact h.trans ((card_union_le _ _).trans (by simp [D]))

/-- Call an index exceptional if it is a repeat and it doesn't lead to a
new value inside the prefix. Hence the count includes a possible endpoint. -/
theorem size_deficit (a : ℕ → ℕ) (N : ℕ) :
    N ≤ 2 * #{i ∈ Icc 1 N | count a i (a i) = 1} +
      #{i ∈ Icc 1 N | 2 ≤ count a i (a i) ∧
        (N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1)))} := by
  let A := Icc 1 N
  let F := {i ∈ A | count a i (a i) = 1}
  let T := {i ∈ A | 2 ≤ count a i (a i) ∧ (N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1)))}
  have h : #A ≤ #(F ∪ T) + #(F.image (fun i => i-1)) := by
    apply ncard_cover
    intro i hi
    have l := (mem_Icc.mp hi).1
    by_cases h1 : count a i (a i) = 1
    · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hi,h1⟩)))
    have r : 2 ≤ count a i (a i) := by have := count_pos (a := a) l; omega
    by_cases h2 : N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1))
    · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,r,h2⟩)))
    have h3 := count_pos (a := a) (show 1 ≤ i+1 by omega)
    exact .inr (mem_image.mpr ⟨i+1,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, by omega⟩,by omega⟩,by omega⟩)
  have hu := card_union_le F T
  have him : #(F.image (fun i => i-1)) ≤ #F := card_image_le
  have hA : #A = N := by simp [A,Nat.card_Icc]
  change N ≤ 2 * #F + #T
  omega

set_option maxHeartbeats 900000 in
/-- Bound the equal adjacencies of the seen-label indicator. -/
theorem alternation (ha : IsA377027 a) (N : ℕ) :
    let S := (Icc 1 N).image a
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    let T := {i ∈ Icc 1 N | 2 ≤ count a i (a i) ∧
      (N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1)))}
    let Z := {i ∈ Icc 1 (N-1) | i ∈ S ↔ i+1 ∈ S}
    2 * #S ≤ N + #D + 1 ∧ #Z ≤ 4 * (#D + 1) + 3 * #T := by
  intro S D T Z
  let A := Icc 1 N
  let F := {i ∈ A | count a i (a i) = 1}
  let E := S ∩ F ∪ (A \ (S ∪ F))
  have hu : S ∪ F ⊆ A := by
    intro i hi
    rcases mem_union.mp hi with hs|hf
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      obtain ⟨l,u⟩ := mem_Icc.mp hj
      obtain ⟨l',u',_⟩ := term_bounds ha j l
      exact mem_Icc.mpr ⟨l',u'.trans u⟩
    · exact (mem_filter.mp hf).1
  have hF : #S = #F := seen_first_size a N
  have hd : N ≤ 2 * #F + #T := size_deficit a N
  have ho : #(S ∩ F) ≤ #D + 1 := overlap_bound ha N
  have hA : #A = N := by simp [A,Nat.card_Icc]
  have h1 := card_union_add_card_inter S F
  have h2 := card_sdiff_add_card_eq_card hu
  have he : #E ≤ 2 * (#D + 1) + #T := by
    have he' : #E ≤ #(S ∩ F) + #(A \ (S ∪ F)) := card_union_le _ _
    omega
  constructor
  · omega
  have outside (i : ℕ) (hi : i ∈ A) (hai : i ∉ E) :
      i ∈ S ↔ count a i (a i) ≠ 1 := by
    constructor
    · intro hs hr
      exact hai (mem_union.mpr (.inl (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨hi,hr⟩⟩)))
    · intro hr
      by_contra hs
      apply hai
      exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi, fun h =>
        (mem_union.mp h).elim hs (fun hf => hr (mem_filter.mp hf).2)⟩))
  have hZ : #Z ≤ #(E ∪ T) + #(E.image (fun i => i-1)) := by
    apply ncard_cover
    intro i hi
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    by_cases hai : i ∈ E
    · exact .inl (mem_union.mpr (.inl hai))
    by_cases haj : i+1 ∈ E
    · exact .inr (mem_image.mpr ⟨i+1,haj,by omega⟩)
    have hiA : i ∈ A := mem_Icc.mpr ⟨l,by omega⟩
    have hjA : i+1 ∈ A := mem_Icc.mpr ⟨by omega,by omega⟩
    rw [outside i hiA hai, outside (i+1) hjA haj] at eq
    have c := count_pos (a := a) l
    have c' := count_pos (a := a) (show 1 ≤ i+1 by omega)
    have rn : count a i (a i) ≠ 1 := by
      intro r
      have := makes_repeat ha l r
      exact eq.mpr (by omega) r
    have := eq.mp rn
    exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hiA,by omega,.inr (by omega)⟩)))
  have hi : #(E.image (fun i => i-1)) ≤ #E := card_image_le
  have := card_union_le E T
  omega

/-! ## A set and its dilate -/

/-- A matched pair j,2j is followed by a pair with only 2j+2 present,
unless there is an equal adjacency at j, 2j, or 2j+1 (or an endpoint). -/
theorem matched_upper (N : ℕ) (S : Finset ℕ) :
    let U := {j ∈ Icc 1 (N/2) | 2*j ∈ S}
    let Z := {j ∈ Icc 1 (N-1) | j ∈ S ↔ j+1 ∈ S}
    2 * #(U ∩ S) ≤ #U + 2 * #Z + 1 := by
  intro U Z
  let W := U \ S
  let A := W.image (fun i => i-1)
  let B := Z.image (fun i => i/2)
  have hbound : #(U ∩ S) ≤ #(A ∪ Z) + #(B ∪ {N/2}) := by
    apply ncard_cover
    intro j hj
    obtain ⟨hu,hs⟩ := mem_inter.mp hj
    obtain ⟨hl,h2⟩ := mem_filter.mp hu
    obtain ⟨l,u⟩ := mem_Icc.mp hl
    by_cases tend : j = N/2
    · exact .inr (mem_union.mpr (.inr (mem_singleton.mpr tend)))
    by_cases hs' : j+1 ∈ S
    · exact .inl (mem_union.mpr (.inr
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,iff_of_true hs hs'⟩)))
    by_cases h3 : 2*(j+1) ∈ S
    · have h : j+1 ∈ W := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h3⟩,hs'⟩
      exact .inl (mem_union.mpr (.inl (mem_image.mpr ⟨j+1,h,by omega⟩)))
    right
    apply mem_union.mpr
    left
    by_cases h4 : 2*j+1 ∈ S
    · exact mem_image.mpr ⟨2*j,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,iff_of_true h2 h4⟩,by omega⟩
    · rw [show 2*(j+1) = 2*j+1+1 by omega] at h3
      exact mem_image.mpr ⟨2*j+1,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,iff_of_false h4 h3⟩,by omega⟩
  have c := card_union_le A Z
  have d : #(B ∪ {N/2}) ≤ #B + 1 := (card_union_le B {N/2}).trans (by simp)
  have e : #A ≤ #W := card_image_le
  have f : #B ≤ #Z := card_image_le
  have g : #W + #(U ∩ S) = #U := card_sdiff_add_card_inter U S
  omega

theorem even_ranks (a : ℕ → ℕ) (N : ℕ) :
    let W := {i ∈ Icc 1 N | count a i (a i) % 2 = 0}
    let S := (Icc 1 N).image a
    N ≤ #S + 2 * #W := by
  intro W S
  let F := {i ∈ Icc 1 N | count a i (a i) = 1}
  let O := {i ∈ Icc 1 N | 2 ≤ count a i (a i) ∧ count a i (a i) % 2 ≠ 0}
  have hoo : #O ≤ #W := by
    apply charge (fun i j => a i = a j ∧ count a i (a i) = count a j (a j) + 1)
    · intro i hi
      obtain ⟨h,r,q⟩ := mem_filter.mp hi
      have m := count_mono (a := a) (v := a i) (mem_Icc.mp h).2
      obtain ⟨j,hj,e,b⟩ := rk_bounded
        (by omega : 1 ≤ count a i (a i)-1) (by omega : count a i (a i)-1 ≤ count a N (a i))
      exact ⟨j,mem_filter.mpr ⟨hj,by omega⟩,e.symm,by omega⟩
    · intro i hi k hk j hj e1 e2
      exact rk_unique (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hk).1).1 (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm)
  have h : #(Icc 1 N) ≤ #(F ∪ W) + #O := by
    apply ncard_cover
    intro i hi
    have := count_pos (a := a) (mem_Icc.mp hi).1
    by_cases h1 : count a i (a i) = 1
    · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hi,h1⟩)))
    by_cases h2 : count a i (a i) % 2 = 0
    · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h2⟩)))
    exact .inr (mem_filter.mpr ⟨hi,by omega,h2⟩)
  have f : #S = #F := seen_first_size a N
  have := card_union_le F W
  have : #(Icc 1 N) = N := by simp [Nat.card_Icc]
  omega

/-- An even product has its half in S unless the half-rank event reset.
That earlier event pays for at most one missing half. -/
theorem unpaired_ranks (ha : IsA377027 a) (N : ℕ) :
    let S := (Icc 1 N).image a
    let W := {i ∈ Icc 1 N | count a i (a i) % 2 = 0}
    (#{i ∈ W | count a i (a i) / 2 * a i ∉ S}) ≤ count a N 1 := by
  intro S W
  apply charge (fun i j => a i = a (j-1) ∧ count a i (a i) = 2 * count a (j-1) (a (j-1)))
  · intro i hi
    obtain ⟨hw,hmiss⟩ := mem_filter.mp hi
    obtain ⟨hi,he⟩ := mem_filter.mp hw
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    have hr := count_pos (a := a) l
    let k := count a i (a i) / 2
    have hk : 2 ≤ k := by
      by_contra! hl
      apply hmiss
      rw [show count a i (a i) / 2 = 1 by omega,one_mul]
      exact mem_image_of_mem a hi
    have bd : k ≤ count a N (a i) :=
      (show k ≤ count a i (a i) by omega).trans (count_mono u)
    obtain ⟨j,hj,e,r⟩ := rk_bounded (show 1 ≤ k by omega) bd
    obtain ⟨lj,uj⟩ := mem_Icc.mp hj
    have lt : j < i := by
      by_contra! h
      have := count_mono (a := a) (v := a i) h
      rw [e] at r
      omega
    have hmem : j+1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
    have hreset : a (j+1) = 1 := by
      apply (rules ha lj).2.2 (by omega)
      by_contra! small
      have z := (rules ha lj).2.1 (by omega) small
      rw [r,e] at z
      exact hmiss (mem_image.mpr ⟨j+1,hmem,z⟩)
    refine ⟨j+1,mem_filter.mpr ⟨hmem,hreset⟩,?_⟩
    rw [Nat.add_sub_cancel]
    exact ⟨e.symm,by omega⟩
  · intro i hi k hk j hj e1 e2
    exact rk_unique (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
      (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm)

theorem matched_lower (ha : IsA377027 a) (N : ℕ) :
    let S := (Icc 1 N).image a
    let U := {j ∈ Icc 1 (N/2) | 2*j ∈ S}
    let T := {i ∈ Icc 1 N | 2 ≤ count a i (a i) ∧
      (N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1)))}
    N ≤ #S + 2 * (#(U ∩ S) + count a N 1 + #T) := by
  intro S U T
  let W := {i ∈ Icc 1 N | count a i (a i) % 2 = 0}
  let X := {i ∈ W | count a i (a i) / 2 * a i ∉ S}
  let Y := W \ (X ∪ T)
  have hy : #Y ≤ #(U ∩ S) := by
    apply charge (fun i j => count a (i+1) (a (i+1)) = 1 ∧ a (i+1) = 2*j)
    · intro i hi
      obtain ⟨hw,ht⟩ := mem_sdiff.mp hi
      obtain ⟨hi,he⟩ := mem_filter.mp hw
      obtain ⟨l,u⟩ := mem_Icc.mp hi
      let j := count a i (a i) / 2 * a i
      have hs : j ∈ S := by
        by_contra! h
        exact ht (mem_union.mpr (.inl (mem_filter.mpr ⟨hw,h⟩)))
      have r : 2 ≤ count a i (a i) := by have := count_pos (a := a) l; omega
      have hgood : ¬(N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1))) :=
        fun h => ht (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,r,h⟩)))
      have rn : count a (i+1) (a (i+1)) = 1 := by
        have := count_pos (a := a) (show 1 ≤ i+1 by omega)
        omega
      have e : a (i+1) = 2*j := by
        rw [(product_of_new ha l rn).2.2]
        dsimp [j]
        rw [← mul_assoc,show 2*(count a i (a i)/2) = count a i (a i) by omega]
      have hl : i+1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨lb,ub,_⟩ := term_bounds ha (i+1) (by omega)
      exact ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_image.mpr ⟨i+1,hl,e⟩⟩,hs⟩,rn,e⟩
    · intro i hi k hk j hj e1 e2
      have e := first_distinct (show 1 ≤ i+1 by omega) (show 1 ≤ k+1 by omega)
        e1.1 e2.1 (e1.2.trans e2.2.symm)
      omega
  have hx : #X ≤ count a N 1 := unpaired_ranks ha N
  have b : #W ≤ #Y + #(X ∪ T) := by
    apply ncard_cover
    intro i hi
    by_cases h : i ∈ X ∪ T
    · exact .inr h
    exact .inl (mem_sdiff.mpr ⟨hi,h⟩)
  have := card_union_le X T
  have ev : N ≤ #S + 2 * #W := even_ranks a N
  omega

/-! ## The cost of repeated products -/

/-- Sum a hyperbola by halving the rank. -/
theorem hyperbola (x : ℕ) :
    ∑ d ∈ Icc 1 x, x / d ≤ x * (Nat.log 2 x + 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h2 : x < 2
    · interval_cases x <;> decide
    have e := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (le_of_not_gt h2)
    have hsub : Icc 1 (x/2) ⊆ Icc 1 x := by
      intro d hd
      obtain ⟨l,u⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨l,by omega⟩
    have hcut : ∑ d ∈ Icc 1 x, x / 2 / d = ∑ d ∈ Icc 1 (x/2), x / 2 / d := by
      symm
      apply sum_subset hsub
      intro d hd hdn
      obtain ⟨l,u⟩ := mem_Icc.mp hd
      have h : x/2 < d := by
        by_contra! hh
        exact hdn (mem_Icc.mpr ⟨l,hh⟩)
      exact Nat.div_eq_of_lt h
    calc
      _ ≤ ∑ d ∈ Icc 1 x, (1 + 2 * (x / 2 / d)) := by
        apply sum_le_sum
        intro d hd
        have ht : x / 2 / d = x / d / 2 := by
          rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm 2 d]
        omega
      _ = x + 2 * ∑ d ∈ Icc 1 (x/2), x / 2 / d := by
        rw [sum_add_distrib, ← mul_sum,hcut]
        simp [Nat.card_Icc]
      _ ≤ x + 2 * (x / 2 * (Nat.log 2 (x / 2) + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ih _ (by omega))) x
      _ ≤ x * (Nat.log 2 x + 1) := by
        rw [e]
        nlinarith [Nat.mul_div_le x 2]

theorem low_products (ha : IsA377027 a) (N X : ℕ) :
    #{i ∈ Icc 1 N | count a i (a i) * a i ≤ X} ≤ X * (Nat.log 2 X + 1) := by
  let A := {i ∈ Icc 1 N | count a i (a i) * a i ≤ X}
  have hm : Set.MapsTo a A (Icc 1 X : Finset ℕ) := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have hl := (mem_Icc.mp hi).1
    have hp := (term_bounds ha i hl).1
    exact mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_left _ (count_pos (a := a) hl)).trans hb⟩
  change #A ≤ _
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans _ (hyperbola X)
  apply sum_le_sum
  intro d hd
  have h : #{i ∈ A | a i = d} ≤ #(Icc 1 (X/d)) := by
    apply card_le_card_of_injOn (fun i => count a i (a i))
    · intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      obtain ⟨hi,b⟩ := mem_filter.mp hi
      apply mem_Icc.mpr
      exact ⟨count_pos (mem_Icc.mp hi).1, (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr
        (by simpa only [← e] using b)⟩
    · intro i hi j hj eq
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      obtain ⟨hj,f⟩ := mem_filter.mp hj
      exact rk_unique (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hj).1).1 (e.trans f.symm) eq
  simpa [Nat.card_Icc] using h

theorem high_products (ha : IsA377027 a) (N K : ℕ) (hK : 1 ≤ K) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    let H := {i ∈ Icc 1 N | i < N ∧ N/K < a (i+1) ∧ 2 ≤ count a (i+1) (a (i+1))
        ∧ a (i+1+1) ≠ 1}
    (#H) ≤ #D * K := by
  intro D H
  have h : #H ≤ #(D ×ˢ Icc 1 K) := by
    apply card_le_card_of_injOn (fun i => (a (i+1), count a (i+1) (a (i+1))))
    · intro i hi
      obtain ⟨_,lt,b,r,hn⟩ := mem_filter.mp hi
      obtain ⟨l,u,_⟩ := term_bounds ha (i+1) (by omega)
      have dm : a (i+1) ∈ D :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,r.trans (count_mono (by omega))⟩
      have q := (Nat.div_lt_iff_lt_mul hK).mp b
      have hcap : count a (i+1) (a (i+1)) * a (i+1) ≤ i+1 :=
        le_of_not_gt fun h => hn ((rules ha (by omega : 1 ≤ i+1)).2.2 r h)
      have rk : count a (i+1) (a (i+1)) ≤ K := by
        by_contra! hk
        nlinarith
      exact mem_product.mpr ⟨dm,mem_Icc.mpr ⟨by dsimp; omega,rk⟩⟩
    · intro i hi j hj eq
      have h := rk_unique (a := a) (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1)
        (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      omega
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel] using h

theorem exceptional_bound (ha : IsA377027 a) (N K : ℕ) (hK : 1 ≤ K) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    let T := {i ∈ Icc 1 N | 2 ≤ count a i (a i) ∧
      (N ≤ i ∨ 2 ≤ count a (i+1) (a (i+1)))}
    (#T) ≤ N/K * (Nat.log 2 N + 1) + #D * K + 2 * count a N 1 + 2 := by
  intro D T
  let L := {i ∈ Icc 1 N | count a i (a i) * a i ≤ N/K}
  let H := {i ∈ Icc 1 N | i < N ∧ N/K < a (i+1) ∧ 2 ≤ count a (i+1) (a (i+1))
      ∧ a (i+1+1) ≠ 1}
  let O := {i ∈ Icc 1 N | a i = 1}
  let B := O.image (fun i => i-1) ∪ O.image (fun i => i-2)
  let E : Finset ℕ := {N,N-1}
  have hbound : #T ≤ #(L ∪ H) + #(B ∪ E) := by
    apply ncard_cover
    intro i hi
    obtain ⟨hi,r,h⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    by_cases endp : N ≤ i+1
    · have hm : i ∈ E := by simp only [E,mem_insert,mem_singleton]; omega
      exact .inr (mem_union.mpr (.inr hm))
    by_cases hn : a (i+1) = 1
    · have hm : i+1 ∈ O := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩
      exact .inr (mem_union.mpr (.inl (mem_union.mpr
        (.inl (mem_image.mpr ⟨i+1,hm,by omega⟩)))))
    by_cases hn' : a (i+1+1) = 1
    · have hm : i+1+1 ∈ O := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn'⟩
      exact .inr (mem_union.mpr (.inl (mem_union.mpr
        (.inr (mem_image.mpr ⟨i+1+1,hm,by omega⟩)))))
    left
    apply mem_union.mpr
    by_cases lt : N/K < a (i+1)
    · exact .inr (mem_filter.mpr ⟨hi,by omega,lt,h.resolve_left (by omega),hn'⟩)
    have b : count a i (a i) * a i ≤ i :=
      le_of_not_gt fun h => hn ((rules ha l).2.2 r h)
    have e := (rules ha l).2.1 r b
    exact .inl (mem_filter.mpr ⟨hi,by omega⟩)
  have hL : #L ≤ N/K * (Nat.log 2 N + 1) :=
    (low_products ha N (N/K)).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self N K)) 1))
  have hH : #H ≤ #D * K := high_products ha N K hK
  have hB : #B ≤ 2 * count a N 1 := by
    have h1 : #(O.image (fun i => i-1)) ≤ #O := card_image_le
    have h2 : #(O.image (fun i => i-2)) ≤ #O := card_image_le
    have h3 := card_union_le (O.image (fun i => i-1)) (O.image (fun i => i-2))
    change #B ≤ 2 * #O
    dsimp only [B]
    omega
  have hE : #E ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have := card_union_le L H
  have := card_union_le B E
  omega

/-! ## A finite inequality valid at every prefix -/

theorem window_bound (ha : IsA377027 a) (N K : ℕ) (hK : 1 ≤ K) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    (#{p ∈ Ioc (N/3) (N/2) | Nat.Prime p}) ≤
      20 * (N/K * (Nat.log 2 N + 1) + #D * K + count a N 1 + 2) := by
  intro D
  let S := (Icc 1 N).image a
  let U := {j ∈ Icc 1 (N/2) | 2*j ∈ S}
  let P := {p ∈ Ioc (N/3) (N/2) | Nat.Prime p}
  have subP : P ⊆ Icc 1 (N/2) := by
    intro p hp
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,u⟩
  have cardI : #(Icc 1 (N/2)) = N/2 := by simp [Nat.card_Icc]
  change #P ≤ _
  by_cases hc : count a N 1 ≤ N/3
  · have hd : Disjoint P U := by
      apply disjoint_left.mpr
      intro p hp hu
      obtain ⟨hp,prime⟩ := mem_filter.mp hp
      obtain ⟨l,u⟩ := mem_Ioc.mp hp
      exact twice_prime_hole ha hc prime l (by omega) (mem_filter.mp hu).2
    have hu : #P + #U ≤ N/2 := by
      rw [← card_union_of_disjoint hd, ← cardI]
      exact card_le_card (union_subset subP (filter_subset _ _))
    have e := exceptional_bound ha N K hK
    have h := matched_lower ha N
    have f := matched_upper N S
    have z := alternation ha N
    dsimp only [D,S,U] at *
    have d : #{v ∈ Icc 1 N | 2 ≤ count a N v} ≤
        #{v ∈ Icc 1 N | 2 ≤ count a N v} * K := Nat.le_mul_of_pos_right _ hK
    omega
  · have := card_le_card subP
    omega

theorem repeated_mono (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    #{v ∈ Icc 1 m | 2 ≤ count a m v} ≤ #{v ∈ Icc 1 n | 2 ≤ count a n v} := by
  apply card_le_card
  intro v hv
  obtain ⟨hv,r⟩ := mem_filter.mp hv
  obtain ⟨l,u⟩ := mem_Icc.mp hv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u.trans h⟩,r.trans (count_mono h)⟩

/-- Use four windows to avoid needing sharp constants on Chebyshev's function. -/
theorem four_windows {N Q : ℕ}
    (hw : ∀ m ≤ N, #{p ∈ Ioc (m/3) (m/2) | Nat.Prime p} ≤ Q) :
    #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p} ≤ 4 * Q := by
  let P (m : ℕ) := {p ∈ Ioc (m/3) (m/2) | Nat.Prime p}
  let b := 2*(N/3)
  let c := 2*(b/3)
  let d := 2*(c/3)
  have h : #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p} ≤ #(P N ∪ P b) + #(P c ∪ P d) := by
    apply ncard_cover
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Ioc.mp hi
    simp only [P,b,c,d,mem_union,mem_filter,mem_Ioc,hp,and_true]
    omega
  have h1 : #(P N) ≤ Q := hw N le_rfl
  have h2 : #(P b) ≤ Q := hw b (by omega)
  have h3 : #(P c) ≤ Q := hw c (by omega)
  have h4 : #(P d) ≤ Q := hw d (by omega)
  have := card_union_le (P N) (P b)
  have := card_union_le (P c) (P d)
  omega

theorem prime_budget (ha : IsA377027 a) (N K : ℕ) (hK : 1 ≤ K) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    (#{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}) ≤
      80 * (N/K * (Nat.log 2 N + 1) + #D * K + count a N 1 + 2) := by
  intro D
  rw [show 80 = 4 * (20:ℕ) by decide, mul_assoc]
  apply four_windows
  intro m hm
  apply (window_bound ha m K hK).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (count_mono hm)
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.div_le_div_right hm)
      (Nat.add_le_add_right (Nat.log_mono_right hm) _))
    (Nat.mul_le_mul_right _ (repeated_mono a hm))

/-- Quantitative obstruction. At every scale where the prime estimate holds,
the repeated labels and the ones cannot both be sparse. -/
theorem obstruction (ha : IsA377027 a) (N : ℕ)
    (hp : N ≤ 16 * (Nat.log 2 N + 1) * #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    N ≤ 2560^2 * (Nat.log 2 N + 1)^3 * #D + 2560 * (Nat.log 2 N + 1) * (count a N 1 + 2) := by
  intro D
  let L := Nat.log 2 N + 1
  let K := 2560 * L^2
  have h := prime_budget ha N K (show 0 < K by dsimp [K,L]; positivity)
  have q : 2 * N ≤ 2560 * L * (N/K * L + #D * K + count a N 1 + 2) := by
    calc
      _ ≤ 2 * (16 * L * (80 * (N/K * L + #D * K + count a N 1 + 2))) :=
        Nat.mul_le_mul_left 2 (hp.trans (Nat.mul_le_mul_left _ h))
      _ = _ := by ring
  have e : 2560 * L * (N/K * L + #D * K + count a N 1 + 2) =
      N/K * K + (2560^2 * L^3 * #D + 2560 * L * (count a N 1 + 2)) := by
    dsimp [K]
    ring
  rw [e] at q
  have := Nat.div_mul_le_self N K
  change N ≤ 2560^2 * L^3 * #D + 2560 * L * (count a N 1 + 2)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H1 := by
  rintro ⟨n₀, hp⟩ hsparse a ha
  intro fin
  obtain ⟨M,hM⟩ := fin.bddAbove
  have bound (N : ℕ) : count a N 1 ≤ M := by
    have hs : {i ∈ Icc 1 N | a i = 1} ⊆ Icc 1 M := by
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      have hl := (mem_Icc.mp hi).1
      exact mem_Icc.mpr ⟨hl, hM (show i ∈ {n : ℕ | 1 ≤ n ∧ a n = 1} from ⟨hl,hv⟩)⟩
    simpa [count, Nat.card_Icc] using card_le_card hs
  let C := 2560^2 + 2560 * (M + 2)
  obtain ⟨N,hN,small⟩ := hsparse a ha ⟨M,bound⟩ C n₀
  let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
  let L := Nat.log 2 N + 1
  have hL : L ≤ L^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < L by omega) (by decide : 1 ≤ 3)
  apply (Nat.not_le.mpr small)
  calc
    N ≤ 2560^2 * L^3 * #D + 2560 * L * (count a N 1 + 2) := obstruction ha N (hp N hN)
    _ ≤ 2560^2 * L^3 * #D + 2560 * L^3 * (M + 2) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL)
        (Nat.add_le_add_right (bound N) 2)) _
    _ ≤ C * L^3 * (#D + 1) := by
      dsimp only [C]
      ring_nf
      omega

end OMA.R_oeis_a377027_R1_H1_R1
