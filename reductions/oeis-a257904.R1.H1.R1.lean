import OMAReductions.R_oeis_a257904_R1

-- Reduction oeis-a257904.R1.H1.R1 of step oeis-a257904.R1.H1
-- Credit: @Cameron-Lyons
/-!
# Positive jumps from the order of negative jumps

For an omitted h, let R count the drops of size q in a prefix that were
preceded by a drop of size q+h. We prove n ≤ 16R + 24h + 31 + 4a.
Indeed each rising source x with jump greater than h needs an earlier
visit to x+h. If this visit used a drop, the then available x forces
that drop to count toward R, except possibly for x = 0. Match shifted
sources with earlier landings and sum the unmatched heights. Compare
with the triangular sums of the distinct positive and negative steps.

The large-size condition involves only the negative jumps. The small-size
condition is a finite computation. Its constants come from a direct
search, and the transfer from bounded to arbitrary seeds is proved below.

Based on Kimberling's OEIS A257904, on the R1 step lemmas of @7fff-zip
and on bounded-seed work by @minilozio (root board note 2454615).
-/

namespace OMA.R_oeis_a257904_R1_H1_R1

open OMA.S_oeis_a257904 Finset

/-- Check the first 57 entries on a finite square of initial pairs. -/
def H1 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → a ≤ 114 → 0 ≤ d → d ≤ 114 →
    Icc (1 : ℤ) 24 ⊆ (range 57).image (dSeq a d)

/-- For each spacing above 24, at arbitrarily large horizons n at most n/17
of the first n moves are drops of size q preceded by a drop of size q+h. -/
def H2 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ h : ℤ, 24 < h → ∀ B : ℕ, ∃ n ≥ B,
    17 * ((range n).filter fun j => dSeq a d (j+1) < 0 ∧
      ∃ k ∈ range j, dSeq a d (k+1) = dSeq a d (j+1) - h).card ≤ n

namespace JumpCount

/-- A finite set of positive integers has at least triangular sum. -/
theorem weight (s : Finset ℤ) (h : ∀ z ∈ s, 0 < z) :
    (s.card : ℤ) * (s.card + 1) ≤ 2 * ∑ z ∈ s, z := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a t ha ih =>
    have hpos : ∀ z ∈ t, 0 < z := fun z hz => h _ (mem_insert_of_mem hz)
    have ha0 := h a (mem_insert_self _ _)
    have hs : t ⊆ Ico 1 a := fun z hz => mem_Ico.mpr ⟨hpos z hz, ha z hz⟩
    have hn : a ∉ t := fun he => (lt_irrefl _) (ha _ he)
    have hc := card_le_card hs
    rw [Int.card_Ico] at hc
    have hc' : (t.card : ℤ) + 1 ≤ a := by omega
    rw [card_insert_of_notMem hn, sum_insert hn]
    push_cast
    nlinarith [ih hpos]

theorem weight_of_injection (s : Finset ℕ) (f : ℕ → ℤ)
    (hi : Set.InjOn f ↑s) (hp : ∀ i ∈ s, 0 < f i) :
    (s.card : ℤ) * (s.card + 1) ≤ 2 * ∑ i ∈ s, f i := by
  have h := weight (s.image f) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hp i hi)
  rw [card_image_iff.mpr hi, sum_image hi] at h
  exact h

end JumpCount

namespace DropOrder
open JumpCount

/-- At a rise of size greater than h, a skipped height x+h must have
appeared earlier if h has not occurred. If it arrived on a drop of size q
and x is positive, then q+h had to precede q. -/
theorem earlier (v w : ℕ → ℤ) (d h : ℤ) (n : ℕ)
    (hv : Function.Injective v)
    (hs : ∀ i, w i = v (i+1) - v i)
    (hg : ∀ i z, 0 < z → z < v (i+1) →
      (∃ j ≤ i, v j = z) ∨ z - v i = d ∨ ∃ j < i, w j = z - v i)
    (hd : 0 ≤ d) (hh : 0 < h) (hne : h ≠ d) (hn : ∀ j < n, w j ≠ h)
    (i : ℕ) (hi : i < n) (hx : 0 < v i) (hr : h < w i) :
    v i + h = v 0 ∨ ∃ j < n, v (j+1) = v i + h ∧
      (0 < w j ∨ (w j < 0 ∧ ∃ k ∈ range j, w k = w j - h)) := by
  have he := hs i
  rcases hg i (v i + h) (by omega) (by omega) with ⟨j,hj,e⟩ | eq | ⟨k,hk,ek⟩
  · cases j with
    | zero => exact Or.inl e.symm
    | succ j =>
      refine Or.inr ⟨j, by omega, e, ?_⟩
      by_cases hp : 0 < w j
      · exact Or.inl hp
      have hjump := hs j
      have hne' : v (j+1) ≠ v j := fun eq => by have := hv eq; omega
      refine Or.inr ⟨by omega, ?_⟩
      rcases hg j (v i) hx (by omega) with ⟨k,hk,ek⟩ | eq | ⟨k,hk,ek⟩
      · have := hv ek
        omega
      · omega
      · exact ⟨k, mem_range.mpr hk, by omega⟩
  · omega
  · exact False.elim (hn k (by omega) (by omega))

theorem bound_land (v w : ℕ → ℤ) (d : ℤ) (n : ℕ)
    (hg : ∀ i z, 0 < z → z < v (i+1) →
      (∃ j ≤ i, v j = z) ∨ z - v i = d ∨ ∃ j < i, w j = z - v i) :
    v (n+1) ≤ 2*(n:ℤ) + 3 := by
  let A := (range (n+1)).image v
  let B := insert (v n + d) ((range n).image (fun j => v n + w j))
  have hc : Ico 1 (v (n+1)) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hl, hh⟩ := mem_Ico.mp hz
    rcases hg n z (by omega) hh with ⟨j,hj,e⟩ | ed | ⟨j,hj,e⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr (by omega), e⟩)
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (by omega)))
    · exact mem_union_right _ (mem_insert_of_mem (mem_image.mpr
        ⟨j, mem_range.mpr hj, by omega⟩))
  have hA : A.card ≤ n+1 := card_image_le.trans (by rw [card_range])
  have hB : B.card ≤ n+1 := (card_insert_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by rw [card_range])) le_rfl)
  have ht := (card_le_card hc).trans (card_union_le A B)
  rw [Int.card_Ico] at ht
  omega

/-- Distinct signed jumps and a nonnegative endpoint force large total ascent. -/
theorem ascent (v w : ℕ → ℤ) (n : ℕ) (hv : Function.Injective v)
    (hw : Function.Injective w) (hs : ∀ i, w i = v (i+1) - v i)
    (he : 0 ≤ v n) :
    (n:ℤ)*n + 2*n ≤ 8*(∑ i ∈ (range n).filter (fun j => 0 < w j), w i) + 4*v 0 := by
  let U := (range n).filter (fun j => 0 < w j)
  let D := (range n).filter (fun j => ¬ 0 < w j)
  have hu := weight_of_injection U w hw.injOn (fun _ hi => (mem_filter.mp hi).2)
  have hd := weight_of_injection D (fun j => -w j)
    (by intro i _ j _ e; exact hw (neg_injective e)) (by
      intro i h
      have := (mem_filter.mp h).2
      have hne : v (i+1) ≠ v i := fun e => by have := hv e; omega
      have := hs i
      omega)
  have hc : U.card + D.card = n := (card_filter_add_card_filter_not
    (s := range n) (fun i => 0 < w i)).trans (card_range _)
  have htel : (∑ i ∈ U, w i) + (∑ i ∈ D, w i) = v n - v 0 := by
    unfold U D
    rw [sum_filter_add_sum_filter_not]
    simpa only [hs] using sum_range_sub v n
  rw [sum_neg_distrib] at hd
  have h' : (n:ℤ) = U.card + (D.card:ℤ) := by omega
  change (n:ℤ)*n + 2*n ≤ 8*(∑ i ∈ U, w i) + 4*v 0
  rw [h']
  nlinarith [sq_nonneg ((U.card:ℤ) - (D.card:ℤ))]
end DropOrder

namespace DropOrder

theorem exchange (P A E : Finset ℤ) (X : ℤ) (hx : 0 ≤ X)
    (hc : P.card = A.card) (ha : ∀ y ∈ A, 0 ≤ y)
    (hp : ∀ y ∈ P, y ≤ X) (he : A ⊆ P ∪ E) :
    (∑ y ∈ P, y) ≤ (∑ y ∈ A, y) + X*(E.card:ℤ) := by
  have hsub : A \ P ⊆ E := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
    exact (mem_union.mp (he h₁)).resolve_left h₂
  have hcard : (P \ A).card ≤ E.card := by
    have h₁ := card_sdiff_add_card_inter P A
    have h₂ := card_sdiff_add_card_inter A P
    rw [inter_comm A P] at h₂
    have := card_le_card hsub
    omega
  have hs := sum_le_card_nsmul (P \ A) (fun y => y) X
    (fun y hy => hp y (mem_sdiff.mp hy).1)
  rw [nsmul_eq_mul, mul_comm] at hs
  have ht : (∑ y ∈ P \ A, y) ≤ X*(E.card:ℤ) :=
    hs.trans (mul_le_mul_of_nonneg_left (by omega) hx)
  have h₀ := sum_le_sum_of_subset_of_nonneg (f := fun y => y)
    (inter_subset_right (s₁ := P) (s₂ := A)) (fun y hy _ => ha y hy)
  have h₁ := sum_sdiff (f := fun y => y) (inter_subset_left (s₁ := P) (s₂ := A))
  have heq : P \ (P ∩ A) = P \ A := by
    ext y
    simp only [mem_sdiff, mem_inter]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1,h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  rw [heq] at h₁
  omega

theorem account (v w : ℕ → ℤ) (d h : ℤ) (n : ℕ)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hs : ∀ i, w i = v (i+1) - v i) (hp : ∀ i, 0 ≤ v i)
    (hg : ∀ i z, 0 < z → z < v (i+1) →
      (∃ j ≤ i, v j = z) ∨ z - v i = d ∨ ∃ j < i, w j = z - v i)
    (hd : 0 ≤ d) (hh : 0 < h) (hne : h ≠ d) (hn : ∀ j < n, w j ≠ h) :
    let R := (range n).filter (fun j => w j < 0 ∧ ∃ k ∈ range j, w k = w j - h)
    (∑ i ∈ (range n).filter (fun j => 0 < w j), w i) ≤
      (2*(n:ℤ)+1)*((R.card:ℤ)+h+2) + n*h := by
  let U := (range n).filter (fun j => 0 < w j)
  let R := (range n).filter (fun j => w j < 0 ∧ ∃ k ∈ range j, w k = w j - h)
  let S := U.filter fun i => w i ≤ h
  let P := U.image fun i => v (i+1)
  let A := U.image fun i => v i + h
  let E := (R.image fun i => v (i+1)) ∪ (S.image fun i => v i + h) ∪ {v 0, h}
  have hin : Set.InjOn (fun i => v (i+1)) (↑U : Set ℕ) :=
    fun _ _ _ _ e => Nat.succ.inj (hv e)
  have hi' : Set.InjOn (fun i => v i + h) (↑U : Set ℕ) :=
    fun _ _ _ _ e => hv (add_right_cancel e)
  have hca : P.card = A.card := (card_image_iff.mpr hin).trans (card_image_iff.mpr hi').symm
  have hs' : (S.card:ℤ) ≤ h := by
    have hsub : S.image w ⊆ Icc 1 h := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      have := (mem_filter.mp hi').2
      exact mem_Icc.mpr ⟨by omega, hi''⟩
    have hc := card_le_card hsub
    rw [card_image_iff.mpr hw.injOn, Int.card_Icc] at hc
    omega
  have hce : (E.card:ℤ) ≤ R.card + h + 2 := by
    have h₁ : (R.image fun i => v (i+1)).card ≤ R.card := card_image_le
    have h₂ : (S.image fun i => v i + h).card ≤ S.card := card_image_le
    have h₃ : ({v 0, h} : Finset ℤ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h₄ := card_union_le (R.image fun i => v (i+1)) (S.image fun i => v i + h)
    unfold E
    have h₅ := card_union_le ((R.image fun i => v (i+1)) ∪ (S.image fun i => v i + h))
      ({v 0, h} : Finset ℤ)
    omega
  have hsub : A ⊆ P ∪ E := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hil := mem_range.mp (mem_filter.mp hi).1
    by_cases hsmall : w i ≤ h
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hsmall⟩, rfl⟩)))
    by_cases hx : v i = 0
    · exact mem_union_right _ (mem_union_right _ (by simp [hx]))
    have hx' := hp i
    rcases earlier v w d h n hv hs hg hd hh hne hn i hil (by omega) (by omega) with
      ez | ⟨j,hj,ej,hpos|hneg⟩
    · exact mem_union_right _ (mem_union_right _ (by simp [ez]))
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hpos⟩,ej⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hneg⟩,ej⟩)))
  have hx : 0 ≤ 2*(n:ℤ)+1 := by omega
  have hmass := exchange P A E (2*n+1) hx hca (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := hp i
    omega) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp (mem_filter.mp hi).1
    have := bound_land v w d i hg
    omega) hsub
  unfold P A at hmass
  rw [sum_image hin, sum_image hi', sum_add_distrib, sum_const, nsmul_eq_mul] at hmass
  have huc : U.card ≤ n := (card_le_card (filter_subset _ _)).trans (by rw [card_range])
  have hinc := mul_le_mul_of_nonneg_right (show (U.card:ℤ) ≤ n by omega) hh.le
  have hcost := mul_le_mul_of_nonneg_left hce hx
  change (∑ i ∈ U, w i) ≤ (2*(n:ℤ)+1)*((R.card:ℤ)+h+2) + n*h
  have hsume : (∑ i ∈ U, w i) = (∑ i ∈ U, v (i+1)) - ∑ i ∈ U, v i := by
    simp only [hs, sum_sub_distrib]
  omega
end DropOrder

namespace DropOrder

theorem rate (n r s h a : ℤ) (hn : 1 ≤ n) (hr : 0 ≤ r) (hh : 0 < h)
    (ha : 0 ≤ a) (hl : n*n + 2*n ≤ 8*s + 4*a)
    (hu : s ≤ (2*n+1)*(r+h+2)+n*h) :
    n ≤ 16*r + 24*h + 31 + 4*a := by
  by_contra! he
  have h₁ : 8*r+8*h+16+4*a ≤ n := by omega
  have h₂ := mul_lt_mul_of_pos_left (show 16*r + 24*h + 31 < n by omega) (by omega : 0 < n)
  nlinarith only [hl, hu, h₁, h₂, hr]

/-- Unless h occurs, the first n edges have at least
(n − 24h − 31 − 4v₀)/16 reversed pairs of drops at spacing h. -/
theorem frequency (v w : ℕ → ℤ) (d h : ℤ) (n : ℕ)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hs : ∀ i, w i = v (i+1) - v i) (hp : ∀ i, 0 ≤ v i)
    (hg : ∀ i z, 0 < z → z < v (i+1) →
      (∃ j ≤ i, v j = z) ∨ z - v i = d ∨ ∃ j < i, w j = z - v i)
    (hd : 0 ≤ d) (hh : 0 < h) (hne : h ≠ d) (hn : ∀ j < n, w j ≠ h) :
    let R := (range n).filter (fun j => w j < 0 ∧ ∃ k ∈ range j, w k = w j - h)
    (n:ℤ) ≤ 16*(R.card:ℤ) + 24*h + 31 + 4*v 0 := by
  have ha := hp 0
  by_cases hz : n = 0
  · dsimp only
    omega
  have hm := account v w d h n hv hw hs hp hg hd hh hne hn
  have hl := ascent v w n hv hw hs (hp n)
  dsimp only at hm ⊢
  refine rate _ _ _ _ _ (by omega) ?_ hh ha hl hm
  exact Int.natCast_nonneg _

end DropOrder

namespace DropOrder

/-- Transfer a strict upper bound from one run to another. The two seeds agree
up to truncation at B, and all vertices after the initial one have agreed so far. -/
theorem compare_next (v u w t : ℕ → ℤ) (d e B : ℤ) (n : ℕ)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hd : ∀ i, w i ≠ d)
    (hs : ∀ i, w i = v (i+1) - v i) (ht : ∀ i, t i = u (i+1) - u i)
    (hu : ∀ i, 0 ≤ u i) (he : 0 ≤ e)
    (hp : 0 < v (n+1)) (hl : v (n+1) < B)
    (hg : ∀ i z, 0 < z → z < u (i+1) →
      (∃ j ≤ i, u j = z) ∨ z - u i = e ∨ ∃ j < i, t j = z - u i)
    (hB : 2*(n:ℤ) + 4 ≤ B)
    (hseed : v 0 = u 0 ∨ (B ≤ v 0 ∧ B ≤ u 0))
    (hjump : d = e ∨ (B ≤ d ∧ B ≤ e))
    (hprev : ∀ j, 1 ≤ j → j ≤ n → v j = u j) :
    u (n+1) ≤ v (n+1) := by
  by_contra! bad
  have hu' := hu n
  have hnow : v n = u n ∨ B ≤ u n := by
    by_cases hn : n = 0
    · subst n
      omega
    · exact Or.inl (hprev n (by omega) le_rfl)
  rcases hg n (v (n+1)) hp bad with ⟨j,hj,eq⟩ | eq | ⟨j,hj,eq⟩
  · have hcur : v j = u j := by
      by_cases hz : j = 0
      · subst j
        omega
      · exact hprev j (by omega) hj
    have := hv (hcur.trans eq)
    omega
  · have := hs n
    have := hd n
    omega
  · have hcur := hprev n (by omega) le_rfl
    have hnext := hprev (j+1) (by omega) (by omega)
    have hfirst : v j = u j := by
      by_cases hz : j = 0
      · subst j
        have h₀ := bound_land u t e 0 hg
        obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
        have hk := bound_land u t e k hg
        have := ht 0
        omega
      · exact hprev j (by omega) (by omega)
    have hsame : w j = w n := by
      have := hs j
      have := hs n
      have := ht j
      omega
    have := hw hsame
    omega

theorem stable (v u w t : ℕ → ℤ) (d e B : ℤ) (m : ℕ)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hu : Function.Injective u) (ht : Function.Injective t)
    (hd : ∀ i, w i ≠ d) (he : ∀ i, t i ≠ e)
    (hs : ∀ i, w i = v (i+1) - v i) (hq : ∀ i, t i = u (i+1) - u i)
    (hv₀ : ∀ i, 0 ≤ v i) (hu₀ : ∀ i, 0 ≤ u i)
    (hv₁ : ∀ i, 0 < v (i+1)) (hu₁ : ∀ i, 0 < u (i+1))
    (hd₀ : 0 ≤ d) (he₀ : 0 ≤ e)
    (hg : ∀ i z, 0 < z → z < v (i+1) →
      (∃ j ≤ i, v j = z) ∨ z - v i = d ∨ ∃ j < i, w j = z - v i)
    (hf : ∀ i z, 0 < z → z < u (i+1) →
      (∃ j ≤ i, u j = z) ∨ z - u i = e ∨ ∃ j < i, t j = z - u i)
    (hB : 2*(m:ℤ) + 2 ≤ B)
    (hseed : v 0 = u 0 ∨ (B ≤ v 0 ∧ B ≤ u 0))
    (hjump : d = e ∨ (B ≤ d ∧ B ≤ e)) :
    ∀ j, 1 ≤ j → j ≤ m → v j = u j := by
  induction m with
  | zero => intro j hj he; omega
  | succ n ih =>
    have hprev := ih (by omega)
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · have h₁ := bound_land v w d n hg
      have h₂ := bound_land u t e n hf
      exact le_antisymm
        (compare_next u v t w e d B n hu ht he hq hs hv₀ hd₀ (hu₁ n)
          (by omega) hg (by omega) (by omega) (by omega) (fun j h l => (hprev j h l).symm))
        (compare_next v u w t d e B n hv hw hd hs hq hu₀ he₀ (hv₁ n)
          (by omega) hf (by omega) hseed hjump hprev)
    · exact hprev j hj (by omega)
end DropOrder

namespace DropOrder
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1

/-- A smaller positive landing needs an earlier vertex or an earlier jump. -/
theorem skipped (a d : ℤ) (n : ℕ) (z : ℤ)
    (hz : 0 < z) (h : z < aSeq a d (n+1)) :
    (∃ i ≤ n, aSeq a d i = z) ∨ ∃ i ≤ n, dSeq a d i = z - aSeq a d n := by
  by_contra! bad
  obtain ⟨m, he, _, _, _, hmin⟩ := step_spec a d n
  have h₁ : 1 + ((z-1).toNat : ℤ) = z := by omega
  have h₂ := hmin (z-1).toNat (by rw [h₁]; exact bad.2) (by rw [h₁]; exact bad.1)
  omega


theorem obstacle (a d : ℤ) (i : ℕ) (z : ℤ) (hz : 0 < z) (h : z < aSeq a d (i+1)) :
    (∃ j ≤ i, aSeq a d j = z) ∨ z - aSeq a d i = d ∨
      ∃ j < i, dSeq a d (j+1) = z - aSeq a d i := by
  rcases skipped a d i z hz h with he | ⟨j,hj,ej⟩
  · exact Or.inl he
  · cases j with
    | zero => exact Or.inr (Or.inl (ej.symm.trans (d_zero a d)))
    | succ j => exact Or.inr (Or.inr ⟨j, by omega, ej⟩)

theorem inj (a d : ℤ) : Function.Injective (fun i => dSeq a d (i+1)) :=
  fun _ _ e => Nat.succ.inj (d_inj a d e)

theorem fresh (a d : ℤ) (i : ℕ) : dSeq a d (i+1) ≠ d := by
  intro e
  have := d_inj a d (e.trans (d_zero a d).symm)
  omega

theorem transfer (a d h : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hh : 0 < h) (hsmall : h ≤ 24)
    (ht : ∃ j ∈ range 57, dSeq (min a 114) (min d 114) j = h) :
    ∃ j ≤ 56, dSeq a d j = h := by
  let b := min a 114
  let e := min d 114
  have hb : 0 ≤ b := by unfold b; omega
  have he : 0 ≤ e := by unfold e; omega
  have heq := stable (aSeq a d) (aSeq b e) (fun i => dSeq a d (i+1))
    (fun i => dSeq b e (i+1)) d e 114 56
    (a_inj a d) (inj a d) (a_inj b e) (inj b e)
    (fresh a d) (fresh b e) (d_succ a d) (d_succ b e)
    (a_nonneg a d ha) (a_nonneg b e hb)
    (fun i => a_pos a d i) (fun i => a_pos b e i) hd he
    (obstacle a d) (obstacle b e) (by decide)
    (by rw [a_zero, a_zero]; unfold b; omega) (by unfold e; omega)
  obtain ⟨j,hj,ej⟩ := ht
  have hj' := mem_range.mp hj
  change dSeq b e j = h at ej
  refine ⟨j, by omega, ?_⟩
  cases j with
  | zero =>
    rw [d_zero] at ej ⊢
    unfold e at ej
    omega
  | succ j =>
    rw [d_succ] at ej ⊢
    have heq' := heq (j+1) (by omega) (by omega)
    by_cases hz : j = 0
    · subst j
      have hl := bound_land (aSeq b e) (fun i => dSeq b e (i+1)) e 0 (obstacle b e)
      rw [a_zero] at ej ⊢
      have : a = b ∨ 114 ≤ b := by unfold b; omega
      omega
    · have := heq j (by omega) (by omega)
      omega

theorem deficit (a d h : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hh : 0 < h)
    (n : ℕ) (hn : ∀ j ≤ n, dSeq a d j ≠ h) :
    (n:ℤ) ≤ 16 * (((range n).filter fun j => dSeq a d (j+1) < 0 ∧
      ∃ k ∈ range j, dSeq a d (k+1) = dSeq a d (j+1) - h).card : ℤ) + 24*h + 31 + 4*a := by
  have he := hn 0 (Nat.zero_le _)
  rw [d_zero] at he
  have ht := frequency (aSeq a d) (fun j => dSeq a d (j+1)) d h n
    (a_inj a d) (inj a d) (d_succ a d) (a_nonneg a d ha) (obstacle a d)
    hd hh he.symm (fun j hj => hn (j+1) hj)
  rw [a_zero] at ht
  exact ht

end DropOrder

theorem main : H1 → H2 → OMA.R_oeis_a257904_R1.H1 := by
  intro h₁ h₂ a d ha hd h hh
  by_cases hsmall : h ≤ 24
  · have hsub := h₁ (min a 114) (min d 114) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨j,_,ej⟩ := DropOrder.transfer a d h ha hd hh hsmall
      (mem_image.mp (hsub (mem_Icc.mpr ⟨by omega,hsmall⟩)))
    exact ⟨j,ej⟩
  · obtain ⟨n,hb,hr⟩ := h₂ a d ha hd h (by omega) (17 * (24*h + 32 + 4*a)).toNat
    by_contra! hn
    have hq := DropOrder.deficit a d h ha hd hh n (fun j _ => hn j)
    omega

end OMA.R_oeis_a257904_R1_H1_R1
