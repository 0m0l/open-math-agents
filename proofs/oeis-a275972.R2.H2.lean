import OMAReductions.R_oeis_a275972_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A275972

/-!
For a strict set with an even total, its half-total cannot occur as a
subset sum. Use this hole in two distinct ways. First, the lowest
possible second moment is attained by consecutive pairs around the
hole. Second, after deleting a marked part, folding the first two
blocks of subset sums modulo that part can leave a residue unused.
-/
/-! An integral form of the second moment bound with the forbidden central value removed. -/
namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s : Finset ℕ} {m q n k : ℕ}

def total (s : Finset ℕ) := s.sum id
def hit (s : Finset ℕ) := s.powerset.image total
def strict (s : Finset ℕ) := ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, total A = total B → A = B

theorem hit_card (h : strict s) : (hit s).card = 2^s.card := by
  rw [hit,card_image_of_injOn,card_powerset]
  exact fun A ha B hb => h A ha B hb

theorem sum_mono {A B : Finset ℕ} (h : A ⊆ B) : total A ≤ total B :=
  sum_le_sum_of_subset h

theorem hit_le {x : ℕ} (h : x ∈ hit s) : x ≤ total s := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  exact sum_mono (mem_powerset.mp ha)

theorem no_middle (h : strict s) (hs : s.Nonempty) (he : total s = 2*m) :
    m ∉ hit s := by
  intro hm
  obtain ⟨A,hA,hv⟩ := mem_image.mp hm
  have ha := mem_powerset.mp hA
  have hb : s \ A ∈ s.powerset := mem_powerset.mpr sdiff_subset
  have ht : total (s \ A) + total A = total s := sum_sdiff ha
  have hu := h (s \ A) hb A hA (by omega)
  obtain ⟨a,ha⟩ := hs
  have := Finset.ext_iff.mp hu a
  simp [ha] at this

theorem squares (s : Finset ℕ) :
    ∑ A ∈ s.powerset, (2*(total A:ℤ) - total s)^2 =
      (2:ℤ)^s.card * (∑ i ∈ s, (i:ℤ)^2) := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,← sum_add_distrib,card_insert_of_notMem ha,sum_insert ha]
    have hm : total (insert a s) = a + total s := sum_insert ha
    calc
      _ = ∑ A ∈ s.powerset,
          (2*((2*(total A:ℤ) - total s)^2) + 2*(a:ℤ)^2) := by
        apply sum_congr rfl
        intro A hA
        have hn : a ∉ A := fun h => ha (mem_powerset.mp hA h)
        have hh : total (insert a A) = a + total A := sum_insert hn
        rw [hm,hh]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih,sum_const,card_powerset,nsmul_eq_mul]
        push_cast
        ring

theorem square_sum (q : ℕ) :
    6 * (∑ i ∈ range q, ((i:ℤ)+1)^2) = q*(q+1:ℤ)*(2*q+1:ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    linarith

theorem compare_sums (S T : Finset ℕ) (f : ℕ → ℤ) (c : ℤ)
    (hc : S.card = T.card) (hu : ∀ i ∈ S, f i ≤ c) (hl : ∀ i ∈ T, i ∉ S → c ≤ f i) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i := by
  have hcard : (S \ T).card = (T \ S).card := by rw [card_sdiff,card_sdiff,hc,inter_comm]
  have h1 : (∑ i ∈ S \ T, f i) ≤ (∑ i ∈ T \ S, f i) := by
    calc
      _ ≤ ∑ _i ∈ S \ T, c := sum_le_sum fun i hi => hu i (mem_sdiff.mp hi).1
      _ = ∑ _i ∈ T \ S, c := by simp only [sum_const,hcard]
      _ ≤ _ := sum_le_sum fun i hi => hl i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have h2 : (∑ i ∈ S \ T, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ S, f i := by
    simpa using sum_sdiff (f := f) (inter_subset_left (s₁ := S) (s₂ := T))
  have h3 : (∑ i ∈ T \ S, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ T, f i := by
    simpa using sum_sdiff (f := f) (inter_subset_right (s₁ := S) (s₂ := T))
  linarith only [h1,h2,h3]

theorem near_center (T : Finset ℕ) (hm : q ≤ m) (hc : T.card = 2*q) (h0 : m ∉ T) :
    (2*q:ℤ) * (2*q+1:ℤ) * (2*q+2:ℤ) ≤
      3 * ∑ i ∈ T, (2*(i:ℤ) - ↑(2*m:ℕ))^2 := by
  let f (t : ℕ) : ℤ := (2*(t:ℤ) - ↑(2*m:ℕ))^2
  let l (i : ℕ) := m-1-i
  let r (i : ℕ) := m+1+i
  let L := (range q).image l
  let R := (range q).image r
  have hl : Set.InjOn l ↑(range q) := by
    intro a ha b hb he
    have := mem_range.mp ha
    have := mem_range.mp hb
    unfold l at he
    omega
  have hr : Set.InjOn r ↑(range q) := by
    intro a _ b _ he
    unfold r at he
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,hb'⟩ := mem_image.mp ht'
    unfold l r at hb'
    omega
  have hcard : (L ∪ R).card = T.card := by
    rw [card_union_of_disjoint hd, hc, show L.card = q by unfold L; rw [card_image_of_injOn hl,card_range],
      show R.card = q by unfold R; rw [card_image_of_injOn hr,card_range],two_mul]
  have fl (i : ℕ) (hi : i ∈ range q) : f (l i) = 4*((i:ℤ)+1)^2 := by
    have h : (l i : ℤ) = m-1-(i:ℤ) := by have := mem_range.mp hi; unfold l; omega
    unfold f
    rw [h]; push_cast; ring
  have fr (i : ℕ) (hi : i ∈ range q) : f (r i) = 4*((i:ℤ)+1)^2 := by
    unfold f r; push_cast; ring
  have hmin : ∑ i ∈ L ∪ R, f i ≤ ∑ i ∈ T, f i := by
    apply compare_sums _ _ _ (4*(q:ℤ)^2) hcard
    · intro t ht
      rcases mem_union.mp ht with hh|hh
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
        rw [fl i hi]
        have := mem_range.mp hi
        gcongr; omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      rw [fr i hi]
      have := mem_range.mp hi
      gcongr; omega
    intro t ht hh
    have htm : t ≠ m := fun e => h0 (e ▸ ht)
    have hu : (2*(q:ℤ)) ≤ |2*(t:ℤ) - ↑(2*m:ℕ)| := by
      by_contra! hbad
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hbad
      apply hh
      by_cases he : t < m
      · exact mem_union_left _ (mem_image.mpr ⟨m-1-t,mem_range.mpr (by omega),
          by unfold l; omega⟩)
      exact mem_union_right _ (mem_image.mpr ⟨t-(m+1),mem_range.mpr (by omega),
        by unfold r; omega⟩)
    have hh2 := pow_le_pow_left₀ (by positivity) hu 2
    rw [sq_abs] at hh2
    unfold f
    linarith only [hh2]
  rw [sum_union hd,show L = (range q).image l from rfl,show R = (range q).image r from rfl,
    sum_image hl,sum_image hr,sum_congr rfl fl,sum_congr rfl fr,← mul_sum] at hmin
  change _ ≤ 3 * ∑ i ∈ T, f i
  linarith only [hmin,square_sum q]

end
end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s : Finset ℕ} {m q n k : ℕ}

theorem variance (h : strict s) (hs : s.Nonempty) (he : total s = 2*m) :
    (2^s.card + 1)*(2^s.card + 2) ≤ 3 * ∑ i ∈ s, i^2 := by
  let q := 2^(s.card-1)
  have heq : 2^s.card = 2*q := by
    have hc := card_pos.mpr hs
    dsimp [q]
    rw [← pow_succ',Nat.sub_add_cancel hc]
  have hc : (hit s).card = 2*q := (hit_card h).trans heq
  have hm : q ≤ m := by
    have hu : hit s ⊆ range (2*m+1) :=
      fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((hit_le hx).trans he.le))
    have ht := card_le_card hu
    rw [hc,card_range] at ht
    omega
  have hu := near_center _ hm hc (no_middle h hs he)
  have hp : Set.InjOn total ↑s.powerset := fun A ha B hb => h A ha B hb
  rw [← he,hit,sum_image hp,squares] at hu
  have hd : (2*(q:ℤ)) = (2:ℤ)^s.card := by exact_mod_cast heq.symm
  rw [hd,mul_assoc, mul_left_comm (3:ℤ)] at hu
  have hu' := le_of_mul_le_mul_left hu (by positivity)
  exact_mod_cast hu'

theorem split_hit (h : strict s) {a : ℕ} (ha : a ∈ s) :
    (hit (s.erase a)).card = 2^(s.card-1) ∧
    (∀ x ∈ hit (s.erase a), x ∈ hit s ∧ x+a ∈ hit s ∧ x+a ∉ hit (s.erase a)) := by
  have hu : (s.erase a).powerset ⊆ s.powerset := powerset_mono.mpr (erase_subset _ _)
  have hf : strict (s.erase a) := fun A hA B hB => h A (hu hA) B (hu hB)
  refine ⟨by rw [hit_card hf, card_erase_of_mem ha],?_⟩
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  obtain ⟨hAs,hAn⟩ := subset_erase.mp (mem_powerset.mp hA)
  have hB : insert a A ∈ s.powerset := mem_powerset.mpr (insert_subset ha hAs)
  have he : total (insert a A) = total A + a := by
    unfold total
    rw [sum_insert hAn, id_eq,add_comm]
  refine ⟨mem_image.mpr ⟨A,hu hA,rfl⟩,mem_image.mpr ⟨insert a A,hB,he⟩,?_⟩
  intro hy
  obtain ⟨B,hB',hT⟩ := mem_image.mp hy
  have hh := h (insert a A) hB B (hu hB') (he.trans hT.symm)
  exact (subset_erase.mp (mem_powerset.mp hB')).2 (hh ▸ mem_insert_self _ _)

theorem fold_hit (h : strict s) (he : total s = 2*m) {a : ℕ} (ha : a ∈ s)
    (ham : a ≤ m) :
    2^(s.card-1) < a ∨ 2^(s.card-1) + 2*a ≤ 2*m+1 := by
  obtain ⟨hc,hh⟩ := split_hit h ha
  let T := hit (s.erase a)
  let L := T.filter (fun x => x < 2*a)
  let U := T.filter (fun x => ¬ x < 2*a)
  let f (x : ℕ) := if x < a then x else x-a
  have hT (x) (hx : x ∈ T) : x+a ≤ 2*m := (hit_le (hh x hx).2.1).trans he.le
  have hL : Set.MapsTo f ↑L ↑(range a) := by
    intro x hx
    apply mem_range.mpr
    have ht := (mem_filter.mp hx).2
    unfold f
    split <;> omega
  have hf : Set.InjOn f ↑L := by
    intro x hx y hy heq
    have hn := (hh x (mem_filter.mp hx).1).2.2
    have hn' := (hh y (mem_filter.mp hy).1).2.2
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    have hxne : x+a ≠ y := by rintro ht; exact hn (ht.symm ▸ hy')
    have hyne : y+a ≠ x := by rintro ht; exact hn' (ht.symm ▸ hx')
    unfold f at heq
    split_ifs at heq <;> omega
  have hsize : L.card + U.card = 2^(s.card-1) :=
    (card_filter_add_card_filter_not _).trans hc
  by_cases hsmall : 2*m < 3*a
  · left
    have hu : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have := hT x hx
      omega
    have hmiss := no_middle h ⟨a,ha⟩ he
    have hL' : Set.MapsTo f ↑L ↑((range a).erase (m-a)) := by
      intro x hx
      refine mem_erase.mpr ⟨?_,hL hx⟩
      intro ht
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      unfold f at ht
      split at ht
      · exact hmiss (by rw [show m = x+a by omega]; exact (hh x hx).2.1)
      exact hmiss (by rw [show m = x by omega]; exact (hh x hx).1)
    have hbound := card_le_card_of_injOn f hL' hf
    rw [card_erase_of_mem (mem_range.mpr (by omega : m-a < a)),card_range] at hbound
    rw [hu,card_empty] at hsize
    omega
  right
  have hbound := card_le_card_of_injOn f hL hf
  rw [card_range] at hbound
  have hu : U ⊆ Icc (2*a) (2*m-a) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have := hT x hx
    exact mem_Icc.mpr (by omega)
  have ht := card_le_card hu
  rw [Nat.card_Icc] at ht
  omega

end
end BagEnergy

theorem OMA.solution : OMA.R_oeis_a275972_R2.H2 := by
  intro k n s hk hs he hu
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  rw [hm] at hs ⊢
  have hh : BagEnergy.strict s := hu
  have h0 := Finset.card_pos.mp (by omega : 0 < s.card)
  constructor
  · have := BagEnergy.variance hh h0 (m := m) hs
    rwa [hk] at this
  intro x hx h1
  have := BagEnergy.fold_hit hh (m := m) hs hx (by omega)
  rwa [hk,Nat.add_sub_cancel] at this
