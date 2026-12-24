import OMAReductions.R_oeis_a275972_R2_H3_R1
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A275972

/-!
Dominance at excess five and seven. The largest-part deletion observation
is due to @sunidhiashtekar in the notes for A275972. Force a large maximum
by two midpoint bounds, then use exact certificates of impossible low
subset sums. See BagEnergy.above_half.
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

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k : ℕ}

lemma part_le {a : ℕ} (h : a ∈ s) : a ≤ total s :=
  single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h

lemma hit_part {a : ℕ} (h : a ∈ s) : a ∈ hit s :=
  mem_image.mpr ⟨{a},mem_powerset.mpr (singleton_subset_iff.mpr h),by simp [total]⟩

lemma smaller (h : strict s) {t : Finset ℕ} (ht : t ⊆ s) : strict t :=
  fun A ha B hb => h A (powerset_mono.mpr ht ha) B (powerset_mono.mpr ht hb)

/-- A finite certificate of an impossible initial pattern of missing sums.
Each predicted part is indecomposable inside b. A collision, possibly
above the cutoff, proves that this prefix cannot be extended. -/
def certificate (b holes : Finset ℕ) (u : ℕ) : Prop :=
  (∀ a ∈ b, a ≤ u ∧ a ∉ holes ∧ a ∉ hit (b.erase a)) ∧
  (∀ a ∈ range (u+1), a ∉ holes → a ∈ hit b) ∧ (hit b).card < 2^b.card

theorem impossible (h : strict s) (b holes : Finset ℕ) (u : ℕ)
    (hcert : certificate b holes u)
    (hp : ∀ a ≤ u, a ∈ hit s ↔ a ∉ holes) : False := by
  obtain ⟨hc,ha,hb⟩ := hcert
  have he (a : ℕ) (hu : a ≤ u) : a ∈ s ↔ a ∈ b := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      constructor
      · intro has
        by_contra han
        have ht := ha a (mem_range.mpr (by omega)) ((hp a hu).mp (hit_part has))
        obtain ⟨A,hA,hv⟩ := mem_image.mp ht
        have hAs : A ⊆ s := by
          intro z hz
          have hzb := mem_powerset.mp hA hz
          have hlt : z < a := lt_of_le_of_ne ((part_le hz).trans hv.le)
            (fun he => han (he ▸ hzb))
          exact (ih z hlt (by omega)).mpr hzb
        have he := h A (mem_powerset.mpr hAs) {a}
          (mem_powerset.mpr (singleton_subset_iff.mpr has)) (by simpa [total] using hv)
        exact han (mem_powerset.mp hA (by rw [he]; simp))
      intro hab
      by_contra han
      obtain ⟨A,hA,hv⟩ := mem_image.mp ((hp a hu).mpr (hc a hab).2.1)
      apply (hc a hab).2.2
      refine mem_image.mpr ⟨A,mem_powerset.mpr ?_,hv⟩
      intro z hz
      have hzs := mem_powerset.mp hA hz
      have hlt : z < a := lt_of_le_of_ne ((part_le hz).trans hv.le)
        (fun he => han (he ▸ hzs))
      exact mem_erase.mpr ⟨hlt.ne,(ih z hlt (by omega)).mp hzs⟩
  have hbs : b ⊆ s := fun a ha => (he a (hc a ha).1).mpr ha
  exact hb.ne (hit_card (smaller h hbs))

set_option maxHeartbeats 1500000 in
theorem ban12 (h : strict s) (hp : ∀ a ≤ 6, a ∈ hit s ↔ a ∉ ({1,2} : Finset ℕ)) : False :=
  impossible h {3,4,5,6} _ _ (by unfold certificate; decide) hp

set_option maxHeartbeats 1500000 in
theorem ban126 (h : strict s) (hp : ∀ a ≤ 11, a ∈ hit s ↔ a ∉ ({1,2,6} : Finset ℕ)) : False :=
  impossible h {3,4,5,10,11} _ _ (by unfold certificate; decide) hp

set_option maxHeartbeats 1500000 in
theorem ban234 (h : strict s) (hp : ∀ a ≤ 11, a ∈ hit s ↔ a ∉ ({2,3,4} : Finset ℕ)) : False :=
  impossible h {1,5,7,9,11} _ _ (by unfold certificate; decide) hp

set_option maxHeartbeats 2500000 in
theorem ban124 (h : strict s) (hp : ∀ a ≤ 19, a ∈ hit s ↔ a ∉ ({1,2,4} : Finset ℕ)) : False :=
  impossible h {3,5,6,7,17,19} _ _ (by unfold certificate; decide) hp

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r : ℕ}

def low (s : Finset ℕ) (m : ℕ) := range m \ hit s

lemma mem_low {x : ℕ} : x ∈ low s m ↔ x < m ∧ x ∉ hit s := by
  simp [low]

lemma mirror {x : ℕ} (ht : x ∈ hit s) : total s - x ∈ hit s := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
  have he : total (s \ A) + total A = total s := sum_sdiff (mem_powerset.mp hA)
  exact mem_image.mpr ⟨s \ A,mem_powerset.mpr sdiff_subset,by omega⟩

lemma high {x : ℕ} (he : total s = 2*m) (hx : x ∈ low s m) :
    m < 2*m-x ∧ 2*m-x ≤ 2*m ∧ 2*m-x ∉ hit s := by
  obtain ⟨h1,h2⟩ := mem_low.mp hx
  refine ⟨by omega,by omega,fun h => h2 ?_⟩
  have := mirror h
  rwa [he,show 2*m-(2*m-x) = x by omega] at this

theorem few (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^s.card = 2*q) (hm : m = q+r) : (low s m).card ≤ r := by
  let L := low s m
  let U := L.image (2*m-·)
  have hc : U.card = L.card := card_image_of_injOn (by
    intro x hx y hy hxy
    have := (mem_low.mp hx).1
    have := (mem_low.mp hy).1
    dsimp at hxy
    omega)
  have hl : Disjoint L U := by
    refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (high he hy).1.not_ge (mem_low.mp hx).1.le
  have hm0 : m ∉ L ∪ U := by
    intro ht
    rcases mem_union.mp ht with hh|hh
    · exact lt_irrefl _ (mem_low.mp hh).1
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hh
    exact (high he hy).1.ne hy'.symm
  have hd : insert m (L ∪ U) ⊆ range (2*m+1) \ hit s := by
    intro x hx
    apply mem_sdiff.mpr
    rw [mem_range]
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by omega,no_middle h hs he⟩
    rcases mem_union.mp hx with hh|hh
    · obtain ⟨h1,h2⟩ := mem_low.mp hh
      exact ⟨by omega,h2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact ⟨Nat.lt_succ_of_le (high he hy).2.1,(high he hy).2.2⟩
  have hh : hit s ⊆ range (2*m+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((hit_le hx).trans he.le))
  have ht := card_le_card hd
  rw [card_insert_of_notMem hm0,card_union_of_disjoint hl,hc,
    card_sdiff_of_subset hh,card_range,hit_card h,hq] at ht
  change L.card ≤ r
  omega

lemma odd_part (h : strict s) (he : total s = 2*m) (hq : m+1 < 2^s.card) :
    ∃ a ∈ s, Odd a := by
  by_contra! hbad
  have heven (x) (hx : x ∈ hit s) : Even x := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    apply even_iff_two_dvd.mpr
    exact dvd_sum (fun z hz => even_iff_two_dvd.mp
      (Nat.not_odd_iff_even.mp (hbad z (mem_powerset.mp hA hz))))
  have ht : hit s ⊆ (range (m+1)).image (2*·) := by
    intro x hx
    have := (hit_le hx).trans he.le
    obtain ⟨a,ha⟩ := heven x hx
    exact mem_image.mpr ⟨a,mem_range.mpr (by omega),by omega⟩
  have hu := (card_le_card ht).trans card_image_le
  rw [card_range,hit_card h] at hu
  omega

lemma odd_lower (h : strict s) (ha : ∃ a ∈ s, Odd a) :
    2^(s.card-1) ≤ ((hit s).filter fun x => x % 2 = 1).card := by
  obtain ⟨a,ha,hodd⟩ := ha
  obtain ⟨hc,hh⟩ := split_hit h ha
  obtain ⟨t,ht⟩ := hodd
  let f (x : ℕ) := if x % 2 = 1 then x else x+a
  rw [← hc]
  apply card_le_card_of_injOn f
  · intro x hx
    apply mem_filter.mpr
    unfold f
    split
    · exact ⟨(hh x hx).1,by omega⟩
    · exact ⟨(hh x hx).2.1,by omega⟩
  intro x hx y hy heq
  have hx' : x+a ≠ y := by rintro ht; exact (hh x hx).2.2 (ht.symm ▸ hy)
  have hy' : y+a ≠ x := by rintro ht; exact (hh y hy).2.2 (ht.symm ▸ hx)
  unfold f at heq
  split_ifs at heq <;> omega

lemma odd_unique (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^(s.card-1) = q) (hm : m = q+3) (hm' : m % 2 = 1) (hq' : 8 ≤ q)
    {x y : ℕ} (hx : x ∈ low s m) (hy : y ∈ low s m)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) : x = y := by
  let R := (range m).image (fun i => 2*i+1)
  have f (i : ℕ) (hi : i ≤ 2*m) (ho : i % 2 = 1) : i ∈ R :=
    mem_image.mpr ⟨i/2,mem_range.mpr (by omega),by omega⟩
  let O := (hit s).filter fun z => z % 2 = 1
  have hc : 2^s.card = 2*q := by
    rw [← hq,← pow_succ',Nat.sub_add_cancel (card_pos.mpr hs)]
  have h₀ : q ≤ O.card := hq ▸ odd_lower h (odd_part h he (by omega))
  have h₁ : O ⊆ R := fun z hz => f z ((hit_le (mem_filter.mp hz).1).trans he.le)
    (mem_filter.mp hz).2
  have h₂ : R.card ≤ m := card_image_le.trans (card_range _).le
  obtain ⟨hx',hx''⟩ := mem_low.mp hx
  obtain ⟨hy',hy''⟩ := mem_low.mp hy
  by_contra hn
  let V : Finset ℕ := {x,y,m,2*m-x,2*m-y}
  have hv : V.card = 5 := by
    unfold V
    repeat first | rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
                 | rw [card_singleton]
  have hv' : V ⊆ R \ O := by
    intro z hz
    refine mem_sdiff.mpr ⟨f z ?_ ?_,fun hh => ?_⟩
    · simp only [V,mem_insert,mem_singleton] at hz
      omega
    · simp only [V,mem_insert,mem_singleton] at hz
      omega
    have hu := (mem_filter.mp hh).1
    simp only [V,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact hx'' hu
    · exact hy'' hu
    · exact no_middle h hs he hu
    · exact (high he hx).2.2 hu
    exact (high he hy).2.2 hu
  have := card_le_card hv'
  rw [card_sdiff_of_subset h₁,hv] at this
  omega

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r a t : ℕ}

lemma zero_hit (s : Finset ℕ) : 0 ∈ hit s :=
  mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),by simp [total]⟩

lemma even_block (h : strict s) (he : total s = 2*m) (ha : a ∈ s)
    (ht : m = a+t) (hl : 2*t < a) {x y : ℕ} (hxy : x+y = 2*t) :
    x ∈ low s m ∨ y ∈ low s m := by
  by_contra! hh
  have hh' (z : ℕ) (hz : z ≤ 2*t) (hn : z ∉ low s m) : z ∈ hit (s.erase a) := by
    have hu : z ∈ hit s := by
      by_contra hu
      exact hn (mem_low.mpr ⟨by omega,hu⟩)
    obtain ⟨A,hA,hv⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨A,mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp hA,?_⟩),hv⟩
    intro hbad
    have := part_le hbad
    omega
  have hx := hh' x (by omega) hh.1
  have hy := hh' y (by omega) hh.2
  have hu := mirror hy
  have hc : total (s.erase a) + a = total s := sum_erase_add _ id ha
  apply ((split_hit h ha).2 x hx).2.2
  rwa [show total (s.erase a) - y = x+a by omega] at hu

lemma block (h : strict s) (he : total s = 2*m) (ha : a ∈ s)
    (ht : m = a+t) (hl : 2*t < a) : t ∈ low s m ∧ 2*t ∈ low s m := by
  have h₁ := even_block h he ha ht hl (show t+t = 2*t by omega)
  have h₂ := even_block h he ha ht hl (show 0 + 2*t = 2*t by omega)
  exact ⟨h₁.elim id id,h₂.resolve_left (fun h => (mem_low.mp h).2 (zero_hit s))⟩

lemma pattern_of_card {L : Finset ℕ} (h1 : L ⊆ low s m) (h2 : (low s m).card ≤ L.card)
    (hu : n < m) : ∀ i ≤ n, i ∈ hit s ↔ i ∉ L := by
  have h := eq_of_subset_of_card_le h1 h2
  intro i hi
  rw [h,mem_low]
  simp [lt_of_le_of_lt hi hu]

lemma exclude2 (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^s.card = 2*q) (hm : m = q+2) (hq' : 8 ≤ q) (ha : q+1 ∈ s) : False := by
  have ht := block h he ha (t := 1) (by omega) (by omega)
  have hl : ({1,2} : Finset ℕ) ⊆ low s m := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ht
  exact ban12 h (pattern_of_card hl (by simpa using few h hs he hq hm) (by omega))

lemma exclude3 (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^(s.card-1) = q) (hm : m = q+3) (hm' : m % 2 = 1) (hq' : 32 ≤ q)
    (ha : a ∈ s) (ht : q < a) (hlt : a < m) : False := by
  have hc : 2^s.card = 2*q := by
    rw [← hq,← pow_succ',Nat.sub_add_cancel (card_pos.mpr hs)]
  have hf := few h hs he hc hm
  have h124 (h1 : 1 ∈ low s m) (h2 : 2 ∈ low s m) (h4 : 4 ∈ low s m) : False := by
    have hL : ({1,2,4} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h1,h2,h4⟩
    exact ban124 h (pattern_of_card hL (by simpa using hf) (by omega))
  rcases (by omega : a = q+1 ∨ a = q+2) with hy | hy
  · obtain ⟨h2,h4⟩ := block h he ha (t := 2) (by omega) (by omega)
    rcases even_block h he ha (t := 2) (by omega) (by omega)
      (show 1+3 = 2*2 by decide) with h1|h3
    · exact h124 h1 h2 h4
    have hL : ({2,3,4} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h2,h3,h4⟩
    exact ban234 h (pattern_of_card hL (by simpa using hf) (by omega))
  obtain ⟨h1,h2⟩ := block h he ha (t := 1) (by omega) (by omega)
  by_cases h4 : 4 ∈ low s m
  · exact h124 h1 h2 h4
  by_cases h6 : 6 ∈ low s m
  · have hL : ({1,2,6} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h1,h2,h6⟩
    exact ban126 h (pattern_of_card hL (by simpa using hf) (by omega))
  apply ban12 h
  intro i hi
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro hx (rfl|rfl)
    · exact (mem_low.mp h1).2 hx
    · exact (mem_low.mp h2).2 hx
  intro hne
  by_contra hbad
  have hlow := mem_low.mpr (show i < m ∧ i ∉ hit s from ⟨by omega,hbad⟩)
  rcases (by omega : i = 0 ∨ i = 4 ∨ i = 6 ∨ i % 2 = 1) with rfl|rfl|rfl|ho
  · exact hbad (zero_hit s)
  · exact h4 hlow
  · exact h6 hlow
  exact hne (Or.inl (odd_unique h hs he hq hm hm' (by omega) hlow h1 ho rfl))

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r a t : ℕ}

lemma minimum (h : strict s) : 2^s.card ≤ total s + 1 := by
  have hc : hit s ⊆ range (total s + 1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hit_le hz))
  simpa only [hit_card h,card_range] using card_le_card hc

lemma four_le (hc : s.card = 4) (hm : ∀ z ∈ s, z ≤ 6) : total s ≤ 18 := by
  have hh : s ⊆ range 7 := fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hm z hz))
  calc
    total s ≤ ∑ z ∈ s, (3+(z-3)) := sum_le_sum (fun z hz => by change z ≤ _; omega)
    _ = 12 + ∑ z ∈ s, (z-3) := by rw [sum_add_distrib,sum_const,hc]; rfl
    _ ≤ 12 + ∑ z ∈ range 7, (z-3) := Nat.add_le_add_left (sum_le_sum_of_subset hh) _
    _ = 18 := by decide

lemma power_even (hq : 2^k = q) (hk : 1 ≤ k) : q % 2 = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at hq
  norm_num at hq
  omega

lemma above_half (h : strict s) (hk : s.card = k+1) (hq : 2^k = q)
    (he : total s = 2*m) (ha : a ∈ s) (hm : ∀ z ∈ s, z ≤ a)
    (hr : m ≤ q+1 ∨ (8 ≤ q ∧ m ≤ q+2) ∨ (32 ≤ q ∧ m ≤ q+3)) :
    m < a := by
  have hs : s.Nonempty := ⟨a,ha⟩
  have hc : 2^s.card = 2*q := by rw [hk,pow_succ',hq]
  have hq0 : 0 < q := hq ▸ pow_pos (by decide : 0 < (2:ℕ)) k
  have hq1 : q ≤ m := by have := minimum h; omega
  by_contra hb
  have hlt : a < m := lt_of_le_of_ne (by omega)
    (fun e => no_middle h hs he (e ▸ hit_part ha))
  have hk2 : 2 ≤ k := by
    have hu : total s ≤ (k+1)*a := calc
      _ ≤ ∑ _ ∈ s, a := sum_le_sum hm
      _ = (k+1)*a := by rw [sum_const,hk,smul_eq_mul]
    by_contra hh
    have := Nat.mul_le_mul_right a (show k+1 ≤ 2 by omega)
    omega
  have hqe := power_even hq (by omega)
  have hy := fold_hit h he ha hlt.le
  rw [hk,Nat.add_sub_cancel,hq] at hy
  have hv := variance h hs he
  rw [hc] at hv
  have hu : ∑ z ∈ s, z^2 ≤ a*(2*m) := calc
    _ ≤ ∑ z ∈ s, a * id z := sum_le_sum fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hm z hz)
    _ = _ := by rw [← mul_sum]; exact congrArg (a*·) he
  have hv' := hv.trans (Nat.mul_le_mul_left 3 hu)
  by_cases hqa : q < a
  · rcases (by omega : (m=q+2 ∧ 8 ≤ q) ∨ (m=q+3 ∧ 32 ≤ q)) with h2|h3
    · exact exclude2 h hs he hc h2.1 h2.2 (by rwa [← show a = q+1 by omega])
    exact exclude3 h hs he (by rw [hk,Nat.add_sub_cancel,hq]) h3.1 (by omega) h3.2 ha hqa hlt
  have hmax : q + 2*a ≤ 2*m+1 := by omega
  rcases hr with h1|⟨h8,h2⟩|⟨h32,h3⟩
  · by_cases hk3 : 3 ≤ k
    case neg =>
      rw [show k = 2 by omega] at hq hk
      norm_num at hq hk
      have hu' : total s ≤ 3*a := calc
        _ ≤ ∑ _ ∈ s, a := sum_le_sum hm
        _ = 3*a := by rw [sum_const,hk,smul_eq_mul]
      omega
    have h4 : 8 ≤ q := hq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+2) h1
    nlinarith only [h4,hb',hv',Nat.mul_le_mul_right q h4]
  · by_cases h16 : 16 ≤ q
    · have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+4) h2
      nlinarith only [h16,hb',hv',Nat.mul_le_mul_right q h16]
    have hk3 : k = 3 := by
      by_cases hk4 : 4 ≤ k
      · have : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
        omega
      by_contra hh
      rw [show k = 2 by omega] at hq
      norm_num at hq
      omega
    rw [hk3] at hk hq
    norm_num at hq
    have ht := four_le hk (fun z hz => (hm z hz).trans (by omega))
    have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+2) (by omega : m ≤ q+1)
    nlinarith only [h8,hb',hv',Nat.mul_le_mul_right q h8]
  have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+6) h3
  nlinarith only [h32,hb',hv',Nat.mul_le_mul_right q h32]

end BagEnergy

theorem OMA.solution : OMA.R_oeis_a275972_R2_H3_R1.H2 := by
  intro k n s hr hk ht h
  have hh : BagEnergy.strict s := h
  have h0 := Finset.card_pos.mp (by omega : 0 < s.card)
  let a := s.max' h0
  have ha : a ∈ s := Finset.max'_mem s _
  have hm (z) (hz : z ∈ s) : z ≤ a := Finset.le_max' s _ hz
  change BagEnergy.total s = n at ht
  rw [pow_succ' 2 k] at hr
  refine ⟨a,ha,?_⟩
  rcases hr with ⟨hk3,hn⟩|⟨hk5,hn⟩
  · have hq : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have := BagEnergy.above_half hh hk rfl (m := 2^k+2) (by omega) ha hm
      (Or.inr (Or.inl ⟨hq,le_rfl⟩))
    omega
  have hq : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
  have := BagEnergy.above_half hh hk rfl (m := 2^k+3) (by omega) ha hm
    (Or.inr (Or.inr ⟨hq,le_rfl⟩))
  omega
