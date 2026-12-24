import OMAReductions.R_oeis_a275972_R2_H3_R1
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A275972

/-!
# Stabilization for strict knapsack partitions in a quadratic range

Source: https://oeis.org/A275972. Credit: @a458312.
The earlier eventual stability statement with a cubic threshold in
the excess is due to @wzwzwz9394 (Left to Solve notes, 2026-12-12).
The deletion observation is due to @sunidhiashtekar in the notes.

Theorem BagEnergy.stabilization gives
D (k+1) (2^(k+1)-1+e) = D k (2^k-1+e) whenever 8*(e+1)^2 <= 2^k.
Here D j n counts j-element sets of sum n with all subset sums distinct.

Fix the holes in the low subset sums through a common cutoff M.
The transition theorem deletes the maximum, which is at least 2^k.
Its inverse is governed by one missing coefficient of a sumset.
If h low sums are missing, the surplus e-2h is nonnegative.
Reflection in that missing coefficient at least halves the surplus on
every deletion (shrink). The transition at zero surplus is idempotent.
This proof does not require classifying the stable sets.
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
noncomputable section
open scoped Classical
variable {s t : Finset ℕ} {m q n k r a : ℕ}

lemma part_le {a : ℕ} (h : a ∈ s) : a ≤ total s :=
  single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h

lemma hit_part {a : ℕ} (h : a ∈ s) : a ∈ hit s :=
  mem_image.mpr ⟨{a},mem_powerset.mpr (singleton_subset_iff.mpr h),by simp [total]⟩

lemma smaller (h : strict s) {t : Finset ℕ} (ht : t ⊆ s) : strict t :=
  fun A ha B hb => h A (powerset_mono.mpr ht ha) B (powerset_mono.mpr ht hb)
def low (s : Finset ℕ) (m : ℕ) := range m \ hit s

lemma mem_low {x : ℕ} : x ∈ low s m ↔ x < m ∧ x ∉ hit s := by
  simp [low]

lemma mirror {x : ℕ} (ht : x ∈ hit s) : total s - x ∈ hit s := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
  have he : total (s \ A) + total A = total s := sum_sdiff (mem_powerset.mp hA)
  exact mem_image.mpr ⟨s \ A,mem_powerset.mpr sdiff_subset,by omega⟩
lemma minimum (h : strict s) : 2^s.card ≤ total s + 1 := by
  have hc : hit s ⊆ range (total s + 1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hit_le hz))
  simpa only [hit_card h,card_range] using card_le_card hc
lemma extension (G : Finset ℕ → Prop) (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (c : Finset ℕ) {y : ℕ} (hy : y ∉ c) :
    G (insert y c) ↔ G c ∧
      ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ y + c.sum id := by
  have hp := powerset_mono.mpr (subset_insert y c)
  have hc (A) (ha : A ∈ c.powerset) :
      c \ A ∈ c.powerset ∧ (c \ A).sum id + A.sum id = c.sum id :=
    ⟨mem_powerset.mpr sdiff_subset, sum_sdiff (mem_powerset.mp ha)⟩
  have hx (A) (ha : A ∈ c.powerset) :
      (insert y A).sum id = y + A.sum id :=
    sum_insert (show y ∉ A from fun h => hy (mem_powerset.mp ha h))
  constructor
  · intro h
    have hu := (hg _).mp h
    refine ⟨(hg c).mpr (fun A hA B hB => hu A (hp hA) B (hp hB)),?_⟩
    intro A hA B hB he
    obtain ⟨ha,hs⟩ := hc A hA
    have hi : insert y (c \ A) ∈ (insert y c).powerset :=
      mem_powerset.mpr (insert_subset_insert y (mem_powerset.mp ha))
    have ht := hu _ hi _ (hp hB) (by rw [hx _ ha]; omega)
    exact hy (mem_powerset.mp hB (ht ▸ mem_insert_self _ _))
  rintro ⟨h,hf⟩
  have hu := (hg _).mp h
  have hm (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert y A).sum id ≠ B.sum id := by
    obtain ⟨hh,hs⟩ := hc A ha
    intro he
    rw [hx A ha] at he
    exact hf _ hh _ hb (by omega)
  apply (hg _).mpr
  intro A hA B hB he
  rw [powerset_insert, mem_union,mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hu _ ha _ hb he
  · exact (hm _ hb _ ha he.symm).elim
  · exact (hm _ ha _ hb he).elim
  rw [hx _ ha,hx _ hb] at he
  rw [hu _ ha _ hb (by omega)]
def family (k w : ℕ) := (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ strict s).filter
      fun s => s.card = k)
def D (k w : ℕ) := (family k w).card
lemma mem_family : s ∈ family k n ↔ strict s ∧ total s = n ∧ s.card = k := by
  simp only [family,mem_filter,mem_powerset]
  constructor
  · exact fun ⟨⟨_,hv,hs⟩,hc⟩ => ⟨hs,hv,hc⟩
  rintro ⟨hs,hv,hc⟩
  refine ⟨⟨?_,hv,hs⟩,hc⟩
  intro z hz
  refine mem_Icc.mpr ⟨?_,(part_le hz).trans hv.le⟩
  by_contra hb
  have he := hs {z} (mem_powerset.mpr (singleton_subset_iff.mpr hz))
    ∅ (mem_powerset.mpr (empty_subset _)) (by simp [total,show z = 0 by omega])
  simp at he
lemma part_fixed (hs : strict s) (he : hit s = hit t)
    (has : a ∈ s) (hu : ∀ i < a, i ∈ t → i ∈ s) : a ∈ t := by
  by_contra hbad
  have ht := hit_part has
  rw [he] at ht
  obtain ⟨A,hA,hv⟩ := mem_image.mp ht
  have hAs : A ⊆ s := by
    intro z hz
    have hzt := mem_powerset.mp hA hz
    exact hu z (lt_of_le_of_ne ((part_le hz).trans hv.le)
      (fun he => hbad (he ▸ hzt))) hzt
  have heq := hs A (mem_powerset.mpr hAs) {a}
    (mem_powerset.mpr (singleton_subset_iff.mpr has)) (by simpa [total] using hv)
  exact hbad (mem_powerset.mp hA (by rw [heq]; simp))

theorem same_hit (hs : strict s) (ht : strict t) (he : hit s = hit t) : s = t := by
  ext a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    exact ⟨fun h => part_fixed hs he h (fun i hi => (ih i hi).mpr),
           fun h => part_fixed ht he.symm h (fun i hi => (ih i hi).mp)⟩

lemma append_greater (hs : strict s) (hy : total s < a) : strict (insert a s) := by
  have hn : a ∉ s := fun ha => hy.not_ge (part_le ha)
  apply (extension strict (fun _ => Iff.rfl) s hn).mpr
  refine ⟨hs,?_⟩
  intro A hA B hB
  have h₁ : A.sum id ≤ s.sum id := sum_mono (mem_powerset.mp hA)
  have h₂ : B.sum id ≤ s.sum id := sum_mono (mem_powerset.mp hB)
  unfold total at hy
  omega

lemma exists_min (k : ℕ) : (family k (2^k-1)).Nonempty := by
  induction k with
  | zero =>
    refine ⟨∅,mem_family.mpr ⟨?_,by simp [total],card_empty⟩⟩
    simp [strict]
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨hs,ht,hk⟩ := mem_family.mp hs
    have hq : 0 < 2^k := by positivity
    have hl : total s < 2^k := by omega
    have hn : 2^k ∉ s := fun h => hl.not_ge (part_le h)
    refine ⟨insert (2^k) s,mem_family.mpr ⟨append_greater hs hl,?_,?_⟩⟩
    · unfold total at ht ⊢
      rw [sum_insert hn,id_eq,pow_succ']
      change 2^k + s.sum id = _
      omega
    rw [card_insert_of_notMem hn,hk]

lemma full_hit (hs : s ∈ family k (2^k-1)) : hit s = range (2^k) := by
  obtain ⟨hs,hv,hk⟩ := mem_family.mp hs
  apply eq_of_subset_of_card_le
  · intro z hz
    have := hit_le hz
    have : 0 < 2^k := by positivity
    exact mem_range.mpr (by omega)
  rw [hit_card hs,hk,card_range]

theorem exact_min (k : ℕ) : D k (2^k-1) = 1 := by
  obtain ⟨s,hs⟩ := exists_min k
  apply card_eq_one.mpr
  refine ⟨s,?_⟩
  ext t
  rw [mem_singleton]
  constructor
  · intro ht
    exact same_hit (mem_family.mp ht).1 (mem_family.mp hs).1 ((full_hit ht).trans (full_hit hs).symm)
  rintro rfl
  exact hs
lemma ordinary (n : ℕ) (b : ℤ) :
    3 * ∑ i ∈ range n, (2*(i:ℤ)+1-b)^2 =
    (n:ℤ) * (4*(n:ℤ)^2-1-6*n*b+3*b^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring
theorem fold_any (h : strict s) (he : total s = n) {a : ℕ} (ha : a ∈ s)
    :
    2^(s.card-1) ≤ a ∨ 2^(s.card-1) + 2*a ≤ n+1 := by
  obtain ⟨hc,hh⟩ := split_hit h ha
  let T := hit (s.erase a)
  let L := T.filter (fun x => x < 2*a)
  let U := T.filter (fun x => ¬ x < 2*a)
  let f (x : ℕ) := if x < a then x else x-a
  have hT (x) (hx : x ∈ T) : x+a ≤ n := (hit_le (hh x hx).2.1).trans he.le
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
  have hbound := card_le_card_of_injOn f hL hf
  rw [card_range] at hbound
  have hu : U ⊆ Icc (2*a) (n-a) := by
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
variable {s : Finset ℕ} {m q n k r a e M : ℕ}

lemma odd_bound_full (h : strict s) (hc : 2^s.card = 2*q) (he : total s = 2*m+1) :
    4*q^2 ≤ 3 * (∑ z ∈ s, z^2) + 1 := by
  have hhq : q ≤ m+1 := by have := minimum h; omega
  let g (i : ℕ) := (m+1-q) + i
  have hg : Function.Injective g := fun _ _ ht => Nat.add_left_cancel ht
  let L := (range (2*q)).image g
  let f (z : ℕ) : ℤ := (2*(z:ℤ)-↑(total s))^2
  have hh : L.card = (hit s).card := by
    unfold L
    rw [card_image_of_injective _ hg,card_range,hit_card h,hc]
  have hmin : ∑ i ∈ L, f i ≤ ∑ i ∈ hit s, f i := by
    apply compare_sums _ _ _ ((2*(q:ℤ))^2) hh
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have := mem_range.mp hi
      have hl : |2*(g i:ℤ)-↑(total s)| ≤ 2*(q:ℤ) := by unfold g; rw [abs_le]; omega
      have hu := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs] at hu
      exact hu
    intro z hz hn
    have hu : 2*(q:ℤ) ≤ |2*(z:ℤ)-↑(total s)| := by
      by_contra! hbad
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hbad
      exact hn (mem_image.mpr ⟨z-(m+1-q),mem_range.mpr (by omega),by unfold g; omega⟩)
    have ht := pow_le_pow_left₀ (by positivity) hu 2
    rw [sq_abs] at ht
    exact ht
  have hs : (3:ℤ) * ∑ i ∈ L, f i = (2*q:ℤ) * (4*(q:ℤ)^2-1) := by
    unfold L
    rw [sum_image (hg.injOn)]
    have hf (i : ℕ) : f (g i) = (2*(i:ℤ)+1-↑(2*q:ℕ))^2 := by
      unfold f g
      rw [he]; push_cast [Nat.cast_sub hhq]; ring
    simp_rw [hf]
    rw [ordinary]
    push_cast
    ring
  have hp : Set.InjOn total ↑s.powerset := fun A ha B hb => h A ha B hb
  have ht := mul_le_mul_of_nonneg_left hmin (by decide : (0:ℤ) ≤ 3)
  rw [hs] at ht
  unfold f at ht
  rw [hit,sum_image hp,squares] at ht
  have hd : (2*(q:ℤ)) = (2:ℤ)^s.card := by exact_mod_cast hc.symm
  rw [hd,mul_left_comm (3:ℤ)] at ht
  have h₀ := le_of_mul_le_mul_left ht (by positivity)
  have h₁ := sub_le_iff_le_add.mp h₀
  exact_mod_cast h₁

theorem general_moment (h : strict s) (hc : 2^s.card = 2*q) :
    4*q^2 ≤ 3 * (∑ z ∈ s, z^2) + 1 := by
  rcases Nat.even_or_odd (total s) with ⟨m,hm⟩|⟨m,hm⟩
  · have hs : s.Nonempty := by
      by_contra hb
      rw [not_nonempty_iff_eq_empty.mp hb,card_empty,pow_zero] at hc
      omega
    have := variance h hs (m := m) (by omega)
    rw [hc] at this
    nlinarith
  exact odd_bound_full h hc hm

lemma large_max (h : strict s) (hk : s.card = k+1)
    (ht : total s = 2*2^k-1+e) (hq : 5*e ≤ 2^k)
    (ha : a ∈ s) (hm : ∀ z ∈ s, z ≤ a) : 2^k ≤ a := by
  let q := 2^k
  have hc : 2^s.card = 2*q := by rw [hk,pow_succ']
  have hp : 0 < q := by unfold q; positivity
  have hy := fold_any h ht ha
  rw [hk,Nat.add_sub_cancel] at hy
  by_contra hb
  have h₀ : 2*a ≤ q+e := by omega
  have hv := general_moment h hc
  have hu : ∑ z ∈ s, z^2 ≤ a*total s := calc
    _ ≤ ∑ z ∈ s, a * id z := sum_le_sum fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hm z hz)
    _ = _ := by rw [← mul_sum]; rfl
  have heq : total s + 1 = 2*q + e := by omega
  change 5*e ≤ q at hq
  have hsmall : 2*a*total s ≤ (q+e)*total s := Nat.mul_le_mul_right _ h₀
  nlinarith only [hv,hu,hsmall,congrArg ((q+e)*·) heq,Nat.mul_le_mul_right q hq,
    Nat.mul_le_mul_right e hq,Nat.mul_le_mul_right q hp,hp,sq_nonneg (e:ℤ)]

lemma small_parts (hc : s ∈ family k (2^k-1+e)) (hq : 2*(M+1) ≤ 2^k)
    (he : e ≤ M) : ∀ z ∈ s, z < 2^k := by
  obtain ⟨h,ht,hk⟩ := mem_family.mp hc
  have hk1 : 1 ≤ k := by
    by_contra hh
    rw [show k=0 by omega,pow_zero] at hq
    omega
  intro z hz
  have hu := minimum (smaller h (erase_subset z s))
  rw [card_erase_of_mem hz,hk] at hu
  have heq : 2*2^(k-1) = 2^k := by rw [← pow_succ',Nat.sub_add_cancel hk1]
  have hs : total (s.erase z) + z = total s := sum_erase_add _ id hz
  omega

end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s c L : Finset ℕ} {a e u M k y : ℕ}

def stage (k M e : ℕ) (L : Finset ℕ) :=
  (family k (2^k-1+e)).filter fun s => low s (M+1) = L
def countAt (k M e : ℕ) (L : Finset ℕ) := (stage k M e L).card

lemma in_stage :
    s ∈ stage k M e L ↔ strict s ∧ total s = 2^k-1+e ∧ s.card = k ∧ low s (M+1) = L := by
  rw [stage,mem_filter,mem_family]
  tauto

def allowed (M e u : ℕ) (L : Finset ℕ) : Prop :=
  ∀ i ≤ M, i ∉ L → ∀ j ≤ M, j ∉ L → i+j+e+1 ≠ 2*u

def steps (M e : ℕ) (L : Finset ℕ) :=
  (range (e+1)).filter fun u => allowed M e u L

lemma in_steps : u ∈ steps M e L ↔ u ≤ e ∧ allowed M e u L := by
  simp [steps]

lemma smaller_low (c : Finset ℕ) (hy : M < y) : low (insert y c) (M+1) = low c (M+1) := by
  ext i
  rw [mem_low,mem_low]
  refine and_congr_right (fun hi => not_congr ?_)
  constructor
  · intro h
    obtain ⟨A,hA,hv⟩ := mem_image.mp h
    have hh : A ⊆ c := by
      intro z hz
      have := part_le hz
      exact (mem_insert.mp (mem_powerset.mp hA hz)).resolve_left (by omega)
    exact mem_image.mpr ⟨A,mem_powerset.mpr hh,hv⟩
  intro h
  obtain ⟨A,hA,hv⟩ := mem_image.mp h
  exact mem_image.mpr ⟨A,powerset_mono.mpr (subset_insert y c) hA,hv⟩

lemma try_insert (h : strict c) (hy : y ∉ c) :
    strict (insert y c) ↔ ∀ i ∈ hit c, ∀ j ∈ hit c, i+j+y ≠ total c := by
  rw [extension strict (fun _ => Iff.rfl) c hy,and_iff_right h]
  constructor
  · intro hf i hi j hj ht
    obtain ⟨A,hA,ha⟩ := mem_image.mp (mirror hi)
    obtain ⟨B,hB,hb⟩ := mem_image.mp (mirror hj)
    apply hf A hA B hB
    change total A + total B = y + total c
    omega
  intro hf A hA B hB ht
  have ha : total A ∈ hit c := mem_image.mpr ⟨A,hA,rfl⟩
  have hb : total B ∈ hit c := mem_image.mpr ⟨B,hB,rfl⟩
  apply hf _ (mirror ha) _ (mirror hb)
  change total A + total B = y + total c at ht
  have := hit_le ha
  have := hit_le hb
  omega

lemma law (hc : c ∈ stage k M u L) (he : e ≤ M)
    (hu : u ≤ e) (hy : y+u = 2^k+e) (hn : y ∉ c) :
    strict (insert y c) ↔ allowed M e u L := by
  obtain ⟨h,ht,_,hl⟩ := in_stage.mp hc
  have hp : 0 < 2^k := by positivity
  have hp' (i : ℕ) (hi : i ≤ M) : i ∉ L ↔ i ∈ hit c := by
    rw [← hl,mem_low]
    simp [show i < M+1 by omega]
  rw [try_insert h hn]
  constructor
  · intro hf i hi h1 j hj h2 heq
    exact hf _ ((hp' i hi).mp h1) _ ((hp' j hj).mp h2) (by omega)
  intro hf i hi j hj heq
  have h1 : i ≤ M := by omega
  have h2 : j ≤ M := by omega
  exact hf i h1 ((hp' i h1).mpr hi) j h2 ((hp' j h2).mpr hj) (by omega)

lemma add_stage (hq : 2*(M+1) ≤ 2^k) (he : e ≤ M) (hu : u ∈ steps M e L)
    (hc : c ∈ stage k M u L) :
    insert (2^k+e-u) c ∈ stage (k+1) M e L := by
  obtain ⟨hu,ha⟩ := in_steps.mp hu
  have hl := small_parts (mem_filter.mp hc).1 hq (hu.trans he)
  have hn : 2^k+e-u ∉ c := by intro hb; have := hl _ hb; omega
  have hs := (law hc he hu (y := 2^k+e-u) (by omega) hn).mpr ha
  obtain ⟨_,ht,hk,hc'⟩ := in_stage.mp hc
  refine in_stage.mpr ⟨hs,?_,by rw [card_insert_of_notMem hn,hk],?_⟩
  · unfold total at ht ⊢
    rw [sum_insert hn,id_eq,pow_succ']
    change 2^k+e-u+c.sum id = _
    omega
  rwa [smaller_low c (by omega)]
end
end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s c L : Finset ℕ} {a e u M k y : ℕ}

lemma unstage (hq : 2*(M+1) ≤ 2^k) (hw : 5*e ≤ 2^k) (he : e ≤ M) (hs : s ∈ stage (k+1) M e L) :
    ∃ u ∈ steps M e L, ∃ c ∈ stage k M u L, insert (2^k+e-u) c = s := by
  obtain ⟨h,ht,hk,hl⟩ := in_stage.mp hs
  rw [pow_succ'] at ht
  have h0 := card_pos.mp (by omega : 0 < s.card)
  let y := s.max' h0
  let c := s.erase y
  have hy : y ∈ s := max'_mem s _
  have hx : y ∉ c := notMem_erase _ _
  have hys : insert y c = s := insert_erase hy
  have hb : 2^k ≤ y := large_max h hk ht (by omega) hy (fun z hz => le_max' s _ hz)
  have hc : strict c := smaller h (erase_subset _ _)
  have hck : c.card = k := by unfold c; rw [card_erase_of_mem hy,hk,Nat.add_sub_cancel]
  have hyt : total c + y = total s := sum_erase_add _ id hy
  have hmin := minimum hc
  rw [hck] at hmin
  let u := total c + 1 - 2^k
  have hu : u ≤ e := by omega
  have hcu : c ∈ stage k M u L := by
    refine in_stage.mpr ⟨hc,by omega,hck,?_⟩
    rwa [← smaller_low c (show M < y by omega),hys]
  have hf := (law hcu he hu (y := y) (by omega) hx).mp (by rwa [hys])
  exact ⟨u,in_steps.mpr ⟨hu,hf⟩,c,hcu,by rwa [show 2^k+e-u = y by omega]⟩

lemma ident {x y : ℕ} {c d : Finset ℕ} (hx : ∀ z ∈ c, z < x) (hy : ∀ z ∈ d, z < y)
    (he : insert x c = insert y d) : x = y ∧ c = d := by
  have h : x = y := by
    have hu : x ∈ insert y d := by rw [← he]; exact mem_insert_self _ _
    have hv : y ∈ insert x c := by rw [he]; exact mem_insert_self _ _
    by_contra hb
    have := hy x ((mem_insert.mp hu).resolve_left hb)
    have := hx y ((mem_insert.mp hv).resolve_left (Ne.symm hb))
    omega
  subst y
  have hc : x ∉ c := fun ht => (hx x ht).false
  have hd : x ∉ d := fun ht => (hy x ht).false
  have hu := congrArg (fun s : Finset ℕ => s.erase x) he
  simpa only [erase_insert hc,erase_insert hd] using And.intro (Eq.refl x) hu

/-- Deleting the maximum leaves the low missing sums unchanged. -/
theorem transition (hq : 2*(M+1) ≤ 2^k) (hw : 5*e ≤ 2^k) (he : e ≤ M) (L : Finset ℕ) :
    countAt (k+1) M e L = ∑ u ∈ steps M e L, countAt k M u L := by
  let A (u : ℕ) := stage k M u L
  have hcard : ((steps M e L).sigma A).card = ∑ u ∈ steps M e L, countAt k M u L :=
    card_sigma _ _
  rw [← hcard]
  symm
  apply card_bij (fun p _ => insert (2^k+e-p.1) p.2)
  · intro p hp
    obtain ⟨hu,hc⟩ := mem_sigma.mp hp
    exact add_stage hq he hu hc
  · rintro ⟨u,c⟩ hu ⟨v,d⟩ hv hh
    obtain ⟨hu,hc⟩ := mem_sigma.mp hu
    obtain ⟨hv,hd⟩ := mem_sigma.mp hv
    have hu' : u ≤ e := (in_steps.mp hu).1
    have hv' : v ≤ e := (in_steps.mp hv).1
    have hcl := small_parts (mem_filter.mp hc).1 hq (hu'.trans he)
    have hdl := small_parts (mem_filter.mp hd).1 hq (hv'.trans he)
    change insert (2^k+e-u) c = insert (2^k+e-v) d at hh
    obtain ⟨heq,hcd⟩ := ident (fun z hz => (hcl z hz).trans_le (by omega))
      (fun z hz => (hdl z hz).trans_le (by omega)) hh
    change c = d at hcd
    rw [show u=v by omega,hcd]
  intro s hs
  obtain ⟨u,hu,c,hc,hx⟩ := unstage hq hw he hs
  exact ⟨⟨u,c⟩,mem_sigma.mpr ⟨hu,hc⟩,hx⟩

end
end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s c L : Finset ℕ} {a e u M k y : ℕ}

lemma initial_budget (hq : 2*(M+1) ≤ 2^k) (hs : s ∈ stage k M e L) :
    2 * L.card ≤ e := by
  obtain ⟨h,ht,hk,hL⟩ := in_stage.mp hs
  have hh (i : ℕ) (hi : i ∈ L) : i ≤ M ∧ i ∉ hit s := by
    rw [← hL,mem_low] at hi
    exact ⟨by omega,hi.2⟩
  let U := L.image (total s-·)
  have hc : U.card = L.card := card_image_of_injOn (by
    intro x hx y hy hxy
    have := (hh _ hx).1
    have := (hh _ hy).1
    dsimp at hxy
    omega)
  have hd : Disjoint L U := by
    refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have := (hh _ hx).1
    have := (hh _ hy).1
    omega
  have hu : L ∪ U ⊆ range (total s+1) \ hit s := by
    intro x hx
    rcases mem_union.mp hx with hl|hu
    · obtain ⟨h1,h2⟩ := hh _ hl
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),h2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨h1,h2⟩ := hh _ hy
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun hb => h2 ?_⟩
    have hv := mirror hb
    rwa [show total s-(total s-y) = y by omega] at hv
  have hh' : hit s ⊆ range (total s+1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hit_le hz))
  have hi := card_le_card hu
  rw [card_union_of_disjoint hd,hc,card_sdiff_of_subset hh',card_range,hit_card h,hk] at hi
  omega

lemma too_many (hq : 2*(M+1) ≤ 2^k) (he : e < 2 * L.card) : countAt k M e L = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun _ hs => he.not_ge (initial_budget hq hs)

/-- If two reachable low sums may not add to 2u-e-1, at least half the
entries on that interval must be holes, by reflecting in the midpoint. -/
lemma shrink (he : e ≤ M) (hu : u ∈ steps M e L) : 2*u ≤ e + 2*L.card := by
  obtain ⟨hle,ha⟩ := in_steps.mp hu
  let n := 2*u-e
  let f (z : ℕ) := n-1-z
  have hf : Set.MapsTo f ↑(range n \ L) ↑L := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    have hi' := mem_range.mp hi
    change f i ∈ L
    by_contra hb
    exact ha i (by omega) hni (f i) (by unfold f; omega) hb (by unfold f; omega)
  have hg : Set.InjOn f ↑(range n \ L) := by
    intro x hx y hy hxy
    have := mem_range.mp (mem_sdiff.mp hx).1
    have := mem_range.mp (mem_sdiff.mp hy).1
    unfold f at hxy
    omega
  have hcard := card_le_card_of_injOn f hf hg
  have hcover : range n ⊆ (range n \ L) ∪ L := by
    intro i hi
    by_cases hz : i ∈ L
    · exact mem_union_right _ hz
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hz⟩)
  have ht := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_range] at ht
  omega

end
end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s c L : Finset ℕ} {a e u M k y : ℕ}

lemma diagonal (hq : 2*(M+1) ≤ 2^k) (hw : 5*e ≤ 2^k) (he : e ≤ M) (hh : e ≤ 2*L.card) :
    countAt (k+1) M e L = if e ∈ steps M e L then countAt k M e L else 0 := by
  rw [transition hq hw he]
  have hf (u : ℕ) (hu : u ∈ steps M e L) (hu' : u ≠ e) : countAt k M u L = 0 := by
    have := (in_steps.mp hu).1
    exact too_many hq (by omega)
  split
  · rename_i h
    exact sum_eq_single_of_mem e h hf
  rename_i h
  exact sum_eq_zero fun u hu => hf u hu (fun e => h (e ▸ hu))

def scale (M h t : ℕ) := 2 * max (2*(M+1)) (5*(2*h+1)) * max 1 (2*t)

lemma stable_low (L : Finset ℕ) (he : e ≤ M) (hq : scale M L.card (e - 2*L.card) ≤ 2^k) :
    countAt (k+1) M e L = countAt k M e L := by
  induction k generalizing e with
  | zero =>
    unfold scale at hq
    have hb := Nat.mul_le_mul_left (2 * max (2*(M+1)) (5*(2*L.card+1))) (le_max_left 1 (2*(e-2*L.card)))
    rw [pow_zero] at hq
    omega
  | succ k ih =>
    rw [pow_succ'] at hq
    unfold scale at hq
    have hb := Nat.mul_le_mul_left (2 * max (2*(M+1)) (5*(2*L.card+1))) (le_max_left 1 (2*(e-2*L.card)))
    have hh : 2*(M+1) ≤ 2^k := by omega
    have hh' : 2*(M+1) ≤ 2^(k+1) := by rw [pow_succ'];omega
    have hw : 5*e ≤ 2^k := by
      let F := max (2*(M+1)) (5*(2*L.card+1))
      have hF : 5*(2*L.card+1) ≤ F := le_max_right _ _
      have hmul := Nat.mul_le_mul hF (show e-2*L.card ≤ max 1 (2*(e-2*L.card)) by omega)
      have hd : 2*F * max 1 (2*(e-2*L.card)) ≤ 2*2^k := hq
      by_cases h : e ≤ 2*L.card
      · omega
      nlinarith only [hmul,hd,h,show e=2*L.card+(e-2*L.card) by omega,
        Nat.mul_le_mul_left (2*L.card) (show 1 ≤ e-2*L.card by omega)]
    have hw' : 5*e ≤ 2^(k+1) := by rw [pow_succ'];omega
    by_cases ht : e ≤ 2*L.card
    · rw [diagonal hh' hw' he ht,diagonal hh hw he ht]
      split <;> rfl
    rw [transition hh' hw' he,transition hh hw he]
    apply sum_congr rfl
    intro u hu
    have hu' := shrink he hu
    have hu'' := (in_steps.mp hu).1
    apply ih (by omega)
    have hdecline : 2 * max 1 (2*(u-2*L.card)) ≤ max 1 (2*(e-2*L.card)) := by omega
    have hmul := Nat.mul_le_mul_left (2 * max (2*(M+1)) (5*(2*L.card+1))) hdecline
    unfold scale
    nlinarith only [hmul,hq]

lemma sum_stages (k M e : ℕ) :
    D k (2^k-1+e) = ∑ L ∈ (range (M+1)).powerset, countAt k M e L := by
  apply card_eq_sum_card_fiberwise (s := family k (2^k-1+e)) (f := fun s => low s (M+1))
  intro s _
  exact mem_powerset.mpr sdiff_subset

lemma scale_bound (h e : ℕ) (he : 0 < e) (hle : 2*h ≤ e) :
    scale e h (e-2*h) ≤ 8*(e+1)^2 := by
  unfold scale
  have heq : e = 2*h+(e-2*h) := by omega
  by_cases hh : 2*(e+1) ≤ 5*(2*h+1)
  · rw [max_eq_right hh]
    by_cases ht : 2*h=e
    · rw [show e-2*h = 0 by omega]
      norm_num
      nlinarith
    rw [max_eq_right (by omega : 1 ≤ 2*(e-2*h))]
    nlinarith only [show e-2*h + 2*h = e by omega,
      congrArg (fun z : ℕ => (z+1)^2) heq, sq_nonneg ((2*(h:ℤ)+1)-↑(e-2*h:ℕ)),
      sq_nonneg ((e:ℤ)+1)]
  rw [max_eq_left (le_of_not_ge hh)]
  have ht : max 1 (2*(e-2*h)) ≤ 2*(e+1) := by omega
  exact (Nat.mul_le_mul_left (2*(2*(e+1))) ht).trans (by ring_nf;exact le_rfl)

theorem stabilization (k e : ℕ) (hq : 8*(e+1)^2 ≤ 2^k) :
    D (k+1) (2^(k+1)-1+e) = D k (2^k-1+e) := by
  by_cases he : e = 0
  · subst e
    simp [exact_min]
  rw [sum_stages (k+1) e e,sum_stages k e e]
  apply sum_congr rfl
  intro L hL
  by_cases hle : 2*L.card ≤ e
  · exact stable_low L le_rfl ((scale_bound _ _ (by omega) hle).trans hq)
  have hh : 2*(e+1) ≤ 2^k := by nlinarith
  have hh' : 2*(e+1) ≤ 2^(k+1) := by rw [pow_succ'];omega
  rw [too_many hh' (by omega : e < 2*L.card),too_many hh (by omega : e < 2*L.card)]

end
end BagEnergy

theorem OMA.solution : OMA.R_oeis_a275972_R2_H3_R1.H1 := by
  unfold OMA.R_oeis_a275972_R2_H3_R1.H1
  intro D k e hq
  have hd (j w : ℕ) : D j w = BagEnergy.D j w := by
    apply congrArg Finset.card
    ext s
    simp only [BagEnergy.family,Finset.mem_filter]
    rfl
  rw [hd,hd]
  exact BagEnergy.stabilization k e hq
